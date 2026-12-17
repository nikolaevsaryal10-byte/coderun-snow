// CodeRun Snow #4, v14 – Festival. Exact directed reachability by SCCs,
// interval certificates, weak regions, hub labels and tiled bitsets.
// C#/.NET 8, fully managed and portable, no unsafe option or external solver.
using System;
using System.IO;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.X86;
using System.Buffers.Binary;
using System.Runtime.CompilerServices;
using System.Numerics;

// Keep the runtime JIT free to optimize this assembly even with csc defaults.
[assembly: System.Diagnostics.Debuggable(System.Diagnostics.DebuggableAttribute.DebuggingModes.IgnoreSymbolStoreSequencePoints)]
static class Program
{
    const MethodImplOptions Fast = MethodImplOptions.AggressiveOptimization;
    const MethodImplOptions Inline = MethodImplOptions.AggressiveInlining;

    // Identifiers are at most 24 nonzero ASCII bytes. Zero padding is
    // unambiguous. Probing always compares the full key, not just a hash.
    // The short table packs a 17-bit nonzero index below <=6 ASCII
    // characters: the high bit of the last character is always clear.
    [StructLayout(LayoutKind.Sequential)]
    struct Key { public ulong A, B, C; public int id, reserved; }
    sealed class Dict
    {
        public readonly ulong[] slots;
        public Key[] keys;
        public readonly int mask, shift;
        public int count, wide, uniform;

        public Dict(int n)
        {
            slots = new ulong[BitOperations.RoundUpToPowerOf2(2u*(uint)n)];
            mask = slots.Length-1;
            shift = 64-BitOperations.Log2((uint)slots.Length);
        }
    }

    sealed class In
    {
        const int Capacity = 1 << 19;
        readonly byte[] data = new byte[Capacity+32];
        int pos, end;
        readonly Stream input=Console.OpenStandardInput();

        [MethodImpl(MethodImplOptions.NoInlining)]
        int Refill()
        {
            int p = pos;
            for (;;)
            {
                while (p < end && data[p] <= 32) ++p;
                if (p+32 <= end) return p;
                int left = Math.Max(0,end-p);
                if (left != 0) Buffer.BlockCopy(data,p,data,0,left);
                p = 0;
                end = left;
                while (end < Capacity)
                {
                    int n = input.Read(data,end,Capacity-end);
                    if (n <= 0)
                    {
                        Array.Clear(data,end,32);
                        while (p < end && data[p] <= 32) ++p;
                        return p;
                    }
                    end += (int)n;
                }
            }
        }

        [MethodImpl(Inline)]
        public int Number()
        {
            int p = pos, a = 0;
            byte[] d = data;
            if (p+32 > end || d[p] <= 32) p = Refill();
            do { a = a*10+d[p++]-48; } while (d[p] > 32);
            pos = p+1;
            return a;
        }


        [MethodImpl(Inline)]
        static ulong Cut(ulong x,int sh) => Bmi2.X64.IsSupported ? Bmi2.X64.ZeroHighBits(x,(uint)sh) : x & ((1UL<<sh)-1);

        // Refill() ensures a readable 32-byte window at each token's start.
        [MethodImpl(Inline)]
        static ulong Read(byte[] a, int p) => BitConverter.IsLittleEndian ? Unsafe.ReadUnaligned<ulong>(ref a[p]) : BinaryPrimitives.ReadUInt64LittleEndian(a.AsSpan(p,8));
        [MethodImpl(Inline)]
        static int Hash(ulong x, int shift, int mask) => Sse42.X64.IsSupported ? (int)Sse42.X64.Crc32(0,x)&mask : (int)((x*0x9E3779B97F4A7C15UL)>>shift);
        [MethodImpl(Inline)]
        static int Probe(Dict map, ulong[] slots, int mask, int slot, ulong tag)
        {
            ulong x=slots[slot];
            while((x&~131071UL)!=tag)
            {
                if(x==0) { x=slots[slot]=tag | (uint)++map.count; break; }
                slot=(slot+1)&mask;
                x=slots[slot];
            }
            return ((int)x&131071)-1;
        }

        static readonly byte[] Masks=MakeMasks();
        static byte[] MakeMasks(){
           byte[] x=new byte[64]; Array.Fill(x,(byte)255,0,32); return x;
        }
        // Zero-padded ASCII, including the full 24-byte case.
        [MethodImpl(Inline)]
        static int DeepHash(ulong a,ulong b, ulong c,int bits,int mask)
        {
            if(Sse42.X64.IsSupported)
                return (int)Sse42.X64.Crc32(Sse42.X64.Crc32(Sse42.X64.Crc32(0,a),b),c)&mask;
            ulong h=a^(b*0xD6E8FEB86659FD93UL)^(c*0x9E3779B97F4A7C15UL);
            return (int)(((h ^ (h>>23))*0x9E3779B97F4A7C15UL)>>bits);
        }
        // A decimal suffix is a candidate key, not an identifier.
        // On mismatch the regular table handles all collisions exactly.
        [MethodImpl(Inline)]
        static int SpillHash(ulong a,ulong b,ulong c,int bits,int mask)
        {
            ulong suffix=c;
            if((suffix&0xF0F0F0F0F0000000UL)!=0x3030303030000000UL)
                return DeepHash(a,b,c,bits,mask);
            uint y=(uint)(suffix>>24)&0x0f0f0f0fu;
            uint pairs=(y*10+(y>>8))&0x00ff00ffu;
            return (int)(((pairs&255)*100+(pairs>>16))*10+((uint)(suffix>>56)&15))+mask+1;
        }

        [MethodImpl(Inline)]
        static int Spill(Dict map, Key[] keys,int slot, ulong a,ulong b, ulong c)
        {
            while(true)
            {
                ref Key cell=ref keys[slot];
                if(((cell.A^a)|(cell.B^b)|(cell.C^c))==0)return cell.id-1;
                if(cell.id==0) {
                    cell.A=a;cell.B=b;cell.C=c; ++map.wide;
                    return (cell.id=++map.count)-1;
                }
                slot=slot>map.mask?DeepHash(a,b,c,map.shift,map.mask):(slot+1)&map.mask;
            }
        }
        [MethodImpl(Fast)]
        public int Name(Dict map, bool insert)
        {
            int p = pos;
            byte[] d = data;
            if (p+32 > end || d[p] <= 32) p = Refill();
            ulong a = Read(d,p);
            ulong boundary = (a-0x2121212121212121UL)&0x8080808080808080UL;
            if ((boundary & 0x00ffffffffffffffUL) == 0) return Extended(map,insert,p);
            int shift = BitOperations.TrailingZeroCount(boundary) & ~7;
            pos = p+1+(shift>>3);
            a=Cut(a,shift);
            int slot = Hash(a,map.shift,map.mask);
            ulong tag = a << 17;
            for (;;)
            {
                ref ulong s = ref map.slots[slot];
                ulong x = s;
                if ((x & ~131071UL) == tag) return ((int)x & 131071)-1;
                if (x == 0)
                {
                    if (!insert) return -1;
                    int id = ++map.count;
                    s = tag | (uint)id;
                    return id-1;
                }
                slot = (slot+1)&map.mask;
            }
        }


        [MethodImpl(Fast)]
        void ReadMixed(Dict map,int[] items,int start,int stop)
        {
            int p=pos, len=end-32;
            ulong[] slots=map.slots;
            int mask=map.mask, bits=map.shift;
            byte[] d=data;
            for (int i=start; i<stop; ++i)
            {
                if (p>len || d[p] <= 32)
                {
                    pos=p; p=Refill(); len=end-32;
                }
                ulong raw=Read(d,p);
                ulong boundary=(raw-0x2121212121212121UL)&0x0080808080808080UL;
                if(boundary==0) { items[i]=Extended(map,true,p); p=pos; continue; }
                int shift=BitOperations.TrailingZeroCount(boundary)&~7;
                p+=1+(shift>>3);
                ulong bitkey=Cut(raw,shift);
                items[i]=Probe(map,slots,mask,Hash(bitkey,bits,mask),bitkey<<17);
            }
            pos=p;
        }
        [MethodImpl(Inline)]
        static bool Equal(Vector256<byte> x,Vector256<byte> y)
            => (Vector256.Equals(x,y).ExtractMostSignificantBits()&0xffffff)==0xffffff;
        [MethodImpl(Fast | MethodImplOptions.NoInlining)]
        static int ProbeWide(Dict map, Key[] keys,int slot,Vector256<byte> needle)
        {
            for(;;)
            {
                ref Key cell=ref keys[slot];
                if(cell.id==0)
                {
                    Unsafe.As<Key,Vector256<byte>>(ref cell)=needle;
                    ++map.wide;
                    return (cell.id=++map.count)-1;
                }
                if(Equal(Unsafe.As<Key,Vector256<byte>>(ref cell),needle))return cell.id-1;
                slot=slot>map.mask?DeepHash(needle.AsUInt64()[0],needle.AsUInt64()[1],needle.AsUInt64()[2],map.shift,map.mask):(slot+1)&map.mask;
            }
        }
        // Verify all separators before advancing by the predicted stride.
        [MethodImpl(Fast)]
        void Wide(Dict map,int[] items,int start,int stop)
        {
            int p=pos, len=end-128;
            int bits=map.shift,mask=map.mask;
            Key[] keys=map.keys;
            byte[] d=data;
            int size=map.uniform, stride=size+1;
            ulong separators=(1UL<<size)|(1UL<<(size+stride));
            ulong prefix=(1UL<<(stride*2))-1;
            var clip=Vector256.LoadUnsafe(ref Masks[32-size]);
            int i=start;
            for(;i+3<stop;i+=4)
            {
                if(p>len)break;
                if(Avx512BW.IsSupported)
                {
                    var m0=Vector512.LessThan(Vector512.LoadUnsafe(ref d[p]),Vector512.Create((byte)33)).ExtractMostSignificantBits();
                    var m1=Vector512.LessThan(Vector512.LoadUnsafe(ref d[p+stride*2]),Vector512.Create((byte)33)).ExtractMostSignificantBits();
                    if((((m0^separators)|(m1^separators))&prefix)!=0)break;
                }
                else
                {
                    uint c=0;
                    for(int t=0;t<4;t++)
                    {
                        var v=Vector256.LoadUnsafe(ref d[p+stride*t]);
                        c|=Vector256.LessThan(v,Vector256.Create((byte)33)).ExtractMostSignificantBits()^(uint)separators;
                    }
                    if((c&((1u<<stride)-1))!=0)break;
                }
                var v0=Vector256.LoadUnsafe(ref d[p+stride*0])&clip;
                var m2=v0.AsUInt64();
                int h0=SpillHash(m2[0],m2[1],m2[2],bits,mask);
                var v1=Vector256.LoadUnsafe(ref d[p+stride*1])&clip;
                var m3=v1.AsUInt64();
                int h1=SpillHash(m3[0],m3[1],m3[2],bits,mask);
                var v2=Vector256.LoadUnsafe(ref d[p+stride*2])&clip;
                var m4=v2.AsUInt64();
                int h2=SpillHash(m4[0],m4[1],m4[2],bits,mask);
                var v3=Vector256.LoadUnsafe(ref d[p+stride*3])&clip;
                var m5=v3.AsUInt64();
                int h3=SpillHash(m5[0],m5[1],m5[2],bits,mask);
                var q0=Unsafe.As<Key,Vector256<byte>>(ref keys[h0]);
                items[i+0]=Equal(q0,v0) ? q0.AsInt32()[6]-1 : ProbeWide(map,keys,h0,v0);
                var q1=Unsafe.As<Key,Vector256<byte>>(ref keys[h1]);
                items[i+1]=Equal(q1,v1) ? q1.AsInt32()[6]-1 : ProbeWide(map,keys,h1,v1);
                var q2=Unsafe.As<Key,Vector256<byte>>(ref keys[h2]);
                items[i+2]=Equal(q2,v2) ? q2.AsInt32()[6]-1 : ProbeWide(map,keys,h2,v2);
                var q3=Unsafe.As<Key,Vector256<byte>>(ref keys[h3]);
                items[i+3]=Equal(q3,v3) ? q3.AsInt32()[6]-1 : ProbeWide(map,keys,h3,v3);
                p+=stride*4;
            }
            pos=p;
            if(i+3<stop && p<=len && data[p]>32)map.uniform=-1;
            for(;i<stop;i++) items[i]=Name(map,true);
        }

        [MethodImpl(Fast)]
        public void ReadMany(Dict map,int[] items,int start,int stop)
        {
            if(map.count>=64 && map.count==map.wide && map.uniform>=7 && stop-start>=4 && BitConverter.IsLittleEndian && Avx2.IsSupported)
            {
                Wide(map,items,start,stop);
                return;
            }
            if(map.count>=64 && (map.wide<<4)>map.count && ((map.count-map.wide)<<4)>map.count)
            {
                ReadMixed(map,items,start,stop);
                return;
            }
            int p=pos, len=end-32;
            ulong[] slots=map.slots;
            int mask=map.mask, bits=map.shift;
            byte[] d=data;
            for (int i=start; i<stop; ++i)
            {
                if (p>len || d[p] <= 32)
                {
                    pos=p; p=Refill(); len=end-32;
                }
                if(i<=stop-4 && p+21<=len)
                {
                    int z=p;
                    ulong r0=Read(d,z), b0=(r0-0x2121212121212121UL)&0x0080808080808080UL;
                    if (b0==0 || (byte)r0<=32) goto scalar;
                    int sh0=BitOperations.TrailingZeroCount(b0)&~7;
                    z+=1+(sh0>>3);
                    ulong a0=Cut(r0,sh0);
                    int s0=Hash(a0,bits,mask);
                    ulong r1=Read(d,z), b1=(r1-0x2121212121212121UL)&0x0080808080808080UL;
                    if (b1==0 || (byte)r1<=32) goto scalar;
                    int sh1=BitOperations.TrailingZeroCount(b1)&~7;
                    z+=1+(sh1>>3);
                    ulong a1=Cut(r1,sh1);
                    int s1=Hash(a1,bits,mask);
                    ulong r2=Read(d,z), b2=(r2-0x2121212121212121UL)&0x0080808080808080UL;
                    if (b2==0 || (byte)r2<=32) goto scalar;
                    int sh2=BitOperations.TrailingZeroCount(b2)&~7;
                    z+=1+(sh2>>3);
                    ulong a2=Cut(r2,sh2);
                    int s2=Hash(a2,bits,mask);
                    ulong r3=Read(d,z), b3=(r3-0x2121212121212121UL)&0x0080808080808080UL;
                    if (b3==0 || (byte)r3<=32) goto scalar;
                    int sh3=BitOperations.TrailingZeroCount(b3)&~7;
                    z+=1+(sh3>>3);
                    ulong a3=Cut(r3,sh3);
                    int s3=Hash(a3,bits,mask);
                    items[i+0]=Probe(map,slots,mask,s0,a0 << 17);
                    items[i+1]=Probe(map,slots,mask,s1,a1 << 17);
                    items[i+2]=Probe(map,slots,mask,s2,a2 << 17);
                    items[i+3]=Probe(map,slots,mask,s3,a3 << 17);
                    p=z; i+=3; continue;
                }
                scalar:
                ulong a = Read(d,p);
                ulong boundary=(a-0x2121212121212121UL)&0x0080808080808080UL;
                if (boundary==0)
                {
                    if(i<=stop-4 && p+75<=len && map.keys!=null)
                    {
                        int z=p;
                        var r0=Vector256.LoadUnsafe(ref d[z]);
                        int l0=BitOperations.TrailingZeroCount(Vector256.LessThan(r0,Vector256.Create((byte)33)).ExtractMostSignificantBits());
                        if(l0<=6)goto extended;
                        var k0=(r0&Vector256.LoadUnsafe(ref Masks[32-l0])).AsUInt64();
                        z+=l0+1;
                        ulong a0=k0.GetElement(0), b0=k0.GetElement(1), c0=k0.GetElement(2);
                        int h0=SpillHash(a0,b0,c0,bits,mask);
                        var r1=Vector256.LoadUnsafe(ref d[z]);
                        int l1=BitOperations.TrailingZeroCount(Vector256.LessThan(r1,Vector256.Create((byte)33)).ExtractMostSignificantBits());
                        if(l1<=6)goto extended;
                        var k1=(r1&Vector256.LoadUnsafe(ref Masks[32-l1])).AsUInt64();
                        z+=l1+1;
                        ulong a1=k1.GetElement(0), b1=k1.GetElement(1), c1=k1.GetElement(2);
                        int h1=SpillHash(a1,b1,c1,bits,mask);
                        var r2=Vector256.LoadUnsafe(ref d[z]);
                        int l2=BitOperations.TrailingZeroCount(Vector256.LessThan(r2,Vector256.Create((byte)33)).ExtractMostSignificantBits());
                        if(l2<=6)goto extended;
                        var k2=(r2&Vector256.LoadUnsafe(ref Masks[32-l2])).AsUInt64();
                        z+=l2+1;
                        ulong a2=k2.GetElement(0), b2=k2.GetElement(1), c2=k2.GetElement(2);
                        int h2=SpillHash(a2,b2,c2,bits,mask);
                        var r3=Vector256.LoadUnsafe(ref d[z]);
                        int l3=BitOperations.TrailingZeroCount(Vector256.LessThan(r3,Vector256.Create((byte)33)).ExtractMostSignificantBits());
                        if(l3<=6)goto extended;
                        var k3=(r3&Vector256.LoadUnsafe(ref Masks[32-l3])).AsUInt64();
                        z+=l3+1;
                        ulong a3=k3.GetElement(0), b3=k3.GetElement(1), c3=k3.GetElement(2);
                        int h3=SpillHash(a3,b3,c3,bits,mask);
                        Key[] keys=map.keys;
                        items[i+0]=Spill(map,keys,h0,a0,b0,c0);
                        items[i+1]=Spill(map,keys,h1,a1,b1,c1);
                        items[i+2]=Spill(map,keys,h2,a2,b2,c2);
                        items[i+3]=Spill(map,keys,h3,a3,b3,c3);
                        i+=3;p=z;continue;
                    }
                    extended:
                    items[i]=Extended(map,true,p); p=pos; continue;
                }
                int shift=BitOperations.TrailingZeroCount(boundary)&~7;
                p+=1+(shift>>3);
                a=Cut(a,shift);
                int slot=Hash(a,bits,mask);
                ulong tag = a << 17;
                ulong x=slots[slot];
                while ((x & ~131071UL)!=tag)
                {
                    if (x==0)
                    {
                        x=slots[slot]=tag | (uint)++map.count;
                        break;
                    }
                    slot=(slot+1)&mask;
                    x=slots[slot];
                }
                items[i]=((int)x&131071)-1;
            }
            pos=p;
        }
        [MethodImpl(Fast)]
        int Extended(Dict map, bool insert, int p)
        {
            byte[] d = data;
            ulong a=Read(d,p);
            ulong b=0,c=0;
            int len;
            if ((a>>56)<=32)
            {
                a &= 0x00ffffffffffffffUL;
                len=7;
            }
            else
            {
                b=Read(d,p+8);
                ulong m=(b-0x2121212121212121UL)&0x8080808080808080UL;
                if (m!=0)
                {
                    int sh=BitOperations.TrailingZeroCount(m)&~7;
                    b&=(1UL<<sh)-1; len=8+(sh>>3);
                }
                else
                {
                    c=Read(d,p+16);
                    m=(c-0x2121212121212121UL)&0x8080808080808080UL;
                    int sh=BitOperations.TrailingZeroCount(m)&~7;
                    if (sh<64) c&=(1UL<<sh)-1;
                    len=16+(sh>>3);
                }
            }
            if(map.uniform==0)map.uniform=len;
            else if(map.uniform!=len)map.uniform=-1;
            pos = p+len+1;
            Key[] keys = map.keys;
            if (keys==null)
            {
                if (!insert) return -1;
                keys=map.keys=new Key[map.mask+100001];
            }
            int slot=SpillHash(a,b,c,map.shift,map.mask);
            for (;;)
            {
                ref Key key = ref keys[slot];
                if (key.id==0)
                {
                    if (!insert) return -1;
                    key.A=a; key.B=b; key.C=c; ++map.wide;
                    return (key.id=++map.count)-1;
                }
                if (key.A==a && key.B==b && key.C==c) return key.id-1;
                slot=slot>map.mask?DeepHash(a,b,c,map.shift,map.mask):(slot+1)&map.mask;
            }
        }
    }

    struct SpanInfo { public int a,b,g,h; }
    struct Frame { public int u, p, low, lo, start; }
    sealed class Problem
    {
        public int n,m,q,e,p;
        bool ordered = true;
        public SpanInfo[] range;
        public int[] edges, site, src, dst;
        public byte[] ans;

        [MethodImpl(Fast)]
        public void Parse()
        {
            var input = new In();
            n = input.Number(); m = input.Number(); q = input.Number();
            var pass = new Dict(n);
            var venue = new Dict(m);
            range = new SpanInfo[n];
            edges = GC.AllocateUninitializedArray<int>(3200000);
            site = GC.AllocateUninitializedArray<int>(200000);
            src = new int[q]; dst = new int[q]; ans = new byte[q];
            for (int i = 0; i < m; ++i) input.Name(venue,true);
            int ec = 0, gc = 0;
            int[] adj = edges, grant = site;
            for (int row = 0; row < n; ++row)
            {
                int u = input.Name(pass,true), k = input.Number();
                ref SpanInfo r = ref range[u];
                r.a = ec; r.g = gc;
                input.ReadMany(pass,adj,ec,ec+k); ec+=k;
                r.b = ec;
                ordered &= u+1==pass.count;
                k = input.Number();
                while (k-- > 0) grant[gc++] = input.Name(venue,false);
                r.h = gc;
            }
            e = ec; p = gc;
            for (int i=0; i<q; ++i)
            {
                int u=input.Name(pass,false), v=input.Name(venue,false);
                src[i] = u; dst[i] = v;
                if ((u|v)<0) ans[i]=2;
            }
        }

        public void Output()
        {
            byte[] a = new byte[ans.Length*6+8];
            int p = 0;
            foreach (int kind in ans)
            {
                if (kind == 0)
                {
                    BinaryPrimitives.WriteUInt32LittleEndian(a.AsSpan(p,4),0x000a4f4eu);
                    p += 3;
                }
                else if (kind == 1)
                {
                    BinaryPrimitives.WriteUInt32LittleEndian(a.AsSpan(p,4),0x0a534559u);
                    p += 4;
                }
                else
                {
                    BinaryPrimitives.WriteUInt64LittleEndian(a.AsSpan(p,8),0x0a524f525245UL);
                    p += 6;
                }
            }
            Console.OpenStandardOutput().Write(a,0,p);
        }

        int cc;
        int[] id, low, begin, to, gp, gt;
        int[] qs, qn;
        int[] grantHead, grantNext, grantComp, pending;
        int left;
        int[] depth;

        // A side stack only records edges leaving the current active
        // Tarjan stack. At SCC completion its outgoing edges are the suffix
        // saved since discovery of its root. Edges into active vertices are
        // internal: the branches are linked by the common DFS ancestor.
        [MethodImpl(Fast)]
        void Components()
        {
            id = new int[n]; low = new int[n];
            begin=new int[n+1];gp=new int[n+1];
            int[] edge=edges;
            SpanInfo[] ranges=range;
            if(ordered)
            {
                to=edges;gt=site;
                for(int c=0;c<n;c++)
                {
                    SpanInfo r=ranges[c];
                    id[c]=c; begin[c]=r.a; gp[c]=r.g;
                    low[c]=(c>0 && r.a<r.b && (edge[r.a]==c-1||edge[r.b-1]==c-1))?low[c-1]:c;
                }
                begin[n]=e;gp[n]=p;cc=n;
                return;
            }
            var dfs=new Frame[n];
            int[] active=new int[n], num=new int[n];
            int[] temp=GC.AllocateUninitializedArray<int>(e);
            to=GC.AllocateUninitializedArray<int>(e);
            gt=GC.AllocateUninitializedArray<int>(p);
            int top=0, dp=0, tick=0, count=0, ne=0, ng=0, used=0;
            for(int root=0;root<n;++root)
            {
                if(num[root]!=0)continue;
                int u=root,k=ranges[u].a,a=++tick,lo=count,first=used;
                num[u]=a;active[top++]=u;
                for(;;)
                {
                    int end=ranges[u].b;
                    while(k<end)
                    {
                        int v=edge[k++], w=num[v];
                        if(w<0)
                        {
                            temp[used++]=~w;
                            continue;
                        }
                        if(w==0)
                        {
                            dfs[dp++]=new Frame{u=u,p=k,low=a,lo=lo,start=first};
                            u=v;k=ranges[u].a;end=ranges[u].b;
                            num[u]=a=++tick;lo=count;first=used;
                            active[top++]=u;
                        }
                        else if(w<a)a=w;
                    }
                    bool closed=a==num[u];
                    if(closed)
                    {
                        int v;
                        do
                        {
                            v=active[--top];num[v]=~count;id[v]=count;
                            SpanInfo r=ranges[v];
                            for(int j=r.g;j<r.h;j++)gt[ng++]=site[j];
                        } while(v!=u);
                        if(used!=first)
                        {
                            if(lo>0 && (temp[first]==lo-1 || temp[used-1]==lo-1))lo=low[lo-1];
                            int length=used-first;
                            Array.Copy(temp,first,to,ne,length);ne+=length;
                            used=first;
                        }
                        low[count++]=lo;begin[count]=ne;gp[count]=ng;
                    }
                    if(dp==0)break;
                    Frame old=dfs[--dp];
                    u=old.u;k=old.p;lo=old.lo;first=old.start;
                    if(closed)
                    {
                        temp[used++]=count-1;
                        a=old.low;
                    }
                    else a=Math.Min(a,old.low);
                }
            }
            cc=count;
        }

        [MethodImpl(Fast)]
        void Filter()
        {
            // Sink-first processing: "last" ignores grants in components
            // that cannot yet be reached. Inside the DFS interval a grant
            // is conclusive; outside it we defer to an exact path search.
            int[] last = new int[m];
            qs=new int[cc]; qn=new int[q]; pending=new int[q]; left=0;
            grantHead=new int[m]; grantComp=new int[gp[cc]]; grantNext=new int[gp[cc]];
            for (int i=0; i<q; ++i)
            {
                if (ans[i]==2) continue;
                int c=src[i]=id[src[i]];
                qn[i]=qs[c]; qs[c]=i+1;
            }
            for (int c=0; c<cc; ++c)
            {
                int key=c+1;
                for (int j=gp[c]; j<gp[c+1]; ++j)
                {
                    int v=gt[j];
                    last[v]=key;
                    grantNext[j] = grantHead[v];
                    grantHead[v]=j+1; grantComp[j]=c;
                }
                int lo=low[c], end=begin[c+1];
                for (int i=qs[c]-1; i>=0; i=qn[i]-1)
                {
                    int v=dst[i];
                    if (last[v]>lo) ans[i]=1;
                    else if (last[v]!=0 && begin[c]!=end) pending[left++]=i;
                }
            }
        }

        // Inspect only the layers a particular grant can actually need.
        // A path length is bounded by the difference in depths. One hop
        // from the query and one from a grant fully settle gap <= 2.
        // For larger gaps, stamp a prefix of the second frontier before
        // completing it on a miss. Budget overflow always falls back.
        [MethodImpl(Fast)]
        void Shallow(int[] indeg)
        {
            int[] transpose=GC.AllocateUninitializedArray<int>(begin[cc]), rev=new int[cc+1];
            for(int c=0;c<cc;++c)rev[c+1]=rev[c]+indeg[c];
            Array.Copy(rev,indeg,cc);
            for(int c=0;c<cc;++c)
                for(int j=begin[c];j<begin[c+1];++j)transpose[indeg[to[j]]++]=c;
            var mark=new ushort[cc];
            int wr=0,prev=-1,split=0,budget=0;
            ushort key=0;
            for(int k=0;k<left;++k)
            {
                int i=pending[k], c=src[i], v=dst[i], level=depth[c];
                if(level>4)goto defer;
                int end=begin[c+1];
                if(prev!=c)
                {
                    prev=c;split=begin[c];
                    if(key==ushort.MaxValue){Array.Clear(mark);key=0;}
                    ++key;
                    budget=8192-(end-split);
                    if(budget>=0)
                        for(int j=split;j<end;++j)mark[to[j]]=key;
                }
                if(budget<0)goto defer;
                int room=2048;
                for(int j=grantHead[v]-1;j>=0;j=grantNext[j]-1)
                {
                    if(--room<0)goto defer;
                    int g=grantComp[j];
                    if(g>=c)continue;
                    if(mark[g]==key)goto yes;
                    int gap=level-depth[g]; if(gap<=1)continue;
                    int stop=gap==2?split:Math.Min(end,begin[c]+(gap==3?12:3));
                    for(;;)
                    {
                        if(split<stop)
                        {
                            do
                            {
                                int w=to[split++],l=begin[w],r=begin[w+1];
                                if((budget-=r-l)<0)goto defer;
                                for(;l<r;++l)mark[to[l]]=key;
                            } while(split<stop);
                            if(mark[g]==key)goto yes;
                        }
                        int a=rev[g],until=rev[g+1];
                        if(gap<=3)
                        {
                            if((room-=until-a)<0)goto defer;
                            for(;a<until;++a)if(mark[transpose[a]]==key)goto yes;
                        }
                        else for(;a<until;++a)
                        {
                            int w=transpose[a]; if(w>=c)break;
                            if(--room<0)goto defer;
                            if(mark[w]==key)goto yes;
                            if(depth[w]>=level-1)continue;
                            int l=rev[w],r=rev[w+1];
                            if((room-=r-l)<0)goto defer;
                            for(;l<r;++l)if(mark[transpose[l]]==key)goto yes;
                        }
                        if(gap==2 || split==end)break;
                        stop=end;
                    }
                }
                continue;
                defer:
                pending[wr++]=i;continue;
                yes:
                ans[i]=1;
            }
            left=wr;
        }

        [MethodImpl(Fast)]
        void Simple(int[] depth)
        {
            int[] mark = new int[cc];
            int prev=-1, wr=0;
            for(int k=0;k<left;++k)
            {
                int i=pending[k], c=src[i], v=dst[i];
                if (depth[c]!=1){pending[wr++]=i;continue;}
                if (c!=prev)
                {
                    for (int j=begin[c];j<begin[c+1];++j) mark[to[j]]=c+1;
                    prev=c;
                }
                int budget=96;
                for (int j=grantHead[v]-1;j>=0;j=grantNext[j]-1)
                {
                    if (--budget<0){pending[wr++]=i;break;}
                    if (mark[grantComp[j]]==c+1){ans[i]=1;break;}
                }
            }
            left=wr;
        }

        // down[u] names pivots reachable from u, up[u] pivots reaching u.
        // A common pivot certifies a path. Conversely, u reaching v implies
        // up[u] is a subset of up[v], and down[v] a subset of down[u].
        [MethodImpl(Fast)]
        void Hubs()
        {
            var down=new ulong[cc]; var up=new ulong[cc];
            var indeg=new int[cc];
            depth = new int[cc];

            // Shallow DAGs benefit from a common middle cut: all paths
            // of length four in a four-deep DAG have a depth-two pivot.
            int maxDepth=0,middle=0,sinks=0;
            for (int c=0;c<cc;++c)
            {
                int level=0;
                for (int j=begin[c];j<begin[c+1];++j)
                {
                    int t=to[j];
                    ++indeg[t];
                    if (t!=c) level=Math.Max(level,depth[t]+1);
                }
                depth[c]=level;
                if(level==2) ++middle;
                if(level==0)++sinks;
                if(level>maxDepth) maxDepth=level;
            }
            if (maxDepth==4 && middle>=64)
            {
                int[] best=new int[64];
                long[] score=new long[64];
                int tick=0;
                for (int c=0;c<cc;++c)
                {
                    if(depth[c]!=2) continue;
                    int col=(tick++*64)/middle;
                    long w=(long)indeg[c]*(begin[c+1]-begin[c])+1;
                    if(w>score[col]) {score[col]=w;best[col]=c;}
                }
                for(int b=0;b<64;++b) up[best[b]]=down[best[b]]=1UL<<b;
            }
            else for (int b=0;b<64;++b)
            {
                int l=cc*b/64, h=cc*(b+1)/64;
                long best=-1; int arg=l;
                for (int c=l; c<h; ++c)
                {
                    long score=(long)indeg[c]*(begin[c+1]-begin[c]);
                    if (score>best){best=score;arg=c;}
                }
                up[arg]=down[arg]=1UL<<b;
            }
            for (int c=0;c<cc;++c)
            {
                ulong value=down[c];
                for (int j=begin[c];j<begin[c+1];++j) {
                    int v=to[j]; value |= down[v];
                }
                down[c]=value;
            }
            for (int c=cc-1;c>=0;--c)
            {
                ulong value=up[c];
                if (value==0) continue;
                for (int j=begin[c];j<begin[c+1];++j) up[to[j]] |= value;
            }
            var marked=new ulong[m]; var required=new ulong[m];
            Array.Fill(required,ulong.MaxValue);
            for (int c=0;c<cc;++c)
            {
                ulong x=up[c],y=down[c];
                for (int j=gp[c];j<gp[c+1];++j)
                {
                    int v=gt[j];
                    marked[v] |= x; required[v] &= y;
                }
            }
            int wr=0;
            for (int k=0;k<left;++k)
            {
                int i=pending[k], c=src[i], v=dst[i];
                ulong d=down[c], msk=marked[v];
                if ((d&msk)!=0) ans[i]=1;
                else if (((up[c]&~msk)|(required[v]&~d))==0) pending[wr++]=i;
            }
            left=wr;
            if (left==0) return;
            int one=0, shallow=0; wr=0;
            for (int k=0;k<left;++k)
            {
                int i=pending[k], c=src[i], v=dst[i];
                int limit=32;
                for (int j=grantHead[v]-1;j>=0;j=grantNext[j]-1)
                {
                    int t=grantComp[j];
                    if (--limit>=0 && (t>=c || depth[t]>=depth[c] || (up[c]&~up[t])!=0 || (down[t]&~down[c])!=0)) continue;
                    pending[wr++]=i;
                    if (depth[c]==1) ++one;
                    else if (depth[c]<=4) ++shallow;
                    break;
                }
            }
            left=wr;
            if (sinks>1 && maxDepth>5 && left>cc/3 && cc>=512 && sinks<cc/16) Regions();
            if (left==0)return;
            if (one>0) Simple(depth);
            if (shallow>cc/4 && begin[cc]>=cc*8) Shallow(indeg);
        }
        [MethodImpl(Inline)]
        static int Root(int[] link,int k)
        {
            while(link[k]!=k) { link[k]=link[link[k]];k=link[k]; }
            return k;
        }

        // If the DAG splits into weakly disconnected regions, every
        // region can reuse the same 64 source bits. Scanning the grants
        // of a venue then requires checking the region as well as the bit.
        [MethodImpl(Fast)]
        void Regions()
        {
            var part=new int[cc];
            int regions=0;
            for(int c=0;c<cc;++c)
            {
                int j=begin[c],end=begin[c+1];
                while(j<end && to[j]==c)++j;
                if(j==end){part[c]=c;++regions;continue;}
                int r=Root(part,to[j++]);
                for(;j<end;++j)
                {
                    int t=to[j];
                    if(t==c || part[t]==r)continue;
                    int other=Root(part,t);
                    if(other==r)continue;
                    if(other<r){part[r]=other;r=other;}
                    else part[other]=r;
                    --regions;
                }
                part[c]=r;
            }
            if(regions<=1) return;
            for(int c=0;c<cc;++c)part[c]=part[part[c]];
            var num=new int[cc];var index=new int[cc];
            int wr=0, prev=-1, max=0;bool many=false;
            for(int k=0;k<left;++k)
            {
                int i=pending[k], c=src[i], v=dst[i], r=part[c], budget=32;
                for(int j=grantHead[v]-1;j>=0;j=grantNext[j]-1)
                {
                    int t=grantComp[j];
                    if(--budget<0)many=true;
                    else if(part[t]!=r || t>=c || depth[t]>=depth[c])continue;
                    if(prev!=c)
                    {
                        index[c]=num[r]++;
                        max=Math.Max(max,num[r]);prev=c;
                    }
                    pending[wr++]=i;
                    break;
                }
            }
            left=wr;
            if(many || max>512 || wr==0)return;
            var reach=new ulong[cc];
            for(int off=0;off<max;off+=64)
            {
                if(off!=0)Array.Clear(reach);
                for(int k=0;k<left;++k)
                {
                    int c=src[pending[k]], x=index[c]-off;
                    if((uint)x<64)reach[c]=1UL<<x;
                }
                for(int c=cc-1;c>=0;--c)
                {
                    ulong x=reach[c];if(x==0)continue;
                    for(int j=begin[c];j<begin[c+1];++j)reach[to[j]]|=x;
                }
                for(int k=0;k<left;++k)
                {
                    int i=pending[k], c=src[i], v=dst[i], x=index[c]-off;
                    if((uint)x>=64)continue;
                    for(int j=grantHead[v]-1;j>=0;j=grantNext[j]-1)
                    {
                        int t=grantComp[j];
                        if(part[t]==part[c] && ((reach[t]>>x)&1)!=0){ans[i]=1;break;}
                    }
                }
            }
            left=0;
        }

        // pending is grouped by source. A source contributes one bit to
        // each granting vertex it reaches; OR those bits per venue.
        [MethodImpl(Fast)]
        void Reverse(int[] ask, int size)
        {
            var reach=new ulong[cc]; var access=new ulong[m];
            for (int first=0; first<size;)
            {
                if (first!=0) { Array.Clear(reach); Array.Clear(access); }
                int bit=-1, prev=-1, end=first;
                for (;end<size;++end)
                {
                    int c=src[ask[end]];
                    if (c==prev) continue;
                    if (++bit==64) break;
                    reach[c]=1UL<<bit; prev=c;
                }
                for (int c=prev; c>=0; --c)
                {
                    ulong x=reach[c]; if (x==0) continue;
                    for (int j=begin[c];j<begin[c+1];++j) reach[to[j]]|=x;
                    for (int j=gp[c];j<gp[c+1];++j) access[gt[j]]|=x;
                }
                bit=-1; prev=-1;
                for (int k=first;k<end;++k)
                {
                    int i=ask[k],c=src[i];
                    if (c!=prev){++bit;prev=c;}
                    ans[i]=(byte)((access[dst[i]]>>bit)&1);
                }
                first=end;
            }
        }

        // If at most 64 distinct venues remain, one word is exact.
        [MethodImpl(Fast)]
        bool Forward64()
        {
            var labels=new ulong[m];
            int sites=0;
            for (int k=0;k<left;++k)
            {
                int v=dst[pending[k]];
                if (labels[v]!=0) continue;
                if (sites==64) return false;
                labels[v]=1UL<<(sites++);
            }
            ulong[] reach=new ulong[cc];
            for(int c=0;c<cc;++c)
            {
                ulong x=0;
                for(int j=gp[c];j<gp[c+1];++j) x|=labels[gt[j]];
                for(int j=begin[c];j<begin[c+1];++j) x|=reach[to[j]];
                reach[c]=x;
            }
            for(int k=0;k<left;++k)
            {
                int i=pending[k];
                if((reach[src[i]]&labels[dst[i]])!=0) ans[i]=1;
            }
            left=0;
            return true;
        }

        // A sparse bipartite query graph can be much cheaper to cover
        // from both sides: take popular sources out only when this saves
        // many complete venue tiles. No answer depends on this heuristic.
        [MethodImpl(Fast)]
        void Cover()
        {
            int all=0,heavy=0;
            int threshold=Math.Max(16,left>>7);
            for (int k=0;k<left;)
            {
                int first=k,c=src[pending[k++]];
                while(k<left && src[pending[k]]==c) ++k;
                ++all;
                if(k-first>=threshold) ++heavy;
            }
            if (all<=64)
            {
                Reverse(pending,left); left=0; return;
            }
            if (Forward64() || (heavy==0 && all>512)) return;
            int[] flags=new int[m];
            int full=0, rest=0;
            for (int k=0;k<left;)
            {
                int first=k,c=src[pending[k++]];
                while(k<left && src[pending[k]]==c) ++k;
                int flag=k-first>=threshold ? 1:2;
                for(int j=first;j<k;++j)
                {
                    int v=dst[pending[j]], f=flags[v];
                    if (f==0) ++full;
                    if (flag==2 && (f&2)==0) ++rest;
                    flags[v]=f|flag;
                }
            }
            if (all<=512 && full>=((all+63)>>6)*768)
            {
                Reverse(pending,left); left=0; return;
            }
            if (heavy==0 || full-rest<((heavy+63)>>6)*1024) return;
            int[] big=new int[left];
            int b=0,r=0;
            for (int k=0;k<left;)
            {
                int first=k,c=src[pending[k++]];
                while(k<left && src[pending[k]]==c) ++k;
                if(k-first>=threshold)
                    for(int j=first;j<k;++j) big[b++]=pending[j];
                else
                    for(int j=first;j<k;++j) pending[r++]=pending[j];
            }
            Reverse(big,b);
            left=r;
            if (r>0 && rest<=64) Forward64();
        }

        [MethodImpl(Fast)]
        void Blocks()
        {
            // Sparse labels can finish a question early, but only exact
            // witnesses or impossibility proofs do so. Every remaining
            // answer is a bit in the transitive union of the grant rows.
            Cover();
            if (left==0) return;

            // Give venues with nearby first granting components nearby IDs.
            var group=new int[m]; var qHead=new int[m]; var order=new int[m];
            for (int k=0; k<left; ++k)
            {
                int i=pending[k], v=dst[i];
                qn[i]=qHead[v]; qHead[v]=i+1;
            }
            int sites=0;
            for (int j=0; j<gp[cc]; ++j)
            {
                int v=gt[j];
                if (qHead[v]!=0 && group[v]==0)
                {
                    order[sites]=v; group[v]=++sites;
                }
            }

            // One bit per tile (32000 venues => <=32 tiles). A row needs
            // processing only on a path from a query to a granting vertex.
            var live=new uint[cc]; var wanted=new uint[cc];
            for (int k=0;k<left;++k)
            {
                int i=pending[k];
                wanted[src[i]] |= 1u<<((group[dst[i]]-1)>>10);
            }
            for (int c=0;c<cc;++c)
            {
                uint x=0;
                for (int j=gp[c];j<gp[c+1];++j)
                {
                    int b=group[gt[j]];
                    if (b!=0) x|=1u<<((b-1)>>10);
                }
                for (int j=begin[c];j<begin[c+1];++j) x|=live[to[j]];
                live[c]=x;
            }
            for (int c=cc-1;c>=0;--c)
            {
                uint x=live[c]&=wanted[c];
                if (x==0) continue;
                for (int j=begin[c];j<begin[c+1];++j) wanted[to[j]] |= x;
            }
            int[] mapRow=new int[cc];
            ulong[] bits=new ulong[(cc+1)*16];
            for (int start=0; start<sites; start+=1024)
            {
                int stop=Math.Min(start+1024,sites);
                uint mask=1u<<(start>>10);
                // Row zero is a permanent zero vector. Pack just the active
                // rows so the hot union loop needs no per-edge branch.
                int slots=16;
                for(int c=0;c<cc;++c)
                {
                    if ((live[c]&mask)!=0){mapRow[c]=slots; slots+=16;}
                    else mapRow[c]=0;
                }
                Array.Clear(bits,0,slots);
                int first=cc,last=0;
                for (int k=start;k<stop;++k)
                {
                    int v=order[k],w=(k-start)>>6;
                    for (int j=grantHead[v]-1;j>=0;j=grantNext[j]-1)
                    {
                        int c=grantComp[j];
                        if ((live[c]&mask)!=0)
                        {
                            bits[mapRow[c]+w] |= 1UL<<k;
                            first=Math.Min(first,c);
                        }
                    }
                    for (int i=qHead[v]-1;i>=0;i=qn[i]-1) last=Math.Max(last,src[i]);
                }
                for (int c=first+1;c<=last;++c)
                {
                    int row=mapRow[c]; if (row==0) continue;
                    ref ulong data=ref MemoryMarshal.GetArrayDataReference(bits);
                    if (Avx512F.IsSupported)
                    {
                        var a=Vector512.LoadUnsafe(ref data,(nuint)row);
                        var b=Vector512.LoadUnsafe(ref data,(nuint)(row+8));
                        for (int j=begin[c], end=begin[c+1];j<end;++j)
                        {
                            int x=mapRow[to[j]];
                            a |= Vector512.LoadUnsafe(ref data,(nuint)x);
                            b |= Vector512.LoadUnsafe(ref data,(nuint)(x+8));
                        }
                        a.StoreUnsafe(ref data,(nuint)row);
                        b.StoreUnsafe(ref data,(nuint)(row+8));
                    }
                    else
                    {
                        var a=Vector256.LoadUnsafe(ref data,(nuint)row);
                        var b=Vector256.LoadUnsafe(ref data,(nuint)(row+4));
                        var d=Vector256.LoadUnsafe(ref data,(nuint)(row+8));
                        var f=Vector256.LoadUnsafe(ref data,(nuint)(row+12));
                        for (int j=begin[c], end=begin[c+1];j<end;++j)
                        {
                            int x=mapRow[to[j]];
                            a |= Vector256.LoadUnsafe(ref data,(nuint)x);
                            b |= Vector256.LoadUnsafe(ref data,(nuint)(x+4));
                            d |= Vector256.LoadUnsafe(ref data,(nuint)(x+8));
                            f |= Vector256.LoadUnsafe(ref data,(nuint)(x+12));
                        }
                        a.StoreUnsafe(ref data,(nuint)row);
                        b.StoreUnsafe(ref data,(nuint)(row+4));
                        d.StoreUnsafe(ref data,(nuint)(row+8));
                        f.StoreUnsafe(ref data,(nuint)(row+12));
                    }
                }
                for (int k=start;k<stop;++k)
                {
                    int v=order[k],w=(k-start)>>6;
                    for (int i=qHead[v]-1;i>=0;i=qn[i]-1)
                        ans[i]=(byte)((bits[mapRow[src[i]]+w]>>k)&1);
                }
            }
        }

        // The entire graph may contain just one layer of inclusions.
        // Querying such a graph only needs the original adjacency lists.
        [MethodImpl(Fast)]
        bool OneLayer()
        {
            for (int j=0; j<e; ++j)
            {
                ref SpanInfo s=ref range[edges[j]];
                if (s.a!=s.b) return false;
            }
            int[] cnt=new int[m];
            for (int j=0;j<p;++j) ++cnt[site[j]];
            long total=0;
            for (int i=0;i<q;++i) if(ans[i]==0) total+=cnt[dst[i]];
            if (total>12000000) return false;

            int[] sHead=new int[m], sNext=new int[p], from=new int[p];
            int[] qHead=new int[n], qNext=new int[q], mark=new int[n];
            for (int u=0;u<n;++u)
            {
                var r=range[u];
                for(int j=r.g;j<r.h;++j)
                {
                    int v=site[j]; from[j]=u;
                    sNext[j]=sHead[v]; sHead[v]=j+1;
                }
            }
            for (int i=0;i<q;++i) if(ans[i]==0)
            {
                qNext[i]=qHead[src[i]]; qHead[src[i]]=i+1;
            }
            for(int u=0;u<n;++u)
            {
                if(qHead[u]==0) continue;
                var r=range[u];
                mark[u]=u+1;
                for(int j=r.a;j<r.b;++j) mark[edges[j]]=u+1;
                for(int i=qHead[u]-1;i>=0;i=qNext[i]-1)
                    for(int j=sHead[dst[i]]-1;j>=0;j=sNext[j]-1)
                        if (mark[from[j]]==u+1) {ans[i]=1; break;}
            }
            return true;
        }

        public void Solve()
        {
            if (p==0 || OneLayer()) return;
            Components();
            if (cc==1)
            {
                bool[] granted=new bool[m];
                for(int j=0;j<p;++j) granted[site[j]]=true;
                for(int i=0;i<q;++i) if(ans[i]==0 && granted[dst[i]]) ans[i]=1;
                return;
            }
            Filter();
            if (left>0 && cc>=64 && begin[cc]>=cc)
            {
                Cover();
                if (left>0) Hubs();
            }
            if (left>0) Blocks();
        }
    }

    static void Main()
    {
        var problem = new Problem();
        problem.Parse(); problem.Solve(); problem.Output();
    }
}
