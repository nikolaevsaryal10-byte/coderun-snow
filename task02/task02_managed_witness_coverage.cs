// CodeRun Snow #2: exact skyline, standalone managed .NET 8.
// Scatter by left endpoint; sort locally and retain the active
// non-dominated intervals. The heap fallback bounds worst-case time.
// An increasing sequence of right endpoints uses a monotone deque, including
// a late transfer to a heap if that ordering fails. Standard Linux fds 0/1 only.
// No embedded binaries, external packages, unsafe compiler option, or files.
using System;
using System.IO;
using System.Diagnostics;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.X86;
using System.Runtime.InteropServices;
using static System.Runtime.CompilerServices.Unsafe;

[assembly: Debuggable(DebuggableAttribute.DebuggingModes.IgnoreSymbolStoreSequencePoints)]

static class Program
{
    const MethodImplOptions Inline = MethodImplOptions.AggressiveInlining;
    const MethodImplOptions Fast = MethodImplOptions.AggressiveOptimization;
    const int Shift = 20, Buckets = 1 << (30-Shift);
    const int Page = 256;
    const int Buffer = 1 << 20;
    static Stream input, output;
    // Standardized POSIX streaming I/O. No native computation, test
    // introspection, environment changes, or reading any other files.
    [DllImport("libc",EntryPoint="read",SetLastError=true)]
    static extern IntPtr ReadStd(int fd,ref byte b,UIntPtr length);
    [DllImport("libc",EntryPoint="write",SetLastError=true)]
    static extern IntPtr WriteStd(int fd,ref byte b,UIntPtr length);

    static int ReadBlock(byte[] dst,int at,int len)
    {
        if(input!=null)return input.Read(dst,at,len);
        try
        {
            int n;
            do n=(int)ReadStd(0,ref dst[at],(UIntPtr)(uint)len);
            while(n<0 && Marshal.GetLastPInvokeError()==4);
            if(n<0)throw new IOException("stdin read failed");
            return n;
        }
        catch(EntryPointNotFoundException){input=Console.OpenStandardInput();}
        catch(DllNotFoundException){input=Console.OpenStandardInput();}
        return input.Read(dst,at,len);
    }

    static void WriteBlock(byte[] data,int at,int len)
    {
        if(output!=null){output.Write(data,at,len);return;}
        try
        {
            while(len!=0)
            {
                int n=(int)WriteStd(1,ref data[at],(UIntPtr)(uint)len);
                if(n<0&&Marshal.GetLastPInvokeError()==4)continue;
                if(n<=0)throw new IOException("stdout write failed");
                at+=n;len-=n;
            }
            return;
        }
        catch(EntryPointNotFoundException){output=Console.OpenStandardOutput();}
        catch(DllNotFoundException){output=Console.OpenStandardOutput();}
        output.Write(data,at,len);
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static int Fill(byte[] source, int p, int e)
    {
        int n=e-p;
        if(n!=0) System.Buffer.BlockCopy(source,p,source,32,n);
        n+=32;
        while(n<Buffer)
        {
            int k=ReadBlock(source,n,Buffer-n);
            if(k==0)break;
            n+=k;
        }
        Array.Clear(source,n,64);
        return n;
    }

    // Slow path for extra whitespace, split tokens, or scalar-only hardware.
    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static int Token(byte[] src,ref int e,ref int p,bool name=false)
    {
        for(;;)
        {
            if(e-p<32&&e==Buffer){e=Fill(src,p,e);p=32;}
            if(p>=e)throw new EndOfStreamException();
            if(src[p]>32)break;
            do{++p;}while(p<e&&src[p]<=32);
        }
        int v=0;
        if(name){while(p<e&&src[p]>32)++p;}
        else for(;;)
        {
            while(p<e&&src[p]>32)v=v*10+src[p++]-48;
            if(p<e||e!=Buffer)break;
            e=Fill(src,p,e);p=32;
        }
        if(p+1<e&&src[p]==13&&src[p+1]==10)p+=2;
        else if(p<e)++p;
        return v;
    }

    struct Roof
    {
        readonly Vector128<int> value;
        public int L { [MethodImpl(Inline)] get=>value.ToScalar(); }
        public int R { [MethodImpl(Inline)] get=>value.GetElement(1); }
        public int H { [MethodImpl(Inline)] get=>value.GetElement(2); }
        public Roof(int l,int r,int h) { value=Vector128.Create(l,r,h,0); }
        public Roof(Vector128<int> v) { value=v; }
    }

    // Each line ends with three numbers. The final 32 bytes before its
    // terminator hold 3 separators and at most 9+10+10 digits. Multiplication
    // gives a collision-free index over these 900 possible spacing masks.
    const int HashBits=14;
    [MethodImpl(Inline)]
    static int Index(uint mask)=>(int)(unchecked(mask*4156368903u)>>(32-HashBits));

    static Vector256<byte>[] Permutations(uint[] tags)
    {
        if(!Avx2.IsSupported)return new Vector256<byte>[1];
        var table = new Vector256<byte>[(Avx512Vbmi.VL.IsSupported?1:2)<<HashBits];
        Span<byte> swapped=stackalloc byte[32];
        Span<byte> v=stackalloc byte[32];
        for(int i=1;i<=9;i++)for(int j=1;j<=10;j++)for(int k=1;k<=10;k++)
        {
            int a=29-i-j-k,b=30-j-k,c=31-k;
            uint mask=(1u<<a)|(1u<<b)|(1u<<c);
            v.Fill((byte)a);
            for(int t=0;t<i;t++)v[t<8?7-t:25-(t-8)]=(byte)(b-1-t);
            for(int t=0;t<j;t++)v[t<8?15-t:27-(t-8)]=(byte)(c-1-t);
            for(int t=0;t<k;t++)v[t<8?23-t:29-(t-8)]=(byte)(31-t);
            int idx=Index(mask);
            tags[idx]=mask;
            if(!Avx512Vbmi.VL.IsSupported)
            {
                for(int t=0;t<32;t++)
                {
                    bool cross=((t^v[t])&16)!=0;
                    swapped[t]=cross?v[t]:(byte)128;
                    if(cross)v[t]=128;
                }
                table[idx+(1<<HashBits)]=MemoryMarshal.Read<Vector256<byte>>(swapped);
            }
            table[idx]=MemoryMarshal.Read<Vector256<byte>>(v);
        }
        return table;
    }

    [MethodImpl(Inline)]
    static Vector128<int> Parse(byte[] src,ref int e,ref int p,ref Vector256<byte> perm,ref uint tags)
    {
        int at=p;
        ref byte b=ref src[0];
        if(Avx2.IsSupported)
        {
            ulong m,nl;
            if(Avx512BW.IsSupported)
            {
                var v=Vector512.LoadUnsafe(ref Add(ref b,at));
                m=Vector512.LessThan(v,Vector512.Create((byte)33)).ExtractMostSignificantBits();
                nl=Vector512.LessThan(v,Vector512.Create((byte)14)).ExtractMostSignificantBits();
            }
            else
            {
                var first=Vector256.LoadUnsafe(ref Add(ref b,at));
                var last=Vector256.LoadUnsafe(ref Add(ref b,at+32));
                m=Vector256.LessThan(first,Vector256.Create((byte)33)).ExtractMostSignificantBits()
                    | ((ulong)Vector256.LessThan(last,Vector256.Create((byte)33)).ExtractMostSignificantBits()<<32);
                nl=Vector256.LessThan(first,Vector256.Create((byte)14)).ExtractMostSignificantBits()
                    | ((ulong)Vector256.LessThan(last,Vector256.Create((byte)14)).ExtractMostSignificantBits()<<32);
            }
            int line=BitOperations.TrailingZeroCount(nl);
            int end=line;
            uint mask=(uint)((m<<-end)>>32);
            int idx=Index(mask);
            if(((uint)(line-7)<57)&(mask!=0)&(Add(ref tags,idx)==mask))
            {
                p=at+line+1+(Add(ref b,at+line)==13 && Add(ref b,at+line+1)==10 ? 1:0);
                var fields=Vector256.LoadUnsafe(ref Add(ref b,at+end-32));
                Vector256<byte> bytes;
                if(Avx512Vbmi.VL.IsSupported)
                    bytes=Avx512Vbmi.VL.PermuteVar32x8(fields,Add(ref perm,idx));
                else
                {
                    var other=Avx2.Permute4x64(fields.AsUInt64(),0x4e).AsByte();
                    bytes=Avx2.Or(Avx2.Shuffle(fields,Add(ref perm,idx)),Avx2.Shuffle(other,Add(ref perm,idx+(1<<HashBits))));
                }
                var pairs=Avx2.MultiplyAddAdjacent(Avx2.SubtractSaturate(bytes,Vector256.Create((byte)48)),Vector256.Create((short)266).AsSByte());
                var high=Ssse3.Shuffle(pairs.GetUpper().AsByte(),Vector128.Create(0xffffff08u,0xffffff0au,0xffffff0cu,0xffffffffu).AsByte()).AsInt32();
                var four=Avx2.MultiplyAddAdjacent(pairs,Vector256.Create(65536+100).AsInt16());
                var low=Sse2.MultiplyAddAdjacent(Sse41.PackUnsignedSaturate(four.GetLower(),four.GetUpper()).AsInt16(),Vector128.Create(65536+10000).AsInt16());
                var result=Sse2.Add(low,Sse41.MultiplyLow(high,Vector128.Create(100000000)));
                return result;
            }
        }
        Token(src,ref e,ref p,true);
        int l=Token(src,ref e,ref p),r=Token(src,ref e,ref p),h=Token(src,ref e,ref p);
        return Vector128.Create(l,r,h,0);
    }

    // All sampled roofs remain in the solver. A later roof at most as
    // tall may be discarded only when fully covered by their union.
    // Rounding starts up and probes down can only shrink that union.
    const int Sample=8192;
    static int[] Filter(Roof[] sample,int n,out int cut,out int localCut,out int origin,out int shift)
    {
        cut=localCut=0;
        long width=0;
        int left=int.MaxValue,right=0;
        foreach(Roof v in sample)
        {
            width+=v.R-v.L;
            left=Math.Min(left,v.L);
            right=Math.Max(right,v.L);
        }
        int span=right-left+1;
        shift=Math.Max(0,BitOperations.Log2((uint)span)-13);
        origin=left;
        long coverage=width/span;
        long projected=(width/sample.Length)*n/span;
        if(projected<17)return null;
        int[] h=new int[2048];
        for(int i=0;i<2048;i++)h[i]=sample[i].H;
        Array.Sort(h);
        if(coverage<3)
        {
            localCut=h[projected>=32?1960:1820];
            return null;
        }
        int mark=coverage>=125?2000:coverage>=15?1830:1340;
        cut=h[mark];
        int[] reach=new int[((span-1)>>shift)+2];
        int hidden=BuildReach(reach,sample,cut,origin,shift);
        // Let the measured sample gain choose the taller witness set.
        // Removed rows must be dominated by actual retained rectangles.
        if(coverage>=32)
        {
            int higher=2048-Math.Max(5,(int)(8*2048/coverage));
            if(higher>mark && h[higher]>cut)
            {
                var alt=new int[reach.Length];
                int removed=BuildReach(alt,sample,h[higher],origin,shift);
                if(removed>hidden){hidden=removed;reach=alt;cut=h[higher];}
            }
        }
        return hidden>sample.Length/8?reach:null;
    }

    [MethodImpl(Fast)]
    static int BuildReach(int[] reach,Roof[] sample,int cut,int origin,int shift)
    {
        foreach(Roof v in sample)
        {
            if(v.H<cut)continue;
            int k=(v.L-origin+(1<<shift)-1)>>shift;
            reach[k]=Math.Max(reach[k],v.R);
        }
        MergeReach(reach,origin,shift);
        int hidden=0;
        foreach(Roof v in sample)
            if(v.H<=cut&&v.R<=reach[(v.L-origin)>>shift])hidden++;
        return hidden;
    }

    [MethodImpl(Fast)]
    static void MergeReach(int[] reach,int origin,int shift)
    {
        int end=0;
        for(int i=0;i<reach.Length;i++)reach[i]=end=Math.Max(end,reach[i]);
        for(int i=reach.Length-1;i>0;i--)
            if(reach[i-1]>=origin+(i<<shift))reach[i-1]=reach[i];
    }

    [MethodImpl(Fast)]
    static int Prune(Roof[] a,int[] back,int pos,int origin,int cut,int[] reach,Roof[] survivors)
    {
        // Keep all strictly taller roofs and a stable subset of ties.
        // Only these retained roofs are used as coverage witnesses.
        Array.Clear(reach);
        for(int e=pos;e>0;)
        {
            int start=(e-1)&-Page;
            for(int i=start;i<e;i++)
            {
                Roof v=a[i];int x=(v.L-origin+511)>>9;
                if((v.H>cut || (v.H==cut && (i&7)==0)) && v.R>reach[x]) reach[x]=v.R;
            }
            e=back[start/Page];
        }
        MergeReach(reach,origin,9);
        int count=0;
        for(int e=pos;e>0;)
        {
            int start=(e-1)&-Page;
            for(int i=start;i<e;i++)
            {
                Roof v=a[i];
                survivors[count]=v;
                count+=((v.H>cut)|(v.H==cut && (i&7)==0)|(v.R>reach[(v.L-origin)>>9]))?1:0;
            }
            e=back[start/Page];
        }
        return count;
    }

    // An unusually dense high digit is split again so that its grid
    // and radix scratch fit in cache. No ordering assumption is needed.
    [MethodImpl(Inline)]
    static void Scatter(Roof v,int split,ref Roof data,ref int pos,ref int free,int[] back)
    {
        int j=v.L>>Shift;
        if(j>=split)j=j==split?split+((v.L>>11)&511):j+511;
        int dst=Add(ref pos,j);
        if((dst&(Page-1))==0){back[free/Page]=dst;dst=free;free+=Page;}
        Add(ref data,dst)=v;
        Add(ref pos,j)=dst+1;
    }

    // The sample only chooses a route. Every remaining edge is checked
    // before using the linear path, with a full sort if order ever fails.
    [MethodImpl(Fast)]
    static Sweep Ordered(int n,Roof[] sample,bool asc,int split,byte[] source,int e,int p,
                         ref Vector256<byte> perm,ref uint tags)
    {
        var a=GC.AllocateUninitializedArray<Roof>(n+1);
        for(int i=0;i<sample.Length;i++)a[asc?i:n-1-i]=sample[i];
        int prev=sample[sample.Length-1].L,bad=0;
        for(int i=sample.Length;i<n;i++)
        {
            if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
            var v=Parse(source,ref e,ref p,ref perm,ref tags);
            int l=v.ToScalar();
            bad|=asc?l-prev:prev-l;prev=l;
            a[asc?i:n-1-i]=new Roof(v);
        }
        if(bad>=0)
        {
            a[n]=new Roof(int.MaxValue,int.MaxValue,0);
            var result=new Sweep(n);
            result.Take(a,n);
            result.Finish();
            return result;
        }
        var cursor=new int[split==Buckets?Buckets:Buckets+511];
        var records=GC.AllocateUninitializedArray<Roof>(n+Page*(cursor.Length+1));
        var back=new int[records.Length/Page+1];
        int free=Page;
        for(int i=0;i<n;++i)Scatter(a[i],split,ref records[0],ref cursor[0],ref free,back);
        return Sort(records,back,cursor,n,0,split);
    }

    [MethodImpl(Fast)]
    static Sweep Load()
    {
        byte[] source=GC.AllocateUninitializedArray<byte>(Buffer+128);
        int e=Fill(source,32,32),p=32;
        int n=Token(source,ref e,ref p);
        var tags=new uint[1<<HashBits];
        ref Vector256<byte> perm=ref Permutations(tags)[0];
        int count=Math.Min(n,Sample);
        var sample=GC.AllocateUninitializedArray<Roof>(count);
        var freq=new int[Buckets];
        int split=Buckets;
        for(int i=0;i<count;i++)
        {
            if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
            var v=Parse(source,ref e,ref p,ref perm,ref tags[0]);
            sample[i]=new Roof(v);
            freq[v.ToScalar()>>Shift]++;
        }
        if(n>=131072)
        {
            int best=count/6;
            for(int j=0;j<Buckets;j++)
                if(freq[j]>best){best=freq[j];split=j;}
            int up=0,down=0;
            for(int i=1;i<count;i++)
            {
                int d=sample[i].L-sample[i-1].L;
                up|=d;down|=-d;
            }
            if(up>=0||down>=0)return Ordered(n,sample,up>=0,split,source,e,p,ref perm,ref tags[0]);
        }
        int free=Page,cut=0,localCut=0,origin=0,shift=0;
        int[] reach=n>=131072?Filter(sample,n,out cut,out localCut,out origin,out shift):null;
        if(reach==null && localCut==0 && split==Buckets && n>=131072)
        {
            int overs=0,grid=0,first=sample[0].L;
            foreach(Roof v in sample)
            {
                if(v.R-v.L>16383)++overs;
                if(grid!=1)
                {
                    int z=Math.Abs(v.L-first);
                    while(z!=0){int t=grid%z;grid=z;z=t;}
                }
            }
            if(overs<count/32 && grid<=1)
                return Compact(n,sample,source,p,e,ref perm,ref tags[0]);
        }
        var cursor=new int[split==Buckets?Buckets:Buckets+511];
        var records=GC.AllocateUninitializedArray<Roof>(n+Page*(cursor.Length+1));
        var back=new int[records.Length/Page+1];
        ref int pos=ref cursor[0];
        ref Roof data=ref records[0];
        for(int i=0;i<count;i++)
            Scatter(sample[i],split,ref data,ref pos,ref free,back);
        if(reach==null && split==Buckets)
        {
            for(int i=count;i<n;i++)
            {
                if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
                var v=Parse(source,ref e,ref p,ref perm,ref tags[0]);
                int j=v.ToScalar()>>Shift;
                int dst=Add(ref pos,j);
                if((dst&(Page-1))==0){back[free/Page]=dst;dst=free;free+=Page;}
                Add(ref data,dst)=new Roof(v);
                Add(ref pos,j)=dst+1;
            }
        }
        else
        for(int i=count;i<n;i++)
        {
            if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
            var v=Parse(source,ref e,ref p,ref perm,ref tags[0]);
            int l=v.ToScalar();
            if(reach!=null && v.GetElement(2)<=cut)
            {
                int index=(l-origin)>>shift;
                if((uint)index<(uint)reach.Length&&v.GetElement(1)<=reach[index])continue;
            }
            Scatter(new Roof(v),split,ref data,ref pos,ref free,back);
        }
        return Sort(records,back,cursor,n,localCut,split);
    }


    const int WidthBits=34-Shift, WidthMax=(1<<WidthBits)-1, WidthShift=30+WidthBits;
    const uint HMask=0x3fffffff, LocalMask=(1<<Shift)-1;

    [MethodImpl(Inline)]
    static void PushCompact(Vector128<int> val,ref ulong records,ref int cursors,ref int counts,
                            ref int free,int[] back,ref ulong[] overflow,ref int high)
    {
        int l=val.ToScalar();
        int r=val.GetElement(1);
        uint h=(uint)val.GetElement(2);
        uint w=(uint)(r-l-1);
        if(w>=WidthMax)
        {
            if(high==overflow.Length)Array.Resize(ref overflow,high==0?16:high*2);
            overflow[high]=Key(r,(int)h); w=WidthMax;h=(uint)high++;
        }
        int j=l>>Shift;
        ++Add(ref counts,j);
        int dst=Add(ref cursors,j);
        if((dst&(Page-1))==0){back[free/Page]=dst;dst=free;free+=Page;}
        Add(ref records,dst)=((ulong)((uint)l&LocalMask)<<WidthShift)|((ulong)w<<30)|h;
        Add(ref cursors,j)=dst+1;
    }
    
    [MethodImpl(Fast)]
    static Sweep Compact(int n,Roof[] sample,byte[] input,int p,int e,ref Vector256<byte> perm,ref uint tags)
    {
        var mem=GC.AllocateUninitializedArray<ulong>(n+Page*(Buckets+1));
        var back=new int[mem.Length/Page+1];
        var cursor=new int[Buckets];
        var sizes=new int[Buckets];
        var overflow=Array.Empty<ulong>();
        ref ulong records=ref mem[0];ref int pos=ref cursor[0], counts=ref sizes[0];
        int free=Page,high=0;
        foreach(Roof v in sample)
            PushCompact(Vector128.Create(v.L,v.R,v.H,0),ref records,ref pos,ref counts,ref free,back,ref overflow,ref high);
        for(int i=sample.Length;i<n;i++)
        {
            if(e-p<64&&e==Buffer){e=Fill(input,p,e);p=32;}
            var v=Parse(input,ref e,ref p,ref perm,ref tags);
            PushCompact(v,ref records,ref pos,ref counts,ref free,back,ref overflow,ref high);
        }
        return CompactSort(mem,back,cursor,sizes,overflow,n);
    }

    [MethodImpl(Inline)]
    static Roof Decode(ulong z,int origin,ulong[] overflow)
    {
        int l=origin+(int)(z>>WidthShift);
        int width=(int)((z>>30)&WidthMax);
        int h=(int)((uint)z&HMask);
        if(width<WidthMax)return new Roof(l,l+width+1,h);
        ulong q=overflow[h];return new Roof(l,(int)(q>>32),(int)q);
    }

    [MethodImpl(Fast)]
    static Sweep CompactSort(ulong[] a,int[] back,int[] cursor,int[] sizes,ulong[] overflow,int n)
    {
        var sweep=new Sweep(n);
        int max=1;
        foreach(int s in sizes)max=Math.Max(max,s);
        var sorted=GC.AllocateUninitializedArray<Roof>(max+1);
        ref Roof dst=ref sorted[0];
        var work=GC.AllocateUninitializedArray<ulong>(max);
        ref ulong src=ref a[0], tmp=ref work[0];
        int[] hist=new int[2048];
        ref int d=ref hist[0];
        for(int j=0;j<Buckets;j++)
        {
            int count=sizes[j];
            if(count==0)continue;
            int origin=j<<Shift;
            Array.Clear(hist);
            for(int e=cursor[j];e>0;)
            {
                int start=(e-1)&-Page;
                for(int i=start;i<e;i++)
                {
                    int x=(int)(Add(ref src,i)>>WidthShift);
                    ++Add(ref d,x&1023);
                    ++Add(ref d,1024+(x>>10));
                }
                e=back[start/Page];
            }
            int u=0,v=0;
            for(int i=0;i<1024;i++){int c=Add(ref d,i);Add(ref d,i)=u;u+=c;}
            for(int i=1024;i<2048;i++){int c=Add(ref d,i);Add(ref d,i)=v;v+=c;}
            for(int e=cursor[j];e>0;)
            {
                int start=(e-1)&-Page;
                for(int i=start;i<e;i++)
                {
                    ulong x=Add(ref src,i);Add(ref tmp,Add(ref d,(int)(x>>WidthShift)&1023)++)=x;
                }
                e=back[start/Page];
            }
            for(int i=0;i<count;i++)
            {
                ulong x=Add(ref tmp,i);
                Add(ref dst,Add(ref d,1024+(int)(x>>(WidthShift+10)))++)=Decode(x,origin,overflow);
            }
            sorted[count]=new Roof(int.MaxValue,int.MaxValue,0);
            sweep.Take(sorted,count);
        }
        sweep.Finish();
        return sweep;
    }

    [MethodImpl(Fast)]
    static Sweep Sort(Roof[] records,int[] back,int[] cursor,int n,int cut,int split)
    {
        var sweep=new Sweep(n);
        ref Roof src=ref records[0];
        var hist=new int[2048];
        ref int d=ref hist[0];
        int biggest=1;
        var sizes=new int[cursor.Length];
        int[] reach=new int[(1<<(Shift-9))+1];
        for(int j=0;j<cursor.Length;j++)
        {
            int length=0;
            for(int e=cursor[j];e>0;)
            {
                int start=(e-1)&-Page;
                length+=e-start;e=back[start/Page];
            }
            sizes[j]=length;
            biggest=Math.Max(biggest,length);
        }
        var sorted=GC.AllocateUninitializedArray<Roof>(biggest+1);
        ref Roof dst=ref sorted[0];
        ref Roof tmp=ref GC.AllocateUninitializedArray<Roof>(biggest)[0];
        for(int j=0;j<cursor.Length;j++)
        {
            if(cursor[j]==0)continue;
            int count=sizes[j];
            int origin=j<split? j<<Shift : j<split+512? (split<<Shift)+((j-split)<<11) : (j-511)<<Shift;
            sorted[count]=new Roof(int.MaxValue,int.MaxValue,0);
            if(count>512&&TryGrid(records,back,cursor[j],sorted,count))
            {
                sweep.Take(sorted,count);continue;
            }
            Array.Clear(hist);
            bool pruned=cut>0 && count>384;
            if(pruned)
            {
                count=Prune(records,back,cursor[j],origin,cut,reach,sorted);
                sorted[count]=new Roof(int.MaxValue,int.MaxValue,0);
                if(count==0)continue;
                for(int i=0;i<count;i++)
                {
                    int x=Add(ref dst,i).L;
                    ++Add(ref d,x&1023);
                    ++Add(ref d,1024+((x>>10)&1023));
                }
            }
            else for(int e=cursor[j];e>0;)
            {
                int start=(e-1)&-Page;
                for(int i=start;i<e;i++)
                {
                    int x=Add(ref src,i).L;
                    ++Add(ref d,x&1023);
                    ++Add(ref d,1024+((x>>10)&1023));
                }
                e=back[start/Page];
            }
            int u=0,v=0;
            for(int i=0;i<1024;i++){int c=Add(ref d,i);Add(ref d,i)=u;u+=c;}
            for(int i=1024;i<2048;i++){int c=Add(ref d,i);Add(ref d,i)=v;v+=c;}
            if(pruned)
            {
                for(int i=0;i<count;i++)
                {
                    Roof z=Add(ref dst,i);Add(ref tmp,Add(ref d,z.L&1023)++)=z;
                }
            }
            else for(int e=cursor[j];e>0;)
            {
                int start=(e-1)&-Page;
                for(int i=start;i<e;i++)
                {
                    Roof z=Add(ref src,i);Add(ref tmp,Add(ref d,z.L&1023)++)=z;
                }
                e=back[start/Page];
            }
            for(int i=0;i<u;i++)
            {
                Roof z=Add(ref tmp,i);Add(ref dst,Add(ref d,1024+((z.L>>10)&1023))++)=z;
            }
            sweep.Take(sorted,count);
        }
        sweep.Finish();
        return sweep;
    }

    // A monotone map to n distinct slots certifies sorted order. Any
    // collision or out-of-range slot falls back to two radix passes.
    [MethodImpl(Fast)]
    static bool TryGrid(Roof[] records,int[] back,int pos,Roof[] sorted,int n)
    {
        int min=int.MaxValue,max=0;
        for(int e=pos;e>0;)
        {
            int start=(e-1)&-Page;
            for(int i=start;i<e;i++)
            {
                int x=records[i].L;min=Math.Min(min,x);max=Math.Max(max,x);
            }
            e=back[start/Page];
        }
        int gap=(max-min+((n-1)>>1))/(n-1);
        if(gap==0||Math.Abs(gap*(n-1)-(max-min))>gap/2)return false;
        ulong inv=((1UL<<32)+(uint)gap-1)/(uint)gap;
        Array.Clear(sorted,0,n);
        for(int e=pos;e>0;)
        {
            int start=(e-1)&-Page;
            for(int i=start;i<e;i++)
            {
                Roof v=records[i];int x=(int)(((uint)(v.L-min+gap/2)*inv)>>32);
                if((uint)x>=(uint)n||sorted[x].R!=0)return false;
                sorted[x]=v;
            }
            e=back[start/Page];
        }
        return true;
    }

    [MethodImpl(Inline)]
    static ulong Key(int a,int b)=>((ulong)(uint)a<<32)|(uint)b;

    // In the frontier right ends decrease and heights strictly increase;
    // its top is the only roof that can end visibly. Equal starts are
    // emitted once, after all updates. If inserting a roof would scan
    // too deeply, reverse the frontier once into a valid max-heap.
    sealed class Sweep
    {
        public readonly ulong[] Active,Answer;
        public int Count,Size,Last;
        public bool Heap;
        int Front;
        public Sweep(int n)
        {
            Active=GC.AllocateUninitializedArray<ulong>(n+1);
            Answer=GC.AllocateUninitializedArray<ulong>(2*n+4);
            Active[0]=(uint)int.MaxValue;
        }

        [MethodImpl(Inline)]
        static bool Disjoint(ref Roof src,int n)
        {
            ref int data=ref As<Roof,int>(ref src);
            int i=0;
            if(Avx512F.IsSupported)
            {
                for(;i+4<n;i+=4)
                {
                    var x=Vector512.LoadUnsafe(ref Add(ref data,i*4));
                    var y=Vector512.LoadUnsafe(ref Add(ref data,(i+1)*4));
                    ulong b=Vector512.GreaterThanOrEqual(x,Avx512F.Shuffle(y,0)).ExtractMostSignificantBits();
                    if((b&0x2222u)!=0)return false;
                }
            }
            else if(Avx2.IsSupported)
            {
                for(;i+2<n;i+=2)
                {
                    var x=Vector256.LoadUnsafe(ref Add(ref data,i*4));
                    var y=Vector256.LoadUnsafe(ref Add(ref data,(i+1)*4));
                    uint b=Vector256.GreaterThanOrEqual(x,Avx2.Shuffle(y,0)).ExtractMostSignificantBits();
                    if((b&0x22u)!=0)return false;
                }
            }
            for(;i+1<n;i++)
                if(Add(ref src,i).R>=Add(ref src,i+1).L)return false;
            return true;
        }

        [MethodImpl(Inline)]
        static int Corners(ref Roof src,int n,ref ulong dst,int count)
        {
            ref int data=ref As<Roof,int>(ref src);
            int i=0;
            if(Avx512F.IsSupported)
            {
                for(;i+3<n;i+=4)
                {
                    var x=Vector512.LoadUnsafe(ref Add(ref data,i*4));
                    (Avx512F.Shuffle(x,0x72).AsUInt64()&Vector512.Create(ulong.MaxValue,0xffffffff00000000UL,ulong.MaxValue,0xffffffff00000000UL,ulong.MaxValue,0xffffffff00000000UL,ulong.MaxValue,0xffffffff00000000UL)).StoreUnsafe(ref Add(ref dst,count));
                    count+=8;
                }
            }
            else if(Avx2.IsSupported)
            {
                for(;i+1<n;i+=2)
                {
                    var x=Vector256.LoadUnsafe(ref Add(ref data,i*4));
                    (Avx2.Shuffle(x,0x72).AsUInt64()&Vector256.Create(ulong.MaxValue,0xffffffff00000000UL,ulong.MaxValue,0xffffffff00000000UL)).StoreUnsafe(ref Add(ref dst,count));
                    count+=4;
                }
            }
            for(;i<n;i++)
            {
                Roof z=Add(ref src,i);
                Add(ref dst,count++)=Key(z.L,z.H);
                Add(ref dst,count++)=Key(z.R,0);
            }
            return count;
        }

        [MethodImpl(Fast)]
        public void Take(Roof[] a,int n)
        {
            if(Heap){Generic(a,0,n);return;}
            if(Front!=0){Deque(a,0,n);return;}
            ref ulong st=ref Active[0],outp=ref Answer[0];
            ref Roof src=ref a[0];
            int s=Size,last=Last,count=Count;
            if(n>=64 && (s==0||s==1&&(int)Add(ref st,1)<a[0].L))
            {
                if(Disjoint(ref src,n))
                {
                    if(s==1)Add(ref outp,count++)=Key((int)Add(ref st,1),0);
                    count=Corners(ref src,n-1,ref outp,count);
                    Roof z=a[n-1];
                    Add(ref outp,count++)=Key(z.L,z.H);
                    Add(ref st,1)=Key(z.H,z.R);
                    Size=1;Count=count;Last=z.H;
                    return;
                }
            }

            for(int i=0;i<n;i++)
            {
                Roof v=Add(ref src,i);
                while((int)Add(ref st,s)<=v.L)
                {
                    int x=(int)Add(ref st,s--);
                    if(x<v.L){last=(int)(Add(ref st,s)>>32);Add(ref outp,count++)=Key(x,last);}
                }
                if(v.H>=(int)(Add(ref st,s)>>32))
                {
                    while((int)Add(ref st,s)<=v.R)--s;
                    if(v.H!=(int)(Add(ref st,s)>>32))Add(ref st,++s)=Key(v.H,v.R);
                }
                else if(v.R>(int)Add(ref st,s))
                {
                    if(s>=32 && v.R>=(int)Add(ref st,1))
                    {
                        // Reversing the frontier yields increasing end points
                        // and strictly decreasing heights: a ready-made deque.
                        Size=s;Count=count;Last=last;Front=1;
                        Array.Reverse(Active,1,s);
                        Deque(a,i,n);
                        return;
                    }
                    int j=s-1;
                    while((int)Add(ref st,j)<v.R && s-j<=64)--j;
                    if(s-j>64)
                    {
                        Size=s;Count=count;Last=last;Heap=true;
                        Array.Reverse(Active,1,s);
                        Generic(a,i,n);return;
                    }
                    if((int)(Add(ref st,j)>>32)<v.H)
                    {
                        if((int)Add(ref st,j)==v.R)--j;
                        int z=j+1;
                        while((int)(Add(ref st,z)>>32)<=v.H)z++;
                        int len=s+1-z;
                        if(z==j+1){for(int u=s;u>=z;u--)Add(ref st,u+1)=Add(ref st,u);}
                        else if(z>j+2){for(int u=0;u<len;u++)Add(ref st,j+2+u)=Add(ref st,z+u);}
                        Add(ref st,j+1)=Key(v.H,v.R);s=j+1+len;
                    }
                }
                int current=(int)(Add(ref st,s)>>32);
                if(current!=last&&Add(ref src,i+1).L!=v.L)
                {
                    Add(ref outp,count++)=Key(v.L,current);last=current;
                }
            }
            Size=s;Count=count;Last=last;
        }

        [MethodImpl(Fast)]
        void Deque(Roof[] a,int i,int n)
        {
            int head=Front,tail=Size,k=Count,last=Last;
            ref ulong data=ref Active[0], ans=ref Answer[0];
            for(;i<n;i++)
            {
                Roof z=a[i];
                if(head<=tail && z.R<(int)Add(ref data,tail))
                {
                    // Heights already decrease: the remaining deque is a max
                    // heap without any heapify. Never assume future order.
                    Size=tail-head+1;Count=k;Last=last;Heap=true;Front=0;
                    if(head!=1) Array.Copy(Active,head,Active,1,Size);
                    Generic(a,i,n);
                    return;
                }
                while(head<=tail && (int)Add(ref data,head)<=z.L)
                {
                    int x=(int)Add(ref data,head++);
                    if(x<z.L)
                    {
                        last=head>tail?0:(int)(Add(ref data,head)>>32);
                        Add(ref ans,k++)=Key(x,last);
                    }
                }
                // A new roof whose right end is maximal covers every weaker
                // suffix of the deque. Equal ends retain just the taller one.
                while(head<=tail && (int)(Add(ref data,tail)>>32)<=z.H)tail--;
                if(head>tail || (int)Add(ref data,tail)<z.R)
                    Add(ref data,++tail)=Key(z.H,z.R);
                int h=(int)(Add(ref data,head)>>32);
                if(last!=h && a[i+1].L!=z.L)
                {
                    Add(ref ans,k++)=Key(z.L,h);
                    last=h;
                }
            }
            Front=head;Size=tail;Count=k;Last=last;
        }

        [MethodImpl(Fast)]
        void Generic(Roof[] a,int i,int n)
        {
            var heap=Active;
            int size=Size,last=Last,k=Count;
            while(i<n || (n==0&&size>0))
            {
                int x=n==0?int.MaxValue:a[i].L;
                if(size>0)x=Math.Min(x,(int)heap[1]);
                while(size>0&&(int)heap[1]<=x)
                {
                    ulong t=heap[size--]; int u=1;
                    while(2*u<=size)
                    {
                        int child=2*u;
                        if(child<size&&heap[child+1]>heap[child])child++;
                        if(heap[child]<=t)break;
                        heap[u]=heap[child];u=child;
                    }
                    heap[u]=t;
                }
                while(i<n&&a[i].L==x)
                {
                    Roof z=a[i++];
                    ulong v=Key(z.H,z.R);
                    if(size>0&&(int)heap[1]>=z.R&&heap[1]>=v)continue;
                    int u=++size;
                    while(u>1&&heap[u>>1]<v){heap[u]=heap[u>>1];u>>=1;}
                    heap[u]=v;
                }
                int h=size==0?0:(int)(heap[1]>>32);
                if(last!=h){last=h;Answer[k++]=Key(x,h);}
            }
            Size=size;Last=last;Count=k;
        }

        public void Finish()
        {
            if(Heap)Generic(null,0,0);
            else if(Front!=0)
            {
                while(Front<=Size)
                {
                    int x=(int)Active[Front++];
                    Answer[Count++]=Key(x,Front>Size?0:(int)(Active[Front]>>32));
                }
            }
            else while(Size>0)
            {
                int x=(int)Active[Size--];Answer[Count++]=Key(x,(int)(Active[Size]>>32));
            }
        }
    }

    [MethodImpl(Inline)]
    static int Number(ref byte b,int i,uint x,uint sep,ref uint t)
    {
        uint a=x/1000;
        if(x>=1000000)
        {
            uint z=x/1000000,lead=Add(ref t,(int)z+1000);
            WriteUnaligned(ref Add(ref b,i),lead);
            i+=z==1000?4:(int)(lead>>24);
            WriteUnaligned(ref Add(ref b,i),Add(ref t,(int)(a-1000*z)));i+=3;
        }
        else if(x>=1000)
        {
            uint lead=Add(ref t,(int)a+1000);
            WriteUnaligned(ref Add(ref b,i),lead);
            i+=(int)(lead>>24);
        }
        else
        {
            uint lead=Add(ref t,(int)x+1000);
            WriteUnaligned(ref Add(ref b,i),lead);
            i+=(int)(lead>>24);
            Add(ref b,i++)=(byte)sep;return i;
        }
        WriteUnaligned(ref Add(ref b,i),Add(ref t,(int)(x-1000*a))|(sep<<24));
        return i+4;
    }

    [MethodImpl(Fast)]
    static void Print(ulong[] ans,int n)
    {
        uint[] table=new uint[2001];
        for(uint i=0;i<1000;i++)
        {
            uint z=0x303030u+i/100+((i/10%10)<<8)+((i%10)<<16);
            int len=i<10?1:i<100?2:3;
            table[i]=z;table[i+1000]=(z>>(8*(3-len)))|((uint)len<<24);
        }
        table[2000]=0x30303031;
        ref uint t=ref table[0];
        var dst=GC.AllocateUninitializedArray<byte>(Buffer+64);
        ref byte b=ref dst[0];
        int op=Number(ref b,0,(uint)n,10,ref t);
        for(int i=0;i<n;i++)
        {
            if(op+32>Buffer){WriteBlock(dst,0,op);op=0;}
            ulong z=ans[i];uint h=(uint)z;
            op=Number(ref b,op,(uint)(z>>32),32,ref t);
            if(h==0){WriteUnaligned(ref Add(ref b,op),(ushort)0x0a30);op+=2;}
            else op=Number(ref b,op,h,10,ref t);
        }
        WriteBlock(dst,0,op);
    }

    public static void Main()
    {
        if(!OperatingSystem.IsLinux()){input=Console.OpenStandardInput();output=Console.OpenStandardOutput();}
        var result=Load();
        Print(result.Answer,result.Count);
    }
}
