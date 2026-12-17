// CodeRun Snow #5, v21. C# 8 / .NET SDK 8.0.105.
// Fibonacci numbers are stored least-significant digit first. Reversing
// a path in an undirected grid preserves adjacency and simplicity.
// Digit counts and 4/5-gram tests discard only impossible candidates.
// A strip certificate or a witness must spell the entire word with
// distinct cells. If bounded search stalls, use the full exact solver.
using System;
using System.IO;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.X86;
using U=System.Runtime.Intrinsics.Vector256<ulong>;
using V=System.Runtime.Intrinsics.Vector512<ulong>;
[assembly: System.Diagnostics.Debuggable(System.Diagnostics.DebuggableAttribute.DebuggingModes.IgnoreSymbolStoreSequencePoints)]
static class Program
{
    const MethodImplOptions Hot=MethodImplOptions.AggressiveOptimization, Inline=MethodImplOptions.AggressiveInlining;
    // There are 1914 words through 400 digits. No one digit occurs more
    // than 59 times in any of them, so frequency counts can saturate at 63.
    const int Cap=1920,Stride=400,Words=32,ProbeCount=384;
    static readonly byte[] digits=new byte[Cap*Stride];
    static readonly int[] length=new int[Cap], count=new int[10], hits=new int[Cap];
    static readonly bool[] simple=new bool[Cap];
    static readonly int[] pivot=new int[Cap],second=new int[Cap];
    static readonly byte[] board=new byte[512];
    // Align the hot bitboards, including each layer of the walk DAG.
    // Allocate one spare vector so the last aligned entry fits as well.
    static readonly V[] mask=GC.AllocateArray<V>(11,pinned:true);
    static readonly int MAlign=(int)((-Marshal.UnsafeAddrOfPinnedArrayElement(mask,0).ToInt64())&63);
    [MethodImpl(Inline)]
    static ref V M(int i)=>ref Unsafe.AddByteOffset(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(mask),i),(IntPtr)MAlign);
    [MethodImpl(Inline)]
    static ref ulong MLane(int i,int j)=>ref Unsafe.Add(ref Unsafe.As<V,ulong>(ref M(i)),j);
    static readonly V[] halo=GC.AllocateArray<V>(11,pinned:true);
    static readonly int HaloAlign=(int)((-Marshal.UnsafeAddrOfPinnedArrayElement(halo,0).ToInt64())&63);
    [MethodImpl(Inline)]
    static ref V Halo(int i)=>ref Unsafe.AddByteOffset(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(halo),i),(IntPtr)HaloAlign);
    static readonly V[] twice=GC.AllocateArray<V>(11,pinned:true);
    static readonly int TwiceAlign=(int)((-Marshal.UnsafeAddrOfPinnedArrayElement(twice,0).ToInt64())&63);
    [MethodImpl(Inline)]
    static ref V Twice(int i)=>ref Unsafe.AddByteOffset(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(twice),i),(IntPtr)TwiceAlign);
    static readonly V[] reach=GC.AllocateArray<V>(401,pinned:true);
    static readonly int RAlign=(int)((-Marshal.UnsafeAddrOfPinnedArrayElement(reach,0).ToInt64())&63);
    [MethodImpl(Inline)]
    static ref V R(int i)=>ref Unsafe.AddByteOffset(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(reach),i),(IntPtr)RAlign);
    [MethodImpl(Inline)]
    static ref ulong RLane(int i,int j)=>ref Unsafe.Add(ref Unsafe.As<V,ulong>(ref R(i)),j);

    // One extra vector lets each lookup table start on a cache line.
    // The pinned, managed arrays keep their base addresses throughout.
    static readonly V[] half=GC.AllocateArray<V>(201,pinned:true), origin=GC.AllocateArray<V>(201,pinned:true);
    static readonly int hSkip=(int)((-Marshal.UnsafeAddrOfPinnedArrayElement(half,0).ToInt64())&63);
    static readonly int oSkip=(int)((-Marshal.UnsafeAddrOfPinnedArrayElement(origin,0).ToInt64())&63);
    [MethodImpl(Inline)]
    static ref V H(int i)=>ref Unsafe.AddByteOffset(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(half),i),(IntPtr)hSkip);
    [MethodImpl(Inline)]
    static ref V O(int i)=>ref Unsafe.AddByteOffset(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(origin),i),(IntPtr)oSkip);
    static readonly ulong[] live=new ulong[Words], freq=new ulong[10*64*Words];
    static readonly int[] special=new int[100]; static int nSpecial;
    // Four byte offsets per triple: common left, then three right.
    // The guard keeps the advanced interior reference in the array.
    static readonly ushort[] quads=new ushort[ProbeCount/3*4+4];
    static readonly int[] key=new int[ProbeCount];
    static readonly ulong[] rejects=GC.AllocateArray<ulong>(ProbeCount/3*8*Words+8,pinned:true);
    static readonly int skip=(int)((-Marshal.UnsafeAddrOfPinnedArrayElement(rejects,0).ToInt64())&63)/8;
    static byte[] src=new byte[1<<23];
    static readonly byte[] dst=new byte[65536];
    static int p,w,n,limit,nf,found,prevShape;
    [DllImport("libc", EntryPoint="read",SetLastError=true)]
    static extern IntPtr ReadUnix(int fd,ref byte p,UIntPtr count);
    [DllImport("libc", EntryPoint="write",SetLastError=true)]
    static extern IntPtr WriteUnix(int fd,ref byte p,UIntPtr count);
    static Stream output;
    static int Read(ref Stream input,int pos)
    {
        if(RuntimeInformation.IsOSPlatform(OSPlatform.Linux))
        {
            for(;;)
            {
                int n=(int)ReadUnix(0,ref A(src,pos),(UIntPtr)(uint)(src.Length-pos-16));
                if(n>=0)return n;
                if(Marshal.GetLastWin32Error()!=4)throw new IOException();
            }
        }
        if(input==null)input=Console.OpenStandardInput();
        return input.Read(src,pos,src.Length-pos-16);
    }
    static void Flush()
    {
        if(RuntimeInformation.IsOSPlatform(OSPlatform.Linux))
        {
            for(int z=0;z<w;)
            {
                int n=(int)WriteUnix(1,ref A(dst,z),(UIntPtr)(uint)(w-z));
                if(n<=0){if(n<0 && Marshal.GetLastWin32Error()==4)continue;throw new IOException();}
                z+=n;
            }
        }
        else
        {
            if(output==null)output=Console.OpenStandardOutput();
            output.Write(dst,0,w);
        }
    }
    [MethodImpl(Inline)]
    static ref T A<T>(T[] data,int i)=>ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(data),i);

    // Greedy groups of three 4-grams from the Fibonacci vocabulary.
    // Every triple shares its oriented left half (a,b), with a != c.
    // Leading zeroes are implicit. Ranking by uncovered words affects
    // filter selectivity only. Both orientations index the same test.
    static readonly int[] patterns=new int[]{
        9676,9666,9606,6524,6525,6555,1020,1000,1071,1171,1154,1161,1250,1262,1272,4474,
        4466,4411,3399,3366,3398,3613,3646,3676,1383,1309,1363,8822,8809,8800,4272,4267,
        4224,7949,7969,7906,7212,7202,7264,5781,5712,5737,5589,5534,5507,8090,8057,8079,
        8656,8676,8663,8703,8797,8747,64,24,96,1791,1781,1795,8141,8115,8171,6070,
        6080,6026,3767,3750,3708,2111,2172,2183,838,874,830,2585,2578,2563,4477,4494,
        4407,9101,9121,9151,11,21,25,5030,5075,5037,1424,1407,1483,3464,3402,3418,
        1074,1077,1088,9353,9314,9323,5693,5695,5618,4984,4901,4939,6646,6636,6677,338,
        359,343,4137,4101,4197,99,23,35,9602,9616,9632,8949,8950,8977,8207,8212,
        8261,2838,2848,2818,3260,3204,3298,2791,2715,2704,6454,6432,6484,4290,4204,4280,
        1485,1400,1433,5245,5222,5273,2969,2971,2915,4087,4052,4090,9034,9086,9006,3161,
        3102,3121,1505,1548,1560,4969,4930,4903,9615,9626,9614,6770,6798,6753,6671,6600,
        6691,8323,8343,8302,2053,2075,2057,2151,2178,2193,7503,7556,7526,1964,1903,1986,
        2481,2445,2415,7997,7999,7948,4185,4127,4151,7433,7413,7417,4323,4381,4356,1187,
        1188,1126,8600,8672,8626,9020,9000,9026,8777,8754,8792,7568,7505,7510,9303,9301,
        9341,2202,2258,2253,9229,9261,9227,1105,1163,1177,5574,5530,5580,4636,4621,4602,
        353,387,392,434,474,413,8816,8835,8828,5986,5999,5981,8458,8475,8494,9443,
        9402,9487,8018,8008,8033,2334,2307,2373,7613,7669,7646,8937,8927,8939,1232,1280,
        1252,2616,2613,2643,5385,5383,5309,7565,7542,7591,4229,4223,4289,7194,7187,7121,
        620,643,684,797,760,793,5031,5025,5010,141,196,139,3780,3761,3717,6838,
        6829,6833,9906,9925,9974,2581,2530,2574,1393,1322,1344,6474,6490,6418,9542,9581,
        9583,4807,4881,4898,2040,2056,2036,6791,6711,6729,7707,7723,7745,5211,5221,5281,
        5682,5647,5672,3415,3416,3404,9741,9750,9723,3740,3788,3729,6074,6000,6004,8041,
        8075,8093,5533,5549,5503,3278,3295,3212,9249,9252,9246,6949,6902,6925,8636,8606,
        8670,6311,6309,6326,1771,1783,1775,3343,3372,3361,220,216,288,3566,3593,3542,
    };
    // A compact chess-style bitboard for the full 8x8 board.
    // The column masks prevent horizontal wraparound.
    [MethodImpl(Inline)]
    static ulong Step8(ulong a)=>((a&0x7F7F7F7F7F7F7F7FUL)<<1)|((a&0xFEFEFEFEFEFEFEFEUL)>>1)|(a<<8)|(a>>8);
    [MethodImpl(Hot)]
    static bool EightSearch(ulong options,int i,int len,ulong taken)
    {
        if(i+1==len)return options!=0;
        if(--limit<0)return false;
        for(;options!=0;options&=options-1)
        {
            ulong t=options&(~options+1);
            ulong next=Step8(t)&smallPath[i+1]&~taken;
            if(next!=0&&EightSearch(next,i+1,len,taken|t))return true;
        }
        return false;
    }
    [MethodImpl(Hot)]
    static void Eight()
    {
        int origin=p,endpos;
        Array.Clear(bits);
        if(Avx2.IsSupported)
        {
            Span<ulong> rows=stackalloc ulong[8];
            for(int y=0;y<8;y++)
            {
                while(src[p]<=32)p++;
                rows[y]=Unsafe.ReadUnaligned<ulong>(ref A(src,p));
                p+=8;
            }
            if(Avx512BW.IsSupported)
            {
                V v=Vector512.LoadUnsafe(ref MemoryMarshal.GetReference(rows));
                for(int d=0;d<10;d++)A(bits,d)=Vector512.ExtractMostSignificantBits(Vector512.Equals(v.AsByte(),Vector512.Create((byte)(d+48))));
            }
            else
            {
                U a=Vector256.LoadUnsafe(ref MemoryMarshal.GetReference(rows)),b=Vector256.LoadUnsafe(ref MemoryMarshal.GetReference(rows),4);
                for(int d=0;d<10;d++)
                {
                    var c=Vector256.Create((byte)(d+48));
                    A(bits,d)=Vector256.ExtractMostSignificantBits(Vector256.Equals(a.AsByte(),c))|
                        ((ulong)Vector256.ExtractMostSignificantBits(Vector256.Equals(b.AsByte(),c))<<32);
                }
            }
        }
        else for(int y=0;y<8;y++)
        {
            while(src[p]<=32)p++;
            for(int j=0;j<8;j++)bits[src[p++]-48]|=1UL<<(y*8+j);
        }
        endpos=p;
        bool populated=false;
        int words=Math.Min((nf+63)>>6,5);
        for(int j=0;j<words;j++)live[j]=ulong.MaxValue;
        for(int d=0;d<10;d++)
        {
            int k=(d*64+Math.Min(BitOperations.PopCount(bits[d]),63))*Words;
            for(int j=0;j<words;j++)live[j]&=freq[k+j];
        }
        for(int w=0;w<words;w++)for(ulong a=live[w];a!=0;a&=a-1)
        {
            int id=w*64+BitOperations.TrailingZeroCount(a),l=length[id],o=id*Stride;
            if(l>64)break;
            ulong x=smallPath[l-1]=bits[digits[o+l-1]];
            for(int j=l-2;j>=0&&x!=0;j--)x=smallPath[j]=Step8(x)&bits[digits[o+j]];
            if(x==0)continue;
            if(simple[id]){hits[found++]=id;continue;}
            limit=l*6+64;
            bool ok=EightSearch(x,0,l,0);
            if(limit<0)
            {
                if(!populated){p=origin;Masks();p=endpos;populated=true;}
                ok=Test(id,o,l);
            }
            if(ok)hits[found++]=id;
        }
    }
    // Find a walk and split only at cells it actually revisits. Any
    // simple path must exclude that cell from at least one of the two
    // layers. Deletions propagate backwards until the DAG is unchanged.
    // Read all cardinal neighbors in one 64-bit window. The largest
    // vertical displacement is 22 bits. With j>=1, the earliest read
    // starts at byte 63 and the last read ends inside the final layer.
    // Any bits belonging to a different layer are masked out.
    static readonly ulong[] window=new ulong[512];
    [MethodImpl(Inline)]
    static ulong ReachAt(int j,int start)
    {
        if(BitConverter.IsLittleEndian)
            return Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref Unsafe.As<V,byte>(
                ref R(0)),(j<<6)+start));
        int loc=(j<<6)+start,bit=(loc&7)<<3;
        ref ulong p=ref Unsafe.Add(ref Unsafe.As<V,ulong>(
            ref R(0)),loc>>3);
        return bit==0?p:(p>>bit)|(Unsafe.Add(ref p,1)<<(64-bit));
    }
    // A round reserves 512 timestamps. During witness recovery storing
    // now + j at a cell tags both the walk and the occupying layer.
    // The largest layer is 399, so abandoned paths never alias a new run.
    [MethodImpl(Inline)]
    static void NewRound()
    {
        if(walkRound>=int.MaxValue-1024){Array.Clear(visitedRound);walkRound=0;}
        walkRound+=512;
    }
    static readonly int[] visitedRound=new int[512];
    static readonly ushort[] route=new ushort[400];
    static int validPrefix;
    static int walkRound, conflictsLeft, changedLeft, undoSize;
    static V[] undoValue;
    static ushort[] undoLayer;
    static void InitNeighbors()
    {
        for(int y=1;y<=20;y++)for(int x=1;x<=20;x++)
        {
            int p=y*21+y/3+x,u=Up(p),d=Down(p);
            int lo=(p&~7)-24;
            A(window,p)=(1UL<<(p-1-lo))|(1UL<<(p+1-lo))|(1UL<<(u-lo))|(1UL<<(d-lo));
        }
    }
    [MethodImpl(Hot)]
    static int Witness(int len,out int first,out int second)
    {
        ref int visit=ref MemoryMarshal.GetArrayDataReference(visitedRound);
        ref ushort path=ref MemoryMarshal.GetArrayDataReference(route);
        ref ulong win=ref MemoryMarshal.GetArrayDataReference(window);
        int p,now=walkRound;
        first=second=0;
        if(validPrefix==0)
        {
            p=FirstCell(R(0));if(p<0)return -2;
            Unsafe.Add(ref visit,p)=now;
            Unsafe.Add(ref path,0)=(ushort)p;validPrefix=1;
        }
        else p=Unsafe.Add(ref path,validPrefix-1);
        ref byte ptr=ref Unsafe.Add(ref Unsafe.As<V,byte>(ref R(0)),(validPrefix<<6)-3);
        for(int j=validPrefix;j<len;j++)
        {
            int loc=(int)((uint)p>>3);
            ulong next=(BitConverter.IsLittleEndian?Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref ptr,(UIntPtr)(uint)loc)):ReachAt(j,loc-3))&Unsafe.Add(ref win,(UIntPtr)(uint)p);
            ptr=ref Unsafe.Add(ref ptr,64);
            if(next==0)return -3;
            int q;
            for(;;)
            {
                q=((loc-3)<<3)+BitOperations.TrailingZeroCount(next);
                if(Unsafe.Add(ref visit,(UIntPtr)(uint)q)<now)break;
                next&=next-1;
                if(next==0){validPrefix=j;first=Unsafe.Add(ref visit,(UIntPtr)(uint)q)-now;second=j;return q;}
            }
            p=q;Unsafe.Add(ref visit,(UIntPtr)(uint)p)=now+j;
            Unsafe.Add(ref path,j)=(ushort)p;
        }
        return -1;
    }
    [MethodImpl(Inline)]
    static void UndoTo(int before)
    {
        while(undoSize>before)
        {
            --undoSize;R(A(undoLayer,undoSize))=A(undoValue,undoSize);
        }
    }
    [MethodImpl(Inline)]
    static void Overwrite(int j,V value)
    {
        if(undoValue==null){undoValue=new V[8192];undoLayer=new ushort[8192];}
        A(undoLayer,undoSize)=(ushort)j;A(undoValue,undoSize++)=R(j);R(j)=value;
    }
    [MethodImpl(Hot)]
    static int Forbid(int j,V bit)
    {
        V old=R(j),next=old&~bit;
        if(!Nonzero(next))return 0;
        if(--changedLeft<0)return -1;
        Overwrite(j,next);
        // Keep the walk up to the nearest changed layer. On rollback
        // domains only grow, so valid prefix cells remain admissible.
        int cut=j<validPrefix&&!Can(j,A(route,j))?j:validPrefix;
        for(int k=j-1;k>=0;k--)
        {
            old=R(k);next=old&Spread(next);
            if(!Nonzero(next))return 0;
            if(old==next)break;
            if(--changedLeft<0)return -1;
            Overwrite(k,next);
            if(k<validPrefix&&!Can(k,A(route,k)))cut=k;
        }
        while(validPrefix>cut)A(visitedRound,A(route,--validPrefix))=0;
        return 1;
    }
    [MethodImpl(Hot)]
    static int ConflictWalk(int len)
    {
        int p=Witness(len,out int first,out int second);
        if(p==-1)return 1;
        if(p==-2)return 0;
        if(p<0||--conflictsLeft<0)return -1;
        V one=V.Zero;Unsafe.Add(ref Unsafe.As<V,ulong>(ref one),p>>6)=1UL<<p;
        V a=R(first),b=R(second);
        int before=undoSize;
        if(b!=one)
        {
            int r=Forbid(second,one);
            if(r>0)r=ConflictWalk(len);
            UndoTo(before);
            if(r!=0)return r;
        }
        if(a!=one)
        {
            int r=Forbid(first,one);
            if(r>0)r=ConflictWalk(len);
            UndoTo(before);
            if(r!=0)return r;
        }
        return 0;
    }
    [MethodImpl(Inline)]
    static int Gram(int a,int b,int c,int d)=>(a*10+b+(a==c?100:0))|((d*10+c+(d==b?100:0))<<8);
    [MethodImpl(Inline)]
    static int Probe(int a,int b,int c,int d,int e)=>(a*10+b+(a==c?100:0))|((e*10+d+(e==c?100:0))<<8)|(c<<16);

    static void InitIndex(out int[] index,out int[] need)
    {
        InitNeighbors(); InitTokens();
        index=new int[10000];
        for(int i=0;i<patterns.Length;i++)
        {
            int k=patterns[i],a=k/1000,b=k/100%10,c=k/10%10,d=k%10;
            index[k]=index[d*1000+c*100+b*10+a]=i+1;
            key[i]=Avx2.IsSupported?Gram(a,b,c,d):Code(a,b,c,d);
        }
        // Lookup offsets include a cache-line alignment correction.
        // Record exactly which special left halves will be queried.
        need=new int[100];
        if(Avx2.IsSupported) for(int j=0;j<key.Length;j++)
        {
            int k=key[j]&255;
            int block=(j/3)*4;
            quads[block]=(ushort)(hSkip+k*64);
            quads[block+1+j%3]=(ushort)(oSkip+(key[j]>>8)*64);
            if(k>=100)need[k-100]=1;
        }
    }
    static void Probes(int id,int off,int at,int m,int[] need)
    {
        int first,last;
        int seen=0;bool unique=m<=20;
        if(m<=20)
        {
            for(int j=off;j<at;j++)
            {
                int bit=1<<(digits[j]+10*(j&1));
                if((seen&bit)!=0){unique=false;break;}
                seen|=bit;
            }
        }
        simple[id]=unique;
        if(m==4)pivot[id]=Gram(digits[off],digits[off+1],digits[off+2],digits[off+3]);
        if(m>=5)
        {
            first=off+4;
            while(first+1<at&&(digits[first-3]==digits[first-1]||digits[first-4]==digits[first-2]||digits[first]==digits[first-2]))first++;
            pivot[id]=Probe(digits[first-4],digits[first-3],digits[first-2],digits[first-1],digits[first]);
            // For short words both slots refer to the same necessary
            // probe, allowing an unconditional pair of tests later.
            second[id]=pivot[id];
            if(m>=8)
            {
                last=at-1;
                while(last>first+3&&(digits[last-3]==digits[last-1]||digits[last-4]==digits[last-2]||digits[last]==digits[last-2]))last--;
                second[id]=Probe(digits[last-4],digits[last-3],digits[last-2],digits[last-1],digits[last]);
            }
        }
        if (Avx2.IsSupported && m>=4)
        {
            int a=pivot[id]&255,b=(pivot[id]>>8)&255;
            if(a>=100)need[a-100]=1;
            if(m>=5 && b>=100)need[b-100]=1;
            a=second[id]&255;b=(second[id]>>8)&255;
            if(a>=100)need[a-100]=1;
            if(b>=100)need[b-100]=1;
        }
    }
    [MethodImpl(Hot)]
    static void Precompute(int cells)
    {
        InitIndex(out int[] index,out int[] need);
        int[] cnt=new int[10];int chunk=1;
        for(int id=0;id<Cap;id++)
        {
            int off=id*Stride,at=off;
            if(id<2)digits[at++]=(byte)(id+1);
            else
            {
                // All unused high digits of preceding words are zero.
                // The sum of two digits plus carry lies in [0,19].
                int carry=0;
                for(int j=0;j<chunk;j++)
                {
                    int z=A(digits,off-Stride+j)+A(digits,off-Stride*2+j)+carry;
                    carry=(z+6)>>4;
                    A(digits,at++)=(byte)(z-10*carry);
                }
                if(carry!=0){A(digits,at++)=1;chunk++;}
            }
            int m=at-off;if(m>cells)break;
            nf=id+1;length[id]=m;
            Probes(id,off,at,m,need);
            Array.Clear(cnt);
            for(int j=off;j<at;j++)
            {
                cnt[digits[j]]++;
                if(j>=off+3)
                {
                    int d=digits[j],c=digits[j-1],b=digits[j-2],a=digits[j-3];
                    if(!Avx2.IsSupported)windows[j]=Code(a,b,c,d);
                    int ix=index[a*1000+b*100+c*10+d]-1;
                    if(ix>=0)
                    {
                        int ptr=((ix/3*8)+(1<<(ix%3)))*Words+(id>>6);
                        rejects[skip+ptr]|=1UL<<id;
                    }

                }
            }
            for(int d=0;d<10;d++)
                freq[((64*d+cnt[d])*Words)+(id>>6)]|=1UL<<id;
        }
        FinishIndex(need);
    }
    static void FinishIndex(int[] need)
    {
        for(int i=0;i<100;i++)if(need[i]!=0)special[nSpecial++]=i;
        for(int d=0;d<10;d++)for(int j=1;j<64;j++)
            for(int i=(d*64+j)*Words;i<(d*64+j+1)*Words;i++)freq[i]|=freq[i-Words];
        for(int x=0;x<ProbeCount/3;x++)for(int i=1;i<8;i++)
        {
            int a=(x*8+i)*Words,b=(x*8+(i&(i-1)))*Words,d=(x*8+(i&-i))*Words;
            for(int j=0;j<Words;j++)rejects[skip+a+j]=rejects[skip+b+j]|rejects[skip+d+j];
        }
    }

    [MethodImpl(Inline)] static int Num()
    {
        while(src[p]<=32)p++;
        int z=src[p++]-48;while(src[p]>32)z=z*10+src[p++]-48;return z;
    }
    // Each token stores decimal ASCII plus a space; the high byte is
    // its width. Successive writes overlap only beyond the current token.
    static readonly ulong[] tokens=new ulong[Cap+1];
    static void InitTokens()
    {
        for(int i=0;i<tokens.Length;i++)
        {
            int length=i<10?1:i<100?2:i<1000?3:4;
            uint chars=0x30303030U+(uint)(i/1000+(i/100%10<<8)+(i/10%10<<16)+(i%10<<24));
            tokens[i]=(chars>>(32-8*length))|(32UL<<(8*length))|((ulong)(length+1)<<56);
        }
    }
    [MethodImpl(Inline)]
    static void Put(int value)
    {
        ulong code=A(tokens,value);
        int width=(int)(code>>56);
        if(!BitConverter.IsLittleEndian)code=System.Buffers.Binary.BinaryPrimitives.ReverseEndianness(code);
        Unsafe.WriteUnaligned(ref A(dst,w),code);
        w+=width;
    }

    // The fingerprint selects one slot, not an answer. Verify the complete
    // raw grid including row separators before reusing a solved board.
    // On mostly distinct inputs, sample only one lookup in 64 after
    // the initial misses. A skipped lookup always solves the full grid.
    static int cacheCredit=68,cacheTick;
    static readonly int[] savedAt=new int[1024], span=new int[1024], dim=new int[1024];
    static readonly ushort[] memo=new ushort[1024*128];
    [MethodImpl(Hot)]
    static void Cached()
    {
        if(cacheCredit<=0&&(++cacheTick&63)!=0){Large();return;}
        int start=p,m=n*n;
        ulong h=Unsafe.ReadUnaligned<ulong>(ref A(src,start)) ^
            BitOperations.RotateLeft(Unsafe.ReadUnaligned<ulong>(ref A(src,start+m/2)),21) ^
            BitOperations.RotateLeft(Unsafe.ReadUnaligned<ulong>(ref A(src,start+m-8)),42);
        int slot=(int)((h*0x9E3779B97F4A7C15UL)>>54);
        int cnt=span[slot],at=slot*128;
        if(dim[slot]==n && p+cnt<=src.Length &&
           src.AsSpan(start,cnt).SequenceEqual(src.AsSpan(savedAt[slot],cnt)))
        {
            p+=cnt;
            cacheCredit=68;found=memo[at];
            for(int j=0;j<found;j++)hits[j]=memo[at+1+j];
            return;
        }
        if(cacheCredit>0)--cacheCredit;
        Large();
        if(found<128)
        {
            savedAt[slot]=start;span[slot]=p-start;dim[slot]=n;
            memo[at]=(ushort)found;
            for(int j=0;j<found;j++)memo[at+1+j]=(ushort)hits[j];
        }
    }

    [MethodImpl(Hot)]
    static void Main()
    {
        Stream input=null;int r=0;
        while(true)
        {
            if(r+16>=src.Length)Array.Resize(ref src,src.Length*2);
            int b=Read(ref input,r);if(b==0)break;r+=b;
        }
        int t=Num(),save=p,side=0;
        for(int i=0;i<t;i++)
        {
            int m=Num();side=Math.Max(side,m);if(side==20)break;
            for(int y=0;y<m;y++){while(src[p]<=32)p++;p+=m;}
        }
        p=save;Precompute(side*side);
        for(int i=0;i<t;i++)
        {
            n=Num();found=0;
            if(n<=7)Small();else if(n==8)Eight();else Cached();
            if(w+5*found+12>=dst.Length){Flush();w=0;}
            Put(found);
            for(int j=0;j<found;j++)Put(A(hits,j)+1);
            A(dst,w-1)=10;
        }
        Flush();
    }

    // For an undirected middle edge b-c, extend each end to any other
    // neighbor. The two outer cells are different by checkerboard color.
    // The tenth digit is an off-board sentinel: no legal word can ask for it.
    static readonly ushort[] next=new ushort[1100];
    static readonly int[] windows=Avx2.IsSupported?null:new int[Cap*Stride];
    [MethodImpl(Inline)]
    static int Code(int a,int b,int c,int d)=>(((10*b+c)*11+a)<<16)|(1<<d);
    [MethodImpl(Inline)]
    static bool Present(int k)=>(A(next,k>>16)&k)!=0;
    [MethodImpl(Inline)]
    static void Link(int u,int v,int a,int b,int c,int x,int y,int z)
    {
        int left=(10*u+v)*11,right=(10*v+u)*11;
        ushort q=(ushort)((1<<x)|(1<<y)|(1<<z));
        ushort r=(ushort)((1<<a)|(1<<b)|(1<<c));
        A(next,left+a)|=q;A(next,left+b)|=q;A(next,left+c)|=q;
        A(next,right+x)|=r;A(next,right+y)|=r;A(next,right+z)|=r;
    }
    [MethodImpl(Hot)]
    static void Edges()
    {
        Array.Clear(next);
        for(int y=1;y<=n;y++)
        {
            int m=y*21+y/3+1;
            int up=Up(m),down=Down(m),far=Down(down);
            for(int j=0;j<n;j++)
            {
                int i=m+j,a=A(board,i-1),b=A(board,i),c=A(board,i+1);
                int p=A(board,up+j),q=A(board,down+j);
                if(j+1<n)Link(b,c,a,p,q,A(board,i+2),A(board,up+j+1),A(board,down+j+1));
                if(y<n)Link(b,q,a,p,c,A(board,down+j-1),A(board,down+j+1),A(board,far+j));
            }
        }
    }
    [MethodImpl(Inline)]
    static bool Valid(int lo,int hi)
    {
        for(int i=hi;i>=lo;i--)if(!Present(A(windows,i)))return false;
        return true;
    }

    [MethodImpl(Hot)]
    static bool Path(int pos,int i,int step,int rem)
    {
        if(rem==1)return true;
        if(--limit<0)return false;
        int j=i+step,v=A(digits,j),a=Up(pos),b=Down(pos);
        A(board,pos)=10;
        bool ok=(A(board,pos+1)==v && Path(pos+1,j,step,rem-1))||
                (A(board,pos-1)==v && Path(pos-1,j,step,rem-1))||
                (A(board,a)==v && Path(a,j,step,rem-1))||
                (A(board,b)==v && Path(b,j,step,rem-1));
        A(board,pos)=A(digits,i);
        return ok;
    }
    [MethodImpl(Hot)]
    static bool Narrow(int id,int off,int len)
    {
        bool flip=count[digits[off]]>count[digits[off+len-1]];
        int start=flip?off+len-1:off,step=flip?-1:1;
        int d=digits[start];
        limit=len*9+80;
        for(int w=0;w<8;w++)for(ulong x=MLane(d,w);x!=0;x&=x-1)
        {
            if(Path(64*w+BitOperations.TrailingZeroCount(x),start,step,len))return true;
            if(limit<0)return Test(id,off,len);
        }
        return false;
    }

    static readonly ulong[] bits=new ulong[10], smallPath=new ulong[64];
    [MethodImpl(Inline)]
    static ulong Step(ulong x)=>(x<<1)|(x>>1)|(x<<8)|(x>>8);
    [MethodImpl(Hot)]
    static bool TinySearch(ulong options,int i,int len,ulong taken)
    {
        if(i+1==len)return options!=0;
        for(;options!=0;options&=options-1)
        {
            ulong t=options&(~options+1);
            ulong next=Step(t)&smallPath[i+1]&~taken;
            if(next!=0&&TinySearch(next,i+1,len,taken|t))return true;
        }
        return false;
    }
    [MethodImpl(Hot)]
    static void Small()
    {
        Array.Clear(bits);
        for(int y=0;y<n;y++)
        {
            while(src[p]<=32)p++;
            for(int j=0;j<n;j++)bits[src[p++]-48]|=1UL<<(y*8+j);
        }
        int words=Math.Min((nf+63)>>6,4);
        for(int j=0;j<words;j++)live[j]=ulong.MaxValue;
        for(int d=0;d<10;d++)
        {
            int k=(d*64+Math.Min(BitOperations.PopCount(bits[d]),63))*Words;
            for(int j=0;j<words;j++)live[j]&=freq[k+j];
        }
        for(int w=0;w<words;w++)for(ulong a=live[w];a!=0;a&=a-1)
        {
            int id=w*64+BitOperations.TrailingZeroCount(a),l=length[id],o=id*Stride;
            ulong x=smallPath[l-1]=bits[digits[o+l-1]];
            for(int j=l-2;j>=0&&x!=0;j--)x=smallPath[j]=Step(x)&bits[digits[o+j]];
            if(x!=0&&(simple[id]||TinySearch(x,0,l,0)))hits[found++]=id;
        }
    }

    [MethodImpl(Inline)]
    static void Rotate(V x, out V left,out V right)
    {
        if(Avx512F.IsSupported)
        {
            left=Avx512F.AlignRight64(x,x,7);
            right=Avx512F.AlignRight64(x,x,1);return;
        }
        if(Avx2.IsSupported)
        {
            var a=x.GetLower().AsByte();var b=x.GetUpper().AsByte();
            var c=Avx2.Permute2x128(b,a,0x21);var d=Avx2.Permute2x128(a,b,0x21);
            left=Vector512.Create(Avx2.AlignRight(a,c,8),Avx2.AlignRight(b,d,8)).AsUInt64();
            right=Vector512.Create(Avx2.AlignRight(d,a,8),Avx2.AlignRight(c,b,8)).AsUInt64();return;
        }
        left=Vector512.Create(x[7],x[0],x[1],x[2],x[3],x[4],x[5],x[6]);
        right=Vector512.Create(x[1],x[2],x[3],x[4],x[5],x[6],x[7],x[0]);
    }

    // Three rows of 21 bits per 64-bit lane; the empty column and the
    // extra bit in each lane prevent horizontal row-wrap.
    [MethodImpl(Inline)]
    static V Spread(V x)
    {
        Rotate(x,out var left,out var right);
        if(Avx512F.IsSupported)
            return Avx512F.TernaryLogic(x<<1,Vector512.ShiftRightLogical(x,1),x<<21,0xFE)|Avx512F.TernaryLogic(Vector512.ShiftRightLogical(x,21),Vector512.ShiftRightLogical(left,42),right<<42,0xFE);
        return ((x<<1)|(Vector512.ShiftRightLogical(x,1)))|((x<<21)|(Vector512.ShiftRightLogical(left,42)))|((Vector512.ShiftRightLogical(x,21))|(right<<42));
    }
    [MethodImpl(Inline)]
    static bool Nonzero(V x)=>Avx512F.IsSupported ? x!=V.Zero : (x.GetLower()|x.GetUpper())!=U.Zero;
    [MethodImpl(Inline)]
    static bool Match4(int k)=>!Avx2.IsSupported?Present(k):Nonzero(H(k&255)&O(k>>8));
    [MethodImpl(Inline)]
    static bool Match5(int k)=>Nonzero(H(k&255)&H((k>>8)&255)&M(k>>16));
    [MethodImpl(Inline)]
    static ref ulong Lane(V[] a,int i,int j)=>ref Unsafe.Add(ref Unsafe.As<V,ulong>(ref A(a,i)),j);
    [MethodImpl(Inline)]
    static bool Can(int j,int pos)=>((RLane(j,pos>>6)>>pos)&1)!=0;
    [MethodImpl(Inline)]
    static int Up(int i)=>i-21-((i&63)<21?1:0);
    [MethodImpl(Inline)]
    static int Down(int i)=>i+21+((i&63)>=42?1:0);

    [MethodImpl(Hot)]
    static int Masks()
    {
        if(prevShape!=n){Array.Fill(board,(byte)10);prevShape=n;}
        for(int y=1;y<=n;y++)
        {
            int start=y*21+y/3+1;
            while(src[p]<=32)p++;
            // n>=8. Two overlapping copies stay inside the current row.
            if(n>=16)
            {
                var off=Vector128.Create((byte)48);
                (Vector128.LoadUnsafe(ref A(src,p))-off).StoreUnsafe(ref A(board,start));
                (Vector128.LoadUnsafe(ref A(src,p+n-16))-off).StoreUnsafe(ref A(board,start+n-16));
            }
            else
            {
                var off=Vector64.Create((byte)48);
                (Vector64.LoadUnsafe(ref A(src,p))-off).StoreUnsafe(ref A(board,start));
                (Vector64.LoadUnsafe(ref A(src,p+n-8))-off).StoreUnsafe(ref A(board,start+n-8));
            }
            p+=n;
        }
        if(Avx512BW.IsSupported)
        {
            for(int j=0;j<8;j++)
            {
                var a=Vector512.LoadUnsafe(ref A(board,j<<6));
                for(int d=0;d<10;d++)
                    MLane(d,j)=Vector512.ExtractMostSignificantBits(Vector512.Equals(a,Vector512.Create((byte)d)));
            }
        }
        else if(Avx2.IsSupported)
        {
            for(int j=0;j<8;j++)
            {
                var a=Vector256.LoadUnsafe(ref A(board,j<<6));
                var b=Vector256.LoadUnsafe(ref A(board,(j<<6)+32));
                for(int d=0;d<10;d++)
                    MLane(d,j)=Vector256.ExtractMostSignificantBits(Vector256.Equals(a,Vector256.Create((byte)d)))|((ulong)Vector256.ExtractMostSignificantBits(Vector256.Equals(b,Vector256.Create((byte)d)))<<32);
            }
        }
        else
        {
            Array.Clear(mask);
            for(int i=0;i<512;i++)if(board[i]<10)MLane(board[i],i>>6)|=1UL<<i;
        }
        V a0=V.AllBitsSet,a1=a0,a2=a0,a3=a0;
        for(int d=0;d<10;d++)
        {
            int cnt=0;for(int z=0;z<8;z++)cnt+=BitOperations.PopCount(MLane(d,z));
            count[d]=cnt;
            int k=(d*64+Math.Min(cnt,63))*Words;
            a0&=Vector512.LoadUnsafe(ref A(freq,k));a1&=Vector512.LoadUnsafe(ref A(freq,k+8));
            a2&=Vector512.LoadUnsafe(ref A(freq,k+16));a3&=Vector512.LoadUnsafe(ref A(freq,k+24));
            V x=M(d);
            Rotate(x,out var left,out var right);
            V h=x<<1,b=Vector512.ShiftRightLogical(x,1),c=(x<<21)|(Vector512.ShiftRightLogical(left,42)),e=(Vector512.ShiftRightLogical(x,21))|(right<<42);
            Halo(d)=h|b|c|e; Twice(d)=((h|b)&(c|e))|(h&b)|(c&e);
        }
        a0.StoreUnsafe(ref A(live,0));a1.StoreUnsafe(ref A(live,8));a2.StoreUnsafe(ref A(live,16));a3.StoreUnsafe(ref A(live,24));
        int total=0;for(int j=0;j<Words;j++)total+=BitOperations.PopCount(live[j]);return total;
    }
    // Convert canonical Boolean results to 0/1 before shifting. This
    // avoids a pair of poorly predictable branches in each group of three.
    [MethodImpl(Inline)]
    static int Miss(int i)
    {
        bool missing=!Present(A(key,i));
        return Unsafe.As<bool,byte>(ref missing);
    }
    [MethodImpl(Hot)]
    static void Filter(int count)
    {
        if(!Avx2.IsSupported)Edges();
        else if(Avx512F.IsSupported) Halves();
        else {Halves256();Reject256(count);return;}
        int cap=Math.Min(ProbeCount,count<200?96:count<600?216:ProbeCount);
        V a0=V.Zero,a1=a0,a2=a0,a3=a0;
        ref V x=ref MemoryMarshal.GetArrayDataReference(half),y=ref MemoryMarshal.GetArrayDataReference(origin);

        ref ushort h=ref A(quads,1);
        ref ulong block=ref A(rejects,skip);
        for(int k=0;k<cap;k+=3)
        {
            V common=Unsafe.AddByteOffset(ref x,(IntPtr)(int)Unsafe.Add(ref h,-1));
            bool m0=(common&Unsafe.AddByteOffset(ref y,(IntPtr)(int)Unsafe.Add(ref h,0)))==V.Zero;
            bool m1=(common&Unsafe.AddByteOffset(ref y,(IntPtr)(int)Unsafe.Add(ref h,1)))==V.Zero;
            bool m2=(common&Unsafe.AddByteOffset(ref y,(IntPtr)(int)Unsafe.Add(ref h,2)))==V.Zero;
            int bad=Avx2.IsSupported?(Unsafe.As<bool,byte>(ref m0)<<0)|(Unsafe.As<bool,byte>(ref m1)<<1)|(Unsafe.As<bool,byte>(ref m2)<<2):(Miss(k+0)<<0)|(Miss(k+1)<<1)|(Miss(k+2)<<2);
            h=ref Unsafe.Add(ref h,4);
            ref ulong data=ref Unsafe.Add(ref block,bad*Words);
            block=ref Unsafe.Add(ref block,256);
            a0|=Vector512.LoadUnsafe(ref data);
            a1|=Vector512.LoadUnsafe(ref Unsafe.Add(ref data,8));
            a2|=Vector512.LoadUnsafe(ref Unsafe.Add(ref data,16));
            a3|=Vector512.LoadUnsafe(ref Unsafe.Add(ref data,24));
        }
        (Vector512.LoadUnsafe(ref A(live,0))&~a0).StoreUnsafe(ref A(live,0));
        (Vector512.LoadUnsafe(ref A(live,8))&~a1).StoreUnsafe(ref A(live,8));
        (Vector512.LoadUnsafe(ref A(live,16))&~a2).StoreUnsafe(ref A(live,16));
        (Vector512.LoadUnsafe(ref A(live,24))&~a3).StoreUnsafe(ref A(live,24));
    }
    [MethodImpl(Hot)]
    static void Halves()
    {
        for(int d=0;d<10;d++)
        {
            V x=Halo(d),y=Twice(d);
            for(int b=0;b<10;b++)
            {
                int k=d*10+b;
                V a=x&M(b),h=y&M(b);
                O(k)=a; O(k+100)=h;
                H(k)=Spread(a);
            }
        }
        for(int i=0;i<nSpecial;i++)
        {
            int j=A(special,i)+100;
            H(j)=Spread(O(j));
        }
    }

    // Two AVX2 registers hold the same eight lanes as one AVX-512
    // register. The shuffles exchange the cross-lane row neighbors.
    // Use explicit logical shifts: arithmetic shifts of 64-bit lanes
    // are not native AVX2 operations.
    [MethodImpl(Inline)]
    static void D256(U lo,U hi, ref V dest)
    {
        var a=lo.AsByte();var b=hi.AsByte();
        var c=Avx2.Permute2x128(b,a,0x21);var d=Avx2.Permute2x128(a,b,0x21);
        U l0=Avx2.AlignRight(a,c,8).AsUInt64(),l1=Avx2.AlignRight(b,d,8).AsUInt64();
        U r0=Avx2.AlignRight(d,a,8).AsUInt64(),r1=Avx2.AlignRight(c,b,8).AsUInt64();
        U p=(lo<<1)|(Vector256.ShiftRightLogical(lo,1))|(lo<<21)|(Vector256.ShiftRightLogical(lo,21))|(Vector256.ShiftRightLogical(l0,42))|(r0<<42);
        U q=(hi<<1)|(Vector256.ShiftRightLogical(hi,1))|(hi<<21)|(Vector256.ShiftRightLogical(hi,21))|(Vector256.ShiftRightLogical(l1,42))|(r1<<42);
        Unsafe.As<V,U>(ref dest)=p;
        Unsafe.Add(ref Unsafe.As<V,U>(ref dest),1)=q;
    }
    [MethodImpl(Hot)]
    static void Halves256()
    {
        for(int d=0;d<10;d++)
        {
            U l=Halo(d).GetLower(),h=Halo(d).GetUpper();
            U t=Twice(d).GetLower(),u=Twice(d).GetUpper();
            for(int b=0;b<10;b++)
            {
                int k=d*10+b;
                U x=M(b).GetLower(), y=M(b).GetUpper();
                O(k)=Vector512.Create(l&x,h&y);
                O(k+100)=Vector512.Create(t&x,u&y);
                D256(l&x,h&y,ref H(k));
            }
        }
        for(int i=0;i<nSpecial;i++)
        {
            int k=A(special,i)+100;
            D256(O(k).GetLower(),O(k).GetUpper(),ref H(k));
        }
    }
    [MethodImpl(Hot)]
    static void Reject256(int count)
    {
        int cap=Math.Min(ProbeCount,count<200?96:count<600?216:ProbeCount);
        U a0=U.Zero,a1=a0,a2=a0,a3=a0,a4=a0,a5=a0,a6=a0,a7=a0;
        ref ushort h=ref A(quads,1);
        ref ulong block=ref A(rejects,skip);
        for(int k=0;k<cap;k+=3)
        {
            ref U left=ref Unsafe.As<V,U>(ref Unsafe.AddByteOffset(ref MemoryMarshal.GetArrayDataReference(half),(IntPtr)(int)Unsafe.Add(ref h,-1)));
            U lo=left,hi=Unsafe.Add(ref left,1);
            ref V right=ref MemoryMarshal.GetArrayDataReference(origin);
            ref U y0=ref Unsafe.As<V,U>(ref Unsafe.AddByteOffset(ref right,(IntPtr)(int)Unsafe.Add(ref h,0)));
            bool m0=((lo&y0)|(hi&Unsafe.Add(ref y0,1)))==U.Zero;
            ref U y1=ref Unsafe.As<V,U>(ref Unsafe.AddByteOffset(ref right,(IntPtr)(int)Unsafe.Add(ref h,1)));
            bool m1=((lo&y1)|(hi&Unsafe.Add(ref y1,1)))==U.Zero;
            ref U y2=ref Unsafe.As<V,U>(ref Unsafe.AddByteOffset(ref right,(IntPtr)(int)Unsafe.Add(ref h,2)));
            bool m2=((lo&y2)|(hi&Unsafe.Add(ref y2,1)))==U.Zero;
            int bad=(Unsafe.As<bool,byte>(ref m0)<<0)|(Unsafe.As<bool,byte>(ref m1)<<1)|(Unsafe.As<bool,byte>(ref m2)<<2);
            h=ref Unsafe.Add(ref h,4);
            ref ulong data=ref Unsafe.Add(ref block,bad*Words);
            block=ref Unsafe.Add(ref block,256);
            a0|=Vector256.LoadUnsafe(ref Unsafe.Add(ref data,0));
            a1|=Vector256.LoadUnsafe(ref Unsafe.Add(ref data,4));
            a2|=Vector256.LoadUnsafe(ref Unsafe.Add(ref data,8));
            a3|=Vector256.LoadUnsafe(ref Unsafe.Add(ref data,12));
            a4|=Vector256.LoadUnsafe(ref Unsafe.Add(ref data,16));
            a5|=Vector256.LoadUnsafe(ref Unsafe.Add(ref data,20));
            a6|=Vector256.LoadUnsafe(ref Unsafe.Add(ref data,24));
            a7|=Vector256.LoadUnsafe(ref Unsafe.Add(ref data,28));
        }
        (Vector256.LoadUnsafe(ref A(live,0))&~a0).StoreUnsafe(ref A(live,0));
        (Vector256.LoadUnsafe(ref A(live,4))&~a1).StoreUnsafe(ref A(live,4));
        (Vector256.LoadUnsafe(ref A(live,8))&~a2).StoreUnsafe(ref A(live,8));
        (Vector256.LoadUnsafe(ref A(live,12))&~a3).StoreUnsafe(ref A(live,12));
        (Vector256.LoadUnsafe(ref A(live,16))&~a4).StoreUnsafe(ref A(live,16));
        (Vector256.LoadUnsafe(ref A(live,20))&~a5).StoreUnsafe(ref A(live,20));
        (Vector256.LoadUnsafe(ref A(live,24))&~a6).StoreUnsafe(ref A(live,24));
        (Vector256.LoadUnsafe(ref A(live,28))&~a7).StoreUnsafe(ref A(live,28));
    }

    [MethodImpl(Hot)]
    static void Large()
    {
        int total=Masks();
        bool filtering=activeHalves=total>64;
        if(filtering)Filter(total);
        int countFound=0;
        for(int w=0;w<Words;w++)for(ulong a=live[w];a!=0;a&=a-1)
        {
            int id=w*64+BitOperations.TrailingZeroCount(a),m=length[id],o=id*Stride;
            if(m<=3)
            {
                bool ok=m==1 || (m==2?Nonzero(M(digits[o])&Halo(digits[o+1])):
                    Nonzero(Halo(digits[o])&M(digits[o+1])&Halo(digits[o+2])));
                A(hits,countFound)=id;countFound+=Unsafe.As<bool,byte>(ref ok);
                continue;
            }
            if(!Avx2.IsSupported)
            {
                if(filtering&&!Valid(o+3,o+m-1))continue;
                if((filtering&&m==4)||Narrow(id,o,m))A(hits,countFound++)=id;
                continue;
            }
            if(filtering)
            {
                if(m==4){bool four=Match4(A(pivot,id));A(hits,countFound)=id;countFound+=Unsafe.As<bool,byte>(ref four);continue;}
                if(!(Match5(pivot[id]) & Match5(second[id])))continue;
                if(m==5&&simple[id]){A(hits,countFound++)=id;continue;}
            }
            if(Test(id,o,m))A(hits,countFound++)=id;
        }
        found=countFound;
    }

    static int stop;static bool activeHalves;
    [MethodImpl(Hot)]
    static bool Trail(int j,int p)
    {
        if(j==stop)return true;
        if(--limit<0)return false;
        int now=walkRound,loc=(p>>3)-3;
        ulong next=ReachAt(j+1,loc)&A(window,p);
        A(visitedRound,p)=now;
        for(;next!=0;next&=next-1)
        {
            int q=(loc<<3)+BitOperations.TrailingZeroCount(next);
            if(A(visitedRound,q)!=now && Trail(j+1,q))return true;
        }
        A(visitedRound,p)=0;
        return false;
    }
    [MethodImpl(Inline)]
    static bool Singleton(V x)
    {
        if(Avx512DQ.IsSupported)
        {
            uint z=255u^(uint)Vector512.ExtractMostSignificantBits(Vector512.Equals(x,V.Zero));
            return BitOperations.IsPow2(z)&&!Nonzero(x&(x-V.One));
        }
        if(Avx2.IsSupported)
        {
            uint z=255u^((uint)Avx.MoveMask(Avx2.CompareEqual(x.GetLower().AsInt64(),Vector256<long>.Zero).AsDouble())|
                       ((uint)Avx.MoveMask(Avx2.CompareEqual(x.GetUpper().AsInt64(),Vector256<long>.Zero).AsDouble())<<4));
            return BitOperations.IsPow2(z)&&!Nonzero(x&(x-V.One));
        }
        return One(x,out _);
    }
    [MethodImpl(Inline)]
    static void Four(V x,out V a,out V b,out V c,out V d)
    {
        Rotate(x,out var left,out var right);
        a=x<<1;b=Vector512.ShiftRightLogical(x,1);
        c=(x<<21)|(Vector512.ShiftRightLogical(left,42));
        d=Vector512.ShiftRightLogical(x,21)|(right<<42);
    }
    [MethodImpl(Inline)]
    static V NoBounce(V far,V middle)
    {
        Four(far,out V a,out V b,out V c,out V d);
        V h=c|d,v=a|b;
        V e=middle&(a|h),f=middle&(b|h),u=middle&(v|c),w=middle&(v|d);
        Rotate(u,out V left,out _);
        Rotate(w,out _,out V right);
        return (e<<1)|Vector512.ShiftRightLogical(f,1)|
            (u<<21)|Vector512.ShiftRightLogical(left,42)|Vector512.ShiftRightLogical(w,21)|(right<<42);
    }
    // Fast positive certificate: test monotone walks across consecutive
    // horizontal strips. Rows never repeat, and all compared intervals
    // stay in their row. Other geometries continue with the exact solver.
    [MethodImpl(Inline)]
    static ulong Line(byte[] grid,int start,int dx)
    {
        if(dx>0)return Unsafe.ReadUnaligned<ulong>(ref A(grid,start));
        ulong a=Unsafe.ReadUnaligned<ulong>(ref A(grid,start-7));
        return System.Buffers.Binary.BinaryPrimitives.ReverseEndianness(a);
    }
    [MethodImpl(Hot)]
    static bool Across(byte[] grid,int ptr,int from,int left,int dx,int dy,int width)
    {
        while(true)
        {
            int take=Math.Min(left,width),i=0;
            while(i+8<=take)
            {
                if(Line(grid,ptr+i*dx,dx)!=Unsafe.ReadUnaligned<ulong>(ref A(digits,from+i)))return false;
                i+=8;
            }
            if(i<take)
            {
                if(take>=8)
                {
                    if(Line(grid,ptr+(take-8)*dx,dx)!=Unsafe.ReadUnaligned<ulong>(ref A(digits,from+take-8)))return false;
                }
                else for(;i<take;i++)if(A(grid,ptr+i*dx)!=A(digits,from+i))return false;
            }
            left-=take;if(left==0)return true;
            from+=take;ptr+=(take-1)*dx;dx=-dx;
            ptr=dy<0?Up(ptr):Down(ptr);width=n;
            if(A(grid,ptr)!=A(digits,from))return false;
        }
    }
    [MethodImpl(Hot)]
    static bool Along(int x,int y,int from,int left,int dx,int dy)
    {
        while(true)
        {
            int take=Math.Min(left,dy>0?n+1-y:y);
            int i=0;
            for(;i<take;i++)
            {
                if(A(board,x+21*y+y/3)!=A(digits,from+i))return false;
                y+=dy;
            }
            left-=take;if(left==0)return true;
            x+=dx;if((uint)(x-1)>=(uint)n)return false;
            y-=dy;dy=-dy;from+=take;
        }
    }
    static int straightCredit=24,straightTick;
    [MethodImpl(Hot)]
    static bool Strips(int off,int len)
    {
        int g=A(digits,off+1);
        V locations=H(A(digits,off+5)*10+A(digits,off+4))&M(A(digits,off+3));
        for(int j=2;j>=0;j--)locations=Spread(locations)&M(A(digits,off+j));
        for(int z=0;z<8;z++)
        {
            ulong b=Unsafe.Add(ref Unsafe.As<V,ulong>(ref locations),z);
            for(;b!=0;b&=b-1)
            {
                int p=(z<<6)+BitOperations.TrailingZeroCount(b);
                int x=(p&63)%21,y=(p>>6)*3+(p&63)/21;
                if((x==n||A(board,p+1)==g)&&(Across(board,p,off,len,1,1,n+1-x)||Across(board,p,off,len,1,-1,n+1-x)))return true;
                if((x==1||A(board,p-1)==g)&&(Across(board,p,off,len,-1,1,x)||Across(board,p,off,len,-1,-1,x)))return true;
                if((y==n||A(board,Down(p))==g)&&(Along(x,y,off,len,1,1)||Along(x,y,off,len,-1,1)))return true;
                if((y==1||A(board,Up(p))==g)&&(Along(x,y,off,len,1,-1)||Along(x,y,off,len,-1,-1)))return true;
            }
        }
        return false;
    }
    [MethodImpl(Hot)]
    static bool Test(int id,int off,int len)
    {
        if(len>=10&&activeHalves&&n>8&&Avx2.IsSupported&&BitConverter.IsLittleEndian&&
           (straightCredit>0||(++straightTick&63)==0))
        {
            if(Strips(off,len)){straightCredit=24;return true;}
            --straightCredit;
        }
        // Grow the suffix masks from the low decimal digit, then recover
        // a witness from the high digit. This direction is fixed.
        int ix=off;
        V a=M(A(digits,ix));
        stop=len-1;
        R(stop)=a;
        ref V layer=ref R(stop);ref V basis=ref M(0);
        for(int j=len-2;j>=0;j--)
        {
            a=Spread(a)&Unsafe.Add(ref basis,(int)A(digits,++ix));
            if(!Nonzero(a))return false;
            layer=ref Unsafe.Subtract(ref layer,1);layer=a;
        }
        if(simple[id])return true;
        if(len>=16)
        {
            NewRound();validPrefix=0;
            conflictsLeft=len>=23?104:6;
            changedLeft=250+len*14;
            int result=ConflictWalk(len);
            if(result>=0)return result==1;
            if(len>=23)return Exact(len);
        }
        NewRound();limit=len*5+64;
        for(int z=0;z<8;z++)for(ulong x=RLane(0,z);x!=0;x&=x-1)
        {
            int p=(z<<6)+BitOperations.TrailingZeroCount(x);
            if(Trail(0,p))return true;
            if(limit<0)return Exact(len);
        }
        return false;
    }

    // Exact fallback. A reason is a subset of the occupied cells which
    // alone blocks every continuation from (layer,cell). Unlike hashing
    // a path, these certificates are reusable across unrelated prefixes.
    static V[] original,why;
    static int[] stamp;
    static int round;
    static V checks;
    static bool One(V a,out int p)
    {
        p=-1;ref ulong b=ref Unsafe.As<V,ulong>(ref a);
        for(int i=0;i<8;i++)
        {
            ulong x=Unsafe.Add(ref b,i);
            if(x==0)continue;
            if(p>=0||(x&(x-1))!=0)return false;
            p=(i<<6)+BitOperations.TrailingZeroCount(x);
        }
        return p>=0;
    }
    [MethodImpl(Hot)]
    static bool Tighten(int len)
    {
        V forced=V.Zero;
        Span<byte> wasSingle=stackalloc byte[400];wasSingle[..len].Clear();
        bool changed;
        do
        {
            changed=false;
            V single=V.Zero;
            for(int i=0;i<len;i++)
            {
                V x=R(i);
                if(i!=0)x&=Spread(R(i-1));
                if(wasSingle[i]==0)x&=~forced;
                if(!Nonzero(x))return false;
                if(x!=R(i)){changed=true;R(i)=x;}
                if(Singleton(x))
                {
                    wasSingle[i]=1;
                    if(Nonzero(x&single))return false;
                    single|=x;
                }
            }
            forced=single;
            for(int i=len-2;i>=0;i--)
            {
                V x=R(i)&Spread(R(i+1));
                if(!Nonzero(x))return false;
                if(x!=R(i)){changed=true;R(i)=x;}
            }
        }while(changed);
        return true;
    }
    static int[] assigned,seen;
    static int searchId;
    static bool Assign(int layer)
    {
        for(int i=0;i<8;i++)for(ulong x=RLane(layer,i);x!=0;x&=x-1)
        {
            int p=64*i+BitOperations.TrailingZeroCount(x);
            if(seen[p]==searchId)continue;
            seen[p]=searchId;
            if(assigned[p]<0||Assign(assigned[p])){assigned[p]=layer;return true;}
        }
        return false;
    }
    static bool Match(int len)
    {
        Array.Fill(assigned,-1);
        for(int j=0;j<len;j++){searchId++;if(!Assign(j))return false;}
        return true;
    }
    [MethodImpl(Hot)]
    static bool Branch(int j,int cell,V prefix,out V reason)
    {
        reason=V.Zero;if(j==stop)return true;
        int key=(j<<9)+cell;
        if(stamp[key]==round&&!Nonzero(why[key]&~prefix)){reason=why[key];return false;}
        V bit=V.Zero;Unsafe.Add(ref Unsafe.As<V,ulong>(ref bit),cell>>6)=1UL<<cell;
        V all=Spread(bit)&R(j+1);
        V bad=all&prefix;
        if((j&7)==0&&stop-j>5)
        {
            V path=all,culprits=bad;
            for(int k=j+1;k<=stop;k++)
            {
                if(k>j+1)path=Spread(path)&R(k);
                culprits|=path&prefix;
                path&=~prefix;
                if(!Nonzero(path)){reason=why[key]=culprits;stamp[key]=round;return false;}
            }
        }
        V allowed=all&~prefix;
        for(int k=0;k<8;k++)
        {
            ulong x=Unsafe.Add(ref Unsafe.As<V,ulong>(ref allowed),k);
            for(;x!=0;x&=x-1)
            {
                int next=k*64+BitOperations.TrailingZeroCount(x);
                V choice=V.Zero;
                Unsafe.Add(ref Unsafe.As<V,ulong>(ref choice),k)=1UL<<next;
                if(Branch(j+1,next,prefix|choice,out V sub))return true;
                bad|=sub&~choice;
            }
        }
        reason=why[key]=bad;stamp[key]=round;return false;
    }
    // Every match is a bijection on its used cells. In the directed
    // alternating graph, a new variable/cell edge is supportable iff it
    // closes a cycle or its destination can reach an as-yet unused cell.
    // Groups of one digit (fixed board parity) are independent.
    static readonly byte[] compactCell=new byte[512], compactLayer=new byte[400];
    static readonly ushort[] chosenCell=new ushort[400], cellList=new ushort[64], layerList=new ushort[400];
    static readonly ulong[] transitive=new ulong[64], localDomain=new ulong[400];
    static readonly V[] byDigit=new V[10];
    static bool Support(int len,out bool changed)
    {
        changed=false;
        Array.Clear(byDigit);
        for(int j=0;j<len;j++)
        {
            int pos=FirstCell(R(j));
            int d=A(board,pos);
            A(byDigit,d)|=R(j);
            // For a fixed parity, layer-to-digit can be obtained from any cell.
            A(compactLayer,j)=(byte)d;
        }
        for(int p=0;p<512;p++)if(assigned[p]>=0)A(chosenCell,assigned[p])=(ushort)p;
        for(int d=0;d<10;d++)
        {
            ref V v=ref A(byDigit,d);int k=0;
            for(int w=0;w<8;w++)for(ulong a=Unsafe.Add(ref Unsafe.As<V,ulong>(ref v),w);a!=0;a&=a-1)
            {
                if(k>=64){k=65;break;}
                int p=64*w+BitOperations.TrailingZeroCount(a);
                A(compactCell,p)=(byte)k;A(cellList,k++)=(ushort)p;
            }
            if(k<2||k>64)continue;
            // Each connected group still needs its directly assigned cells.
            int layers=0;ulong used=0;
            for(int i=0;i<k;i++)A(transitive,i)=1UL<<i;
            for(int j=0;j<len;j++)if(A(compactLayer,j)==d)
            {
                ulong x=0;
                for(int w=0;w<8;w++)for(ulong z=RLane(j,w);z!=0;z&=z-1)
                    x|=1UL<<A(compactCell,64*w+BitOperations.TrailingZeroCount(z));
                A(layerList,layers++)=(ushort)j;
                A(localDomain,j)=x;
                int u=A(compactCell,A(chosenCell,j));A(transitive,u)=x;
                used|=1UL<<u;
            }
            ulong free=k==64?~used:((1UL<<k)-1)&~used;
            ulong allowedish=0;
            for(int mid=0;mid<k;mid++)
            {
                ulong bit=1UL<<mid, suffix=A(transitive,mid);
                for(int i=0;i<k;i++)if((A(transitive,i)&bit)!=0)A(transitive,i)|=suffix;
            }
            for(int i=0;i<k;i++)if((A(transitive,i)&free)!=0)allowedish|=1UL<<i;
            for(int i=0;i<layers;i++)
            {
                int j=A(layerList,i),match=A(compactCell,A(chosenCell,j));
                ulong x=A(localDomain,j),reject=0;
                for(ulong z=x&~allowedish;z!=0;z&=z-1)
                {
                    int q=BitOperations.TrailingZeroCount(z);
                    if(((A(transitive,q)>>match)&1)==0)reject|=1UL<<q;
                }
                if(reject!=0)
                {
                    changed=true;
                    for(;reject!=0;reject&=reject-1)
                    {
                        int p=A(cellList,BitOperations.TrailingZeroCount(reject));
                        RLane(j,p>>6)&=~(1UL<<p);
                    }
                }
            }
        }
        return !changed||Tighten(len);
    }
    [MethodImpl(Inline)]
    static int FirstCell(V v)
    {
        for(int i=0;i<8;i++){ulong a=Unsafe.Add(ref Unsafe.As<V,ulong>(ref v),i);if(a!=0)return i*64+BitOperations.TrailingZeroCount(a);}
        return -1;
    }
    // A vertex that occurs in only one layer never needs a visited bit.
    // Reuse a color only after the last possible occurrence of its owner.
    // Routes remember a certificate in the active set at *their* layer.
    const int SparseCap=Cap*12+1536;
    static ushort[] nodeAt, cellAt;
    static ulong[] moveAt, colorAt, reasonAt;
    static int[] markAt;
    static readonly int[] firstAt=new int[512], lastAt=new int[512], startAt=new int[401];
    static readonly ulong[] colors=new ulong[512], expire=new ulong[401], keep=new ulong[401];
    static readonly bool[] freeSuffix=new bool[401];
    [MethodImpl(Hot)]
    static bool Compress(int len)
    {
        Array.Fill(firstAt,-1);Array.Clear(expire);Array.Clear(colors);
        int k=1; V seen=V.Zero;bool free=true;
        for(int j=len-1;j>=0;j--)
        {
            A(freeSuffix,j)=free;
            free&=!Nonzero(seen&R(j));seen|=R(j);
            for(int w=0;w<8;w++)for(ulong a=RLane(j,w);a!=0;a&=a-1)
            {
                int p=64*w+BitOperations.TrailingZeroCount(a);
                if(A(firstAt,p)<0)A(lastAt,p)=j;
                A(firstAt,p)=j;
            }
        }
        ulong active=0;
        for(int j=0;j<len;j++)
        {
            A(startAt,j)=k;
            for(int w=0;w<8;w++)for(ulong a=RLane(j,w);a!=0;a&=a-1)
            {
                if(k==SparseCap)return false;
                int p=64*w+BitOperations.TrailingZeroCount(a);
                int last=A(lastAt,p);
                if(A(firstAt,p)==j&&last>j)
                {
                    ulong avail=~active;if(avail==0)return false;
                    ulong bit=avail&(~avail+1);
                    A(colors,p)=bit;active|=bit;A(expire,last)|=bit;
                }
                A(nodeAt,512*j+p)=(ushort)k;
                A(cellAt,k)=(ushort)p;A(colorAt,k++)=A(colors,p);
            }
            active&=~A(expire,j);A(keep,j)=active;
        }
        A(startAt,len)=k;
        for(int j=0;j<len-1;j++)
        {
            int next=512*(j+1);
            for(int i=A(startAt,j);i<A(startAt,j+1);i++)
            {
                int p=A(cellAt,i),up=Up(p),down=Down(p);
                ulong move=0;
                if(Can(j+1,p+1))move=A(nodeAt,next+p+1);
                if(Can(j+1,p-1))move=(move<<16)|A(nodeAt,next+p-1);
                if(Can(j+1,up))move=(move<<16)|A(nodeAt,next+up);
                if(Can(j+1,down))move=(move<<16)|A(nodeAt,next+down);
                A(moveAt,i)=move;
            }
        }
        return true;
    }
    [MethodImpl(Hot)]
    static bool SparseBranch(int j,int id,ulong prefix,out ulong reason)
    {
        reason=0;
        if(j==stop||(prefix==0&&A(freeSuffix,j)))return true;
        if(--limit<0)return false;
        int previous=A(markAt,id);
        if(previous==round&&((reason=A(reasonAt,id))&~prefix)==0)return false;
        reason=0;ulong bad=0,liveBits=A(keep,j+1),edges=A(moveAt,id);
        for(;edges!=0;edges>>=16)
        {
            int v=(ushort)edges;ulong bit=A(colorAt,v);
            if((prefix&bit)!=0){bad|=bit;continue;}
            if(SparseBranch(j+1,v,(prefix|bit)&liveBits,out ulong child))return true;
            if(limit<0)return false;
            bad|=child&prefix&~bit;
        }
        reason=A(reasonAt,id)=bad;A(markAt,id)=round;
        return false;
    }
    static int Compressed(int len,int fuel)
    {
        if(nodeAt==null)
        {
            nodeAt=new ushort[400*512];cellAt=new ushort[SparseCap];
            moveAt=new ulong[SparseCap];colorAt=new ulong[SparseCap];reasonAt=new ulong[SparseCap];markAt=new int[SparseCap];
        }
        if(!Compress(len))return -1;
        limit=fuel;
        for(int k=1;k<A(startAt,1);k++)
        {
            if(SparseBranch(0,k,A(colorAt,k)&A(keep,0),out _))return 1;
            if(limit<0)return -1;
        }
        return 0;
    }
    [MethodImpl(Hot)]
    static bool PruneDetours(int len)
    {
        if(len<5)return true;
        Span<int> symbol=stackalloc int[400];
        for(int j=0;j<len;j++)symbol[j]=A(board,FirstCell(R(j)));
        for(int j=len-3;j>=0;j--)
        {
            if(symbol[j]==symbol[j+2])
            {
                V a=R(j)&NoBounce(R(j+2),R(j+1));
                if(!Nonzero(a))return false;
                R(j)=a;
            }
        }
        for(int j=2;j<len;j++)
        {
            if(symbol[j]==symbol[j-2])
            {
                V a=R(j)&NoBounce(R(j-2),R(j-1));
                if(!Nonzero(a))return false;
                R(j)=a;
            }
        }
        return true;
    }
    static int Pops(V x)
    {
        int c=0;
        for(int w=0;w<8;w++)c+=BitOperations.PopCount(Unsafe.Add(ref Unsafe.As<V,ulong>(ref x),w));
        return c;
    }
    static bool Exact(int len)
    {
        if(original==null)
        {
            original=new V[400];
            assigned=new int[512];seen=new int[512];
            for(int y=1;y<=20;y++)for(int x=1;x<=20;x++)if(((x+y)&1)==0)
            {
                int pos=y*21+y/3+x;
                Unsafe.Add(ref Unsafe.As<V,ulong>(ref checks),pos>>6)|=1UL<<pos;
            }
        }
        MemoryMarshal.CreateSpan(ref R(0),len).CopyTo(original);
        for(int parity=0;parity<2;parity++)
        {
            V parityMask=parity==0?checks:~checks;
            if(!Nonzero(original[0]&parityMask))continue;
            for(int j=0;j<len;j++)R(j)=original[j]&((j&1)==0?parityMask:~parityMask);
            bool lacking=false;
            for(int j=0;j<len;j++)if(!Nonzero(R(j))){lacking=true;break;}
            if(lacking||!PruneDetours(len)||!Tighten(len))continue;
            if(Pops(R(0))>Pops(R(len-1)))MemoryMarshal.CreateSpan(ref R(0),len).Reverse();
            round++;
            int compressed=Compressed(len,600+len*8);
            if(compressed>=0){if(compressed==1)return true;continue;}
            if(!Match(len)||(len>=8&&!Support(len,out _)))continue;
            round++;
            compressed=Compressed(len,16000+len*150);
            if(compressed>=0){if(compressed==1)return true;continue;}
            if(why==null){why=new V[400*512];stamp=new int[400*512];}
            for(int i=0;i<8;i++)for(ulong z=RLane(0,i);z!=0;z&=z-1)
            {
                int p=64*i+BitOperations.TrailingZeroCount(z);
                V bit=V.Zero;Unsafe.Add(ref Unsafe.As<V,ulong>(ref bit),i)=1UL<<p;
                if(Branch(0,p,bit,out _))return true;
            }
        }
        return false;
    }
}
