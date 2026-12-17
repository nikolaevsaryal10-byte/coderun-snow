// CodeRun Snow #5, v19. C# 8 on .NET SDK 8.0.105.
// A positive run certificate compares every digit on a non-repeating
// strip traversal; a miss always falls through to the general solver.
// When a layered walk hits a conflict we split on excluding that cell
// at either of its two layers. Propagate changes only as far as necessary,
// then reuse the longest prefix still present in the new domains.
// Budgets switch algorithms, never decide an answer. Least-significant
// digits come first. Linux read/write are for standard streams only.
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
    // than 59 times in any of them, so frequency counts can saturate at 127.
    const int Cap=1920,Stride=400,Words=32,ProbeCount=384;
    static readonly byte[] digits=new byte[Cap*Stride];
    static readonly int[] length=new int[Cap], count=new int[10], hits=new int[Cap];
    static readonly bool[] simple=new bool[Cap];
    static readonly int[] pivot=new int[Cap],second=new int[Cap];
    static readonly byte[] board=new byte[512];
    static readonly V[] mask=new V[10], halo=new V[10], twice=new V[10], half=new V[200], origin=new V[200], reach=new V[400];
    static readonly ulong[] live=new ulong[Words], freq=new ulong[10*128*Words];
    static readonly int[] special=new int[100]; static int nSpecial;
    static readonly ushort[] keyA = new ushort[ProbeCount], keyB = new ushort[ProbeCount];
    static readonly int[] key=new int[ProbeCount];
    static readonly ulong[] rejects=new ulong[ProbeCount/3*8*Words];
    static readonly ulong[] used=new ulong[8];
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

    // Reversal-equivalent 4-grams from the Fibonacci words of length <=400,
    // greedily ranked by uncovered words and expected absence in a square.
    // They are only necessary conditions, never a source of final answers.
    static readonly int[] patterns=new int[]{
        2828,4545,2127,6769,5559,303,373,4256,706,5256,434,6669,201,1171,1919,3646,
        1615,6568,1383,1019,2727,585,676,1161,909,1213,1363,7978,505,3767,6666,7969,
        4224,4048,1,2323,3939,106,2026,521,904,4447,3539,2724,571,806,1875,3434,
        3078,2898,7189,703,1418,1112,6266,828,2585,1818,6366,4087,1318,2326,2494,838,
        4894,4169,607,3464,4247,797,1595,7077,6979,2949,5919,1791,3737,2049,3834,212,
        1088,4185,7577,1519,2123,5507,7838,1439,7949,6267,2969,1077,3438,4118,1014,4505,
        7778,1972,6867,5245,4484,3238,5388,2613,413,6768,4309,1215,4494,5658,1613,929,
        2253,7997,2818,4139,1232,6269,3075,6809,1781,7297,3549,205,7849,1986,2774,4969,
        6467,6169,802,1807,1636,2457,1039,3234,6268,1085,196,4137,3415,3057,10,1485,
        3204,924,4595,6188,3965,4755,2267,7948,473,4197,1673,3039,5169,35,89,8489,
        3999,8189,1313,1792,7028,6009,4728,1766,5757,2715,2225,365,845,2415,3593,1989,
        536,3717,874,2069,908,2645,5057,4676,8289,1111,1514,1045,338,598,392,7298,
        5385,3094,1505,353,2504,99,2643,1512,2178,2075,2578,805,2574,8008,4787,355,
        2043,6829,1016,3985,6838,1964,1187,2307,2053,643,68,343,4939,7999,5657,2128,
        1322,3449,4546,2459,7008,2096,2223,4807,2334,8079,1903,2098,3359,926,404,1393,
        4229,3343,776,11,3178,4917,3566,747,2193,419,3639,2616,7,3815,471,1125,
        375,2027,5868,7798,821,5748,3859,7187,238,1434,7248,2274,4846,994,2036,1629,
        1433,3258,1719,956,7777,5708,5986,8458,824,2768,8809,1408,103,1618,2529,141,
        2258,3788,1305,8018,7239,4746,1842,387,1044,518,3937,4356,220,3228,6707,209,
        2704,1217,5299,686,260,817,4578,7027,7939,496,7528,1252,6677,9249,7229,50,
        1884,3806,3295,6418,1976,4979,6276,3995,880,3035,1176,6757,1056,9789,1836,4626,
        2064,4919,713,3835,8309,1454,295,584,707,363,3279,402,2926,3217,102,1999,
        3818,1612,2187,1104,3049,6209,6557,3278,3366,711,873,6257,2445,3908,1258,4848,
        6798,7889,1569,1164,4024,4334,5099,3018,7819,1188,7167,5937,1406,3817,250,2915,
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
            int k=(d*128+BitOperations.PopCount(bits[d]))*Words;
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
    static readonly ulong[] laneNeighbors=new ulong[512];
    static readonly short[] neighborOther=new short[512];
    static readonly ushort[] visitedLayer=new ushort[512];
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
            int p=y*21+y/3+x,u=Up(p),d=Down(p),lane=p>>6;
            ulong a=(1UL<<(p-1))|(1UL<<(p+1));int other=-1;
            if((u>>6)==lane)a|=1UL<<u;else other=u;
            if((d>>6)==lane)a|=1UL<<d;else other=d;
            A(laneNeighbors,p)=a;A(neighborOther,p)=(short)other;
        }
    }
    [MethodImpl(Hot)]
    static int Witness(int len,out int first,out int second)
    {
        int p,now=walkRound;
        first=second=0;
        if(validPrefix==0)
        {
            p=FirstCell(A(reach,0));if(p<0)return -2;
            A(visitedRound,p)=now;A(visitedLayer,p)=0;
            A(route,0)=(ushort)p;validPrefix=1;
        }
        else p=A(route,validPrefix-1);
        for(int j=validPrefix;j<len;j++)
        {
            int lane=p>>6,q=-1,repeat=-1;
            ulong next=Lane(reach,j,lane)&A(laneNeighbors,p);
            for(;next!=0;next&=next-1)
            {
                int v=64*lane+BitOperations.TrailingZeroCount(next);
                if(A(visitedRound,v)!=now){q=v;break;}
                repeat=v;
            }
            if(q<0)
            {
                int w=A(neighborOther,p);
                if(w>=0&&Can(j,w))
                {
                    if(A(visitedRound,w)!=now)q=w;
                    else repeat=w;
                }
                if(q<0)
                {
                    // -2 means no first-layer candidate; -3 requests
                    // the existing exact solver on a non-tight domain.
                    if(repeat<0)return -3;
                    validPrefix=j;first=A(visitedLayer,repeat);second=j;return repeat;
                }
            }
            p=q;A(visitedLayer,p)=(ushort)j;A(visitedRound,p)=now;
            A(route,j)=(ushort)p;
        }
        return -1;
    }
    [MethodImpl(Inline)]
    static void UndoTo(int before)
    {
        while(undoSize>before)
        {
            --undoSize;A(reach,A(undoLayer,undoSize))=A(undoValue,undoSize);
        }
    }
    [MethodImpl(Inline)]
    static void Overwrite(int j,V value)
    {
        if(undoValue==null){undoValue=new V[8192];undoLayer=new ushort[8192];}
        A(undoLayer,undoSize)=(ushort)j;A(undoValue,undoSize++)=A(reach,j);A(reach,j)=value;
    }
    [MethodImpl(Hot)]
    static int Forbid(int j,V bit)
    {
        V old=A(reach,j),next=old&~bit;
        if(!Nonzero(next))return 0;
        if(--changedLeft<0)return -1;
        Overwrite(j,next);
        // Trim only at a deleted *chosen* cell, not a deleted alternative.
        // On rollback domains grow, so the retained prefix stays admissible.
        int cut=j<validPrefix&&!Can(j,A(route,j))?j:validPrefix;
        for(int k=j-1;k>=0;k--)
        {
            old=A(reach,k);next=old&Spread(next);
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
        V a=A(reach,first),b=A(reach,second);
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

    [MethodImpl(Hot)]
    static void Precompute(int cells)
    {
        InitNeighbors();
        int[] index=new int[10000];
        for(int i=0;i<patterns.Length;i++)
        {
            int k=patterns[i],a=k/1000,b=k/100%10,c=k/10%10,d=k%10;
            index[k]=index[d*1000+c*100+b*10+a]=i+1;
            // The reversed fragment is equivalent. Prefer an orientation
            // that does not require the double-neighbor mask on the left.
            if(a==c && b!=d) { (a,d)=(d,a);(b,c)=(c,b); }
            key[i]=Avx2.IsSupported?Gram(a,b,c,d):Code(a,b,c,d);
        }
        // Both lookup offsets are in bytes, in [0,199*64].
        // Record exactly which special left halves will be queried.
        int[] need=new int[100];
        if(Avx2.IsSupported) for(int j=0;j<key.Length;j++)
        {
            int k=key[j]&255;
            keyA[j]=(ushort)(k*64);
            keyB[j]=(ushort)((key[j]>>8)*64);
            if(k>=100)need[k-100]=1;
        }
        int[] prev=new int[105],cur=new int[105],cnt=new int[10];
        prev[0]=cur[0]=1;int chunks=1;
        for(int id=0;id<Cap;id++)
        {
            int off=id*Stride,at=off;
            for(int j=0;j<chunks;j++)
            {
                int x=cur[j];
                if(j+1<chunks)
                {
                    digits[at++]=(byte)(x%10);x/=10;
                    digits[at++]=(byte)(x%10);x/=10;
                    digits[at++]=(byte)(x%10);x/=10;
                    digits[at++]=(byte)x;
                }
                else do{digits[at++]=(byte)(x%10);x/=10;}while(x!=0);
            }
            int m=at-off;if(m>cells)break;
            nf=id+1;length[id]=m;
            Array.Clear(cnt);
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
            int first=-1,last=-1,score=-1000;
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
                        rejects[ptr]|=1UL<<id;
                    }
                }
            }
            for(int d=0;d<10;d++)
                freq[((128*d+cnt[d])*Words)+(id>>6)]|=1UL<<id;
            simple[id]=unique;
            if(m==4)pivot[id]=Gram(digits[off],digits[off+1],digits[off+2],digits[off+3]);
            if(m>=5)
            {
                // Stop looking for a pivot as soon as the highest merit
                // has been reached. The other end is searched backwards.
                for(int j=off+4;j<at;j++)
                {
                    int d=digits[j],c=digits[j-1],b=digits[j-2],a=digits[j-3],x=digits[j-4];
                    int merit=(a!=c?16:0)+(x!=b?1:0)+(d!=b?1:0)+(x!=d?1:0);
                    if(index[a*1000+b*100+c*10+d]!=0||index[x*1000+a*100+b*10+c]!=0)merit-=32;
                    if(merit>score){score=merit;first=j;if(score==19)break;}
                }
                pivot[id]=Probe(digits[first-4],digits[first-3],digits[first-2],digits[first-1],digits[first]);
                if(m>=8)
                {
                    for(int j=at-1;j>=off+4;j--)
                    {
                        if(index[digits[j-3]*1000+digits[j-2]*100+digits[j-1]*10+digits[j]]==0 && digits[j-3]!=digits[j-1] && digits[j-4]!=digits[j-2] && digits[j]!=digits[j-2])
                            {last=j;break;}
                    }
                    if(last<0||Math.Abs(last-first)<3)last=(first-off>m/2+1)?off+4:at-1;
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
            int carry=0;
            for(int i=0;i<chunks;i++)
            {
                int t=cur[i]+prev[i]+carry;
                carry=t>=10000?1:0;prev[i]=t-carry*10000;
            }
            if(carry!=0)prev[chunks++]=carry;
            var tmp=prev;prev=cur;cur=tmp;
        }
        for(int i=0;i<100;i++)if(need[i]!=0)special[nSpecial++]=i;
        for(int d=0;d<10;d++)for(int j=1;j<128;j++)
            for(int i=(d*128+j)*Words;i<(d*128+j+1)*Words;i++)freq[i]|=freq[i-Words];
        for(int x=0;x<ProbeCount/3;x++)for(int i=1;i<8;i++)
        {
            int a=(x*8+i)*Words,b=(x*8+(i&(i-1)))*Words,d=(x*8+(i&-i))*Words;
            for(int j=0;j<Words;j++)rejects[a+j]=rejects[b+j]|rejects[d+j];
        }
    }

    [MethodImpl(Inline)] static int Num()
    {
        while(src[p]<=32)p++;
        int z=src[p++]-48;while(src[p]>32)z=z*10+src[p++]-48;return z;
    }
    [MethodImpl(Inline)]
    static void Put(int x)
    {
        if(w>=65000){Flush();w=0;}
        if(x>=1000){dst[w++]=(byte)(48+x/1000);x%=1000;dst[w++]=(byte)(48+x/100);x%=100;dst[w++]=(byte)(48+x/10);dst[w++]=(byte)(48+x%10);return;}
        if(x>=100){dst[w++]=(byte)(48+x/100);x%=100;dst[w++]=(byte)(48+x/10);}
        else if(x>=10)dst[w++]=(byte)(48+x/10);
        dst[w++]=(byte)(48+x%10);
    }

    // The fingerprint selects one slot, not an answer. Verify the complete
    // raw grid including row separators before reusing a solved board.
    static readonly int[] savedAt=new int[1024], span=new int[1024], dim=new int[1024];
    static readonly ushort[] memo=new ushort[1024*128];
    [MethodImpl(Hot)]
    static void Cached()
    {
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
            found=memo[at];
            for(int j=0;j<found;j++)hits[j]=memo[at+1+j];
            return;
        }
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
            Put(found);
            for(int j=0;j<found;j++){dst[w++]=32;Put(hits[j]+1);}
            dst[w++]=10;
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
        for(int w=0;w<8;w++)for(ulong x=Lane(mask,d,w);x!=0;x&=x-1)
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
            int k=(d*128+BitOperations.PopCount(bits[d]))*Words;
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
    static bool Match4(int k)=>!Avx2.IsSupported?Present(k):Nonzero(A(half,k&255)&A(origin,k>>8));
    [MethodImpl(Inline)]
    static bool Match5(int k)=>Nonzero(A(half,k&255)&A(half,(k>>8)&255)&A(mask,k>>16));
    [MethodImpl(Inline)]
    static ref ulong Lane(V[] a,int i,int j)=>ref Unsafe.Add(ref Unsafe.As<V,ulong>(ref A(a,i)),j);
    [MethodImpl(Inline)]
    static bool Can(int j,int pos)=>((Lane(reach,j,pos>>6)>>pos)&1)!=0;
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
                    Lane(mask,d,j)=Vector512.ExtractMostSignificantBits(Vector512.Equals(a,Vector512.Create((byte)d)));
            }
        }
        else if(Avx2.IsSupported)
        {
            for(int j=0;j<8;j++)
            {
                var a=Vector256.LoadUnsafe(ref A(board,j<<6));
                var b=Vector256.LoadUnsafe(ref A(board,(j<<6)+32));
                for(int d=0;d<10;d++)
                    Lane(mask,d,j)=Vector256.ExtractMostSignificantBits(Vector256.Equals(a,Vector256.Create((byte)d)))|((ulong)Vector256.ExtractMostSignificantBits(Vector256.Equals(b,Vector256.Create((byte)d)))<<32);
            }
        }
        else
        {
            Array.Clear(mask);
            for(int i=0;i<512;i++)if(board[i]<10)Lane(mask,board[i],i>>6)|=1UL<<i;
        }
        V a0=V.AllBitsSet,a1=a0,a2=a0,a3=a0;
        for(int d=0;d<10;d++)
        {
            int cnt=0;for(int z=0;z<8;z++)cnt+=BitOperations.PopCount(Lane(mask,d,z));
            count[d]=cnt;
            int k=(d*128+Math.Min(cnt,127))*Words;
            a0&=Vector512.LoadUnsafe(ref A(freq,k));a1&=Vector512.LoadUnsafe(ref A(freq,k+8));
            a2&=Vector512.LoadUnsafe(ref A(freq,k+16));a3&=Vector512.LoadUnsafe(ref A(freq,k+24));
            V x=A(mask,d);
            Rotate(x,out var left,out var right);
            V h=x<<1,b=Vector512.ShiftRightLogical(x,1),c=(x<<21)|(Vector512.ShiftRightLogical(left,42)),e=(Vector512.ShiftRightLogical(x,21))|(right<<42);
            A(halo,d)=h|b|c|e; A(twice,d)=((h|b)&(c|e))|(h&b)|(c&e);
        }
        a0.StoreUnsafe(ref A(live,0));a1.StoreUnsafe(ref A(live,8));a2.StoreUnsafe(ref A(live,16));a3.StoreUnsafe(ref A(live,24));
        int total=0;for(int j=0;j<Words;j++)total+=BitOperations.PopCount(live[j]);return total;
    }
    // Convert canonical Boolean results to 0/1 before shifting. This
    // avoids a pair of poorly predictable branches in each group of three.
    [MethodImpl(Inline)]
    static int Miss(int i)
    {
        bool missing = Avx2.IsSupported ?
            (Unsafe.AddByteOffset(ref MemoryMarshal.GetArrayDataReference(half),(IntPtr)(int)A(keyA,i)) &
                     Unsafe.AddByteOffset(ref MemoryMarshal.GetArrayDataReference(origin),(IntPtr)(int)A(keyB,i)))==V.Zero :
            !Present(A(key,i));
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
        for(int k=0,r=0;k<cap;k+=3,r+=256)
        {
            ref V x=ref MemoryMarshal.GetArrayDataReference(half),y=ref MemoryMarshal.GetArrayDataReference(origin);
            ref ushort l=ref A(keyA,k),h=ref A(keyB,k);
            bool m0=(Unsafe.AddByteOffset(ref x,(IntPtr)(int)l)&Unsafe.AddByteOffset(ref y,(IntPtr)(int)h))==V.Zero;
            bool m1=(Unsafe.AddByteOffset(ref x,(IntPtr)(int)Unsafe.Add(ref l,1))&Unsafe.AddByteOffset(ref y,(IntPtr)(int)Unsafe.Add(ref h,1)))==V.Zero;
            bool m2=(Unsafe.AddByteOffset(ref x,(IntPtr)(int)Unsafe.Add(ref l,2))&Unsafe.AddByteOffset(ref y,(IntPtr)(int)Unsafe.Add(ref h,2)))==V.Zero;
            int bad=Avx2.IsSupported?Unsafe.As<bool,byte>(ref m0)|(Unsafe.As<bool,byte>(ref m1)<<1)|(Unsafe.As<bool,byte>(ref m2)<<2):Miss(k)|(Miss(k+1)<<1)|(Miss(k+2)<<2);
            int j=r+bad*Words;
            ref ulong data=ref A(rejects,j);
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
            V x=A(halo,d),y=A(twice,d);
            for(int b=0;b<10;b++)
            {
                int k=d*10+b;
                V a=x&A(mask,b),h=y&A(mask,b);
                A(origin,k)=a; A(origin,k+100)=h;
                A(half,k)=Spread(a);
            }
        }
        for(int i=0;i<nSpecial;i++)
        {
            int j=A(special,i)+100;
            A(half,j)=Spread(A(origin,j));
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
            U l=A(halo,d).GetLower(),h=A(halo,d).GetUpper();
            U t=A(twice,d).GetLower(),u=A(twice,d).GetUpper();
            for(int b=0;b<10;b++)
            {
                int k=d*10+b;
                U x=A(mask,b).GetLower(), y=A(mask,b).GetUpper();
                A(origin,k)=Vector512.Create(l&x,h&y);
                A(origin,k+100)=Vector512.Create(t&x,u&y);
                D256(l&x,h&y,ref A(half,k));
            }
        }
        for(int i=0;i<nSpecial;i++)
        {
            int k=A(special,i)+100;
            D256(A(origin,k).GetLower(),A(origin,k).GetUpper(),ref A(half,k));
        }
    }
    [MethodImpl(Inline)]
    static int Miss256(int i)
    {
        ref U x=ref Unsafe.As<V,U>(ref Unsafe.AddByteOffset(ref MemoryMarshal.GetArrayDataReference(half),(IntPtr)(int)A(keyA,i)));
        ref U y=ref Unsafe.As<V,U>(ref Unsafe.AddByteOffset(ref MemoryMarshal.GetArrayDataReference(origin),(IntPtr)(int)A(keyB,i)));
        bool absent=((x&y)|(Unsafe.Add(ref x,1)&Unsafe.Add(ref y,1)))==U.Zero;
        return Unsafe.As<bool,byte>(ref absent);
    }
    [MethodImpl(Hot)]
    static void Reject256(int count)
    {
        int cap=Math.Min(ProbeCount,count<200?96:count<600?216:ProbeCount);
        U a0=U.Zero,a1=a0,a2=a0,a3=a0,a4=a0,a5=a0,a6=a0,a7=a0;
        for(int k=0,r=0;k<cap;k+=3,r+=256)
        {
            int bad=Miss256(k)|(Miss256(k+1)<<1)|(Miss256(k+2)<<2);
            int j=r+bad*Words;
            a0|=Vector256.LoadUnsafe(ref A(rejects,j+0));
            a1|=Vector256.LoadUnsafe(ref A(rejects,j+4));
            a2|=Vector256.LoadUnsafe(ref A(rejects,j+8));
            a3|=Vector256.LoadUnsafe(ref A(rejects,j+12));
            a4|=Vector256.LoadUnsafe(ref A(rejects,j+16));
            a5|=Vector256.LoadUnsafe(ref A(rejects,j+20));
            a6|=Vector256.LoadUnsafe(ref A(rejects,j+24));
            a7|=Vector256.LoadUnsafe(ref A(rejects,j+28));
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
        for(int w=0;w<Words;w++)for(ulong a=live[w];a!=0;a&=a-1)
        {
            int id=w*64+BitOperations.TrailingZeroCount(a),m=length[id],o=id*Stride;
            if(m<=3)
            {
                bool ok=m==1 || (m==2?Nonzero(A(mask,digits[o])&A(halo,digits[o+1])):
                    Nonzero(A(halo,digits[o])&A(mask,digits[o+1])&A(halo,digits[o+2])));
                if(ok)hits[found++]=id;
                continue;
            }
            if(!Avx2.IsSupported)
            {
                if(filtering&&!Valid(o+3,o+m-1))continue;
                if((filtering&&m==4)||Narrow(id,o,m))hits[found++]=id;
                continue;
            }
            if(filtering)
            {
                if(m==4){if(Match4(pivot[id]))hits[found++]=id;continue;}
                if(!Match5(pivot[id]))continue;
                if(m>=8 && !Match5(second[id]))continue;
                if(m==5&&simple[id]){hits[found++]=id;continue;}
            }
            if(Test(id,o,m))hits[found++]=id;
        }
    }

    static int stop;static bool activeHalves;
    [MethodImpl(Inline)]
    static bool Try(int j,int p)
    {
        if(!Can(j,p))return false;
        int word=p>>6;ulong bit=1UL<<p;
        if((A(used,word)&bit)!=0||limit<0)return false;
        A(used,word)|=bit;
        bool ok=Search(j,p);
        A(used,word)^=bit;
        return ok;
    }
    [MethodImpl(Hot)]
    static bool Search(int j,int p)
    {
        if(j==stop)return true;
        if(--limit<0)return false;
        j++;
        return Try(j,p+1)||Try(j,p-1)||Try(j,Down(p))||Try(j,Up(p));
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
    // A strip witness changes row (column) in a fixed direction, turns
    // at a boundary, and never revisits a cell. In Across, a move out of
    // the square hits the sentinel 10 before any further block comparison.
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
    // Stop trying every strip scan after repeated misses. Sampling a
    // later candidate occasionally lets this optimization reactivate.
    static int straightCredit=24,straightTick;
    [MethodImpl(Hot)]
    static bool Strips(int off,int len)
    {
        int f=A(digits,off),g=A(digits,off+1),h=A(digits,off+2),r=A(digits,off+3);
        V locations=A(mask,f)&Spread(A(mask,g)&Spread(A(mask,h)&Spread(A(mask,r)&A(half,A(digits,off+5)*10+A(digits,off+4)))));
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
        int f=digits[off],e=digits[off+len-1];
        bool reverse=count[f]>count[e];
        int delta=reverse?1:-1,ix=reverse?off:off+len-1;
        V a=A(mask,A(digits,ix));
        stop=len-1;
        A(reach,stop)=a;
        for(int j=len-2;j>=0;j--)
        {
            ix+=delta;
            a=Spread(a)&A(mask,A(digits,ix));
            if(!Nonzero(a))return false;
            A(reach,j)=a;
        }
        if(simple[id])return true;
        if(len>=9)
        {
            ++walkRound;validPrefix=0;
            conflictsLeft=len>=23?104:6;
            changedLeft=250+len*14;
            int result=ConflictWalk(len);
            if(result>=0)return result==1;
            if(len>=23)return Exact(len);
        }
        limit=len*5+64;
        for(int z=0;z<8;z++)for(ulong x=Lane(reach,0,z);x!=0;x&=x-1)
        {
            int p=(z<<6)+BitOperations.TrailingZeroCount(x);
            if(Try(0,p))return true;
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
                V x=reach[i];
                if(i!=0)x&=Spread(reach[i-1]);
                if(wasSingle[i]==0)x&=~forced;
                if(!Nonzero(x))return false;
                if(x!=reach[i]){changed=true;reach[i]=x;}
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
                V x=reach[i]&Spread(reach[i+1]);
                if(!Nonzero(x))return false;
                if(x!=reach[i]){changed=true;reach[i]=x;}
            }
        }while(changed);
        return true;
    }
    static int[] assigned,seen;
    static int searchId;
    static bool Assign(int layer)
    {
        for(int i=0;i<8;i++)for(ulong x=Lane(reach,layer,i);x!=0;x&=x-1)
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
        V all=Spread(bit)&reach[j+1];
        V bad=all&prefix;
        if((j&7)==0&&stop-j>5)
        {
            V path=all,culprits=bad;
            for(int k=j+1;k<=stop;k++)
            {
                if(k>j+1)path=Spread(path)&reach[k];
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
            int pos=FirstCell(reach[j]);
            int d=A(board,pos);
            A(byDigit,d)|=reach[j];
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
                for(int w=0;w<8;w++)for(ulong z=Lane(reach,j,w);z!=0;z&=z-1)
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
                        Lane(reach,j,p>>6)&=~(1UL<<p);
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
            free&=!Nonzero(seen&reach[j]);seen|=reach[j];
            for(int w=0;w<8;w++)for(ulong a=Lane(reach,j,w);a!=0;a&=a-1)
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
            for(int w=0;w<8;w++)for(ulong a=Lane(reach,j,w);a!=0;a&=a-1)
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
        for(int j=0;j<len;j++)symbol[j]=A(board,FirstCell(reach[j]));
        for(int j=len-3;j>=0;j--)
        {
            if(symbol[j]==symbol[j+2])
            {
                V a=A(reach,j)&NoBounce(A(reach,j+2),A(reach,j+1));
                if(!Nonzero(a))return false;
                A(reach,j)=a;
            }
        }
        for(int j=2;j<len;j++)
        {
            if(symbol[j]==symbol[j-2])
            {
                V a=A(reach,j)&NoBounce(A(reach,j-2),A(reach,j-1));
                if(!Nonzero(a))return false;
                A(reach,j)=a;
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
        Array.Copy(reach,original,len);
        for(int parity=0;parity<2;parity++)
        {
            V parityMask=parity==0?checks:~checks;
            if(!Nonzero(original[0]&parityMask))continue;
            for(int j=0;j<len;j++)reach[j]=original[j]&((j&1)==0?parityMask:~parityMask);
            bool lacking=false;
            for(int j=0;j<len;j++)if(!Nonzero(A(reach,j))){lacking=true;break;}
            if(lacking||!PruneDetours(len)||!Tighten(len))continue;
            if(Pops(reach[0])>Pops(reach[len-1]))Array.Reverse(reach,0,len);
            round++;
            int compressed=Compressed(len,600+len*8);
            if(compressed>=0){if(compressed==1)return true;continue;}
            if(!Match(len)||(len>=8&&!Support(len,out _)))continue;
            round++;
            compressed=Compressed(len,16000+len*150);
            if(compressed>=0){if(compressed==1)return true;continue;}
            if(why==null){why=new V[400*512];stamp=new int[400*512];}
            for(int i=0;i<8;i++)for(ulong z=Lane(reach,0,i);z!=0;z&=z-1)
            {
                int p=64*i+BitOperations.TrailingZeroCount(z);
                V bit=V.Zero;Unsafe.Add(ref Unsafe.As<V,ulong>(ref bit),i)=1UL<<p;
                if(Branch(0,p,bit,out _))return true;
            }
        }
        return false;
    }
}
