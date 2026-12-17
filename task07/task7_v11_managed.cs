// CodeRun Snow #7, v11. C# / .NET 8. Standard input/output only.
// Alternating prices, exact modular SIMD profiles and a compact rank wavelet.
using System;
using System.IO;
using System.Runtime.Intrinsics;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
[assembly: System.Diagnostics.Debuggable(System.Diagnostics.DebuggableAttribute.DebuggingModes.IgnoreSymbolStoreSequencePoints)]
static class Program
{
    const MethodImplOptions Hot=MethodImplOptions.AggressiveOptimization, Inline=MethodImplOptions.AggressiveInlining;
    const int Never=int.MaxValue, Limit=512;
    const long Inf=1L<<54;
    static int[] space;
    static int[] c,ans;
    static int n,q;
    static byte[] input=new byte[1<<22];
    struct Query { public long x; public int l,r,id,b; }
    static Query[] requests;
    [MethodImpl(Inline)]
    static ref T A<T>(T[] v,int i) => ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(v),i);

    [MethodImpl(Inline)]
    static int ReadIndex(ref byte raw,ref int ptr)
    {
        int p=ptr;
        ulong v=Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref raw,p));
        int bits=BitOperations.TrailingZeroCount(~v & 0x1010101010101010UL) - 4;
        if(!BitConverter.IsLittleEndian || (uint)(bits-8)>40)return (int)Next(ref raw,ref ptr);
        ptr=p+1+(bits>>3);
        v=(v & 0x0F0F0F0F0F0F0F0FUL) << (48-bits);
        v=(v*10+(v>>8)) & 0x000000FF00FF00FFUL;
        return (int)((v*0x271000640001UL)>>32)&262143;
    }
    [MethodImpl(Hot|MethodImplOptions.NoInlining)]
    static long Next(ref byte raw,ref int ptr)
    {
        int i=ptr;
        while(Unsafe.Add(ref raw,i)<=32)i++;
        long x=Unsafe.Add(ref raw,i++)-48;
        while(Unsafe.Add(ref raw,i)>32)x=x*10+Unsafe.Add(ref raw,i++)-48;
        ptr=i+1;return x;
    }
    [MethodImpl(Inline)]
    static int ReadCost(ref byte raw,ref int ptr)
    {
        int i=ptr;
        while(Unsafe.Add(ref raw,i)<=32)i++;
        ulong a=Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref raw,i));
        int x;
        if(BitConverter.IsLittleEndian && (a&0xf0f0f0f0f0f0f0f0UL)==0x3030303030303030UL)
        {
            a&=0x0f0f0f0f0f0f0f0fUL;
            a=(a*10+(a>>8));
            x=(int)((((a&0x000000FF000000FFUL)*0x000F424000000064UL)+
                 (((a>>16)&0x000000FF000000FFUL)*0x0000271000000001UL))>>32);i+=8;
        }
        else x=Unsafe.Add(ref raw,i++)-48;
        while(Unsafe.Add(ref raw,i)>32)x=x*10+Unsafe.Add(ref raw,i++)-48;
        ptr=i+1;return x;
    }

    // Direct standard stream I/O on Linux. No files are opened and no
    // stream metadata or scheduling state is queried.
    [DllImport("libc", EntryPoint="read", SetLastError=true)]
    static extern IntPtr ReadFd(int fd,ref byte p,UIntPtr count);
    [DllImport("libc", EntryPoint="write", SetLastError=true)]
    static extern IntPtr WriteFd(int fd,ref byte p,UIntPtr count);
    [MethodImpl(MethodImplOptions.NoInlining)]
    static void GetStreamInput(int len)
    {
        Stream b=Console.OpenStandardInput();
        while(true)
        {
            if(len+16>=input.Length) Array.Resize(ref input,input.Length*2);
            int k=b.Read(input,len,input.Length-len-16); if(k==0)break;
            len+=k;
        }
    }
    [MethodImpl(MethodImplOptions.NoInlining|MethodImplOptions.NoOptimization)]
    static void GetInput()
    {
        int len=0;
        if(!OperatingSystem.IsLinux()){GetStreamInput(len);return;}
        while(true)
        {
            if(len+16>=input.Length) Array.Resize(ref input,input.Length*2);
            int k=(int)ReadFd(0,ref input[len],(UIntPtr)(input.Length-len-16));
            if(k==0)break;
            if(k<0)
            {
                if(Marshal.GetLastPInvokeError()==4)continue; // EINTR
                GetStreamInput(len);return;
            }
            len+=k;
        }
    }
    [MethodImpl(MethodImplOptions.NoInlining)]
    static void WriteStream(byte[] z,int at,int len) => Console.OpenStandardOutput().Write(z,at,len);
    [MethodImpl(MethodImplOptions.NoInlining|MethodImplOptions.NoOptimization)]
    static void PutOutput(byte[] z,int w)
    {
        int off=0;
        if(OperatingSystem.IsLinux())while(off<w)
        {
            int k=(int)WriteFd(1,ref z[off],(UIntPtr)(w-off));
            if(k<0&&Marshal.GetLastPInvokeError()==4)continue;
            if(k<=0)break;
            off+=k;
        }
        if(off<w)WriteStream(z,off,w-off);
    }
    // f[k] is the minimum price for at least k covered edges through
    // the edge on the right of the last available vertex; g ignores
    // that final edge. On adding vertex i, use old f if skipping i;
    // buying i costs c[i] in addition to g[k-2] or g[k-1] respectively.
    // Extend unavailable lengths with dummy unit offers costing U.
    // Dummies do not lower any real answer: a missing edge can always
    // be covered by buying an incident vertex for at most U.
    //
    // Only the low 32 bits of the two curves are needed. Indeed
    // g[k-1] <= f[k] <= g[k] and successive differences are in [0,U].
    // Thus f[k] - (g[k-j]+c[i]) is between -U and 2U for j=1,2.
    // Signed subtraction compares the real prices even across wrap.
    const int U=1000000000;
    static readonly int[] fv=new int[Limit+18],gv=new int[Limit+18];
    [MethodImpl(Hot)]
    static int[] Profile(int l,int r,bool left,bool right)
    {
        int m=r-l,first=left?A(c,l):U;
        var f=fv;var g=gv;
        ref int a=ref A(f,0);ref int b=ref A(g,1);

        for(int k=1;k<=m;k++)
        {
            Unsafe.Add(ref a,k)=first+U*(k-1);
            Unsafe.Add(ref b,k)=U*k;
        }
        for(int i=l+1;i<r;++i)
        {
            int v=A(c,i);
            if(Vector256.IsHardwareAccelerated)
            {
                var y=Vector256.Create(v);
                for(int k=((m-1)&-8)+1;k>=1;k-=8)
                {
                    var x=Vector256.LoadUnsafe(ref Unsafe.Add(ref a,k));
                    var off=y-x;
                    var u=Vector256.LoadUnsafe(ref Unsafe.Add(ref b,k-2))+off;
                    var h=Vector256.LoadUnsafe(ref Unsafe.Add(ref b,k-1))+off;
                    (x+Vector256.Min(Vector256<int>.Zero,u)).StoreUnsafe(ref Unsafe.Add(ref a,k));
                    (x+Vector256.Min(Vector256<int>.Zero,h)).StoreUnsafe(ref Unsafe.Add(ref b,k));
                }
                continue;
            }
            for(int k=m;k>=1;k--)
            {
                int x=Unsafe.Add(ref a,k),y=Unsafe.Add(ref b,k-1)+v,w=Unsafe.Add(ref b,k-2)+v;
                Unsafe.Add(ref a,k)=x+Math.Min(0,w-x);
                Unsafe.Add(ref b,k)=x+Math.Min(0,y-x);
            }
        }
        if(right)for(int k=1;k<=m;k++)
        {
            int x=Unsafe.Add(ref a,k);
            Unsafe.Add(ref a,k)=x+Math.Min(0,Unsafe.Add(ref b,k-1)+A(c,r)-x);
        }
        return f;
    }
    [MethodImpl(MethodImplOptions.NoInlining|MethodImplOptions.NoOptimization)]
    static int Simple(int l, int r, long x)
    {
        var f=Profile(l,r,true,true);
        int k=0;
        while(k<r-l && (x-=f[k+1]-f[k])>=0)k++;
        return r-l-k;
    }
    static long[] alt;
    static int Ordered(int l,int r,long x,bool rev)
    {
        int a=0,b=r-l+1;
        while(a+1<b)
        {
            int k=(a+b)>>1;
            long spent=rev?alt[r+1+(k&1)]-alt[r-k+1]:alt[l+k+1]-alt[l+1-(k&1)];
            if(spent<=x)a=k;else b=k;
        }
        return r-l-a;
    }

    // Sorted paths have alternating optimal purchases at the cheaper
    // end, so each range only needs a binary search on parity prefixes.
    [MethodImpl(Hot)]
    static void RunOrdered(bool rev)
    {
        alt=new long[n+2];
        for(int i=0;i<n;i++)alt[i+2]=alt[i]+c[i];
        for(int i=0;i<q;i++)
        {
            Query u=requests[i];
            ans[u.id]=Ordered(u.l,u.r,u.x,rev);
        }
        q=0;
    }
    // If all cheaper neighbors belong to a fixed parity, discard every
    // other purchase except for a single all-cover alternative. Indeed,
    // take a maximal run of selected expensive-parity vertices, spaced
    // by two. They are flanked by cheap-parity vertices. Shift the run
    // onto either neighboring sequence at no extra price. If a flank
    // is already selected, shift away from it; if neither is selected,
    // shift toward the side with a full (two-cell) cheap neighbor.
    // The chosen cheap vertices have disjoint edges, and this cannot
    // decrease the covered count. The only exception is a run reaching
    // both boundaries, which covers every edge without any other vertex.
    // When a run includes an endpoint, shift toward the available side;
    // that endpoint contributes only one covered edge. So only a query
    // starting AND ending on the cheap parity needs the all-expensive
    // alternative. Compare its price via a parity prefix sum.
    [MethodImpl(Hot)]
    static bool Alternates()
    {
        int parity=3;
        for(int i=1;i<n;++i)
        {
            if(c[i]!=c[i-1])
            {
                parity&=1<<((i^(c[i]>c[i-1]?1:0))&1);
                if(parity==0)return false;
            }
        }
        BinaryPath(parity-1);
        return true;
    }
    struct Slot {public long x;public int l,r,rank,k;}
    [MethodImpl(Hot)]
    static void BinaryPath(int cheap)
    {
        int t=(n+1-cheap)>>1;
        ref long cost=ref Unsafe.As<int,long>(ref A(space,0));
        cost=0;
        for(int i=cheap^1;i<n;i+=2)
            Unsafe.Add(ref cost,1+(i>>1))=Unsafe.Add(ref cost,i>>1)+A(c,i);
        var st=new Slot[q];int cnt=0;
        for(int i=0;i<q;++i)
        {
            var u=requests[i];
            if(((u.l^cheap)&1)==0&&((u.r^cheap)&1)==0)
            {
                long all=Unsafe.Add(ref cost,(u.r+cheap)>>1)-Unsafe.Add(ref cost,(u.l+cheap)>>1);
                if(all<=u.x)continue;
            }
            requests[cnt]=u;
            st[cnt++]=new Slot{x=u.x,l=(u.l+2-cheap)>>1,r=(u.r+1-cheap)>>1};
        }
        if(cnt==0)return;
        // Cheap interior vertices have disjoint pairs, the endpoints
        // are singles. Maximize the number of pairs first; sacrificing
        // a pair can free at most two singles, never an improvement.
        // At most 100000 items, each costing <= 10^9: both total cost
        // and count fit together in one word (47 + 17 bits).
        ref ulong src=ref Unsafe.As<byte,ulong>(ref MemoryMarshal.GetArrayDataReference(input));
        ref ulong dst=ref Unsafe.Add(ref src,t+2);
        ref ulong prefix=ref Unsafe.As<long,ulong>(ref cost);
        prefix=0;
        var s=new ulong[t];var bins=new int[3072];
        for(int i=0;i<t;i++)
        {
            int v=A(c,2*i+cheap);
            A(s,i)=((ulong)(uint)v<<17)|(uint)i;
            ++A(bins,v&1023);++A(bins,1024+((v>>10)&1023));++A(bins,2048+(v>>20));
        }
        ref ulong from=ref A(s,0);
        ref ulong to=ref dst;
        for(int j=0;j<3;j++)
        {
            int baseIdx=1024*j,off=0;
            for(int i=baseIdx;i<baseIdx+1024;i++){int v=A(bins,i);A(bins,i)=off;off+=v;}
            int shift=17+j*10;
            for(int i=0;i<t;i++)
            {
                ulong v=Unsafe.Add(ref from,i);
                Unsafe.Add(ref to,A(bins,baseIdx+((int)(v>>shift)&1023))++)=v;
            }
            ref ulong sw=ref from;from=ref to;to=ref sw;
        }
        for(int i=0;i<t;i++)
        {
            ulong v=Unsafe.Add(ref from,i);
            A(s,i)=v;
            Unsafe.Add(ref src,(int)(v&131071))=(v&~131071UL)|(uint)i;
        }
        int hole=t;
        for(int bit=1<<BitOperations.Log2((uint)(t-1));bit>=64;bit>>=1)
        {
            int zeros=(t&(-2*bit))+Math.Min(t&(2*bit-1),bit)*2;
            zeros>>=1;
            ulong key=(uint)bit;
            int j=0,k=zeros+1;
            ulong mass=0;
            int index=0;
            for(int gap=0;gap<2;gap++)
            {
                int end=gap==0?hole:t;
                ref ulong cur=ref Unsafe.Add(ref src,gap);
                for(;index<end;index++)
                {
                    ulong v=Unsafe.Add(ref cur,index);
                    int mask=(int)((long)((v&key)-1)>>63);
                    Unsafe.Add(ref dst,j)=v;Unsafe.Add(ref dst,k)=v;
                    j-=mask;k+=1+mask;
                    mass+=((v&~131071UL)|1UL)&(ulong)mask;
                    Unsafe.Add(ref prefix,index+1)=mass;
                }
            }
            hole=zeros;
            ref ulong sw=ref src;src=ref dst;dst=ref sw;
            ref Slot w=ref st[0];
            for(int i=0;i<cnt;i++)
            {
                ulong lval=Unsafe.Add(ref prefix,w.l),rval=Unsafe.Add(ref prefix,w.r);
                int l=(int)(lval&131071),r=(int)(rval&131071);
                long h=(long)((rval-lval)>>17);
                int take=(int)~((w.x-h)>>63);
                w.x-=h&take;
                w.rank+=bit&take;
                w.k+=(r-l)&take;
                w.l=l+((w.l+zeros-2*l)&take);
                w.r=r+((w.r+zeros-2*r)&take);
                w=ref Unsafe.Add(ref w,1);
            }
        }
        for(int i=0;i<cnt;++i)
        {
            var w=st[i];var u=requests[i];
            int x=u.r-u.l-2*w.k;
            int a=(u.l+2-cheap)>>1,g=((u.r+1-cheap)>>1)-a;
            long low=((u.l^cheap)&1)==0?A(c,u.l):Inf;
            long high=((u.r^cheap)&1)==0?A(c,u.r):Inf;
            long one=Math.Min(low,high),both=low+high;
            int z=w.rank;long remain=w.x;
            int todo=w.r-w.l;
            if(todo>0)
            {
                // Be conservative at a bucket boundary: only skip
                // scanning when both price extremes buy the same count
                // of pairs AND the same number of endpoint singles.
                long lo=(long)(A(s,z)>>17),hi=(long)(A(s,Math.Min(t-1,z+63))>>17);
                long j=remain/lo;
                if(j<=todo && j*hi<=remain)
                {
                    long left=remain-j*hi,right=remain-j*lo;
                    int l=left>=both?2:left>=one?1:0;
                    int r=right>=both?2:right>=one?1:0;
                    if(l==r){ans[u.id]=x-2*(int)j-l;continue;}
                }
            }
            for(;todo>0;--todo)
            {
                while((uint)((int)(A(s,z)&131071)-a)>=(uint)g)++z;
                long charge=(long)(A(s,z++)>>17);
                if(remain<charge)break;
                remain-=charge;x-=2;
            }
            ans[u.id]=x-(remain>=both?2:remain>=one?1:0);
        }
    }

    [MethodImpl(Hot)]
    static void ReadQueries()
    {
        ref byte raw=ref MemoryMarshal.GetArrayDataReference(input);
        int ptr=0;
        n=(int)Next(ref raw,ref ptr); int t=(int)Next(ref raw,ref ptr);
        c=new int[n]; ans=new int[t]; requests=new Query[t];
        int lo=Never,hi=0,up=0,down=0;
        space=new int[2*n+32];
        ref long pref=ref Unsafe.As<int,long>(ref A(space,0));
        pref=0;
        long sum=0;
        int previous=0;
        for(int i=0;i<n;i++)
        {
            int v=ReadCost(ref raw,ref ptr);A(c,i)=v;
            lo=Math.Min(lo,v);hi=Math.Max(hi,v);
            if(i!=0){up|=v-previous;down|=previous-v;}
            previous=v;
            sum+=v;Unsafe.Add(ref pref,i+1)=sum;
        }
        int count=0,small=0;
        for(int id=0;id<t;id++)
        {
            int l=ReadIndex(ref raw,ref ptr)-1,r=ReadIndex(ref raw,ref ptr)-1,m=r-l;long x=Next(ref raw,ref ptr);
            if(m==0||x>=(Unsafe.Add(ref pref,r+1)-Unsafe.Add(ref pref,l))/2)continue;
            if(x<lo){ans[id]=m;continue;}
            if(lo==hi){ans[id]=(int)Math.Max(0,m-2*(x/lo));continue;}
            if(m<100){ans[id]=Simple(l,r,x);continue;}
            small+=x<=2L*hi?1:0;
            requests[count++]=new Query{l=l,r=r,id=id,x=x};
        }
        q=count;
        if(q<1)return;
        if(up>=0 || down>=0)RunOrdered(down>=0);
        else if(Alternates())q=0;
        else if(q>=128&&n>=1024&&lo>hi/2)Band(lo,hi);
        else if(small*8>=q*7)Compact(hi);
    }

    [MethodImpl(Hot)]
    static void Write()
    {
        byte[] z=input;int w=0;
        foreach(int val in ans)
        {
            int i=w,x=val;
            do{z[w++]=(byte)(48+x%10);x/=10;}while(x!=0);
            for(int j=w-1;i<j;i++,j--){byte v=z[i];z[i]=z[j];z[j]=v;}
            z[w++]=10;
        }
        PutOutput(z,w);
    }

    static bool[] blocked;
    // Dense price band: give each affordable vertex i a certificate weight.
    // Spread each affordable c[j] equally over the affordable vertices in
    // {j-1,j,j+1}; at i take the smallest incoming share. All shares are
    // scaled by 6. Every purchase blocks at most its own price in shares.
    // After dropping k purchases above t, a residual certificate above kt
    // permits k pairwise nonadjacent affordable interior replacements.
    [MethodImpl(Hot)]
    static void Band(int minimum,int top)
    {
        int t=(int)((minimum+3L*top)/4);
        var share=new long[n];var sum=new long[n+1];
        for(int i=0;i<n;i++)
        {
            if(c[i]>t){share[i]=Inf;continue;}
            int d=1;
            if(i>0&&c[i-1]<=t)d++;
            if(i+1<n&&c[i+1]<=t)d++;
            share[i]=(6/d)*(long)c[i];
        }
        for(int i=1;i+1<n;i++)
            sum[i+1]=sum[i]+(c[i]>t?0:Math.Min(share[i],Math.Min(share[i-1],share[i+1])));
        int extra=0;long direct=0;
        var keep=new int[n+1];var solo=new bool[q];
        for(int j=0;j<q;j++)
        {
            Query u=requests[j];
            if(u.x<=t || sum[u.r]-sum[u.l+1]>=6*u.x)continue;
            int m=u.r-u.l;
            if(m<=Limit && direct<20000000)
            {
                direct+=(long)m*m;solo[j]=true;
            }
            else
            {
                extra+=m+1;if(extra>n/3)return;
                keep[u.l]++;keep[u.r+1]--;
            }
        }
        var mark=new bool[n];
        int depth=0,prev=-2;
        for(int i=0;i<n;i++)
        {
            depth+=keep[i];
            if(depth!=0 || c[i]<=t || i==prev+1)continue;
            if(prev>=0 && i-prev>Limit)return;
            prev=i;mark[i]=true;
        }
        if(prev<0)return;
        blocked=mark;
        int left=0;
        for(int j=0;j<q;j++)
        {
            var u=requests[j];
            if(solo[j])ans[u.id]=Simple(u.l,u.r,u.x);
            else requests[left++]=u;
        }
        q=left;
    }

    static int[] lost;
    // At cutoff t an isolated affordable interior vertex has two edges
    // of its own. If such vertices cost at least x in total, deleting j
    // purchases above t frees enough budget to buy j unused isolates.
    // Thus an optimum exists using only vertices at most t. Compress
    // each intervening run to one sentinel while retaining uncertified
    // intervals verbatim. Each discarded edge is always uncovered.
    [MethodImpl(Hot)]
    static void Compact(int top)
    {
        if(q<128 || n<4096 || top<16)return;

        var safe=new long[n+1];var keep=new int[n+1];
        for(int t=top>>4;t<=top/4;t*=2)
        {
            long cost=0;int cheap=0;
            for(int i=0;i<n;i++)
            {
                if(c[i]<=t)
                {
                    cheap++;
                    if(i>0 && i+1<n && c[i-1]>t && c[i+1]>t)cost+=c[i];
                }
                safe[i+1]=cost;
            }
            if(cheap*3>=n)return;
            int extra=0;long direct=0;
            Array.Clear(keep);
            for(int i=0;i<q;i++)
            {
                Query u=requests[i];
                if(u.x<=t || u.x<=safe[u.r]-safe[u.l+1])continue;
                int m=u.r-u.l;
                if(m<=Limit && direct<20000000)direct+=(long)m*m;
                else
                {
                    extra+=m+1;keep[u.l]++;keep[u.r+1]--;
                    if(extra>n/3)break;
                }
            }
            if(extra>n/3)continue;
            lost=new int[ans.Length];
            int a=0;
            direct=0;
            for(int i=0;i<q;i++)
            {
                Query u=requests[i];int m=u.r-u.l;
                if(u.x>t && u.x>safe[u.r]-safe[u.l+1] && m<=Limit && direct<20000000)
                {
                    direct+=(long)m*m;ans[u.id]=Simple(u.l,u.r,u.x);
                }
                else requests[a++]=u;
            }
            int size=0,cover=0;bool run=false;
            for(int i=0;i<n;i++)
            {
                cover+=keep[i];bool skip=c[i]>t&&cover==0;
                if(!skip || !run)c[size++]=skip?1000000000:c[i];
                keep[i]=size-1;run=skip;
            }
            int cnt=0;
            for(int i=0;i<a;i++)
            {
                Query u=requests[i];int m=u.r-u.l;
                u.l=keep[u.l];u.r=keep[u.r];
                lost[u.id]=m-(u.r-u.l);
                if(u.r-u.l<8)ans[u.id]=Simple(u.l,u.r,u.x);
                else requests[cnt++]=u;
            }
            q=cnt;n=size;return;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining|MethodImplOptions.NoOptimization)]
    static void Main()
    {
        GetInput();ReadQueries();
        if(q>0&&!Islands(false)&&!Islands(true)) General();
        if(lost!=null)for(int i=0;i<ans.Length;i++)ans[i]+=lost[i];
        Write();
    }

    // If c[i] >= c[i-1]+c[i+1], replacing i by its neighbors never
    // hurts. Internal such vertices therefore split any query into
    // independent intervals. Intervals touching a query endpoint are
    // evaluated exactly; all other intervals are shared by all queries.
    struct Step
    {
        public int price, group, back;
        public int size { [MethodImpl(Inline)] get=>1+(int)((uint)group>>31); }
        public int id { [MethodImpl(Inline)] get=>group&Never; }
        public int cost { [MethodImpl(Inline)] get=>price>>((group>>31)+1); }
    }
    struct EdgeCurve { public long paid; public int price,k,back,next; }
    struct Work { public long x; public int l,r,rank,k,j,a; }
    struct Row { public long sum; public int count, k; }
    // The tiles are matchings on a path with one private leaf for
    // each monomer. An alternating component changes coverage by at
    // most two. Thus the even and odd profiles are separately convex,
    // and supporting lines have steps of one or two cells.
    [MethodImpl(Hot)]
    static int Steps(int l,int r,bool left,bool right,int group,Step[] s,int start,out int first)
    {
        var f=Profile(l,r,left,right);
        int m=r-l; first=m==0?Never:A(f,1);
        for(int i=0;i<m;)
        {
            int x=A(f,i+1)-A(f,i);
            int y=i+2<=m?A(f,i+2)-A(f,i+1):Never;
            int extra=(x>y?1:0);
            i+=1+extra;
            int back=Math.Min(x,y);
            A(s,start++)=new Step{price=x+back,group=group|(extra<<31),back=back};
        }
        return start;
    }
    [MethodImpl(Hot)]
    static Step[] SortSteps(Step[] e,int count)
    {
        var tmp=new Step[count];
        int[] h=new int[6144];
        for(int i=0;i<count;i++)
        {
            int p=A(e,i).price;
            ++A(h,p&2047);++A(h,2048+((p>>11)&2047));++A(h,4096+(p>>22));
        }
        for(int sh=0;sh<=22;sh+=11)
        {
            int start=sh==0?0:sh==11?2048:4096;
            int k=0;
            for(int j=start;j<start+2048;j++){int v=A(h,j);A(h,j)=k;k+=v;}
            for(int i=0;i<count;i++){Step x=A(e,i);A(tmp,A(h,start+((x.price>>sh)&2047))++)=x;}
            var sw=tmp;tmp=e;e=sw;
        }
        return e;
    }
    // When no single vertex is dominated by its neighbors, certify
    // disjoint blocks instead. For each endpoint state and each possible
    // number of internal edges to cover, keep one minimum-cost witness.
    // If a vertex occurs in none of them, a query containing the complete
    // block can safely omit it: replace the block by the witness with the
    // same endpoints and coverage at least as large. All omitted vertices
    // in the block disappear simultaneously. The 28-bit witness is the
    // low part of the DP key; the high part is the exact scaled cost.
    const int Block=30;
    [MethodImpl(Hot)]
    static uint Unused(int start,int len)
    {
        const ulong Bad=1UL<<63;
        ulong used=0;
        Span<ulong> off=stackalloc ulong[Block],on=stackalloc ulong[Block];
        ref ulong a=ref off[0];ref ulong b=ref on[0];
        for(int init=0;init<2;init++)
        {
            a=init==0?0:Bad;b=init==1?0:Bad;
            for(int j=1;j<len;j++)
            {
                ulong take=((ulong)(uint)c[start+j]<<28)|(j+1==len?0:1UL<<(j-1));
                Unsafe.Add(ref a,j)=Bad;
                for(int k=j;k>0;k--)
                {
                    ulong x=Unsafe.Add(ref b,k-1);
                    Unsafe.Add(ref b,k)=Math.Min(Unsafe.Add(ref a,k-1),x)+take;
                    Unsafe.Add(ref a,k)=Math.Min(Unsafe.Add(ref a,k),x);
                }
                a=Math.Min(a,b);b=a+take;
            }
            for(int k=0;k<len;k++)used|=Unsafe.Add(ref a,k)|Unsafe.Add(ref b,k);
        }
        return ~(uint)used&((1u<<(len-2))-1);
    }
    [MethodImpl(Hot)]
    static int Certify(int[] cut,int[] before,int[] after)
    {
        int m=0;
        for(int i=0;i+2<n;i+=Block-1)
        {
            int len=Math.Min(Block,n-i),t=m;
            for(uint allowed=Unused(i,len);allowed!=0;allowed&=allowed-1)
                cut[m++]=i+1+BitOperations.TrailingZeroCount(allowed);
            before[i+1]+=m-t;after[i+len]+=m-t;
        }
        for(int i=1;i<=n;i++){before[i]+=before[i-1];after[i]+=after[i-1];}
        return m;
    }

    [MethodImpl(Hot)]
    static bool Islands(bool witness)
    {
        // Dominated vertices are non-adjacent, including at the ends.
        // A branchless split stores one candidate even on rejection.
        int[] cut=new int[witness?n+1:(n>>1)+2];
        int[] before=witness?new int[n+1]:space,after=witness?new int[n+1]:before;
        int m=0;
        before[0]=0;
        long work=0;
        if(witness)m=Certify(cut,before,after);
        else
        {
            if(blocked!=null)
            {
                for(int i=0;i<n;i++)
                {
                    if(blocked[i])cut[m++]=i;
                    after[i+1]=m;
                }
            }
            else
            {
                int prev=0,v=c[0];
                for(int i=0;i<n;i++)
                {
                    int next=i+1<n?A(c,i+1):0;
                    A(cut,m)=i;
                    m+=v>=prev+next?1:0;
                    A(after,i+1)=m;
                    prev=v;v=next;
                }
            }
        }
        for(int i=1;i<m;i++)
        {
            int z=cut[i]-cut[i-1];if(z>Limit)return false;work+=(long)z*z;
        }
        if(m<2)return false;
        int cap=0,sparse=0,first=before[requests[0].l],last=after[requests[0].r+1]-1;
        bool same=first<last;
        for(int i=0;i<q;i++)
        {
            Query u=requests[i]; int a=before[u.l],b=after[u.r+1]-1;
            int x=a>b?u.r-u.l:cut[a]-u.l,y=a>b?0:u.r-cut[b];
            if(a!=first || b!=last)same=false;
            if(u.r-u.l<n/32)sparse++;
            if(x>Limit || y>Limit)return false;
            cap+=x+y+1;work+=(long)x*x+(long)y*y;
        }
        if(work>430000000)return false;
        Step[] e=new Step[n];

        int[] off=new int[m+1];
        int t=0;
        bool attempt=sparse<=q/5 || same;
        for(;;)
        {
            t=0;
            for(int i=0;i<m-1;i++)
            {
                off[i]=t;
                t=Steps(cut[i],cut[i+1],false,false,i,e,t,out _);
            }
            off[m-1]=t;
            // The three radix passes return their other buffer.
            free=e;
            e=SortSteps(e,t);
            if(!attempt)return Narrow(e,t,off,cut,m,before,after,cap);
            if(Centers(e,t,off,cut,m,before,after,same))return true;
            if(!witness)Restore(cut,m,before);
            attempt=false;
        }
    }
    [MethodImpl(Hot)]
    static void Restore(int[] cut,int m,int[] before)
    {
        int j=0;
        for(int i=0;i<=n;++i)
        {
            if(j<m && cut[j]<i)++j;
            before[i]=j;
        }
    }

    [MethodImpl(Hot)]
    static bool Narrow(Step[] e,int t,int[] off,int[] cut,int m,int[] before,int[] after,int cap)
    {
        var fringe=new EdgeCurve[cap+1];
        fringe[0]=new EdgeCurve{price=Never,next=Never};
        var xx=new Step[Limit+1];var yy=new Step[Limit+1];
        var st=new Work[q];
        int used=1,active=0;
        for(int i=0;i<q;i++)
        {
            var u=requests[i];int a=before[u.l],b=after[u.r+1]-1;
            if(a>b){ans[u.id]=Simple(u.l,u.r,u.x);continue;}
            u.b=b;requests[active]=u;
            st[active]=new Work{x=u.x,l=off[a],r=off[b],a=a,j=used};
            if(cut[a]==u.l && cut[b]==u.r){st[active++].j=0;continue;}
            if(active>0 && requests[active-1].l==u.l && requests[active-1].r==u.r)
            { st[active].j=st[active-1].j;active++;continue; }
            active++;
            int nx=Steps(u.l,cut[a],true,false,0,xx,0,out int xn);
            int ny=Steps(cut[b],u.r,false,true,0,yy,0,out int yn);
            xx[nx].price=yy[ny].price=Never;
            int x=0,y=0,k=0,xb=0,yb=0;long sum=0;
            for(;;)
            {
                int p=Math.Min(xx[x].price,yy[y].price);
                fringe[used++]=new EdgeCurve{paid=sum,price=p,k=k,back=Math.Max(xb,yb),next=Math.Min(xn,yn)};
                if(p==Never)break;
                Step z;
                if(xx[x].price==p){z=xx[x++];xb=z.back;xn=x==nx?Never:xx[x].price-xx[x].back;}
                else {z=yy[y++];yb=z.back;yn=y==ny?Never:yy[y].price-yy[y].back;}
                k+=z.size;sum+=z.cost;
            }
        }
        q=active;if(q==0)return true;

        // Price rank is the key, original component order the position.
        // Consume a whole prefix of each interval with one shared,
        // streaming wavelet-matrix level per bit of the rank.
        var src=new ulong[t+9];var dest=new ulong[t+9];var rows=new Row[t+1];
        for(int i=0;i<t;i++)
        {
            Step z=e[i];
            src[off[z.id]++]=((ulong)(uint)z.cost<<32)|((uint)z.size<<20)|(uint)i;
        }
        for(int bit=1<<BitOperations.Log2((uint)t);bit>0;bit>>=1)
        {
            int zeros=(t/(2*bit))*bit+Math.Min(t%(2*bit),bit);
            int j=0,k=zeros+1;
            Row row=default;
            for(int i=0;i<t;i++)
            {
                ulong v=src[i];
                int yes=((int)v&bit)==0?1:0;
                dest[j]=v;dest[k]=v;j+=yes;k+=1-yes;
                row.count=j;row.k+=((int)(v>>20)&3)*yes;
                row.sum+=(uint)(v>>32)&(uint)(-yes);
                rows[i+1]=row;
            }
            Array.Copy(dest,zeros+1,dest,zeros,t-zeros);
            var sw=src;src=dest;dest=sw;
            for(int i=0;i<q;i++)
            {
                ref Work z=ref st[i];
                int split=z.rank+bit;
                Row l=rows[z.l],r=rows[z.r];
                if(split<=t && z.x >= r.sum-l.sum)
                {
                    int p=e[split-1].price;
                    int at=z.j;
                    while(fringe[at].price<=p)at++;
                    long rem=z.x-(r.sum-l.sum);
                    if(rem>=fringe[at].paid)
                    {
                        z.x=rem;z.rank=split;z.j=at;z.k+=r.k-l.k;
                        z.l+=zeros-l.count;z.r+=zeros-r.count;
                        continue;
                    }
                }
                z.l=l.count;z.r=r.count;
            }
        }
        // Only a two-tile step can straddle the budget. The odd
        // alternative either buys one more edge, or returns one from
        // the most expensive last unit and takes the whole step.
        // Resolve all outstanding range extrema in a single rank sweep.
        int[] head=new int[t+1],link=new int[q];
        for(int i=0;i<q;i++)
        {
            ref Work z=ref st[i];var u=requests[i];
            int at=z.j, price=z.rank<t?e[z.rank].price:Never;
            while(fringe[at].price<=price && fringe[at].price!=Never && fringe[at+1].paid<=z.x)at++;
            var f=fringe[at];
            price=Math.Min(price,f.price);
            ans[u.id]=u.r-u.l-z.k-f.k;
            long left=z.x-f.paid;
            if(price==Never || 2*left<price)continue;
            if(f.next<=left || f.back>=price-left){ans[u.id]--;continue;}
            if(z.a==u.b)continue;
            z.k=price-(int)left;z.j=(int)left;
            link[i]=head[z.rank];head[z.rank]=i+1;
        }

        Finish(e,t,head,link,st,m);
        return true;
    }

    // Cost of the optimal endpoint component for a fixed doubly scaled
    // price: score = (2 * paid - k * price) * Scale - k.  Break ties in
    // favour of more covered edges. Both fringes have <= 2*Limit edges.
    const int Scale=2048;
    [MethodImpl(Hot|MethodImplOptions.NoInlining)]
    static long End(int cut,int end,int dir,int p)
    {
        long a=0,b=Inf,s=(long)p*Scale+1;
        for(int i=cut+dir;i!=end+dir;i+=dir)
        {
            long v=Math.Min(a,b)+(long)A(c,i)*(2*Scale)-s;
            a=Math.Min(a,b-s);b=v;
        }
        return Math.Min(a,b);
    }

    [MethodImpl(Hot|MethodImplOptions.NoInlining)]
    static long Penalty(int cut,int end,int dir,int p)
    {
        long a=0,b=Inf,u=Inf,v=Inf;
        for(int i=cut+dir;i!=end+dir;i+=dir)
        {
            long w=2L*A(c,i)-p;
            long na=Math.Min(a,v-p),nb=Math.Min(b,u-p);
            long nu=Math.Min(b,v)+w,nv=Math.Min(a,u)+w;
            a=na;b=nb;u=nu;v=nv;
        }
        return Math.Abs(Math.Min(a,u)-Math.Min(b,v));
    }

    // Slow path for an interval where the tentative endpoint counts are
    // not supported at the actual crossing price. Merge forward if the
    // prefix is affordable, or rewind by most expensive step otherwise.
    [MethodImpl(MethodImplOptions.NoInlining|MethodImplOptions.NoOptimization)]
    static int ExactEnd(Query u,ref Work w,Step[] e,int t,int l,int r,Step[] xx,Step[] yy,ref long scanned)
    {
        int baseRank=w.rank;
        int target=baseRank==t?Never:e[baseRank].price;
        int nx=Steps(u.l,l,true,false,0,xx,0,out _);
        int ny=Steps(r,u.r,false,true,0,yy,0,out _);
        xx[nx].price=Never;yy[ny].price=Never;
        int a=w.a,b=u.b-a,join=w.rank,idxA=0,idxB=0,k=w.k;
        long rem=w.x;
        while(xx[idxA].price<target){var s=xx[idxA++];k+=s.size;rem-=s.cost;}
        while(yy[idxB].price<target){var s=yy[idxB++];k+=s.size;rem-=s.cost;}
        int p=Never;
        if(rem<0)
        {
            int before=join,covered=w.k;
            do
            {
                if(covered!=0 && before==join)
                    do {before--;}while((uint)(e[before].id-a)>=(uint)b);
                int ca=idxA==0?0:xx[idxA-1].price;
                int cb=idxB==0?0:yy[idxB-1].price;
                int cz=covered==0?0:e[before].price;
                Step z;
                if(cz>=ca && cz>=cb){join=before;z=e[join];covered-=z.size;}
                else if(ca>=cb)z=xx[--idxA];else z=yy[--idxB];
                k-=z.size;rem+=z.cost;p=z.price;
            }
            while(rem<0);
            scanned+=baseRank-before;
        }
        else
        {
            int todo=w.r-w.l;
            for(;;)
            {
                if(todo>0)while((uint)(e[join].id-a)>=(uint)b)++join;
                int cx=xx[idxA].price,cy=yy[idxB].price;
                p=Math.Min(Math.Min(cx,cy),todo==0?Never:e[join].price);
                if(p==Never)break;
                Step z=p==cx?xx[idxA]:p==cy?yy[idxB]:e[join];
                if(z.cost>rem)break;
                rem-=z.cost;k+=z.size;
                if(p==cx)idxA++;else if(p==cy)idxB++;else {join++;todo--;}
            }
        }
        ans[u.id]=u.r-u.l-k;
        if(p==Never || 2*rem<p)return -1;
        int back=Math.Max(idxA==0?0:xx[idxA-1].back,idxB==0?0:yy[idxB-1].back);
        int next=Math.Min(idxA==nx?Never:xx[idxA].price-xx[idxA].back,idxB==ny?Never:yy[idxB].price-yy[idxB].back);
        if(next<=rem || back>=p-rem){ans[u.id]--;return -1;}
        if(b==0)return -1;
        w.k=p-(int)rem; w.j=(int)rem;
        return join;
    }

    // Skip every zero-back step: it refunds nothing and its forward
    // cost is the entire step price. A backward marginal cannot exceed
    // price/2; a forward marginal cannot be below price/2. Stop once
    // neither side can help. Fall back to two sweeps after a fixed
    // amount of work; no wall-clock based decisions are needed.
    static Step[] free;
    static int positiveCount;
    [MethodImpl(Hot)]
    static int Near(Step[] e,int t,int i,int a,int b,int low,int high,ref int budget)
    {
        if(positiveCount==0)return -1;
        ref int tbl=ref Unsafe.As<Step,int>(ref MemoryMarshal.GetArrayDataReference(free));
        ref int seq=ref Unsafe.Add(ref tbl,t+1);
        int j=Unsafe.Add(ref tbl,i)-1;
        i=j+1;t=positiveCount;
        while(i<t || j>=0)
        {
            if(i<t)
            {
                var s=A(e,Unsafe.Add(ref seq,i++));
                if(((s.price+1)>>1)>high)i=t;
                else if(s.price-s.back<=high && (uint)(s.id-a)<(uint)b)return 1;
            }
            if(j>=0)
            {
                var s=A(e,Unsafe.Add(ref seq,j--));
                if((s.price>>1)<low)j=-1;
                else if(s.back>=low && (uint)(s.id-a)<(uint)b)return 1;
            }
            if(--budget<=0)return 0;
        }
        return -1;
    }

    [MethodImpl(Hot)]
    static bool Resolve(Work[] st,Step[] e,int t,int[] cut,int m)
    {
        int[] head=null,link=null;
        int budget=1000000;
        var xx=new Step[Limit+1];var yy=new Step[Limit+1];
        long scanned=0;
        for(int i=0;i<q;i++)
        {
            ref Work w=ref st[i];
            Query u=requests[i];
            int a=w.a,b=u.b-a,l=cut[a],r=cut[u.b];
            int checkedGap=0;
            int start=w.rank=Math.Min(t,w.rank);
            int k=w.k,idx=start,p=0,guess=start<t?e[start].price:2000000000;
            // No central step is available when both cuts coincide.
            if(b==0)goto Exact;
            long score=End(l,u.l,-1,guess)+End(r,u.r,1,guess);
            int cnt=(int)(-score&(Scale-1));
            long paid=(score+cnt*((long)Scale*guess+1))/(2*Scale);
            long rem=w.x-paid;
            // w.j counts the undecided edges (not steps) of this bucket.
            // At its lower price guess, k+cnt is supported. Thus h=floor(
            // 2*rem/guess) is a hard upper bound on the possible increase.
            // At the bucket's upper price, all even increments are feasible,
            // and so is every increment if the bucket includes a single.
            //
            // For a component let d[i]=f[i]-f[i-1]. We have d[i+2]>=d[i]
            // (exchange proof in Finish). For a missing intermediate length
            // j inside a pair, use the closest later single k: d[j]<=d[k],
            // as k-j is even. If all singles precede j, the closest such k
            // gives d[j+1]>=d[k], so drop one from the supported j+1 and
            // refund at least the cost of that single. Either way j fits
            // under the upper-price bound. One complete component interval
            // of length >=1 fills all gaps in sums of even-step intervals.
            if(rem>=0 && w.j>0)
            {
                long add=2*rem/guess;
                int maximum=e[Math.Min(t-1,start+64-1)].price;
                if(add<=w.j)
                {
                    if(((add&1)==0 || w.j<2*(w.r-w.l)) && add*maximum<=2*rem)
                    {
                        ans[u.id]=u.r-u.l-k-cnt-(int)add;
                        continue;
                    }
                    // With zero back everywhere, central contributions are
                    // pairs and any odd contribution can be rounded up free.
                    // An odd upper bound therefore requires a fringe parity
                    // change. The cheapest different-parity fringe count is
                    // attainable at cnt+1 or cnt-1 by alternating exchange
                    // whenever its penalty is below guess. A discarded edge
                    // would cost guess in reduced cost and cannot help.
                    // In either case at most h+1 central cells are needed.
                    if(positiveCount==0 && (add&1)!=0 && (add-1)*maximum<=2*rem)
                    {
                        long budgetLeft=2*rem-add*guess;
                        long penalty=Math.Min(Penalty(l,u.l,-1,guess),Penalty(r,u.r,1,guess));
                        if(penalty>budgetLeft)
                        {
                            ans[u.id]=u.r-u.l-k-cnt-(int)add+1;
                            continue;
                        }
                        if(penalty+(add+1)*(maximum-guess)<=budgetLeft)
                        {
                            ans[u.id]=u.r-u.l-k-cnt-(int)add;
                            continue;
                        }
                    }
                }
            }
            if(rem<0)
            {
                while(rem<0 && k>0)
                {
                    do {idx--;}while((uint)(e[idx].id-a)>=(uint)b);
                    var z=e[idx];p=z.price;rem+=z.cost;k-=z.size;
                }
                scanned+=start-idx;
                if(scanned>50000000)return false;
                if(rem<0)goto Exact;
            }
            else
            {
                for(int todo=w.r-w.l;todo>0;todo--)
                {
                    while((uint)(e[idx].id-a)>=(uint)b)++idx;
                    var z=e[idx];if(rem<z.cost){p=z.price;break;}
                    k+=z.size;rem-=z.cost;++idx;
                }
            }

            ans[u.id]=u.r-u.l-k-cnt;
            if(ans[u.id]==0)continue;
            if(p==0)goto Exact;
            // Keep a rigorous upper bound without recomputing either
            // endpoint profile. For a supporting price adjustment d the
            // score advantage lost on F fringe edges is at most |d|*F.
            // Thus k+cnt+1 or k+cnt+2 can often be rejected immediately.
            long slack=2*rem-p;
            long bound=slack+Math.Abs((long)p-guess)*(l-u.l+u.r-r);
            if(bound<0)continue;
            if(slack>=0 && bound<p)
            {
                if(e[idx].back>=p-rem)goto One;
                checkedGap=Near(e,t,idx,a,b,p-(int)rem,(int)rem,ref budget);
                if(checkedGap>0)goto One;
            }
            if(p!=guess && End(l,u.l,-1,p)+End(r,u.r,1,p)!=
                 (2*paid-(long)p*cnt)*Scale-cnt)goto Exact;
            if(slack<0)continue;
            if(Penalty(l,u.l,-1,p)<=slack || Penalty(r,u.r,1,p)<=slack)
                goto One;
            w.k=p-(int)rem;w.j=(int)rem;
            goto Queue;
            One:
            ans[u.id]--;continue;
            Exact:
            checkedGap=0;
            idx=ExactEnd(u,ref w,e,t,l,r,xx,yy,ref scanned);
            if(scanned>50000000)return false;
            if(idx<0)continue;
            Queue:
            if(checkedGap<0)continue;
            if(budget>0)
            {
                int pass=Near(e,t,idx,a,b,w.k,w.j,ref budget);
                if(pass>0)goto One;
                if(pass<0)continue;
            }
            if(head==null){head=new int[t+1];link=new int[q];}
            link[i]=head[idx];head[idx]=i+1;
        }
        if(head!=null)Finish(e,t,head,link,st,m);
        return true;
    }

    [MethodImpl(Hot)]
    static bool Centers(Step[] e,int t,int[] off,int[] cut,int m,int[] before,int[] after,bool same)
    {
        int active=0;
        var st=new Work[q];
        for(int i=0;i<q;i++)
        {
            var u=requests[i]; int a=before[u.l],b=after[u.r+1]-1;
            if(a>b){ans[u.id]=Simple(u.l,u.r,u.x);continue;}
            u.b=b;requests[active]=u;
            st[active++]=new Work{x=u.x,l=off[a],r=off[b],a=a,j=cut[b]-cut[a]};
        }
        q=active;if(q==0)return true;
        // The discarded radix buffer holds 3*n ints. Use t+1 as
        // a prefix of positive back counts and t as their positions.
        int all=0;
        ref int tbl=ref Unsafe.As<Step,int>(ref MemoryMarshal.GetArrayDataReference(free));
        ref int seq=ref Unsafe.Add(ref tbl,t+1);tbl=0;
        if(same)
        {
            for(int i=0;i<t;++i)
            {
                Unsafe.Add(ref seq,all)=i;
                all+=A(e,i).back==0?0:1;
                Unsafe.Add(ref tbl,i+1)=all;
            }
            positiveCount=all;
            Same(st,e,t);
            for(int i=0;i<q;++i)st[i].j=0;
        }
        else
        {
            // The input has been fully consumed. Recycle it for two
            // ulong tables and one int table (20*t+84 <= 4000084 bytes).
            // space has 2*n+32 ints, first used for prefix costs, then
            // for the regular cut lookup and finally the other partition.
            // If we change plans after this, Restore rebuilds the lookup.
            ref byte scratch=ref MemoryMarshal.GetArrayDataReference(input);
            ref ulong start=ref Unsafe.As<byte,ulong>(ref scratch);
            ref ulong dst=ref Unsafe.As<int,ulong>(ref MemoryMarshal.GetArrayDataReference(space));
            ref ulong prefix=ref Unsafe.Add(ref start,t+9);prefix=0;
            ref int rank=ref Unsafe.As<ulong,int>(ref Unsafe.Add(ref prefix,t+1));rank=0;
            // The low 16 bits store a price bucket. The high 48 bits
            // hold (cost << 17) + [pair].  A query selects <= 100000
            // pairs. Total full-cover cost <= 2*n/3*10^9: a component
            // of d>=2 edges uses at most ceil(d/2) interior vertices.
            // Thus its prefix costs fit in 47 bits, and unsigned 64-bit
            // prefix differences safely recover both charge and pair count.
            for(int i=0;i<t;i++)
            {
                Step z=A(e,i);
                Unsafe.Add(ref seq,all)=i;all+=z.back==0?0:1;Unsafe.Add(ref tbl,i+1)=all;
                Unsafe.Add(ref start,A(off,z.id)++)=(ulong)(uint)(i>>6)|((ulong)(uint)z.cost<<33)|((ulong)(uint)(z.size-1)<<16);
            }
            // The one-cell gap between the stable partitions avoids a
            // conditional scatter. Skip it on the next pass instead of
            // moving the whole one-bit partition back by a cell.
            positiveCount=all;
            int hole=t;
            for(int bit=1<<BitOperations.Log2((uint)(t-1));bit>=64;bit>>=1)
            {
                int zeros=(t&(-2*bit))+Math.Min(t&(2*bit-1),bit)*2;
                zeros>>=1;
                ulong key=(uint)(bit>>6);
                int j=0,k=zeros+1;
                ulong mass=0;
                int index=0;
                for(int gap=0;gap<2;gap++)
                {
                    int end=gap==0?hole:t;
                    ref ulong cur=ref Unsafe.Add(ref start,gap);
                    for(;index<end;index++)
                    {
                        ulong v=Unsafe.Add(ref cur,index);
                        int mask=(int)((long)((v&key)-1)>>63);
                        Unsafe.Add(ref dst,j)=v;Unsafe.Add(ref dst,k)=v;
                        j-=mask;k+=1+mask;
                        Unsafe.Add(ref rank,index+1)=j;
                        mass+=(v>>16)&(ulong)mask;
                        Unsafe.Add(ref prefix,index+1)=mass;
                    }
                }
                hole=zeros;
                ref ulong sw=ref start;start=ref dst;dst=ref sw;
                ref Work w=ref st[0];
                for(int i=0;i<q;i++)
                {
                    int l=Unsafe.Add(ref rank,w.l),r=Unsafe.Add(ref rank,w.r);
                    ulong tot=Unsafe.Add(ref prefix,w.r)-Unsafe.Add(ref prefix,w.l);
                    long cost=(long)(tot>>17);
                    int take=(int)~((w.x-cost)>>63);
                    w.x-=cost&take;
                    w.rank+=bit&take;
                    int length=r-l+((int)tot&131071);
                    w.k+=length&take;
                    w.j=length+((w.j-2*length)&take);
                    w.l=l+((w.l+zeros-2*l)&take);
                    w.r=r+((w.r+zeros-2*r)&take);
                    w=ref Unsafe.Add(ref w,1);
                }
            }
        }
        return Resolve(st,e,t,cut,m);
    }
    [MethodImpl(Hot)]
    static void Same(Work[] st,Step[] e,int t)
    {
        var rows=new Row[t+1];
        int a=st[0].a,g=requests[0].b-a;
        Row row=default;
        for(int i=0;i<t;i++)
        {
            Step z=e[i];
            if((uint)(z.id-a)<(uint)g){row.count++;row.sum+=z.cost;row.k+=z.size;}
            rows[i+1]=row;
        }
        for(int i=0;i<q;i++)
        {
            ref Work w=ref st[i];int lo=0,hi=t+1;
            while(hi-lo>1)
            {
                int mid=(lo+hi)>>1;
                if(rows[mid].sum<=w.x)lo=mid;else hi=mid;
            }
            w.x-=rows[lo].sum;w.k=rows[lo].k;w.rank=lo;
            w.r=lo<t?1:0;w.l=0;
        }
    }
    static void Finish(Step[] e,int t,int[] head,int[] link,Work[] st,int m)
    {
        // Write d[i] = f[i]-f[i-1]. Then d[i+2] >= d[i]:
        // xor two optimal matchings of sizes i-1 and i+2 (size counts
        // covered path edges, not private leaves). An alternating path
        // has size imbalance at most 2. A positive-imbalance path exists;
        // swapping it produces sizes i and i+1 at the same combined cost.
        // On the lower hull, both back=d[k] and next=d[k+1] therefore
        // never decrease: on a pair this follows from that exchange, on
        // a single from d[k] <= d[k+1] <= d[k+2] at both hull vertices.
        // Hence back = max of earlier back values, and next = min of
        // later pre-step next values. For either step length the value
        // immediately before a step is price-back. Two monotone sweeps
        // suffice, with no dynamic segment-tree rebuilding.
        var maxima=new int[m+(m+15)/16+(m+255)/256+(m+4095)/4096+(m+65535)/65536+2];
        Sweep(e,t,head,link,st,maxima,m,false);
        Array.Clear(maxima);
        Sweep(e,t,head,link,st,maxima,m,true);
    }

    [MethodImpl(Hot)]
    static void Sweep(Step[] e,int t,int[] head,int[] link,Work[] st,int[] v,int n,bool rev)
    {
        int p0=n,p1=p0+((n+15)>>4),p2=p1+((n+255)>>8),p3=p2+((n+4095)>>12);
        // All unpaid penalty checks use the same max tree; reverse the
        // order of prices in the reverse sweep.
        int top=0;
        int dir=rev?-1:1;
        for(int i=rev?t:0;;i+=dir)
        {
            for(int j=head[i]-1;j>=0;j=link[j]-1)
            {
                ref Work z=ref st[j];
                int low=rev?Never-z.j:z.k;
                if((rev && z.k==0)||top<low)continue;
                int a=z.a,b=requests[j].b,off=0;
                for(;;)
                {
                    while(a<b&&(a&15)!=0)
                        if(A(v,off+a++)>=low)goto Hit;
                    while(a<b&&(b&15)!=0)
                        if(A(v,off+ --b)>=low)goto Hit;
                    if(a>=b)break;
                    a>>=4;b>>=4;off=off==0?p0:off==p0?p1:off==p1?p2:p3;
                }
                continue;
                Hit:
                ans[requests[j].id]--; z.k=0;
            }
            if(rev?i==0:i==t)break;
            ref Step step=ref A(e,rev?i-1:i);
            int k=step.id,value=rev?Never-(step.price-step.back):step.back;
            A(v,k)=value;
            k>>=4;
            if(A(v,p0+k)>=value)continue;
            A(v,p0+k)=value;
            k>>=4;
            if(A(v,p1+k)>=value)continue;
            A(v,p1+k)=value;
            k>>=4;
            if(A(v,p2+k)>=value)continue;
            A(v,p2+k)=value;
            k>>=4;
            A(v,p3+k)=Math.Max(A(v,p3+k),value);
            top=Math.Max(top,value);
        }
    }

    // Exact fallback for paths without frequent separators. Each segment
    // has four profiles indexed by the two endpoint edges reserved for
    // crossing dominoes. A merge either uses the crossing domino or not.
    struct Node { public int l,m,f,begin,len,shift; }
    struct Joint
    {
        public long cost;
        public int price, code, d1,d2,d3;
        public int k { [MethodImpl(Inline)] get=>code&262143; }
        public int a { [MethodImpl(Inline)] get=>(code>>18)&3; }
        public int b { [MethodImpl(Inline)] get=>(code>>20)&3; }
        public int d { [MethodImpl(Inline)] get=>code>>22; }
    }
    static Node[] nodes;
    static byte[] need;
    static int[] bins,diff;
    static long[] F;
    static Joint[] P;
    static int mem,count,bound;
    static void Mark(int v,int a,int b,int l,int r)
    {
        if(l<=a&&b<=r){if(need[v]==0)bound+=(b-a)*4+1;need[v]=1;return;}
        int mid=(a+b)>>1;
        if(l<mid)Mark(2*v,a,mid,l,r);
        if(r>mid)Mark(2*v+1,mid,b,l,r);
    }

    [MethodImpl(Hot)]
    static void Build(int v,int l,int r)
    {
        int m=r-l,mid=(l+r)>>1;
        ref Node s=ref nodes[v];
        s.l=l;s.m=m;s.f=mem;mem+=4*(m+1);
        int target=s.f;
        if(m==1)
        {
            F[target]=F[target+2]=F[target+4]=0;
            F[target+1]=Math.Min(c[l],c[r]);
        }
        else
        {
            Build(2*v,l,mid); Build(2*v+1,mid,r);
            ref Node x=ref nodes[2*v];ref Node y=ref nodes[2*v+1];
            int aa=x.m+1,bb=y.m+1;
            for(int t=0;t<8;t++)
            {
                int a=t<4?x.f:y.f;
                int width=t<4?aa:bb;
                int side=t&3;
                int d=t<4?side*aa:(aa*4+side*bb);
                int max=width-1-(side&1)-(side>>1),h=a+side*width;
                int j=0;
                for(;j+2<=max;j++)diff[d+j]=(int)(F[h+j+2]-F[h+j]);
                for(;j<=max;j++)diff[d+j]=Never;
            }
            ref long f=ref F[0];ref int ds=ref diff[0];
            for(int state=0;state<4;state++)
            {
                int L=state>>1,R=state&1,sz=m-L-R;
                int dest=target+state*(m+1);
                for(int u=0;u<=sz;u++)Unsafe.Add(ref f,dest+u)=Inf;
                for(int z=0;z<=1;z++)
                {
                    int ax=aa-1-L-z,by=bb-1-R-z;
                    int dx=(2*L+z)*aa,dy=(2*z+R)*bb;
                    long add=z*c[mid];
                    for(int i=0;i<2&&i<=ax;i++)for(int j=0;j<2&&j<=by;j++)
                    {
                        int u=dx+i,t=4*aa+dy+j,k=dest+i+j+2*z;
                        long a=Unsafe.Add(ref f,x.f+u)+Unsafe.Add(ref f,y.f+dy+j)+add;
                        Unsafe.Add(ref f,k)=Math.Min(Unsafe.Add(ref f,k),a);
                        int left=((ax-i)>>1)+((by-j)>>1);
                        for(;left>0;left--)
                        {
                            int da=Unsafe.Add(ref ds,u),db=Unsafe.Add(ref ds,t);
                            int take=da<=db?2:0;
                            a+=Math.Min(da,db);u+=take;t+=2-take;k+=2;
                            Unsafe.Add(ref f,k)=Math.Min(Unsafe.Add(ref f,k),a);
                        }
                    }
                }
            }
        }
        if(need[v]!=0)MakeHull(ref s);
    }

    [MethodImpl(Inline)]
    static int NextEdge(int addr,int k,int end,out int step)
    {
        step=1;
        if(k>=end)return Never;
        long a=F[addr+k],one=(F[addr+k+1]-a)*2;
        long both=k+1<end?F[addr+k+2]-a:Inf;
        if(both<=one){step=2;return(int)both;}
        return(int)one;
    }
    [MethodImpl(Hot)]
    static void MakeHull(ref Node node)
    {
        int m=node.m,addr=node.f,s=m+1;
        int a=0,b=0,d=0,h=0,price=0;
        int x=NextEdge(addr,0,m,out int xs), y=NextEdge(addr+s,0,m-1,out int ys);
        int z=NextEdge(addr+2*s,0,m-1,out int zs),w=NextEdge(addr+3*s,0,m-2,out int ws);
        node.begin=count;
        for(;;)
        {
            long cost=F[addr+a],c1=F[addr+s+b],c2=F[addr+2*s+d];
            long c3=m==1?c1:F[addr+3*s+h];
            int code=a|((a-b)<<18)|((a-d)<<20)|((m==1?3:b-h)<<22);
            P[count++]=new Joint{price=price,cost=cost,code=code,d1=(int)(c1-cost),d2=(int)(c2-cost),d3=(int)(c3-c1)};
            price=Math.Min(Math.Min(x,y),Math.Min(z,w));
            if(price==Never)break;
            while(x==price){a+=xs;x=NextEdge(addr,a,m,out xs);}
            while(y==price){b+=ys;y=NextEdge(addr+s,b,m-1,out ys);}
            while(z==price){d+=zs;z=NextEdge(addr+2*s,d,m-1,out zs);}
            while(w==price){h+=ws;w=NextEdge(addr+3*s,h,m-2,out ws);}
        }
        int len=node.len=count-node.begin;
        if(len>=8)
        {
            int shift=0,last=P[count-1].price;
            while((last>>shift)>=len)shift++;
            node.shift=shift;
            int k=node.begin;
            for(int i=0;i<len;i++)
            {
                while(k+1<count && (P[k+1].price>>shift)<=i)k++;
                bins[node.begin+i]=k;
            }
        }
    }

    struct Item {public int lo,hi,shift,last,edge,f,m;}
    [MethodImpl(Hot)]
    static void Gather(int v,int l,int r,Span<Item> z, ref int cnt)
    {
        ref var a=ref nodes[v];
        if(l<=a.l&&a.l+a.m<=r)
        {
            z[cnt++]=new Item{lo=a.begin,hi=a.begin+a.len-1,last=a.begin+a.len-1,
                m=a.m,shift=a.shift,f=a.f,edge=c[a.l]};return;
        }
        int mid=a.l+(a.m>>1);
        if(l<mid)Gather(2*v,l,r,z,ref cnt);
        if(r>mid)Gather(2*v+1,l,r,z,ref cnt);
    }
    [MethodImpl(Inline)]
    static ref Joint Get(ref Item s,int p)
    {
        int l=s.lo,h=s.hi,j=s.last;
        if(A(P,j).price<=p && (j==h||A(P,j+1).price>p))return ref A(P,j);
        if(h-l>=7)
        {
            int b=p>>s.shift;
            if(b>h-l)l=h;
            else {h=A(bins,l+b);if(b>0)l=A(bins,l+b-1);}
        }
        while(l<h)
        {
            int k=(l+h+1)>>1;
            if(A(P,k).price<=p)l=k;else h=k-1;
        }
        s.last=l;return ref A(P,l);
    }

    // At a fixed doubled reward p, smaller 2*cost - p*k wins.
    // Only the differences from each local optimum need a tie-break.
    // Reserving one endpoint changes the preferred k by at most two
    // (the alternating path containing the reserved edge).
    [MethodImpl(Hot)]
    static int Evaluate(Span<Item> parts,int p,out long cost)
    {
        ref var j=ref Get(ref parts[0],p);
        int k=j.k;long sum=j.cost,step=((long)p<<8)+1;
        long d0=0,d1=((long)j.d1<<9)+step*j.a;
        for(int i=1;i<parts.Length;i++)
        {
            ref var block=ref parts[i];
            ref var v=ref Get(ref block,p);
            sum+=v.cost;k+=v.k;
            long cross=d1+((long)block.edge<<9)-2*step;
            long keep=Math.Min(d0,cross+((long)v.d2<<9)+step*v.b);
            if(i+1<parts.Length)
            {
                long alt=v.d==3?d0:Math.Min(d0,cross+((long)v.d3<<9)+step*v.d);
                d1=alt+((long)v.d1<<9)+step*v.a;
            }
            d0=keep;
        }
        long penalty=(d0+128)>>8;
        int diff=(int)(d0-(penalty<<8));
        cost=sum+((penalty-(long)p*diff)>>1);
        return k-diff;
    }

    struct EO
    {
        public long e,o;
        public EO(long e,long o){this.e=e;this.o=o;}
        [MethodImpl(Inline)]
        public EO Plus(EO a)=>new EO(Math.Min(e+a.e,o+a.o),Math.Min(e+a.o,o+a.e));
        [MethodImpl(Inline)]
        public EO Best(EO a)=>new EO(Math.Min(e,a.e),Math.Min(o,a.o));
    }
    [MethodImpl(Inline)]
    static EO Both(int addr,int k,int m,int p)
    {
        if(m<0)return new EO(Inf,Inf);
        long z=2*F[addr+k]-(long)p*k;
        long other=k>0?2*F[addr+k-1]-(long)p*(k-1):Inf;
        if(k<m)other=Math.Min(other,2*F[addr+k+1]-(long)p*(k+1));
        return (k&1)==0?new EO(z,other):new EO(other,z);
    }
    [MethodImpl(Hot)]
    static long Opposite(Span<Item> parts,int p,int odd)
    {
        EO a=new EO(0,Inf),b=new EO(Inf,Inf);
        for(int i=0;i<parts.Length;i++)
        {
            ref var block=ref parts[i];
            ref var v=ref Get(ref block,p);
            int k=v.k,adr=block.f,m=block.m,s=m+1;
            long join=2L*block.edge-2L*p;
            b.e+=join;b.o+=join;
            var z=a.Plus(Both(adr,k,m,p)).Best(b.Plus(Both(adr+2*s,k-v.b,m-1,p)));
            if(i+1<parts.Length)b=a.Plus(Both(adr+s,k-v.a,m-1,p)).Best(b.Plus(Both(adr+3*s,k-v.a-v.d,m-2,p)));
            a=z;
        }
        return odd==0?a.e:a.o;
    }
    [MethodImpl(Hot)]
    static int Solve(Query u)
    {
        Span<Item> a=stackalloc Item[40]; int t=0;
        Gather(1,u.l,u.r,a,ref t);a=a.Slice(0,t);
        int m=u.r-u.l;long x=u.x;
        if(t==1)
        {
            int l=0,h=m+1;
            while(l+1<h){int mid=(l+h)>>1;if(F[a[0].f+mid]<=x)l=mid;else h=mid;}
            return m-l;
        }
        int lo=0,hi=2000000000,k0=0,k1=Evaluate(a,hi,out long y1);
        long y0=0;if(y1<=x)return 0;
        int pos=0;
        for(int i=1;i<t;i++)if(a[i].m>a[pos].m)pos=i;
        Item root=a[pos];int l0=root.lo,h0=root.hi;
        long estimate=(long)((double)x*root.m/m);
        while(l0<h0){int k=(l0+h0+1)>>1;if(P[k].cost<=estimate)l0=k;else h0=k-1;}
        int seed=P[l0].price;
        for(int iter=0;lo+1<hi;iter++)
        {
            int p;
            if(iter==0 && seed>0 && seed<hi)p=seed;
            else if(iter>=18)p=lo+((hi-lo)>>1);
            else if(iter<5 && k1-k0>12)p=lo+(int)((double)(x-y0)*(hi-lo)/(y1-y0));
            else p=(int)(2*(y1-y0)/(k1-k0));
            p=Math.Clamp(p,lo+1,hi-1);
            int k=Evaluate(a,p,out long y);
            if(y==x)return m-k;
            if(y<x){lo=p;k0=k;y0=y;}
            else
            {
                hi=p;k1=k;y1=y;
                if(2*(y-y0)==(long)p*(k-k0))break;
            }
        }
        int cover=k0+(int)Math.Min(k1-k0,2*(x-y0)/hi);
        if(cover>k0 && cover<k1 && ((cover^k1)&1)!=0 &&
           Opposite(a,hi,cover&1)+(long)hi*cover>2*x)cover--;
        return m-cover;
    }
    [MethodImpl(Hot)]
    static void General()
    {
        int bits=BitOperations.Log2((uint)n)+1;
        nodes=new Node[4*n+8];need=new byte[nodes.Length];
        for(int i=0;i<q;i++)Mark(1,0,n-1,requests[i].l,requests[i].r);
        F=GC.AllocateUninitializedArray<long>(4*n*(bits+3)+32);
        P=GC.AllocateUninitializedArray<Joint>(bound+8);
        bins=GC.AllocateUninitializedArray<int>(bound+8);
        diff=new int[4*n+32];
        Build(1,0,n-1);
        for(int i=0;i<q;i++){Query u=requests[i];ans[u.id]=Solve(u);}
    }
}
