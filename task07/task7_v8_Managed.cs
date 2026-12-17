// CodeRun Snow #7. Pure C# / .NET 8. Input: one path and up to 50000 range queries.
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
    static int[] c,ans;
    static int n,q;
    static byte[] input=new byte[1<<22];
    static int at;
    struct Query { public long x; public int l,r,id; }
    static Query[] requests;
    [MethodImpl(Inline)]
    static ref T A<T>(T[] v,int i) => ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(v),i);

    [MethodImpl(Inline)]
    static long Next()
    {
        byte[] v=input; int i=at;
        while(v[i]<=32)i++;
        long x=v[i++]-48;
        while(v[i]>32)x=x*10+v[i++]-48;
        at=i+1;return x;
    }
    [MethodImpl(Inline)]
    static int ReadCost()
    {
        int i=at;
        while(A(input,i)<=32)i++;
        ulong a=Unsafe.ReadUnaligned<ulong>(ref A(input,i));
        int x;
        if(BitConverter.IsLittleEndian && (a&0xf0f0f0f0f0f0f0f0UL)==0x3030303030303030UL)
        {
            a&=0x0f0f0f0f0f0f0f0fUL;
            a=(a*10+(a>>8))&0x00ff00ff00ff00ffUL;
            a=(a*100+(a>>16))&0x0000ffff0000ffffUL;
            x=(int)(a*10000+(a>>32));i+=8;
        }
        else x=A(input,i++)-48;
        while(A(input,i)>32)x=x*10+A(input,i++)-48;
        at=i+1;return x;
    }
    static void GetInput()
    {
        int len=0; Stream b=Console.OpenStandardInput();
        while(true)
        {
            if(len+16>=input.Length) Array.Resize(ref input,input.Length*2);
            int k=b.Read(input,len,input.Length-len-16); if(k==0)break;
            len+=k;
        }
    }

    // A tile is one path edge, or two consecutive edges. A monomer costs
    // min(c[i],c[i+1]), a domino c[i+1]. Tiling k distinct edges corresponds
    // exactly to covering at least k edges. Surplus edges may be left out.
    static readonly long[] dp0=new long[Limit+16],dp1=new long[Limit+16],dp2=new long[Limit+16];
    [MethodImpl(Inline)]
    static void Advance(long[] prev2,long[] prev,long[] cur,int m,int single,int both)
    {
        cur[0]=0;prev[m]=Inf;
        cur[1]=Math.Min(prev[1],single);
        ref long a=ref prev[0];ref long b=ref prev2[0];ref long d=ref cur[0];
        if(Vector512.IsHardwareAccelerated && m>=6)
        {
            var s=Vector512.Create((long)single);var t=Vector512.Create((long)both);
            // Up to seven unused, padded cells are overwritten each turn.
            for(int k=2;k<=m;k+=8)
            {
                var x=Vector512.LoadUnsafe(ref Unsafe.Add(ref a,k));
                var y=Vector512.LoadUnsafe(ref Unsafe.Add(ref a,k-1))+s;
                var z=Vector512.LoadUnsafe(ref Unsafe.Add(ref b,k-2))+t;
                Vector512.Min(x,Vector512.Min(y,z)).StoreUnsafe(ref Unsafe.Add(ref d,k));
            }
        }
        else if(Vector256.IsHardwareAccelerated && m>=4)
        {
            var s=Vector256.Create((long)single);var t=Vector256.Create((long)both);
            for(int k=2;k<=m;k+=4)
            {
                var x=Vector256.LoadUnsafe(ref Unsafe.Add(ref a,k));
                var y=Vector256.LoadUnsafe(ref Unsafe.Add(ref a,k-1))+s;
                var z=Vector256.LoadUnsafe(ref Unsafe.Add(ref b,k-2))+t;
                Vector256.Min(x,Vector256.Min(y,z)).StoreUnsafe(ref Unsafe.Add(ref d,k));
            }
        }
        else for(int k=2;k<=m;k++)
            Unsafe.Add(ref d,k)=Math.Min(Unsafe.Add(ref a,k),Math.Min(Unsafe.Add(ref a,k-1)+single,Unsafe.Add(ref b,k-2)+both));
    }

    [MethodImpl(Hot)]
    static long[] Profile(int l, int r, bool allowFirst, bool allowLast)
    {
        long[] prev2=dp0, prev=dp1, cur=dp2;
        prev[0]=0;
        for(int i=l+1;i<=r;i++)
        {
            int m=i-l;
            int a=!allowFirst&&i==l+1?Never:c[i-1];
            int b=!allowLast&&i==r?Never:c[i];
            int single=Math.Min(a,b), both=c[i-1];
            Advance(prev2,prev,cur,m,single,both);
            long[] tmp=prev2;prev2=prev;prev=cur;cur=tmp;
        }
        return prev;
    }

    static int Simple(int l, int r, long x)
    {
        long[] f=Profile(l,r,true,true);
        int k=r-l;
        while(f[k]>x)k--;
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

    [MethodImpl(Hot)]
    static void ReadQueries()
    {
        n=(int)Next(); int t=(int)Next();
        c=new int[n]; ans=new int[t]; requests=new Query[t];
        int lo=Never,hi=0;int inc=0,dec=0,longest=0;
        long[] pref=new long[n+1],pack=new long[n];int[] rem=new int[n];
        for(int i=0;i<n;i++)
        {
            int v=c[i]=ReadCost();
            lo=Math.Min(lo,v);hi=Math.Max(hi,v);pref[i+1]=pref[i]+v;
            if(i==0){rem[i]=v;continue;}
            int f=Math.Min(rem[i-1],v);pack[i]=pack[i-1]+f;rem[i]=v-f;
            inc=v>=c[i-1]?inc+1:0;dec=v<=c[i-1]?dec+1:0;
            longest=Math.Max(longest,Math.Max(inc,dec));
        }
        int[] up=null,down=null;
        if(longest>=24 && lo!=hi)
        {
            up=new int[n];down=new int[n];alt=new long[n+2];
            alt[2]=c[0];
            for(int i=1;i<n;i++){
                alt[i+2]=alt[i]+c[i];
                up[i]=c[i]>=c[i-1]?up[i-1]:i;down[i]=c[i]<=c[i-1]?down[i-1]:i;
            }
        }
        for(int id=0;id<t;id++)
        {
            int l=(int)Next()-1,r=(int)Next()-1,m=r-l;long x=Next();
            if(m==0||x>=(pref[r+1]-pref[l])/2)continue;
            if(x<lo){ans[id]=m;continue;}
            if(lo==hi){ans[id]=(int)Math.Max(0,m-2*(x/lo));continue;}
            if(up!=null && (up[r]<=l || down[r]<=l)){ans[id]=Ordered(l,r,x,down[r]<=l);continue;}
            if(m<22){ans[id]=Simple(l,r,x);continue;}
            // The min full-cover cost is the dual packing value. A local
            // forward scan can join the precomputed suffix as soon as the
            // residual agrees; otherwise the exact solver handles the query.
            if(x>=(pref[r+1]-pref[l])/16)
            {
                int d=c[l],j=l;long sum=0;
                for(;j<r && j<l+20 && d!=rem[j];j++)
                {
                    int take=Math.Min(d,c[j+1]);sum+=take;d=c[j+1]-take;
                }
                if((j==r || d==rem[j]) && sum+pack[r]-pack[j]<=x)continue;
            }
            requests[q++]=new Query{l=l,r=r,id=id,x=x};
        }
        if(q>=128&&n>=1024&&lo>hi/2)Band(lo,hi);
        else Compact(hi);
    }

    [MethodImpl(Hot)]
    static void Write()
    {
        byte[] z=new byte[ans.Length*8+32];int w=0;
        foreach(int val in ans)
        {
            int i=w,x=val;
            do{z[w++]=(byte)(48+x%10);x/=10;}while(x!=0);
            for(int j=w-1;i<j;i++,j--){byte v=z[i];z[i]=z[j];z[j]=v;}
            z[w++]=10;
        }
        Console.OpenStandardOutput().Write(z,0,w);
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
        int small=0;
        for(int i=0;i<q;i++)if(requests[i].x<=2L*top)small++;
        if(small*8<q*7)return;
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
        public int price, group, back, next;
        public int size { [MethodImpl(Inline)] get=>1+(int)((uint)group>>31); }
        public int id { [MethodImpl(Inline)] get=>group&Never; }
        public int cost { [MethodImpl(Inline)] get=>group<0?price:price>>1; }
    }
    struct EdgeCurve { public long paid; public int price,k,back,next; }
    struct Work { public long x; public int l,r,rank,k,j,a,b; }
    struct Row { public long sum; public int count, k; }
    struct Gap { public int back,next; }
    [MethodImpl(Inline)]
    static Gap Combine(Gap a,Gap b)=>new Gap{back=Math.Max(a.back,b.back),next=Math.Min(a.next,b.next)};

    // The tiles are matchings on a path with one private leaf for
    // each monomer. An alternating component changes coverage by at
    // most two. Thus the even and odd profiles are separately convex,
    // and supporting lines have steps of one or two cells.
    [MethodImpl(Hot)]
    static int Steps(int l,int r,bool left,bool right,int group,Step[] s,int start,out int first)
    {
        var f=Profile(l,r,left,right);
        int m=r-l; first=m==0?Never:(int)f[1];
        for(int i=0;i<m;)
        {
            long one=2*(f[i+1]-f[i]);
            long two=i+2<=m?f[i+2]-f[i]:Inf;
            bool pair=two<one;
            i+=pair?2:1;
            s[start++]=new Step { price=(int)Math.Min(one,two),group=group|(pair?int.MinValue:0),
                 back=(int)(f[i]-f[i-1]),next=i==m?Never:(int)(f[i+1]-f[i]) };
        }
        return start;
    }
    [MethodImpl(Hot)]
    static void SortSteps(Step[] e,int count)
    {
        var tmp=new Step[count];int[] h=new int[65536];
        for(int sh=0;sh<=16;sh+=16)
        {
            var a=sh==0?e:tmp;var b=sh==0?tmp:e;
            Array.Clear(h);
            for(int i=0;i<count;i++)h[(a[i].price>>sh)&65535]++;
            int k=0;
            for(int i=0;i<h.Length;i++){int v=h[i];h[i]=k;k+=v;}
            for(int i=0;i<count;i++){Step x=a[i];b[h[(x.price>>sh)&65535]++]=x;}
        }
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
            before[i+1]+=m-t;after[i+len-1]+=m-t;
        }
        for(int i=1;i<n;i++){before[i]+=before[i-1];after[i]+=after[i-1];}
        return m;
    }

    [MethodImpl(Hot)]
    static bool Islands(bool witness)
    {
        int[] cut=new int[n+1],before=new int[n+1],after=new int[n+1];int m=0;
        long work=0;
        if(witness)m=Certify(cut,before,after);
        else
        {
            for(int i=0;i<n;i++)
            {
                before[i]=m;
                if(blocked!=null?blocked[i]:c[i]>=(i==0?0:c[i-1])+(i+1==n?0:c[i+1]))cut[m++]=i;
                after[i]=m;
            }
        }
        for(int i=1;i<m;i++)
        {
            int z=cut[i]-cut[i-1];if(z>Limit)return false;work+=(long)z*z;
        }
        if(m<2)return false;
        int cap=0;
        for(int i=0;i<q;i++)
        {
            Query u=requests[i]; int a=before[u.l],b=after[u.r]-1;
            int x=a>b?u.r-u.l:cut[a]-u.l,y=a>b?0:u.r-cut[b];
            if(x>Limit || y>Limit)return false;
            cap+=x+y+1;work+=(long)x*x+(long)y*y;
        }
        if(work>430000000)return false;
        Step[] e=new Step[n];
        int size=1;
        while(size<m)size<<=1;
        var gap=new Gap[2*size];
        int[] off=new int[m+1];
        int t=0;
        for(int i=0;i<m-1;i++)
        {
            off[i]=t;
            t=Steps(cut[i],cut[i+1],false,false,i,e,t,out gap[size+i].next);
        }
        off[m-1]=t;
        for(int i=m-1;i<size;i++)gap[size+i].next=Never;
        for(int i=size-1;i>0;i--)gap[i]=Combine(gap[2*i],gap[2*i+1]);
        var fringe=new EdgeCurve[cap+1];
        fringe[0]=new EdgeCurve{price=Never,next=Never};
        var xx=new Step[Limit+1];var yy=new Step[Limit+1];
        var st=new Work[q];
        int used=1,active=0;
        for(int i=0;i<q;i++)
        {
            var u=requests[i];int a=before[u.l],b=after[u.r]-1;
            if(a>b){ans[u.id]=Simple(u.l,u.r,u.x);continue;}
            requests[active]=u;
            st[active]=new Work{x=u.x,l=off[a],r=off[b],a=a,b=b,j=used};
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
                if(xx[x].price==p){z=xx[x++];xb=z.back;xn=z.next;}
                else {z=yy[y++];yb=z.back;yn=z.next;}
                k+=z.size;sum+=z.cost;
            }
        }
        q=active;if(q==0)return true;
        SortSteps(e,t);
        // Price rank is the key, original component order the position.
        // Consume a whole prefix of each interval with one shared,
        // streaming wavelet-matrix level per bit of the rank.
        var src=new ulong[t+2];var dest=new ulong[t+2];var rows=new Row[t+1];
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
            if(z.a==z.b)continue;
            z.k=price-(int)left;z.j=(int)left;
            link[i]=head[z.rank];head[z.rank]=i+1;
        }
        for(int i=0;i<=t;i++)
        {
            for(int j=head[i]-1;j>=0;j=link[j]-1)
            {
                var z=st[j];
                if(Correct(gap,size+z.a,size+z.b,z.k,z.j))ans[requests[j].id]--;
            }
            if(i==t)break;
            var step=e[i];int k=size+step.id;
            gap[k]=new Gap{back=step.back,next=step.next};
            for(k>>=1;k!=0;k>>=1)
            {
                var v=Combine(gap[k*2],gap[k*2+1]);
                if(gap[k].next==v.next && gap[k].back==v.back)break;
                gap[k]=v;
            }
        }
        return true;
    }

    [MethodImpl(Inline)]
    static bool Correct(Gap[] g,int l,int r,int low,int high)
    {
        for(;l<r;l>>=1,r>>=1)
        {
            if((l&1)!=0){Gap z=g[l++];if(z.back>=low || z.next<=high)return true;}
            if((r&1)!=0){Gap z=g[--r];if(z.back>=low || z.next<=high)return true;}
        }
        return false;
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
