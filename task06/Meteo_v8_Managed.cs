// CodeRun Snow, #6. All C#, .NET 8. No unsafe compilation switch needed.
using System;
using System.IO;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.X86;

[assembly: System.Diagnostics.Debuggable(System.Diagnostics.DebuggableAttribute.DebuggingModes.IgnoreSymbolStoreSequencePoints)]
static class Program
{
    const MethodImplOptions Hot=MethodImplOptions.AggressiveOptimization, Inline=MethodImplOptions.AggressiveInlining;
    const int Cap=1000008, B=1<<18, Id=(1<<20)-1, Flag=1<<30, Child=1<<29;
    static Stream input=Console.OpenStandardInput(), output=Console.OpenStandardOutput();
    static readonly byte[] src=new byte[B+64], dst=new byte[B+64];
    static int p,end,w;
    static readonly uint[] lead=new uint[1501], trail=new uint[1000];
    static Vector128<byte>[] sh=new Vector128<byte>[128];
    static readonly int[] par=new int[Cap], aux=new int[Cap], path=new int[Cap];
    static readonly ulong[] state=new ulong[Cap];static ulong[] spill;
    static readonly byte[] deg=new byte[Cap];

    [MethodImpl(Inline)]
    static ref T At<T>(T[] a,int i) => ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(a),i);

    static void Init()
    {
        for(int i=0;i<1000;i++)
        {
            uint x=(uint)(48+i/100)|((uint)(48+i/10%10)<<8)|((uint)(48+i%10)<<16);
            trail[i]=x;
            int k=(i<100?1:0)+(i<10?1:0);
            lead[i]=(x>>(8*k))|((uint)(3-k)<<24);
        }
        for(int i=1000;i<=1500;i++)lead[i]=49u|(trail[i-1000]<<8);
        Span<byte> mask=stackalloc byte[16];
        for(int i=1;i<=7;i++) for(int j=i+2;j<=i+8;j++)
        {
            mask.Fill(128);
            for(int t=0;t<i;t++)mask[8-i+t]=(byte)t;
            for(int t=i+1;t<j;t++)mask[16-j+t]=(byte)t;
            sh[i*16+j]=Vector128.LoadUnsafe(ref mask[0]);
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool Fill()
    {
        int keep=end-p;
        if(keep!=0)Buffer.BlockCopy(src,p,src,0,keep);
        p=0; int b=input.Read(src,keep,B-keep);end=keep+b;
        return b>0;
    }
    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Num()
    {
        int x=0;
        for(;;)
        {
            if(p==end&&!Fill()) return 0;
            if(src[p]>32)break;
            p++;
        }
        for(;;)
        {
            if(p==end&&!Fill())break;
            int t=src[p++]-48;
            if((uint)t>9)break;
            x=x*10+t;
        }
        return x;
    }
    [MethodImpl(Inline)]
    static void Pair(ref byte buf, ref Vector128<byte> masks, ref int i,ref int limit,out int u,out int v)
    {
        if(Ssse3.IsSupported && i<=limit)
        {
            var a=Vector128.LoadUnsafe(ref Unsafe.Add(ref buf,i));
            uint m=(uint)Sse2.MoveMask(Sse2.CompareGreaterThan(Vector128.Create((sbyte)33),a.AsSByte()));
            int b=BitOperations.TrailingZeroCount(m);
            int c=BitOperations.TrailingZeroCount(m&(m-1));
            if((uint)(b-1)<7 && (uint)(c-b-2)<7)
            {
                i+=c+1;
                a=Ssse3.Shuffle(Sse2.Subtract(a,Vector128.Create((byte)48)),Unsafe.Add(ref masks,b*16+c));
                var h=Ssse3.MultiplyAddAdjacent(a,Vector128.Create((short)266).AsSByte());
                var z=Sse2.MultiplyAddAdjacent(h,Vector128.Create(65636).AsInt16());
                var k=Sse2.MultiplyAddAdjacent(Sse2.PackSignedSaturate(z,z),Vector128.Create(75536).AsInt16());
                u=k.GetElement(0); v=k.GetElement(1);return;
            }
        }
        p=i; u=Num();v=Num();i=p;limit=end-16;
    }
    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Flush() { output.Write(dst,0,w);w=0; }

    [MethodImpl(Inline)]
    static void Put(int x,int separator)
    {
        if(w>=B)Flush();
        if(x<1000)
        {
            uint a=At(lead,x);Unsafe.WriteUnaligned(ref At(dst,w),a);w+=(int)(a>>24);At(dst,w++)=(byte)separator;
        }
        else
        {
            int q=(int)((uint)x/1000);
            uint a=At(lead,q), b=At(trail,x-q*1000)|((uint)separator<<24);
            Unsafe.WriteUnaligned(ref At(dst,w),a);w+=(int)(a>>24)<4?(int)(a>>24):4;
            Unsafe.WriteUnaligned(ref At(dst,w),b);w+=4;
        }
    }
    [MethodImpl(Inline)]
    static void Edge(int u,int v){Put(u,32);Put(v,10);}

    [MethodImpl(Inline)]
    static Vector128<int> Four(ref byte buf, ref Vector128<byte> masks, ref int i,ref int cap)
    {
        if(Avx2.IsSupported && i<=cap-16)
        {
            var a=Vector256.LoadUnsafe(ref Unsafe.Add(ref buf,i));
            uint m=(uint)Avx2.MoveMask(Avx2.CompareGreaterThan(Vector256.Create((sbyte)33),a.AsSByte()));
            int b=BitOperations.TrailingZeroCount(m);m&=m-1;
            int c=BitOperations.TrailingZeroCount(m);m&=m-1;
            int d=BitOperations.TrailingZeroCount(m);m&=m-1;
            int e=BitOperations.TrailingZeroCount(m);
            if((uint)(b-1)<7 && (uint)(c-b-2)<7 && (uint)(d-c-2)<7 && (uint)(e-d-2)<7 && e<32)
            {
                a=Vector256.Create(a.GetLower(),Vector128.LoadUnsafe(ref Unsafe.Add(ref buf,i+c+1)));
                i+=e+1;
                var sel=Vector256.Create(Unsafe.Add(ref masks,b*16+c),Unsafe.Add(ref masks,(d-c-1)*16+e-c-1));
                var x=Avx2.Shuffle(Avx2.Subtract(a,Vector256.Create((byte)48)),sel);
                var h=Avx2.MultiplyAddAdjacent(x,Vector256.Create((short)266).AsSByte());
                var z=Avx2.MultiplyAddAdjacent(h,Vector256.Create(65636).AsInt16());
                return Sse2.MultiplyAddAdjacent(Sse2.PackSignedSaturate(z.GetLower(),z.GetUpper()),Vector128.Create(75536).AsInt16());
            }
        }
        return FourTail(ref buf,ref masks,ref i,ref cap);
    }
    [MethodImpl(MethodImplOptions.NoInlining)]
    static Vector128<int> FourTail(ref byte buf, ref Vector128<byte> masks, ref int i,ref int cap)
    {
        Pair(ref buf,ref masks,ref i,ref cap,out int a,out int b);
        Pair(ref buf,ref masks,ref i,ref cap,out int c,out int d);
        return Vector128.Create(a,b,c,d);
    }

    // The accumulator is additive modulo 2^64. Only vertices of current
    // degree <= 2 are unpacked. At that point sum(squared labels) < 2^41,
    // so sum(a,b) and |a-b| = sqrt(2*(a^2+b^2) - (a+b)^2) are exact.
    [MethodImpl(Inline)]
    static ulong Moment(int v) => ((ulong)(uint)v<<41)+(ulong)((long)v*v);
    [MethodImpl(Inline)]
    static int Sum(ulong s)=>(int)(s>>41);
    [MethodImpl(Inline)]
    static int Deg(int i)=>At(deg,i);
    [MethodImpl(Inline)]
    static void Set(int i,int to,int edge)
    {
        At(state,i)=(uint)to|((ulong)(uint)edge<<63);
        At(deg,i)=0;
    }
    [MethodImpl(Inline)]
    static void AddTerm(int v,int x)
    {
        At(state,v)+=Moment(x);
        ref byte d=ref At(deg,v);
        if(d<254)d++;
        else if(d==254){d=255;At(aux,v)=255;}
        else At(aux,v)++;
    }
    [MethodImpl(Inline)]
    static void Dec(int v,int d)
    {
        ref byte n=ref At(deg,v);
        if(n<255)n-=(byte)d;
        else {int x=At(aux,v)-=d;if(x<255)n=(byte)x;}
    }
    [MethodImpl(Hot)]
    static void DenseRead(int n,int m)
    {
        Array.Clear(state,0,n+1);
        Array.Clear(deg,0,n+1);
        ref byte buf=ref src[0];ref var masks=ref sh[0];
        int i=p,lim=end-16;
        Span<int> block=stackalloc int[512];
        ref int bx=ref MemoryMarshal.GetReference(block);
        while(m>0)
        {
            int k=Math.Min(m,256);
            for(int j=0;j+1<k;j+=2)
            {
                var f=Four(ref buf,ref masks,ref i,ref lim);
                f.StoreUnsafe(ref Unsafe.Add(ref bx,j+j));
                System.Threading.Volatile.Read(ref At(state,f[0]));
                System.Threading.Volatile.Read(ref At(state,f[1]));
                System.Threading.Volatile.Read(ref At(state,f[2]));
                System.Threading.Volatile.Read(ref At(state,f[3]));
            }
            if((k&1)!=0)Pair(ref buf,ref masks,ref i,ref lim,out block[k+k-2],out block[k+k-1]);
            for(int j=0;j<k+k;j+=2)
            {
                int a=Unsafe.Add(ref bx,j), b=Unsafe.Add(ref bx,j+1);
                AddTerm(a,b);AddTerm(b,a);
            }
            m-=k;
        }
        p=i;
    }
    [MethodImpl(Hot)]
    static bool Dense(int n,int m)
    {
        DenseRead(n,m);
        bool shortOnly=true;
        At(deg,1)=255;At(aux,1)=int.MaxValue;
        int tail=0;
        for(int t=2;t<=n;t++) {At(path,tail)=t;tail+=Deg(t)<=2?1:0;}
        for(int h=0;h<tail;h++)
        {
            if(h+24<tail)System.Threading.Volatile.Read(ref At(state,At(path,h+24)));
            int u=At(path,h);
            if(Deg(u)==0)continue;
            ulong s=At(state,u);
            int sum=Sum(s);
            if(Deg(u)==1)
            {
                Set(u,sum,0);At(state,sum)-=Moment(u);Dec(sum,1);
                At(path,tail)=sum;tail+=Deg(sum)==2?1:0;
                continue;
            }
            int delta=(int)Math.Sqrt(2*(long)(s&((1UL<<41)-1))-(long)sum*sum);
            int a=(sum+delta)>>1,b=sum-a;
            if(Deg(a)!=2)
            {
                if(Deg(b)!=2)continue;
                int x=a;a=b;b=x;
            }
            if(3*(n-1)!=2*m && Sum(At(state,a))!=u+b)
            {
                int c=Sum(At(state,a))-u;
                if(Deg(c)==2)
                {
                    Set(c,a,1);Set(a,u,1);Set(u,b,0);
                    At(state,b)-=Moment(u)+Moment(c);Dec(b,2);
                }
                else if(Deg(b)==2)
                {
                    Set(b,u,1);Set(u,a,1);Set(a,c,0);
                    At(state,c)-=Moment(a)+Moment(b);Dec(c,2);b=c;
                }
                else continue;
                shortOnly=false;
            }
            else
            {
                Set(u,a,1);Set(a,b,0);
                At(state,b)-=Moment(u)+Moment(a);Dec(b,2);
            }
            At(path,tail)=b;tail+=Deg(b)<=2?1:0;
        }
        return shortOnly;
    }
    // Contract an open chain only until a branch, a leaf, or vertex 1.
    // Endpoints retain their true sums in the high bits, with a shortcut
    // in the low bits so neighboring contractions take constant time.
    [MethodImpl(Inline)]
    static ulong Follow(int a,int v)
    {
        while(Deg(v)==2 || Deg(v)==0)
        {
            ulong x=At(state,v);
            if(Deg(v)==0)
            {
                int far=(int)x&Id;
                if(far!=v){a=far;v=(int)(x>>20)&Id;continue;}
            }
            int next=Sum(x)-a;At(deg,v)=0;
            a=v;v=next;
        }
        return ((ulong)(uint)a<<20)|(uint)v;
    }
    [MethodImpl(Inline)]
    static void Join(int a,int b,int c)
    {
        At(state,a)=(At(state,a)&(ulong.MaxValue<<41))|((ulong)(uint)c<<20)|(uint)b;
    }
    [MethodImpl(Hot)]
    static bool Peel(int n,int m)
    {
        DenseRead(n,m);
        bool shortOnly=true;
        At(deg,1)=255;At(aux,1)=int.MaxValue;
        int tail=0;
        for(int t=2;t<=n;t++){At(path,tail)=t;tail+=Deg(t)<=2?1:0;}
        for(int h=0;h<tail;h++)
        {
            if(h+24<tail)System.Threading.Volatile.Read(ref At(state,At(path,h+24)));
            int u=At(path,h);
            if(Deg(u)==0)continue;
            ulong s=At(state,u);int sum=Sum(s);
            if(Deg(u)==1)
            {
                int v=sum;
                while(Deg(v)<=2)
                {
                    int next=Sum(At(state,v))-u;
                    Set(u,v,0);u=v;v=next;
                }
                Set(u,v,0);
                At(state,v)-=Moment(u);Dec(v,1);
                At(path,tail)=v;tail+=Deg(v)==2?1:0;
                continue;
            }
            int gap=(int)Math.Sqrt(2*(long)(s&((1UL<<41)-1))-(long)sum*sum);
            int a=(sum+gap)>>1,b=sum-a;
            if(Deg(a)>2 && Deg(b)>2)continue;
            if(Deg(a)!=2){int t=a;a=b;b=t;}
            if(Deg(a)==2 && Sum(At(state,a))==u+b)
            {
                Set(u,a,1);Set(a,b,0);
                At(state,b)-=Moment(u)+Moment(a);Dec(b,2);
                At(path,tail)=b;tail+=Deg(b)<=2?1:0;
                continue;
            }
            ulong left=Follow(u,a),right=Follow(u,b);
            int x=(int)left&Id,y=(int)right&Id,i=(int)(left>>20),j=(int)(right>>20);
            At(deg,u)=0;
            if(x!=y)
            {
                Join(i,j,y);Join(j,i,x);
                continue;
            }
            shortOnly=false;
            int prev=x,node=i;
            do
            {
                int next=Sum(At(state,node))-prev;
                Set(node,prev,prev==x?0:1);prev=node;node=next;
            }while(node!=x);
            At(state,x)-=Moment(i)+Moment(j);Dec(x,2);
            At(path,tail)=x;tail+=Deg(x)<=2?1:0;
        }
        return shortOnly;
    }

    // Trees and sparse graphs: strip all hanging trees first. The remaining
    // 2-core has sum(degree - 2) = 2c-2, c = m-n+1. Hence it has at most
    // 2c-2 branch vertices. A degree-two vertex needs just the sum of its
    // neighbors mod n: entering a chain determines how to leave it.
    [MethodImpl(Inline)]
    static ulong Arc(int v) => ((ulong)(uint)v<<20) + 1;
    [MethodImpl(Hot)]
    static void Sparse(int n,int m,int c)
    {
        if(c!=0 && (spill==null || spill.Length<m))spill=new ulong[Cap+Cap/128];
        Array.Clear(state,0,n+1);
        ref byte buf=ref src[0];ref var masks=ref sh[0];
        int i=p,lim=end-16;
        int j=0;
        for(;j+1<m;j+=2)
        {
            var f=Four(ref buf,ref masks,ref i,ref lim);
            int a=f[0], b=f[1], u=f[2], v=f[3];
            At(state,a)+=Arc(b);At(state,b)+=Arc(a);
            At(state,u)+=Arc(v);At(state,v)+=Arc(u);
            if(c!=0)
            {
                At(spill,j)=((ulong)(uint)a<<20)|(uint)b;
                At(spill,j+1)=((ulong)(uint)u<<20)|(uint)v;
            }
        }
        if(j<m)
        {
            Pair(ref buf,ref masks,ref i,ref lim,out int a,out int b);
            At(state,a)+=Arc(b);At(state,b)+=Arc(a);
            if(c!=0)At(spill,j)=((ulong)(uint)a<<20)|(uint)b;
        }
        p=i;
        if(c==0)At(state,1)+=2;
        if(c==0)
        {
            int tail=0;
            for(int t=1;t<=n;t++)
            {
                At(path,tail)=t;
                tail+=(At(state,t)&Id)==1?1:0;
            }
            for(int h=0;h<tail;h++)
            {
                if(h+30<tail)System.Threading.Volatile.Read(ref At(state,At(path,h+30)));
                int u=At(path,h),v=(int)(At(state,u)>>20);
                At(state,u)--;
                At(state,v)-=Arc(u);
                At(path,tail)=v;
                tail+=(At(state,v)&Id)==1?1:0;
            }
        }
        else for(int t=1;t<=n;t++)
        {
            int u=t;
            while((At(state,u)&Id)==1)
            {
                int v=(int)(At(state,u)>>20);
                At(state,u)--;
                At(state,v)-=Arc(u);u=v;
            }
        }
        if(c==0)
        {
            Put(n,10);Put(n,32);
            for(int t=2;t<n;t++)Put((int)(At(state,t)>>20),32);
            Put((int)(At(state,n)>>20),10);
            return;
        }
        if(c==1)
        {
            // One cycle: a single starting edge replaces all direction flags.
            // Its first endpoint is explicit; its second goes in that slot.
            for(j=0;j<m;j++)
            {
                ulong edge=At(spill,j);
                int a=(int)(edge>>20),b=(int)edge&Id;
                if((At(state,a)&At(state,b)&2)==0)continue;
                At(state,a)=Arc(b);
                Put(n+2,10);Put(n,32);Put(a,32);
                for(int t=1;t<=n;t++)
                {
                    int s=(int)(At(state,t)>>20);
                    Put(s>n?s-n:s,t==n?10:32);
                }
                return;
            }
        }
        int k=0;
        for(int t=1;t<=n;t++)
        {
            ulong a=At(state,t);
            int d=(int)a&Id;
            if(d>2)
            {
                At(path,k++)=t;
                At(aux,t)=k;
                k+=d;
                At(par,t)=d;
            }
            else
            {
                int s=(int)(a>>20);
                At(par,t)=s>n?s-n:s;
            }
        }
        for(j=0;j<m;j++)
        {
            ulong edge=At(spill,j);
            int a=(int)(edge>>20),b=(int)edge&Id;
            int x=(int)At(state,a)&Id,y=(int)At(state,b)&Id;
            if(x>2 && y>0)At(path,At(aux,a)++)=b;
            if(y>2 && x>0)At(path,At(aux,b)++)=a;
        }
        Put(n+2+k,10);Put(n,32);Put(c,32);
        for(int t=1;t<=n;t++)Put(At(par,t),32);
        for(int t=0;t<k;t++)Put(At(path,t),t+1==k?10:32);
    }

    [MethodImpl(Hot)]
    static void UnpackCore(int n,int k)
    {
        int tag=Num();
        Put(n,32);Put(k==n+2?n:n-1+tag,10);
        ref byte buf=ref src[0];ref var masks=ref sh[0];
        int i=p,lim=end-16,j=1;
        for(;j+3<=n;j+=4)
        {
            var f=Four(ref buf,ref masks,ref i,ref lim);
            f.StoreUnsafe(ref At(par,j));
        }
        p=i;
        for(;j<=n;j++)At(par,j)=Num();
        if(k==n+2)
        {
            int prev=0, u=tag;
            do
            {
                int v=At(par,u)-prev;if(v<=0)v+=n;
                Edge(u,v);At(par,u)=0;prev=u;u=v;
            }while(u!=tag);
        }
        else
        {
            int tail=k-n-2;
            for(i=0;i<tail;)
            {
                int u=Num(),d=At(par,u);At(par,u)=-d;
                At(path,i++)=u;
                for(int r=0;r<d;r++)At(path,i++)=Num();
            }
            for(i=0;i<tail;)
            {
                int root=At(path,i++),d=-At(par,root);
                for(int r=0;r<d;r++)
                {
                    int u=At(path,i++),prev=root;
                    if(At(par,u)<=0){if(At(par,u)<0 && root<u)Edge(root,u);continue;}
                    do
                    {
                        Edge(prev,u);
                        int v=At(par,u)-prev;if(v<=0)v+=n;
                        At(par,u)=0;prev=u;u=v;
                    }while(At(par,u)>0);
                    Edge(prev,u);
                }
            }
        }
        for(i=1;i<=n;i++)if(At(par,i)>0)Edge(i,At(par,i));
    }

    // General cactus. Inline the first three neighbors and spill pairs on demand.
    const int Link=1<<20, Slot=Link*2-1;
    [MethodImpl(Inline)]
    static void Add(int u,int v,ref int count)
    {
        ref ulong x=ref At(state,u);ulong z=x;
        if(z>=(1UL<<42)) {At(spill,++count)=z;z=(uint)(count|Link);}
        x=(z<<21)|(uint)v;
    }
    [MethodImpl(Hot)]
    static bool Dfs(int n,int m)
    {
        if(spill==null)spill=new ulong[Cap];
        Array.Clear(aux,0,n+1);Array.Clear(state,0,n+1);
        int blocks=0;ref byte buf=ref src[0];ref var masks=ref sh[0];
        int i=p,lim=end-16;
        for(int j=0;j<m;j++)
        {
            Pair(ref buf,ref masks,ref i,ref lim,out int u,out int v);
            Add(u,v,ref blocks);Add(v,u,ref blocks);
        }
        p=i;
        bool all=true;
        int d=1; At(aux,1)=At(path,1)=1; At(par,1)=0;
        while(d!=0)
        {
            int u=At(path,d);
            ref ulong a=ref At(state,u);
            if(a==0){d--;continue;}
            int v=(int)a&Slot;
            if(v>=Link){a=At(spill,v&Id);continue;}
            a>>=21;
            if(v==(At(par,u)&Id))continue;
            int dep=At(aux,v);
            if(dep==0) {At(par,v)=u;At(path,++d)=v;At(aux,v)=d;}
            else if(dep<d)
            {
                if(d!=dep+2)all=false;
                for(int j=dep+2;j<=d;j++)At(par,At(path,j))|=Flag;
            }
        }
        return all;
    }

    [MethodImpl(Inline)]
    static int Width(int n) => n>=65536 ? 16 : n>=256 ? 8 : BitOperations.Log2((uint)n);
    [MethodImpl(Hot)]
    static void Encode(int n,int m)
    {
        if(n==1){Put(1,10);Put(1,10);return;}
        int c=m-n+1, b=Width(n);
        // Tree: K=n. One cycle: K=n+2. Larger sparse core: K=n+2c+3h,
        // where h<=2c-2 counts its branch vertices. For c<=n/128 all
        // these lengths are below the regular length n+1+ceil((n-1)/b).
        // The latter is <=1062501 for n<=10^6 and also fits the log bound.
        if(c<=n/128) {Sparse(n,m,c);return;}
        bool shortOnly;
        if(n>=256)
        {
            shortOnly=n-1-2*c<=1?Dense(n,m):Peel(n,m);
            for(int i=2;i<=n;i++)
                At(par,i)=((int)At(state,i)&Id)|((int)(At(state,i)>>63)<<30);
        }
        else shortOnly=Dfs(n,m);
        int groups=(n-2)/b+1;
        Put(n+groups+1,10);
        Put(n,32);
        Put(2*c-(shortOnly?1:0),32);
        for(int i=2;i<=n;i++)Put(At(par,i)&Id,32);
        int j=2;
        if(b==16 && Vector256.IsHardwareAccelerated)
        {
            for(;j+16<=n;j+=16)
            {
                var a=Vector256.LoadUnsafe(ref At(par,j));
                var d=Vector256.LoadUnsafe(ref At(par,j+8));
                uint bits=Vector256.ExtractMostSignificantBits(a<<1)|(Vector256.ExtractMostSignificantBits(d<<1)<<8);
                Put((int)bits+1,32);
            }
        }
        while(j<=n)
        {
            int v=0,q=Math.Min(b,n+1-j);
            for(int t=0;t<q;t++)v|=(At(par,j++)>>30)<<t;
            Put(v+1,j>n?10:32);
        }
    }

    [MethodImpl(Hot)]
    static void Decode(int k)
    {
        int n=Num();
        if(k>n && k<n+2+(n-2)/Width(n)) {UnpackCore(n,k);return;}
        int mode=k==n?0:Num(), c=(mode+1)>>1;
        Put(n,32);Put(n-1+c,10);
        ref byte buf=ref src[0];ref var masks=ref sh[0];
        int i=p,lim=end-16,j=2;
        for(;j<n;j+=2)
        {
            Pair(ref buf,ref masks,ref i,ref lim,out int a,out int b);
            At(par,j)=a;At(par,j+1)=b;
            Edge(j,a);Edge(j+1,b);
        }
        p=i;
        if(j==n) {int a=Num();At(par,n)=a;Edge(n,a);}
        if(c==0)return;
        int width=Width(n);
        At(par,1)=0;
        for(int start=2;start<=n;start+=width)
        {
            uint a=(uint)Num()-1;
            while(a!=0)
            {
                int v=start+BitOperations.TrailingZeroCount(a);
                if((mode&1)!=0)Edge(v,At(par,At(par,v)));
                else
                {
                    At(par,v)|=Flag;
                    At(par,At(par,v)&Id)|=Child;
                }
                a&=a-1;
            }
        }
        if((mode&1)==0)
        {
            for(j=2;j<=n;j++) if((At(par,j)&(Flag|Child))==Flag)
            {
                int x=At(par,j)&Id;
                while((At(par,x)&Flag)!=0)x=At(par,x)&Id;
                Edge(j,At(par,x)&Id);
            }
        }
    }

    static void Main()
    {
        Init();
        bool enc=false;
        while(p==end&&Fill()){}
        while(p<end && src[p]<=32){p++;if(p==end)Fill();}
        if(p<end)enc=src[p]==101;
        while(p<end && src[p]>32){p++;if(p==end)Fill();}
        int t=Num();
        for(int h=0;h<t;h++)
        {
            if(enc){int n=Num(),m=Num();Encode(n,m);}
            else Decode(Num());
        }
        Flush();
    }
}

