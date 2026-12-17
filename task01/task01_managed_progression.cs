// CodeRun Snow #1: adaptive upper bounds, standalone managed .NET 8.
// The k cheapest eligible toys are the last k entries of the sorted
// prefix ending at x. Exact cost: k*x - (prefix[t]-prefix[t-k]).
// Pure .NET 8 on the Linux judge. Standard descriptors 0/1 only, no native payload.
// AVX2 parses two queries at once. Fallback handles whitespace and long fields.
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
    const int Bits = 13, Mask = (1 << Bits) - 1, Blocks = 1 << (30-Bits);
    const int Block = 1024;
    const int Buffer = 1 << 20;
    static Stream input, output;
    static int Fill(byte[] source, int p, int e)
    {
        int n=e-p;
        if(n!=0) System.Buffer.BlockCopy(source,p,source,32,n);
        n+=32;
        while(n<Buffer)
        {
            int k=input.Read(source,n,Buffer-n);
            if(k==0)break;
            n+=k;
        }
        Array.Clear(source,n,64);
        return n;
    }

    // Slow path for extra whitespace, split tokens, or scalar-only hardware.
    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static int Token(byte[] src,ref int e,ref int p)
    {
        for(;;)
        {
            if(e-p<32&&e==Buffer){e=Fill(src,p,e);p=32;}
            if(p>=e)throw new EndOfStreamException();
            if(src[p]>32)break;
            do{++p;}while(p<e&&src[p]<=32);
        }
        int v=0;
        for(;;)
        {
            while(p<e&&src[p]>32)v=v*10+src[p++]-48;
            if(p<e||e!=Buffer)break;
            e=Fill(src,p,e);p=32;
        }
        if(p+1<e&&src[p]==13&&src[p+1]==10)p+=2;
        else if(p<e)++p;
        return v;
    }

    [MethodImpl(Inline)]
    static int Read(byte[] src,ref int e,ref int p)
    {
        ref byte b=ref src[0];
        int i=p;
        if(Add(ref b,i)<=32)return Token(src,ref e,ref p);
        ulong x=ReadUnaligned<ulong>(ref Add(ref b,i));
        ulong sep=~x&0x1010101010101010UL;
        int n=BitOperations.TrailingZeroCount(sep)>>3;
        x<<=(8-n)*8;
        x=((x&0x0f0f0f0f0f0f0f0fUL)*2561)>>8;
        x=((x&0x00ff00ff00ff00ffUL)*6553601)>>16;
        x=((x&0x0000ffff0000ffffUL)*42949672960001UL)>>32;
        int v=(int)x;
        i+=n;
        if(sep==0&&Add(ref b,i)>32)
        {
            v=v*10+Add(ref b,i++)-48;
            if(Add(ref b,i)>32)
            {
                v=v*10+Add(ref b,i++)-48;
                if(Add(ref b,i)>32)return Token(src,ref e,ref p);
            }
        }
        p=i+1;
        return v;
    }

    [MethodImpl(Inline)]
    static ulong Eight(uint x,ref uint d)
    {
        return Add(ref d,(int)(x/10000)) | ((ulong)Add(ref d,(int)(x%10000)) << 32);
    }

    [MethodImpl(Inline)]
    static int Write(ref byte b,int i,long value,ref uint d)
    {
        if(value<0){ WriteUnaligned(ref Add(ref b,i),0x0a312du);return i+3; }
        uint h=(uint)((ulong)value/100000000);
        uint t=(uint)(value-(long)h*100000000);
        ulong low=Eight(t,ref d);
        if(h!=0)
        {
            ulong top=Eight(h,ref d);
            int shift=BitOperations.TrailingZeroCount(top ^ 0x3030303030303030UL)&~7;
            WriteUnaligned(ref Add(ref b,i),top>>shift);
            i+=8-(shift>>3);
            WriteUnaligned(ref Add(ref b,i),low);
            i+=8;
        }
        else
        {
            int shift=BitOperations.TrailingZeroCount(low ^ 0x7030303030303030UL)&~7;
            WriteUnaligned(ref Add(ref b,i),low>>shift);
            i+=8-(shift>>3);
        }
        Add(ref b,i++)=10;
        return i;
    }

    // The sorted values are preceded by 16 zeros. A vector ending at the
    // known upper bound usually completes the search in one comparison.
    [MethodImpl(Inline)]
    static int Rank(int x,int t,ref int a,int lo)
    {
        if(Avx512F.IsSupported)
        {
            var v=Vector512.LoadUnsafe(ref a,(UIntPtr)(uint)t);
            int k=BitOperations.PopCount(Vector512.GreaterThan(v,Vector512.Create(x)).ExtractMostSignificantBits());
            t-=k;
            if(k!=16||t<=lo||Add(ref a,t+15)<=x)return t;
        }
        else if(Avx2.IsSupported)
        {
            var v=Vector256.LoadUnsafe(ref a,(UIntPtr)(uint)(t+8));
            int k=BitOperations.PopCount(Vector256.GreaterThan(v,Vector256.Create(x)).ExtractMostSignificantBits());
            t-=k;
            if(k!=8||t<=lo||Add(ref a,t+15)<=x)return t;
        }
        if((Avx2.IsSupported||Avx512F.IsSupported)&&t>lo+32)
        {
            int w=32;
            while(t-lo>w&&Add(ref a,t-w+15)>x)w<<=1;
            lo=Math.Max(lo,t-w);
        }
        while(lo<t){int mid=(lo+t)>>1;if(Add(ref a,mid+16)<=x)lo=mid+1;else t=mid;}
        return t;
    }

    static void Starts(int[] counts)
    {
        int s=0;
        for(int i=0;i<counts.Length;++i){int u=counts[i];counts[i]=s;s+=u;}
    }

    [MethodImpl(Fast)]
    static int CheckProgression(ref int a,int n,int min,int max,out ulong inv)
    {
        inv=0;
        if(n<4096)return 0;
        int step=(max-min)/(n-1);
        if(step<5 || step*(n-1)!=max-min)return 0;
        inv=((1UL<<32)+(uint)step-1)/(uint)step;
        ulong[] seen=new ulong[(n+63)>>6];
        ref ulong bits=ref seen[0];
        for(int i=16;i<n+16;i++)
        {
            uint delta=(uint)(Add(ref a,i)-min);
            uint id=(uint)((delta*inv)>>32);
            if(id*(uint)step!=delta || id>=(uint)n)return 0;
            ref ulong w=ref Add(ref bits,(int)(id>>6));
            ulong mask=1UL<<(int)id;
            if((w&mask)!=0)return 0;
            w|=mask;
        }
        // Exactly n distinct positions in a lattice of n positions.
        return step;
    }

    [MethodImpl(Fast)]
    public static void Main()
    {
        input=new FileStream(new Microsoft.Win32.SafeHandles.SafeFileHandle(IntPtr.Zero,false),FileAccess.Read,1,false);output=new FileStream(new Microsoft.Win32.SafeHandles.SafeFileHandle((IntPtr)1,false),FileAccess.Write,1,false);
        byte[] source=GC.AllocateUninitializedArray<byte>(Buffer+128);
        int e=Fill(source,32,32),p=32;
        ref byte b=ref source[0];
        int n=Token(source,ref e,ref p),q=Token(source,ref e,ref p);
        int[] values=GC.AllocateUninitializedArray<int>(n+32),low=new int[1<<Bits],high=new int[Blocks+1];
        ref int a=ref values[0];ref int hi=ref high[1];ref int lo=ref low[0];
        Array.Clear(values,0,16);
        int mx=0,mn=int.MaxValue,prev=0,unsorted=0,notDescending=0;
        for(int i=0;i<n;++i)
        {
            if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
            int v=Read(source,ref e,ref p);
            Add(ref a,i+16)=v;
            ++Add(ref lo,v&Mask); ++Add(ref hi,v>>Bits);
            unsorted|=v-prev;notDescending|= i==0?0:prev-v;prev=v;mn=Math.Min(mn,v);mx=Math.Max(mx,v);
        }
        int span=mx-mn+1;
        int step=CheckProgression(ref a,n,mn,mx,out ulong inv);
        long[] prefix=GC.AllocateUninitializedArray<long>(step==0?n+1:1);ref long pre=ref prefix[0];pre=0;long sum=0;
        int[] direct=null;
        if(step!=0){}
        else if(span==1)direct=new[]{n};
        else if(span<=n*4)
        {
            direct=new int[span];
            for(int i=0;i<n;i++) ++direct[Add(ref a,i+16)-mn];
            // Store a marker at each cumulative boundary. Empty colors
            // share the next boundary and are overwritten there.
            Array.Clear(values);
            int t=0;
            for(int i=0;i<span;++i)
            {
                Add(ref a,t)=mn+i;
                direct[i]=t+=direct[i];
            }
            int current=0;
            for(int i=0;i<n;++i)
            {
                current=Math.Max(current,Add(ref a,i));
                Add(ref pre,i+1)=sum+=current;
            }
        }
        else
        {
            if(unsorted<0 && notDescending>=0)Array.Reverse(values,16,n);
            else if(unsorted<0)
            {
                // Stable LSD radix: 13 bits then 17; the second cursor
                // becomes the inclusive upper bound for the high digit.
                Starts(low);Starts(high);
                int[] tmp=GC.AllocateUninitializedArray<int>(n);
                ref int z=ref tmp[0];
                for(int i=16;i<n+16;i++){int v=Add(ref a,i);Add(ref z,Add(ref lo,v&Mask)++)=v;}
                for(int i=0;i<n;i++){int v=Add(ref z,i);Add(ref a,16+Add(ref hi,v>>Bits)++)=v;}
            }
            if(unsorted>=0||notDescending>=0)
            {
                int count=0;for(int i=1;i<=Blocks;i++)high[i]=count+=high[i];
            }
            for(int i=0;i<n;i++)Add(ref pre,i+1)=sum+=Add(ref a,i+16);
        }

        // A nonnegative high cell already stores its exclusive end.
        // Negative cells encode either an exact local histogram or
        // 256 sub-bounds. The auxiliary storage stays O(n): at most
        // 8 entries per element, even if every medium cell has size 32.
        int[] aux=null;
        if(direct==null&&step==0)
        {
            int need=0;
            for(int i=1;i<=Blocks;i++)
            {
                int start=high[i-1],end=high[i],count=end-start;
                if(count<32)continue;
                int width=Add(ref a,end+15)-Add(ref a,start+16)+1;
                need+=count>=4096||width<=3*count?width+3:256;
            }
            if(need!=0)
            {
                aux=new int[need];
                ref int hot=ref aux[0];
                int used=0,start=0;
                for(int i=1;i<=Blocks;i++)
                {
                    int end=high[i],count=end-start;
                    if(count<32){start=end;continue;}
                    int first=Add(ref a,start+16),width=Add(ref a,end+15)-first+1;
                    if(count>=4096||width<=3*count)
                    {
                        Add(ref hot,used)=first-1;
                        Add(ref hot,used+1)=width;
                        Add(ref hot,used+2)=start;
                        for(int j=start;j<end;++j) ++Add(ref hot,used+3+Add(ref a,j+16)-first);
                        int t=start;
                        for(int j=used+3;j<used+3+width;++j) Add(ref hot,j)=t+=Add(ref hot,j);
                        high[i]=~used;used+=width+3;
                    }
                    else
                    {
                        for(int j=start;j<end;++j) ++Add(ref hot,used+((Add(ref a,j+16)&Mask)>>5));
                        int t=start;
                        for(int j=used;j<used+256;++j) Add(ref hot,j)=t+=Add(ref hot,j);
                        high[i]=int.MinValue+used;used+=256;
                    }
                    start=end;
                }
            }
        }
        // Shuffle (k,x) into two 8-digit lanes, borrowing the last two
        // digits of the k lane for the leading digits of a long x.
        var table = new Vector128<byte>[128];
        if(Ssse3.IsSupported && Sse41.IsSupported)
        {
            Span<byte> v = stackalloc byte[16];
            for(int i=1;i<=6;++i) for(int j=1;j<=10;++j)
            {
                v.Fill(128);
                for(int t=0;t<i;t++) v[6-i+t]=(byte)t;
                for(int t=0;t<j;t++) v[16-j+t]=(byte)(i+1+t);
                table[(i<<4)+j]=MemoryMarshal.Read<Vector128<byte>>(v);
            }
        }
        ref Vector128<byte> perm=ref table[0];
        uint[] digits=new uint[10000];
        for(uint i=0;i<10000;i++)
            digits[i]=0x30303030u+i/1000+((i/100%10)<<8)+((i/10%10)<<16)+((i%10)<<24);
        ref uint d=ref digits[0];
        byte[] dst=GC.AllocateUninitializedArray<byte>(Buffer+32);
        ref byte o=ref dst[0];
        int op=0;
        var answers=new long[Block];
        var ix=new int[Block];var ks=new int[Block];var xs=new int[Block];
        for(int next=0;next<q;next+=Block)
        {
            int count=Math.Min(Block,q-next);
            if(op+16*count>Buffer){output.Write(dst,0,op);op=0;}
            for(int i=0;i<count;i++)
            {
                if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
                if(Avx2.IsSupported && Bmi2.X64.IsSupported && i+1<count)
                {
                    ulong m;
                    if(Avx512BW.IsSupported)
                    {
                        var w=Vector512.LoadUnsafe(ref Add(ref b,p));
                        m=Vector512.LessThan(w,Vector512.Create((byte)33)).ExtractMostSignificantBits();
                    }
                    else
                    {
                        var w0=Vector256.LoadUnsafe(ref Add(ref b,p));
                        var w1=Vector256.LoadUnsafe(ref Add(ref b,p+32));
                        m=(uint)Avx2.MoveMask(Avx2.CompareGreaterThan(Vector256.Create((sbyte)33),w0.AsSByte()))
                             |((ulong)(uint)Avx2.MoveMask(Avx2.CompareGreaterThan(Vector256.Create((sbyte)33),w1.AsSByte()))<<32);
                    }
                    int a1=BitOperations.TrailingZeroCount(m);
                    int a2=BitOperations.TrailingZeroCount(m&(m-1));
                    int a3=BitOperations.TrailingZeroCount(Bmi2.X64.ParallelBitDeposit(4,m));
                    int a4=BitOperations.TrailingZeroCount(Bmi2.X64.ParallelBitDeposit(8,m));
                    int k1=a1,d1=a2-a1-1,k2=a3-a2-1,d2=a4-a3-1;
                    if(((uint)(k1-1)<6)&((uint)(d1-1)<10)&((uint)(k2-1)<6)&((uint)(d2-1)<10)&(a2<=16)&(a4-a2<=17))
                    {
                        var b0=Vector128.LoadUnsafe(ref Add(ref b,p));
                        var b1=Vector128.LoadUnsafe(ref Add(ref b,p+a2+1));
                        var sh=Vector256.Create(Add(ref perm,(k1<<4)+d1),Add(ref perm,(k2<<4)+d2));
                        var z=Avx2.Shuffle(Vector256.Create(b0,b1),sh);
                        var s=Avx2.MultiplyAddAdjacent(Avx2.And(z,Vector256.Create((byte)15)),Vector256.Create((short)266).AsSByte());
                        var t=Avx2.MultiplyAddAdjacent(s,Vector256.Create(65536+100).AsInt16());
                        var r=Avx2.MultiplyAddAdjacent(Avx2.PackUnsignedSaturate(t,t).AsInt16(),Vector256.Create(65536+10000).AsInt16());
                        int top=r.ToScalar(),top2=r.GetElement(4);
                        ks[i]=top/100;
                        xs[i]=(top%100)*100000000+r.GetElement(1);
                        ks[i+1]=top2/100;
                        xs[i+1]=(top2%100)*100000000+r.GetElement(5);
                        p+=a4+1;
                        i++;
                        continue;
                    }
                }
                if(Ssse3.IsSupported && Sse41.IsSupported)
                {
                    var v=Vector128.LoadUnsafe(ref Add(ref b,p));
                    uint m=(uint)Sse2.MoveMask(Sse2.CompareGreaterThan(Vector128.Create((sbyte)33),v.AsSByte()))|65536u;
                    int a1=BitOperations.TrailingZeroCount(m);
                    int a2=BitOperations.TrailingZeroCount(m&(m-1));
                    int len=a2-a1-1;
                    if(((uint)(a1-1)<6)&((uint)(len-1)<10)&(Add(ref b,p+a2)<=32))
                    {
                        var z=Ssse3.Shuffle(v,Add(ref perm,(a1<<4)+len));
                        var s=Ssse3.MultiplyAddAdjacent(Sse2.And(z,Vector128.Create((byte)15)),Vector128.Create((short)266).AsSByte());
                        var t=Sse2.MultiplyAddAdjacent(s,Vector128.Create(65536+100).AsInt16());
                        var r=Sse2.MultiplyAddAdjacent(Sse41.PackUnsignedSaturate(t,t).AsInt16(),Vector128.Create(65536+10000).AsInt16());
                        int top=r.ToScalar();
                        ks[i]=top/100;
                        xs[i]=(top%100)*100000000+r.GetElement(1);
                        p+=a2+1+(Add(ref b,p+a2)==13&&Add(ref b,p+a2+1)==10?1:0);
                        continue;
                    }
                }
                int k=Read(source,ref e,ref p);
                int x=e-p<32&&e==Buffer ? Token(source,ref e,ref p) : Read(source,ref e,ref p);
                ks[i]=k;xs[i]=x;
            }
            if(step!=0)
            {
                for(int i=0;i<count;i++)
                {
                    int delta=xs[i]-mn,k=ks[i];
                    int id,offset;
                    if(xs[i]>=mx){id=n-1;offset=xs[i]-mx;}
                    else if(delta>=0)
                    {
                        id=(int)(((uint)delta*inv)>>32);
                        offset=delta-id*step;
                        if(offset<0){--id;offset+=step;}
                    }
                    else {id=-1;offset=0;}
                    long value=id+1<k?-1:(long)offset*k+((long)step*k*(k-1)>>1);
                    op=Write(ref o,op,value,ref d);
                }
                continue;
            }
            if(span==1)
            {
                for(int i=0;i<count;i++)
                {
                    long c=xs[i]-mn;
                    op=Write(ref o,op,c<0?-1:c*ks[i],ref d);
                }
                continue;
            }
            if(direct!=null)
            {
                for(int i=0;i<count;i++)
                {
                    int j=xs[i]-mn;
                    ix[i]=(uint)j<(uint)span?direct[j]:j<0?0:n;
                }
            }
            else
            {
                for(int i=0;i<count;i++)
                {
                    int x=xs[i],j=x>>Bits;
                    int t=Add(ref hi,j);
                    if(t<0)
                    {
                        if(t>-(1<<30))
                        {
                            int at=~t;
                            ix[i]=aux[at+2+Math.Min(aux[at+1],Math.Max(0,x-aux[at]))];
                            continue;
                        }
                        t=aux[(t&int.MaxValue)+((x&Mask)>>5)];
                    }
                    // When even this upper bound is below k, rank 0
                    // is sufficient to signal an impossible query.
                    t&=~((t-ks[i])>>31);
                    ix[i]=Rank(x,t,ref a,0);
                }
            }
            for(int i=0;i<count;i++)
            {
                int t=ix[i],k=ks[i];
                int u=t-k;
                long ans=(long)xs[i]*k-Add(ref pre,t)+Add(ref pre,Math.Max(0,u));
                answers[i]=ans|((long)u>>31);
            }
            for(int i=0;i<count;i++){
                op=Write(ref o,op,answers[i],ref d);
            }
        }
        output.Write(dst,0,op);
    }
}
