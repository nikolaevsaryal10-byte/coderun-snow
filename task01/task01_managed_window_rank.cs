// CodeRun Snow #1: adaptive upper bounds, standalone managed .NET 8.
// The k cheapest eligible toys are the last k entries of the sorted
// prefix ending at x. Exact cost: k*x - (prefix[t]-prefix[t-k]).
// Pure .NET 8 on the Linux judge. Standard descriptors 0/1 only, no native payload.
// Group by upper 17 bits. If only a few groups exceed one SIMD vector,
// pre-sort those groups; all inversions that remain are then local.
// Resolve every misplaced key by counting its crossed neighbors in two vectors.
// Query decoding uses two rows per VBMI permutation, with exact layout tags.
// Whitespace or unusual widths always fall back to ordinary integer decoding.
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
        return Tail(x,t,ref a,lo);
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static int Bound(int x,int t,int[] aux,ref int a)
    {
        if(t>-(1<<30))
        {
            int at=~t;
            return aux[at+2+Math.Min(aux[at+1],Math.Max(0,x-aux[at]))];
        }
        t=aux[(t&int.MaxValue)+((x&Mask)>>5)];
        return Rank(x,t,ref a,0);
    }

    static void Starts(int[] counts)
    {
        int s=0;
        for(int i=0;i<counts.Length;++i){int u=counts[i];counts[i]=s;s+=u;}
    }


    // Exact row-layout cache. One tag stores all four delimiter positions;
    // a collision, CRLF or unusual width is always retried by the scalar path.
    const int LayoutBits=12;
    [MethodImpl(Inline)]
    static int Hash(ulong separators)=>(int)((separators*0x9E3779B97f4A7C15UL)>>(64-LayoutBits));
    [MethodImpl(Fast)]
    static Vector256<byte>[] Layouts(ulong[] tag,int g,byte[] split)
    {
        if(!Avx2.IsSupported || !Bmi2.X64.IsSupported)
            return new Vector256<byte>[1];
        var table=GC.AllocateUninitializedArray<Vector256<byte>>(1<<LayoutBits);
        Span<byte> q=stackalloc byte[32];
        for(int k=3;k<=6;k++)
        for(int m=3;m<=6;m++)
        for(int d0=5;d0<=10;d0++)
        for(int r0=5;r0<=10;r0++)
        {
            int d=d0==9?10:d0==10?9:d0,r=r0==9?10:r0==10?9:r0;
            int first=k+d+1,second=first+1+g+m,last=second+1+r+g;
            ulong shape=(1UL<<k)|(1UL<<first)|(1UL<<second)|(1UL<<last);
            if(g==1)shape|=(1UL<<(first+1))|(1UL<<(last-1));
            int h=Hash(shape);
            q.Fill((byte)k);
            for(int t=0;t<k;t++)q[6-k+t]=(byte)t;
            for(int t=0;t<d;t++)q[16-d+t]=(byte)(k+1+t);
            for(int t=0;t<m;t++)q[22-m+t]=(byte)(first+1+g+t);
            for(int t=0;t<r;t++)q[32-r+t]=(byte)(second+1+t);
            if(!Avx512Vbmi.VL.IsSupported || !Avx512BW.IsSupported)
            {
                if(first>16 || m+r+1>16)continue;
                int off=first+1+g;
                for(int t=16;t<32;t++)q[t]=(byte)(q[t]==k?m:q[t]-off);
                split[h]=(byte)off;
            }
            table[h]=MemoryMarshal.Read<Vector256<byte>>(q);
            tag[h]=shape;
        }
        return table;
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static int[] Direct(int n,int span,int mn,int[] values,ref long pre)
    {
        int[] direct;ref int a=ref values[0];long sum=0;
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
        return direct;
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static void Radix(ref int a,ref int hi,ref int grouped,int n)
    {
        int[] low=new int[1<<Bits];ref int lo=ref low[0];
        for(int i=16;i<n+16;i++)++Add(ref lo,Add(ref a,i)&Mask);
        Starts(low);
        for(int i=16;i<n+16;i++){int v=Add(ref a,i);Add(ref grouped,Add(ref lo,v&Mask)++)=v;}
        for(int i=0;i<n;i++){int v=Add(ref grouped,i);Add(ref a,16+Add(ref hi,v>>Bits)++)=v;}
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static int[] Secondary(ref int a,int[] high)
    {
        // A nonnegative high cell already stores its exclusive end.
        // Negative cells encode either an exact local histogram or
        // 256 sub-bounds. The auxiliary storage stays O(n): at most
        // 8 entries per element, even if every medium cell has size 32.
        int[] aux=null;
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
        return aux;
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static void PairSlow(byte[] source,ref int e,ref int p,int[] ks,int[] xs,int i)
    {
        int k=Read(source,ref e,ref p);
        int x=e-p<32&&e==Buffer ? Token(source,ref e,ref p) : Read(source,ref e,ref p);
        ks[i]=k;xs[i]=x;
        if(p<e && source[p]==10)++p;
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static void LongBuckets(int[] high,int[] tmp)
    {
        for(int j=1;j<=Blocks;j++)
        {
            int first=high[j-1],len=high[j]-first;
            if(len<=(Avx512F.IsSupported?16:8))continue;
            if(len>64){Array.Sort(tmp,16+first,len);continue;}
            for(int i=first+17;i<first+16+len;i++)
            {
                int x=tmp[i],k=i;
                while(k>16+first&&tmp[k-1]>x){tmp[k]=tmp[k-1];--k;}
                tmp[k]=x;
            }
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static int Tail(int x,int t,ref int a,int lo)
    {
        if((Avx2.IsSupported||Avx512F.IsSupported)&&t>lo+32)
        {
            int w=32;
            while(t-lo>w&&Add(ref a,t-w+15)>x)w<<=1;
            lo=Math.Max(lo,t-w);
        }
        while(lo<t){int mid=(lo+t)>>1;if(Add(ref a,mid+16)<=x)lo=mid+1;else t=mid;}
        return t;
    }

    [MethodImpl(Fast)]
    public static void Main()
    {
        input=new FileStream(new Microsoft.Win32.SafeHandles.SafeFileHandle(IntPtr.Zero,false),FileAccess.Read,1,false);
        output=new FileStream(new Microsoft.Win32.SafeHandles.SafeFileHandle((IntPtr)1,false),FileAccess.Write,1,false);
        byte[] source=GC.AllocateUninitializedArray<byte>(Buffer+128);
        int e=Fill(source,32,32),p=32;
        ref byte b=ref source[0];
        int n=Token(source,ref e,ref p),q=Token(source,ref e,ref p);
        int[] values=GC.AllocateUninitializedArray<int>(n+32),high=new int[Blocks+1];
        ref int a=ref values[0];ref int hi=ref high[1];
        Array.Clear(values,0,16);
        int mx=0,mn=int.MaxValue,prev=0,unsorted=0;
        for(int i=0;i<n;++i)
        {
            if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
            int v=Read(source,ref e,ref p);
            Add(ref a,i+16)=v;
            ++Add(ref hi,v>>Bits);
            unsorted|=v-prev;prev=v;mn=Math.Min(mn,v);mx=Math.Max(mx,v);
        }
        int span=mx-mn+1;
        long[] prefix=GC.AllocateUninitializedArray<long>(n+1);ref long pre=ref prefix[0];pre=0;long sum=0;
        int[] direct=null;bool maybe=false;
        if(span==1)direct=new[]{n};
        else if(span<=n*4)
        {
            direct=Direct(n,span,mn,values,ref pre);
        }
        else
        {

            if(unsorted<0)
            {
                int start=0,large=0;
                for(int j=1;j<=Blocks;j++)
                {
                    int c=high[j];high[j]=start;start+=c;
                    if(c>(Avx512F.IsSupported?16:8))large+=c;
                }
                maybe=large!=0;
                var tmp=GC.AllocateUninitializedArray<int>(n+32);
                ref int grouped=ref tmp[0];
                if(Avx2.IsSupported && large<(n>>(Avx512F.IsSupported?4:3)))
                {
                    Array.Clear(tmp,0,16);
                    Array.Fill(tmp,int.MaxValue,n+16,16);
                    for(int i=16;i<n+16;i++)
                    {
                        int v=Add(ref a,i);
                        Add(ref grouped,16+Add(ref hi,v>>Bits)++)=v;
                    }
                    if(large!=0)LongBuckets(high,tmp);
                    // Every pair inverted in the grouped array is now
                    // in the same tiny high cell; the complete displacement
                    // follows from a single short window around this key.
                    for(int i=0;i<n;++i)
                    {
                        int v=Add(ref grouped,i+16);
                        int t;
                        if(Avx512F.IsSupported)
                        {
                            var broadcast=Vector512.Create(v);
                            var before=Vector512.LoadUnsafe(ref grouped,(UIntPtr)(uint)i);
                            var after=Vector512.LoadUnsafe(ref grouped,(UIntPtr)(uint)(i+17));
                            t=i+1+BitOperations.PopCount(Vector512.GreaterThan(broadcast,after).ExtractMostSignificantBits())
                                      -BitOperations.PopCount(Vector512.GreaterThan(before,broadcast).ExtractMostSignificantBits());
                        }
                        else
                        {
                            var broadcast=Vector256.Create(v);
                            var before=Vector256.LoadUnsafe(ref grouped,(UIntPtr)(uint)(i+8));
                            var after=Vector256.LoadUnsafe(ref grouped,(UIntPtr)(uint)(i+17));
                            t=i+1+BitOperations.PopCount(Vector256.GreaterThan(broadcast,after).ExtractMostSignificantBits())
                                      -BitOperations.PopCount(Vector256.GreaterThan(before,broadcast).ExtractMostSignificantBits());
                        }
                        Add(ref a,t+15)=v;
                    }

                }
                else
                {
                    Radix(ref a,ref hi,ref grouped,n);
                }
            }
            else
            {
                int count=0;for(int i=1;i<=Blocks;i++){if(high[i]>=32)maybe=true;high[i]=count+=high[i];}
            }
            for(int i=0;i<n;i++)Add(ref pre,i+1)=sum+=Add(ref a,i+16);
        }

        int[] aux=maybe?Secondary(ref a,high):null;
        ulong[] tags=new ulong[1<<LayoutBits];
        ref ulong tag=ref tags[0];
        if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
        int gap=0;
        for(int j=p;j<Math.Min(e,p+20);j++){if(source[j]==13){gap=1;break;} if(source[j]==10)break;}
        int rowFlag=8<<(gap<<1);
        var row2=new byte[1<<LayoutBits];
        ref Vector256<byte> perm=ref Layouts(tags,gap,row2)[0];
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
                    Vector512<byte> v=default;
                    ulong m;
                    if(Avx512Vbmi.VL.IsSupported && Avx512BW.IsSupported)
                    {
                        v=Vector512.LoadUnsafe(ref Add(ref b,p));
                        m=Vector512.LessThan(v,Vector512.Create((byte)33)).ExtractMostSignificantBits();
                    }
                    else
                    {
                        var w0=Vector256.LoadUnsafe(ref Add(ref b,p));
                        var w1=Vector256.LoadUnsafe(ref Add(ref b,p+32));
                        m=(uint)Avx2.MoveMask(Avx2.CompareGreaterThan(Vector256.Create((sbyte)33),w0.AsSByte()))
                             |((ulong)(uint)Avx2.MoveMask(Avx2.CompareGreaterThan(Vector256.Create((sbyte)33),w1.AsSByte()))<<32);
                    }
                    ulong tail=Bmi2.X64.ParallelBitDeposit((uint)rowFlag,m);
                    ulong layout=m&((tail<<1)-1);
                    int idx=Hash(layout);
                    if(tail!=0 && Add(ref tag,idx)==layout)
                    {
                        Vector256<byte> z;
                        if(Avx512Vbmi.VL.IsSupported && Avx512BW.IsSupported)
                            z=Avx512Vbmi.VL.PermuteVar32x8x2(v.GetLower(),Add(ref perm,idx),v.GetUpper());
                        else
                        {
                            var left=Vector128.LoadUnsafe(ref Add(ref b,p));
                            var right=Vector128.LoadUnsafe(ref Add(ref b,p+row2[idx]));
                            z=Avx2.Shuffle(Vector256.Create(left,right),Add(ref perm,idx));
                        }
                        var s=Avx2.MultiplyAddAdjacent(Avx2.SubtractSaturate(z,Vector256.Create((byte)48)), Vector256.Create((short)266).AsSByte());
                        var q4=Avx2.MultiplyAddAdjacent(s,Vector256.Create(65536+100,1,65536+100,65536+100,65536+100,1,65536+100,65536+100).AsInt16());
                        var r=Avx2.MultiplyAddAdjacent(Avx2.PackUnsignedSaturate(q4,q4).AsInt16(),Vector256.Create(65536+100,65536+10000,65536+100,65536+10000,65536+100,65536+10000,65536+100,65536+10000).AsInt16());
                        var leading=Avx2.Shuffle(s.AsByte(),Vector256.Create(-1,-250,-1,-1,-1,-250,-1,-1).AsByte()).AsInt32();
                        r+=Avx2.MultiplyLow(leading,Vector256.Create(100000000));
                        ks[i]=r.ToScalar();
                        xs[i]=r.GetElement(1);
                        ks[i+1]=r.GetElement(4);
                        xs[i+1]=r.GetElement(5);
                        p+=BitOperations.TrailingZeroCount(tail)+1;
                        ++i;continue;
                    }
                }
                PairSlow(source,ref e,ref p,ks,xs,i);
            }
            if(span==1)
            {
                for(int i=0;i<count;i++)
                {
                    long c=xs[i]-mn;
                    answers[i]=c<0?-1:c*ks[i];
                }
            }
            else
            {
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
                            ix[i]=Bound(x,t,aux,ref a);
                            continue;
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
            }
            for(int i=0;i<count;i++){
                op=Write(ref o,op,answers[i],ref d);
            }
        }
        output.Write(dst,0,op);
    }
}
