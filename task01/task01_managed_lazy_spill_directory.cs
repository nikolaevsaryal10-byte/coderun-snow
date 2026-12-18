// CodeRun Snow #1: exact cumulative cost with a demand-driven spill index.
// Standalone C# for .NET 8. Uses only standard input and output.
//
// For r=count(color<=x), the cheapest eligible k cost
// k*x-(prefix[r]-prefix[r-k]) if r>=k, or -1 otherwise.
//
// Retain sixteen exact top values per high-bit bucket. A query whose x
// excludes every retained value uses a shorter exact search in the
// discarded prefix. When many such queries occur, organize the already
// sorted spill by a second, variable-width radix. Each exact bucket has
// a verified sorted interval; SIMD counts its suffix or a binary search
// returns the exact predecessor. Input and output order do not change.
//
// Broad inputs with few spilled values keep the one-level streaming path.
// On heavier paths the exact fallback records actual long searches. A
// counter may enable the index, but never changes any rank or answer.
// All SIMD parsing paths require an exact delimiter tag. Missing
// layouts, hash collisions and unusual spaces use scalar decoding.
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
    const int Cap=16, Bits = 14, Mask = (1 << Bits) - 1, Blocks = 1 << (30-Bits);
    const int Block = 1020;
    const int Buffer = 1 << 17;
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
    static int Colors(ref byte b,int i)
    {
        ulong word=ReadUnaligned<ulong>(ref Add(ref b,i));
        word &= 0x0f0f0f0f0f0f0f0fUL;
        word=word*10+(word>>8);
        ulong l=word&0xff000000ffUL;
        ulong r=(word>>16)&0xff000000ffUL;
        return (int)((l*((1000000UL<<32)|100)+r*((10000UL<<32)|1))>>32);
    }

    [MethodImpl(Inline)]
    static int Read(byte[] src,ref int e,ref int p)
    {
        ref byte b=ref src[0];
        int i=p;
        ulong word=ReadUnaligned<ulong>(ref Add(ref b,i));
        uint tail=ReadUnaligned<ushort>(ref Add(ref b,i+8));
        int extra=(int)(tail>>4)&1;
        if(((~word&0x1010101010101010UL) | ((tail>>12)&(uint)extra))!=0)
            return Token(src,ref e,ref p);
        p=i+9+extra;
        return Colors(ref b,i+extra)+(int)(word&15)*100000000*extra;
    }

    [MethodImpl(Inline)]
    static ulong Eight(uint x,ref uint d)
    {
        uint q=x/10000;
        return Add(ref d,(UIntPtr)q) | ((ulong)Add(ref d,(UIntPtr)(x-q*10000)) << 32);
    }

    [MethodImpl(Inline)]
    static int SlowFormat(ref byte b,int i,long value,ref uint d)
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

    [MethodImpl(Inline)]
    static int Write(ref byte b,int i,long value,ref uint d)
    {
        if(!Ssse3.IsSupported)return SlowFormat(ref b,i,value,ref d);
        // Input range: -1 or a nonnegative integer with at most 15 digits.
        // Map -1 to zero before decimal decomposition, then replace its
        // final two digits by "-1". Drop only leading zeroes, never the last.
        ulong neg=(ulong)(value>>63);
        ulong u=(ulong)value^neg;
        uint hi=(uint)(u/100000000);
        uint lo=(uint)u-hi*100000000;
        uint a=hi/10000,c=lo/10000;
        var digits=Vector128.Create(Add(ref d,(UIntPtr)a),Add(ref d,(UIntPtr)(hi-a*10000)),
            Add(ref d,(UIntPtr)c),Add(ref d,(UIntPtr)(lo-c*10000))^((uint)neg&0x011d0000u)).AsByte();
        uint zeros=Sse2.CompareEqual(digits,Vector128.Create((byte)48)).ExtractMostSignificantBits();
        int shift=BitOperations.TrailingZeroCount((~zeros)|0x8000u);
        digits=digits.WithElement(0,(byte)10);
        var mask=Sse2.Add(Vector128.Create(0x0706050403020100UL,0x0f0e0d0c0b0a0908UL).AsByte(),Vector128.Create((byte)shift));
        Ssse3.Shuffle(digits,mask).StoreUnsafe(ref Add(ref b,i));
        return i+17-shift;
    }

    // A row retains its Cap largest positive residuals in ascending
    // order, with zeros on the left. To insert z, shift min(row,z) by
    // one lane, fill with z, and take max with the old row. The value
    // shifted out is exactly the one relegated to the spill buffer.
    [MethodImpl(Inline)]
    static int Push(ref ushort cell,int z)
    {
        var row=Vector256.LoadUnsafe(ref cell);
        var incoming=Vector256.Create((ushort)z);
        if(Avx512BW.VL.IsSupported)
        {
            var below=Vector256.Min(row,incoming);
            var adjacent=Avx512BW.VL.PermuteVar16x16x2(below,Vector256.Create((ushort)1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16),incoming);
            Vector256.Max(row,adjacent).StoreUnsafe(ref cell);
            return below.ToScalar();
        }
        // Buffer has a guard element; no read crosses its end.
        var successor=Vector256.LoadUnsafe(ref cell,1)|(Vector256.Create((ushort)0).WithElement(15,ushort.MaxValue));
        Vector256.Max(row,Vector256.Min(successor,incoming)).StoreUnsafe(ref cell);
        return Math.Min(row.ToScalar(),z);
    }

    [MethodImpl(Inline)]
    static int Excluded(ref ushort cell,int residual)
    {
        var row=Vector256.LoadUnsafe(ref cell);
        var target=Vector256.Create((ushort)residual);
        if(Avx2.IsSupported)
            return BitOperations.PopCount((uint)Avx2.MoveMask(Avx2.CompareGreaterThan(row.AsInt16(),target.AsInt16()).AsByte()))>>1;
        return BitOperations.PopCount(Vector256.GreaterThan(row,target).ExtractMostSignificantBits());
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static int Lower(int x,ref long pre,int lo,int hi)
    {
        while(lo<hi)
        {
            int m=(lo+hi)>>1;
            if(Add(ref pre,m+1)-Add(ref pre,m)<=x)lo=m+1;
            else hi=m;
        }
        return lo;
    }
    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static void SortExtras(int[] spill,int len)
    {
        if(len>12000){RadixExtras(spill,len);return;}
        if(len>2048){Array.Sort(spill,0,len);return;}
        for(int i=1;i<len;++i)
        {
            int j=i,t=spill[i];
            while(j>0 && spill[j-1]>t){spill[j]=spill[j-1];j--;}
            spill[j]=t;
        }
    }


    // Every color lies in the unsigned 30-bit domain. Use two stable
    // counting passes only when comparison sorting is material.
    [MethodImpl(Fast|MethodImplOptions.NoInlining)]
    static void RadixExtras(int[] spill,int len)
    {
        var temp=GC.AllocateUninitializedArray<int>(len);
        const int W=1<<15;
        var hist=new int[W*2];
        ref int lo=ref hist[0];
        ref int hi=ref Add(ref lo,W);
        ref int a=ref spill[0];
        ref int b=ref temp[0];
        for(int i=0;i<len;i++)
        {
            int v=Add(ref a,i);
            ++Add(ref lo,v&(W-1));++Add(ref hi,v>>15);
        }
        int p=0,q=0;
        for(int i=0;i<W;i++)
        {
            int v=Add(ref lo,i),z=Add(ref hi,i);
            Add(ref lo,i)=p;Add(ref hi,i)=q;
            p+=v;q+=z;
        }
        for(int i=0;i<len;i++)
        {
            int v=Add(ref a,i);
            Add(ref b,Add(ref lo,v&(W-1))++)=v;
        }
        for(int i=0;i<len;i++)
        {
            int v=Add(ref b,i);
            Add(ref a,Add(ref hi,v>>15)++)=v;
        }
    }

    const int SixBits=11;
    [MethodImpl(Inline)]
    static int SixHash(ulong mask)=>(int)((mask*0x2dd5d18238ff77e5UL)>>(64-SixBits));

    // Up to six color tokens or three (k,x) pairs per 64-byte load.
    // Distinct tag tables keep the color/row and LF/CRLF layouts separate.
    [MethodImpl(Fast)]
    static Vector512<byte>[] SixTable(ulong[] tag,bool pairs,int cr,int kLimit=6,int xLimit=9)
    {
        var perm=new Vector512<byte>[1<<SixBits];
        Span<byte> row=stackalloc byte[64];
        // Three common lengths per field, in descending ternary order.
        // Overwriting a tag merely sends the displaced layout to fallback.
        for(int p=728;p>=0;--p)
        {
            int at=0;
            ulong mask=0;
            row.Fill((byte)((pairs?kLimit:xLimit)-p%3));
            int shape=p;
            for(int j=0;j<6;j++)
            {
                int len=(pairs&&(j&1)==0?kLimit:xLimit)-shape%3;
                shape/=3;
                int start=j*8+8-len;
                if(len==9)row[49+j*2]=(byte)at;
                for(int d=len==9?1:0;d<len;d++)row[start+d]=(byte)(at+d);
                at+=len;mask|=1UL<<at++;
                if(cr!=0&&(j&1)!=0)mask|=1UL<<at++;
            }
            int idx=SixHash(mask);
            tag[idx]=mask;
            perm[idx]=MemoryMarshal.Read<Vector512<byte>>(row);
        }
        return perm;
    }

    [MethodImpl(Inline)]
    static bool Six(ref byte b,ref int p,ref ulong tag,ref Vector512<byte> perm,uint flag,out Vector256<int> r)
    {
        var row=Vector512.LoadUnsafe(ref Add(ref b,p));
        ulong marks=Vector512.LessThan(row,Vector512.Create((byte)33)).ExtractMostSignificantBits();
        ulong stop=Bmi2.X64.ParallelBitDeposit(flag,marks);
        ulong mask=marks&((stop<<1)-1);
        uint key=(uint)SixHash(mask);
        if(stop==0||Add(ref tag,(UIntPtr)key)!=mask){r=default;return false;}
        p+=BitOperations.TrailingZeroCount(stop)+1;
        var packed=Avx512Vbmi.PermuteVar64x8(row,Add(ref perm,(UIntPtr)key));
        var d=Avx512BW.SubtractSaturate(packed,Vector512.Create((byte)48));
        var pairs=Avx512BW.MultiplyAddAdjacent(d,Vector512.Create((short)266).AsSByte());
        var four=Avx512BW.MultiplyAddAdjacent(pairs,Vector512.Create(65536+100).AsInt16());
        var low=Avx2.MultiplyAddAdjacent(Avx512F.ConvertToVector256Int16(four),Vector256.Create(65536+10000).AsInt16());
        var pick=Vector256.Create(0x3f3f3f30u,0x3f3f3f32u,0x3f3f3f34u,0x3f3f3f36u,
                                  0x3f3f3f38u,0x3f3f3f3au,0x3f3f3f3cu,0x3f3f3f3eu);
        var high=Avx512Vbmi.PermuteVar64x8(pairs.AsByte(),pick.AsByte().ToVector512Unsafe()).GetLower().AsInt32();
        r=Avx2.Add(low,Avx2.MultiplyLow(high,Vector256.Create(100000000)));
        return true;
    }

    [MethodImpl(Inline)]
    static void PushOne(int v,ref ushort cells,ref int spare,ref int extra)
    {
        int item=Push(ref Add(ref cells,(v>>Bits)*Cap),(v&Mask)+1);
        if(item!=0)Add(ref spare,extra++)=(v&~Mask)+item-1;
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static void Find(int count,ref int records,ref ushort cells,ref int hi,ref long pre,ref int ix0)
    {
        // The row and cumulative rank are independent loads.
        ref ulong data=ref As<int,ulong>(ref records);
        for(uint i=0;i<(uint)count;i++)
        {
            ulong value=Add(ref data,(UIntPtr)i);
            int x=(int)(value>>32),k=(int)value;
            uint j=(uint)x>>Bits;
            int drop=Excluded(ref Add(ref cells,(UIntPtr)(j*Cap)),(x&Mask)+1);
            int t=Add(ref hi,(UIntPtr)j)-drop;
            if(drop==Cap)t=Lower(x,ref pre,Add(ref hi,(int)j-1),t);
            Add(ref ix0,(UIntPtr)i)=t&~((t-k)>>31);
        }
    }
    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static void Resolve(int count,ref int records,ref int ix0,ref long pre,ref long answers0)
    {
        ref ulong data=ref As<int,ulong>(ref records);
        // If t<k, clamp both reads to prefix[0] and return -1.
        for(uint i=0;i<(uint)count;i++)
        {
            ulong value=Add(ref data,(UIntPtr)i);
            int t=Add(ref ix0,(UIntPtr)i),k=(int)value;
            int u=t-k;
            long ans=(long)(value>>32)*k-Add(ref pre,(UIntPtr)(uint)t)+Add(ref pre,(UIntPtr)(uint)(u&~(u>>31)));
            Add(ref answers0,(UIntPtr)i)=ans|((long)u>>31);
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static void Parse(byte[] source,ref int e,ref int p,ref int dst,int size,
                     ulong[] tags,Vector512<byte>[] table,uint flag,bool queries)
    {
        ref byte origin=ref source[0];
        for(int i=0;i<size;)
        {
            if(Avx512Vbmi.IsSupported&&Avx512BW.IsSupported&&Bmi2.X64.IsSupported&&i+5<size&&e-p>=64
                &&Six(ref origin,ref p,ref tags[0],ref table[0],flag,out var six))
            {
                // Store all eight lanes. The last two land in the next
                // record or dedicated padding and are never consumed.
                six.StoreUnsafe(ref Add(ref dst,i));
                i+=6;
                continue;
            }
            if(queries)Add(ref dst,i++)=Token(source,ref e,ref p);
            if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
            Add(ref dst,i++)=Read(source,ref e,ref p);
            if(p<e&&source[p]==10)++p;
        }
    }

    const int LayoutBits=11;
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
        for(int d0=5;d0<=9;d0++)
        for(int r0=5;r0<=9;r0++)
        {
            int d=d0,r=r0;
            int first=k+d+1,second=first+1+g+m,last=second+1+r+g;
            ulong shape=(1UL<<k)|(1UL<<first)|(1UL<<second)|(1UL<<last);
            if(g==1)shape|=(1UL<<(first+1))|(1UL<<(last-1));
            int h=Hash(shape);
            q.Fill((byte)k);
            for(int t=0;t<k;t++)q[6-k+t]=(byte)t;
            for(int t=0;t<d;t++)q[16-d+t]=(byte)(k+1+t);
            for(int t=0;t<m;t++)q[22-m+t]=(byte)(first+1+g+t);
            for(int t=0;t<r;t++)q[32-r+t]=(byte)(second+1+t);
            int off=first+1+g;
            for(int t=16;t<32;t++)q[t]=(byte)(q[t]==k?m:q[t]-off);
            split[h]=(byte)off;
            table[h]=MemoryMarshal.Read<Vector256<byte>>(q);
            tag[h]=shape;
        }
        return table;
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static void TwoRows(byte[] source,ref int e,ref int p,ref int dst,int size,
                     ulong[] tags,Vector256<byte>[] layout,byte[] start,uint flag)
    {
        ref byte origin=ref source[0];
        ref ulong tag=ref tags[0];
        ref Vector256<byte> perm=ref layout[0];
        ref byte offsets=ref start[0];
        int end=e,at=p;
        for(int i=0;i<size;)
        {
            if(i+3<size&&end-at>=64)
            {
                var w0=Vector256.LoadUnsafe(ref Add(ref origin,at));
                var w1=Vector256.LoadUnsafe(ref Add(ref origin,at+32));
                const sbyte space=33;
                ulong marks=(uint)Avx2.MoveMask(Avx2.CompareGreaterThan(Vector256.Create(space),w0.AsSByte()))
                             |((ulong)(uint)Avx2.MoveMask(Avx2.CompareGreaterThan(Vector256.Create(space),w1.AsSByte()))<<32);
                ulong stop=Bmi2.X64.ParallelBitDeposit(flag,marks);
                ulong shape=marks&((stop<<1)-1);
                int h=Hash(shape);
                if(stop!=0&&Add(ref tag,h)==shape)
                {
                    var right=Vector128.LoadUnsafe(ref Add(ref origin,at+Add(ref offsets,h)));
                    var z=Avx2.Shuffle(Vector256.Create(w0.GetLower(),right),Add(ref perm,h));
                    var s=Avx2.MultiplyAddAdjacent(Avx2.SubtractSaturate(z,Vector256.Create((byte)48)), Vector256.Create((short)266).AsSByte());
                    var four=Avx2.MultiplyAddAdjacent(s,Vector256.Create(65536+100,1,65536+100,65536+100,65536+100,1,65536+100,65536+100).AsInt16());
                    var r=Avx2.MultiplyAddAdjacent(Avx2.PackUnsignedSaturate(four,four).AsInt16(),Vector256.Create(65536+100,65536+10000,65536+100,65536+10000,65536+100,65536+10000,65536+100,65536+10000).AsInt16());
                    var leading=Avx2.Shuffle(s.AsByte(),Vector256.Create(-1,-250,-1,-1,-1,-250,-1,-1).AsByte()).AsInt32();
                    r+=Avx2.MultiplyLow(leading,Vector256.Create(100000000));
                    Avx2.Permute4x64(r.AsUInt64(),0x08).GetLower().AsInt32().StoreUnsafe(ref Add(ref dst,i));
                    at+=BitOperations.TrailingZeroCount(stop)+1;
                    i+=4;
                    continue;
                }
            }
            Add(ref dst,i++)=Token(source,ref end,ref at);
            if(end-at<64&&end==Buffer){end=Fill(source,at,end);at=32;}
            Add(ref dst,i++)=Read(source,ref end,ref at);
            if(at<end&&source[at]==10)++at;
        }
        e=end;p=at;
    }


    [MethodImpl(Inline)]
    static int Category(int x)
    {
        if(x>=100000)return x<1000000?6:x<10000000?7:x<100000000?8:x<1000000000?9:10;
        return x<10?1:x<100?2:x<1000?3:x<10000?4:5;
    }

    static int Typical(ref int tally,int upper)
    {
        int result=upper,best=-1;
        for(int p=upper;p>=3;p--)
        {
            int weight=Add(ref tally,p)+Add(ref tally,p-1)+Add(ref tally,p-2);
            if(weight>best){best=weight;result=p;}
        }
        return result;
    }

    static void ParseColors(byte[] source,ref int e,ref int p,int[] store,int n)
    {
        int probe=Math.Min(n,64);
        Span<int> tally=stackalloc int[11];
        tally.Clear();
        for(int i=0;i<probe;i++)
        {
            if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
            int v=Read(source,ref e,ref p);
            if(p<e&&source[p]==10)++p;
            store[i]=v;
            tally[Category(v)]++;
        }
        if(probe==n)return;
        var colors=new ulong[1<<SixBits];
        var look=Avx512Vbmi.IsSupported&&Avx512BW.IsSupported&&Bmi2.X64.IsSupported?
            SixTable(colors,false,0,6,Typical(ref MemoryMarshal.GetReference(tally),9)):null;
        Parse(source,ref e,ref p,ref store[probe],n-probe,colors,look,32,false);
    }

    static int QueryWidths(byte[] source,int p,int e)
    {
        Span<int> s=stackalloc int[22];
        s.Clear();
        int cutoff=Math.Min(e,p+1024),len=0,parity=0;
        for(int i=p;i<cutoff;i++)
        {
            if(source[i]>32){len++;continue;}
            if(len==0)continue;
            s[parity+Math.Min(len,10)]++;
            parity^=11;
            len=0;
        }
        return (Typical(ref s[0],6)<<4)|Typical(ref s[11],9);
    }

    [MethodImpl(Fast|MethodImplOptions.NoInlining)]
    static int[] Histogram(int[] store,int n,out int low)
    {
        ref int a=ref store[0];
        var minima=Vector256.Create(int.MaxValue);
        var maxima=Vector256<int>.Zero;
        int i=0;
        for(;i+8<=n;i+=8)
        {
            var v=Vector256.LoadUnsafe(ref a,(UIntPtr)(uint)i);
            minima=Vector256.Min(minima,v);
            maxima=Vector256.Max(maxima,v);
        }
        int lo=int.MaxValue,hi=0;
        for(int j=0;j<8;j++){lo=Math.Min(lo,minima.GetElement(j));hi=Math.Max(hi,maxima.GetElement(j));}
        for(;i<n;i++){int v=Add(ref a,i);lo=Math.Min(lo,v);hi=Math.Max(hi,v);}
        low=lo;
        int span=hi-lo+1;
        if(span>n*2)return null;
        var counts=new int[span];
        ref int count=ref counts[0];
        for(i=0;i<n;++i)++Add(ref count,Add(ref a,i)-lo);
        return counts;
    }

    [MethodImpl(Fast|MethodImplOptions.NoInlining)]
    static void DensePrefix(int[] map,int low,ref long pre)
    {
        int p=0;long sum=0;
        for(int i=0;i<map.Length;i++)
        {
            int e=p+map[i],v=low+i;
            while(p<e)Add(ref pre,++p)=sum+=v;
            map[i]=p;
        }
    }

    [MethodImpl(Fast|MethodImplOptions.NoInlining)]
    static void DenseAnswers(int count,ref int records,int n,int[] map,int low,ref long pre,ref long answers0)
    {
        ref ulong data=ref As<int,ulong>(ref records);
        ref int ranks=ref map[0];
        uint span=(uint)map.Length;
        for(uint i=0;i<(uint)count;i++)
        {
            ulong a=Add(ref data,(UIntPtr)i);
            int k=(int)a,x=(int)(a>>32),dx=x-low;
            int rank=(uint)dx<span?Add(ref ranks,dx):dx<0?0:n;
            int t=rank&~((rank-k)>>31),u=t-k;
            long ans=(long)x*k-Add(ref pre,t)+Add(ref pre,u&~(u>>31));
            Add(ref answers0,(UIntPtr)i)=ans|((long)u>>31);
        }
    }


    // The sample can only reject the dense path or suggest trying it.
    // The actual histogram path checks the full coordinate span.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool CouldBeDense(byte[] source,int p,int e,int n)
    {
        if(n<256)return false;
        int lo=int.MaxValue,hi=0;
        for(int i=0;i<Math.Min(8192,n);i++)
        {
            while(p<e&&source[p]<=32)p++;
            int v=0,start=p;
            while(p<e&&source[p]>32)v=v*10+source[p++]-48;
            if(p==e||p==start)return i>=64;
            lo=Math.Min(lo,v);hi=Math.Max(hi,v);
            if(hi-lo>=2*n)return false;
        }
        return true;
    }

    [MethodImpl(Fast|MethodImplOptions.NoInlining)]
    static void DenseCandidate(byte[] source,int e,int p,int n,int q)
    {

        // The palette feeds whichever rank structure actually fits the
        // full domain. On the non-dense path, spills overwrite only
        // already-consumed colors because spareCount <= consumedCount.
        var spill=new int[n+2];
        ParseColors(source,ref e,ref p,spill,n);
        var map=Histogram(spill,n,out int low);
        var rows=new ushort[map==null?Blocks*Cap+Cap+1:1];
        int gapBytes=(int)ByteOffset(ref NullRef<ushort>(),ref rows[0]);
        ref ushort cells=ref rows[map==null?(-gapBytes&31)>>1:0];
        int extra=0,spillLength=0;
        ref int spare=ref spill[0];
        var high=new int[map==null?Blocks+1:2];
        ref int hi=ref high[1];
        long[] prefix=new long[n+Cap+1];
        ref long pre=ref prefix[Cap];
        if(map!=null)DensePrefix(map,low,ref pre);
        else
        {
        for(int i=0;i<n;i++)
            PushOne(Add(ref spare,i),ref cells,ref spare,ref extra);
        if(extra>1)SortExtras(spill,extra);
        spillLength=extra;
        int rank=n;
        for(int id=Blocks-1;id>=0;--id)
        {
            Add(ref hi,id)=rank;
            int baseX=id<<Bits;
            ref ushort slot=ref Add(ref cells,id*Cap);
            var row=Vector256.LoadUnsafe(ref slot);
            int count=Avx2.IsSupported?Cap-(BitOperations.PopCount((uint)Avx2.MoveMask(Avx2.CompareEqual(row,Vector256<ushort>.Zero).AsByte()))>>1)
                :Cap-BitOperations.PopCount(Vector256.Equals(row,Vector256<ushort>.Zero).ExtractMostSignificantBits());
            if(Avx512F.IsSupported)
            {
                var origin=Vector512.Create((long)baseX-1);
                var part0=Vector128.LoadUnsafe(ref slot,0);
                (Avx512F.ConvertToVector512Int64(part0)+origin).StoreUnsafe(ref Add(ref pre,rank-Cap+1));
                var part8=Vector128.LoadUnsafe(ref slot,8);
                (Avx512F.ConvertToVector512Int64(part8)+origin).StoreUnsafe(ref Add(ref pre,rank-Cap+9));
            }
            else for(int t=Cap-count;t<Cap;t++)Add(ref pre,rank-Cap+1+t)=baseX-1+Add(ref slot,t);
            rank-=count;
            while(extra>0 && spill[extra-1]>=baseX)Add(ref pre,rank--)=spill[--extra];
        }
        pre=0;
        long sum=0;
        for(int i=1;i<=n;++i)Add(ref pre,i)=sum+=Add(ref pre,i);
        }
        if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
        while(p<e&&source[p]<=32)p++;
        int gap=0;
        for(int j=p;j<Math.Min(e,p+20);j++){if(source[j]==13){gap=1;break;} if(source[j]==10)break;}
        uint rowFlag=32u<<(gap*3);
        var tags=new ulong[1<<SixBits];
        int widths=QueryWidths(source,p,e);
        var table=Avx512Vbmi.IsSupported&&Avx512BW.IsSupported&&Bmi2.X64.IsSupported?SixTable(tags,true,gap,widths>>4,widths&15):null;
        byte[] split=null;Vector256<byte>[] pairTable=null;
        if(!Avx512Vbmi.IsSupported&&Avx2.IsSupported&&Bmi2.X64.IsSupported)
        {
            split=new byte[1<<LayoutBits];
            tags=new ulong[1<<LayoutBits];
            pairTable=Layouts(tags,gap,split);
        }
        uint[] digits=new uint[10000];
        for(uint i=0;i<10000;i++)
            digits[i]=0x30303030u+i/1000+((i/100%10)<<8)+((i/10%10)<<16)+((i%10)<<24);
        ref uint d=ref digits[0];
        byte[] dst=new byte[Buffer+32];
        ref byte o=ref dst[0];
        int op=0;
        SpillDirectory indexed=null;
        bool watch=spillLength>=Math.Max(128,n>>7)&&q>=4096;
        int longSearches=0;
        var answers=new long[Block];
        var ix=new int[Block];var query=new int[Block*2+2];
        ref int records=ref query[0];
        ref long answers0=ref answers[0];
        ref int ix0=ref ix[0];
        for(int next=0;next<q;next+=Block)
        {
            int count=Math.Min(Block,q-next);
            if(op+16*count>Buffer){output.Write(dst,0,op);op=0;}
            if(!Avx512Vbmi.IsSupported&&Avx2.IsSupported&&Bmi2.X64.IsSupported)
                TwoRows(source,ref e,ref p,ref records,count*2,tags,pairTable,split,8u<<(gap*2));
            else Parse(source,ref e,ref p,ref records,count*2,tags,table,rowFlag,true);
            if(map!=null)DenseAnswers(count,ref records,n,map,low,ref pre,ref answers0);
            else
            {
                if(indexed!=null)FindIndexed(count,ref records,ref cells,ref hi,indexed,ref ix0);
            else if(watch)
            {
                longSearches+=FindAndCount(count,ref records,ref cells,ref hi,ref pre,ref ix0);
                if(longSearches>=96+(spillLength>>11))
                {
                    if(q-next-count>=Math.Max(2048,spillLength>>3))
                        indexed=IndexSpills(spill,spillLength);
                    watch=false;
                }
            }
            else Find(count,ref records,ref cells,ref hi,ref pre,ref ix0);
                Resolve(count,ref records,ref ix0,ref pre,ref answers0);
            }
            for(int i=0;i<count;i++){
                op=Write(ref o,op,Add(ref answers0,i),ref d);
            }
        }
        output.Write(dst,0,op);
    }

    // A spill page is created only after actual queries encounter enough
    // of the discarded prefix. Its directory uses the upper residual
    // digits; the exact last step compares the true residual values.
    struct SpillCell {public int Last,First,Width;}
    sealed class SpillDirectory
    {
        public SpillCell[] Cells;
        public int[] Bounds;
        public ushort[] Values;
    }

    [MethodImpl(Inline)]
    static int SpillWidth(int count)
    {
        return count<16?0:Math.Min(Bits,Math.Max(1,BitOperations.Log2((uint)count)-2));
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static SpillDirectory IndexSpills(int[] values,int extra)
    {
        var index=new SpillDirectory();
        var rows=index.Cells=new SpillCell[Blocks];
        var compact=index.Values=new ushort[extra+Cap];
        int bins=1;
        ref SpillCell cell=ref rows[0];
        ref ushort dst=ref compact[Cap];
        ref int raw=ref values[0];
        for(int p=0;p<extra;)
        {
            int b=Add(ref raw,p)>>Bits,begin=p;
            do{Add(ref dst,p)=(ushort)(Add(ref raw,p)&Mask);++p;}while(p<extra&&(Add(ref raw,p)>>Bits)==b);
            ref SpillCell c=ref Add(ref cell,b);
            int w=SpillWidth(p-begin);
            c.Last=p;c.Width=w;
            if(w==0)c.First=begin;
            else
            {
                c.First=bins;
                bins+=(1<<w)+1;
            }
        }
        var bounds=index.Bounds=new int[bins];
        ref int map=ref bounds[0];
        for(int a=0;a<extra;)
        {
            int b=Add(ref raw,a)>>Bits;
            ref SpillCell c=ref Add(ref cell,b);
            int e=c.Last;
            if(c.Width!=0)
            {
                ref int slots=ref Add(ref map,c.First);
                int depth=1<<c.Width,step=1<<(Bits-c.Width),limit=step;
                Add(ref slots,-1)=a;
                for(int s=0;s<depth;s++,limit+=step)
                {
                    while(a<e&&Add(ref dst,a)<limit)++a;
                    Add(ref slots,s)=a;
                }
            }
            a=e;
        }
        return index;
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static int SearchSpill(ref ushort data,int x,int lo,int hi)
    {
        if(Add(ref data,lo)>x)return lo;
        if(Add(ref data,hi-1)<=x)return hi;
        int n=hi-lo,span=1<<BitOperations.Log2((uint)n);
        lo+=(((int)Add(ref data,lo+span-1)-x-1)>>31)&(n-span+1);
        for(int step=span>>1;step!=0;step>>=1)
            lo+=(((int)Add(ref data,lo+step-1)-x-1)>>31)&step;
        return lo;
    }

    [MethodImpl(Inline)]
    static int ExactSpillRank(int b,int r,int x,int k,ref SpillCell table,ref int map,ref ushort data)
    {
        ref SpillCell c=ref Add(ref table,b);
        int e=c.Last;
        if(e==0)return r;
        int bias=r-e,w=c.Width,start=c.First,lo,hi;
        if(w==0)
        {
            lo=start;
            hi=e;
        }
        else
        {
            int s=start+(x>>(Bits-w));
            lo=Add(ref map,s-1);hi=Add(ref map,s);
        }
        int count=hi-lo;
        if(hi+bias<k)return 0;
        if(count==0)return hi+bias;
        if(count<=Cap&&Avx2.IsSupported)
        {
            var v=Vector256.LoadUnsafe(ref Add(ref data,hi-Cap));
            var m=Avx2.CompareGreaterThan(v.AsInt16(),Vector256.Create((short)x));
            ulong bits=(uint)Avx2.MoveMask(m.AsByte());
            return hi+bias-(BitOperations.PopCount(bits>>((Cap-count)*2))>>1);
        }
        lo=Math.Max(lo,k-bias-1);
        return (lo>=hi?lo:SearchSpill(ref data,x,lo,hi))+bias;
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static void FindIndexed(int count,ref int records,ref ushort cells,ref int hi,SpillDirectory index,ref int ix0)
    {
        ref ulong data=ref As<int,ulong>(ref records);
        ref SpillCell entries=ref index.Cells[0];
        ref int map=ref index.Bounds[0];
        ref ushort keys=ref index.Values[Cap];
        for(uint i=0;i<(uint)count;i++)
        {
            ulong value=Add(ref data,(UIntPtr)i);
            int x=(int)(value>>32),k=(int)value;
            int j=x>>Bits;
            int drop=Excluded(ref Add(ref cells,(UIntPtr)(j*Cap)),(x&Mask)+1);
            int t=Add(ref hi,j)-drop;
            if(drop==Cap&&t>=k)t=ExactSpillRank(j,t,x&Mask,k,ref entries,ref map,ref keys);
            Add(ref ix0,(UIntPtr)i)=t&~((t-k)>>31);
        }
    }


    // Count only exact searches whose remaining interval is long enough
    // to benefit. Ordinary completed queries require no extra probing.
    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static int FindAndCount(int count,ref int records,ref ushort cells,ref int hi,ref long pre,ref int ix0)
    {
        ref ulong data=ref As<int,ulong>(ref records);
        int effort=0;
        for(uint i=0;i<(uint)count;i++)
        {
            ulong value=Add(ref data,(UIntPtr)i);
            int x=(int)(value>>32),k=(int)value;
            int j=x>>Bits;
            int drop=Excluded(ref Add(ref cells,(UIntPtr)(j*Cap)),(x&Mask)+1);
            int t=Add(ref hi,j)-drop;
            // A smaller rank cannot reach k. An endpoint below k-1
            // also cannot change an impossible answer.
            if(drop==Cap&&t>=k)
            {
                int lo=Math.Max(k-1,Add(ref hi,j-1));
                if(t-lo>=8)++effort;
                t=Lower(x,ref pre,lo,t);
            }
            Add(ref ix0,(UIntPtr)i)=t&~((t-k)>>31);
        }
        return effort;
    }
    
    [MethodImpl(Fast)]
    public static void Main()
    {
        input=new FileStream(new Microsoft.Win32.SafeHandles.SafeFileHandle(IntPtr.Zero,false),FileAccess.Read,1,false);
        output=new FileStream(new Microsoft.Win32.SafeHandles.SafeFileHandle((IntPtr)1,false),FileAccess.Write,1,false);
        byte[] source=new byte[Buffer+128];
        int e=Fill(source,32,32),p=32;
        int n=Token(source,ref e,ref p),q=Token(source,ref e,ref p);
        if(CouldBeDense(source,p,e,n))
        {
            DenseCandidate(source,e,p,n,q);
            return;
        }

        var rows=new ushort[Blocks*Cap+Cap+1];
        var spill=new int[n];
        // The extra Cap elements permit adjustment to a cache-friendly
        // offset in [0,15]. Correctness never relies on actual alignment.
        int gapBytes=(int)ByteOffset(ref NullRef<ushort>(),ref rows[0]);
        ref ushort cells=ref rows[(-gapBytes&31)>>1];
        int extra=0;
        ref int spare=ref spill[0];
        var colors=new ulong[1<<SixBits];
        var look=Avx512Vbmi.IsSupported&&Avx512BW.IsSupported&&Bmi2.X64.IsSupported?SixTable(colors,false,0):null;
        int[] tmp=new int[Block+2];
        ref int colors0=ref tmp[0];
        for(int endpoint=0;endpoint<n;endpoint+=Block)
        {
            int colorCount=Math.Min(Block,n-endpoint);
            Parse(source,ref e,ref p,ref colors0,colorCount,colors,look,32,false);
            for(int index=0;index<colorCount;++index)
                PushOne(Add(ref colors0,index),ref cells,ref spare,ref extra);
        }
        // Scan cells in descending order. Aligned-to-end stores may
        // write leading zero padding, overwritten by all earlier cells.
        if(extra>1)SortExtras(spill,extra);
        int spillLength=extra;
        var high=new int[Blocks+1];
        ref int hi=ref high[1];
        long[] prefix=new long[n+Cap+1];
        ref long pre=ref prefix[Cap];
        int rank=n;
        for(int id=Blocks-1;id>=0;--id)
        {
            Add(ref hi,id)=rank;
            int baseX=id<<Bits;
            ref ushort slot=ref Add(ref cells,id*Cap);
            var row=Vector256.LoadUnsafe(ref slot);
            int count=Avx2.IsSupported?Cap-(BitOperations.PopCount((uint)Avx2.MoveMask(Avx2.CompareEqual(row,Vector256<ushort>.Zero).AsByte()))>>1)
                :Cap-BitOperations.PopCount(Vector256.Equals(row,Vector256<ushort>.Zero).ExtractMostSignificantBits());
            if(Avx512F.IsSupported)
            {
                var origin=Vector512.Create((long)baseX-1);
                var part0=Vector128.LoadUnsafe(ref slot,0);
                (Avx512F.ConvertToVector512Int64(part0)+origin).StoreUnsafe(ref Add(ref pre,rank-Cap+1));
                var part8=Vector128.LoadUnsafe(ref slot,8);
                (Avx512F.ConvertToVector512Int64(part8)+origin).StoreUnsafe(ref Add(ref pre,rank-Cap+9));
            }
            else for(int t=Cap-count;t<Cap;t++)Add(ref pre,rank-Cap+1+t)=baseX-1+Add(ref slot,t);
            rank-=count;
            while(extra>0 && spill[extra-1]>=baseX)Add(ref pre,rank--)=spill[--extra];
        }
        pre=0;
        long sum=0;
        for(int i=1;i<=n;++i)Add(ref pre,i)=sum+=Add(ref pre,i);
        if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
        while(p<e&&source[p]<=32)p++;
        int gap=0;
        for(int j=p;j<Math.Min(e,p+20);j++){if(source[j]==13){gap=1;break;} if(source[j]==10)break;}
        uint rowFlag=32u<<(gap*3);
        var tags=new ulong[1<<SixBits];
        var table=Avx512Vbmi.IsSupported&&Avx512BW.IsSupported&&Bmi2.X64.IsSupported?SixTable(tags,true,gap):null;
        byte[] split=null;Vector256<byte>[] pairTable=null;
        if(!Avx512Vbmi.IsSupported&&Avx2.IsSupported&&Bmi2.X64.IsSupported)
        {
            split=new byte[1<<LayoutBits];
            tags=new ulong[1<<LayoutBits];
            pairTable=Layouts(tags,gap,split);
        }
        uint[] digits=new uint[10000];
        for(uint i=0;i<10000;i++)
            digits[i]=0x30303030u+i/1000+((i/100%10)<<8)+((i/10%10)<<16)+((i%10)<<24);
        ref uint d=ref digits[0];
        byte[] dst=new byte[Buffer+32];
        ref byte o=ref dst[0];
        int op=0;
        SpillDirectory indexed=null;
        bool watch=spillLength>=Math.Max(128,n>>7)&&q>=4096;
        int longSearches=0;
        var answers=new long[Block];
        var ix=new int[Block];var query=new int[Block*2+2];
        ref int records=ref query[0];
        ref long answers0=ref answers[0];
        ref int ix0=ref ix[0];
        for(int next=0;next<q;next+=Block)
        {
            int count=Math.Min(Block,q-next);
            if(op+16*count>Buffer){output.Write(dst,0,op);op=0;}
            if(!Avx512Vbmi.IsSupported&&Avx2.IsSupported&&Bmi2.X64.IsSupported)
                TwoRows(source,ref e,ref p,ref records,count*2,tags,pairTable,split,8u<<(gap*2));
            else Parse(source,ref e,ref p,ref records,count*2,tags,table,rowFlag,true);
            if(indexed!=null)FindIndexed(count,ref records,ref cells,ref hi,indexed,ref ix0);
            else if(watch)
            {
                longSearches+=FindAndCount(count,ref records,ref cells,ref hi,ref pre,ref ix0);
                if(longSearches>=96+(spillLength>>11))
                {
                    if(q-next-count>=Math.Max(2048,spillLength>>3))
                        indexed=IndexSpills(spill,spillLength);
                    watch=false;
                }
            }
            else Find(count,ref records,ref cells,ref hi,ref pre,ref ix0);
            Resolve(count,ref records,ref ix0,ref pre,ref answers0);
            for(int i=0;i<count;i++){
                op=Write(ref o,op,Add(ref answers0,i),ref d);
            }
        }
        output.Write(dst,0,op);
    }
}
