// CodeRun Snow #2: exact skyline, standalone managed .NET 8.
// Scatter by left endpoint; sort locally and retain the active
// non-dominated intervals. The heap fallback bounds worst-case time.
// An increasing sequence of right endpoints uses a monotone deque, including
// a late transfer to a heap if that ordering fails. Standard Linux fds 0/1 only.
// No embedded binaries, external packages, unsafe compiler option, or files.
// A certified non-overlapping prefix stays in its own pages. If overlap
// begins, use the same pages as a queue of compact skyline events instead.
// Touching intervals of equal height merge; touching distinct heights switch
// directly. Events are never streamed until their exact count is known.
// On near-regular starts, group slots in 16K pages, then restore order
// inside each page. Duplicates or off-grid records become a separate sweep;
// promote grid intervals containing any of their endpoints into that sweep.
// Every remaining grid interval lies within a constant background segment.
// Keep the original algorithm as a lossless escape for irregular inputs.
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
    const int Shift = 21, Buckets = 1 << (30-Shift);
    const int Page = 256;
    const int Buffer = 1 << 17;
    static Stream input, output;
    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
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

    // Each standard line ends with three numbers. The final 32 bytes before its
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
        // Avoid a zero-mask false hit without a per-row zero check:
        // Index(0) == 0, while Index(1) != 0.
        if(tags[0]==0)tags[0]=1;
        return table;
    }

    [MethodImpl(Inline)]
    static Vector128<int> ConvertDigits(Vector256<byte> bytes)
    {
        var pairs=Avx2.MultiplyAddAdjacent(Avx2.SubtractSaturate(bytes,Vector256.Create((byte)48)),Vector256.Create((short)266).AsSByte());
        var high=Ssse3.Shuffle(pairs.GetUpper().AsByte(),Vector128.Create(0xffffff08u,0xffffff0au,0xffffff0cu,0xffffffffu).AsByte()).AsInt32();
        var four=Avx2.MultiplyAddAdjacent(pairs,Vector256.Create(65536+100).AsInt16());
        var limbs=Avx512F.VL.IsSupported?Avx512F.VL.ConvertToVector128Int16(four):
                Sse41.PackUnsignedSaturate(four.GetLower(),four.GetUpper()).AsInt16();
        var low=Sse2.MultiplyAddAdjacent(limbs,Vector128.Create(65536+10000).AsInt16());
        var result=Sse2.Add(low,Sse41.MultiplyLow(high,Vector128.Create(100000000)));
        return result;

    }

    // Only the standard, tightly spaced line format is eligible here.
    // The full delimiter signature is checked before any field is consumed.
    [MethodImpl(Fast)]
    static int Chunk(ref byte origin,int at,int e,int remaining,ref Vector256<byte> perm,ref uint tags,
                     ref Roof data,ref int pos,ref int alloc,ref int back,ref int consumed)
    {
        int free=alloc;
        int n=0;
        int stop=e-64;
        while(at<=stop && n<remaining)
        {
            var raw=Vector512.LoadUnsafe(ref Add(ref origin,at));
            ulong lines=Vector512.Equals(raw,Vector512.Create((byte)10)).ExtractMostSignificantBits();
            ulong spaces=Vector512.LessThan(raw,Vector512.Create((byte)33)).ExtractMostSignificantBits();
            int len=BitOperations.TrailingZeroCount(lines);
            uint mask=(uint)((spaces<<-len)>>32);
            int k=Index(mask);
            if(Add(ref tags,k)!=mask || len<7 || len==64 || mask==0)break;
            at+=len+1;
            var fields=Vector256.LoadUnsafe(ref Add(ref origin,at-33));
            var bytes=Avx512Vbmi.VL.PermuteVar32x8(fields,Add(ref perm,k));
            var v=ConvertDigits(bytes);
            int j=v.ToScalar()>>Shift;
            int dst=Add(ref pos,j);
            if((dst&(Page-1))==0){Add(ref back,free/Page)=dst;dst=free;free+=Page;}
            Add(ref data,dst)=new Roof(v);
            Add(ref pos,j)=dst+1;
            ++n;
        }
        alloc=free;
        consumed+=n;
        return at;
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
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
                return ConvertDigits(bytes);
            }
        }
        Token(src,ref e,ref p,true);
        int l=Token(src,ref e,ref p),r=Token(src,ref e,ref p),h=Token(src,ref e,ref p);
        return Vector128.Create(l,r,h,0);
    }

    // Quantiles choose witnesses, never the answer. Only a strictly
    // lower roof fully covered by their union may be discarded here.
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
        cut=h[coverage>=125?2000:coverage>=15?1830:1340];
        int[] reach=new int[((span-1)>>shift)+2];
        foreach(Roof v in sample)
        {
            if(v.H<cut)continue;
            int k=(v.L-origin+(1<<shift)-1)>>shift;
            reach[k]=Math.Max(reach[k],v.R);
        }
        MergeReach(reach,origin,shift);
        int hidden=0;
        foreach(Roof v in sample)
            if(v.H<cut&&v.R<=reach[(v.L-origin)>>shift])hidden++;
        return hidden>sample.Length/8?reach:null;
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
        Array.Clear(reach);
        for(int e=pos;e>0;)
        {
            int start=(e-1)&-Page;
            for(int i=start;i<e;i++)
            {
                Roof v=a[i];int x=(v.L-origin+511)>>9;
                if(v.H>=cut && v.R>reach[x]) reach[x]=v.R;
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
                count+=((v.H>=cut)|(v.R>reach[(v.L-origin)>>9]))?1:0;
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
        if(j>=split)j=j==split?split+((v.L>>12)&511):j+511;
        int dst=Add(ref pos,j);
        if((dst&(Page-1))==0){back[free/Page]=dst;dst=free;free+=Page;}
        Add(ref data,dst)=v;
        Add(ref pos,j)=dst+1;
    }

    // A block is kept in its already allocated input pages while it remains
    // disjoint. Only when an overlap occurs do we promote to the general sweep.
    static Roof[] directData;
    static int[] directBack,directPos;
    static int directSize;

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

    static int touching,previousH;
    [MethodImpl(Fast)]
    static bool NonOverlapping(Roof[] a,int n,int right)
    {
        if(n==0)return true;
        if(a[0].L<right)return false;
        int skip=0;
        if(a[0].L==right||!Disjoint(ref a[0],n))
        {
            int last=previousH;
            ref Roof data=ref a[0];
            for(int i=0;i<n;i++)
            {
                Roof z=Add(ref data,i);
                if(z.L<right)return false;
                if(z.L==right)skip+=z.H==last?2:1;
                right=z.R;last=z.H;
            }
        }
        touching+=skip;
        previousH=a[n-1].H;
        return true;
    }

    static int limitPrefix;

    [MethodImpl(Fast)]
    static void Consume(ref Sweep result,Roof[] records,int[] back,int[] pos,int j,int n,
                        Roof[] sorted,int count,ref int endR,ref int total)
    {
        if(result==null)
        {
            if(NonOverlapping(sorted,count,endR))
            {
                endR=sorted[count-1].R;
                int t=0;
                for(int e=pos[j];e>0;)
                {
                    int start=(e-1)&-Page;
                    Array.Copy(sorted,t,records,start,e-start);t+=e-start;
                    e=back[start/Page];
                }
                total+=count;
                return;
            }
            // The prefix before this bucket has no overlaps. Its last right
            // edge is the only one that might still change.
            directData=records;directSize=total;directBack=back;directPos=pos;limitPrefix=j;
            result=new Sweep(n,true);
            pages=new OutputPages(records,back);
            if(total>0)
            {
                result.Active[1]=Key(previousH,endR);
                result.Last=previousH;result.Size=1;
            }
        }
        pages.Push(result,sorted,count,pos[j],back);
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
            if(NonOverlapping(a,n,-1))
            {
                directData=a;directSize=n;directBack=null;directPos=null;
                return null;
            }
            var result=new Sweep(n);
            result.Take(a,n);
            result.Finish();
            return result;
        }
        var cursor=new int[split==Buckets?Buckets:Buckets+511];
        var records=GC.AllocateUninitializedArray<Roof>(n+Page*(cursor.Length+2));
        var back=new int[records.Length/Page+1];
        int free=Page;
        for(int i=0;i<n;++i)Scatter(a[i],split,ref records[0],ref cursor[0],ref free,back);
        return Sort(records,back,cursor,n,0,split);
    }


    const int GridBits=14,GridPage=1<<GridBits,GridMask=GridPage-1;
    static ulong[] grid;
    static int gridBase,gridStep,gridCount;
    const int MaxExtras=8192;
    static ulong[] overlay;
    static int edges;

    // On the lattice path every accepted key is retained in lossless form.
    // Reconstruct the verified prefix before resuming the ordinary scatter
    // if alignment, bounds, uniqueness, spacing or width ever fails.
    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static Sweep Recover(int n,Roof[] sample,int first,Roof cur,int split,int origin,int step,
                         ulong[] items,int[] sizes,byte[] source,int p,int e,
                         ref Vector256<byte> perm,ref uint tags,Roof[] extras,int count,int ordered)
    {
        var cursor=new int[split==Buckets?Buckets:Buckets+511];
        var records=GC.AllocateUninitializedArray<Roof>(n+Page*(cursor.Length+2));
        var back=new int[records.Length/Page+1];
        int free=Page;
        for(int j=0;j<sizes.Length;j++)
        {
            int from=j<<GridBits,end=from+(j<ordered?GridPage:sizes[j]);
            for(int i=from;i<end;i++)
            {
                ulong t=items[i+(j<ordered?0:GridPage)];
                if(t==0)continue;
                int x=origin+(from+((int)(t>>48)&GridMask))*step;
                int width=(ushort)(t>>32);
                Scatter(new Roof(x,x+width,(int)t),split,ref records[0],ref cursor[0],ref free,back);
            }
        }
        for(int i=0;i<count;i++)Scatter(extras[i],split,ref records[0],ref cursor[0],ref free,back);
        if(first<n)Scatter(cur,split,ref records[0],ref cursor[0],ref free,back);
        for(int i=first+1;i<n;i++)
        {
            Roof v;
            if(i<sample.Length)v=sample[i];
            else
            {
                if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
                v=new Roof(Parse(source,ref e,ref p,ref perm,ref tags));
            }
            Scatter(v,split,ref records[0],ref cursor[0],ref free,back);
        }
        return Sort(records,back,cursor,n,0,split);
    }

    // Turn contiguous page logs into an exact permutation with possible
    // holes. Duplicate keys are kept, but moved into the exception sweep.
    [MethodImpl(Fast)]
    static int OrderPages(ulong[] items,int[] sizes,Roof[] extras,ref int count,int origin,int step)
    {
        ref ulong a=ref items[GridPage];
        for(int b=0;b<sizes.Length;b++)
        {
            int begin=b<<GridBits,limit=begin+sizes[b],used=count;
            ref ulong tmp=ref items[begin];
            if(b>0 && sizes[b]==GridPage && sizes[b-1]==GridPage)
            {
                // Neighboring source pages have opposite slot parity
                // (bit GridBits of q, i.e. bit 62 of the packed key).
                // When both logs are full, encountering the current
                // parity in a target proves a duplicate. With no duplicate
                // the new log fills every slot, so no clearing is needed.
                ulong clashing=0;
                for(int i=begin;i<limit;i++)
                {
                    ulong v=Add(ref a,i);
                    ref ulong place=ref Add(ref tmp, (UIntPtr)((v>>48)&GridMask));
                    clashing|=~(place^v);
                    place=v;
                }
                if((clashing & (1UL<<62))==0)continue;
            }
            Array.Clear(items,begin,GridPage);
            for(int i=begin;i<limit;i++)
            {
                ulong z=Add(ref a,i);
                int slot=(int)(z>>48)&GridMask;
                if(Add(ref tmp,slot)!=0)
                {
                    if(used==MaxExtras)return b;
                    int x=origin+(begin+slot)*step;
                    extras[used++]=new Roof(x,x+(ushort)(z>>32),(int)z);
                }
                else Add(ref tmp,slot)=z;
            }
            count=used;
        }
        return -1;
    }

    // Promote a regular rectangle if either exceptional endpoint lands
    // inside it or exactly on either of its endpoints.
    // Remaining regular rectangles are therefore separated by positive gaps
    // from every endpoint of the overlay. They either disappear completely
    // or add exactly two corners to a segment with a constant background.
    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static int Overlay(ulong[] items,Roof[] extras,int count,int origin,int step)
    {
        int initial=count;
        for(int i=0;i<initial;i++)
        {
            Roof v=extras[i];
            for(int j=0;j<2;j++)
            {
                int dx=(j==0?v.L:v.R)-origin;
                if(dx<0)continue;
                int q=dx/step;
                if(q>=items.Length-GridPage||items[q]==0)continue;
                int x=origin+q*step;
                ulong z=items[q];
                if(dx-q*step>(ushort)(z>>32))continue;
                extras[count++]=new Roof(x,x+(ushort)(z>>32),(int)z);
                items[q]=0;
            }
        }
        if(count==1)
        {
            overlay=new[]{Key(extras[0].L,extras[0].H),Key(extras[0].R,0)};
            edges=2;
        }
        else if(count<=12)
        {
            // A tiny exceptional set does not need a heap or a general sort.
            int prev=-1,h=0;
            edges=0;
            overlay=new ulong[count*2];
            while(true)
            {
                int x=int.MaxValue;
                for(int i=0;i<count;i++)
                {
                    if(extras[i].L>prev)x=Math.Min(x,extras[i].L);
                    if(extras[i].R>prev)x=Math.Min(x,extras[i].R);
                }
                if(x==int.MaxValue)break;
                int next=0;
                for(int i=0;i<count;i++)
                    if(extras[i].L<=x&&x<extras[i].R)next=Math.Max(next,extras[i].H);
                if(next!=h)overlay[edges++]=Key(x,next);
                h=next;prev=x;
            }
        }
        else
        {
            MiniSweep(extras,count);
        }
        return count;
    }

    [MethodImpl(Fast|MethodImplOptions.NoInlining)]
    static void MiniSweep(Roof[] extras,int count)
    {
        // The overlay only needs a small heap. Sort its starts as
        // packed (left, index) keys; do not make a second Roof array.
        var keys=GC.AllocateUninitializedArray<ulong>(count);
        for(int i=0;i<count;i++)keys[i]=Key(extras[i].L,i);
        if(count<=64)
        {
            for(int i=1;i<count;i++)
            {
                ulong key=keys[i];
                int p=i;
                while(p>0&&keys[p-1]>key){keys[p]=keys[p-1];--p;}
                keys[p]=key;
            }
        }
        else
        {
            var tmp=GC.AllocateUninitializedArray<ulong>(count);
            var bins=new int[1024];
            for(int bit=32;bit<62;bit+=10)
            {
                if(bit!=32)Array.Clear(bins);
                for(int i=0;i<count;i++)bins[(int)(keys[i]>>bit)&1023]++;
                int pos=0;
                for(int i=0;i<1024;i++){int c=bins[i];bins[i]=pos;pos+=c;}
                for(int i=0;i<count;i++)
                {
                    ulong z=keys[i];
                    tmp[bins[(int)(z>>bit)&1023]++]=z;
                }
                var prev=keys;keys=tmp;tmp=prev;
            }
        }
        var active=GC.AllocateUninitializedArray<ulong>(count+1);
        overlay=GC.AllocateUninitializedArray<ulong>(count*2);
        int next=0,size=0,last=0;
        edges=0;
        while(next<count||size>0)
        {
            int x=next==count?int.MaxValue:(int)(keys[next]>>32);
            if(size>0)x=Math.Min(x,(int)active[1]);
            while(size>0&&(int)active[1]<=x)
            {
                ulong end=active[size--];
                int cur=1;
                while(cur*2<=size)
                {
                    int child=cur*2;
                    if(child<size&&active[child+1]>active[child])child++;
                    if(end>=active[child])break;
                    active[cur]=active[child];
                    cur=child;
                }
                active[cur]=end;
            }
            while(next<count&&(int)(keys[next]>>32)==x)
            {
                Roof v=extras[(int)keys[next++]];
                ulong key=Key(v.H,v.R);
                int cur=++size;
                while(cur>1&&active[cur>>1]<key){active[cur]=active[cur>>1];cur>>=1;}
                active[cur]=key;
            }
            int h=size==0?0:(int)(active[1]>>32);
            if(h!=last)overlay[edges++]=Key(x,h);
            last=h;
        }
    }

    [MethodImpl(Inline)]
    static int Slot(int x)=>Math.Min((grid.Length-GridPage),Math.Max(0,x-gridBase+gridStep-1)/gridStep);

    [MethodImpl(Fast)]
    static int Hidden()
    {
        int hidden=0;
        for(int j=0;j+1<edges;j++)
        {
            int h=(int)overlay[j];
            if(h==0)continue;
            int lo=Slot((int)(overlay[j]>>32)),end=Slot((int)(overlay[j+1]>>32));
            for(int i=lo;i<end;i++)
                if((uint)((int)grid[i]-1)<(uint)h)hidden++;
        }
        return hidden;
    }

    [MethodImpl(Fast)]
    static int GridRows(ref byte start,int at,int e,int left,ref Vector256<byte> perm,ref uint tags,
                        ref ulong data,ref int cursor,int bias,int step,uint mul,int tz,int capacity,ref int done)
    {
        // Each accepted row consumes at least 8 bytes. The fast path
        // checks its full three-delimiter signature and stops before
        // the first exceptional row. Parse handles it exactly once.
        // On VBMI, the line's own 64-byte scan also supplies the digits.
        int stop=Math.Min(e-64,at+8*(left-1)),k=0;
        while(at<=stop)
        {
            ulong nl,spaces;
            Vector512<byte> wide=default;
            if(Avx512BW.IsSupported)
            {
                var raw=wide=Vector512.LoadUnsafe(ref Add(ref start,at));
                nl=Vector512.Equals(raw,Vector512.Create((byte)10)).ExtractMostSignificantBits();
                spaces=Vector512.LessThan(raw,Vector512.Create((byte)33)).ExtractMostSignificantBits();
            }
            else
            {
                var a0=Vector256.LoadUnsafe(ref Add(ref start,at));
                var a1=Vector256.LoadUnsafe(ref Add(ref start,at+32));
                nl=Vector256.Equals(a0,Vector256.Create((byte)10)).ExtractMostSignificantBits()
                    | ((ulong)Vector256.Equals(a1,Vector256.Create((byte)10)).ExtractMostSignificantBits()<<32);
                spaces=Avx2.CompareGreaterThan(Vector256.Create((sbyte)33),a0.AsSByte()).ExtractMostSignificantBits()
                    | ((ulong)Avx2.CompareGreaterThan(Vector256.Create((sbyte)33),a1.AsSByte()).ExtractMostSignificantBits()<<32);
            }
            int end=BitOperations.TrailingZeroCount(nl);
            uint mask=(uint)((spaces<<-end)>>32);
            int cr=(int)(mask>>31),len=end-cr;
            mask<<=cr;
            uint key=(uint)Index(mask);
            if(Add(ref tags,(UIntPtr)key)!=mask || (uint)(end-7)>=57)break;
            int next=at+len+1;
            Vector256<byte> digits;
            if(Avx512Vbmi.IsSupported&&Avx512Vbmi.VL.IsSupported&&Avx512BW.IsSupported)
            {
                var idxrow=Avx2.Add(Add(ref perm,(UIntPtr)key),Vector256.Create((byte)(len-32)));
                digits=Avx512Vbmi.PermuteVar64x8(wide,idxrow.ToVector512Unsafe()).GetLower();
            }
            else if(Avx512Vbmi.VL.IsSupported)
                digits=Avx512Vbmi.VL.PermuteVar32x8(Vector256.LoadUnsafe(ref Add(ref start,next-33)),Add(ref perm,(UIntPtr)key));
            else
            {
                var fields=Vector256.LoadUnsafe(ref Add(ref start,next-33));
                var other=Avx2.Permute4x64(fields.AsUInt64(),0x4e).AsByte();
                digits=Avx2.Or(Avx2.Shuffle(fields,Add(ref perm,(UIntPtr)key)),Avx2.Shuffle(other,Add(ref perm,(UIntPtr)(key+(1<<HashBits)))));
            }
            var v=ConvertDigits(digits);
            int x=v.ToScalar(),w=v.GetElement(1)-x;
            uint q=BitOperations.RotateRight((uint)(x-bias)*mul,tz);
            if((q|(uint)((step-1-w)>>31))>=(uint)capacity)break;
            ref int pos=ref Add(ref cursor,(UIntPtr)(q>>GridBits));
            uint idx=(uint)pos;
            if(idx>=GridPage)break;
            pos=(int)idx+1;
            Add(ref data,(UIntPtr)((q&~(uint)GridMask)+idx))=Key((int)(q<<16)|w,v.GetElement(2));
            at+=end+1;
            k++;
        }
        done+=k;
        return at;
    }

    // Let step = 2^tz * odd. GridRows multiplies dx by odd^{-1} modulo
    // 2^32 and rotates away the low tz bits. Misalignment rotates a one
    // into the high tz bits, so q >= cap (cap * step < 1.04e9). For any
    // q < cap, dx and q * step differ by less than 2^32, excluding aliases.
    // The sample and single-row path check the same condition explicitly.
    [MethodImpl(Fast)]
    static Sweep Grid(int n,Roof[] sample,int minX,int maxX,int step,int split,
                      byte[] source,int p,int e,ref Vector256<byte> perm,ref uint tags)
    {
        int origin=maxX-(n-1)*step,cap=n+(minX-origin)/step;
        var sizes=new int[(cap+GridMask)>>GridBits];
        var extras=GC.AllocateUninitializedArray<Roof>(MaxExtras*3);
        int count=0;
        // Scatter starts one page ahead. Page b is ordered directly
        // into the space just vacated by page b-1, avoiding a copy.
        var items=GC.AllocateUninitializedArray<ulong>((sizes.Length+1)<<GridBits);
        ref ulong dst=ref items[GridPage];
        ref int cursor=ref sizes[0];
        int tz=BitOperations.TrailingZeroCount((uint)step),low=(1<<tz)-1;
        uint odd=(uint)step>>tz,mul=1;
        for(int j=0;j<5;j++)mul*=2-odd*mul;
        for(int i=0;i<n;i++)
        {
            Roof v;
            if(i<sample.Length)v=sample[i];
            else
            {
                if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
                if(Avx2.IsSupported)
                {
                    p=GridRows(ref source[0],p,e,n-i,ref perm,ref tags,ref dst,ref cursor,origin,step,mul,tz,cap,ref i);
                    if(i>=n)break;
                    if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
                }
                v=new Roof(Parse(source,ref e,ref p,ref perm,ref tags));
            }
            int dx=v.L-origin,w=v.R-v.L;
            int q=(int)(((uint)dx>>tz)*mul);
            if((uint)q<(uint)cap && (dx&low)==0 && w<step)
            {
                int block=q>>GridBits;
                int at=Add(ref cursor,block);
                if(at<GridPage)
                {
                    Add(ref cursor,block)=at+1;
                    Add(ref dst,(q&~GridMask)+at)=Key((q<<16)|w,v.H);
                    continue;
                }
            }
            if(count==MaxExtras)
                return Recover(n,sample,i,v,split,origin,step,items,sizes,source,p,e,ref perm,ref tags,extras,count,0);
            extras[count++]=v;
        }
        int failed=OrderPages(items,sizes,extras,ref count,origin,step);
        if(failed>=0)
            return Recover(n,sample,n,default,split,origin,step,items,sizes,source,p,e,ref perm,ref tags,extras,count,failed);
        if(count!=0)count=Overlay(items,extras,count,origin,step);
        else edges=0;
        grid=items;gridBase=origin;gridStep=step;gridCount=n-count;
        return null;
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
            int gcd=0,minX=sample[0].L,maxX=minX,maxW=sample[0].R-minX;
            for(int i=1;i<count;i++)
            {
                int d=sample[i].L-sample[i-1].L;
                up|=d;down|=-d;
                if(gcd!=1)
                {
                    int z=Math.Abs(d);
                    while(z!=0){int t=gcd%z;gcd=z;z=t;}
                }
                minX=Math.Min(minX,sample[i].L);maxX=Math.Max(maxX,sample[i].L);
                maxW=Math.Max(maxW,sample[i].R-sample[i].L);
            }
            if(up>=0||down>=0)return Ordered(n,sample,up>=0,split,source,e,p,ref perm,ref tags[0]);
            if(gcd>maxW && (long)gcd*(n-1)<=1000000000
                && (maxX-minX)/gcd>n*97/100 && (maxX-minX)/gcd<n)
                return Grid(n,sample,minX,maxX,gcd,split,source,p,e,ref perm,ref tags[0]);
        }
        return General(n,sample,split,source,e,p,ref perm,tags);
    }

    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static Sweep General(int n,Roof[] sample,int split,byte[] source,int e,int p,
                         ref Vector256<byte> perm,uint[] tags)
    {
        int count=sample.Length;
        int free=Page,cut=0,localCut=0,origin=0,shift=0;
        int[] reach=n>=131072?Filter(sample,n,out cut,out localCut,out origin,out shift):null;
        var cursor=new int[split==Buckets?Buckets:Buckets+511];
        var records=GC.AllocateUninitializedArray<Roof>(n+Page*(cursor.Length+2));
        var back=new int[records.Length/Page+1];
        ref int pos=ref cursor[0];
        ref Roof data=ref records[0];
        for(int i=0;i<count;i++)
            Scatter(sample[i],split,ref data,ref pos,ref free,back);

        if(reach==null && split==Buckets)
        {
            for(int i=count;i<n;)
            {
                if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
                if(Avx512BW.IsSupported && Avx512Vbmi.VL.IsSupported)
                {
                    p=Chunk(ref source[0],p,e,n-i,ref perm,ref tags[0],ref data,ref pos,ref free,ref back[0],ref i);
                    if(i==n)break;
                    if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
                }
                var v=Parse(source,ref e,ref p,ref perm,ref tags[0]);
                int j=v.ToScalar()>>Shift;
                int dst=Add(ref pos,j);
                if((dst&(Page-1))==0){back[free/Page]=dst;dst=free;free+=Page;}
                Add(ref data,dst)=new Roof(v);
                Add(ref pos,j)=dst+1;
                i++;
            }
        }
        else
        for(int i=count;i<n;i++)
        {
            if(e-p<64&&e==Buffer){e=Fill(source,p,e);p=32;}
            var v=Parse(source,ref e,ref p,ref perm,ref tags[0]);
            int l=v.ToScalar();
            if(reach!=null && v.GetElement(2)<cut)
            {
                int index=(l-origin)>>shift;
                if((uint)index<(uint)reach.Length&&v.GetElement(1)<=reach[index])continue;
            }
            Scatter(new Roof(v),split,ref data,ref pos,ref free,back);
        }
        return Sort(records,back,cursor,n,localCut,split);
    }

    // Recycle input pages in logical output order. Each consumed rectangle
    // releases sixteen bytes; both of its skyline corners together take
    // exactly sixteen bytes. Even when a branch emits a previous right edge
    // late, no prefix can use more than the released pages.
    sealed class OutputPages
    {
        public readonly Roof[] Data;
        public readonly int[] Offset;
        public int Count,Ready;
        public OutputPages(Roof[] data,int[] back)
        {
            Data=data;Offset=new int[back.Length+1];Ready=1; // reserve page 0 for a delayed prefix edge
        }
        [MethodImpl(Inline)]
        public void Reuse(int e,int[] back)
        {
            while(e>0)
            {
                int first=(e-1)&-Page;
                Offset[Ready++]=first;
                e=back[first/Page];
            }
        }
        [MethodImpl(Fast)]
        public void Append(Sweep current)
        {
            int read=0,total=Count;
            ref ulong data=ref As<Roof,ulong>(ref Data[0]);
            ref ulong items=ref current.Answer[0];
            while(read<current.Count)
            {
                int page=total/(Page*2),offset=total%(Page*2);
                int run=Math.Min(Page*2-offset,current.Count-read);
                int to=Offset[page]*2+offset;
                CopyBlockUnaligned(ref As<ulong,byte>(ref Add(ref data,to)),ref As<ulong,byte>(ref Add(ref items,read)),(uint)(run*8));
                total+=run;read+=run;
            }
            Count=total;current.Count=0;
        }
        public void Push(Sweep sweep,Roof[] sorted,int n,int e,int[] back)
        {
            Reuse(e,back);
            sweep.Reserve(n);
            sweep.Take(sorted,n);
            Append(sweep);
        }
    }

    static OutputPages pages;
    [MethodImpl(Fast)]
    static Sweep Sort(Roof[] records,int[] back,int[] cursor,int n,int cut,int split)
    {
        Sweep sweep=null;
        if(cut!=0)
        {
            sweep=new Sweep(n,true);
            pages=new OutputPages(records,back);
        }
        int endR=-1,total=0;
        ref Roof src=ref records[0];
        var hist=new int[3072];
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
            int origin=j<split? j<<Shift : j<split+512? (split<<Shift)+((j-split)<<12) : (j-511)<<Shift;
            sorted[count]=new Roof(int.MaxValue,int.MaxValue,0);
            if(count>512&&TryGrid(records,back,cursor[j],sorted,count))
            {
                Consume(ref sweep,records,back,cursor,j,n,sorted,count,ref endR,ref total);continue;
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
                    ++Add(ref d,1024+((x>>10)&2047));
                }
            }
            else for(int e=cursor[j];e>0;)
            {
                int start=(e-1)&-Page;
                for(int i=start;i<e;i++)
                {
                    int x=Add(ref src,i).L;
                    ++Add(ref d,x&1023);
                    ++Add(ref d,1024+((x>>10)&2047));
                }
                e=back[start/Page];
            }
            int u=0,v=0;
            for(int i=0;i<1024;i++){int c=Add(ref d,i);Add(ref d,i)=u;u+=c;}
            for(int i=1024;i<3072;i++){int c=Add(ref d,i);Add(ref d,i)=v;v+=c;}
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
                Roof z=Add(ref tmp,i);Add(ref dst,Add(ref d,1024+((z.L>>10)&2047))++)=z;
            }
            Consume(ref sweep,records,back,cursor,j,n,sorted,count,ref endR,ref total);
        }
        if(sweep==null)
        {
            directData=records;directSize=total;directBack=back;directPos=cursor;limitPrefix=cursor.Length;
            return null;
        }
        sweep.Reserve(0);
        sweep.Finish();
        pages.Append(sweep);sweep.Count=pages.Count;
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
        public readonly ulong[] Active; public ulong[] Answer;
        public int Count,Size,Last;
        public bool Heap;
        int Front;
        public Sweep(int n,bool small=false)
        {
            Active=GC.AllocateUninitializedArray<ulong>(n+1);
            Answer=GC.AllocateUninitializedArray<ulong>(small?2048:2*n+4);
            Active[0]=(uint)int.MaxValue;
        }

        public void Reserve(int incoming)
        {
            // At most one height change per fresh endpoint and one at
            // each still-active right endpoint, including equal positions.
            int need=2*incoming+(Front==0 ? Size : Size-Front+1)+4;
            if(Answer.Length<need)
                Answer=GC.AllocateUninitializedArray<ulong>((int)BitOperations.RoundUpToPowerOf2((uint)need));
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
                int k=1;
                while(k<n && a[k-1].R<a[k].L)++k;
                if(k==n)
                {
                    if(s==1)Add(ref outp,count++)=Key((int)Add(ref st,1),0);
                    for(int i=0;i<n-1;i++)
                    {
                        Add(ref outp,count++)=Key(a[i].L,a[i].H);
                        Add(ref outp,count++)=Key(a[i].R,0);
                    }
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
    static void Print(Sweep tail)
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

        if(grid!=null){PrintGrid(dst,ref t);return;}
        PrintOrdinary(tail,dst,ref t);
    }
    [MethodImpl(Fast|MethodImplOptions.NoInlining)]
    static void PrintOrdinary(Sweep tail,byte[] dst,ref uint t)
    {
        ref byte b=ref dst[0];
        int n=tail==null?0:tail.Count;
        int k=2*directSize-touching;
        if(tail!=null&&k!=0)--k;
        int op=Number(ref b,0,(uint)(n+k),10,ref t);
        if(k!=0)
        {
            if(tail==null&&touching==0)
            {
                PrintStraight(dst,ref t,op);
                return;
            }
            op=PrintTouch(dst,ref t,op,tail==null);
        }
        if(tail!=null)op=PrintSuffix(dst,ref t,op,tail.Answer,n);
        output.Write(dst,0,op);
    }

    [MethodImpl(Fast)]
    static int PrintSuffix(byte[] dst,ref uint t,int op,ulong[] ans,int n)
    {
        ref byte b=ref dst[0];

        int chunk=pages==null?n:Page*2;
        ref ulong events=ref ans[0];
        if(pages!=null)events=ref As<Roof,ulong>(ref pages.Data[0]);
        for(int read=0;read<n;read+=chunk)
        {
            int start=pages==null?0:pages.Offset[read/(Page*2)]*2;
            int end=start+Math.Min(n-read,chunk);
            for(int i=start;i<end;i++)
            {
                if(op+32>Buffer){output.Write(dst,0,op);op=0;}
                ulong z=Add(ref events,i);uint h=(uint)z;
                op=Number(ref b,op,(uint)(z>>32),32,ref t);
                if(h==0){WriteUnaligned(ref Add(ref b,op),(ushort)0x0a30);op+=2;}
                else op=Number(ref b,op,h,10,ref t);
            }
        }
        return op;
    }

    [MethodImpl(Fast)]
    static void PrintStraight(byte[] dst,ref uint t,int op)
    {
        ref byte b=ref dst[0];
        var data=directData;
        ref Roof v=ref data[0];
        for(int j=0;j<(directPos==null?1:limitPrefix);j++)
        {
            int e=directPos==null?directSize:directPos[j];
            while(e>0)
            {
                int start=directBack==null?0:(e-1)&-Page;
                for(int i=start;i<e;)
                {
                    int stop=Math.Min(e,i+(Buffer-op)/35);
                    for(;i<stop;i++)
                    {
                        Roof z=Add(ref v,i);
                        op=Number(ref b,op,(uint)z.L,32,ref t);
                        op=Number(ref b,op,(uint)z.H,10,ref t);
                        op=Number(ref b,op,(uint)z.R,32,ref t);
                        WriteUnaligned(ref Add(ref b,op),(ushort)0x0a30);op+=2;
                    }
                    if(op>Buffer-35){output.Write(dst,0,op);op=0;}
                }
                e=directBack==null?0:directBack[start/Page];
            }
        }
        output.Write(dst,0,op);
    }

    [MethodImpl(Fast)]
    static int PrintTouch(byte[] dst,ref uint t,int op,bool end)
    {
        ref byte b=ref dst[0];
        int r=-1,h=0;
        var data=directData;
        ref Roof v=ref data[0];
        for(int j=0;j<(directPos==null?1:limitPrefix);j++)
        {
            int e=directPos==null?directSize:directPos[j];
            while(e>0)
            {
                int start=directBack==null?0:(e-1)&-Page;
                for(int i=start;i<e;)
                {
                    int stop=Math.Min(e,i+(Buffer-op)/35);
                    for(;i<stop;i++)
                    {
                        Roof z=Add(ref v,i);
                        if(z.L!=r&&r>=0)
                        {
                            op=Number(ref b,op,(uint)r,32,ref t);
                            WriteUnaligned(ref Add(ref b,op),(ushort)0x0a30);op+=2;
                        }
                        if(z.L!=r||z.H!=h)
                        {
                            op=Number(ref b,op,(uint)z.L,32,ref t);
                            op=Number(ref b,op,(uint)z.H,10,ref t);
                        }
                        r=z.R;h=z.H;
                    }
                    if(op>Buffer-35){output.Write(dst,0,op);op=0;}
                }
                e=directBack==null?0:directBack[start/Page];
            }
        }
        if(end)
        {
            op=Number(ref b,op,(uint)r,32,ref t);
            WriteUnaligned(ref Add(ref b,op),(ushort)0x0a30);op+=2;
        }
        return op;
    }


    [MethodImpl(Fast|MethodImplOptions.NoInlining)]
    static int Joined(ref byte b,int op,uint x,uint y,uint h,ref uint t)
    {
        op=Number(ref b,op,x,32,ref t);
        op=Number(ref b,op,h,10,ref t);
        return Number(ref b,op,y,32,ref t);
    }
    [MethodImpl(MethodImplOptions.NoInlining|Fast)]
    static int CornerNumber(ref byte b,int i,uint x,uint sep,ref uint t)
    {
        return Number(ref b,i,x,sep,ref t);
    }

    // For narrow slots reuse one decimal prefix across the entire run
    // within each multiple of 1000. The boundary slot is always checked
    // separately when its right edge could cross into the next group.
    [MethodImpl(Fast|MethodImplOptions.NoInlining)]
    static int PrintDenseGrid(int i,int stop,int x,int step,int h,
        ref ulong a,ref byte b,ref uint t,int op,int len,Vector128<byte> text)
    {
        while(i<stop)
        {
            if(x>=1000)
            {
                uint g=(uint)x/1000,high=g/1000,lo=(uint)x-1000*g;
                int next=Math.Min(stop,i+((1000-(int)lo)/step));
                ulong head=Add(ref t,(int)high)|((ulong)Add(ref t,(int)(g-high*1000))<<24);
                int trim=BitOperations.TrailingZeroCount(head^0x303030303030UL)>>3;
                head>>=8*trim;
                int width=6-trim;
                for(;i<next;i++,x+=step,lo+=(uint)step)
                {
                    ulong z=Add(ref a,i);
                    if((int)z<=h)continue;
                    WriteUnaligned(ref Add(ref b,op),head);op+=width;
                    WriteUnaligned(ref Add(ref b,op),Add(ref t,(int)lo)|0x20000000);
                    op+=4;
                    op=Number(ref b,op,(uint)z,10,ref t);
                    WriteUnaligned(ref Add(ref b,op),head);op+=width;
                    WriteUnaligned(ref Add(ref b,op),Add(ref t,(int)lo+(ushort)(z>>32))|0x20000000);
                    op+=4;
                    text.StoreUnsafe(ref Add(ref b,op));op+=len;
                }
                if(i==stop)break;
                if(lo==1000)continue;
            }
            ulong tail=Add(ref a,i);
            if((int)tail>h)
            {
                op=Joined(ref b,op,(uint)x,(uint)x+(ushort)(tail>>32),(uint)tail,ref t);
                text.StoreUnsafe(ref Add(ref b,op));op+=len;
            }
            i++;x+=step;
        }
        return op;
    }

    [MethodImpl(Fast)]
    static void PrintGrid(byte[] dst,ref uint t)
    {
        ref byte b=ref dst[0];
        ref ulong a=ref grid[0];
        int n=gridCount-(edges==0?0:Hidden());
        int op=CornerNumber(ref b,0,(uint)(n*2+edges),10,ref t);
        int i=0,x=gridBase,step=gridStep;
        for(int j=0;j<=edges;j++)
        {
            int h=j==0?0:(int)overlay[j-1];
            int end=j==edges?(grid.Length-GridPage):Slot((int)(overlay[j]>>32));
            // The same background text can be reused for all visible right
            // corners between consecutive edges, including zero.
            int len=CornerNumber(ref b,Buffer+32,(uint)h,10,ref t)-Buffer-32;
            var text=Vector128.LoadUnsafe(ref Add(ref b,Buffer+32));
            while(i<end)
            {
                int stop=Math.Min(end,i+(Buffer-op)/44);
                if(step<=64)
                {
                    op=PrintDenseGrid(i,stop,x,step,h,ref a,ref b,ref t,op,len,text);
                    x+=(stop-i)*step;i=stop;
                }
                else for(;i<stop;i++,x+=step)
                {
                    ulong z=Add(ref a,i);
                    if((int)z<=h)continue;
                    // A nine-digit L and a right endpoint in the same
                    // group of 1000 share their first six output bytes.
                    uint hi=(uint)x/1000, xHi=(uint)x/1000000, lo=(uint)x-hi*1000;
                    uint y=lo+(ushort)(z>>32);
                    if(x>=100000000 && y<1000)
                    {
                        ulong head=Add(ref t,(int)xHi)|((ulong)Add(ref t,(int)(hi-xHi*1000))<<24);
                        WriteUnaligned(ref Add(ref b,op),head);
                        WriteUnaligned(ref Add(ref b,op+6),Add(ref t,(int)lo)|0x20000000);
                        op+=10;
                        op=Number(ref b,op,(uint)z,10,ref t);
                        WriteUnaligned(ref Add(ref b,op),head);
                        WriteUnaligned(ref Add(ref b,op+6),Add(ref t,(int)y)|0x20000000);
                        op+=10;
                    }
                    else op=Joined(ref b,op,(uint)x,(uint)x+(ushort)(z>>32),(uint)z,ref t);
                    text.StoreUnsafe(ref Add(ref b,op));op+=len;
                }
                if(op>Buffer-44){output.Write(dst,0,op);op=0;}
            }
            if(j==edges)break;
            if(op>Buffer-44){output.Write(dst,0,op);op=0;}
            op=CornerNumber(ref b,op,(uint)(overlay[j]>>32),32,ref t);
            op=CornerNumber(ref b,op,(uint)overlay[j],10,ref t);
        }
        output.Write(dst,0,op);
    }

    public static void Main()
    {
        input=new FileStream(new Microsoft.Win32.SafeHandles.SafeFileHandle(IntPtr.Zero,false),FileAccess.Read,1,false);
        output=new FileStream(new Microsoft.Win32.SafeHandles.SafeFileHandle((IntPtr)1,false),FileAccess.Write,1,false);
        touching=previousH=directSize=0;pages=null;grid=null;
        var result=Load();
        Print(result);
    }
}
