// CodeRun Snow #4 – Festival. Exact directed reachability by SCCs,
// interval certificates, shallow neighborhoods, hub labels and tiled bitsets.
// C#/.NET 8, fully managed and portable, no unsafe option or external solver.
using System;
using System.IO;
using System.Buffers.Binary;
using System.Runtime.CompilerServices;
using System.Numerics;

// Keep the runtime JIT free to optimize this assembly even with csc defaults.
[assembly: System.Diagnostics.Debuggable(System.Diagnostics.DebuggableAttribute.DebuggingModes.IgnoreSymbolStoreSequencePoints)]
static class Program
{
    const MethodImplOptions Fast = MethodImplOptions.AggressiveOptimization;
    const MethodImplOptions Inline = MethodImplOptions.AggressiveInlining;

    // Identifiers are at most 24 nonzero ASCII bytes. Zero padding is
    // unambiguous. Probing always compares the full key, not just a hash.
    // The short table packs a 17-bit nonzero index below <=6 ASCII
    // characters: the high bit of the last character is always clear.
    struct Key { public ulong A, B, C; public int id; }
    sealed class Dict
    {
        public readonly ulong[] slots;
        public Key[] keys;
        public readonly int mask, shift;
        public int count;

        public Dict(int n)
        {
            slots = new ulong[BitOperations.RoundUpToPowerOf2(2u*(uint)n)];
            mask = slots.Length-1;
            shift = 64-BitOperations.Log2((uint)slots.Length);
        }
    }

    sealed class In
    {
        const int Capacity = 1 << 19;
        readonly byte[] data = new byte[Capacity+32];
        int pos, end;
        readonly Stream input=Console.OpenStandardInput();

        [MethodImpl(MethodImplOptions.NoInlining)]
        int Refill()
        {
            int p = pos;
            for (;;)
            {
                while (p < end && data[p] <= 32) ++p;
                if (p+32 <= end) return p;
                int left = Math.Max(0,end-p);
                if (left != 0) Buffer.BlockCopy(data,p,data,0,left);
                p = 0;
                end = left;
                while (end < Capacity)
                {
                    int n = input.Read(data,end,Capacity-end);
                    if (n <= 0)
                    {
                        Array.Clear(data,end,32);
                        while (p < end && data[p] <= 32) ++p;
                        return p;
                    }
                    end += (int)n;
                }
            }
        }

        [MethodImpl(Inline)]
        public int Number()
        {
            int p = pos, a = 0;
            byte[] d = data;
            if (p+32 > end || d[p] <= 32) p = Refill();
            do { a = a*10+d[p++]-48; } while (d[p] > 32);
            pos = p+1;
            return a;
        }

        [MethodImpl(Fast)]
        public int Name(Dict map, bool insert)
        {
            int p = pos;
            byte[] d = data;
            if (p+32 > end || d[p] <= 32) p = Refill();
            ulong a = BinaryPrimitives.ReadUInt64LittleEndian(d.AsSpan(p,8));
            ulong boundary = (a-0x2121212121212121UL)&0x8080808080808080UL;
            if ((boundary & 0x00ffffffffffffffUL) == 0) return Extended(map,insert,p);
            int shift = BitOperations.TrailingZeroCount(boundary) & ~7;
            pos = p+1+(shift>>3);
            a &= (1UL<<shift)-1;
            int slot = (int)((a*0x9E3779B97F4A7C15UL)>>map.shift);
            ulong tag = a << 17;
            for (;;)
            {
                ref ulong s = ref map.slots[slot];
                ulong x = s;
                if ((x & ~131071UL) == tag) return ((int)x & 131071)-1;
                if (x == 0)
                {
                    if (!insert) return -1;
                    int id = ++map.count;
                    s = tag | (uint)id;
                    return id-1;
                }
                slot = (slot+1)&map.mask;
            }
        }


        [MethodImpl(Fast)]
        public void ReadMany(Dict map,int[] items,int start,int stop)
        {
            int p=pos, len=end-32;
            ulong[] slots=map.slots;
            int mask=map.mask, bits=map.shift;
            byte[] d=data;
            for (int i=start; i<stop; ++i)
            {
                if (p>len || d[p] <= 32)
                {
                    pos=p; p=Refill(); len=end-32;
                }
                ulong a = BinaryPrimitives.ReadUInt64LittleEndian(d.AsSpan(p,8));
                ulong boundary=(a-0x2121212121212121UL)&0x0080808080808080UL;
                if (boundary==0)
                {
                    items[i]=Extended(map,true,p); p=pos; continue;
                }
                int shift=BitOperations.TrailingZeroCount(boundary)&~7;
                p+=1+(shift>>3);
                a &= (1UL<<shift)-1;
                int slot=(int)((a*0x9E3779B97F4A7C15UL)>>bits);
                ulong tag = a << 17;
                ulong x=slots[slot];
                while ((x & ~131071UL)!=tag)
                {
                    if (x==0)
                    {
                        x=slots[slot]=tag | (uint)++map.count;
                        break;
                    }
                    slot=(slot+1)&mask;
                    x=slots[slot];
                }
                items[i]=((int)x&131071)-1;
            }
            pos=p;
        }
        [MethodImpl(Fast)]
        int Extended(Dict map, bool insert, int p)
        {
            byte[] d = data;
            ulong a=BinaryPrimitives.ReadUInt64LittleEndian(d.AsSpan(p,8));
            ulong b=0,c=0;
            int len;
            if ((a>>56)<=32)
            {
                a &= 0x00ffffffffffffffUL;
                len=7;
            }
            else
            {
                b=BinaryPrimitives.ReadUInt64LittleEndian(d.AsSpan(p+8,8));
                ulong m=(b-0x2121212121212121UL)&0x8080808080808080UL;
                if (m!=0)
                {
                    int sh=BitOperations.TrailingZeroCount(m)&~7;
                    b&=(1UL<<sh)-1; len=8+(sh>>3);
                }
                else
                {
                    c=BinaryPrimitives.ReadUInt64LittleEndian(d.AsSpan(p+16,8));
                    m=(c-0x2121212121212121UL)&0x8080808080808080UL;
                    int sh=BitOperations.TrailingZeroCount(m)&~7;
                    if (sh<64) c&=(1UL<<sh)-1;
                    len=16+(sh>>3);
                }
            }
            pos = p+len+1;
            Key[] keys = map.keys;
            if (keys==null)
            {
                if (!insert) return -1;
                keys=map.keys=new Key[map.mask+1];
            }
            ulong h = (a ^ (b*0xD6E8FEB86659FD93UL) ^ (c*0x9E3779B97F4A7C15UL));
            int slot = (int)(((h ^ (h>>23))*0x9E3779B97F4A7C15UL)>>map.shift);
            for (;;)
            {
                ref Key key = ref keys[slot];
                if (key.id==0)
                {
                    if (!insert) return -1;
                    key.A=a; key.B=b; key.C=c;
                    return (key.id=++map.count)-1;
                }
                if (key.A==a && key.B==b && key.C==c) return key.id-1;
                slot = (slot+1)&map.mask;
            }
        }
    }

    struct SpanInfo { public int a,b,g,h; }
    struct Frame { public int u, p, low, lo; }
    sealed class Problem
    {
        public int n,m,q,e,p;
        bool ordered = true;
        public SpanInfo[] range;
        public int[] edges, site, src, dst;
        public byte[] ans;

        [MethodImpl(Fast)]
        public void Parse()
        {
            var input = new In();
            n = input.Number(); m = input.Number(); q = input.Number();
            var pass = new Dict(n);
            var venue = new Dict(m);
            range = new SpanInfo[n];
            edges = GC.AllocateUninitializedArray<int>(3200000);
            site = GC.AllocateUninitializedArray<int>(200000);
            src = new int[q]; dst = new int[q]; ans = new byte[q];
            for (int i = 0; i < m; ++i) input.Name(venue,true);
            int ec = 0, gc = 0;
            int[] adj = edges, grant = site;
            for (int row = 0; row < n; ++row)
            {
                int u = input.Name(pass,true), k = input.Number();
                ref SpanInfo r = ref range[u];
                r.a = ec; r.g = gc;
                input.ReadMany(pass,adj,ec,ec+k); ec+=k;
                r.b = ec;
                ordered &= u+1==pass.count;
                k = input.Number();
                while (k-- > 0) grant[gc++] = input.Name(venue,false);
                r.h = gc;
            }
            e = ec; p = gc;
            for (int i=0; i<q; ++i)
            {
                int u=input.Name(pass,false), v=input.Name(venue,false);
                src[i] = u; dst[i] = v;
                if ((u|v)<0) ans[i]=2;
            }
        }

        public void Output()
        {
            byte[] a = new byte[ans.Length*6+8];
            int p = 0;
            foreach (int kind in ans)
            {
                if (kind == 0)
                {
                    BinaryPrimitives.WriteUInt32LittleEndian(a.AsSpan(p,4),0x000a4f4eu);
                    p += 3;
                }
                else if (kind == 1)
                {
                    BinaryPrimitives.WriteUInt32LittleEndian(a.AsSpan(p,4),0x0a534559u);
                    p += 4;
                }
                else
                {
                    BinaryPrimitives.WriteUInt64LittleEndian(a.AsSpan(p,8),0x0a524f525245UL);
                    p += 6;
                }
            }
            Console.OpenStandardOutput().Write(a,0,p);
        }

        int cc;
        int[] id, head, next, low, begin, to, gp, gt;
        int[] qs, qn;
        int[] grantHead, grantNext, grantComp, pending;
        int left;
        int[] depth;

        // Tarjan without recursion. Vertices in the same component all
        // reach one another. Every component emitted after entry into an
        // active DFS subtree and before its root is also reachable by it.
        [MethodImpl(Fast)]
        void Components()
        {
            id = new int[n]; head = new int[n]; next = new int[n]; low = new int[n];
            int[] edge = edges;
            SpanInfo[] ranges = range;
            if (ordered)
            {
                for (int i=0; i<n; ++i)
                {
                    head[i] = low[i] = id[i] = i;
                    next[i] = -1;
                }
                cc = n;
                return;
            }

            var dfs = new Frame[n];
            int[] active = new int[n], num = new int[n];
            int top=0, dp=0, tick = 0, count=0;
            for (int root=0; root<n; ++root)
            {
                if (num[root] != 0) continue;
                int u = root, k = ranges[u].a, a = ++tick, lo = count;
                num[u]=a; active[top++] = u;
                for (;;)
                {
                    int end = ranges[u].b;
                    while (k < end)
                    {
                        int v=edge[k++], w=num[v];
                        if (w == 0)
                        {
                            dfs[dp++] = new Frame{u=u, p=k, low=a, lo=lo};
                            u=v; k=ranges[u].a; end=ranges[u].b;
                            num[u]=a=++tick; lo=count;
                            active[top++]=u;
                        }
                        else if (w < a) a=w;
                    }
                    if (a == num[u])
                    {
                        int h = -1, v;
                        do {
                            v=active[--top]; num[v]=int.MaxValue;
                            id[v]=count; next[v]=h; h=v;
                        } while(v != u);
                        head[count] = h; low[count++] = lo;
                    }
                    if (dp==0) break;
                    Frame old = dfs[--dp];
                    u = old.u; k = old.p; lo = old.lo; a=Math.Min(a,old.low);
                }
            }
            cc = count;
        }

        // In order of first occurrence, a row ending at the last known
        // pass ID cannot reference a later ID. If this holds for every row,
        // the input is already a sink-first CSR (ignoring self references).
        [MethodImpl(Fast)]
        void Condense()
        {
            begin = new int[cc+1]; gp = new int[cc+1];
            if (ordered)
            {
                to=edges; gt=site;
                for (int c=0; c<cc; ++c)
                {
                    SpanInfo r=range[c];
                    begin[c]=r.a; gp[c]=r.g;
                    if (c!=0 && r.a<r.b && (edges[r.a]==c-1 || edges[r.b-1]==c-1)) low[c]=low[c-1];
                }
                begin[cc]=e; gp[cc]=p;
                return;
            }
            to = GC.AllocateUninitializedArray<int>(e);
            gt = GC.AllocateUninitializedArray<int>(p);
            int[] mark=new int[cc];
            int ne=0, ng=0;
            for (int c=0; c<cc; ++c)
            {
                int lo = low[c];
                begin[c] = ne; gp[c]=ng;
                for (int u = head[c]; u >= 0; u=next[u])
                {
                    SpanInfo r = range[u];
                    for (int j=r.g; j<r.h; ++j) gt[ng++]=site[j];
                    if (r.b-r.a<256)
                    {
                        for(int j=r.a;j<r.b;++j)
                        {
                            int v=id[edges[j]];
                            if (v==c) continue;
                            if (v+1==lo) lo=low[v];
                            to[ne++]=v;
                        }
                    }
                    else
                    {
                        for(int j=r.a;j<r.b;++j)
                        {
                            int v=id[edges[j]];
                            if (v==c || mark[v]==c+1) continue;
                            mark[v]=c+1;
                            if (v+1==lo) lo=low[v];
                            to[ne++]=v;
                        }
                    }
                }
                low[c]=lo;
            }
            begin[cc]=ne; gp[cc]=ng;
        }

        [MethodImpl(Fast)]
        void Filter()
        {
            // Sink-first processing: "last" ignores grants in components
            // that cannot yet be reached. Inside the DFS interval a grant
            // is conclusive; outside it we defer to an exact path search.
            int[] last = new int[m];
            qs=new int[cc]; qn=new int[q]; pending=new int[q]; left=0;
            grantHead=new int[m]; grantComp=new int[gp[cc]]; grantNext=new int[gp[cc]];
            for (int i=0; i<q; ++i)
            {
                if (ans[i]==2) continue;
                int c=src[i]=id[src[i]];
                qn[i]=qs[c]; qs[c]=i+1;
            }
            for (int c=0; c<cc; ++c)
            {
                int key=c+1;
                for (int j=gp[c]; j<gp[c+1]; ++j)
                {
                    int v=gt[j];
                    last[v]=key;
                    grantNext[j] = grantHead[v];
                    grantHead[v]=j+1; grantComp[j]=c;
                }
                int lo=low[c], end=begin[c+1];
                for (int i=qs[c]-1; i>=0; i=qn[i]-1)
                {
                    int v=dst[i];
                    if (last[v]>lo) ans[i]=1;
                    else if (last[v]!=0 && begin[c]!=end) pending[left++]=i;
                }
            }
        }

        // If a reachable target is within the first two hops its presence
        // is known exactly. For depths 3 and 4, test the intersection with
        // a reverse one- or two-hop neighborhood. Bound both scans and
        // defer expensive questions to the full Boolean product.
        [MethodImpl(Fast)]
        void Shallow(int[] indeg)
        {
            int[] transpose=new int[begin[cc]], rev=new int[cc+1];
            for (int c=0;c<cc;++c) rev[c+1]=rev[c]+indeg[c];
            Array.Copy(rev,indeg,cc);
            for (int c=0;c<cc;++c)
                for(int j=begin[c];j<begin[c+1];++j) transpose[indeg[to[j]]++]=c;
            int[] mark=new int[cc];
            int wr=0, prev=-1;
            bool prepared=false;
            int split=0;
            for (int k=0;k<left;++k)
            {
                int i=pending[k], c=src[i], v=dst[i], key=c+1;
                if (depth[c]>4){pending[wr++]=i;continue;}
                if (prev!=c)
                {
                    prev=c; prepared=true;
                    // In a wide three-step DAG, many paths to a question
                    // share a suffix. Probe a few branches first, then
                    // complete the whole frontier before returning a NO.
                    split=depth[c]==3 && begin[c+1]-begin[c]>=16 ? begin[c]+8 : begin[c+1];
                    int budget=6000;
                    for (int j=begin[c];j<begin[c+1];++j)
                    {
                        int w=to[j];
                        mark[w]=key;
                        if (depth[c]==2) { if (--budget<0){prepared=false;break;} continue; }
                        budget-=1+begin[w+1]-begin[w];
                        if (budget<0){prepared=false;break;}
                        if (j<split)
                            for (int a=begin[w];a<begin[w+1];++a) mark[to[a]]=key;
                    }
                }
                if (!prepared){pending[wr++]=i;continue;}
                int lim=1024,level=depth[c]==2 ? 1 : depth[c]-2;
                for (int t=grantHead[v]-1;t>=0;t=grantNext[t]-1)
                {
                    int g=grantComp[t];
                    if (--lim<0) break;
                    if (g>c) continue;
                    if (mark[g]==key){ans[i]=1;break;}
                    if (depth[g]>=level) continue;
                    for (int a=rev[g];a<rev[g+1];++a)
                    {
                        int w=transpose[a];
                        if (--lim<0 || w>c) break;
                        if (mark[w]==key){ans[i]=1;break;}
                        if (level<=1 || depth[w]>=level) continue;
                        for (int j=rev[w];j<rev[w+1];++j)
                        {
                            int z=transpose[j];
                            if (--lim<0 || z>c) break;
                            if (mark[z]==key){ans[i]=1;break;}
                        }
                        if (ans[i]!=0 || lim<0) break;
                    }
                    if (ans[i]!=0 || lim<0) break;
                }
                if (lim<0) pending[wr++]=i;
                else if (ans[i]==0 && split<begin[c+1])
                {
                    for (;split<begin[c+1];++split)
                    {
                        int w=to[split];
                        for(int a=begin[w];a<begin[w+1];++a) mark[to[a]]=key;
                    }
                    --k; // retry this question with the complete frontier
                }
            }
            left=wr;
        }

        [MethodImpl(Fast)]
        void Simple(int[] depth)
        {
            int[] mark = new int[cc];
            int prev=-1, wr=0;
            for(int k=0;k<left;++k)
            {
                int i=pending[k], c=src[i], v=dst[i];
                if (depth[c]!=1){pending[wr++]=i;continue;}
                if (c!=prev)
                {
                    for (int j=begin[c];j<begin[c+1];++j) mark[to[j]]=c+1;
                    prev=c;
                }
                int budget=96;
                for (int j=grantHead[v]-1;j>=0;j=grantNext[j]-1)
                {
                    if (--budget<0){pending[wr++]=i;break;}
                    if (mark[grantComp[j]]==c+1){ans[i]=1;break;}
                }
            }
            left=wr;
        }

        // down[u] names pivots reachable from u, up[u] pivots reaching u.
        // A common pivot certifies a path. Conversely, u reaching v implies
        // up[u] is a subset of up[v], and down[v] a subset of down[u].
        [MethodImpl(Fast)]
        void Hubs()
        {
            var down=new ulong[cc]; var up=new ulong[cc];
            var indeg=new int[cc];
            depth = new int[cc];
            for (int j=0; j<begin[cc]; ++j) ++indeg[to[j]];
            // Shallow DAGs benefit from a common middle cut: all paths
            // of length four in a four-deep DAG have a depth-two pivot.
            int maxDepth=0, middle=0;
            for (int c=0;c<cc;++c)
            {
                int level=0;
                for (int j=begin[c];j<begin[c+1];++j)
                {
                    int t=to[j];
                    if (t!=c) level=Math.Max(level,depth[t]+1);
                }
                depth[c]=level;
                if(level==2) ++middle;
                if(level>maxDepth) maxDepth=level;
            }
            if (maxDepth==4 && middle>=64)
            {
                int[] best=new int[64];
                long[] score=new long[64];
                int tick=0;
                for (int c=0;c<cc;++c)
                {
                    if(depth[c]!=2) continue;
                    int col=(tick++*64)/middle;
                    long w=(long)indeg[c]*(begin[c+1]-begin[c])+1;
                    if(w>score[col]) {score[col]=w;best[col]=c;}
                }
                for(int b=0;b<64;++b) up[best[b]]=down[best[b]]=1UL<<b;
            }
            else for (int b=0;b<64;++b)
            {
                int l=cc*b/64, h=cc*(b+1)/64;
                long best=-1; int arg=l;
                for (int c=l; c<h; ++c)
                {
                    long score=(long)indeg[c]*(begin[c+1]-begin[c]);
                    if (score>best){best=score;arg=c;}
                }
                up[arg]=down[arg]=1UL<<b;
            }
            for (int c=0;c<cc;++c)
            {
                ulong value=down[c];
                for (int j=begin[c];j<begin[c+1];++j) {
                    int v=to[j]; value |= down[v];
                }
                down[c]=value;
            }
            for (int c=cc-1;c>=0;--c)
            {
                ulong value=up[c];
                if (value==0) continue;
                for (int j=begin[c];j<begin[c+1];++j) up[to[j]] |= value;
            }
            var marked=new ulong[m]; var required=new ulong[m];
            Array.Fill(required,ulong.MaxValue);
            for (int c=0;c<cc;++c)
            {
                ulong x=up[c],y=down[c];
                for (int j=gp[c];j<gp[c+1];++j)
                {
                    int v=gt[j];
                    marked[v] |= x; required[v] &= y;
                }
            }
            int wr=0;
            for (int k=0;k<left;++k)
            {
                int i=pending[k], c=src[i], v=dst[i];
                ulong d=down[c], msk=marked[v];
                if ((d&msk)!=0) ans[i]=1;
                else if (((up[c]&~msk)|(required[v]&~d))==0) pending[wr++]=i;
            }
            left=wr;
            if (left==0) return;
            int one=0, shallow=0; wr=0;
            for (int k=0;k<left;++k)
            {
                int i=pending[k], c=src[i], v=dst[i];
                int limit=32;
                for (int j=grantHead[v]-1;j>=0;j=grantNext[j]-1)
                {
                    int t=grantComp[j];
                    if (--limit>=0 && (t>=c || depth[t]>=depth[c] || (up[c]&~up[t])!=0 || (down[t]&~down[c])!=0)) continue;
                    pending[wr++]=i;
                    if (depth[c]==1) ++one;
                    else if (depth[c]<=4) ++shallow;
                    break;
                }
            }
            left=wr;
            if (one>0) Simple(depth);
            if (shallow>cc/4 && begin[cc]>=cc*8) Shallow(indeg);
        }
        // pending is grouped by source. A source contributes one bit to
        // each granting vertex it reaches; OR those bits per venue.
        [MethodImpl(Fast)]
        void Reverse(int[] ask, int size)
        {
            var reach=new ulong[cc]; var access=new ulong[m];
            for (int first=0; first<size;)
            {
                if (first!=0) { Array.Clear(reach); Array.Clear(access); }
                int bit=-1, prev=-1, end=first;
                for (;end<size;++end)
                {
                    int c=src[ask[end]];
                    if (c==prev) continue;
                    if (++bit==64) break;
                    reach[c]=1UL<<bit; prev=c;
                }
                for (int c=prev; c>=0; --c)
                {
                    ulong x=reach[c]; if (x==0) continue;
                    for (int j=begin[c];j<begin[c+1];++j) reach[to[j]]|=x;
                    for (int j=gp[c];j<gp[c+1];++j) access[gt[j]]|=x;
                }
                bit=-1; prev=-1;
                for (int k=first;k<end;++k)
                {
                    int i=ask[k],c=src[i];
                    if (c!=prev){++bit;prev=c;}
                    ans[i]=(byte)((access[dst[i]]>>bit)&1);
                }
                first=end;
            }
        }

        // If at most 64 distinct venues remain, one word is exact.
        [MethodImpl(Fast)]
        bool Forward64()
        {
            var labels=new ulong[m];
            int sites=0;
            for (int k=0;k<left;++k)
            {
                int v=dst[pending[k]];
                if (labels[v]!=0) continue;
                if (sites==64) return false;
                labels[v]=1UL<<(sites++);
            }
            ulong[] reach=new ulong[cc];
            for(int c=0;c<cc;++c)
            {
                ulong x=0;
                for(int j=gp[c];j<gp[c+1];++j) x|=labels[gt[j]];
                for(int j=begin[c];j<begin[c+1];++j) x|=reach[to[j]];
                reach[c]=x;
            }
            for(int k=0;k<left;++k)
            {
                int i=pending[k];
                if((reach[src[i]]&labels[dst[i]])!=0) ans[i]=1;
            }
            left=0;
            return true;
        }

        // A sparse bipartite query graph can be much cheaper to cover
        // from both sides: take popular sources out only when this saves
        // many complete venue tiles. No answer depends on this heuristic.
        [MethodImpl(Fast)]
        void Cover()
        {
            int all=0,heavy=0;
            int threshold=Math.Max(16,left>>7);
            for (int k=0;k<left;)
            {
                int first=k,c=src[pending[k++]];
                while(k<left && src[pending[k]]==c) ++k;
                ++all;
                if(k-first>=threshold) ++heavy;
            }
            if (all<=64)
            {
                Reverse(pending,left); left=0; return;
            }
            if (Forward64() || (heavy==0 && all>512)) return;
            int[] flags=new int[m];
            int full=0, rest=0;
            for (int k=0;k<left;)
            {
                int first=k,c=src[pending[k++]];
                while(k<left && src[pending[k]]==c) ++k;
                int flag=k-first>=threshold ? 1:2;
                for(int j=first;j<k;++j)
                {
                    int v=dst[pending[j]], f=flags[v];
                    if (f==0) ++full;
                    if (flag==2 && (f&2)==0) ++rest;
                    flags[v]=f|flag;
                }
            }
            if (all<=512 && full>=((all+63)>>6)*768)
            {
                Reverse(pending,left); left=0; return;
            }
            if (heavy==0 || full-rest<((heavy+63)>>6)*1024) return;
            int[] big=new int[left];
            int b=0,r=0;
            for (int k=0;k<left;)
            {
                int first=k,c=src[pending[k++]];
                while(k<left && src[pending[k]]==c) ++k;
                if(k-first>=threshold)
                    for(int j=first;j<k;++j) big[b++]=pending[j];
                else
                    for(int j=first;j<k;++j) pending[r++]=pending[j];
            }
            Reverse(big,b);
            left=r;
            if (r>0 && rest<=64) Forward64();
        }

        [MethodImpl(Fast)]
        void Blocks()
        {
            // Sparse labels can finish a question early, but only exact
            // witnesses or impossibility proofs do so. Every remaining
            // answer is a bit in the transitive union of the grant rows.
            Cover();
            if (left==0) return;

            // Give venues with nearby first granting components nearby IDs.
            var group=new int[m]; var qHead=new int[m]; var order=new int[m];
            for (int k=0; k<left; ++k)
            {
                int i=pending[k], v=dst[i];
                qn[i]=qHead[v]; qHead[v]=i+1;
            }
            int sites=0;
            for (int j=0; j<gp[cc]; ++j)
            {
                int v=gt[j];
                if (qHead[v]!=0 && group[v]==0)
                {
                    order[sites]=v; group[v]=++sites;
                }
            }

            // One bit per tile (32000 venues => <=32 tiles). A row needs
            // processing only on a path from a query to a granting vertex.
            var live=new uint[cc]; var wanted=new uint[cc];
            for (int k=0;k<left;++k)
            {
                int i=pending[k];
                wanted[src[i]] |= 1u<<((group[dst[i]]-1)>>10);
            }
            for (int c=0;c<cc;++c)
            {
                uint x=0;
                for (int j=gp[c];j<gp[c+1];++j)
                {
                    int b=group[gt[j]];
                    if (b!=0) x|=1u<<((b-1)>>10);
                }
                for (int j=begin[c];j<begin[c+1];++j) x|=live[to[j]];
                live[c]=x;
            }
            for (int c=cc-1;c>=0;--c)
            {
                uint x=live[c]&=wanted[c];
                if (x==0) continue;
                for (int j=begin[c];j<begin[c+1];++j) wanted[to[j]] |= x;
            }
            int[] mapRow=new int[cc];
            ulong[] bits=new ulong[(cc+1)*16];
            for (int start=0; start<sites; start+=1024)
            {
                int stop=Math.Min(start+1024,sites);
                uint mask=1u<<(start>>10);
                // Row zero is a permanent zero vector. Pack just the active
                // rows so the hot union loop needs no per-edge branch.
                int slots=16;
                for(int c=0;c<cc;++c)
                {
                    if ((live[c]&mask)!=0){mapRow[c]=slots; slots+=16;}
                    else mapRow[c]=0;
                }
                Array.Clear(bits,0,slots);
                int first=cc,last=0;
                for (int k=start;k<stop;++k)
                {
                    int v=order[k],w=(k-start)>>6;
                    for (int j=grantHead[v]-1;j>=0;j=grantNext[j]-1)
                    {
                        int c=grantComp[j];
                        if ((live[c]&mask)!=0)
                        {
                            bits[mapRow[c]+w] |= 1UL<<k;
                            first=Math.Min(first,c);
                        }
                    }
                    for (int i=qHead[v]-1;i>=0;i=qn[i]-1) last=Math.Max(last,src[i]);
                }
                for (int c=first+1;c<=last;++c)
                {
                    int row=mapRow[c]; if (row==0) continue;
                    if (Vector<ulong>.Count==4)
                    {
                        var a=new Vector<ulong>(bits,row);
                        var b=new Vector<ulong>(bits,row+4);
                        var d=new Vector<ulong>(bits,row+8);
                        var e=new Vector<ulong>(bits,row+12);
                        for (int j=begin[c];j<begin[c+1];++j)
                        {
                            int x=mapRow[to[j]];
                            a |= new Vector<ulong>(bits,x);
                            b |= new Vector<ulong>(bits,x+4);
                            d |= new Vector<ulong>(bits,x+8);
                            e |= new Vector<ulong>(bits,x+12);
                        }
                        a.CopyTo(bits,row); b.CopyTo(bits,row+4);
                        d.CopyTo(bits,row+8); e.CopyTo(bits,row+12);
                    }
                    else
                    {
                        for (int j=begin[c];j<begin[c+1];++j)
                        {
                            int off=mapRow[to[j]];
                            for (int x=0; x<16; ++x) bits[row+x] |= bits[off+x];
                        }
                    }
                }
                for (int k=start;k<stop;++k)
                {
                    int v=order[k],w=(k-start)>>6;
                    for (int i=qHead[v]-1;i>=0;i=qn[i]-1)
                        ans[i]=(byte)((bits[mapRow[src[i]]+w]>>k)&1);
                }
            }
        }

        // The entire graph may contain just one layer of inclusions.
        // Querying such a graph only needs the original adjacency lists.
        [MethodImpl(Fast)]
        bool OneLayer()
        {
            for (int j=0; j<e; ++j)
            {
                ref SpanInfo s=ref range[edges[j]];
                if (s.a!=s.b) return false;
            }
            int[] cnt=new int[m];
            for (int j=0;j<p;++j) ++cnt[site[j]];
            long total=0;
            for (int i=0;i<q;++i) if(ans[i]==0) total+=cnt[dst[i]];
            if (total>12000000) return false;

            int[] sHead=new int[m], sNext=new int[p], from=new int[p];
            int[] qHead=new int[n], qNext=new int[q], mark=new int[n];
            for (int u=0;u<n;++u)
            {
                var r=range[u];
                for(int j=r.g;j<r.h;++j)
                {
                    int v=site[j]; from[j]=u;
                    sNext[j]=sHead[v]; sHead[v]=j+1;
                }
            }
            for (int i=0;i<q;++i) if(ans[i]==0)
            {
                qNext[i]=qHead[src[i]]; qHead[src[i]]=i+1;
            }
            for(int u=0;u<n;++u)
            {
                if(qHead[u]==0) continue;
                var r=range[u];
                mark[u]=u+1;
                for(int j=r.a;j<r.b;++j) mark[edges[j]]=u+1;
                for(int i=qHead[u]-1;i>=0;i=qNext[i]-1)
                    for(int j=sHead[dst[i]]-1;j>=0;j=sNext[j]-1)
                        if (mark[from[j]]==u+1) {ans[i]=1; break;}
            }
            return true;
        }

        public void Solve()
        {
            if (p==0 || OneLayer()) return;
            Components();
            if (cc==1)
            {
                bool[] granted=new bool[m];
                for(int j=0;j<p;++j) granted[site[j]]=true;
                for(int i=0;i<q;++i) if(ans[i]==0 && granted[dst[i]]) ans[i]=1;
                return;
            }
            Condense();
            Filter();
            if (left>0 && cc>=64 && begin[cc]>=cc)
            {
                Cover();
                if (left>0) Hubs();
            }
            if (left>0) Blocks();
        }
    }

    static void Main()
    {
        var problem = new Problem();
        problem.Parse(); problem.Solve(); problem.Output();
    }
}
