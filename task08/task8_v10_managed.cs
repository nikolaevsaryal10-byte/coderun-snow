// Snow Challenge #8 v10. Streamed XOR components, permanent Horn units,
// clipped deadline windows and exact batched SCC closure on merge endpoints.
using System;
using System.IO;
using System.Runtime.InteropServices;
using System.Buffers.Binary;
using System.Numerics;
using System.Runtime.CompilerServices;

[assembly: System.Diagnostics.Debuggable(System.Diagnostics.DebuggableAttribute.DebuggingModes.IgnoreSymbolStoreSequencePoints)]

static class Program
{
    const MethodImplOptions Hot = MethodImplOptions.AggressiveOptimization;
    const MethodImplOptions Inline = MethodImplOptions.AggressiveInlining;
    const int N = 150005;
    static byte[] input = new byte[5 << 20];
    static readonly byte[] output = new byte[1600000];
    static int ip, op;
    // Each decimal digit has bit 4 set; ASCII whitespace does not. Combine
    // up to three decimal pairs in parallel. Padding allows the
    // final load at EOF; unusually long strings of leading zeros also work.
    [MethodImpl(Inline)]
    static ref byte At(int i) => ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(input),i);
    [MethodImpl(Hot|MethodImplOptions.NoInlining)]
    static int Read()
    {
        int p=ip,v=0;
        while(At(p)<=32)++p;
        while(At(p)>32)v=10*v+At(p++)-48;
        ip=p+1;return v;
    }
    [MethodImpl(Inline)]
    static int Fast(ref byte data,ref int p)
    {
        ulong v=Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref data,p));
        if(!BitConverter.IsLittleEndian)v=BinaryPrimitives.ReverseEndianness(v);
        int n=BitOperations.TrailingZeroCount(~v & 0x1010101010101010UL) - 4;
        if((uint)(n-8)>40)
        {
            ip=p; int x=Read(); p=ip;return x;
        }
        p+=1+(n>>3);
        // Input values are <= 150001. Set a,b,c to the three base-100 pairs.
        // In (a + b X + c X^2)(1 + 100 X + 10000 X^2), X=65536,
        // lower coefficients cannot carry into X^2; the X^3 coefficient
        // is divisible by 4, so the low 18 bits at X^2 recover the value.
        v=(v & 0x0F0F0F0F0F0F0F0FUL) << (48-n);
        v=(v*10+(v>>8)) & 0x000000FF00FF00FFUL;
        return (int)((v*0x271000640001UL)>>32)&262143;
    }
    [MethodImpl(Hot)]
    static void Write(int x, byte sep)
    {
        int p = op;
        if (x >= 10)
        {
            if (x >= 100)
            {
                if (x >= 1000)
                {
                    if (x >= 10000)
                    {
                        if (x >= 100000) output[p++] = (byte)(48+x/100000);
                        output[p++] = (byte)(48+x/10000%10);
                    }
                    output[p++] = (byte)(48+x/1000%10);
                }
                output[p++] = (byte)(48+x/100%10);
            }
            output[p++] = (byte)(48+x/10%10);
        }
        output[p++] = (byte)(48+x%10);
        output[p++] = sep;
        op = p;
    }
    [MethodImpl(Hot)]
    static void Range(int l,int r)
    {
        Write(r-l,10);
        if(BitConverter.IsLittleEndian)
        {
            while(l<r&&l%10!=0)Write(l++,32);
            while(l+9<r)
            {
                int p=op;
                Write(l,32);
                int step=op-p;
                ulong v=Unsafe.ReadUnaligned<ulong>(ref output[p]);
                ulong inc=1UL<<((step-2)*8);
                for(int j=1;j<10;j++)
                {
                    v+=inc;
                    Unsafe.WriteUnaligned(ref output[p+j*step],v);
                }
                op=p+10*step;l+=10;
            }
        }
        while(l<r)Write(l++,32);
        output[op-1]=10;
    }
    static void Empty() {output[op++]=48; output[op++]=10; output[op++]=10;}
    struct Pair { public int a,b; public Pair(int x,int y){a=x;b=y;} }
    // Prepare may filter raw pairs in-place: nc never gets ahead of x.
    // Definite reads but never mutates raw in case Prepare is needed.
    static readonly Pair[] raw = new Pair[N], clauses = raw;
    static readonly Pair[] row = new Pair[N];
    // Every fresh component consumes two new friends. At most two
    // extra variables can come from the owners of forbidden size k.
    static readonly int[] pos = new int[N/2+4], parent = new int[N/2+4];
    // All DSU links are replayed before the first graph edge is stored.
    static readonly Pair[] edges = new Pair[6*N+4], links=edges;
    static readonly int[] link = new int[N], unit = new int[2*N];
    static readonly int[] map = new int[N], head = new int[N+5], stack = new int[N+5];
    static readonly byte[] mark = new byte[2*N], solution = new byte[2*N];
    static int n, count, nc, nu, ec, begin, total, last, witness;
    static int banA,banB;
    const int Never=1<<20;
    static readonly int[] aliveAfter = new int[N], expires = new int[N];
    static readonly int[] deadline = new int[2*N];

    // Roots store negative sizes. Other entries are twice the parent plus the XOR bit.
    [MethodImpl(Hot|MethodImplOptions.NoInlining)]
    static int Root(int a)
    {
        int x=a>>1;
        int p=parent[x];
        if(p<0)return a;
        int u=p>>1;
        while(parent[u]>=0)
        {
            p=parent[u]^(p&1);
            u=p>>1;
        }
        parent[x]=p;
        return p^(a&1);
    }
    [MethodImpl(Inline)]
    static void Edge(int a, int b)
    {
        edges[++ec] = new Pair(b,head[a]);
        head[a] = ec;
    }
    // Budgeted forward implication with rollback. On difficult instances use exact SCC.
    [MethodImpl(Hot)]
    static bool Force(int x, ref int top, ref int budget)
    {
        int i = top;
        mark[x] = 1; stack[top++] = x;
        while (i < top)
            for (int e = head[stack[i++]]; e != 0; e = edges[e].b)
            {
                if (--budget < 0) return false;
                int v = edges[e].a;
                if (mark[v] != 0) continue;
                if (mark[v^1] != 0) return false;
                mark[v] = 1; stack[top++] = v;
            }
        return true;
    }
    [MethodImpl(Hot)]
    static bool Scc(int nv, int fixedCount)
    {
        for(int i=0;i<fixedCount;++i) Edge(stack[i]^1,stack[i]);
        int[] cursor = new int[nv], order = new int[nv];
        Components(nv,cursor,order);
        for(int i=0;i<nv;i+=2)
        {
            if(cursor[i]==cursor[i+1])return false;
            mark[i]=(byte)(cursor[i]>cursor[i+1]?1:0);
            mark[i+1]=(byte)(1-mark[i]);
        }
        return true;
    }
    [MethodImpl(Hot)]
    static int Components(int nv,int[] cursor,int[] order)
    {
        Array.Clear(mark,0,nv);
        int no = 0;
        for(int i=0;i<nv;++i) if(mark[i]==0)
        {
            int sp=0;mark[i]=1;stack[sp]=i;cursor[sp++]=head[i];
            while(sp>0)
            {
                int e = cursor[sp-1];
                if(e==0) {order[no++]=stack[--sp];continue;}
                cursor[sp-1]=edges[e].b;
                int u=edges[e].a;
                if(mark[u]==0){mark[u]=1;stack[sp]=u;cursor[sp++]=head[u];}
            }
        }
        Array.Clear(cursor,0,nv);
        int c=0;
        for(int i=no-1;i>=0;--i)
        {
            int v=order[i];if(cursor[v]!=0)continue;
            int sp=0;cursor[v]=++c;stack[sp++]=v;
            while(sp>0)
            {
                int u=stack[--sp];
                // The transpose is the implication graph with both signs inverted.
                for(int e=head[u^1];e!=0;e=edges[e].b)
                {
                    int w=edges[e].a^1;
                    if(cursor[w]==0){cursor[w]=c;stack[sp++]=w;}
                }
            }
        }
        return c;
    }
    [MethodImpl(Hot)]
    static bool Check(int t)
    {
        int alive=aliveAfter[t], nv=2*alive;
        Array.Clear(mark,0,nv);
        Array.Clear(head,0,nv);ec=0;
        int top=0;
        if(t==begin)
        {
            for(int i=0;i<nu;++i)
            {
                int p=unit[i];
                if(mark[p^1]!=0)return false;
                if(mark[p]==0){mark[p]=1;stack[top++]=p;Edge(p^1,p);}
            }
            for(int i=0;i<nc;++i)
            {
                int a=clauses[i].a,b=clauses[i].b;
                Edge(a^1,b);Edge(b^1,a);
            }
        }
        else
        {
            for(int u=0;u<alive;++u) map[u]=2*u;
            for(int u=alive;u<count;++u) map[u]=map[link[u]];
            for(int i=0;i<nu;++i)
            {
                int x=unit[i],a=map[x>>1]^(x&1);
                if(mark[a^1]!=0)return false;
                if(mark[a]==0){mark[a]=1;stack[top++]=a;}
            }
            for(int i=0;i<nc;++i)
            {
                int x=clauses[i].a,y=clauses[i].b;
                int a=map[x>>1]^(x&1),b=map[y>>1]^(y&1);
                if(a==(b^1)||mark[a]!=0||mark[b]!=0)continue;
                if(a==b||mark[a^1]!=0||mark[b^1]!=0)
                {
                    int v=mark[a^1]!=0?b:a;
                    if(mark[v^1]!=0)return false;
                    mark[v]=1;stack[top++]=v;
                }
                else{Edge(a^1,b);Edge(b^1,a);}
            }
        }
        for(int i=0;i<top;++i)
            for(int e=head[stack[i]];e!=0;e=edges[e].b)
            {
                int u=edges[e].a;
                if(mark[u]!=0)continue;
                if(mark[u^1]!=0)return false;
                mark[u]=1;stack[top++]=u;
            }
        int fixedCount=top, budget=3*ec+2048;
        for(int i=0;i<nv;i+=2)
        {
            if((mark[i]|mark[i+1])!=0)continue;
            int v=i+(head[i+1]==0?1:0);
            if(head[v]==0){mark[v]=1;continue;}
            int old=top;
            if(Force(v,ref top,ref budget))continue;
            while(top>old)mark[stack[--top]]=0;
            if(budget>=0&&Force(v^1,ref top,ref budget))continue;
            if(budget>=0||!Scc(nv,t==begin?0:fixedCount))return false;
            break;
        }
        // Prefix witnesses apply until a merge breaks the assignment.
        witness=t;
        while(witness<total)
        {
            int u=aliveAfter[witness+1];
            if(u!=aliveAfter[witness]&&mark[2*u]!=mark[2*link[u]])break;
            ++witness;
        }
        Buffer.BlockCopy(mark,0,solution,0,nv);
        return true;
    }
    // When a merge breaks the witness, try each side with a growing budget.
    // Any new witness must flip exactly one of the endpoints. Visit
    // only newly true literals. An edge entering a newly false literal is
    // also checked: its contrapositive leaves a newly true literal.
    [MethodImpl(Hot)]
    static int Flip(int x,ref int budget,int limit)
    {
        int top=1;stack[0]=x;mark[x]=1;
        for(int i=0;i<top;++i)
        {
            for(int e=head[stack[i]];e!=0;e=edges[e].b)
            {
                int v=edges[e].a;
                if(--budget<limit || mark[v^1]!=0)
                {
                    for(int j=0;j<top;++j)mark[stack[j]]=0;
                    return budget<limit?0:-1;
                }
                if(solution[v]==0&&mark[v]==0){mark[v]=1;stack[top++]=v;}
            }
        }
        for(int i=0;i<top;++i)
        {
            int v=stack[i];
            solution[v]=1;solution[v^1]=0;mark[v]=0;
        }
        return 1;
    }
    [MethodImpl(Hot)]
    static bool FindLast()
    {
        if(aliveAfter[total]>1&&Check(total)){last=total;return true;}
        if(begin==total||!Check(begin))return false;
        int lo=witness,hi=total;
        if(lo==hi-1){last=lo;return true;}
        // Check(begin) left the complete implication graph in place.
        Array.Clear(mark,0,2*count);
        int budget=2*(count+ec)+5000;
        for(int j=begin+1;j<total;++j)
        {
            int idx=aliveAfter[j];
            if(idx==aliveAfter[j-1])continue;
            int a=2*idx,b=2*link[idx];
            Edge(a,b);Edge(b,a);Edge(a^1,b^1);Edge(b^1,a^1);
            if(solution[a]==solution[b])continue;
            int ca=0,cb=0,portion=24;
            while(budget>=0)
            {
                if(ca==0)ca=Flip(a^solution[a],ref budget,Math.Max(0,budget-portion));
                if(ca>0||budget<0)break;
                if(cb==0)cb=Flip(b^solution[b],ref budget,Math.Max(0,budget-portion));
                if(cb>0||(ca<0&&cb<0))break;
                portion*=8;
            }
            if(ca>0||cb>0)continue;
            lo=j-1;
            if(budget>=0){last=lo;return true;}
            // The propagation budget ran out; use monotonicity of the static part.
            while(hi-lo>1)
            {
                int m=(lo+hi)>>1;
                if(Check(m))lo=witness;else hi=m;
            }
            last=lo;return true;
        }
        last=total-1;return true;
    }
    static readonly int[] strength=new int[2*N];
    static int orientation;
    static readonly byte[] ok = new byte[N];
    static int bad, work;
    static readonly int[] sourceNext=new int[N+5];

    // Long chains can be flooded repeatedly with increasingly late
    // expiration dates. Use the complete implication graph, including
    // contrapositives. On a window
    // [l,r] every demand lasting beyond r has exactly the same effect:
    // cap its expiry at r+1. Rebuild at window boundaries, so no capped
    // label is ever used to infer anything about a later time.
    [MethodImpl(Hot)]
    static bool Push(int a,int d,int step)
    {
        if(d<=step||d<=bad||strength[a]>=d)return true;
        int sp=0;
        strength[a]=d;stack[sp++]=a;
        while(sp>0)
        {
            int v=stack[--sp];
            int f=strength[v^1];
            if(f>bad){bad=Math.Min(d,f);if(d<=bad)break;}
            for(int e=head[v];e!=0;e=edges[e].b)
            {
                if(--work<0)return false;
                int w=edges[e].a;
                if(strength[w]<d){strength[w]=d;stack[sp++]=w;}
            }
        }
        return true;
    }

    [MethodImpl(Hot)]
    static int Window(int l,int r)
    {
        Array.Clear(ok,l,r-l+1);
        Array.Clear(head,0,2*count);ec=0;
        for(int i=0;i<nc;++i)
        {
            int a=clauses[i].a,b=clauses[i].b;
            Edge(a^1,b);Edge(b^1,a);
        }
        for(int i=aliveAfter[l];i<count;++i)
        {
            int a=2*i,b=2*link[i];
            Edge(a,b);Edge(b,a);Edge(a^1,b^1);Edge(b^1,a^1);
        }
        Array.Clear(strength,0,2*count);
        bad=l;
        // Descending initial labels visit each active implication at most
        // once. Allow a bounded amount of extra work for real merges.
        work=4*(ec+count)+50000;
        for(int j=total+1;j>bad;--j)
        {
            int d=Math.Min(j,r+1);
            if(d<=bad)break;
            for(int i=expires[j]-1;i>=0;i=sourceNext[i]-1)
                if(!Push(i,d,l))return l;
        }
        ok[l]=(byte)(bad<=l?1:0);
        for(int j=l+1;j<=r&&bad<=r;++j)
        {
            int idx=aliveAfter[j];
            if(idx!=aliveAfter[j-1])
            {
                int a=2*idx,b=2*link[idx];
                Edge(a,b);Edge(b,a);Edge(a^1,b^1);Edge(b^1,a^1);
                for(int z=0;z<2;++z)
                {
                    int u=a^z,v=b^z;
                    if(strength[u]==strength[v])continue;
                    if(strength[u]<strength[v]){int x=u;u=v;v=x;}
                    if(!Push(v,strength[u],j))return j;
                }
            }
            if(bad<=j)ok[j]=1;
        }
        return r+1;
    }
    [MethodImpl(Hot)]
    static void Rescue(int from)
    {
        Array.Clear(expires,from,total+2-from);
        int first=last+1;
        for(int i=0;i<2*count;++i)
        {
            int d=deadline[i];
            if(d<=from)continue;
            sourceNext[i]=expires[d];expires[d]=i+1;
            first=Math.Min(first,d);
        }
        int end=last;
        while(end>from && aliveAfter[end]==aliveAfter[end-1])--end;
        int split=last;
        if(first>end && end>from && end<last-512)split=end;
        int next=Window(from,split);
        if(next>split && next<=last)next=Window(next,last);
        if(next>last)return;
        // Split a hard suffix into a bounded number of exact clipped
        // windows before the bit-parallel fallback.
        int width=Math.Max(128,(last+16-next)/16);
        while(next<=last)
        {
            int r=Math.Min(next+width-1,last);
            next=Window(next,r);
            if(next<=r){Fallback(next);return;}
        }
    }

    // Require all clauses to have support from somebody present at 'from',
    // but impose the XORs up to 'last'.  A common witness survives for the
    // whole interval: at each time just discard the not-yet-active people.
    // They occur in no active XOR and provide no required support.
    static bool Common(int from)
    {
        int saved=nu;
        for(int i=0;i<2*count;++i)
            if(deadline[i]>from && deadline[i]<=total)unit[nu++]=i;
        bool possible=Check(last);
        nu=saved;
        return possible;
    }
    // Work on a block of at most B new XOR merges. Its only interfaces
    // with the static implication graph are the 4*B signed endpoints.
    // The static graph admits a solution by the definition of 'last';
    // adding current units fails iff opposite literals are both reachable.
    //
    // Condense the graph at l. For each SCC propagate the latest deadline
    // among reaching units, and a bit set of reaching endpoints. Adding
    // a bidirectional edge u--v now joins their incoming sets into every
    // endpoint reachable from either. This updates the transitive closure
    // exactly: all new paths reach one endpoint and leave by the other.
    // A new contradiction always appears on an endpoint as well, by
    // contraposition on the path from the last new edge to the conflict.
    // No repeated fixed-point rounds or wall-clock cutoff are required.
    [MethodImpl(Hot)]
    static void Fallback(int from)
    {
        if(Common(from))
        {
            Array.Fill(ok,(byte)1,from,last-from+1);
            return;
        }
        int width=64*Vector<ulong>.Count, block=width>>2;
        int nlit=2*count;
        int[] component=new int[nlit], order=new int[nlit], next=new int[nlit];
        int[] first=new int[nlit+1], tag=new int[count], literal=new int[width];
        int[] d=new int[width];
        Vector<ulong>[] anc=new Vector<ulong>[nlit+1], incoming=new Vector<ulong>[width];
        for(int l=from;l<=last;)
        {
            int alive=aliveAfter[l], nv=2*alive;
            int r=l, nt=0;
            Array.Clear(tag,0,alive);
            while(r<last && alive-aliveAfter[r+1]<=block)
            {
                ++r;
                int a=aliveAfter[r];
                if(a==aliveAfter[r-1])continue;
                int b=link[a];
                if(tag[a]==0){tag[a]=nt+1;literal[nt++]=a*2;literal[nt++]=a*2+1;}
                if(tag[b]==0){tag[b]=nt+1;literal[nt++]=b*2;literal[nt++]=b*2+1;}
            }
            for(int i=0;i<alive;++i)map[i]=i*2;
            for(int i=alive;i<count;++i)map[i]=map[link[i]];
            Array.Clear(head,0,nv);
            ec=0;
            for(int i=0;i<nc;++i)
            {
                int x=clauses[i].a,y=clauses[i].b;
                int a=map[x>>1]^(x&1),b=map[y>>1]^(y&1);
                if(a==(b^1))continue;
                Edge(a^1,b);
                if(a!=b)Edge(b^1,a);
            }
            int cc=Components(nv,component,order);
            Array.Clear(first,1,cc);
            Array.Clear(anc,1,cc);
            Array.Clear(strength,1,cc);
            for(int i=0;i<nv;++i)
            {
                int c=component[i];
                next[i]=first[c];first[c]=i+1;
            }
            for(int i=0;i<nlit;++i)
            {
                int dep=deadline[i];
                if(dep<=l)continue;
                int c=component[map[i>>1]^(i&1)];
                strength[c]=Math.Max(strength[c],dep);
            }
            for(int i=0;i<nt;++i)
            {
                int c=component[literal[i]];
                anc[c]=Vector.WithElement(anc[c],i>>6,anc[c][i>>6]|(1UL<<i));
            }
            for(int c=1;c<=cc;++c)
            {
                var set=anc[c];int dep=strength[c];
                if(dep==0 && set==Vector<ulong>.Zero)continue;
                for(int v=first[c]-1;v>=0;v=next[v]-1)
                    for(int e=head[v];e!=0;e=edges[e].b)
                    {
                        int w=component[edges[e].a];
                        if(w==c)continue;
                        anc[w]|=set;
                        strength[w]=Math.Max(strength[w],dep);
                    }
            }
            bad=l;
            for(int i=0;i<nv;i+=2)
                bad=Math.Max(bad,Math.Min(strength[component[i]],strength[component[i+1]]));
            for(int i=0;i<nt;++i)
            {
                int c=component[literal[i]];
                d[i]=strength[c];incoming[i]=anc[c];
            }
            ok[l]=(byte)(bad<=l?1:0);
            for(int j=l+1;j<=r;++j)
            {
                int a=aliveAfter[j];
                if(a!=aliveAfter[j-1])
                {
                    for(int sign=0;sign<2;++sign)
                    {
                        int u=tag[a]-1+sign,v=tag[link[a]]-1+sign;
                        var set=incoming[u]|incoming[v];
                        int dep=Math.Max(d[u],d[v]);
                        for(int i=0;i<nt;++i)
                        {
                            var row=incoming[i];
                            if(((row[u>>6]>>u | row[v>>6]>>v)&1UL)!=0)
                            {
                                incoming[i]=row|set;
                                d[i]=Math.Max(d[i],dep);
                            }
                        }
                    }
                    for(int i=0;i<nt;i+=2)
                        bad=Math.Max(bad,Math.Min(d[i],d[i+1]));
                }
                ok[j]=(byte)(bad<=j?1:0);
            }
            l=r+1;
        }
    }
    // A clause mixing the two signs is an implication between preferred
    // literals. If all permanent demands choose that sign, the least
    // closed set of forced variables gives an exact witness: choose the
    // opposite sign for all the rest. A prefix is impossible iff a forced
    // variable still has an opposite demand (bad = latest expiry).
    //
    // We also allow a single common expiry for any preferred temporary
    // demands. At that date reset the closure and drop those demands.
    // In each of the two phases, merges only add equalities; each node
    // is forced and each implication is scanned at most once. Outside
    // this case return false without changing the general solver input.
    [MethodImpl(Hot)]
    static void Establish(int v)
    {
        if(deadline[v]<0)return;
        bad=Math.Max(bad,deadline[v]);
        deadline[v]=~deadline[v];
        int top=1;
        stack[0]=v;
        while(top>0)
        {
            int u=stack[--top];
            for(int e=head[u];e!=0;e=edges[e].b)
            {
                int w=edges[e].a;
                int d=deadline[w];
                if(d<0)continue;
                bad=Math.Max(bad,d);
                deadline[w]=~d;
                stack[top++]=w;
            }
        }
    }
    [MethodImpl(Hot)]
    static bool Definite(int k,int owner)
    {
        int preferred=owner==0?(row[banA!=0?banA:banB].a^1)&1:row[owner].a&1;
        Array.Clear(head,0,count);
        Array.Clear(deadline,0,count);
        int stop=begin,resetAt=0,tail=unit.Length;
        ec=nu=0;
        if(banA!=0)
        {
            int a=row[banA].a;
            if((a&1)==preferred)return false;
            unit[nu++]=a>>1;
        }
        if(banB!=0)
        {
            int a=row[banB].a;
            if((a&1)==preferred)return false;
            unit[nu++]=a>>1;
        }
        for(int i=0;i<k;++i)
        {
            var a=row[raw[i].a];var b=row[raw[i].b];
            int x=a.a,y=b.a;
            int d=Math.Max(a.b,b.b);
            if(d==Never||x==y)
            {
                if(a.b==Never)x=y;
                if((x&1)!=preferred)return false;
                unit[nu++]=x>>1;
                continue;
            }
            if(((x^y)&1)==0)return false;
            int other=(x&1)==preferred?y:x;
            if(d>begin)
            {
                int lit=a.b>begin?y:x;
                if(lit==other)
                {
                    int v=other>>1;
                    deadline[v]=Math.Max(deadline[v],d);
                    stop=Math.Max(stop,d);
                }
                else
                {
                    if(resetAt!=0 && resetAt!=d)return false;
                    resetAt=d;unit[--tail]=lit>>1;
                }
            }
            if(x!=(y^1))Edge(other>>1,(x^y^other)>>1);
        }
        if(stop<=begin){Range(begin,total+1);return true;}
        bad=begin;
        for(int i=0;i<nu && bad<stop;++i)Establish(unit[i]);
        for(int i=tail;i<unit.Length && bad<stop;++i)Establish(unit[i]);
        int size=0;
        for(int j=begin;j<stop;++j)
        {
            if(j==resetAt)
            {
                bad=begin;
                for(int v=0;v<count;++v)deadline[v]^=deadline[v]>>31;
                for(int i=0;i<nu && bad<stop;++i)Establish(unit[i]);
            }
            if(j>begin)
            {
                int a=aliveAfter[j];
                if(a!=aliveAfter[j-1])
                {
                    int b=link[a];
                    if(deadline[a]<0)Establish(b);
                    else if(deadline[b]<0)Establish(a);
                    if(j<resetAt || (deadline[a]|deadline[b])>=0){Edge(a,b);Edge(b,a);}
                }
            }
            if(bad>=stop && j>=resetAt)break;
            if(bad<=j)stackOut[size++]=j;
        }
        Write(size+total+1-stop,10);
        for(int i=0;i<size;++i)Write(stackOut[i],32);
        for(int i=stop;i<=total;++i)Write(i,32);
        output[op-1]=10;
        return true;
    }
    // Definite and Window cannot both emit results for the same case.
    static readonly int[] stackOut=expires;
    [MethodImpl(Hot)]
    static void Solve()
    {
        n=Read();int m=Read(),q=Read(),k=Read();
        Array.Clear(raw,0,k+1);
        for(int i=0;i<=n;++i)row[i]=new Pair(0,Never);
        ref byte data=ref MemoryMarshal.GetArrayDataReference(input);
        int cursor=ip;
        for(int i=1;i<=n;++i)
        {
            int c=Unsafe.Add(ref data,cursor)-48;
            if((uint)c<=9 && Unsafe.Add(ref data,cursor+1)<=32)cursor+=2;
            else c=Fast(ref data,ref cursor);
            while(c-->0)
            {
                int x=Fast(ref data,ref cursor);
                if(x<=k)raw[x]=new Pair(i,raw[x].a);
            }
        }
        banA=raw[k].a;banB=raw[k].b;
        // A new edge is one of: a new free component, an attachment
        // of a singleton to an existing literal, or a real merge.
        // Before the attachment, each clause using this singleton is
        // satisfied iff its other owner was chosen. We impose that
        // unit temporarily, so the singleton can use the complementary
        // literal immediately, even before activation. A forbidden
        // singleton must retain a fresh variable until it joins.
        int groups=0, merges=0;
        total=q;
        for(int j=1;j<=q;++j)
        {
            int a=Fast(ref data,ref cursor),b=Fast(ref data,ref cursor);
            int l=row[a].a,r=row[b].a;
            if(l==0 || r==0)
            {
                if((l|r)==0)
                {
                    // Two forbidden owners cannot satisfy an XOR;
                    // retain the earlier prefixes without introducing them.
                    if((a==banA && b==banB)||(a==banB && b==banA))
                    {
                        total=j-1;ip=cursor;while(++j<=q){Read();Read();}cursor=ip;
                        break;
                    }
                    int id=2*++groups;
                    parent[groups]=-1;
                    row[a]=new Pair(id,j);row[b]=new Pair(id+1,j);
                    continue;
                }
                int fresh=l==0?a:b;
                l|=r;
                if(fresh!=banA&&fresh!=banB)
                {
                    row[fresh]=new Pair(l^1,j);
                    continue;
                }
                r=2*++groups;parent[groups]=-1;
                row[fresh]=new Pair(r,j);
            }
            int x=parent[l>>1]<0?l:Root(l),y=parent[r>>1]<0?r:Root(r);
            int u=x>>1,v=y>>1,p=(x^y^1)&1;
            if(u==v)
            {
                if(p==0)continue;
                total=j-1;
                ip=cursor;while(++j<=q){Read();Read();}cursor=ip;
                break;
            }
            if(parent[u]>parent[v]){int z=u;u=v;v=z;}
            parent[u]+=parent[v];parent[v]=2*u+p;
            links[++merges]=new Pair(v,2*u+p);pos[merges]=j;
        }
        ip=cursor;
        if(total==0){Empty();return;}
        if(row[banA].b==Never)banA=0;
        if(row[banB].b==Never)banB=0;
        row[banA].b=row[banB].b=Never;
        if(k==0&&(banA|banB)==0)
        {
            Range(1,total+1);
            return;
        }
        // Every size below k imposes one positive clause; owners of k are
        // forbidden. The first possible prefix must cover every required size.
        int minStart=1,owner=0;
        for(int x=0;x<k;++x)
        {
            int a=raw[x].a,b=raw[x].b;
            int f=row[a].b,g=row[b].b;
            if(g==Never)owner=a;
            else if(f==Never)owner=b;
            minStart=Math.Max(minStart,Math.Min(f,g));
        }
        if(minStart>total){Empty();return;}
        begin=minStart;
        // Reverse deletion order and orient each variable relative
        // to its final component. All deferred merges are equalities.
        int baseId=0,t=total;
        for(int i=1;i<=groups;++i)if(parent[i]<0)parent[i]=2*baseId++;
        while(merges>0 && pos[merges]>begin)
        {
            while(t>=pos[merges])aliveAfter[t--]=baseId;
            int p=links[merges].b,x=parent[p>>1],v=links[merges--].a;
            parent[v]=2*baseId+((p^x)&1);
            link[baseId++]=x>>1;
        }
        count=baseId;
        while(t>=begin)aliveAfter[t--]=baseId;
        while(merges>0)
        {
            int p=links[merges].b;parent[links[merges--].a]=parent[p>>1]^(p&1);
        }
        for(int i=1;i<=n;++i){int v=row[i].a;row[i].a=parent[v>>1]^(v&1);}
        if((owner|banA|banB)!=0 && Definite(k,owner))return;
        Prepare(k);
    }
    [MethodImpl(Hot)]
    static void Prepare(int k)
    {
        nc=nu=0;
        orientation=3;
        bad=begin;
        int even=begin,odd=begin;
        Array.Clear(deadline,0,2*count);
        for(int x=0;x<k;++x)
        {
            Pair v=row[raw[x].a],w=row[raw[x].b];
            int a=v.a,b=w.a;
            int d=Math.Max(v.b,w.b);
            if(d==Never){a=b=v.b==Never?b:a;}
            else if(a!=b && d>begin)
            {
                int lit=v.b>begin?b:a;
                deadline[lit]=Math.Max(deadline[lit],d);
                bad=Math.Max(bad,Math.Min(d,deadline[lit^1]));
                if((lit&1)==0)even=Math.Max(even,d);
                else odd=Math.Max(odd,d);
            }
            if(a==(b^1))continue;
            orientation&=(1<<(a&1))|(1<<(b&1));
            if(a==b)
            {
                if(deadline[a]==total+1)continue;
                deadline[a]=total+1;unit[nu++]=a;
                bad=Math.Max(bad,deadline[a^1]);
            }
            else
            {
                clauses[nc++]=new Pair(a,b);
            }
        }
        for(int j=0;j<2;++j)
        {
            int v=j==0?banA:banB;if(v==0)continue;
            int a=row[v].a^1;
            deadline[a]=total+1;unit[nu++]=a;orientation&=1<<(a&1);
            bad=Math.Max(bad,deadline[a^1]);
        }
        // If a uniform sign on the final components works, there is no
        // need to solve static 2-SAT. Otherwise find the last feasible prefix.
        if(bad>total){Empty();return;}
        if(orientation!=0)
        {
            if(orientation==3)orientation=even<=odd?2:1;
            last=total;
            if((orientation==2?even:odd)<=bad)
            {
                Range(bad,total+1);return;
            }
        }
        else if(!FindLast() || bad>last){Empty();return;}
        if(Math.Max(even,odd)<=bad)
        {
            Range(bad,last+1);return;
        }
        Rescue(begin);
        int size=0;
        for(int i=begin;i<=last;++i)size+=ok[i];
        Write(size,10);
        for(int i=begin;i<=last;++i)if(ok[i]!=0)
            Write(i,32);
        if(size==0)output[op++]=10;else output[op-1]=10;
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
    [MethodImpl(MethodImplOptions.NoInlining|MethodImplOptions.NoOptimization)]
    public static void Main()
    {
        GetInput();
        int tests=Read();
        while(tests-->0) Solve();
        PutOutput(output,op);
    }
}
