// Snow Challenge #8, v7. Eliminate late singleton joins with temporary support literals.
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
    // decimal pairs and then groups of four in parallel. Padding allows the
    // final load at EOF; unusually long strings of leading zeros also work.
    [MethodImpl(Inline)]
    static ref byte At(int i) => ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(input),i);
    [MethodImpl(Hot)]
    static int Read()
    {
        int p=ip;
        while(At(p)<=32)++p;
        ulong v=Unsafe.ReadUnaligned<ulong>(ref At(p));
        if(!BitConverter.IsLittleEndian)v=BinaryPrimitives.ReverseEndianness(v);
        int end=BitOperations.TrailingZeroCount(~v & 0x1010101010101010UL) - 4;
        if(end>56)
        {
            int number=0;
            while(At(p)>=48)number=10*number+At(p++)-48;
            ip=p+1;return number;
        }
        ip=p+1+(end>>3);
        v=(v & 0x0F0F0F0F0F0F0F0FUL) << (64-end);
        v=(v*10+(v>>8)) & 0x00FF00FF00FF00FFUL;
        v=(v*100+(v>>16)) & 0x0000FFFF0000FFFFUL;
        return unchecked((int)(v*10000+(v>>32)));
    }
    [MethodImpl(Inline)]
    static int Size()
    {
        int p=ip;
        if(At(p)>32 && At(p+1)<=32){ip=p+2;return At(p)-48;}
        return Read();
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
    static readonly Pair[] raw = new Pair[N], clauses = new Pair[N];
    static readonly int[] par = new int[N], child = new int[N], up = new int[N], pos = new int[N+1];
    static readonly int[] first = new int[N], id = new int[N], link = new int[N], unit = new int[2*N];
    static readonly int[] map = new int[N], head = new int[2*N], stack = new int[2*N];
    static readonly Pair[] edges = new Pair[6*N+4];
    static readonly byte[] ban = new byte[N], mark = new byte[2*N], solution = new byte[2*N];
    static int n, count, nc, nu, ec, begin, total, last, witness;
    static readonly int[] aliveAfter = new int[N], expires = new int[N];
    static readonly Pair[] temporary = new Pair[N];

    // Roots store negative sizes. Other entries are twice the parent plus the XOR bit.
    [MethodImpl(Inline)]
    static int Root(int a)
    {
        int p = par[a];
        if (p < 0) return 2*a;
        int x = p >> 1;
        while (par[x] >= 0)
        {
            p = par[x] ^ (p & 1);
            x = p >> 1;
        }
        par[a] = p;
        return p;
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
        for(int i=0;i<nv;i+=2)
        {
            if(cursor[i]==cursor[i+1])return false;
            mark[i]=(byte)(cursor[i]>cursor[i+1]?1:0);
            mark[i+1]=(byte)(1-mark[i]);
        }
        return true;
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
    // The base clauses + XORs are satisfiable. Only unit-clause implications
    // can destroy satisfiability. Store expiry times, descending on startup.
    // Once there is a conflict until d nobody needs to propagate d or less.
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
    static void Dynamic()
    {
        Array.Clear(ok,begin,last-begin+1);
        Array.Clear(head,0,2*count);ec=0;
        for(int i=0;i<nc;++i)
        {
            int a=clauses[i].a,b=clauses[i].b;
            Edge(a^1,b);Edge(b^1,a);
        }
        Array.Clear(strength,0,2*count);bad=0;work=4*(count+ec)+50000;
        for(int i=0;i<nu;++i)if(!Push(unit[i],last+1,begin)){Fallback(begin);return;}
        // A clause (a OR b) whose b endpoint is still absent forces
        // a until b joins. The active endpoints cannot both be absent
        // after begin. Apply these temporary units by descending expiry.
        for(int j=total;j>begin&&j>bad;--j)
            for(int i=expires[j];i!=0;i=temporary[i].b)
                if(!Push(temporary[i].a,j,begin)){Fallback(begin);return;}
        ok[begin]=(byte)(bad<=begin?1:0);
        for(int j=begin+1;j<=last&&bad<=last;++j)
        {
            int idx=aliveAfter[j];
            if(idx==aliveAfter[j-1]){if(bad<=j)ok[j]=1;continue;}
            int a=2*idx,b=2*link[idx];
            Edge(a,b);Edge(b,a);Edge(a^1,b^1);Edge(b^1,a^1);
            for(int z=0;z<2;++z)
            {
                int u=a^z,v=b^z;
                if(strength[u]==strength[v])continue;
                if(strength[u]<strength[v]){int x=u;u=v;v=x;}
                if(!Push(v,strength[u],j)){Fallback(j);return;}
            }
            if(bad<=j)ok[j]=1;
        }
    }
    // Require all clauses to have support from somebody present at 'from',
    // but impose the XORs up to 'last'.  A common witness survives for the
    // whole interval: at each time just discard the not-yet-active people.
    // They occur in no active XOR and provide no required support.
    static bool Common(int from)
    {
        int saved=nu;
        for(int j=total;j>from;--j)
            for(int i=expires[j];i!=0;i=temporary[i].b)
                unit[nu++]=temporary[i].a;
        bool possible=Check(last);
        nu=saved;
        return possible;
    }
    // Pathological chains can receive many increasing expiry dates. In that case
    // use the last feasible assignment F to replace every variable by "differs
    // from F". This gives a Horn formula: directed implications, forbidden pairs
    // and forbidden or required flips. Compute the least closure at many times
    // simultaneously; a contradiction means no extension exists.
    // Process a vector's worth of adjacent times at once. Bit b of the mask
    // expresses that a flip is forced at prefix l+b, not just at a discrete sample.
    // Contract the XORs valid for the entire block. Later XORs transfer only
    // suffix bits; propagation terminates at the least Horn fixed point.
    [MethodImpl(Hot)]
    static void Fallback(int from)
    {
        if(Common(from))
        {
            Array.Fill(ok,(byte)1,from,last-from+1);
            return;
        }
        if(orientation!=0)
        {
            int on=orientation==2?1:0;
            for(int i=0;i<count;++i){solution[2*i+on]=1;solution[2*i+(on^1)]=0;}
        }
        else for(int i=aliveAfter[last];i<count;++i)
        {
            solution[2*i]=solution[2*link[i]];
            solution[2*i+1]=solution[2*link[i]+1];
        }
        int[] until=new int[count],forbid=new int[count];
        for(int j=total;j>from;--j)
            for(int i=expires[j];i!=0;i=temporary[i].b)
            {
                int a=temporary[i].a;
                if(solution[a]==0)until[a>>1]=Math.Max(j,until[a>>1]);
                else forbid[a>>1]=Math.Max(j,forbid[a>>1]);
            }
        for(int i=0;i<nu;++i)forbid[unit[i]>>1]=last+1;
        int bits=64*Vector<ulong>.Count;
        int[] blocked=new int[count],when=new int[bits+1];
        int[] queue=new int[count+1];
        byte[] active=new byte[count];
        Vector<ulong>[] state=new Vector<ulong>[count];
        Vector<ulong>[] pre=new Vector<ulong>[bits+1];
        ulong[] lanes=new ulong[Vector<ulong>.Count];
        for(int p=0;p<bits;++p)
        {
            lanes[p>>6]|=1UL<<(p&63);
            pre[p+1]=new Vector<ulong>(lanes);
        }
        for(int l=from;l<=last;l+=bits)
        {
            int r=Math.Min(l+bits-1,last),len=r-l+1,alive=aliveAfter[l];
            for(int i=0;i<alive;++i)map[i]=i;
            for(int i=alive;i<count;++i)map[i]=map[link[i]];
            Array.Clear(blocked,0,alive);
            Array.Clear(state,0,alive);
            Array.Clear(active,0,alive);
            int read=0,write=0;
            for(int i=0;i<count;++i)
            {
                int v=map[i];
                if(forbid[i]>l&&forbid[i]-l>blocked[v])blocked[v]=Math.Min(len,forbid[i]-l);
                if(until[i]<=l)continue;
                state[v]|=pre[Math.Min(len,until[i]-l)];
                if(active[v]==0){active[v]=1;queue[write++]=v;}
            }
            Array.Clear(head,0,alive);ec=0;
            for(int i=0;i<nc;++i)
            {
                int x=clauses[i].a,y=clauses[i].b,a=map[x>>1],b=map[y>>1];
                if(solution[x]==0){if(a!=b)Edge(b,a);}
                else if(solution[y]==0){if(a!=b)Edge(a,b);}
                else if(a==b)blocked[a]=len;
                else{Edge(a,~b);Edge(b,~a);}
            }
            int baseEdges=ec;
            for(int j=l+1;j<=r;++j)
            {
                int a=aliveAfter[j];
                if(a==aliveAfter[j-1])continue;
                int b=link[a];
                when[(ec-baseEdges)>>1]=j-l;
                Edge(a,b);Edge(b,a);
            }
            var fail=Vector<ulong>.Zero;
            while(read!=write)
            {
                int v=queue[read];if(++read>alive)read=0;
                active[v]=0;var src=state[v];
                fail|=src&pre[blocked[v]];
                if(Vector.EqualsAll(fail,pre[len]))break;
                for(int e=head[v];e!=0;e=edges[e].b)
                {
                    int w=edges[e].a;
                    if(w<0){fail|=src&state[~w];continue;}
                    var z=src;
                    if(e>baseEdges)z &= ~pre[when[(e-baseEdges-1)>>1]];
                    var combined=z|state[w];
                    if(Vector.EqualsAll(combined,state[w]))continue;
                    state[w]=combined;
                    if(active[w]!=0)continue;
                    active[w]=1;queue[write]=w;if(++write>alive)write=0;
                }
            }
            for(int t=0;t<len;++t)
                ok[l+t]=(byte)(1-((fail[t>>6]>>(t&63))&1));
        }
    }
    [MethodImpl(Hot)]
    static void Solve()
    {
        n=Read();int m=Read(),q=Read(),k=Read();
        Array.Clear(raw,0,k);
        Array.Clear(ban,0,n+1);
        Array.Clear(first,0,n+1);
        int touched=0, banned=0;
        for(int i=1;i<=n;++i)
        {
            par[i]=-1;
            for(int c=Size();c>0;--c)
            {
                int x=Read();
                if(x<k)
                {
                    int prev=raw[x].a;
                    touched+=prev==0?1:0;
                    raw[x]=new Pair(i,prev);
                }
                else if(x==k){ban[i]=1;++banned;}
            }
        }
        if(touched<k)
        {
            for(int j=0;j<q;++j){Read();Read();}
            Empty();return;
        }
        // Keep only independent XOR edges. Redundant edges do not introduce
        // new people. An odd cycle rules out the entire remaining suffix.
        total=0;int end=q+1;
        for(int j=1;j<=q;++j)
        {
            int a=Read(),b=Read();
            int x=Root(a),y=Root(b),u=x>>1,v=y>>1,p=(x^y^1)&1;
            if(u==v)
            {
                if(p==0)continue;
                end=j;
                while(++j<=q){Read();Read();}
                break;
            }
            if(par[u]>par[v]){int z=u;u=v;v=z;}
            par[u]+=par[v];par[v]=2*u+p;
            ++total;child[total]=v;up[total]=2*u+p;pos[total]=j;
            if(first[a]==0)first[a]=total;
            if(first[b]==0)first[b]=total;
        }
        if(total==0){Empty();return;}
        pos[total+1]=end;
        if(k==0&&banned==0)
        {
            Range(1,end);
            return;
        }
        // Every size below k imposes one positive clause; owners of k are
        // forbidden. The first possible prefix must cover every required size.
        begin=1;
        for(int x=0;x<k;++x)
        {
            int a=raw[x].a,b=raw[x].b;
            if(ban[a]!=0||first[a]==0)a=0;
            if(b!=0&&(ban[b]!=0||first[b]==0))b=0;
            if(a==0){a=b;b=0;}
            if(a==0){Empty();return;}
            raw[x]=new Pair(a,b);
            int t=b==0?first[a]:Math.Min(first[a],first[b]);
            if(t>begin)begin=t;

        }
        // Reverse deletion order, relative to the final component signs.
        // A singleton that joins at j can use its parent's literal at
        // *all* times: before j, each of its clauses already requires
        // its other endpoint; from j onwards the substitution is forced.
        // Never eliminate a banned singleton, since the ban would then
        // restrict the parent too early. Remaining merges are equalities.
        int baseId=0;
        for(int i=1;i<=n;++i)if(par[i]<0)id[i]=2*baseId++;
        for(int j=total;j>begin;--j)
        {
            aliveAfter[j]=baseId;
            expires[j]=0;
            int p=up[j],x=id[p>>1],v=child[j];
            if(first[v]==j && ban[v]==0)
                id[v]=x^(p&1);
            else
            {
                id[v]=2*baseId+((p^x)&1);
                link[baseId++]=x>>1;
            }
        }
        count=aliveAfter[begin]=baseId;
        for(int j=begin;j>0;--j)
        {
            int p=up[j];id[child[j]]=id[p>>1]^(p&1);
        }
        // A cheap certificate for the complete suffix: choose one
        // uniform literal sign for all final components. Every size must
        // already be supported at begin and no ban may be violated later.
        // On failure the regular implication solver remains exact.
        int signs=3;
        if(banned!=0)for(int i=1;i<=n;++i)
            if(ban[i]!=0 && first[i]!=0)signs&=1<<((id[i]^1)&1);
        for(int x=0;x<k&&signs!=0;++x)
        {
            int v=raw[x].a,w=raw[x].b;
            int a=first[v]<=begin?1<<(id[v]&1):0;
            int b=w!=0&&first[w]<=begin?1<<(id[w]&1):0;
            signs&=a|b;
        }
        if(signs!=0){Range(pos[begin],pos[total+1]);return;}
        Prepare(k,banned);
    }
    [MethodImpl(Hot)]
    static void Prepare(int k,int banned)
    {
        nc=nu=0;
        orientation=3;
        int allSigns=3;
        int latest=0;
        for(int x=0;x<k;++x)
        {
            int v=raw[x].a,w=raw[x].b;
            int a=id[v],b=w==0?a:id[w];
            if(a!=b && (first[v]>begin || first[w]>begin))
            {
                int late=first[v]>begin?v:w;
                int lit=late==v?b:a;
                int d=first[late];
                temporary[x+1]=new Pair(lit,expires[d]);expires[d]=x+1;
                allSigns&=1<<(lit&1);
                latest=Math.Max(latest,d);
            }
            if(a==(b^1))continue;
            orientation&=(1<<(a&1))|(1<<(b&1));
            if(a==b)unit[nu++]=a;
            else clauses[nc++]=new Pair(a,b);
        }
        if(banned!=0)for(int i=1;i<=n;++i)if(ban[i]!=0&&first[i]!=0)
        {
            int a=id[i]^1;unit[nu++]=a;orientation&=1<<(a&1);
        }
        // If a uniform sign on the final components works, there is no
        // need to solve static 2-SAT. Otherwise find the last feasible prefix.
        if(orientation!=0)last=total;
        else if(!FindLast()){Empty();return;}
        if(latest<=begin || (orientation&allSigns)!=0)
        {
            Range(pos[begin],pos[last+1]);
            return;
        }
        Dynamic();
        int size=0;
        for(int i=begin;i<=last;++i)if(ok[i]!=0)size+=pos[i+1]-pos[i];
        Write(size,10);
        for(int i=begin;i<=last;++i)if(ok[i]!=0)
            for(int j=pos[i];j<pos[i+1];++j)Write(j,32);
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
    public static void Main()
    {
        GetInput();
        int tests=Read();
        while(tests-->0) Solve();
        PutOutput(output,op);
    }
}
