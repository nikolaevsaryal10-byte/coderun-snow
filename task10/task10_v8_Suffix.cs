// CodeRun Snow Challenge 2026, #10, v8. C#/.NET 8.
// v8 finishes a pinned residual after a proven zero-extra prefix.
// Failure or budget exhaustion falls back to the full shortest-path search.
// All puzzle logic runs in managed code. Linux: POSIX read/write for standard
// streams; elsewhere use the portable BCL stream implementation.
// Units: cube centres on Z^3. Search from goal to straight; reverse the turns.
using System;
using System.Runtime.InteropServices;
#if VERIFY_GEOMETRY
using System.Collections.Generic;
#endif
using System.Numerics;
using System.Runtime.CompilerServices;

internal static class Program
{
    // Orientation = (incoming, outgoing) among 24 orthogonal axis pairs.
    // Next: (out, Rot(out, q*pi/2)*in). Info: 3 projected normals,
    // component shift of the hinge, and its sign. Opposite normal = id ^ 3.
    private static readonly byte[] Next={8,11,9,10,12,14,13,15,16,18,17,19,20,23,21,22,9,10,8,11,13,15,12,14,17,19,16,18,21,22,20,23,0,2,1,3,4,7,5,6,18,17,19,16,22,20,23,21,1,3,0,2,5,6,4,7,19,16,18,17,23,21,22,20,2,1,3,0,6,4,7,5,10,8,11,9,14,13,15,12,3,0,2,1,7,5,6,4,11,9,10,8,15,12,14,13};
    private static readonly int[] Step={256,-256,65536,-65536,256,-256,65536,-65536,1,-1,65536,-65536,1,-1,65536,-65536,1,-1,256,-256,1,-1,256,-256};
    private static readonly byte[] Twist={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,2,3,1,0,6,7,5,4,16,17,19,18,20,21,23,22,12,13,14,15,8,9,10,11,1,0,3,2,5,4,7,6,12,13,15,14,8,9,11,10,20,21,23,22,16,17,19,18,3,2,0,1,7,6,4,5,20,21,22,23,16,17,18,19,8,9,11,10,12,13,15,14,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,22,23,20,21,18,19,16,17,11,10,8,9,15,14,12,13,3,2,0,1,7,6,4,5,4,5,7,6,0,1,3,2,9,8,11,10,13,12,15,14,21,20,22,23,17,16,18,19,18,19,17,16,22,23,21,20,10,11,9,8,14,15,13,12,6,7,4,5,2,3,0,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,9,8,10,11,13,12,14,15,4,5,6,7,0,1,2,3,18,19,17,16,22,23,21,20,5,4,6,7,1,0,2,3,13,12,14,15,9,8,10,11,17,16,19,18,21,20,23,22,12,13,14,15,8,9,10,11,1,0,2,3,5,4,6,7,19,18,16,17,23,22,20,21};
    private static readonly int[] Info={26901,92164,50850,115840,27447,92710,51123,116113,2598,67588,49497,114760,2871,67861,50043,115306,1425,66688,25194,90184,1971,67234,25467,90457};
    private static readonly byte[] Rot={0,5,2,4,1,7,3,6,2,4,0,5,3,6,1,7,4,0,5,2,5,2,4,0,6,1,7,3,7,3,6,1,8,10,11,9,9,8,10,11,10,11,9,8,11,9,8,10};
    private static readonly byte[] Flip={0,8,4,12,2,10,6,14,1,9,5,13,3,11,7,15};
    // For destination delta and forbidden arcs, signed turn; 0 means blocked.
    private static readonly sbyte[] Way={0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-3,1,0,1,0,1,0,1,0,1,0,1,0,1,0,2,-2,-2,-2,2,0,0,0,2,0,0,0,2,0,0,0,-1,-1,-1,-1,-1,-1,-1,-1,3,0,0,0,0,0,0,0};

    private const int Bias=0x202020, Pad=0x404040; // three 6-bit coordinates in separate byte lanes.
    private static readonly int[] pos=new int[32], face=new int[32];
    private static readonly uint[] layer=new uint[192];
    private static ulong current;
    private static readonly ulong[] witness=new ulong[32], pattern=new ulong[32];
    private static readonly byte[] certified=new byte[32];
    private static readonly ushort[] Stop={43520,43688,61152,65024};
    private static int n;
    private static uint last;
    private static readonly ushort[] polar=new ushort[4096];
    private static readonly ushort[] cell=new ushort[10000];
    private static byte[] data;

    private static void Init()
    {
        // Canonical wedge x>0,y>=0, plus the origin. Equal axial slab is
        // necessary; the sum of L-infinity radii is <=16 (no consecutive
        // parallel steps). If either is >=10, the other is <=6, leaving
        // a gap >=10-6*sqrt(2)>26*sqrt(2)/30. No such pair can touch.
        for(int x=0;x<=9;x++)for(int y=0;y<=9;y++){
            if(x==0 && y!=0)continue;
            int k=4*(10*x+y+1);
            polar[(32+x)+64*(32+y)]=(ushort)k;
            if(x==0)continue;
            polar[(32+y)+64*(32-x)]=(ushort)(k+1);
            polar[(32-x)+64*(32-y)]=(ushort)(k+2);
            polar[(32-y)+64*(32+x)]=(ushort)(k+3);
        }
        data=Geometry;
        int p=0;
        for(int i=0;i<2884;i+=2){
            int v=data[i]|(data[i+1]<<8);
            p+=v>>9;
            if((v&511)!=0)cell[p]=(ushort)(2884+24*(v&511));
        }
    }

    // Final full-size test: at a common centre only complementary halves fit.
    // Distinct integer centres have disjoint cube interiors.
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private static bool Build(ulong q,bool validate)
    {
        current=q;
        Array.Clear(layer,0,192);
        int o=1, p=Bias;
        for(int i=0;i<n;i++){
            int a=p&63,b=64+((p>>8)&63),c=128+((p>>16)&63),d=Info[o];
            if(validate){
                uint same=layer[a]&layer[b]&layer[c];
                if(same!=0 && ((same&(same-1))!=0 || ((Info[face[BitOperations.TrailingZeroCount(same)]]^d)&15)!=3))return false;
            }
            uint m=1u<<i;
            layer[a]|=m;layer[b]|=m;layer[c]|=m;
            pos[i]=p;face[i]=o;
            p+=Step[o];o=Next[(o<<2)+(int)(q&3)];q>>=2;
        }
        return true;
    }

    // A bit of the result prohibits one continuous quarter arc. The
    // shorter side supplies the outer loop, the other a bit set per slab.
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private static int Blocked(int i,uint left,uint right,int delta=0)
    {
        int f=Info[face[i]],axis=((f>>12)&15)/6,s=axis*8;
        int u=((axis+1)%3)*8,v=((axis+2)%3)*8,normalShift=axis*4;
        bool reverse=(f&65536)!=0;
        bool swap=BitOperations.PopCount(left)<BitOperations.PopCount(right);
        ulong span=0;
        if(swap){
            uint tmp=left;left=right;right=tmp;reverse=!reverse;
        }
        int origin=pos[i],hit=0,stop=Stop[reverse?(4-delta)&3:delta];
        while(right!=0){
            int j=swap?31-BitOperations.LeadingZeroCount(right):BitOperations.TrailingZeroCount(right);
            right^=1u<<j;
            uint m=left&layer[(axis<<6)+((pos[j]>>s)&63)];
            if(m==0)continue;
            int bj=((pos[j]|Pad)-origin)^Bias;
            int b=polar[((bj>>u)&63)|(((bj>>v)&63)<<6)];
            if(b==0)continue;
            int db=Rot[4*((Info[face[j]]>>normalShift)&15)+(b&3)];
            while(m!=0){
                int k=swap?BitOperations.TrailingZeroCount(m):31-BitOperations.LeadingZeroCount(m);
                m^=1u<<k;
                int ak=((pos[k]|Pad)-origin)^Bias;
                int a=polar[((ak>>u)&63)|(((ak>>v)&63)<<6)];
                if(a==0)continue;
                int pair=100*(a>>2)+(b>>2)-101;
                int p=cell[pair]; if(p==0)continue;
                int da=Rot[4*((Info[face[k]]>>normalShift)&15)+(a&3)];
                p+=2*da;
                int row=data[p]|(data[p+1]<<8);
                int arcs=(data[11140+row+(db>>1)]>>((db&1)*4))&15;
                int bits=(arcs*17>>((a-b)&3))&15;
                if((bits&~hit)==0)continue;
                hit|=bits;
                ulong uj=1UL<<(2*j),vk=1UL<<(2*k);
                span|=swap?vk-uj:uj-vk;
                if((stop&(1<<hit))!=0){
                    // The collected contacts already rule out both ways
                    // of reaching this destination (or both departures if
                    // delta=0). Outside turns preserve each witness rigidly.
                    witness[i]=span;pattern[i]=current;
                    int result=reverse?Flip[hit]:hit;
                    certified[i]=(byte)result;
                    return result;
                }
            }
        }
        return reverse?Flip[hit]:hit;
    }

    private static int Blocked(int i,int delta=0)
    {
        ulong key=witness[i];
        int hit=certified[i];
        if(key!=0 && ((current^pattern[i])&key)==0 && (Stop[delta]&(1<<hit))!=0)return hit;
        uint p=(2u<<i)-1;
        return Blocked(i,p,last^p,delta);
    }

    // Updating only the shorter side is equivalent to holding the first
    // link fixed, up to a single rigid rotation of the whole shape.
    // Residues modulo 64 are exact for this purpose: no axial difference
    // exceeds 31. The byte lanes keep subtraction carries independent.
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private static void Turn(int i,int delta)
    {
        int f=Info[face[i]],axis=((f>>12)&15)/6;
        int bu=(axis+1)%3,bv=(axis+2)%3,u=bu*8,v=bv*8;
        int begin=i+1,end=n,d=(f&65536)!=0?-delta:delta;
        if(begin<n-begin){end=begin;begin=0;d=-d;}
        d&=3;
        bool odd=(d&1)!=0;
        int su=odd?v:u,sv=odd?u:v;
        int m=d==3?1:-1,k=d==1?1:-1;
        int orig=pos[i];
        int addU=((orig>>u)&63)-m*((orig>>su)&63);
        int addV=((orig>>v)&63)-k*((orig>>sv)&63);
        int baseTwist=(axis*4+d)*24, ma=63<<(axis*8);
        int lu=64*bu,lv=64*bv;
        for(int j=begin;j<end;j++){
            int p=pos[j],a=(p>>u)&63,b=(p>>v)&63;
            int x=(addU+m*((p>>su)&63))&63;
            int y=(addV+k*((p>>sv)&63))&63;
            uint bit=1u<<j;
            layer[lu+a]&=~bit;layer[lv+b]&=~bit;
            layer[lu+x]|=bit;layer[lv+y]|=bit;
            pos[j]=(p&ma)|(x<<u)|(y<<v);
            face[j]=Twist[baseTwist+face[j]];
        }
        int sh=i*2,before=(int)(current>>sh)&3;
        current^=(ulong)(before^((before+delta)&3))<<sh;
    }

    private static byte[] direct=new byte[48];
    private const ulong LowBits=0x5555555555555555UL;
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int Outer(ulong pending)
    {
        int l=BitOperations.TrailingZeroCount(pending);
        int r=63-BitOperations.LeadingZeroCount(pending);
        return (l+r<=2*n-4?l:r)>>1;
    }
    // Necessary lower bound = number of nonzero joints. If a legal
    // disassembly attains it, it is optimal. No search structure needed.
    private static int Greedy(ulong q)
    {
        int depth=0;
        while(q!=0){
            bool advanced=false;
            ulong pending=(q|q>>1)&LowBits;
            for(int t=0;pending!=0;t++){
                int i=n<=10 ? (n-2)/2 + ((t&1)!=0 ? (t+1)/2 : -t/2) : BitOperations.TrailingZeroCount(pending)>>1;
                int v=(int)(q>>(2*i))&3;
                if(v==0)continue;
                pending^=1UL<<(2*i);
                int d=Way[16*(4-v)+Blocked(i,4-v)];
                if(d==0)continue;
                direct[depth++]=(byte)(8*i+3-d);
                q^=(ulong)v<<(2*i);
                if(q!=0)Turn(i,d);
                advanced=true;
                break;
            }
            if(!advanced)return -1;
        }
        return depth;
    }

    // A completely locked non-straight interval cannot be freed by
    // turning any exterior hinge. A mobile hinge splits this test.
    private static bool Locked(ulong q,int l,int r)
    {
        if(r-l<=2 || ((q>>(2*l))&((1UL<<(2*(r-l)))-1))==0)return false;
        uint start=(1u<<l)-1,end=(uint)((1UL<<(r+1))-1);
        for(int t=0;t<r-l;t++){
            int i=(t&1)==0?l+(t>>1):r-1-(t>>1);
            uint p=(2u<<i)-1;
            if((Blocked(i,p^start,p^end)&9)!=9)return Locked(q,l,i)||Locked(q,i+1,r);
        }
        return true;
    }

    private static ulong[] state;
    private static int[] slot,prev,qlink;
    private static byte[] move;
    private static int size,count,found;
    private static int Hash(ulong x)
    {
        x=(x^(x>>31))*0x9e3779b97f4a7c15UL;
        return (int)(x^(x>>32))&(size-1);
    }
    private static bool Seen(ulong q)
    {
        int h=Hash(q);
        while(slot[h]!=0){
            if(state[slot[h]]==q)return true;
            h=(h+1)&(size-1);
        }
        return false;
    }
    private static void Grow()
    {
        size=size==0?1024:2*size;
        int n1=(size>>1)+1;
        Array.Resize(ref state,n1);Array.Resize(ref prev,n1);Array.Resize(ref move,n1);
        slot=new int[size];
        Array.Resize(ref qlink,n1);
        for(int i=1;i<=count;i++){
            int h=Hash(state[i]);while(slot[h]!=0)h=(h+1)&(size-1);
            slot[h]=i;
        }
    }

    // Dijkstra on reweighted edges: edge cost = 1 + h(next)-h(now),
    // h = nonzero joints. Zero-cost edges strictly decrease h, so a
    // recursive closure is at most 31 deep. A failed child applies its
    // inverse turn to restore the parent, up to a global rigid rotation.
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private static bool Close(ulong q,int parent,int action)
    {
        if(suffixCap!=0 && count>=suffixCap){abortedSuffix=true;return true;}
        if(count==size/2)Grow();
        int h=Hash(q);
        while(slot[h]!=0){
            if(state[slot[h]]==q)return false;
            h=(h+1)&(size-1);
        }
        int id=slot[h]=++count;
        state[id]=q;prev[id]=parent;move[id]=(byte)action;
        if(q==0){found=id;return true;}
        if(parent!=0)Turn(action>>3,3-(action&7));
        ulong pending=(q|q>>1)&LowBits;
        for(int t=0;pending!=0;t++){
            int i=n<=10 ? (n-2)/2 + ((t&1)!=0 ? (t+1)/2 : -t/2) : BitOperations.TrailingZeroCount(pending)>>1;
            int v=(int)(q>>(2*i))&3;
            if(v==0)continue;
            pending^=1UL<<(2*i);
            if(Seen(q^((ulong)v<<(2*i))))continue;
            int d=Way[16*(4-v)+Blocked(i,4-v)];
            if(d==0)continue;
            if(Close(q^((ulong)v<<(2*i)),id,i*8+3-d))return true;
        }
        if(parent!=0)Turn(action>>3,(action&7)-3);
        return false;
    }
    // A nonzero -> nonzero turn costs 1. A zero -> nonzero turn costs 2.
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private static bool ExpandDetours(int id,bool zeros)
    {
        ulong q=state[id];Build(q,false);
        for(int i=0;i<n-1;i++){
            int sh=2*i,v=(int)(q>>sh)&3;
            if((v==0)!=zeros)continue;
            int m=-1;
            for(int w=1;w<=3;w++){
                if(w==v)continue;
                ulong next=q^((ulong)(v^w)<<sh);
                if(Seen(next))continue;
                if(m<0)m=Blocked(i);
                int d=Way[16*((w-v)&3)+m];
                if(d!=0&&Close(next,id,i*8+3-d))return true;
            }
        }
        return false;
    }

    // Only reorders pushes of the same reduced distance. Among those,
    // start with fewer nonzero joints, i.e. closer to the straight snake.
    private static bool ExpandLayer(int a,int b,int end)
    {
        Span<int> head=stackalloc int[64];
        head.Clear();
        uint active=0;
        for(int i=a;i<end;i++){
            ulong q=state[i];
            int h=BitOperations.PopCount((q|(q>>1))&0x5555555555555555UL);
            if(i<b){
                qlink[i]=head[h];head[h]=i;
            }else{
                qlink[i]=head[32+h];head[32+h]=i;
            }
            active|=1u<<h;
        }
        while(active!=0){
            int h=BitOperations.TrailingZeroCount(active);
            active&=active-1;
            int x=head[h],y=head[h+32];
            while((x|y)!=0){
                if(y!=0){if(ExpandDetours(y,false))return true;y=qlink[y];}
                if(x!=0){if(ExpandDetours(x,true))return true;x=qlink[x];}
            }
        }
        return false;
    }
    private static bool Exact(ulong q)
    {
        count=0;
        if(size!=0)Array.Clear(slot,0,size);
        if(Locked(q,0,n-1))return false;
        if(Close(q,0,0))return true;
        int a=1,b=1;
        while(a<=count){
            int end=count+1;
            // Two sources for this layer: a +1 move from the most recent
            // closure or a +2 move from the preceding closure.
            if(ExpandLayer(a,b,end))return true;
            a=b;b=end;
        }
        return false;
    }
    private static byte[] output=new byte[49152];
    private static int ptr;
    private static void Number(int x)
    {
        if(x>=10)Number(x/10);
        output[ptr++]=(byte)(48+x%10);
    }
    private static void Command(int m)
    {
        int i=m>>3,d=(m&7)-3;
        Number(1+((i+1)>>1));
        if((i&1)==0)output[ptr++]=82;else{output[ptr++]=76;d=-d;}
        if(d<0){output[ptr++]=45;d=-d;}
        output[ptr++]=(byte)(48+d);output[ptr++]=10;
    }
    // A subchain whose bent joints cannot reach zero requires at least
    // one detour inside that subchain. If not even the first quarter turn
    // is possible for any bent joint, at least one straight joint must
    // turn away from zero, adding 2 moves to the lower bound. External
    // turns only move this subchain rigidly. Split at any locally mobile
    // bent joint; an interval containing it cannot supply a certificate.
    private static ulong Pinned(ulong nonzero,int l,int r,bool quarter)
    {
        if(nonzero==0 || r-l<=2)return 0;
        uint start=(1u<<l)-1,end=(uint)((1UL<<(r+1))-1);
        for(ulong m=nonzero;m!=0;m&=m-1){
            int b=BitOperations.TrailingZeroCount(m),i=b>>1;
            uint p=(2u<<i)-1;
            int delta=quarter?0:4-((int)(current>>b)&3);
            int arcs=Blocked(i,p^start,p^end,delta);
            if((Stop[delta]&(1<<arcs))!=0)continue;
            ulong x=1UL<<b;
            ulong first=Pinned(nonzero&(x-1),l,i,quarter);
            if(first!=0)return first;
            return Pinned(nonzero&~(2*x-1),i+1,r,quarter);
        }
        return (((1UL<<(2*r))-1)^((1UL<<(2*l))-1))&LowBits;
    }

    // Only accept a greedy continuation that meets the certified bound.
    // Try the certificate-implied detour first, then clear each bent joint
    // once. False negatives revert to the complete shortest-path search.
    private static int Release(ulong q)
    {
        ulong nz=(q|(q>>1))&LowBits;
        ulong choices=Pinned(nz,0,n-1,true);
        provenZero=choices!=0;
        if(!provenZero)choices=Pinned(nz,0,n-1,false);
        proven=choices;choices&=provenZero?~nz:nz;
        while(choices!=0){
            int b=BitOperations.TrailingZeroCount(choices),i=b>>1;
            choices&=choices-1;
            int blocked=Blocked(i);
            int v=(int)(q>>b)&3;
            for(int w=1;w<=3;w++){
                int d=Way[16*((w-v)&3)+blocked];
                if(d==0)continue;
                ulong child=q^((ulong)(v^w)<<b);
                Build(child,false);
                int depth=Greedy(child);
                if(depth>=0){
                    Array.Copy(direct,0,direct,1,depth);
                    direct[0]=(byte)(8*i+3-d);
                    return depth+1;
                }
                Build(q,false);
            }
        }
        return -1;
    }

    private static ulong proven;
    private static bool provenZero,abortedSuffix;
    private static int suffixCap;
    private static readonly byte[] savedPrefix=new byte[32];

    // Clearing a legal prefix of bent hinges costs no extra moves. If one
    // detour then lets the remaining shape straighten, and the original
    // pin proves that this detour cost is necessary, the result is optimal.
    private static int FinishSuffix(ulong source,ulong dead,int prefix)
    {
        if(proven==0 || prefix<1 || ((source^dead)&(proven*3))!=0)return -1;
        ulong nz=(dead|dead>>1)&LowBits;
        ulong opts=proven&(provenZero?~nz:nz);
        if(opts==0)return -1;
        count=0;if(size!=0)Array.Clear(slot,0,size);
        Build(dead,false);suffixCap=128;abortedSuffix=false;
        while(opts!=0){
            int b=BitOperations.TrailingZeroCount(opts),i=b>>1,v=(int)(dead>>b)&3;
            opts&=opts-1;
            int arcs=Blocked(i);
            for(int w=1;w<=3;w++){
                int d=Way[16*((w-v)&3)+arcs];
                if(d==0)continue;
                ulong next=dead^((ulong)(v^w)<<b);
                Turn(i,d);
                if(Close(next,0,0)){
                    suffixCap=0;
                    if(abortedSuffix){Build(source,false);return -1;}
                    int len=prefix+1;
                    for(int j=found;prev[j]!=0;j=prev[j])len++;
                    if(direct.Length<len)Array.Resize(ref direct,len);
                    Array.Copy(savedPrefix,direct,prefix);
                    direct[prefix]=(byte)(i*8+3-d);
                    for(int j=found,k=len;prev[j]!=0;j=prev[j])direct[--k]=move[j];
                    return len;
                }
                Turn(i,-d);
            }
        }
        suffixCap=0;Build(source,false);
        return -1;
    }


    private static void Solve(ulong q)
    {
        last=uint.MaxValue>>(32-n);
        Array.Clear(witness,0,n);
        if(ptr+240>output.Length)Array.Resize(ref output,output.Length*2);
        if(q==0){output[ptr++]=48;output[ptr++]=10;return;}
        if(Build(q,true)){
            if(data==null)Init();
            int depth=Greedy(q);
            if(depth<0){
                ulong dead=current,t=q^dead;
                int prefix=BitOperations.PopCount((t|t>>1)&LowBits);
                if(prefix!=0){Array.Copy(direct,savedPrefix,prefix);Build(q,false);}
                depth=Release(q);
                if(depth<0)depth=FinishSuffix(q,dead,prefix);
            }
            if(depth>=0){
                Number(depth);output[ptr++]=10;
                while(depth!=0)Command(direct[--depth]);
                return;
            }
            // Release restores q on failure, including when no trial was legal.
            if(Exact(q)){
                int len=0;
                for(int j=found;prev[j]!=0;j=prev[j])len++;
                if(ptr+len*6+16>output.Length)Array.Resize(ref output,ptr+len*6+1024);
                Number(len);output[ptr++]=10;
                for(int j=found;prev[j]!=0;j=prev[j])Command(move[j]);
                return;
            }
        }
        foreach(char ch in "IMPOSSIBLE\n")output[ptr++]=(byte)ch;
    }
    // Linux standard streams only. No native solver or executable data.
    [DllImport("libc", EntryPoint="read", SetLastError=true)]
    private static extern nint Read(int fd, ref byte dst, nuint count);
    [DllImport("libc", EntryPoint="write", SetLastError=true)]
    private static extern nint Write(int fd, ref byte src, nuint count);
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int StandardRead(byte[] input)
    {
        var stdin=System.Console.OpenStandardInput();
        int n=0,k;
        while(n<input.Length-1 && (k=stdin.Read(input,n,input.Length-1-n))>0)n+=k;
        return n;
    }
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void StandardWrite() => System.Console.OpenStandardOutput().Write(output,0,ptr);

    private static void Main()
    {
        byte[] input=new byte[16384];
        int used=0,nread;
        if(!OperatingSystem.IsLinux())used=StandardRead(input);
        else while(used<input.Length-1){
            nread=(int)Read(0,ref input[used],(nuint)(input.Length-1-used));
            if(nread>0)used+=nread;
            else if(nread==0 || Marshal.GetLastPInvokeError()!=4)break;
        }
#if VERIFY_GEOMETRY
        Init();
        // Optional offline audit: derive every stored arc mask independently.
        for(int x=0;x<=9;x++)for(int y=0;y<=9;y++)for(int z=0;z<=9;z++)for(int w=0;w<=9;w++){
            if((x==0&&y!=0)||(z==0&&w!=0))continue;
            if(x+y+z+w>30||Math.Max(x,y)+Math.Max(z,w)>16)continue;
            if(Math.Abs(Math.Sqrt(x*x+y*y)-Math.Sqrt(z*z+w*w))>1.226)continue;
            int k=cell[1000*x+100*y+10*z+w];
            for(int i=0;i<12;i++)for(int j=0;j<12;j++){
                int r=k==0?0:(data[k+2*i]|(data[k+2*i+1]<<8));
                int want=(data[11140+r+(j>>1)]>>((j&1)*4))&15;
                if(want!=Polygon.Mask(x,y,z,w,i,j))throw new Exception("arc mismatch");
            }
        }
#endif
        int at=0,t=0;
        while(at<used&&input[at]<=32)at++;
        while(input[at]>32)t=t*10+input[at++]-48;
        while(t-->0){
            while(at<used&&input[at]<=32)at++;
            n=0;
            while(input[at]>32)n=n*10+input[at++]-48;
            ulong q=0;
            if(n>1){
                while(at<used&&input[at]<=32)at++;
                for(int i=0;i<n-1;i++)q|=(ulong)(input[at++]-48)<<(i*2);
            }
            Solve(q);
        }
        if(!OperatingSystem.IsLinux()){StandardWrite();return;}
        for(int off=0;off<ptr;){
            int k=(int)Write(1,ref output[off],(nuint)(ptr-off));
            if(k>0)off+=k;
            else if(k==0||Marshal.GetLastPInvokeError()!=4)return;
        }
    }
    // Pure geometric data, not code. For each canonical pair of planar
    // displacements: a 12x12 matrix of 4-bit forbidden-arc masks, with
    // duplicate matrices and rows shared. No target configurations stored.
    // Deterministic reconstruction: project the Minkowski difference of
    // shrunk prisms onto the common-height plane. Each polygon support gap
    // on a 45-degree interval is c+u*cos(t)+v*sin(t); intersect its strict
    // quadratic inequalities in tan(t/2). Rows contain packed low nibble first.
    // Data: [delta-key:7 | matrix:9], 12 little-endian row offsets per matrix,
    // and finally the six bytes per row. Verify by defining VERIFY_GEOMETRY below.
    private static readonly byte[] Geometry={
        1,0,2,20,0,254,0,254,0,254,0,254,0,254,0,254,0,254,3,202,4,20,5,2,6,198,7,2,8,2,9,16,10,2,11,180,12,2,8,2,13,14,14,2,15,2,9,16,
        10,2,11,162,12,2,16,2,11,14,17,2,18,2,13,14,14,2,19,2,20,2,21,14,22,2,23,144,12,2,24,2,25,16,26,2,27,14,25,2,14,2,28,2,13,12,14,2,
        29,2,28,2,30,14,31,2,32,126,12,2,33,2,34,16,26,2,35,16,14,2,15,2,36,12,34,2,14,2,15,2,13,12,14,2,29,2,15,2,37,14,38,2,39,108,12,2,
        40,18,26,2,41,16,42,2,15,2,41,14,34,2,18,2,43,12,40,2,13,2,19,2,44,2,13,10,14,2,29,2,15,2,45,14,46,94,47,18,26,2,42,18,48,2,40,16,
        14,2,49,2,40,14,14,2,15,2,50,12,13,2,14,2,15,2,13,10,51,2,29,2,48,2,52,2,53,12,46,76,54,18,26,2,42,18,26,2,55,16,14,2,56,2,57,14,
        14,2,15,2,58,14,14,2,59,2,60,12,13,2,14,2,15,2,51,10,51,2,29,2,29,2,61,2,62,126,25,20,40,18,14,2,63,14,25,2,14,2,15,2,64,68,65,2,
        4,16,66,2,67,2,68,178,69,2,8,2,70,14,71,2,67,2,9,16,10,2,72,162,73,2,74,14,74,2,75,2,8,2,14,14,76,2,10,2,77,162,78,2,11,16,12,2,
        8,2,74,12,79,2,14,2,80,2,29,14,81,2,10,2,82,144,83,2,11,16,12,2,8,2,11,14,17,2,84,2,85,12,13,2,14,2,84,2,86,2,87,12,88,2,10,2,
        82,126,89,2,11,16,12,2,8,2,90,14,91,2,18,2,11,14,79,2,76,2,92,2,13,10,13,2,14,2,19,2,93,2,94,12,9,2,10,2,82,108,95,2,11,16,12,2,
        96,2,91,16,18,2,40,16,14,2,10,2,11,12,79,2,14,2,15,2,13,10,13,2,14,2,19,2,10,2,9,12,97,2,98,2,82,90,99,2,100,16,12,2,101,2,91,16,
        26,2,11,16,14,2,102,2,11,14,17,2,15,2,103,12,79,2,14,2,15,2,13,10,13,2,14,2,29,2,104,2,9,12,105,2,106,2,82,72,107,18,12,2,25,18,26,2,
        108,16,14,2,15,2,109,16,18,2,110,14,109,2,76,2,10,2,111,10,25,2,14,2,19,2,10,2,13,8,13,2,14,2,29,2,15,2,40,146,40,18,14,2,40,16,14,2,
        15,2,64,70,65,2,64,16,69,2,67,2,4,14,66,2,67,2,68,160,69,2,112,2,68,14,113,2,114,2,70,14,71,2,115,2,116,2,117,14,118,2,119,144,78,2,68,16,
        69,2,8,2,74,12,120,2,71,2,121,2,122,14,81,2,10,2,123,142,69,2,124,2,125,16,73,2,126,2,127,12,128,2,75,2,8,2,14,12,14,2,76,2,10,2,9,14,
        129,2,130,2,131,124,69,2,132,2,133,16,134,2,11,16,12,2,8,2,135,10,136,2,137,2,14,2,28,2,14,12,14,2,19,2,10,2,138,14,53,2,72,108,139,2,77,18,
        134,2,11,16,12,2,8,2,11,14,17,2,140,2,74,10,74,2,79,2,14,2,140,2,29,12,29,2,19,2,10,2,72,106,139,2,77,18,134,2,11,16,12,2,8,2,141,14,
        17,2,18,2,11,14,17,2,76,2,142,2,74,8,74,2,79,2,14,2,19,2,143,2,29,10,29,2,19,2,10,2,144,88,139,2,82,18,78,2,11,16,12,2,8,2,91,16,
        18,2,40,16,76,2,10,2,11,12,79,2,76,2,10,2,74,8,145,2,13,2,14,2,19,2,10,2,29,10,29,2,81,2,10,2,82,70,82,20,11,18,12,2,91,18,18,2,
        55,16,14,2,10,2,58,14,14,2,15,2,11,12,79,2,14,2,15,2,85,8,13,2,13,2,14,2,19,2,10,2,11,144,146,18,17,2,11,16,17,2,48,2,147,72,65,2,
        148,18,149,2,150,14,151,2,69,2,152,2,4,12,66,2,149,2,153,2,154,140,69,2,155,2,156,16,65,2,157,14,156,2,69,2,158,2,70,12,71,2,66,2,158,2,159,14,
        160,2,148,126,83,2,68,16,69,2,8,2,68,14,113,2,161,2,85,12,70,2,71,2,161,2,162,2,87,12,88,2,10,2,131,124,69,2,132,2,133,16,114,2,68,16,69,2,
        8,2,163,10,136,2,137,2,71,2,158,2,14,12,14,2,164,2,10,2,165,14,53,2,72,108,83,2,166,16,113,2,89,2,131,16,73,2,167,2,168,12,136,2,75,2,8,2,
        74,10,74,2,17,2,76,2,10,2,87,12,88,2,9,2,169,2,77,106,89,2,170,16,69,2,8,2,171,16,73,2,11,16,12,2,8,2,172,12,173,2,14,2,10,2,6,10,
        79,2,14,2,76,2,10,2,9,12,9,2,10,2,69,90,174,2,68,16,69,2,175,2,77,16,134,2,11,16,12,2,8,2,11,14,17,2,176,2,11,12,79,2,14,2,177,2,
        13,10,14,2,14,2,19,2,10,2,9,12,178,2,179,2,180,70,69,2,181,2,182,16,69,2,77,18,134,2,11,16,12,2,8,2,11,14,17,2,48,2,11,14,17,2,183,2,
        184,2,185,8,186,2,79,2,14,2,48,2,187,2,14,8,14,2,14,2,19,2,10,2,188,12,189,2,190,54,72,20,77,20,11,18,12,2,191,16,17,2,18,2,192,14,25,2,
        76,2,193,2,11,12,17,2,76,2,10,2,194,6,195,2,74,2,79,2,14,2,19,2,196,2,40,162,40,18,14,2,197,74,65,2,198,18,65,2,64,16,69,2,67,2,199,12,
        198,2,69,2,67,2,4,12,66,2,66,2,67,2,200,122,69,2,201,2,202,16,65,2,203,16,69,2,67,2,204,12,202,2,69,2,67,2,70,12,71,2,66,2,67,2,205,14,
        206,2,148,108,89,2,68,16,69,2,8,2,207,14,119,2,114,2,68,14,208,2,73,2,209,2,70,10,70,2,71,2,115,2,210,2,94,12,9,2,10,2,72,106,65,2,119,18,
        114,2,68,16,69,2,8,2,68,14,113,2,211,2,74,10,74,2,120,2,71,2,211,2,122,12,122,2,164,2,10,2,119,106,89,2,212,16,69,2,8,2,171,16,73,2,68,16,
        69,2,8,2,213,12,173,2,71,2,8,2,6,10,120,2,14,2,76,2,10,2,9,12,9,2,10,2,214,88,69,2,215,2,72,16,73,2,113,18,89,2,68,16,73,2,8,2,
        11,14,75,2,8,2,216,10,74,2,17,2,76,2,10,2,14,10,14,2,76,2,9,2,10,2,217,12,218,2,72,72,69,2,72,18,219,2,220,16,113,2,174,2,221,16,73,2,
        222,2,11,14,12,2,8,2,223,12,224,2,14,2,10,2,74,8,74,2,74,2,17,2,76,2,10,2,14,10,14,2,225,2,178,2,226,2,72,68,78,2,77,18,89,2,68,16,
        69,2,8,2,144,16,73,2,11,16,12,2,8,2,11,14,17,2,80,2,11,12,145,2,14,2,80,2,74,8,74,2,79,2,14,2,76,2,10,2,227,10,81,2,9,2,10,2,
        68,90,77,20,11,18,12,2,11,16,17,2,84,2,11,14,17,2,48,2,86,2,11,10,79,2,14,2,84,2,86,2,228,160,229,18,17,2,230,76,65,2,231,18,65,2,232,16,
        148,2,67,2,233,14,198,2,5,2,234,12,231,2,151,2,5,2,4,12,66,2,66,2,67,2,235,104,69,2,64,18,65,2,236,16,148,2,67,2,236,14,202,2,114,2,237,12,
        64,2,151,2,115,2,238,2,70,10,71,2,66,2,67,2,239,14,148,92,240,2,68,16,69,2,241,2,119,16,114,2,64,16,69,2,8,2,68,12,208,2,69,2,67,2,70,10,
        70,2,71,2,115,2,8,2,9,12,242,2,243,2,72,88,65,2,119,18,114,2,68,16,69,2,8,2,244,14,113,2,114,2,68,14,113,2,73,2,245,2,74,8,74,2,120,2,
        71,2,115,2,246,2,122,10,122,2,164,2,10,2,69,88,247,2,68,16,69,2,248,2,119,16,114,2,68,16,69,2,8,2,68,14,113,2,249,2,11,12,120,2,71,2,250,2,
        70,10,14,2,14,2,164,2,10,2,9,12,251,2,252,2,72,70,69,2,72,18,219,2,253,16,113,2,247,2,254,16,73,2,255,2,68,14,69,2,8,2,0,13,1,3,71,2,
        8,2,74,8,74,2,74,2,17,2,76,2,10,2,14,10,14,2,225,2,251,2,2,3,3,69,89,2,113,18,89,2,68,16,69,2,4,3,5,17,78,2,68,16,73,2,8,2,
        11,14,75,2,8,2,11,12,6,3,76,2,10,2,74,8,7,3,17,2,14,2,81,2,10,2,9,10,9,2,9,2,8,3,69,52,68,18,69,2,72,18,73,2,9,17,113,2,
        89,2,125,16,73,2,10,3,11,14,75,2,8,2,11,13,128,2,12,3,10,2,11,10,74,2,17,2,76,2,10,2,14,8,14,2,14,2,76,2,9,2,13,3,14,107,133,20,
        11,18,12,2,11,16,17,2,15,3,16,13,137,2,14,2,15,3,11,180,17,79,65,2,64,18,65,2,148,18,67,2,64,16,65,2,64,16,69,2,67,2,18,11,64,2,151,2,
        66,2,67,2,4,10,66,2,66,2,67,2,19,89,20,19,65,2,148,18,21,3,64,16,69,2,22,3,64,14,69,2,67,2,23,13,151,2,69,2,67,2,70,10,4,2,66,2,
        21,3,24,3,53,12,148,74,25,3,26,17,69,2,27,3,119,16,65,2,68,16,69,2,28,3,68,14,113,2,67,2,29,13,208,2,69,2,67,2,70,10,70,2,71,2,66,2,
        30,3,9,12,31,3,32,3,144,70,65,2,148,18,78,2,68,16,69,2,8,2,119,16,114,2,64,16,73,2,8,2,68,12,208,2,73,2,8,2,74,8,145,2,70,2,71,2,
        115,2,8,2,122,10,122,2,81,2,10,2,33,69,69,2,34,3,35,17,69,2,119,18,114,2,68,16,69,2,8,2,68,14,113,2,21,3,68,14,113,2,36,3,37,3,38,9,
        39,3,120,2,71,2,21,3,40,3,14,8,14,2,14,2,164,2,10,2,41,13,42,3,72,54,78,2,119,18,89,2,68,16,69,2,8,2,144,16,73,2,68,16,69,2,8,2,
        68,14,113,2,121,2,11,12,145,2,71,2,121,2,74,8,74,2,120,2,14,2,76,2,10,2,227,10,81,2,9,2,10,2,69,52,68,18,69,2,72,18,73,2,43,17,113,2,
        89,2,125,16,73,2,44,3,68,14,45,3,8,2,46,13,128,2,75,2,8,2,11,10,74,2,17,2,76,2,10,2,14,8,14,2,14,2,76,2,9,2,47,3,72,48,72,20,
        144,20,68,18,69,2,144,18,73,2,68,16,73,2,8,2,11,14,75,2,8,2,11,12,145,2,76,2,10,2,48,7,74,2,74,2,145,2,14,2,76,2,10,2,166,124,49,21,
        11,18,75,2,168,14,50,3,12,3,0,254,236,6,19,3,64,18,65,2,148,18,149,2,64,16,69,2,51,3,52,15,69,2,67,2,64,14,69,2,67,2,236,10,64,2,151,2,
        69,2,67,2,4,10,53,3,66,2,149,2,54,3,19,69,55,19,65,2,148,18,65,2,56,17,69,2,57,3,58,15,69,2,67,2,59,15,69,2,60,3,61,13,151,2,69,2,
        67,2,62,11,4,2,66,2,66,2,63,3,148,68,64,19,69,2,156,18,65,2,65,17,69,2,67,2,66,17,114,2,67,15,66,3,73,2,8,2,68,11,156,2,69,2,115,2,
        8,2,70,8,70,2,71,2,66,2,67,2,148,68,148,20,68,18,69,2,119,18,114,2,56,17,69,2,8,2,59,15,69,2,67,2,68,12,208,2,69,2,67,2,85,8,70,2,
        70,2,71,2,115,2,8,2,69,67,72,20,119,20,68,18,69,2,70,17,113,2,114,2,71,15,156,2,73,2,72,3,68,12,113,2,73,2,8,2,73,7,74,3,74,2,120,2,
        71,2,115,2,75,3,68,104,119,20,68,18,69,2,68,16,113,2,161,2,68,14,113,2,21,3,162,2,11,10,120,2,71,2,161,2,162,2,76,123,133,20,68,18,69,2,68,16,
        113,2,77,3,78,13,137,2,71,2,77,3,166,142,49,21,68,18,45,3,168,14,50,3,75,2,0,254,0,254,79,13,80,21,64,18,69,2,81,15,80,3,69,2,82,3,83,141,
        156,20,64,18,69,2,84,15,156,2,69,2,67,2,64,160,64,18,69,2,64,16,69,2,67,2,68,160,85,19,113,2,68,16,113,2,21,3,64,180,64,18,69,2,86,181,87,19,
        113,2,68,200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,6,0,6,0,6,0,6,0,6,0,6,0,6,0,6,0,6,0,
        6,0,6,0,12,0,12,0,18,0,18,0,24,0,30,0,24,0,30,0,36,0,42,0,48,0,54,0,60,0,60,0,60,0,60,0,66,0,0,0,66,0,0,0,66,0,66,0,
        0,0,0,0,72,0,78,0,84,0,90,0,96,0,102,0,108,0,114,0,120,0,126,0,132,0,138,0,144,0,144,0,144,0,144,0,150,0,144,0,156,0,144,0,162,0,162,0,
        144,0,144,0,168,0,168,0,174,0,180,0,168,0,174,0,168,0,180,0,168,0,168,0,168,0,186,0,72,0,78,0,84,0,90,0,192,0,198,0,204,0,210,0,216,0,126,0,
        132,0,216,0,150,0,156,0,162,0,162,0,150,0,162,0,156,0,162,0,0,0,162,0,162,0,162,0,222,0,228,0,168,0,168,0,222,0,168,0,228,0,168,0,0,0,168,0,
        168,0,168,0,234,0,240,0,246,0,246,0,234,0,246,0,240,0,246,0,0,0,246,0,246,0,246,0,252,0,252,0,2,1,8,1,252,0,2,1,252,0,8,1,252,0,252,0,
        252,0,0,0,72,0,78,0,84,0,90,0,192,0,198,0,204,0,210,0,14,1,126,0,132,0,20,1,168,0,168,0,174,0,180,0,168,0,168,0,168,0,168,0,168,0,168,0,
        168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,234,0,240,0,246,0,246,0,246,0,246,0,246,0,246,0,246,0,246,0,
        246,0,246,0,26,1,32,1,38,1,44,1,50,1,38,1,56,1,44,1,0,0,62,1,68,1,162,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,
        168,0,252,0,74,1,80,1,168,0,168,0,168,0,168,0,168,0,168,0,246,0,168,0,168,0,168,0,222,0,228,0,168,0,168,0,168,0,168,0,168,0,168,0,246,0,168,0,
        168,0,168,0,0,0,0,0,234,0,240,0,86,1,92,1,98,1,92,1,0,0,92,1,104,1,92,1,110,1,116,1,168,0,168,0,122,1,222,0,128,1,228,0,0,0,168,0,
        134,1,168,0,86,1,98,1,140,1,146,1,152,1,140,1,158,1,146,1,0,0,164,1,170,1,246,0,176,1,182,1,188,1,194,1,2,1,200,1,8,1,206,1,252,0,212,1,
        218,1,0,0,0,0,0,0,224,1,230,1,236,1,242,1,248,1,242,1,0,0,68,1,0,0,254,1,168,0,168,0,2,1,8,1,168,0,168,0,168,0,168,0,168,0,168,0,
        168,0,252,0,74,1,80,1,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,4,2,10,2,188,1,194,1,2,1,16,2,8,1,22,2,252,0,28,2,
        34,2,0,0,234,0,240,0,246,0,246,0,234,0,246,0,240,0,246,0,40,2,246,0,246,0,246,0,222,0,228,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,
        168,0,168,0,46,2,52,2,122,1,128,1,152,1,134,1,158,1,134,1,0,0,134,1,58,2,64,2,0,0,0,0,70,2,76,2,46,2,58,2,52,2,58,2,0,0,170,1,
        0,0,134,1,200,1,206,1,0,0,0,0,82,2,88,2,82,2,94,2,212,1,0,0,212,1,0,0,0,0,0,0,242,1,242,1,0,0,0,0,0,0,0,0,0,0,100,2,
        0,0,242,1,168,0,168,0,2,1,8,1,168,0,252,0,168,0,252,0,168,0,252,0,168,0,252,0,252,0,252,0,2,1,8,1,252,0,2,1,252,0,8,1,252,0,252,0,
        252,0,106,2,16,2,22,2,0,0,0,0,112,2,118,2,112,2,124,2,28,2,0,0,28,2,0,0,0,0,0,0,134,1,134,1,46,2,58,2,52,2,58,2,0,0,134,1,
        0,0,134,1,0,0,0,0,58,2,58,2,0,0,0,0,0,0,0,0,0,0,130,2,0,0,58,2,82,2,82,2,0,0,0,0,0,0,0,0,0,0,0,0,82,2,0,0,
        136,2,0,0,252,0,252,0,2,1,8,1,252,0,252,0,252,0,252,0,252,0,252,0,252,0,252,0,106,2,106,2,0,0,0,0,0,0,0,0,0,0,0,0,106,2,0,0,
        106,2,0,0,168,0,168,0,142,2,148,2,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,112,2,112,2,0,0,0,0,0,0,0,0,0,0,0,0,112,2,0,0,
        154,2,0,0,86,1,98,1,246,0,246,0,234,0,234,0,240,0,240,0,0,0,246,0,92,1,246,0,0,0,0,0,58,2,58,2,0,0,0,0,0,0,0,0,0,0,58,2,
        0,0,58,2,160,2,166,2,172,2,178,2,192,0,198,0,204,0,210,0,14,1,126,0,132,0,20,1,252,0,252,0,2,1,8,1,252,0,176,1,252,0,182,1,252,0,252,0,
        252,0,218,1,234,0,240,0,168,0,168,0,168,0,168,0,168,0,168,0,246,0,168,0,168,0,168,0,184,2,190,2,234,0,240,0,196,2,202,2,196,2,208,2,0,0,214,2,
        104,1,214,2,252,0,252,0,2,1,8,1,252,0,4,2,252,0,10,2,252,0,252,0,252,0,34,2,222,0,228,0,174,0,180,0,168,0,168,0,168,0,168,0,168,0,168,0,
        168,0,168,0,46,2,52,2,234,0,240,0,170,1,220,2,170,1,226,2,0,0,164,1,104,1,164,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
        0,0,58,2,252,0,252,0,2,1,8,1,252,0,176,1,252,0,182,1,252,0,252,0,252,0,212,1,252,0,252,0,2,1,8,1,252,0,2,1,252,0,8,1,252,0,252,0,
        252,0,212,1,234,0,240,0,246,0,246,0,234,0,246,0,240,0,246,0,232,2,246,0,246,0,246,0,2,1,8,1,238,2,244,2,250,2,250,2,250,2,250,2,252,0,0,3,
        250,2,0,0,252,0,252,0,2,1,8,1,252,0,2,1,252,0,8,1,252,0,252,0,252,0,28,2,234,0,240,0,168,0,168,0,246,0,246,0,246,0,246,0,246,0,168,0,
        246,0,168,0,252,0,252,0,2,1,8,1,252,0,4,2,252,0,10,2,252,0,252,0,252,0,28,2,234,0,240,0,246,0,246,0,234,0,246,0,240,0,246,0,130,2,246,0,
        246,0,246,0,6,3,12,3,0,0,0,0,212,1,18,3,212,1,24,3,250,2,106,2,250,2,0,0,30,3,36,3,0,0,0,0,28,2,42,3,28,2,48,3,250,2,106,2,
        250,2,0,0,54,3,54,3,54,3,54,3,54,3,60,3,54,3,66,3,54,3,54,3,54,3,54,3,144,0,144,0,144,0,144,0,72,3,144,0,78,3,144,0,144,0,144,0,
        144,0,144,0,144,0,144,0,144,0,144,0,84,3,144,0,90,3,144,0,144,0,144,0,144,0,144,0,162,0,162,0,162,0,162,0,150,0,162,0,156,0,162,0,162,0,162,0,
        162,0,162,0,54,3,54,3,60,3,66,3,54,3,60,3,54,3,66,3,54,3,54,3,54,3,0,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,
        144,0,144,0,168,0,168,0,168,0,168,0,168,0,174,0,168,0,180,0,168,0,168,0,168,0,168,0,72,0,78,0,84,0,90,0,192,0,198,0,204,0,210,0,120,0,126,0,
        132,0,138,0,144,0,144,0,96,3,102,3,144,0,96,3,144,0,102,3,144,0,144,0,144,0,0,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,162,0,144,0,
        144,0,144,0,168,0,168,0,174,0,180,0,168,0,174,0,168,0,180,0,168,0,168,0,168,0,0,0,72,0,78,0,84,0,90,0,192,0,198,0,204,0,210,0,108,3,126,0,
        132,0,114,3,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,246,0,168,0,168,0,168,0,144,0,144,0,96,3,102,3,144,0,144,0,144,0,144,0,144,0,144,0,
        144,0,54,3,72,3,78,3,144,0,144,0,72,3,144,0,78,3,144,0,62,1,144,0,144,0,144,0,168,0,168,0,174,0,180,0,168,0,168,0,168,0,168,0,168,0,168,0,
        168,0,252,0,234,0,240,0,246,0,246,0,234,0,246,0,240,0,246,0,92,1,246,0,246,0,246,0,222,0,228,0,168,0,168,0,222,0,168,0,228,0,168,0,164,1,168,0,
        168,0,168,0,144,0,144,0,96,3,102,3,144,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,72,3,78,3,144,0,144,0,72,3,144,0,78,3,144,0,68,1,144,0,
        144,0,144,0,234,0,240,0,168,0,168,0,246,0,168,0,246,0,168,0,246,0,168,0,246,0,168,0,168,0,168,0,174,0,180,0,168,0,174,0,168,0,180,0,168,0,168,0,
        168,0,120,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40,2,222,0,228,0,168,0,168,0,222,0,168,0,228,0,168,0,134,1,168,0,
        168,0,168,0,222,0,228,0,168,0,168,0,222,0,168,0,228,0,168,0,170,1,168,0,168,0,168,0,72,3,78,3,144,0,144,0,72,3,144,0,78,3,144,0,0,0,144,0,
        144,0,144,0,106,2,106,2,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,106,2,0,0,168,0,168,0,142,2,148,2,168,0,168,0,168,0,168,0,168,0,168,0,
        168,0,252,0,126,3,132,3,246,0,246,0,234,0,246,0,240,0,246,0,0,0,246,0,214,2,246,0,138,3,144,3,246,0,246,0,234,0,246,0,240,0,246,0,0,0,246,0,
        164,1,246,0,222,0,228,0,168,0,168,0,222,0,168,0,228,0,168,0,58,2,168,0,168,0,168,0,150,0,156,0,144,0,144,0,72,3,144,0,78,3,144,0,0,0,144,0,
        144,0,144,0,150,3,156,3,38,1,44,1,224,1,38,1,230,1,44,1,0,0,62,1,254,1,162,0,234,0,240,0,168,0,168,0,222,0,168,0,228,0,168,0,0,0,168,0,
        168,0,168,0,162,3,168,3,140,1,146,1,70,2,140,1,76,2,146,1,0,0,164,1,134,1,246,0,150,0,156,0,144,0,144,0,38,1,144,0,44,1,144,0,0,0,144,0,
        162,0,144,0,176,1,182,1,188,1,194,1,176,1,2,1,182,1,8,1,252,0,212,1,252,0,0,0,236,1,248,1,38,1,44,1,174,3,254,1,180,3,254,1,0,0,62,1,
        242,1,62,1,234,0,240,0,246,0,246,0,234,0,246,0,240,0,246,0,196,2,246,0,246,0,246,0,4,2,10,2,188,1,194,1,4,2,2,1,10,2,8,1,252,0,28,2,
        252,0,0,0,234,0,240,0,246,0,246,0,234,0,246,0,240,0,246,0,170,1,246,0,246,0,246,0,234,0,240,0,168,0,168,0,140,1,168,0,146,1,168,0,0,0,168,0,
        246,0,168,0,46,2,52,2,140,1,146,1,186,3,134,1,192,3,134,1,0,0,164,1,58,2,164,1,176,1,182,1,198,3,204,3,200,1,212,1,206,1,212,1,218,1,82,2,
        218,1,0,0,2,1,8,1,0,0,0,0,212,1,18,3,212,1,24,3,218,1,136,2,250,2,0,0,168,0,168,0,210,3,216,3,168,0,168,0,168,0,168,0,168,0,168,0,
        168,0,252,0,2,1,8,1,0,0,0,0,28,2,42,3,28,2,48,3,34,2,154,2,250,2,0,0,4,2,10,2,222,3,228,3,16,2,28,2,22,2,28,2,34,2,112,2,
        34,2,0,0,50,1,56,1,38,1,44,1,26,1,38,1,32,1,44,1,0,0,68,1,62,1,162,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,
        144,0,54,3,144,0,144,0,144,0,144,0,72,3,144,0,78,3,144,0,162,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,84,3,144,0,90,3,144,0,162,0,144,0,
        144,0,144,0,26,1,32,1,234,3,234,3,0,0,150,0,0,0,156,0,0,0,240,3,234,3,234,3,122,1,128,1,222,0,228,0,110,1,168,0,116,1,168,0,0,0,134,1,
        168,0,168,0,152,1,158,1,140,1,146,1,86,1,140,1,98,1,146,1,0,0,170,1,164,1,246,0,144,0,144,0,144,0,144,0,144,0,96,3,144,0,102,3,144,0,144,0,
        144,0,54,3,168,0,168,0,168,0,168,0,168,0,174,0,168,0,180,0,168,0,168,0,168,0,252,0,150,0,156,0,162,0,162,0,150,0,162,0,156,0,162,0,234,3,162,0,
        162,0,162,0,168,0,168,0,168,0,168,0,222,0,168,0,228,0,168,0,168,0,168,0,168,0,168,0,246,3,252,3,2,4,8,4,246,3,2,4,252,3,8,4,14,4,20,4,
        20,4,0,0,150,0,156,0,162,0,162,0,150,0,162,0,156,0,162,0,0,0,162,0,162,0,144,0,144,0,144,0,60,3,66,3,144,0,60,3,144,0,66,3,144,0,144,0,
        144,0,0,0,0,0,0,0,26,4,26,4,0,0,26,4,0,0,26,4,0,0,0,0,0,0,242,1,30,3,36,3,222,3,228,3,30,3,222,3,36,3,228,3,34,2,28,2,
        28,2,0,0,168,0,168,0,2,1,8,1,168,0,2,1,168,0,8,1,168,0,168,0,168,0,0,0,234,0,240,0,246,0,246,0,234,0,246,0,240,0,246,0,0,0,246,0,
        246,0,168,0,0,0,0,0,40,2,40,2,0,0,40,2,0,0,40,2,0,0,0,0,0,0,58,2,54,3,54,3,60,3,66,3,54,3,60,3,54,3,66,3,144,0,54,3,
        54,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,242,1,144,0,144,0,96,3,102,3,144,0,96,3,144,0,102,3,144,0,144,0,
        144,0,20,4,72,3,78,3,144,0,144,0,144,0,144,0,144,0,144,0,162,0,144,0,144,0,144,0,186,0,186,0,0,0,0,0,112,2,0,0,112,2,0,0,186,0,112,2,
        112,2,0,0,252,0,252,0,2,1,8,1,252,0,2,1,252,0,8,1,168,0,252,0,252,0,0,0,168,0,168,0,174,0,180,0,168,0,174,0,168,0,180,0,168,0,168,0,
        168,0,28,2,0,0,0,0,58,2,58,2,0,0,58,2,0,0,58,2,0,0,58,2,0,0,134,1,72,3,78,3,144,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,
        144,0,144,0,234,0,240,0,246,0,246,0,246,0,246,0,246,0,246,0,246,0,246,0,246,0,168,0,252,0,252,0,188,1,194,1,2,1,2,1,8,1,8,1,252,0,250,2,
        252,0,0,0,0,0,0,0,234,0,240,0,86,1,92,1,98,1,92,1,0,0,92,1,104,1,214,2,0,0,0,0,234,0,240,0,86,1,92,1,98,1,92,1,0,0,92,1,
        104,1,164,1,144,0,144,0,96,3,102,3,144,0,96,3,144,0,102,3,144,0,144,0,144,0,14,4,168,0,168,0,174,0,180,0,168,0,174,0,168,0,180,0,168,0,168,0,
        168,0,34,2,252,0,252,0,32,4,38,4,252,0,2,1,252,0,8,1,252,0,250,2,252,0,0,0,44,4,50,4,44,4,50,4,54,3,56,4,54,3,62,4,54,3,54,3,
        20,4,20,4,144,0,144,0,144,0,144,0,144,0,96,3,144,0,102,3,144,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,150,0,144,0,156,0,144,0,144,0,144,0,
        144,0,144,0,68,4,74,4,68,4,74,4,54,3,80,4,54,3,86,4,54,3,54,3,92,4,92,4,144,0,144,0,144,0,144,0,144,0,98,4,144,0,104,4,144,0,144,0,
        144,0,144,0,100,2,100,2,100,2,100,2,0,0,234,3,0,0,234,3,0,0,0,0,234,3,234,3,110,4,110,4,110,4,110,4,0,0,234,3,0,0,234,3,0,0,0,0,
        234,3,234,3,60,3,66,3,116,4,122,4,44,4,128,4,50,4,134,4,54,3,14,4,20,4,0,0,236,1,248,1,242,1,242,1,0,0,224,1,0,0,230,1,0,0,0,0,
        68,1,254,1,144,0,144,0,144,0,144,0,144,0,60,3,144,0,66,3,144,0,144,0,144,0,54,3,60,3,66,3,140,4,146,4,68,4,128,4,74,4,134,4,54,3,152,4,
        92,4,0,0,150,0,156,0,162,0,162,0,150,0,162,0,156,0,162,0,26,4,162,0,162,0,162,0,152,1,158,1,134,1,134,1,46,2,122,1,52,2,128,1,0,0,58,2,
        134,1,64,2,46,2,52,2,58,2,58,2,0,0,70,2,0,0,76,2,0,0,0,0,170,1,134,1,162,0,162,0,144,0,144,0,150,0,144,0,156,0,144,0,162,0,162,0,
        144,0,144,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,4,112,2,112,2,0,0,0,0,186,0,0,0,186,0,0,0,186,0,112,2,
        112,2,0,0,168,0,168,0,168,0,168,0,222,0,168,0,228,0,168,0,246,0,168,0,168,0,168,0,0,0,0,0,58,2,58,2,0,0,58,2,0,0,58,2,0,0,0,0,
        58,2,134,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,158,4,0,0,0,0,0,0,50,1,56,1,38,1,44,1,50,1,38,1,56,1,44,1,0,0,62,1,
        62,1,162,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,106,2,0,0,0,0,0,0,152,1,158,1,140,1,146,1,152,1,140,1,158,1,146,1,0,0,164,1,
        164,1,246,0,54,3,54,3,164,4,170,4,44,4,60,3,50,4,66,3,54,3,54,3,54,3,0,0,144,0,144,0,96,3,102,3,144,0,96,3,144,0,102,3,144,0,144,0,
        144,0,158,4,252,0,252,0,176,4,182,4,4,2,2,1,10,2,8,1,252,0,252,0,252,0,0,0,168,0,168,0,174,0,180,0,168,0,174,0,168,0,180,0,168,0,168,0,
        168,0,106,2,150,0,156,0,144,0,144,0,150,0,144,0,156,0,144,0,0,0,144,0,162,0,144,0,236,1,248,1,62,1,62,1,188,4,224,1,194,4,230,1,0,0,68,1,
        242,1,62,1,234,0,240,0,246,0,246,0,246,0,246,0,246,0,246,0,214,2,246,0,246,0,246,0,234,0,240,0,246,0,246,0,246,0,246,0,246,0,246,0,164,1,246,0,
        246,0,246,0,234,0,240,0,168,0,168,0,234,0,168,0,240,0,168,0,0,0,168,0,246,0,168,0,46,2,52,2,164,1,164,1,200,4,70,2,206,4,76,2,0,0,170,1,
        58,2,164,1,44,4,50,4,2,4,8,4,14,4,212,4,14,4,218,4,14,4,20,4,224,4,0,0,0,0,0,0,254,1,254,1,236,1,224,1,248,1,230,1,0,0,68,1,
        242,1,62,1,144,0,144,0,60,3,66,3,144,0,60,3,144,0,66,3,144,0,54,3,144,0,0,0,230,4,236,4,168,0,168,0,168,0,168,0,168,0,168,0,246,0,168,0,
        168,0,168,0,0,0,0,0,104,1,104,1,0,0,40,2,0,0,40,2,0,0,40,2,0,0,196,2,4,2,10,2,222,3,228,3,34,2,242,4,34,2,248,4,34,2,28,2,
        186,0,0,0,168,0,168,0,2,1,8,1,168,0,2,1,168,0,8,1,168,0,252,0,168,0,0,0,0,0,0,0,104,1,104,1,0,0,40,2,0,0,40,2,0,0,40,2,
        0,0,170,1,46,2,52,2,122,1,128,1,254,4,134,1,4,5,134,1,0,0,134,1,58,2,64,2,0,0,0,0,134,1,134,1,46,2,70,2,52,2,76,2,0,0,170,1,
        58,2,164,1,144,0,144,0,60,3,66,3,54,3,60,3,54,3,66,3,144,0,54,3,54,3,0,0,0,3,0,3,0,0,0,0,136,2,0,0,136,2,0,0,250,2,0,0,
        0,3,0,0,0,3,0,3,0,0,0,0,154,2,0,0,154,2,0,0,250,2,0,0,0,3,0,0,86,1,98,1,10,5,16,5,202,2,234,0,208,2,240,0,0,0,246,0,
        92,1,246,0,186,0,186,0,222,3,228,3,186,0,22,5,186,0,28,5,120,3,112,2,186,0,0,0,168,0,168,0,2,1,8,1,252,0,2,1,252,0,8,1,168,0,252,0,
        252,0,0,0,86,1,98,1,140,1,146,1,220,2,234,0,226,2,240,0,0,0,246,0,92,1,246,0,116,4,122,4,116,4,122,4,44,4,2,4,50,4,8,4,14,4,14,4,
        158,4,158,4,144,0,144,0,144,0,144,0,144,0,60,3,144,0,66,3,144,0,144,0,54,3,54,3,140,4,146,4,140,4,146,4,68,4,34,5,74,4,40,5,152,4,152,4,
        158,4,158,4,46,5,46,5,52,5,58,5,116,4,0,0,122,4,0,0,20,4,20,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,242,1,0,0,242,1,0,0,0,0,
        100,2,242,1,144,0,144,0,54,3,54,3,144,0,60,3,144,0,66,3,144,0,144,0,54,3,54,3,54,3,54,3,60,3,66,3,54,3,60,3,54,3,66,3,54,3,54,3,
        54,3,158,4,64,5,64,5,70,5,76,5,140,4,0,0,146,4,0,0,92,4,92,4,0,0,0,0,46,2,52,2,58,2,58,2,0,0,134,1,0,0,134,1,0,0,0,0,
        134,1,134,1,0,0,0,0,0,0,0,0,0,0,58,2,0,0,58,2,0,0,0,0,130,2,58,2,0,0,0,0,0,0,0,0,158,4,0,0,158,4,0,0,82,5,158,4,
        0,0,0,0,144,0,144,0,144,0,144,0,144,0,98,4,144,0,104,4,144,0,144,0,144,0,54,3,150,0,156,0,162,0,162,0,88,5,162,0,94,5,162,0,0,0,62,1,
        162,0,162,0,150,0,156,0,162,0,162,0,100,5,162,0,106,5,162,0,0,0,112,5,162,0,162,0,162,0,162,0,162,0,162,0,150,0,162,0,156,0,162,0,162,0,162,0,
        162,0,144,0,44,4,50,4,60,3,66,3,54,3,164,4,54,3,170,4,54,3,54,3,54,3,0,0,4,2,10,2,2,1,8,1,252,0,176,4,252,0,182,4,252,0,252,0,
        252,0,0,0,44,4,50,4,118,5,124,5,44,4,118,5,50,4,124,5,54,3,14,4,14,4,0,0,188,4,194,4,38,1,44,1,188,4,38,1,194,4,44,1,0,0,254,1,
        254,1,62,1,4,2,10,2,130,5,136,5,4,2,130,5,10,2,136,5,252,0,34,2,34,2,0,0,162,3,168,3,222,0,228,0,162,3,222,0,168,3,228,0,0,0,134,1,
        134,1,168,0,200,4,206,4,140,1,146,1,200,4,140,1,206,4,146,1,0,0,134,1,134,1,164,1,72,3,78,3,144,0,144,0,72,3,144,0,78,3,144,0,162,0,144,0,
        144,0,144,0,246,3,252,3,2,4,8,4,246,3,52,5,252,3,58,5,14,4,20,4,20,4,0,0,144,0,144,0,44,4,50,4,144,0,96,3,144,0,102,3,144,0,144,0,
        144,0,0,0,0,0,0,0,68,1,68,1,0,0,242,1,0,0,242,1,0,0,26,4,26,4,68,1,30,3,36,3,222,3,228,3,30,3,118,2,36,3,124,2,34,2,28,2,
        28,2,0,0,168,0,168,0,4,2,10,2,168,0,174,0,168,0,180,0,168,0,168,0,168,0,0,0,222,0,228,0,168,0,168,0,222,0,168,0,228,0,168,0,246,0,168,0,
        168,0,168,0,0,0,0,0,170,1,170,1,0,0,58,2,0,0,58,2,0,0,40,2,40,2,170,1,222,0,228,0,168,0,168,0,222,0,168,0,228,0,168,0,168,0,168,0,
        168,0,168,0,2,1,8,1,188,1,194,1,2,1,212,1,8,1,212,1,252,0,250,2,218,1,0,0,2,1,8,1,188,1,194,1,2,1,28,2,8,1,28,2,252,0,250,2,
        34,2,0,0,46,5,46,5,46,5,46,5,116,4,0,0,122,4,0,0,20,4,20,4,0,0,0,0,54,3,54,3,54,3,54,3,144,0,60,3,144,0,66,3,144,0,144,0,
        54,3,54,3,158,4,158,4,158,4,158,4,20,4,0,0,20,4,0,0,20,4,20,4,0,0,0,0,158,4,158,4,158,4,158,4,92,4,0,0,92,4,0,0,92,4,92,4,
        0,0,0,0,64,5,64,5,64,5,64,5,140,4,0,0,146,4,0,0,92,4,92,4,0,0,0,0,0,0,0,0,0,0,0,0,46,5,0,0,46,5,0,0,46,5,142,5,
        0,0,0,0,0,0,0,0,0,0,0,0,158,4,0,0,158,4,0,0,158,4,158,4,0,0,0,0,0,0,0,0,0,0,0,0,64,5,0,0,64,5,0,0,64,5,148,5,
        0,0,0,0,150,0,156,0,150,0,156,0,26,1,162,0,32,1,162,0,0,0,234,3,162,0,162,0,0,0,0,0,0,0,0,0,0,0,58,2,0,0,58,2,0,0,0,0,
        58,2,58,2,72,3,78,3,144,0,144,0,150,0,144,0,156,0,144,0,0,0,144,0,144,0,144,0,224,1,230,1,38,1,44,1,150,3,38,1,156,3,44,1,0,0,254,1,
        62,1,162,0,222,0,228,0,168,0,168,0,234,0,168,0,240,0,168,0,0,0,168,0,168,0,168,0,70,2,76,2,140,1,146,1,162,3,140,1,168,3,146,1,0,0,134,1,
        164,1,246,0,60,3,66,3,60,3,66,3,54,3,128,4,54,3,134,4,54,3,54,3,154,5,0,0,26,1,32,1,234,3,234,3,0,0,150,0,0,0,156,0,0,0,240,3,
        234,3,62,1,26,1,32,1,234,3,234,3,0,0,150,0,0,0,156,0,0,0,240,3,234,3,112,5,150,0,156,0,144,0,144,0,150,0,144,0,156,0,144,0,0,0,162,0,
        144,0,144,0,188,4,194,4,224,1,230,1,236,1,62,1,248,1,62,1,0,0,242,1,68,1,62,1,162,0,162,0,162,0,162,0,150,0,162,0,156,0,162,0,62,1,162,0,
        162,0,162,0,162,0,162,0,162,0,162,0,150,0,162,0,156,0,162,0,112,5,162,0,162,0,162,0,234,0,240,0,168,0,168,0,234,0,168,0,240,0,168,0,0,0,246,0,
        168,0,168,0,200,4,206,4,70,2,76,2,46,2,164,1,52,2,164,1,0,0,58,2,170,1,164,1,246,3,252,3,52,5,58,5,246,3,2,4,252,3,8,4,14,4,20,4,
        20,4,0,0,144,0,144,0,96,3,102,3,144,0,44,4,144,0,50,4,144,0,144,0,144,0,0,0,0,0,0,0,242,1,242,1,0,0,68,1,0,0,68,1,0,0,26,4,
        26,4,68,1,30,3,36,3,118,2,124,2,30,3,222,3,36,3,228,3,34,2,28,2,28,2,0,0,168,0,168,0,174,0,180,0,168,0,4,2,168,0,10,2,168,0,168,0,
        168,0,0,0,0,0,0,0,58,2,58,2,0,0,170,1,0,0,170,1,0,0,40,2,40,2,170,1,144,0,144,0,96,3,102,3,144,0,96,3,144,0,102,3,144,0,144,0,
        144,0,46,5,160,5,166,5,38,1,44,1,160,5,38,1,166,5,44,1,0,0,162,0,162,0,162,0,144,0,144,0,96,3,102,3,144,0,96,3,144,0,102,3,144,0,144,0,
        144,0,54,3,168,0,168,0,174,0,180,0,168,0,174,0,168,0,180,0,168,0,168,0,168,0,252,0,168,0,168,0,174,0,180,0,168,0,174,0,168,0,180,0,168,0,168,0,
        168,0,112,2,172,5,178,5,140,1,146,1,172,5,140,1,178,5,146,1,0,0,246,0,246,0,246,0,142,5,142,5,0,0,0,0,142,5,0,0,142,5,0,0,20,4,0,0,
        158,4,0,0,26,1,32,1,38,1,44,1,184,5,38,1,190,5,44,1,0,0,62,1,234,3,162,0,154,2,154,2,0,0,0,0,154,2,0,0,154,2,0,0,28,2,0,0,
        106,2,0,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,168,0,246,0,168,0,168,0,252,0,86,1,98,1,140,1,146,1,196,5,140,1,202,5,146,1,0,0,164,1,
        92,1,246,0,44,4,50,4,212,4,218,4,44,4,118,5,50,4,124,5,54,3,14,4,14,4,0,0,234,0,240,0,246,0,246,0,234,0,246,0,240,0,246,0,104,1,246,0,
        246,0,246,0,4,2,10,2,242,4,248,4,4,2,130,5,10,2,136,5,252,0,34,2,34,2,0,0,0,0,0,0,0,0,0,0,46,5,0,0,46,5,0,0,46,5,46,5,
        0,0,0,0,0,0,0,0,0,0,0,0,64,5,0,0,64,5,0,0,64,5,64,5,0,0,0,0,144,0,144,0,144,0,144,0,72,3,96,3,78,3,102,3,144,0,144,0,
        144,0,144,0,54,3,54,3,44,4,50,4,54,3,60,3,54,3,66,3,54,3,54,3,54,3,14,4,144,0,144,0,144,0,144,0,150,0,144,0,156,0,144,0,162,0,144,0,
        144,0,144,0,68,1,68,1,208,5,214,5,236,1,150,0,248,1,156,0,0,0,240,3,62,1,62,1,54,3,54,3,68,4,74,4,54,3,60,3,54,3,66,3,54,3,54,3,
        54,3,152,4,220,5,220,5,226,5,232,5,238,5,150,0,244,5,156,0,0,0,240,3,112,5,112,5,38,1,44,1,144,0,144,0,150,0,144,0,156,0,144,0,0,0,162,0,
        144,0,144,0,44,4,50,4,60,3,66,3,44,4,128,4,50,4,134,4,54,3,54,3,20,4,0,0,174,3,180,3,254,1,254,1,236,1,38,1,248,1,44,1,0,0,242,1,
        62,1,62,1,150,0,156,0,162,0,162,0,150,0,162,0,156,0,162,0,68,1,162,0,162,0,162,0,68,4,74,4,60,3,66,3,68,4,128,4,74,4,134,4,54,3,54,3,
        92,4,0,0,150,0,156,0,162,0,162,0,150,0,162,0,156,0,162,0,220,5,162,0,162,0,162,0,140,1,146,1,168,0,168,0,234,0,168,0,240,0,168,0,0,0,246,0,
        168,0,168,0,186,3,192,3,134,1,134,1,46,2,140,1,52,2,146,1,0,0,58,2,164,1,164,1,14,4,14,4,212,4,218,4,44,4,2,4,50,4,8,4,14,4,224,4,
        20,4,0,0,236,1,248,1,224,1,230,1,0,0,254,1,0,0,254,1,0,0,242,1,68,1,62,1,144,0,144,0,60,3,66,3,144,0,60,3,144,0,66,3,144,0,144,0,
        54,3,0,0,144,0,144,0,144,0,144,0,250,5,144,0,0,6,144,0,162,0,144,0,144,0,144,0,0,0,0,0,26,4,26,4,0,0,240,3,0,0,240,3,0,0,0,0,
        26,4,68,1,34,2,34,2,242,4,248,4,4,2,222,3,10,2,228,3,34,2,186,0,28,2,0,0,168,0,168,0,2,1,8,1,168,0,2,1,168,0,8,1,168,0,168,0,
        252,0,0,0,0,0,0,0,26,4,26,4,0,0,240,3,0,0,240,3,0,0,0,0,26,4,220,5,254,4,4,5,134,1,134,1,46,2,122,1,52,2,128,1,0,0,58,2,
        134,1,64,2,46,2,52,2,70,2,76,2,0,0,134,1,0,0,134,1,0,0,58,2,170,1,164,1,142,5,142,5,0,0,0,0,142,5,0,0,142,5,0,0,20,4,158,4,
        0,0,0,0,184,5,190,5,38,1,44,1,26,1,38,1,32,1,44,1,0,0,234,3,62,1,162,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,144,0,162,0,144,0,
        144,0,54,3,154,2,154,2,0,0,0,0,154,2,0,0,154,2,0,0,28,2,106,2,0,0,0,0,196,5,202,5,140,1,146,1,86,1,140,1,98,1,146,1,0,0,92,1,
        164,1,246,0,174,0,180,0,6,6,12,6,174,0,6,6,180,0,12,6,168,0,168,0,168,0,0,0,144,0,144,0,60,3,66,3,144,0,60,3,144,0,66,3,144,0,54,3,
        54,3,0,0,168,0,168,0,2,1,8,1,168,0,2,1,168,0,8,1,168,0,252,0,252,0,0,0,68,1,68,1,68,1,68,1,0,0,150,0,0,0,156,0,26,4,26,4,
        62,1,62,1,60,3,66,3,60,3,66,3,60,3,128,4,66,3,134,4,54,3,54,3,82,5,82,5,144,0,144,0,144,0,144,0,84,3,98,4,90,3,104,4,144,0,144,0,
        144,0,144,0,220,5,220,5,220,5,220,5,0,0,150,0,0,0,156,0,26,4,26,4,112,5,112,5,54,3,54,3,44,4,50,4,54,3,60,3,54,3,66,3,54,3,54,3,
        54,3,20,4,54,3,54,3,60,3,66,3,54,3,60,3,54,3,66,3,54,3,54,3,54,3,20,4,150,0,156,0,162,0,162,0,150,0,162,0,156,0,162,0,100,2,162,0,
        162,0,162,0,154,5,154,5,154,5,154,5,60,3,18,6,66,3,24,6,54,3,154,5,82,5,0,0,54,3,54,3,60,3,66,3,54,3,60,3,54,3,66,3,54,3,54,3,
        54,3,92,4,162,0,162,0,162,0,162,0,150,0,144,0,156,0,144,0,162,0,162,0,144,0,144,0,54,3,54,3,68,4,74,4,54,3,60,3,54,3,66,3,54,3,54,3,
        54,3,92,4,168,0,168,0,168,0,168,0,222,0,174,0,228,0,180,0,168,0,168,0,168,0,168,0,150,0,156,0,162,0,162,0,150,0,162,0,156,0,162,0,110,4,162,0,
        162,0,162,0,116,4,122,4,20,4,20,4,44,4,2,4,50,4,8,4,14,4,14,4,46,5,0,0,20,4,20,4,30,6,36,6,60,3,0,0,66,3,0,0,14,4,154,5,
        142,5,0,0,144,0,144,0,144,0,144,0,144,0,42,6,144,0,48,6,144,0,144,0,144,0,54,3,92,4,92,4,54,6,60,6,60,3,0,0,66,3,0,0,152,4,154,5,
        148,5,0,0,140,4,146,4,92,4,92,4,68,4,34,5,74,4,40,5,152,4,152,4,64,5,0,0,54,3,54,3,60,3,66,3,144,0,60,3,144,0,66,3,144,0,54,3,
        54,3,0,0,142,5,142,5,0,0,0,0,82,5,0,0,82,5,0,0,154,5,82,5,0,0,0,0,148,5,148,5,0,0,0,0,82,5,0,0,82,5,0,0,154,5,82,5,
        0,0,0,0,208,5,214,5,150,0,156,0,26,1,38,1,32,1,44,1,0,0,234,3,162,0,162,0,186,0,186,0,22,5,28,5,186,0,222,3,186,0,228,3,120,3,186,0,
        112,2,0,0,252,0,252,0,2,1,8,1,168,0,2,1,168,0,8,1,168,0,252,0,252,0,0,0,226,5,232,5,150,0,156,0,26,1,66,6,32,1,72,6,0,0,234,3,
        162,0,162,0,44,4,50,4,118,5,124,5,44,4,212,4,50,4,218,4,54,3,14,4,14,4,0,0,150,0,156,0,162,0,162,0,150,0,162,0,156,0,162,0,240,3,162,0,
        162,0,162,0,4,2,10,2,130,5,136,5,4,2,242,4,10,2,248,4,252,0,34,2,34,2,0,0,20,4,20,4,20,4,20,4,60,3,2,4,66,3,8,4,14,4,14,4,
        158,4,158,4,144,0,144,0,144,0,144,0,144,0,42,6,144,0,48,6,144,0,144,0,144,0,144,0,92,4,92,4,92,4,92,4,60,3,34,5,66,3,40,5,152,4,152,4,
        158,4,158,4,162,0,162,0,162,0,162,0,78,6,162,0,84,6,162,0,234,3,234,3,162,0,162,0,20,4,20,4,30,6,36,6,246,3,0,0,252,3,0,0,154,5,154,5,
        158,4,0,0,92,4,92,4,54,6,60,6,90,6,0,0,96,6,0,0,154,5,154,5,158,4,0,0,54,3,54,3,60,3,66,3,54,3,102,6,54,3,108,6,54,3,54,3,
        154,5,0,0,60,3,66,3,20,4,20,4,60,3,128,4,66,3,134,4,54,3,14,4,154,5,0,0,60,3,66,3,92,4,92,4,60,3,128,4,66,3,134,4,54,3,152,4,
        154,5,0,0,0,0,0,0,0,0,255,255,255,255,255,255,0,0,12,12,204,0,0,0,3,3,51,0,0,0,6,6,102,0,0,0,9,9,153,0,68,68,14,14,238,0,34,34,
        7,7,119,0,136,136,13,13,221,0,17,17,11,11,187,0,0,0,0,0,66,129,51,204,150,150,231,219,153,137,153,153,153,153,153,152,153,153,153,153,25,153,153,153,153,153,145,153,
        153,153,153,153,153,153,153,9,153,153,153,153,153,144,153,153,153,153,9,153,153,153,153,153,144,153,153,153,153,153,153,153,153,137,153,153,153,153,153,145,153,153,153,153,137,153,153,153,
        153,153,145,153,136,136,136,136,136,136,136,8,136,8,136,8,136,128,8,136,136,8,136,136,136,136,136,8,17,17,17,17,17,17,17,17,17,16,17,17,17,17,16,17,17,17,17,17,
        16,16,0,17,153,153,153,25,153,153,153,153,153,152,153,153,153,153,25,153,153,153,153,153,152,153,153,153,153,153,153,153,153,153,17,17,17,1,17,17,17,17,1,17,17,17,17,1,
        17,1,17,1,17,16,1,17,17,1,17,17,17,17,17,1,17,17,17,17,16,17,1,17,17,16,16,17,16,17,16,17,16,17,153,153,153,153,153,25,153,153,153,153,152,153,8,0,
        8,0,8,0,128,0,0,8,8,0,136,8,136,136,136,8,136,128,136,136,136,8,136,0,136,0,8,8,136,0,0,136,8,8,136,0,136,136,136,8,136,0,8,8,8,8,17,1,
        17,17,17,17,17,16,17,17,17,17,1,0,1,0,1,0,17,0,1,1,17,1,16,0,0,1,1,0,17,0,1,1,1,0,1,1,17,1,17,0,16,16,1,17,17,0,17,17,
        17,1,17,0,17,17,1,17,17,0,17,17,1,1,17,0,17,17,17,1,17,1,17,17,1,17,17,1,1,1,1,1,17,0,16,16,1,1,17,0,17,17,1,1,17,1,17,0,
        1,1,17,0,1,17,17,17,16,17,16,17,17,17,16,17,0,1,16,0,0,16,0,16,0,16,0,16,0,17,17,16,16,16,0,17,16,17,16,16,0,17,16,16,16,16,0,17,
        17,17,16,17,136,0,136,8,8,8,136,0,8,136,8,8,8,0,0,0,0,0,136,0,0,0,8,8,128,0,0,0,0,0,136,0,136,136,8,8,17,17,17,16,16,17,17,17,
        16,17,16,17,1,17,16,16,0,17,16,17,16,16,0,17,0,17,16,16,0,17,17,17,16,16,16,17,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,
        1,1,17,0,17,17,1,1,17,17,17,1,1,1,17,0,17,16,1,1,17,0,0,17,0,0,16,16,0,1,0,0,0,16,0,16,0,0,0,16,136,0,0,0,8,0,0,0,
        0,0,0,16,0,0,16,16,0,17,0,0,16,0,0,16,0,0,0,16,0,16,0,0,1,1,1,0,0,17,0,0,0,16,1,17,17,17,17,17,16,17,17,17,17,17,0,0,
        16,16,0,16,153,9,153,153,153,153,153,144,153,153,153,153,9,153,153,153,153,153,144,153,153,153,153,153,1,0,0,0,0,0,16,0,0,0,0,0,17,0,1,1,1,1,17,0,
        17,1,17,1,17,0,1,17,17,1,17,0,17,17,17,1,17,1,1,1,17,1,17,16,1,1,17,1,17,0,0,0,1,0,0,1,16,0,0,0,0,16,0,16,0,0,0,17,
        16,16,16,17,0,17,16,16,0,16,0,17,17,16,16,17,0,17,16,17,16,17,0,17,16,0,0,16,0,17,0,16,0,16,1,17,16,16,16,17,16,17,16,16,16,17,0,1,
        16,16,0,16,0,16,16,16,0,16,136,136,136,136,128,136,8,136,136,128,128,136,128,136,128,136,128,136,136,8,136,136,136,136,136,128,136,136,136,136,136,136,136,8,136,136,136,136,
        8,136,136,136,8,136,136,136,136,136,128,136,136,136,136,136,153,153,153,153,153,9,153,153,153,153,144,153,17,17,16,16,17,17,17,1,17,0,17,1,17,16,0,17,17,1,1,1,
        17,1,17,1,16,16,1,17,17,1,8,0,136,0,8,8,128,0,0,136,8,8,1,1,1,0,17,0,16,16,0,1,17,0,136,0,8,0,8,8,136,0,0,8,8,8,1,0,
        1,1,17,0,16,0,1,1,17,0,0,1,0,0,0,0,0,16,0,0,0,0,1,17,17,16,17,17,16,17,16,17,17,17,0,0,16,0,0,0,0,0,0,16,0,0,136,0,
        8,8,136,8,136,0,8,8,8,0,0,136,136,128,128,136,0,136,128,136,128,136,0,8,0,0,0,0,0,128,0,0,0,0,0,136,136,136,128,136,0,136,128,128,128,128,0,0,
        0,0,8,0,1,1,17,0,16,17,16,16,0,17,16,17,8,136,136,136,128,136,128,136,136,136,128,136,8,136,136,0,128,128,128,136,0,136,128,128,136,136,136,128,128,136,136,136,
        128,136,128,136,8,8,136,128,0,136,128,128,128,136,0,136,0,136,128,128,0,136,136,136,136,128,136,136,136,136,128,136,136,136,0,0,8,8,8,0,0,136,136,128,128,128,0,136,
        128,136,128,128,0,8,128,0,0,128,0,128,0,128,0,128,8,136,128,128,0,136,128,136,128,128,0,136,136,136,128,128,128,136,0,0,0,0,0,128,8,136,136,128,128,128,128,136,
        128,136,128,128,1,17,17,16,0,17,16,17,16,17,0,17,8,0,0,0,8,0,128,0,0,0,8,0,0,0,1,0,1,0,0,0,0,1,1,0,0,8,128,0,128,128,0,128,
        0,128,128,128,0,136,136,136,128,128,17,1,17,1,17,17,17,16,1,17,17,17,0,1,16,0,0,17,0,16,0,16,0,17,0,0,1,0,17,0,0,0,0,1,17,0,17,1,
        17,17,17,1,17,16,17,17,17,1,0,0,16,0,0,17,0,0,0,16,0,17,0,0,128,0,0,0,0,0,0,128,0,0,0,136,0,0,128,128,0,8,0,0,0,128,0,128,
        0,0,0,128,0,0,128,128,0,136,0,0,128,0,0,128,0,0,0,128,0,128,0,136,128,128,0,128,136,8,136,0,136,8,136,128,0,136,136,8,8,8,136,8,136,8,128,128,
        8,136,136,8,136,136,8,8,136,8,0,136,136,0,128,128,0,136,0,136,128,128,1,1,16,16,0,17,16,16,16,16,0,17,0,136,0,0,0,128,0,0,128,128,0,128,0,136,
        128,128,128,136,136,8,136,8,8,8,136,128,8,136,8,8,17,1,17,1,17,0,17,16,1,17,17,0,8,0,8,0,8,8,128,0,0,8,8,8,1,0,1,0,17,0,16,0,
        0,1,17,0,136,0,136,8,136,8,136,0,8,136,136,8,136,0,8,8,136,0,136,8,8,8,136,8,136,128,8,8,136,8,0,0,8,0,0,0,0,0,0,8,0,0,136,8,
        136,8,136,136,136,128,8,136,136,136,17,17,17,16,0,17,17,17,16,17,0,17,0,8,128,0,0,0,0,128,0,128,0,0,0,136,128,0,0,128,0,136,0,128,0,128,8,136,
        136,128,136,136,128,136,128,136,136,136,0,8,128,128,0,128,0,128,128,128,0,128,136,136,136,8,136,8,136,136,8,136,136,8,8,8,136,0,136,8,128,128,0,136,136,8,8,136,
        128,128,128,136,128,136,128,128,128,136,8,8,136,0,128,136,128,128,0,136,128,136,
    };
}

#if VERIFY_GEOMETRY
static class Polygon
{
    readonly struct V
    {
        public readonly int x,y;
        public V(int x, int y) { this.x=x;this.y=y; }
        public static V operator +(V p,V q)=>new V(p.x+q.x,p.y+q.y);
        public static V operator -(V p,V q)=>new V(p.x-q.x,p.y-q.y);
        public static V operator *(int n,V p)=>new V(n*p.x,n*p.y);
        public V Turn()=>new V(-y,x);
        public int Cross(V b)=>x*b.y-y*b.x;
        public int Dot(V b)=>x*b.x+y*b.y;
    }
    readonly struct Body
    {
        public readonly V a,b;
        public readonly int z;
        public Body(int d)
        {
            int u=(d&2)==0?1:-1, v=(d&1)==0?1:-1;
            a=d<4?new V(0,u):d<8?new V(v,0):new V(u,0);
            b=d<8?a.Turn():new V(0,v);
            z=d<4?v:d<8?u:0;
        }
        public V[] Poly(bool same)
        {
            if(z==0)return new[]{-13*a-13*b,11*a-13*b,-13*a+11*b};
            int w=same?11:10;
            return new[]{-13*a-12*b,-13*a+12*b,w*a-12*b,w*a+12*b};
        }
    }
    struct Pair
    {
        public V a,b;
        public Pair(V a,V b){this.a=a;this.b=b;}
    }
    sealed class Slice
    {
        public List<Pair> pts=new List<Pair>(),edges=new List<Pair>();
        public Slice(Body a,Body b)
        {
            V zero=new V();
            if(a.z*b.z==-1){
                // Opposite sloping roofs: after eliminating shared height,
                // u>=-13, v>=-13 and u+v<=-4. The joint is a triangle.
                for(int i=-12;i<=12;i+=24)for(int j=-12;j<=12;j+=24){
                    V p=-13*a.a+i*a.b,q=13*b.a-j*b.b;
                    pts.Add(new Pair(p,q));pts.Add(new Pair(p+22*a.a,q));pts.Add(new Pair(p,q-22*b.a));
                }
                edges.Add(new Pair(a.a,b.a));
            }else{
                // Independent planar factors. With exactly one sloping roof,
                // its widest reachable cross-section ends at +10, not +11.
                foreach(V p in a.Poly(a.z==b.z))foreach(V q in b.Poly(a.z==b.z))
                    pts.Add(new Pair(p,-1*q));
            }
            edges.Add(new Pair(a.a,zero));edges.Add(new Pair(a.b,zero));
            edges.Add(new Pair(zero,b.a));edges.Add(new Pair(zero,b.b));
            if(a.z==0)edges.Add(new Pair(a.a-a.b,zero));
            if(b.z==0)edges.Add(new Pair(zero,b.a-b.b));
        }
    }
    // A separating direction is a normal of a Minkowski-polygon edge.
    // On either open half of a quarter-turn each support vertex is fixed.
    // The test is c+u*cos(t)+v*sin(t)>0, solved by t -> tan(t/2).
    struct Test
    {
        public V a,b;
        public int c,u,v;
        public Test(V a,V b,int c,int u,int v){this.a=a;this.b=b;this.c=c;this.u=u;this.v=v;}
    }
    static readonly Test[][] tests=new Test[12*12*2][];
    static Test[] Build(int a,int b,int half)
    {
        Slice p=new Slice(new Body(a),new Body(b));
        List<Test> t=new List<Test>();
        foreach(Pair e in p.edges)for(int sign=-1;sign<=1;sign+=2){
            V l=sign*e.a,r=sign*e.b;
            int best=int.MinValue;
            Test chosen=default;
            foreach(Pair q in p.pts){
                int c=l.Cross(q.a)+r.Cross(q.b),u=l.Cross(q.b)+r.Cross(q.a),v=l.Dot(q.b)-r.Dot(q.a);
                int h=5*c+(4-half)*u+(3+half)*v;
                if(h>best){best=h;chosen=new Test(l,r,c,u,v);}
            }
            t.Add(chosen);
        }
        return t.ToArray();
    }
    static bool Hit(V p,V q,int a,int b,int half)
    {
        int id=(a*12+b)*2+half;
        Test[] tt=tests[id]??(tests[id]=Build(a,b,half));
        Span<double> from=stackalloc double[16], to=stackalloc double[16];
        int gaps=0;
        const double eps=1e-12;
        double lo=0,hi=0.4142135623730950488;
        foreach(Test t in tt){
            V l=t.a,r=t.b;
            int c=t.c+l.Cross(p)+r.Cross(q),u=t.u+l.Cross(q)+r.Cross(p),v=t.v+l.Dot(q)-r.Dot(p);
            if(half!=0){int tmp=u;u=v;v=tmp;}
            int f=c-u,g=c+u;
            if(f==0){
                if(v==0){if(g<=0)return false;continue;}
                double z=-g/(2.0*v);
                if(v>0)lo=Math.Max(lo,z);else hi=Math.Min(hi,z);
            }else{
                int disc=v*v-f*g;
                if(disc<=0){if(f<0)return false;continue;}
                double s=Math.Sqrt(disc),a1=(-v-s)/f,b1=(-v+s)/f;
                if(f<0){lo=Math.Max(lo,b1);hi=Math.Min(hi,a1);}
                else if(a1<hi&&b1>lo){
                    if(a1<=lo)lo=b1;
                    else if(b1>=hi)hi=a1;
                    else{from[gaps]=a1;to[gaps++]=b1;}
                }
            }
            if(lo+eps>=hi)return false;
        }
        for(int i=0;i<gaps;i++)if(from[i]<=lo+eps&&to[i]>lo){lo=to[i];i=-1;}
        return lo+eps<hi;
    }
    static int Rotate(int d)
    {
        if(d<4)return 4+2*(d&1)+((d&2)==0?1:0);
        if(d<8)return 2*(d&1)+((d&2)==0?0:1);
        return 8+((d&1)==0?2:0)+((d&2)==0?0:1);
    }
    public static int Mask(int x,int y,int z,int w,int a,int b)
    {
        V p=new V(30*x,30*y),q=new V(-30*z,-30*w);
        int hit=0;
        for(int k=0;k<4;k++){
            if(Hit(p,q,a,b,0)||Hit(p,q,a,b,1))hit|=1<<k;
            q=q.Turn();b=Rotate(b);
        }
        return hit;
    }
}
#endif


