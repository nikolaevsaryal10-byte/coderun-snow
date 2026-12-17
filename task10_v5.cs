// CodeRun Snow Challenge 2026, #10, v5. Standalone managed C#, .NET 8.
// Units: cube centres on Z^3. Search from goal to straight; reverse the turns.
using System;
using System.IO;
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
        data=Convert.FromBase64String(Geometry);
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

    private static readonly byte[] direct=new byte[32];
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
                int i=n<=10 ? (n-2)/2 + ((t&1)!=0 ? (t+1)/2 : -t/2) : Outer(pending);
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
            int i=n<=10 ? (n-2)/2 + ((t&1)!=0 ? (t+1)/2 : -t/2) : Outer(pending);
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
            int m=Blocked(i);
            for(int w=1;w<=3;w++){
                int d=Way[16*((w-v)&3)+m];
                if(d!=0&&Close(q^((ulong)(v^w)<<sh),id,i*8+3-d))return true;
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
    private static void Solve(ulong q)
    {
        last=uint.MaxValue>>(32-n);
        Array.Clear(witness,0,n);
        if(ptr+240>output.Length)Array.Resize(ref output,output.Length*2);
        if(q==0){output[ptr++]=48;output[ptr++]=10;return;}
        if(Build(q,true)){
            if(data==null)Init();
            int depth=Greedy(q);
            if(depth>=0){
                Number(depth);output[ptr++]=10;
                while(depth!=0)Command(direct[--depth]);
                return;
            }
            Build(q,false);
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
    private static void Main()
    {
        Stream stdin=Console.OpenStandardInput(),stdout=Console.OpenStandardOutput();
        byte[] input=new byte[16384];
        int used=0,nread;
        while(used<input.Length-1 && (nread=stdin.Read(input,used,input.Length-1-used))!=0)used+=nread;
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
        stdout.Write(output,0,ptr);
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
    private const string Geometry=
            "AQACFAD+AP4A/gD+AP4A/gD+A8oEFAUCBsYHAggCCRAKAgu0DAIIAg0ODgIPAgkQCgILogwCEAILDhECEgINDg4CEwIUAhUOFgIXkAwCGAIZEBoC" +
            "Gw4ZAg4CHAINDA4CHQIcAh4OHwIgfgwCIQIiEBoCIxAOAg8CJAwiAg4CDwINDA4CHQIPAiUOJgInbAwCKBIaAikQKgIPAikOIgISAisMKAINAhMC" +
            "LAINCg4CHQIPAi0OLl4vEhoCKhIwAigQDgIxAigODgIPAjIMDQIOAg8CDQozAh0CMAI0AjUMLkw2EhoCKhIaAjcQDgI4AjkODgIPAjoODgI7AjwM" +
            "DQIOAg8CMwozAh0CHQI9Aj5+GRQoEg4CPw4ZAg4CDwJAREECBBBCAkMCRLJFAggCRg5HAkMCCRAKAkiiSQJKDkoCSwIIAg4OTAIKAk2iTgILEAwC" +
            "CAJKDE8CDgJQAh0OUQIKAlKQUwILEAwCCAILDhECVAJVDA0CDgJUAlYCVwxYAgoCUn5ZAgsQDAIIAloOWwISAgsOTwJMAlwCDQoNAg4CEwJdAl4M" +
            "CQIKAlJsXwILEAwCYAJbEBICKBAOAgoCCwxPAg4CDwINCg0CDgITAgoCCQxhAmICUlpjAmQQDAJlAlsQGgILEA4CZgILDhECDwJnDE8CDgIPAg0K" +
            "DQIOAh0CaAIJDGkCagJSSGsSDAIZEhoCbBAOAg8CbRASAm4ObQJMAgoCbwoZAg4CEwIKAg0IDQIOAh0CDwIokigSDgIoEA4CDwJARkECQBBFAkMC" +
            "BA5CAkMCRKBFAnACRA5xAnICRg5HAnMCdAJ1DnYCd5BOAkQQRQIIAkoMeAJHAnkCeg5RAgoCe45FAnwCfRBJAn4CfwyAAksCCAIODA4CTAIKAgkO" +
            "gQKCAoN8RQKEAoUQhgILEAwCCAKHCogCiQIOAhwCDgwOAhMCCgKKDjUCSGyLAk0ShgILEAwCCAILDhECjAJKCkoCTwIOAowCHQwdAhMCCgJIaosC" +
            "TRKGAgsQDAIIAo0OEQISAgsOEQJMAo4CSghKAk8CDgITAo8CHQodAhMCCgKQWIsCUhJOAgsQDAIIAlsQEgIoEEwCCgILDE8CTAIKAkoIkQINAg4C" +
            "EwIKAh0KHQJRAgoCUkZSFAsSDAJbEhICNxAOAgoCOg4OAg8CCwxPAg4CDwJVCA0CDQIOAhMCCgILkJISEQILEBECMAKTSEEClBKVApYOlwJFApgC" +
            "BAxCApUCmQKajEUCmwKcEEECnQ6cAkUCngJGDEcCQgKeAp8OoAKUflMCRBBFAggCRA5xAqECVQxGAkcCoQKiAlcMWAIKAoN8RQKEAoUQcgJEEEUC" +
            "CAKjCogCiQJHAp4CDgwOAqQCCgKlDjUCSGxTAqYQcQJZAoMQSQKnAqgMiAJLAggCSgpKAhECTAIKAlcMWAIJAqkCTWpZAqoQRQIIAqsQSQILEAwC" +
            "CAKsDK0CDgIKAgYKTwIOAkwCCgIJDAkCCgJFWq4CRBBFAq8CTRCGAgsQDAIIAgsOEQKwAgsMTwIOArECDQoOAg4CEwIKAgkMsgKzArRGRQK1ArYQ" +
            "RQJNEoYCCxAMAggCCw4RAjACCw4RArcCuAK5CLoCTwIOAjACuwIOCA4CDgITAgoCvAy9Ar42SBRNFAsSDAK/EBECEgLADhkCTALBAgsMEQJMAgoC" +
            "wgbDAkoCTwIOAhMCxAIooigSDgLFSkECxhJBAkAQRQJDAscMxgJFAkMCBAxCAkICQwLIekUCyQLKEEECyxBFAkMCzAzKAkUCQwJGDEcCQgJDAs0O" +
            "zgKUbFkCRBBFAggCzw53AnICRA7QAkkC0QJGCkYCRwJzAtICXgwJAgoCSGpBAncScgJEEEUCCAJEDnEC0wJKCkoCeAJHAtMCegx6AqQCCgJ3alkC" +
            "1BBFAggCqxBJAkQQRQIIAtUMrQJHAggCBgp4Ag4CTAIKAgkMCQIKAtZYRQLXAkgQSQJxElkCRBBJAggCCw5LAggC2ApKAhECTAIKAg4KDgJMAgkC" +
            "CgLZDNoCSEhFAkgS2wLcEHECrgLdEEkC3gILDgwCCALfDOACDgIKAkoISgJKAhECTAIKAg4KDgLhArIC4gJIRE4CTRJZAkQQRQIIApAQSQILEAwC" +
            "CAILDhECUAILDJECDgJQAkoISgJPAg4CTAIKAuMKUQIJAgoCRFpNFAsSDAILEBECVAILDhECMAJWAgsKTwIOAlQCVgLkoOUSEQLmTEEC5xJBAugQ" +
            "lAJDAukOxgIFAuoM5wKXAgUCBAxCAkICQwLraEUCQBJBAuwQlAJDAuwOygJyAu0MQAKXAnMC7gJGCkcCQgJDAu8OlFzwAkQQRQLxAncQcgJAEEUC" +
            "CAJEDNACRQJDAkYKRgJHAnMCCAIJDPIC8wJIWEECdxJyAkQQRQIIAvQOcQJyAkQOcQJJAvUCSghKAngCRwJzAvYCegp6AqQCCgJFWPcCRBBFAvgC" +
            "dxByAkQQRQIIAkQOcQL5AgsMeAJHAvoCRgoOAg4CpAIKAgkM+wL8AkhGRQJIEtsC/RBxAvcC/hBJAv8CRA5FAggCAA0BA0cCCAJKCEoCSgIRAkwC" +
            "CgIOCg4C4QL7AgIDA0VZAnESWQJEEEUCBAMFEU4CRBBJAggCCw5LAggCCwwGA0wCCgJKCAcDEQIOAlECCgIJCgkCCQIIA0U0RBJFAkgSSQIJEXEC" +
            "WQJ9EEkCCgMLDksCCAILDYACDAMKAgsKSgIRAkwCCgIOCA4CDgJMAgkCDQMOa4UUCxIMAgsQEQIPAxANiQIOAg8DC7QRT0ECQBJBApQSQwJAEEEC" +
            "QBBFAkMCEgtAApcCQgJDAgQKQgJCAkMCE1kUE0EClBIVA0AQRQIWA0AORQJDAhcNlwJFAkMCRgoEAkICFQMYAzUMlEoZAxoRRQIbA3cQQQJEEEUC" +
            "HANEDnECQwIdDdACRQJDAkYKRgJHAkICHgMJDB8DIAOQRkEClBJOAkQQRQIIAncQcgJAEEkCCAJEDNACSQIIAkoIkQJGAkcCcwIIAnoKegJRAgoC" +
            "IUVFAiIDIxFFAncScgJEEEUCCAJEDnECFQNEDnECJAMlAyYJJwN4AkcCFQMoAw4IDgIOAqQCCgIpDSoDSDZOAncSWQJEEEUCCAKQEEkCRBBFAggC" +
            "RA5xAnkCCwyRAkcCeQJKCEoCeAIOAkwCCgLjClECCQIKAkU0RBJFAkgSSQIrEXECWQJ9EEkCLANEDi0DCAIuDYACSwIIAgsKSgIRAkwCCgIOCA4C" +
            "DgJMAgkCLwNIMEgUkBREEkUCkBJJAkQQSQIIAgsOSwIIAgsMkQJMAgoCMAdKAkoCkQIOAkwCCgKmfDEVCxJLAqgOMgMMAwD+7AYTA0ASQQKUEpUC" +
            "QBBFAjMDNA9FAkMCQA5FAkMC7ApAApcCRQJDAgQKNQNCApUCNgMTRTcTQQKUEkECOBFFAjkDOg9FAkMCOw9FAjwDPQ2XAkUCQwI+CwQCQgJCAj8D" +
            "lERAE0UCnBJBAkERRQJDAkIRcgJDD0IDSQIIAkQLnAJFAnMCCAJGCEYCRwJCAkMClESUFEQSRQJ3EnICOBFFAggCOw9FAkMCRAzQAkUCQwJVCEYC" +
            "RgJHAnMCCAJFQ0gUdxREEkUCRhFxAnICRw+cAkkCSANEDHECSQIIAkkHSgNKAngCRwJzAksDRGh3FEQSRQJEEHECoQJEDnECFQOiAgsKeAJHAqEC" +
            "ogJMe4UURBJFAkQQcQJNA04NiQJHAk0Dpo4xFUQSLQOoDjIDSwIA/gD+Tw1QFUASRQJRD1ADRQJSA1ONnBRAEkUCVA+cAkUCQwJAoEASRQJAEEUC" +
            "QwJEoFUTcQJEEHECFQNAtEASRQJWtVcTcQJEyAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAYABgAGAAYABgAGAAYABgAGAAYABgAGAAwADAASABIA" +
            "GAAeABgAHgAkACoAMAA2ADwAPAA8ADwAQgAAAEIAAABCAEIAAAAAAEgATgBUAFoAYABmAGwAcgB4AH4AhACKAJAAkACQAJAAlgCQAJwAkACiAKIA" +
            "kACQAKgAqACuALQAqACuAKgAtACoAKgAqAC6AEgATgBUAFoAwADGAMwA0gDYAH4AhADYAJYAnACiAKIAlgCiAJwAogAAAKIAogCiAN4A5ACoAKgA" +
            "3gCoAOQAqAAAAKgAqACoAOoA8AD2APYA6gD2APAA9gAAAPYA9gD2APwA/AACAQgB/AACAfwACAH8APwA/AAAAEgATgBUAFoAwADGAMwA0gAOAX4A" +
            "hAAUAagAqACuALQAqACoAKgAqACoAKgAqACoAKgAqACoAKgAqACoAKgAqACoAKgAqACoAOoA8AD2APYA9gD2APYA9gD2APYA9gD2ABoBIAEmASwB" +
            "MgEmATgBLAEAAD4BRAGiAKgAqACoAKgAqACoAKgAqACoAKgAqAD8AEoBUAGoAKgAqACoAKgAqAD2AKgAqACoAN4A5ACoAKgAqACoAKgAqAD2AKgA" +
            "qACoAAAAAADqAPAAVgFcAWIBXAEAAFwBaAFcAW4BdAGoAKgAegHeAIAB5AAAAKgAhgGoAFYBYgGMAZIBmAGMAZ4BkgEAAKQBqgH2ALABtgG8AcIB" +
            "AgHIAQgBzgH8ANQB2gEAAAAAAADgAeYB7AHyAfgB8gEAAEQBAAD+AagAqAACAQgBqACoAKgAqACoAKgAqAD8AEoBUAGoAKgAqACoAKgAqACoAKgA" +
            "qACoAAQCCgK8AcIBAgEQAggBFgL8ABwCIgIAAOoA8AD2APYA6gD2APAA9gAoAvYA9gD2AN4A5ACoAKgAqACoAKgAqACoAKgAqACoAC4CNAJ6AYAB" +
            "mAGGAZ4BhgEAAIYBOgJAAgAAAABGAkwCLgI6AjQCOgIAAKoBAACGAcgBzgEAAAAAUgJYAlICXgLUAQAA1AEAAAAAAADyAfIBAAAAAAAAAAAAAGQC" +
            "AADyAagAqAACAQgBqAD8AKgA/ACoAPwAqAD8APwA/AACAQgB/AACAfwACAH8APwA/ABqAhACFgIAAAAAcAJ2AnACfAIcAgAAHAIAAAAAAACGAYYB" +
            "LgI6AjQCOgIAAIYBAACGAQAAAAA6AjoCAAAAAAAAAAAAAIICAAA6AlICUgIAAAAAAAAAAAAAAABSAgAAiAIAAPwA/AACAQgB/AD8APwA/AD8APwA" +
            "/AD8AGoCagIAAAAAAAAAAAAAAABqAgAAagIAAKgAqACOApQCqACoAKgAqACoAKgAqACoAHACcAIAAAAAAAAAAAAAAABwAgAAmgIAAFYBYgH2APYA" +
            "6gDqAPAA8AAAAPYAXAH2AAAAAAA6AjoCAAAAAAAAAAAAADoCAAA6AqACpgKsArICwADGAMwA0gAOAX4AhAAUAfwA/AACAQgB/ACwAfwAtgH8APwA" +
            "/ADaAeoA8ACoAKgAqACoAKgAqAD2AKgAqACoALgCvgLqAPAAxALKAsQC0AIAANYCaAHWAvwA/AACAQgB/AAEAvwACgL8APwA/AAiAt4A5ACuALQA" +
            "qACoAKgAqACoAKgAqACoAC4CNALqAPAAqgHcAqoB4gIAAKQBaAGkAQAAAAAAAAAAAAAAAAAAAAAAAAAAAAA6AvwA/AACAQgB/ACwAfwAtgH8APwA" +
            "/ADUAfwA/AACAQgB/AACAfwACAH8APwA/ADUAeoA8AD2APYA6gD2APAA9gDoAvYA9gD2AAIBCAHuAvQC+gL6AvoC+gL8AAAD+gIAAPwA/AACAQgB" +
            "/AACAfwACAH8APwA/AAcAuoA8ACoAKgA9gD2APYA9gD2AKgA9gCoAPwA/AACAQgB/AAEAvwACgL8APwA/AAcAuoA8AD2APYA6gD2APAA9gCCAvYA" +
            "9gD2AAYDDAMAAAAA1AESA9QBGAP6AmoC+gIAAB4DJAMAAAAAHAIqAxwCMAP6AmoC+gIAADYDNgM2AzYDNgM8AzYDQgM2AzYDNgM2A5AAkACQAJAA" +
            "SAOQAE4DkACQAJAAkACQAJAAkACQAJAAVAOQAFoDkACQAJAAkACQAKIAogCiAKIAlgCiAJwAogCiAKIAogCiADYDNgM8A0IDNgM8AzYDQgM2AzYD" +
            "NgMAAJAAkACQAJAAkACQAJAAkACQAJAAkACQAKgAqACoAKgAqACuAKgAtACoAKgAqACoAEgATgBUAFoAwADGAMwA0gB4AH4AhACKAJAAkABgA2YD" +
            "kABgA5AAZgOQAJAAkAAAAJAAkACQAJAAkACQAJAAkACiAJAAkACQAKgAqACuALQAqACuAKgAtACoAKgAqAAAAEgATgBUAFoAwADGAMwA0gBsA34A" +
            "hAByA6gAqACoAKgAqACoAKgAqAD2AKgAqACoAJAAkABgA2YDkACQAJAAkACQAJAAkAA2A0gDTgOQAJAASAOQAE4DkAA+AZAAkACQAKgAqACuALQA" +
            "qACoAKgAqACoAKgAqAD8AOoA8AD2APYA6gD2APAA9gBcAfYA9gD2AN4A5ACoAKgA3gCoAOQAqACkAagAqACoAJAAkABgA2YDkACQAJAAkACQAJAA" +
            "kACQAEgDTgOQAJAASAOQAE4DkABEAZAAkACQAOoA8ACoAKgA9gCoAPYAqAD2AKgA9gCoAKgAqACuALQAqACuAKgAtACoAKgAqAB4AwAAAAAAAAAA" +
            "AAAAAAAAAAAAAAAAAAAoAt4A5ACoAKgA3gCoAOQAqACGAagAqACoAN4A5ACoAKgA3gCoAOQAqACqAagAqACoAEgDTgOQAJAASAOQAE4DkAAAAJAA" +
            "kACQAGoCagIAAAAAAAAAAAAAAAAAAwAAagIAAKgAqACOApQCqACoAKgAqACoAKgAqAD8AH4DhAP2APYA6gD2APAA9gAAAPYA1gL2AIoDkAP2APYA" +
            "6gD2APAA9gAAAPYApAH2AN4A5ACoAKgA3gCoAOQAqAA6AqgAqACoAJYAnACQAJAASAOQAE4DkAAAAJAAkACQAJYDnAMmASwB4AEmAeYBLAEAAD4B" +
            "/gGiAOoA8ACoAKgA3gCoAOQAqAAAAKgAqACoAKIDqAOMAZIBRgKMAUwCkgEAAKQBhgH2AJYAnACQAJAAJgGQACwBkAAAAJAAogCQALABtgG8AcIB" +
            "sAECAbYBCAH8ANQB/AAAAOwB+AEmASwBrgP+AbQD/gEAAD4B8gE+AeoA8AD2APYA6gD2APAA9gDEAvYA9gD2AAQCCgK8AcIBBAICAQoCCAH8ABwC" +
            "/AAAAOoA8AD2APYA6gD2APAA9gCqAfYA9gD2AOoA8ACoAKgAjAGoAJIBqAAAAKgA9gCoAC4CNAKMAZIBugOGAcADhgEAAKQBOgKkAbABtgHGA8wD" +
            "yAHUAc4B1AHaAVIC2gEAAAIBCAEAAAAA1AESA9QBGAPaAYgC+gIAAKgAqADSA9gDqACoAKgAqACoAKgAqAD8AAIBCAEAAAAAHAIqAxwCMAMiApoC" +
            "+gIAAAQCCgLeA+QDEAIcAhYCHAIiAnACIgIAADIBOAEmASwBGgEmASABLAEAAEQBPgGiAJAAkACQAJAAkACQAJAAkACQAJAAkAA2A5AAkACQAJAA" +
            "SAOQAE4DkACiAJAAkACQAJAAkACQAJAAVAOQAFoDkACiAJAAkACQABoBIAHqA+oDAACWAAAAnAAAAPAD6gPqA3oBgAHeAOQAbgGoAHQBqAAAAIYB" +
            "qACoAJgBngGMAZIBVgGMAWIBkgEAAKoBpAH2AJAAkACQAJAAkABgA5AAZgOQAJAAkAA2A6gAqACoAKgAqACuAKgAtACoAKgAqAD8AJYAnACiAKIA" +
            "lgCiAJwAogDqA6IAogCiAKgAqACoAKgA3gCoAOQAqACoAKgAqACoAPYD/AMCBAgE9gMCBPwDCAQOBBQEFAQAAJYAnACiAKIAlgCiAJwAogAAAKIA" +
            "ogCQAJAAkAA8A0IDkAA8A5AAQgOQAJAAkAAAAAAAAAAaBBoEAAAaBAAAGgQAAAAAAADyAR4DJAPeA+QDHgPeAyQD5AMiAhwCHAIAAKgAqAACAQgB" +
            "qAACAagACAGoAKgAqAAAAOoA8AD2APYA6gD2APAA9gAAAPYA9gCoAAAAAAAoAigCAAAoAgAAKAIAAAAAAAA6AjYDNgM8A0IDNgM8AzYDQgOQADYD" +
            "NgMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADyAZAAkABgA2YDkABgA5AAZgOQAJAAkAAUBEgDTgOQAJAAkACQAJAAkACiAJAAkACQALoAugAAAAAA" +
            "cAIAAHACAAC6AHACcAIAAPwA/AACAQgB/AACAfwACAGoAPwA/AAAAKgAqACuALQAqACuAKgAtACoAKgAqAAcAgAAAAA6AjoCAAA6AgAAOgIAADoC" +
            "AACGAUgDTgOQAJAAkACQAJAAkACQAJAAkACQAOoA8AD2APYA9gD2APYA9gD2APYA9gCoAPwA/AC8AcIBAgECAQgBCAH8APoC/AAAAAAAAADqAPAA" +
            "VgFcAWIBXAEAAFwBaAHWAgAAAADqAPAAVgFcAWIBXAEAAFwBaAGkAZAAkABgA2YDkABgA5AAZgOQAJAAkAAOBKgAqACuALQAqACuAKgAtACoAKgA" +
            "qAAiAvwA/AAgBCYE/AACAfwACAH8APoC/AAAACwEMgQsBDIENgM4BDYDPgQ2AzYDFAQUBJAAkACQAJAAkABgA5AAZgOQAJAAkACQAJAAkACQAJAA" +
            "lgCQAJwAkACQAJAAkACQAEQESgREBEoENgNQBDYDVgQ2AzYDXARcBJAAkACQAJAAkABiBJAAaASQAJAAkACQAGQCZAJkAmQCAADqAwAA6gMAAAAA" +
            "6gPqA24EbgRuBG4EAADqAwAA6gMAAAAA6gPqAzwDQgN0BHoELASABDIEhgQ2Aw4EFAQAAOwB+AHyAfIBAADgAQAA5gEAAAAARAH+AZAAkACQAJAA" +
            "kAA8A5AAQgOQAJAAkAA2AzwDQgOMBJIERASABEoEhgQ2A5gEXAQAAJYAnACiAKIAlgCiAJwAogAaBKIAogCiAJgBngGGAYYBLgJ6ATQCgAEAADoC" +
            "hgFAAi4CNAI6AjoCAABGAgAATAIAAAAAqgGGAaIAogCQAJAAlgCQAJwAkACiAKIAkACQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAaBHACcAIAAAAA" +
            "ugAAALoAAAC6AHACcAIAAKgAqACoAKgA3gCoAOQAqAD2AKgAqACoAAAAAAA6AjoCAAA6AgAAOgIAAAAAOgKGAQAAAAAAAAAAAAAAAAAAAACeBAAA" +
            "AAAAADIBOAEmASwBMgEmATgBLAEAAD4BPgGiAAAAAAAAAAAAAAAAAAAAAABqAgAAAAAAAJgBngGMAZIBmAGMAZ4BkgEAAKQBpAH2ADYDNgOkBKoE" +
            "LAQ8AzIEQgM2AzYDNgMAAJAAkABgA2YDkABgA5AAZgOQAJAAkACeBPwA/ACwBLYEBAICAQoCCAH8APwA/AAAAKgAqACuALQAqACuAKgAtACoAKgA" +
            "qABqApYAnACQAJAAlgCQAJwAkAAAAJAAogCQAOwB+AE+AT4BvATgAcIE5gEAAEQB8gE+AeoA8AD2APYA9gD2APYA9gDWAvYA9gD2AOoA8AD2APYA" +
            "9gD2APYA9gCkAfYA9gD2AOoA8ACoAKgA6gCoAPAAqAAAAKgA9gCoAC4CNAKkAaQByARGAs4ETAIAAKoBOgKkASwEMgQCBAgEDgTUBA4E2gQOBBQE" +
            "4AQAAAAAAAD+Af4B7AHgAfgB5gEAAEQB8gE+AZAAkAA8A0IDkAA8A5AAQgOQADYDkAAAAOYE7ASoAKgAqACoAKgAqAD2AKgAqACoAAAAAABoAWgB" +
            "AAAoAgAAKAIAACgCAADEAgQCCgLeA+QDIgLyBCIC+AQiAhwCugAAAKgAqAACAQgBqAACAagACAGoAPwAqAAAAAAAAABoAWgBAAAoAgAAKAIAACgC" +
            "AACqAS4CNAJ6AYAB/gSGAQQFhgEAAIYBOgJAAgAAAACGAYYBLgJGAjQCTAIAAKoBOgKkAZAAkAA8A0IDNgM8AzYDQgOQADYDNgMAAAADAAMAAAAA" +
            "iAIAAIgCAAD6AgAAAAMAAAADAAMAAAAAmgIAAJoCAAD6AgAAAAMAAFYBYgEKBRAFygLqANAC8AAAAPYAXAH2ALoAugDeA+QDugAWBboAHAV4A3AC" +
            "ugAAAKgAqAACAQgB/AACAfwACAGoAPwA/AAAAFYBYgGMAZIB3ALqAOIC8AAAAPYAXAH2AHQEegR0BHoELAQCBDIECAQOBA4EngSeBJAAkACQAJAA" +
            "kAA8A5AAQgOQAJAANgM2A4wEkgSMBJIERAQiBUoEKAWYBJgEngSeBC4FLgU0BToFdAQAAHoEAAAUBBQEAAAAAAAAAAAAAAAAAADyAQAA8gEAAAAA" +
            "ZALyAZAAkAA2AzYDkAA8A5AAQgOQAJAANgM2AzYDNgM8A0IDNgM8AzYDQgM2AzYDNgOeBEAFQAVGBUwFjAQAAJIEAABcBFwEAAAAAC4CNAI6AjoC" +
            "AACGAQAAhgEAAAAAhgGGAQAAAAAAAAAAAAA6AgAAOgIAAAAAggI6AgAAAAAAAAAAngQAAJ4EAABSBZ4EAAAAAJAAkACQAJAAkABiBJAAaASQAJAA" +
            "kAA2A5YAnACiAKIAWAWiAF4FogAAAD4BogCiAJYAnACiAKIAZAWiAGoFogAAAHAFogCiAKIAogCiAKIAlgCiAJwAogCiAKIAogCQACwEMgQ8A0ID" +
            "NgOkBDYDqgQ2AzYDNgMAAAQCCgICAQgB/ACwBPwAtgT8APwA/AAAACwEMgR2BXwFLAR2BTIEfAU2Aw4EDgQAALwEwgQmASwBvAQmAcIELAEAAP4B" +
            "/gE+AQQCCgKCBYgFBAKCBQoCiAX8ACICIgIAAKIDqAPeAOQAogPeAKgD5AAAAIYBhgGoAMgEzgSMAZIByASMAc4EkgEAAIYBhgGkAUgDTgOQAJAA" +
            "SAOQAE4DkACiAJAAkACQAPYD/AMCBAgE9gM0BfwDOgUOBBQEFAQAAJAAkAAsBDIEkABgA5AAZgOQAJAAkAAAAAAAAABEAUQBAADyAQAA8gEAABoE" +
            "GgREAR4DJAPeA+QDHgN2AiQDfAIiAhwCHAIAAKgAqAAEAgoCqACuAKgAtACoAKgAqAAAAN4A5ACoAKgA3gCoAOQAqAD2AKgAqACoAAAAAACqAaoB" +
            "AAA6AgAAOgIAACgCKAKqAd4A5ACoAKgA3gCoAOQAqACoAKgAqACoAAIBCAG8AcIBAgHUAQgB1AH8APoC2gEAAAIBCAG8AcIBAgEcAggBHAL8APoC" +
            "IgIAAC4FLgUuBS4FdAQAAHoEAAAUBBQEAAAAADYDNgM2AzYDkAA8A5AAQgOQAJAANgM2A54EngSeBJ4EFAQAABQEAAAUBBQEAAAAAJ4EngSeBJ4E" +
            "XAQAAFwEAABcBFwEAAAAAEAFQAVABUAFjAQAAJIEAABcBFwEAAAAAAAAAAAAAAAALgUAAC4FAAAuBY4FAAAAAAAAAAAAAAAAngQAAJ4EAACeBJ4E" +
            "AAAAAAAAAAAAAAAAQAUAAEAFAABABZQFAAAAAJYAnACWAJwAGgGiACABogAAAOoDogCiAAAAAAAAAAAAAAA6AgAAOgIAAAAAOgI6AkgDTgOQAJAA" +
            "lgCQAJwAkAAAAJAAkACQAOAB5gEmASwBlgMmAZwDLAEAAP4BPgGiAN4A5ACoAKgA6gCoAPAAqAAAAKgAqACoAEYCTAKMAZIBogOMAagDkgEAAIYB" +
            "pAH2ADwDQgM8A0IDNgOABDYDhgQ2AzYDmgUAABoBIAHqA+oDAACWAAAAnAAAAPAD6gM+ARoBIAHqA+oDAACWAAAAnAAAAPAD6gNwBZYAnACQAJAA" +
            "lgCQAJwAkAAAAKIAkACQALwEwgTgAeYB7AE+AfgBPgEAAPIBRAE+AaIAogCiAKIAlgCiAJwAogA+AaIAogCiAKIAogCiAKIAlgCiAJwAogBwBaIA" +
            "ogCiAOoA8ACoAKgA6gCoAPAAqAAAAPYAqACoAMgEzgRGAkwCLgKkATQCpAEAADoCqgGkAfYD/AM0BToF9gMCBPwDCAQOBBQEFAQAAJAAkABgA2YD" +
            "kAAsBJAAMgSQAJAAkAAAAAAAAADyAfIBAABEAQAARAEAABoEGgREAR4DJAN2AnwCHgPeAyQD5AMiAhwCHAIAAKgAqACuALQAqAAEAqgACgKoAKgA" +
            "qAAAAAAAAAA6AjoCAACqAQAAqgEAACgCKAKqAZAAkABgA2YDkABgA5AAZgOQAJAAkAAuBaAFpgUmASwBoAUmAaYFLAEAAKIAogCiAJAAkABgA2YD" +
            "kABgA5AAZgOQAJAAkAA2A6gAqACuALQAqACuAKgAtACoAKgAqAD8AKgAqACuALQAqACuAKgAtACoAKgAqABwAqwFsgWMAZIBrAWMAbIFkgEAAPYA" +
            "9gD2AI4FjgUAAAAAjgUAAI4FAAAUBAAAngQAABoBIAEmASwBuAUmAb4FLAEAAD4B6gOiAJoCmgIAAAAAmgIAAJoCAAAcAgAAagIAAKgAqACoAKgA" +
            "qACoAKgAqAD2AKgAqAD8AFYBYgGMAZIBxAWMAcoFkgEAAKQBXAH2ACwEMgTUBNoELAR2BTIEfAU2Aw4EDgQAAOoA8AD2APYA6gD2APAA9gBoAfYA" +
            "9gD2AAQCCgLyBPgEBAKCBQoCiAX8ACICIgIAAAAAAAAAAAAALgUAAC4FAAAuBS4FAAAAAAAAAAAAAAAAQAUAAEAFAABABUAFAAAAAJAAkACQAJAA" +
            "SANgA04DZgOQAJAAkACQADYDNgMsBDIENgM8AzYDQgM2AzYDNgMOBJAAkACQAJAAlgCQAJwAkACiAJAAkACQAEQBRAHQBdYF7AGWAPgBnAAAAPAD" +
            "PgE+ATYDNgNEBEoENgM8AzYDQgM2AzYDNgOYBNwF3AXiBegF7gWWAPQFnAAAAPADcAVwBSYBLAGQAJAAlgCQAJwAkAAAAKIAkACQACwEMgQ8A0ID" +
            "LASABDIEhgQ2AzYDFAQAAK4DtAP+Af4B7AEmAfgBLAEAAPIBPgE+AZYAnACiAKIAlgCiAJwAogBEAaIAogCiAEQESgQ8A0IDRASABEoEhgQ2AzYD" +
            "XAQAAJYAnACiAKIAlgCiAJwAogDcBaIAogCiAIwBkgGoAKgA6gCoAPAAqAAAAPYAqACoALoDwAOGAYYBLgKMATQCkgEAADoCpAGkAQ4EDgTUBNoE" +
            "LAQCBDIECAQOBOAEFAQAAOwB+AHgAeYBAAD+AQAA/gEAAPIBRAE+AZAAkAA8A0IDkAA8A5AAQgOQAJAANgMAAJAAkACQAJAA+gWQAAAGkACiAJAA" +
            "kACQAAAAAAAaBBoEAADwAwAA8AMAAAAAGgREASICIgLyBPgEBALeAwoC5AMiAroAHAIAAKgAqAACAQgBqAACAagACAGoAKgA/AAAAAAAAAAaBBoE" +
            "AADwAwAA8AMAAAAAGgTcBf4EBAWGAYYBLgJ6ATQCgAEAADoChgFAAi4CNAJGAkwCAACGAQAAhgEAADoCqgGkAY4FjgUAAAAAjgUAAI4FAAAUBJ4E" +
            "AAAAALgFvgUmASwBGgEmASABLAEAAOoDPgGiAJAAkACQAJAAkACQAJAAkACiAJAAkAA2A5oCmgIAAAAAmgIAAJoCAAAcAmoCAAAAAMQFygWMAZIB" +
            "VgGMAWIBkgEAAFwBpAH2AK4AtAAGBgwGrgAGBrQADAaoAKgAqAAAAJAAkAA8A0IDkAA8A5AAQgOQADYDNgMAAKgAqAACAQgBqAACAagACAGoAPwA" +
            "/AAAAEQBRAFEAUQBAACWAAAAnAAaBBoEPgE+ATwDQgM8A0IDPAOABEIDhgQ2AzYDUgVSBZAAkACQAJAAVANiBFoDaASQAJAAkACQANwF3AXcBdwF" +
            "AACWAAAAnAAaBBoEcAVwBTYDNgMsBDIENgM8AzYDQgM2AzYDNgMUBDYDNgM8A0IDNgM8AzYDQgM2AzYDNgMUBJYAnACiAKIAlgCiAJwAogBkAqIA" +
            "ogCiAJoFmgWaBZoFPAMSBkIDGAY2A5oFUgUAADYDNgM8A0IDNgM8AzYDQgM2AzYDNgNcBKIAogCiAKIAlgCQAJwAkACiAKIAkACQADYDNgNEBEoE" +
            "NgM8AzYDQgM2AzYDNgNcBKgAqACoAKgA3gCuAOQAtACoAKgAqACoAJYAnACiAKIAlgCiAJwAogBuBKIAogCiAHQEegQUBBQELAQCBDIECAQOBA4E" +
            "LgUAABQEFAQeBiQGPAMAAEIDAAAOBJoFjgUAAJAAkACQAJAAkAAqBpAAMAaQAJAAkAA2A1wEXAQ2BjwGPAMAAEIDAACYBJoFlAUAAIwEkgRcBFwE" +
            "RAQiBUoEKAWYBJgEQAUAADYDNgM8A0IDkAA8A5AAQgOQADYDNgMAAI4FjgUAAAAAUgUAAFIFAACaBVIFAAAAAJQFlAUAAAAAUgUAAFIFAACaBVIF" +
            "AAAAANAF1gWWAJwAGgEmASABLAEAAOoDogCiALoAugAWBRwFugDeA7oA5AN4A7oAcAIAAPwA/AACAQgBqAACAagACAGoAPwA/AAAAOIF6AWWAJwA" +
            "GgFCBiABSAYAAOoDogCiACwEMgR2BXwFLATUBDIE2gQ2Aw4EDgQAAJYAnACiAKIAlgCiAJwAogDwA6IAogCiAAQCCgKCBYgFBALyBAoC+AT8ACIC" +
            "IgIAABQEFAQUBBQEPAMCBEIDCAQOBA4EngSeBJAAkACQAJAAkAAqBpAAMAaQAJAAkACQAFwEXARcBFwEPAMiBUIDKAWYBJgEngSeBKIAogCiAKIA" +
            "TgaiAFQGogDqA+oDogCiABQEFAQeBiQG9gMAAPwDAACaBZoFngQAAFwEXAQ2BjwGWgYAAGAGAACaBZoFngQAADYDNgM8A0IDNgNmBjYDbAY2AzYD" +
            "mgUAADwDQgMUBBQEPAOABEIDhgQ2Aw4EmgUAADwDQgNcBFwEPAOABEIDhgQ2A5gEmgUAAAAAAAAAAP///////wAADAzMAAAAAwMzAAAABgZmAAAA" +
            "CQmZAEREDg7uACIiBwd3AIiIDQ3dABERCwu7AAAAAABCgTPMlpbn25mJmZmZmZmYmZmZmRmZmZmZmZGZmZmZmZmZmQmZmZmZmZCZmZmZCZmZmZmZ" +
            "kJmZmZmZmZmZiZmZmZmZkZmZmZmJmZmZmZmRmYiIiIiIiIgIiAiICIiACIiICIiIiIiICBERERERERERERAREREREBEREREREBAAEZmZmRmZmZmZ" +
            "mZiZmZmZGZmZmZmZmJmZmZmZmZmZmREREQERERERAREREREBEQERAREQARERARERERERAREREREQEQERERAQERAREBEQEZmZmZmZGZmZmZmYmQgA" +
            "CAAIAIAAAAgIAIgIiIiICIiAiIiICIgAiAAICIgAAIgICIgAiIiICIgACAgICBEBEREREREQEREREQEAAQABABEAAQERARAAAAEBABEAAQEBAAEB" +
            "EQERABAQARERABEREQERABERARERABERAQERABEREQERARERARERAQEBAQERABAQAQERABERAQERAREAAQERAAEREREQERAREREQEQABEAAAEAAQ" +
            "ABAAEAARERAQEAAREBEQEAAREBAQEAAREREQEYgAiAgICIgACIgICAgAAAAAAIgAAAAICIAAAAAAAIgAiIgICBERERAQEREREBEQEQEREBAAERAR" +
            "EBAAEQAREBAAEREREBAQEQAAAAABAAAAAQAAAAAAAAEAAAAAAQERABERAQEREREBAQERABEQAQERAAARAAAQEAABAAAAEAAQAAAAEIgAAAAIAAAA" +
            "AAAAEAAAEBAAEQAAEAAAEAAAABAAEAAAAQEBAAARAAAAEAERERERERAREREREQAAEBAAEJkJmZmZmZmQmZmZmQmZmZmZmZCZmZmZmQEAAAAAABAA" +
            "AAAAABEAAQEBAREAEQERAREAARERAREAERERAREBAQERAREQAQERAREAAAABAAABEAAAAAAQABAAAAAREBAQEQAREBAAEAARERAQEQAREBEQEQAR" +
            "EAAAEAARABAAEAEREBAQERAREBAQEQABEBAAEAAQEBAAEIiIiIiAiAiIiICAiICIgIiAiIgIiIiIiIiAiIiIiIiIiAiIiIiICIiIiAiIiIiIiICI" +
            "iIiIiJmZmZmZCZmZmZmQmREREBAREREBEQARAREQABERAQEBEQERARAQARERAQgAiAAICIAAAIgICAEBAQARABAQAAERAIgACAAICIgAAAgICAEA" +
            "AQERABAAAQERAAABAAAAAAAQAAAAAAERERARERAREBEREQAAEAAAAAAAABAAAIgACAiICIgACAgIAACIiICAiACIgIiAiAAIAAAAAACAAAAAAACI" +
            "iIiAiACIgICAgAAAAAAIAAEBEQAQERAQABEQEQiIiIiAiICIiIiAiAiIiACAgICIAIiAgIiIiICAiIiIgIiAiAgIiIAAiICAgIgAiACIgIAAiIiI" +
            "iICIiIiIgIiIiAAACAgIAACIiICAgACIgIiAgAAIgAAAgACAAIAAgAiIgIAAiICIgIAAiIiIgICAiAAAAAAAgAiIiICAgICIgIiAgAERERAAERAR" +
            "EBEAEQgAAAAIAIAAAAAIAAAAAQABAAAAAAEBAAAIgACAgACAAICAgACIiIiAgBEBEQEREREQAREREQABEAAAEQAQABAAEQAAAQARAAAAAAERABEB" +
            "ERERAREQERERAQAAEAAAEQAAABAAEQAAgAAAAAAAAIAAAACIAACAgAAIAAAAgACAAAAAgAAAgIAAiAAAgAAAgAAAAIAAgACIgIAAgIgIiACICIiA" +
            "AIiICAgIiAiICICACIiICIiICAiICACIiACAgACIAIiAgAEBEBAAERAQEBAAEQCIAAAAgAAAgIAAgACIgICAiIgIiAgICIiACIgICBEBEQERABEQ" +
            "ARERAAgACAAICIAAAAgICAEAAQARABAAAAERAIgAiAiICIgACIiICIgACAiIAIgICAiICIiACAiICAAACAAAAAAAAAgAAIgIiAiIiIiACIiIiBER" +
            "ERAAEREREBEAEQAIgAAAAACAAIAAAACIgAAAgACIAIAAgAiIiICIiICIgIiIiAAIgIAAgACAgIAAgIiIiAiICIiICIiICAgIiACICICAAIiICAiI" +
            "gICAiICIgICAiAgIiACAiICAAIiAiA==";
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

