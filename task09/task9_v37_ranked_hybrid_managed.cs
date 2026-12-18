// Snow Challenge #9, v37 managed. C# 8 / .NET 8.
// Keep exact v34 candidate order; rank indices rather than copying states.
// On long runs, a proven safe braking tube defers replay of the same stop.
// Geometry is tested with integers. If the time lower bound is not tight enough
// to certify a run, the selected route is heuristic, not necessarily optimal.
using System;
using System.IO;
using System.Numerics;
using System.Runtime.CompilerServices;

[assembly: System.Diagnostics.Debuggable(System.Diagnostics.DebuggableAttribute.DebuggingModes.IgnoreSymbolStoreSequencePoints)]

static class Program
{
    const MethodImplOptions Hot=MethodImplOptions.AggressiveOptimization, Inline=MethodImplOptions.AggressiveInlining;
    const int MaxN=2002, MaxK=200000;
    struct Gate
    {
        public int X,C,W,Len,DC,DW;
        public long Width;
        public Gate(int x,int c,int w)
        {
            X=x;C=2*c;W=w;Len=DC=DW=0;Width=0;
        }
    }
    struct Delta {public int X,Y;}
    struct State {public int x,y,s,a,v,command;}
    static Gate[] gates;
    static Delta[] delta=new Delta[11*360];
    static int end,finish;
    static byte[] best=new byte[12288],temp=new byte[12288];
    static byte[] input=new byte[32768];
    static int ip,K;
    static double time=double.PositiveInfinity;
    [MethodImpl(MethodImplOptions.NoOptimization)]
    static int Read()
    {
        while(input[ip]<=32)++ip;
        bool neg=input[ip]==45;
        if(neg||input[ip]==43)++ip;
        int n=0;
        while(input[ip]>=48)n=10*n+input[ip++]-48;
        n*=1000;
        if(input[ip]==46)
        {
            ++ip;
            int k=100;
            while(input[ip]>=48){n+=(input[ip++]-48)*k;k/=10;}
        }
        return neg?-n:n;
    }
    [MethodImpl(MethodImplOptions.NoOptimization)]
    static bool Load()
    {
        // Standard input/output are POSIX descriptors 0 and 1 on Linux.
        using var stream=new FileStream(new Microsoft.Win32.SafeHandles.SafeFileHandle(IntPtr.Zero,false),FileAccess.Read,1,false);
        int len=0,r;
        while((r=stream.Read(input,len,input.Length-1-len))>0)
        {
            len+=r;
            if(len==input.Length-1)Array.Resize(ref input,len*2+2);
        }
        end=Read()/1000-1;
        gates=new Gate[end+1];
        bool straight=true;
        for(int i=0;i<=end;++i)
        {
            int x=Read(),c=Read(),w=Read();
            gates[i]=new Gate(x,c,w);
            if(Math.Abs(2*c)>w)straight=false;
            if(i==0)continue;
            ref Gate g=ref gates[i-1];
            g.Len=x-g.X;g.DC=2*c-g.C;g.DW=w-g.W;g.Width=(long)g.W*g.Len;
        }
        finish=gates[end].X;
        return straight;
    }
    [MethodImpl(MethodImplOptions.NoOptimization)]
    static void Emit()
    {
        byte[] o=new byte[7*K+12];
        int p=0,k=K;
        do{o[p++]=(byte)(48+k%10);k/=10;}while(k!=0);
        for(int a=0,b=p-1;a<b;a++,b--){byte c=o[a];o[a]=o[b];o[b]=c;}
        o[p++]=10;
        for(int i=0;i<K;++i)
        {
            int c=best[i],d=c%31-15;
            o[p++]=(byte)(c<31?'S':c>=62?'W':'-');o[p++]=32;
            if(d<0){o[p++]=45;d=-d;}
            if(d>=10){o[p++]=49;d-=10;}
            o[p++]=(byte)(48+d);o[p++]=10;
        }
        using var output=new FileStream(new Microsoft.Win32.SafeHandles.SafeFileHandle(new IntPtr(1),false),FileAccess.Write,1,false);
        output.Write(o,0,p);
    }
    [MethodImpl(Inline)]
    static int Norm(int a)=>a<0?a+360:(a>=360?a-360:a);
    [MethodImpl(Inline)]
    static int Turn(int a,int target)
    {
        int d=target-a;
        if(d>180)d-=360;if(d< -180)d+=360;
        return Math.Clamp(d,-15,15);
    }
    [MethodImpl(Inline)]
    static double Diff(double a,double b)
    {
        double d=Math.Abs(a-b);return d>180?Math.Abs(360-d):d;
    }
    [MethodImpl(Hot|MethodImplOptions.NoInlining)]
    static double Heading(double x,double y)
    {
        // Used for target selection only; displacements always use the physical table.
        double ax=Math.Abs(x),ay=Math.Abs(y);
        double t=ay>ax?ax/ay:ay/(ax+1e-20),s=t*t;
        double theta=t*(57.28571+s*(-18.92126+s*(10.32707+s*(-4.87695+s*1.18634))));
        if(ay>ax)theta=90-theta;
        if(x<0)theta=180-theta;
        return y<0?360-theta:theta;
    }
    // Linear walls: checking every crossed gate and the new endpoint is exact.
    // The last step is clipped to the finish gate.
    [MethodImpl(Hot|MethodImplOptions.NoInlining)]
    static int Segment(int x,int y,int dx,int dy,int s)
    {
        int xx=x+dx,yy=y+dy;
        Gate[] walls=gates;
        if(xx<0)return -1;
        if(dx>0)
        {
            while(xx>=walls[s+1].X)
            {
                ref Gate c=ref walls[++s];int r=c.W*dx;
                if(unchecked((uint)((2*y-c.C)*dx+2*dy*(c.X-x)+r))>(uint)(r+r))return -1;
                if(s==end)return s;
            }
        }
        else while(xx<walls[s].X)
        {
            ref Gate c=ref walls[s];int r=-c.W*dx;
            if(unchecked((uint)((2*y-c.C)*dx+2*dy*(c.X-x)+r))>(uint)(r+r))return -1;
            --s;
        }
        ref Gate b=ref walls[s];
        int t=xx-b.X;
        long diff=(long)(2*yy-b.C)*b.Len-(long)t*b.DC;
        long w=b.Width+(long)t*b.DW;
        return unchecked((ulong)(diff+w))<=(ulong)(w+w)?s:-1;
    }
    [MethodImpl(MethodImplOptions.NoOptimization)]
    static bool Step(ref State p,int v,int d)
    {
        int a=p.a+d;if(a<0)a+=360;else if(a>=360)a-=360;
        ref Delta q=ref delta[360*v+a];
        int s=Segment(p.x,p.y,q.X,q.Y,p.s);if(s<0)return false;
        p.command=(v-p.v+1)*31+d+15;
        p.a=a;p.s=s;p.v=v;p.x+=q.X;p.y+=q.Y;
        return true;
    }
    // Each guide is a taut path through the portals shrunk by a safety margin.
    struct Node {public double X,Y,Len,Rem,A,UX,UY;}
    sealed class Line
    {
        public Node[] nodes=new Node[end+1];
        public int[] indices=new int[end+1];
        public int last;
        public bool fast;
        [MethodImpl(MethodImplOptions.NoOptimization)]
        public Line(int margin)
        {
            int first=1;
            while(first<=end)
            {
                double x=nodes[last].X,y=nodes[last].Y;
                double low=-1e30,high=1e30;
                int left=first,right=first;
                for(int j=first;;++j)
                {
                    if(j>end)
                    {
                        nodes[++last]=new Node{X=finish,Y=y+Math.Clamp(0,low,high)*(finish-x)};
                        first=end+1;break;
                    }
                    ref Gate g=ref gates[j];
                    int pad=Math.Min(g.W/2-1,margin);
                    double l=((g.C-g.W)*.5+pad-y)/(g.X-x);
                    double h=((g.C+g.W)*.5-pad-y)/(g.X-x);
                    if(l>high||h<low)
                    {
                        bool atTop=l>high;
                        int k=atTop?right:left;
                        ref Gate b=ref gates[k];
                        int gap=Math.Min(b.W/2-1,margin);
                        nodes[++last]=new Node{X=b.X,Y=atTop?(b.C+b.W)*.5-gap:(b.C-b.W)*.5+gap};
                        first=k+1;break;
                    }
                    if(l>low){low=l;left=j;}
                    if(h<high){high=h;right=j;}
                }
            }
            for(int i=last-1;i>=0;--i)
            {
                ref Node a=ref nodes[i];ref Node b=ref nodes[i+1];
                double x=b.X-a.X,y=b.Y-a.Y;
                a.Len=Math.Sqrt(x*x+y*y);a.Rem=a.Len+b.Rem;
                a.UX=x/a.Len;a.UY=y/a.Len;a.A=Heading(x,y);
            }
            for(int i=0,h=0;i<end;++i)
            {
                if(h+1<last&&gates[i].X>=nodes[h+1].X)++h;
                indices[i]=h;
            }
        }
        [MethodImpl(MethodImplOptions.NoOptimization)]
        public int Aim(in State p,int look)
        {
            int h=indices[p.s]+1;
            double x=nodes[h].X-p.x,y=nodes[h].Y-p.y;
            if(h<last&&x<look&&x*x+y*y<(double)look*look)
            {
                double left=look-Math.Sqrt(x*x+y*y);
                while(left>0&&h<last)
                {
                    ref Node a=ref nodes[h++];
                    double step=Math.Min(left,a.Len);
                    x+=step*a.UX;y+=step*a.UY;left-=a.Len;
                }
            }
            return fast?Steer(x,y):Norm((int)(Heading(x,y)+.5));
        }
        [MethodImpl(Inline)]
        public double Rem(in State p)
        {
            ref Node g=ref nodes[indices[p.s]+1];
            double x=g.X-p.x,y=g.Y-p.y;
            return g.Rem+Math.Sqrt(x*x+y*y);
        }
    }
    // Approximate headings are used only for control suggestions on long runs.
    // The positions, including all braking predictions, use the same integer table.
    static readonly byte[] octant=new byte[4097];
    [MethodImpl(Hot|MethodImplOptions.NoInlining)]
    static int Steer(double x,double y)
    {
        double ax=Math.Abs(x),ay=Math.Abs(y);
        int a=ay>ax?90-octant[(int)(ax*4096/ay+.5)]:octant[(int)(ay*4096/(ax+1e-18)+.5)];
        if(x<0)a=180-a;
        return y<0&&a!=0?360-a:a;
    }
    static Line guide;
    static double limit;
    // The velocity table is symmetric: store one quadrant of roundAway(100v sin a).
    // For each speed, maxLen2 is the greatest squared length after rounding.
    static readonly short[] quarter={
            0,2,3,5,7,9,10,12,14,16,17,19,21,22,24,26,28,29,31,33,34,36,37,39,41,42,44,45,47,48,50,52,53,54,56,57,59,60,62,63,64,66,67,68,69,71,72,73,74,75,77,78,79,80,81,82,83,84,85,86,87,87,88,89,90,91,91,92,93,93,94,95,95,96,96,97,97,97,98,98,98,99,99,99,99,100,100,100,100,100,100,
            0,3,7,10,14,17,21,24,28,31,35,38,42,45,48,52,55,58,62,65,68,72,75,78,81,85,88,91,94,97,100,103,106,109,112,115,118,120,123,126,129,131,134,136,139,141,144,146,149,151,153,155,158,160,162,164,166,168,170,171,173,175,177,178,180,181,183,184,185,187,188,189,190,191,192,193,194,195,196,196,197,198,198,199,199,199,200,200,200,200,200,
            0,5,10,16,21,26,31,37,42,47,52,57,62,67,73,78,83,88,93,98,103,108,112,117,122,127,132,136,141,145,150,155,159,163,168,172,176,181,185,189,193,197,201,205,208,212,216,219,223,226,230,233,236,240,243,246,249,252,254,257,260,262,265,267,270,272,274,276,278,280,282,284,285,287,288,290,291,292,293,294,295,296,297,298,298,299,299,300,300,300,300,
            0,7,14,21,28,35,42,49,56,63,69,76,83,90,97,104,110,117,124,130,137,143,150,156,163,169,175,182,188,194,200,206,212,218,224,229,235,241,246,252,257,262,268,273,278,283,288,293,297,302,306,311,315,319,324,328,332,335,339,343,346,350,353,356,360,363,365,368,371,373,376,378,380,383,385,386,388,390,391,393,394,395,396,397,398,398,399,399,400,400,400,
            0,9,17,26,35,44,52,61,70,78,87,95,104,112,121,129,138,146,155,163,171,179,187,195,203,211,219,227,235,242,250,258,265,272,280,287,294,301,308,315,321,328,335,341,347,354,360,366,372,377,383,389,394,399,405,410,415,419,424,429,433,437,441,446,449,453,457,460,464,467,470,473,476,478,481,483,485,487,489,491,492,494,495,496,497,498,499,499,500,500,500,
            0,10,21,31,42,52,63,73,84,94,104,114,125,135,145,155,165,175,185,195,205,215,225,234,244,254,263,272,282,291,300,309,318,327,336,344,353,361,369,378,386,394,401,409,417,424,432,439,446,453,460,466,473,479,485,491,497,503,509,514,520,525,530,535,539,544,548,552,556,560,564,567,571,574,577,580,582,585,587,589,591,593,594,596,597,598,599,599,600,600,600,
            0,12,24,37,49,61,73,85,97,110,122,134,146,157,169,181,193,205,216,228,239,251,262,274,285,296,307,318,329,339,350,361,371,381,391,402,411,421,431,441,450,459,468,477,486,495,504,512,520,528,536,544,552,559,566,573,580,587,594,600,606,612,618,624,629,634,639,644,649,654,658,662,666,669,673,676,679,682,685,687,689,691,693,695,696,697,698,699,700,700,700,
            0,14,28,42,56,70,84,97,111,125,139,153,166,180,194,207,221,234,247,260,274,287,300,313,325,338,351,363,376,388,400,412,424,436,447,459,470,481,493,503,514,525,535,546,556,566,575,585,595,604,613,622,630,639,647,655,663,671,678,686,693,700,706,713,719,725,731,736,742,747,752,756,761,765,769,773,776,779,783,785,788,790,792,794,796,797,798,799,800,800,800,
            0,16,31,47,63,78,94,110,125,141,156,172,187,202,218,233,248,263,278,293,308,323,337,352,366,380,395,409,423,436,450,464,477,490,503,516,529,542,554,566,579,590,602,614,625,636,647,658,669,679,689,699,709,719,728,737,746,755,763,771,779,787,795,802,809,816,822,828,834,840,846,851,856,861,865,869,873,877,880,883,886,889,891,893,895,897,898,899,899,900,900,
            0,17,35,52,70,87,105,122,139,156,174,191,208,225,242,259,276,292,309,326,342,358,375,391,407,423,438,454,469,485,500,515,530,545,559,574,588,602,616,629,643,656,669,682,695,707,719,731,743,755,766,777,788,799,809,819,829,839,848,857,866,875,883,891,899,906,914,921,927,934,940,946,951,956,961,966,970,974,978,982,985,988,990,993,995,996,998,999,999,1000,1000
    };
    static readonly int[] maxLen2={0,10114,40196,90361,160400,250632,360596,490717,640784,810954,1001192};
    [MethodImpl(MethodImplOptions.NoOptimization)]
    static void Physics()
    {
        guide=new Line(0);
        for(int v=1;v<=10;++v)
        {
            for(int a=0;a<90;++a)
            {
                int s=quarter[(v-1)*91+a],c=quarter[(v-1)*91+90-a];
                int i=v*360+a;
                delta[i]=new Delta{X=c,Y=s};
                delta[i+90]=new Delta{X=-s,Y=c};
                delta[i+180]=new Delta{X=-c,Y=-s};
                delta[i+270]=new Delta{X=s,Y=-c};
            }
        }
    }
    // The projected travel-time bound is never consulted while Drift
    // expands states, so compute it only when a consumer really needs it.
    [MethodImpl(MethodImplOptions.NoInlining|MethodImplOptions.NoOptimization)]
    static void Bound()
    {
        if(limit>0)return;
        // Dual bound: project each portion onto its guide direction. The y
        // coefficients telescope, so minimize each independently over its portal.
        double D=0,lastY=0;
        for(int i=0;i<=end;++i)
        {
            double sy=0;
            if(i<end)
            {
                ref Node a=ref guide.nodes[guide.indices[i]];
                D+=gates[i].Len*a.UX;
                sy=a.UY;
            }
            if(i!=0)D+=(lastY-sy)*(gates[i].C+(lastY>=sy?-gates[i].W:gates[i].W))*.5;
            lastY=sy;
        }
        D-=1e-4;
        double max=0,ticks=0;
        for(int v=1;v<=10;++v)
        {
            max=Math.Sqrt(maxLen2[v]);
            if(D<=0)continue;
            if(D<=max||v==10){ticks+=D/max;D=0;}
            else{ticks+=1;D-=max;}
        }
        double xLB=0, left=finish;
        for(int v=1;v<=10;++v)
        {
            if(left<=100*v||v==10){xLB+=left/(100*v);break;}
            xLB+=1;left-=100*v;
        }
        limit=Math.Max(ticks,xLB)*1.149999;
    }
    [MethodImpl(MethodImplOptions.NoOptimization)]
    static bool Accept(int k)
    {
        // Replay the encoded output, not floating-point guide positions.
        State p=default;
        for(int t=0;t<k;++t)
        {
            int c=temp[t],v=p.v+c/31-1,x=p.x;
            if((uint)v>10||!Step(ref p,v,c%31-15))return false;
            if(p.s!=end)continue;
            if(t+1!=k||p.x<=x)return false;
            double tm=t+(double)(finish-x)/(p.x-x);
            if(tm<time){time=tm;K=k;Buffer.BlockCopy(temp,0,best,0,k);}
            return time<=limit;
        }
        return false;
    }
    static bool Sprint(int margin)
    {
        var g=new Line(margin);
        State p=default;
        for(int t=0;t<MaxK;++t)
        {
            int v=Math.Min(10,p.v+1);
            int steer=Turn(p.a,g.Aim(p,100*v));
            if(!Step(ref p,v,steer))
            {
                int n=1;
                for(;n<=30;++n)
                {
                    if(steer+n<=15&&Step(ref p,v,steer+n))break;
                    if(steer-n>=-15&&Step(ref p,v,steer-n))break;
                }
                if(n>30)return false;
            }
            temp[t]=(byte)p.command;
            if(p.s==end)return Accept(t+1);
        }
        return false;
    }
    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool Exit(in State p)
    {
        if(p.s>=end-1||gates[p.s+1].X-p.x>=100)return true;
        int guess=Norm((int)(Heading(gates[p.s+1].X-p.x,gates[p.s+1].C*.5-p.y)+.5));
        ref Delta guessed=ref delta[360+guess];
        if(guessed.X>0&&Segment(p.x,p.y,guessed.X,guessed.Y,p.s)>=0)return true;
        // The continuation only needs existence; try two short sideways
        // launches as well, then keep the complete exact fallback.
        ref Delta e=ref delta[447],f=ref delta[633];
        if(Segment(p.x,p.y,e.X,e.Y,p.s)>=0||Segment(p.x,p.y,f.X,f.Y,p.s)>=0)return true;
        for(int i=0;i<180;++i)
        {
            int a=Norm((i&1)!=0?(i+1)/2:-i/2);
            ref Delta d=ref delta[360+a];
            if(d.X>0&&Segment(p.x,p.y,d.X,d.Y,p.s)>=0)return true;
        }
        return false;
    }
    static int Launch(in State p,int aim)
    {
        for(int i=0;i<360;++i)
        {
            int a=Norm(aim+((i&1)!=0?(i+1)/2:-i/2));
            ref Delta d=ref delta[360+a];
            if(d.X<=0)continue;
            State q=p;
            if(Step(ref q,1,a-p.a)&&Exit(q))return a;
        }
        return aim;
    }
    // The continuation after a chosen move is kept as a guaranteed braking path.
    [MethodImpl(MethodImplOptions.NoOptimization)]
    static int Brake(State p,int look,Line g,State[] path,bool quick=false)
    {
        int n=0;
        while(p.v>1&&p.s!=end)
        {
            int v=p.v-1,d=Turn(p.a,g.Aim(p,look*v));
            if(!Step(ref p,v,d))
            {
                // In the fast phase, discard this candidate if max steering
                // already failed. The saved plan remains feasible regardless.
                if(quick&&Math.Abs(d)==15)return -1;
                int z=1;
                for(;z<=30;z=v<3?z+1:2*z+1)
                {
                    if(d+z<=15&&Step(ref p,v,d+z))break;
                    if(d-z>=-15&&Step(ref p,v,d-z))break;
                }
                if(z>30)return -1;
            }
            path[n++]=p;
        }
        return Exit(p)?n:-1;
    }

    // Sufficient certificate for the *same* greedy braking path. It never
    // leaves this slab or comes within 100 mm of the next portal.
    // The target stays the current guide vertex: for each speed u, the
    // lower bound on distance is initial distance minus earlier travel.
    // Every non-clamped steering step stays within .6 degrees of this ray
    // (including the steering approximation and its degree rounding).
    // For speed u its displacement differs from a length-100*u step
    // directly toward the vertex by less than .011*100*u + .72 mm.
    // The maximum angular change of the target following a step is less
    // than atan((1.1*u+.72)/(20*u-1.1*u-.72)) < 6 degrees:
    // look>=120 and the vertex was at least look*u away. Induction
    // therefore keeps all later turns unclamped.
    [MethodImpl(Hot|MethodImplOptions.NoInlining)]
    static bool BrakeTube(in State p,Line g,int look)
    {
        if(p.v<=4||p.s==end||look<120)return false;
        int n=p.v-1,span=50*n*(n+1);
        // Accumulated errors stay in this tube about the segment to the
        // next vertex: advancing equal distances toward the same point
        // is non-expansive outside the corresponding distance circle.
        double rad=.011*span+.72*n+.11;
        ref Gate b=ref gates[p.s];int off=p.x-b.X;
        if(off<rad||off+rad+100>=b.Len)return false;
        ref Node h=ref g.nodes[g.indices[p.s]+1];
        double x=h.X-p.x,y=h.Y-p.y,rr=x*x+y*y;
        if(x<=0)return false;
        int u=Math.Clamp((look-50)/100,1,n);
        int mx=u*(look-50*(u+1));
        if(u<n){++u;mx=Math.Max(mx,u*(look-50*(u+1)));}
        double needed=span+mx+rad;
        if(rr<needed*needed)return false;
        ref Delta forward=ref delta[3600+p.a];
        double dot=x*forward.X+y*forward.Y;
        if(dot<=0||dot*dot<960400.0*rr)return false;
        double scale=span/Math.Sqrt(rr),sx=x*scale,sy=y*scale;
        if(off+sx+rad+100>=b.Len)return false;
        long diff=(long)(2*p.y-b.C)*b.Len-(long)off*b.DC;
        long width=b.Width+(long)off*b.DW;
        double pad=rad*(2*b.Len+Math.Abs(b.DC)+Math.Abs(b.DW));
        return Math.Abs(diff)+pad<=width && Math.Abs(diff+2*sy*b.Len-sx*b.DC)+pad<=width+sx*b.DW;
    }
    sealed class Car
    {
        public State p;
        public State[] path=new State[11], spare=new State[11];
        public int i,len,lastLook;
        public Line delayed;
        public bool lastQuick;
        public byte[] cmds=new byte[64];
        public void Set(Car other)
        {
            p=other.p;i=0;len=other.len-other.i;
            delayed=other.delayed;lastLook=other.lastLook;lastQuick=other.lastQuick;
            if(delayed==null)for(int z=0;z<len;++z)path[z]=other.path[z+other.i];
        }
    }
    static readonly int[] fan={0,4,-4,9,-9,15,-15};
    [MethodImpl(Hot)]
    static double Run(Car car,Line g,int look,int width,int block,bool quick)
    {
        State p=car.p;
        for(int t=0;t<block;++t)
        {
            bool moved=false;
            int start=p.x;
            for(int v=Math.Min(10,p.v+1);v>=p.v&&v>0;--v)
            {
                int aim=g.Aim(p,look*v);
                if(p.v==0){aim=Launch(p,aim);if(Diff(p.a,aim)>15)break;}
                int d=Turn(p.a,aim),used=0;
                for(int j=0;j<width;++j)
                {
                    int z=Math.Clamp(d+fan[j],-15,15),bit=1<<(z+15);
                    if((used&bit)!=0)continue;
                    used|=bit;
                    State q=p;
                    if(!Step(ref q,v,z))continue;
                    if((quick && j==0)&&BrakeTube(in q,g,look))
                    {
                        car.delayed=g;car.lastLook=look;car.lastQuick=quick;
                        p=q;car.i=0;car.len=q.v-1;moved=true;
                        break;
                    }
                    int len=Brake(q,look,g,car.spare,quick);
                    if(len<0)continue;
                    State[] b=car.path;car.path=car.spare;car.spare=b;
                    car.delayed=null;p=q;car.i=0;car.len=len;moved=true;
                    break;
                }
                if(moved)break;
            }
            if(!moved)
            {
                if(car.delayed!=null)
                {
                    car.len=Brake(p,car.lastLook,car.delayed,car.path,car.lastQuick);
                    car.delayed=null;
                }
                if(car.i<car.len)p=car.path[car.i++];
                else
                {
                    int aim=g.Aim(p,look);if(p.v==0)aim=Launch(p,aim);
                    Step(ref p,0,Turn(p.a,aim));
                }
            }
            car.cmds[t]=(byte)p.command;
            if(p.s==end){car.p=p;return t+(double)(finish-start)/(p.x-start);}
        }
        car.p=p;return double.PositiveInfinity;
    }
    [MethodImpl(Hot)]
    static bool Race(int count,int block)
    {
        if(count==2)for(int i=0;i<octant.Length;++i)octant[i]=(byte)(Math.Atan(i/4096.0)*(180/Math.PI)+.5);
        int[] margins={1150,150,650,320},look={315,180,230,150},fans={5,7,5,3};
        Line[] lines=new Line[count];
        for(int i=0;i<count;++i)lines[i]=new Line(margins[i]){fast=count==2};
        Car car=new Car(),winner=new Car(),probe=new Car();
        int high=0,lost=0;
        for(int t=0;t<MaxK&&t<time;t+=block)
        {
            int len=Math.Min(MaxK-t,block);
            double bestVal=double.PositiveInfinity,ft=double.PositiveInfinity;
            for(int j=0;j<count;++j)
            {
                probe.Set(car);
                double tm=Run(probe,lines[j],look[j],fans[j],len,count==2);
                double val=tm<len+1?0:guide.Rem(probe.p)-probe.p.v*180;
                if(tm<ft||(double.IsInfinity(ft)&&val<bestVal))
                {
                    var q=probe;probe=winner;winner=q;
                    ft=tm;bestVal=val;
                }
            }
            int steps=double.IsInfinity(ft)?len:(int)Math.Ceiling(ft);
            Buffer.BlockCopy(winner.cmds,0,temp,t,steps);
            if(!double.IsInfinity(ft))return Accept(t+steps);
            Car prior=car;car=winner;winner=prior;
            if(car.p.x>high){high=car.p.x;lost=0;}else if(++lost>2)break;
        }
        return false;
    }
    // In a repeating corridor, equal position modulo the spatial period,
    // absolute y, speed and heading permit exactly the same controls again.
    static int period;
    static int Period()
    {
        if(end<80||finish>end*700)return 0;
        for(int k=1;k<=Math.Min(64,end/4);++k)
        {
            int dx=gates[k+1].X-gates[1].X;
            int i=1;
            for(;i+k<=end;++i)
            {
                ref Gate a=ref gates[i];ref Gate b=ref gates[i+k];
                if(a.C!=b.C||a.W!=b.W||a.X+dx!=b.X)break;
            }
            if(i+k>end)return dx;
        }
        return 0;
    }
    static bool Repeat(State[] beam,int size,ushort[] history,int width,int t,int high)
    {
        int start=-1,idx=-1;
        double target=Math.Min(time,1.04*t*finish/high);
        for(int i=0;i<size;++i)
        {
            State q=beam[i];
            int x=q.x,y=q.y,a=q.a,v=q.v,u=i;
            for(int j=t-1;j>=0;--j)
            {
                int rec=history[j*width+u],c=rec&127;u=rec>>7;
                ref Delta d=ref delta[v*360+a];
                x-=d.X;y-=d.Y;a=Norm(a+15-c%31);v+=1-c/31;
                if(x<gates[1].X||x>=q.x||y!=q.y||a!=q.a||v!=q.v||(q.x-x)%period!=0)continue;
                double est=t+(double)(finish-q.x)*(t-j)/(q.x-x);
                if(est<target){target=est;start=j;idx=i;}
                break;
            }
        }
        if(idx<0||target>MaxK)return false;
        State p=beam[idx];
        for(int j=t-1;j>=0;--j)
        {
            int r=history[j*width+idx];temp[j]=(byte)(r&127);idx=r>>7;
        }
        for(int i=t,j=start;i<MaxK&&i<time;++i)
        {
            int c=temp[i]=temp[j++];if(j==t)j=start;
            if(!Step(ref p,p.v+c/31-1,c%31-15))return false;
            if(p.s==end)
            {
                Accept(i+1);
                return K==i+1;
            }
        }
        return false;
    }
    // Search in number of displacements, charging an in-place turn as
    // ceil(|d|/15) real commands. The stationary part is expanded at replay.
    struct Motion
    {
        public State p;
        public int tick,rec;
        public float score;
    }
    [MethodImpl(MethodImplOptions.NoOptimization)]
    static bool Unfold(ushort[] history,int width,int depth,int rec,int tick,double tm)
    {
        if(tick>temp.Length){temp=new byte[tick];best=new byte[tick];}
        // All actual moves were validated by Segment. Intermediate pivots have
        // zero displacement and thus cannot cross a wall.
        int pos=tick;
        for(int i=depth;i>=0;--i)
        {
            int parent=rec>>12;
            int d=((rec>>2)&511)-180;
            int skip=(Math.Abs(d)-1)/15;
            if(skip==0)best[--pos]=(byte)((rec&3)*31+d+15);
            else
            {
                int turn=d>0?15:-15;
                best[--pos]=(byte)(77+d-skip*turn);
                for(int j=skip-1;j>=0;--j)best[--pos]=(byte)((j>0||i==0?46:15)+turn);
            }
            if(i!=0)rec=history[(i-1)*width+parent];
        }
        if(pos!=0)return false;
        K=tick;time=tm;return true;
    }
    [MethodImpl(Hot|MethodImplOptions.NoInlining)]
    static float Merit(in State q,int v,Line g,int tick,bool mild)
    {
        int h=g.indices[q.s]+1;
        ref Node b=ref g.nodes[h];
        double dx=b.X-q.x,dy=b.Y-q.y,dist=Math.Sqrt(dx*dx+dy*dy);
        double ang=Heading(dx,dy);
        int blend=mild?90:300;
        if(h<g.last&&dist<blend)
        {
            double turn=b.A-ang;
            if(turn>180)turn-=360;if(turn< -180)turn+=360;
            ang+=(1-dist/blend)*turn*(mild?0.5:.65);
        }
        double a=Diff(q.a,ang);
        if(mild)return (float)(dist+b.Rem+a*(0.9+.4*v)-24*v+36*tick);
        return (float)(dist+b.Rem+a*(1+.4*v)-12*v+18*tick);
    }
    static readonly sbyte[] arc={0,15,-15,30,-30,45,-45,60,-60,75,-75,90,-90};
    [MethodImpl(MethodImplOptions.NoOptimization)]
    static bool Reach(State p, Line g,int look)
    {
        while(p.v>1 && p.s!=end)
        {
            int v=p.v-1;
            ref Node b=ref g.nodes[g.indices[p.s]+1];
            double dx=b.X-p.x,dy=b.Y-p.y;
            if(dx<look*v)
            {
                double carry=Math.Max(0,look*v-Math.Sqrt(dx*dx+dy*dy));
                dx+=carry*b.UX;dy+=carry*b.UY;
            }
            int d=Turn(p.a,Norm((int)(Heading(dx,dy)+.5)));
            if(Step(ref p,v,d))continue;
            if(Math.Abs(d)==15)return false;
            for(int t=1;;++t)
            {
                if(t>4)return false;
                int z=t==1?4:t==2?10:t==3?15:22;
                if(d+z<=15&&Step(ref p,v,d+z))break;
                if(d-z>=-15&&Step(ref p,v,d-z))break;
            }
        }
        return true;
    }
    [MethodImpl(MethodImplOptions.NoOptimization)]
    static bool Drift(int width)
    {
        const int extra=12;
        // Four states specialize in modest curvature; six preserve the
        // earlier controller as a recovery path. Sharp bends keep three.
        bool mild=width==4;
        int margin=mild?30:80,dx=34,da=mild?7:9;
        int speedBonus=mild?24:12,tickCost=mild?36:18;
        uint dx2=(uint)(2*dx+1),da2=(uint)(2*da+1);
        var g=new Line(margin);
        var beam=new Motion[width];
        var next=new Motion[width];
        // Parent <= 5, heading code <= 360, velocity code <= 2:
        // the packed predecessor never exceeds 21922.
        var history=new ushort[width*7800];
        int size=1,stale=0,high=0;
        for(int depth=0;depth<7800;depth++)
        {
            int count=0,finishRec=-1,ticks=0,furthest=0;
            double ft=time;float cutoff=float.PositiveInfinity;
            for(int i=0;i<size;i++)
            {
                State p=beam[i].p;
                ref Node point=ref g.nodes[g.indices[p.s]+1];
                int aim=(int)(Heading(point.X-p.x,point.Y-p.y)+.5)-p.a;
                if(aim< -180)aim+=360;else if(aim>180)aim-=360;
                int last=p.v>1?2:extra;
                int first=p.v>1&&(uint)(aim+15)>30||aim%15==0?0:-1;
                int vmax=p.v==10?10:p.v+1,vmin=p.v<=2?1:p.v-1;
                int now=beam[i].tick+1;
                // The first guide vertex beyond the furthest possible
                // x in this tick bounds every earlier tail by triangle
                // inequality. Project onto its direction and round down
                // by 0.1 mm before comparing to the worst retained score.
                // Near the finish leave this cut disabled.
                double ux=0,uy=0,lower=double.NegativeInfinity;
                int far=p.x+100*vmax;
                if(far<finish)
                {
                    int h=g.indices[p.s]+1;
                    while(h<g.last&&g.nodes[h].X<=far)++h;
                    ref Node bound=ref g.nodes[h];
                    double rx=bound.X-p.x,ry=bound.Y-p.y;
                    double len=Math.Sqrt(rx*rx+ry*ry);
                    double inv=1.0/len;
                    ux=rx*inv;uy=ry*inv;
                    lower=bound.Rem+len+tickCost*now-.1;
                }
                for(int n=first;n<=last;n++)
                {
                    int d=n<0?aim:arc[n];
                    int pause=n>2?(n-1)>>1:n>=0?0:(Math.Abs(aim)-1)/15;
                    // Later pivot arcs can only cost more time and all use
                    // v=1. The rounded displacement is shorter than 101 mm.
                    if(n>2&&(float)(lower-101-speedBonus+tickCost*pause) >=cutoff)break;
                    int tick=now+pause;
                    int a=p.a+d;if(a<0)a+=360;else if(a>=360)a-=360;
                    // Every displacement costs at most 12 ticks, so the
                    // 7800-layer search cannot exceed MaxK=200000.
                    for(int v=pause>0?1:vmax;v>=vmin;v--)
                    {
                        ref Delta step=ref delta[360*v+a];
                        if((float)(lower-ux*step.X-uy*step.Y-speedBonus*v+tickCost*pause) >=cutoff)continue;
                        int sec=Segment(p.x,p.y,step.X,step.Y,p.s);
                        if(sec<0)continue;
                        State q=new State{x=p.x+step.X,y=p.y+step.Y,s=sec,v=v,a=a};
                        int rec=i<<12|(d+180)<<2|(v-p.v+1);
                        if(q.s==end)
                        {
                            double tm=tick-1+(double)(finish-p.x)/(q.x-p.x);
                            if(tm<ft){ft=tm;finishRec=rec;ticks=tick;}
                            continue;
                        }
                        if(finishRec>=0)continue;
                        float score=Merit(in q,v,g,tick,mild);
                        if(cutoff<=score)continue;
                        int hit=count;
                        for(int j=0;j<count;++j)
                        {
                            ref State other=ref next[j].p;
                            if(other.v==v&&(uint)(other.x-q.x+dx)<dx2&&(uint)(other.y-q.y+dx)<dx2&&(uint)(other.a-q.a+da)<da2)
                            {hit=j;break;}
                        }
                        if(hit<count&&next[hit].score<=score)continue;
                        if(width!=3&&v>(mild?1:2)&&!Reach(q,g,mild?180:240))continue;
                        int z=hit==width?width-1:hit;
                        if(hit==count&&count<width)++count;
                        while(z>0&&next[z-1].score>score){next[z]=next[z-1];--z;}
                        next[z].p=q;next[z].rec=rec;next[z].tick=tick;next[z].score=score;
                        if(count==width)cutoff=next[width-1].score;
                    }
                }
            }
            if(finishRec>=0)return Unfold(history,width,depth,finishRec,ticks,ft);
            if(count==0)return false;
            for(int j=0;j<count;j++)
            {
                history[depth*width+j]=(ushort)next[j].rec;
                if(furthest<next[j].p.x)furthest=next[j].p.x;
            }
            var swap=beam;beam=next;next=swap;size=count;
            if(furthest>high){high=furthest;stale=0;}else if(++stale>50)return false;
        }
        return false;
    }

    // A speed-limited pilot for shallow bends. Keep a complete stop plan
    // for the active heading. Fall through if it cannot stay close to the
    // guide's travel-time lower bound.
    static bool Pace(double target)
    {
        if(target>=temp.Length)return false;
        var g=new Line(20);
        var plan=new State[11];var probe=new State[11];
        int offset=0,len=0;
        State p=default;
        for(int t=0;t<target&&t<MaxK;++t)
        {
            int x=p.x;
            if(p.v==0)
            {
                int goal=Launch(p,g.Aim(p,100));
                int turn=Turn(p.a,goal);
                if(!Step(ref p,Diff(p.a,goal)>15?0:1,turn))return false;
            }
            else
            {
                bool moved=false;
                for(int v=Math.Min(10,p.v+1);v>=p.v&&!moved;--v)
                {
                    int d=Turn(p.a,g.Aim(p,100*v)),used=0;
                    for(int j=0;j<5;++j)
                    {
                        int z=Math.Clamp(d+fan[j],-15,15),bit=1<<(z+15);
                        if((used&bit)!=0)continue;
                        used|=bit;
                        State q=p;
                        if(!Step(ref q,v,z))continue;
                        int k=Brake(q,100,g,probe);
                        if(k<0)continue;
                        var r=plan;plan=probe;probe=r;
                        p=q;offset=0;len=k;moved=true;
                        break;
                    }
                }
                if(!moved)
                {
                    if(offset<len)p=plan[offset++];
                    else if(p.v>1||!Step(ref p,0,Turn(p.a,g.Aim(p,100))))return false;
                }
            }
            temp[t]=(byte)p.command;
            if(p.s==end)
            {
                if(t+(double)(finish-x)/(p.x-x)>target)return false;
                Accept(t+1);return K==t+1;
            }
        }
        return false;
    }

    struct Choice
    {
        public State p;
        public int parent;
    }
    [MethodImpl(Hot)]
    static void Best(int[] a,float[] scores,int lo,int hi,int cut)
    {
        while(lo<hi)
        {
            float pivot=scores[a[(lo+hi)>>1]];
            int x=lo,y=hi;
            while(x<=y)
            {
                while(scores[a[x]]<pivot)++x;
                while(scores[a[y]]>pivot)--y;
                if(x<=y){int tmp=a[x];a[x++]=a[y];a[y--]=tmp;}
            }
            if(cut<=y)hi=y;
            else if(cut>=x)lo=x;
            else return;
        }
    }
    // Multiple approaches to each bend, deduplicated in position, heading and speed.
    // Probe the emergency stop only on candidates that could enter the frontier.
    [MethodImpl(Hot)]
    static bool Beam(int width,int margin,int look,bool dense,bool wide=false,bool sparse=false,bool project=false,bool precision=false)
    {
        double blend=wide?1000:520, weight=wide?3:4, bonus=wide?10:12, mix=wide?.65:.8;
        Line g=new Line(margin);
        int cap=K>0?K:(sparse?5001:MaxK);
        ushort[] history=GC.AllocateUninitializedArray<ushort>(cap*width);
        State[] beam=new State[width],scratch=new State[11];
        Choice[] c=new Choice[width*93];
        int[] ranks=new int[c.Length];float[] scores=new float[c.Length];
        const int M=8192;
        int[] stamp=new int[M],index=new int[M];
        ulong[] key=new ulong[M];
        int size=1,high=0,stuck=0;
        for(int t=0;t<cap;++t)
        {
            if(period!=0&&t>=256&&(t&63)==0&&high*5<finish*4&&high>0&&Repeat(beam,size,history,width,t,high))return true;
            int nc=0,fp=-1,fc=0;
            double ft=time;
            for(int i=0;i<size;++i)
            {
                State p=beam[i];
                if(t+(finish-p.x)*.001>=time)continue;
                ref Node point=ref g.nodes[g.indices[p.s]+1];
                double px=point.X-p.x,py=point.Y-p.y;
                int a=Turn(p.a,Norm((int)(Heading(px,py)+.5)));
                uint core=(1u<<30)|1u|(1u<<15)|(1u<<(15+a));
                // Keep the extremal turns and the tangent; recover the full
                // fan if the narrow search cannot find a complete run.
                uint mask=core;
                if(!sparse)
                {
                    mask|=(1u<<7)|(1u<<23);
                    if(a<12)mask|=1u<<(19+a);
                    if(a> -12)mask|=1u<<(11+a);
                    if(a<15)mask|=1u<<(16+a);
                    if(a> -15)mask|=1u<<(14+a);
                }
                if(dense)mask=0x7fffffffu;
                if(precision)
                {
                    mask|=(1u<<23)|(1u<<7)|(1u<<19)|(1u<<11);
                    if(finish<=end*160)mask|=(1u<<21)|(1u<<9)|(1u<<17)|(1u<<13);
                }
                for(int v=Math.Min(10,p.v+1);v>=0&&v>=p.v-1;--v)
                {
                    uint bits=v==0?core:mask;
                    for(;bits!=0;bits&=bits-1)
                    {
                        int d=BitOperations.TrailingZeroCount(bits)-15;
                        int qa=Norm(p.a+d),qs=p.s,qx=p.x,qy=p.y;
                        if(v!=0)
                        {
                            ref Delta move=ref delta[360*v+qa];
                            int dx0=move.X,dy0=move.Y;
                            qs=Segment(qx,qy,dx0,dy0,qs);
                            if(qs<0)continue;
                            qx+=dx0;qy+=dy0;
                        }
                        if(qs==end)
                        {
                            double tm=t+(double)(finish-p.x)/(qx-p.x);
                            if(tm<ft){ft=tm;fp=i;fc=(v-p.v+1)*31+d+15;}
                            continue;
                        }
                        if(fp>=0)continue;
                        int h=g.indices[qs]+1;
                        ref Node b=ref g.nodes[h];
                        double dx=b.X-qx,dy=b.Y-qy,dist=Math.Sqrt(dx*dx+dy*dy);
                        double ang=Heading(dx,dy);
                        if(h<g.last&&dist<blend)
                        {
                            double turn=b.A-ang;
                            if(turn>180)turn-=360;if(turn< -180)turn+=360;
                            ang+=(1-dist/blend)*turn*mix;
                        }
                        float score=(float)(dist+b.Rem+Diff(qa,ang)*(weight+.4*v)-bonus*v);
                        ulong k=precision
                            ? ((ulong)(uint)(qx/52)<<8)|(uint)(qa/3)
                            : project
                            ? ((ulong)(uint)(qx>>6)<<8)|(uint)(qa>>2)
                            : sparse
                            ? ((ulong)(uint)(qx/90)<<32)|((ulong)(uint)((qy+1000000)/90)<<12)|(uint)((qa>>3)*16+v)
                            : wide
                            ? ((ulong)(uint)(qx/75)<<32)|((ulong)(uint)((qy+1000000)/75)<<12)|(uint)((qa/7)*16+v)
                            : ((ulong)(uint)(qx/50)<<32)|((ulong)(uint)((qy+1000000)/50)<<12)|(uint)((qa/5)*16+v);
                        int slot=(int)((k*11400714819323198485UL)>>51);
                        while(stamp[slot]==t+1&&key[slot]!=k)slot=(slot+1)&(M-1);
                        int ci;
                        if(stamp[slot]==t+1){ci=index[slot];if(scores[ci]<=score)continue;}
                        else{stamp[slot]=t+1;key[slot]=k;ci=index[slot]=nc++;}
                        ref Choice dst=ref c[ci];
                        dst.p.x=qx;dst.p.y=qy;dst.p.s=qs;dst.p.a=qa;dst.p.v=v;
                        dst.p.command=(v-p.v+1)*31+d+15;scores[ci]=score;ranks[ci]=ci;dst.parent=i;
                    }
                }
            }
            if(fp>=0)
            {
                temp[t]=(byte)fc;
                for(int z=t-1;z>=0;--z)
                {
                    int rec=history[z*width+fp];
                    temp[z]=(byte)(rec&127);fp=rec>>7;
                }
                return Accept(t+1);
            }
            if(nc==0)return false;
            int count=0,target=Math.Min(nc,width),furthest=0;
            for(int j=0;j<nc&&count<target;)
            {
                int m=Math.Min(target-count,nc-j);
                if(nc-j>m)Best(ranks,scores,j,nc-1,j+m-1);
                for(int i=0;i<m;++i,++j)
                {
                    int ci=ranks[j];State q=c[ci].p;
                    if(q.v!=0&&Brake(q,look,g,scratch)<0)continue;
                    beam[count]=q;
                    history[t*width+count++]=(ushort)((c[ci].parent<<7)|q.command);
                    furthest=Math.Max(furthest,q.x);
                }
                if(j>=3*width&&count!=0)break;
            }
            if(count==0)
            {
                State q=beam[0];int v=q.v==0?0:q.v-1;
                if(!Step(ref q,v,Turn(q.a,g.Aim(q,look*v)))||q.s==end)return false;
                beam[0]=q;history[t*width]=(ushort)q.command;furthest=q.x;
                count=1;
            }
            size=count;
            if(furthest>high){high=furthest;stuck=0;}else if(++stuck>160)break;
        }
        return false;
    }
    // Exact one-gate-per-tick trajectories. For each predecessor the next
    // horizontal displacement is fixed, so most v/turn pairs drop out.
    // Motion inside one slab is legal iff both endpoints lie in the slab.
    // Only the final replay can accept; a clipped frontier is not a proof.
    static bool Portals()
    {
        const int W=64;
        var a=new State[W];var b=new State[W];
        ushort[] history=new ushort[end*W];
        int size=1;
        for(int i=0;i<end;++i)
        {
            ref Gate g=ref gates[i+1];
            int deltaX=g.X-gates[i].X;
            if(deltaX>1000)return false;
            int n=0;
            for(int j=0;j<size&&n<W;++j)
            {
                ref State p=ref a[j];
                int floor=Math.Max(p.v-1,(deltaX+99)/100);
                for(int v=Math.Min(p.v+1,10);v>=floor&&n<W;--v)
                {
                    int angle=p.a-15;if(angle<0)angle+=360;
                    for(int d=0;d<31&&n<W;++d)
                    {
                        if(angle==360)angle=0;
                        int h=angle++;
                        ref Delta r=ref delta[v*360+h];
                        if(r.X!=deltaX)continue;
                        int yy=p.y+r.Y;
                        if(Math.Abs(2*yy-g.C)>g.W)continue;
                        int z=0;
                        for(;z<n;++z)if(b[z].a==h&&b[z].v==v&&b[z].y==yy)break;
                        if(z<n)continue;
                        b[n].y=yy;b[n].v=v;b[n].a=h;
                        history[i*W+n++]=(ushort)((j<<7)|((v+1-p.v)*31+d));
                    }
                }
            }
            if(n==0)return false;
            size=n;
            var tmp=a;a=b;b=tmp;
        }
        int k=0;
        for(int i=end-1;i>=0;--i)
        {
            int t=history[i*W+k];k=t>>7;temp[i]=(byte)(t&127);
        }
        Bound();return Accept(end);
    }
    [MethodImpl(MethodImplOptions.NoOptimization)]
    static void Plan()
    {
        period=0;limit=0;Physics();
        if(end>=3&&Math.Abs(gates[1].C)<=gates[1].W+52&&gates[0].Len>=97&&gates[0].Len<=100&&gates[1].Len<=200&&gates[2].Len<=300&&Portals())return;
        int witness=K;
        if(K==0&&end>=110&&finish<=end*240)
        {
            double distance=guide.nodes[0].Rem;
            if(distance<=finish*1.02){Bound();if(Pace(limit*1.12))return;}
            double turns=0,last=0;
            for(int j=0;j<guide.last;++j)
            {
                double a=guide.nodes[j].A;turns+=Diff(a,last);last=a;
            }
            // The steering budget is 15 degrees per tick. When sustained
            // curvature consumes much of it, search in displacement space.
            // If the compact pass stalls, recover the six-state controller
            // before falling back to the wider general-purpose search.
            if((distance>=finish*1.16||turns>=10*end||end>=300&&turns>=7*end)&&
                (turns>=11*end?Drift(3):Drift(4)||Drift(6)))
            {
                if(K>5000&&distance<=finish*1.12&&(period=Period())!=0)
                    {Bound();Beam(14,180,140,false,false,true,false,true);}
                return;
            }
        }
        Bound();Regular(witness);
    }
    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Regular(int witness)
    {
        if(best.Length<MaxK)
        {
            Array.Resize(ref best,MaxK);
            Array.Resize(ref temp,MaxK);
        }
        // Try both a taut guide and a guide near the middle of every portal.
        if(Sprint(40)||Sprint(500000))return;
        // On a short winding course search directly; the broad racing
        // controller rarely beats a feasible multi-trajectory search here.
        bool searched=guide.nodes[0].Rem<3200000 && K==witness;
        if(searched)
        {
            period=Period();
            // Dense sequences of reversals need lateral and speed diversity.
            // Use one full-state pass there rather than first collapsing y.
            bool denseTrack=finish<=end*240;
            bool mild=finish<=end*400&&guide.nodes[0].Rem<=finish*1.12;
            if(mild&&(Beam(14,180,140,false,false,true,false,true)||K>=145))return;
            if(denseTrack)
            {
                if(Beam(16,220,140,false,false,true))return;
                if(K>=145)
                {
                    if(end<150&&time>limit*7)Beam(44,220,140,false);
                    return;
                }
            }
            else
            {
                int gap=guide.nodes[0].Rem>=200000?190:200;
                if(Beam(7,gap,180,false,false,true,true))return;
                if(K>=145)
                {
                    if(K<400&&time>limit*1.35&&finish<end*500)Beam(24,220,140,false,false,true);
                    return;
                }
            }
            if(K>0)
            {
                // Refine sharp short tracks with complementary guide margins.
                if(Beam(28,220,140,false))return;
                Beam(16,0,80,false,false,true);
                return;
            }
            if(!denseTrack&&(Beam(16,220,140,false,false,true)||K>=145))return;
        }
        if(Race(guide.nodes[0].Rem>=4000000?2:3,24))return;
        if(K==0&&Race(4,17))return;
        if(K>=700&&K<5000&&time<=limit*1.12&&Race(4,48))return;
        if(K==0||K<=5000)
        {
            // Coarser cells plus turn extrema improve angular diversity on a
            // cheaper frontier. Retain the full search for precision turns.
            double prior=time;
            if(K>=145&&!searched)
            {
                if(Beam(20,220,140,false,false,true))return;
                if(time<prior*.997 && K>=145)return;
            }
            int w=K==0?44:Math.Clamp(75000/K,18,44);
            if(Beam(w,220,140,false))return;
            if(K<300||(time>=prior*.997&&finish<end*400))
                if(Beam(54,160,140,false,true))return;
        }
        if(K==0)Beam(44,40,120,true);
    }
    [MethodImpl(MethodImplOptions.NoOptimization)]
    public static void Main()
    {
        if(Load())
        {
            int x=0,v=0;
            while(x<finish){best[K++]=(byte)(v==10?46:77);v=Math.Min(10,v+1);x+=v*100;}
        }
        else Plan();
        if(K>0)Emit();
    }
}
