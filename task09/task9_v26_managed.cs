// Snow Challenge #9, v26. .NET 8. Receding-horizon route search.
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
    static Gate[] gates=new Gate[MaxN];
    static Delta[] delta=new Delta[11*360];
    static int end,finish;
    static readonly byte[] best=new byte[MaxK],temp=new byte[MaxK];
    static byte[] input=new byte[90000];
    static int ip,K;
    static double time=double.PositiveInfinity;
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
    static void Emit()
    {
        byte[] o=new byte[7*K+12];
        int p=0,k=K;
        do{o[p++]=(byte)(48+k%10);k/=10;}while(k!=0);
        Array.Reverse(o,0,p);o[p++]=10;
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
    [MethodImpl(Inline)]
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
    [MethodImpl(Inline)]
    static bool Cross(in Gate g,int x,int y,int dx,int dy)
    {
        int diff=(2*y-g.C)*dx+2*dy*(g.X-x);
        return Math.Abs(diff)<=g.W*Math.Abs(dx);
    }
    // Linear walls: checking every crossed gate and the new endpoint is exact.
    // The last step is clipped to the finish gate.
    [MethodImpl(Hot)]
    static int Segment(int x,int y,int dx,int dy,int s)
    {
        int xx=x+dx,yy=y+dy;
        if(xx<0)return -1;
        if(dx>0)
        {
            while(xx>=gates[s+1].X)
            {
                if(!Cross(gates[++s],x,y,dx,dy))return -1;
                if(s==end)return s;
            }
        }
        else while(xx<gates[s].X)
        {
            if(!Cross(gates[s],x,y,dx,dy))return -1;
            --s;
        }
        ref Gate b=ref gates[s];
        int t=xx-b.X;
        long diff=(long)(2*yy-b.C)*b.Len-(long)t*b.DC;
        return Math.Abs(diff)<=b.Width+(long)t*b.DW?s:-1;
    }
    [MethodImpl(Hot)]
    static bool Step(ref State p,int v,int d)
    {
        int a=Norm(p.a+d);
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
        public Node[] nodes=new Node[MaxN];
        public int[] indices=new int[MaxN];
        public int last;
        public bool fast;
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
        [MethodImpl(Hot)]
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
    [MethodImpl(Inline)]
    static int Steer(double x,double y)
    {
        double ax=Math.Abs(x),ay=Math.Abs(y);
        int a=ay>ax?90-octant[(int)(ax*4096/ay+.5)]:octant[(int)(ay*4096/(ax+1e-18)+.5)];
        if(x<0)a=180-a;
        return y<0&&a!=0?360-a:a;
    }
    static Line guide;
    static double limit;
    static void Physics()
    {
        for(int i=0;i<octant.Length;++i)octant[i]=(byte)(Math.Atan(i/4096.0)*(180/Math.PI)+.5);
        guide=new Line(0);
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
            for(int a=0;a<360;++a)
            {
                (double sin,double cos)=Math.SinCos(a*(Math.PI/180));
                int x=(int)Math.Round(100*v*cos,MidpointRounding.AwayFromZero);
                int y=(int)Math.Round(100*v*sin,MidpointRounding.AwayFromZero);
                delta[360*v+a]=new Delta{X=x,Y=y};
                max=Math.Max(max,Math.Sqrt(x*x+y*y));
            }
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
    [MethodImpl(Inline)]
    static bool Exit(in State p)
    {
        if(p.s>=end-1||gates[p.s+1].X-p.x>=100)return true;
        int guess=Norm((int)(Heading(gates[p.s+1].X-p.x,gates[p.s+1].C*.5-p.y)+.5));
        ref Delta guessed=ref delta[360+guess];
        if(guessed.X>0&&Segment(p.x,p.y,guessed.X,guessed.Y,p.s)>=0)return true;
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
    [MethodImpl(Hot)]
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
    sealed class Car
    {
        public State p;
        public State[] path=new State[11], spare=new State[11];
        public int i,len;
        public byte[] cmds=new byte[64];
        public void Set(Car other)
        {
            p=other.p;i=0;len=other.len-other.i;
            for(int z=0;z<len;++z)path[z]=other.path[z+other.i];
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
                    int len=Brake(q,look,g,car.spare,quick);
                    if(len<0)continue;
                    State[] b=car.path;car.path=car.spare;car.spare=b;
                    p=q;car.i=0;car.len=len;moved=true;
                    break;
                }
                if(moved)break;
            }
            if(!moved)
            {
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
    static bool Unfold(int[] history,int width,int depth,int rec,int tick)
    {
        int pos=tick;
        for(int i=depth;i>=0;--i)
        {
            int parent=rec>>12;
            int d=((rec>>2)&511)-180;
            int skip=(Math.Abs(d)-1)/15;
            if(skip==0)temp[--pos]=(byte)((rec&3)*31+d+15);
            else
            {
                int turn=d>0?15:-15;
                temp[--pos]=(byte)(77+d-skip*turn);
                for(int j=skip-1;j>=0;--j)temp[--pos]=(byte)((j>0||i==0?46:15)+turn);
            }
            if(i!=0)rec=history[(i-1)*width+parent];
        }
        if(pos!=0)return false;
        Accept(tick);return K==tick;
    }
    [MethodImpl(Hot)]
    static bool Drift(int width)
    {
        const int pay=18,margin=80,extra=12,angleCost=1,speed=12;
        var g=new Line(margin);
        var beam=new Motion[width];
        var next=new Motion[width];
        var history=GC.AllocateUninitializedArray<int>(width*7800);
        var scratch=new State[11];
        int size=1,stale=0,high=0;
        for(int depth=0;depth<7800;depth++)
        {
            int count=0,finishRec=-1,ticks=0,furthest=0;
            double ft=time;
            for(int i=0;i<size;i++)
            {
                State p=beam[i].p;
                ref Node point=ref g.nodes[g.indices[p.s]+1];
                int aim=(int)(Heading(point.X-p.x,point.Y-p.y)+.5)-p.a;
                if(aim< -180)aim+=360;else if(aim>180)aim-=360;
                int last=p.v>1?2:extra;
                for(int n=-1;n<=last;n++)
                {
                    int d=n==-1?aim:n==0?0:((n+1)>>1)*((n&1)!=0?15:-15);
                    if(n==-1)
                    {
                        if(Math.Abs(d)>15&&p.v>1)continue;
                        if(d%15==0)continue;
                    }
                    int pause=(Math.Abs(d)-1)/15;
                    int tick=beam[i].tick+pause+1;
                    if(tick>MaxK)continue;
                    for(int v=pause>0?1:Math.Min(10,p.v+1);v>=1&&v>=p.v-1;v--)
                    {
                        State q=p;
                        if(!Step(ref q,v,d))continue;
                        int rec=i<<12|(d+180)<<2|(v-p.v+1);
                        if(q.s==end)
                        {
                            double tm=tick-1+(double)(finish-p.x)/(q.x-p.x);
                            if(tm<ft){ft=tm;finishRec=rec;ticks=tick;}
                            continue;
                        }
                        if(finishRec>=0)continue;
                        int h=g.indices[q.s]+1;
                        ref Node b=ref g.nodes[h];
                        double dx=b.X-q.x,dy=b.Y-q.y,dist=Math.Sqrt(dx*dx+dy*dy);
                        double ang=Heading(dx,dy);
                        if(h<g.last&&dist<300)
                        {
                            double turn=b.A-ang;
                            if(turn>180)turn-=360;if(turn< -180)turn+=360;
                            ang+=(1-dist/300)*turn*.65;
                        }
                        float score=(float)(dist+b.Rem+Diff(q.a,ang)*(angleCost+.4*v)-speed*v+pay*tick);
                        if(count==width&&next[width-1].score<=score)continue;
                        int hit=count;
                        for(int j=0;j<count;++j)
                        {
                            ref State other=ref next[j].p;
                            if(other.v==v&&Math.Abs(other.x-q.x)<35&&Math.Abs(other.y-q.y)<35&&Math.Abs(other.a-q.a)<10)
                            {hit=j;break;}
                        }
                        if(hit<count&&next[hit].score<=score)continue;
                        if(width==6&&v>2&&Brake(q,180,g,scratch)<0)continue;
                        int z=Math.Min(width-1,hit);
                        if(hit==count&&count<width)++count;
                        while(z>0&&next[z-1].score>score){next[z]=next[z-1];--z;}
                        next[z].p=q;next[z].rec=rec;next[z].tick=tick;next[z].score=score;
                    }
                }
            }
            if(finishRec>=0)return Unfold(history,width,depth,finishRec,ticks);
            if(count==0)return false;
            for(int j=0;j<count;j++)
            {
                history[depth*width+j]=next[j].rec;
                furthest=Math.Max(furthest,next[j].p.x);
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
        public float score;
        public int parent;
    }
    [MethodImpl(Hot)]
    static void Best(Choice[] a,int lo,int hi,int cut)
    {
        while(lo<hi)
        {
            float pivot=a[(lo+hi)>>1].score;
            int x=lo,y=hi;
            while(x<=y)
            {
                while(a[x].score<pivot)++x;
                while(a[y].score>pivot)--y;
                if(x<=y){Choice tmp=a[x];a[x++]=a[y];a[y--]=tmp;}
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
                        State q=p;
                        if(v==0)
                        {
                            q.a=Norm(p.a+d);q.v=0;q.command=(1-p.v)*31+d+15;
                        }
                        else if(!Step(ref q,v,d))continue;
                        if(q.s==end)
                        {
                            double tm=t+(double)(finish-p.x)/(q.x-p.x);
                            if(tm<ft){ft=tm;fp=i;fc=q.command;}
                            continue;
                        }
                        if(fp>=0)continue;
                        int h=g.indices[q.s]+1;
                        ref Node b=ref g.nodes[h];
                        double dx=b.X-q.x,dy=b.Y-q.y,dist=Math.Sqrt(dx*dx+dy*dy);
                        double ang=Heading(dx,dy);
                        if(h<g.last&&dist<blend)
                        {
                            double turn=b.A-ang;
                            if(turn>180)turn-=360;if(turn< -180)turn+=360;
                            ang+=(1-dist/blend)*turn*mix;
                        }
                        float score=(float)(dist+b.Rem+Diff(q.a,ang)*(weight+.4*v)-bonus*v);
                        ulong k=precision
                            ? ((ulong)(uint)(q.x/52)<<8)|(uint)(q.a/3)
                            : project
                            ? ((ulong)(uint)(q.x>>6)<<8)|(uint)(q.a>>2)
                            : sparse
                            ? ((ulong)(uint)(q.x/90)<<32)|((ulong)(uint)((q.y+1000000)/90)<<12)|(uint)((q.a>>3)*16+v)
                            : wide
                            ? ((ulong)(uint)(q.x/75)<<32)|((ulong)(uint)((q.y+1000000)/75)<<12)|(uint)((q.a/7)*16+v)
                            : ((ulong)(uint)(q.x/50)<<32)|((ulong)(uint)((q.y+1000000)/50)<<12)|(uint)((q.a/5)*16+v);
                        int slot=(int)((k*11400714819323198485UL)>>51);
                        while(stamp[slot]==t+1&&key[slot]!=k)slot=(slot+1)&(M-1);
                        int ci;
                        if(stamp[slot]==t+1){ci=index[slot];if(c[ci].score<=score)continue;}
                        else{stamp[slot]=t+1;key[slot]=k;ci=index[slot]=nc++;}
                        c[ci].p=q;c[ci].score=score;c[ci].parent=i;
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
                if(nc-j>m)Best(c,j,nc-1,j+m-1);
                for(int i=0;i<m;++i,++j)
                {
                    State q=c[j].p;
                    if(q.v!=0&&Brake(q,look,g,scratch)<0)continue;
                    beam[count]=q;
                    history[t*width+count++]=(ushort)((c[j].parent<<7)|q.command);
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
        return Accept(end);
    }
    static void Plan()
    {
        period=0;Physics();
        if(end>=3&&gates[0].Len>=97&&gates[0].Len<=100&&gates[1].Len<=200&&gates[2].Len<=300&&Portals())return;
        int witness=K;
        if(K==0&&end>=110&&finish<=end*240)
        {
            double distance=guide.nodes[0].Rem;
            if(distance<=finish*1.02&&Pace(limit*1.12))return;
            double turns=0,last=0;
            for(int j=0;j<guide.last;++j)
            {
                double a=guide.nodes[j].A;turns+=Diff(a,last);last=a;
            }
            // The steering budget is 15 degrees per tick. When sustained
            // curvature consumes much of it, search in displacement space.
            if((distance>=finish*1.16||turns>=10*end||end>=300&&turns>=7*end)&&Drift(turns>=20*end?3:6))
            {
                if(K>5000&&distance<=finish*1.12&&(period=Period())!=0)
                    Beam(14,180,140,false,false,true,false,true);
                return;
            }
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
