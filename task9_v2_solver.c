#define _GNU_SOURCE
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <unistd.h>
#include <limits.h>
#define N 2005
#define MAXB 256
#define MAXC (MAXB*93)
#define HS 65536
#define MAXK 200000
static int n,X[N],L[N],U[N],DX[11][360],DY[11][360]; /* boundaries in doubled mm */
static int px[N],py[N],np,segpath[N]; static double rem[N],pa[N],plen[N];
static char input[150000],out[1800010]; static int ip;
static int readmm(void){while(input[ip]&&input[ip]<=32)ip++;int sign=1;if(input[ip]=='-'){sign=-1;ip++;}int v=0;while(input[ip]>='0'&&input[ip]<='9')v=v*10+input[ip++]-48;v*=1000;if(input[ip]=='.'){ip++;int p=100;while(input[ip]>='0'&&input[ip]<='9'){v+=(input[ip++]-48)*p;p/=10;}}return v*sign;}
static int nearseg(int x,int s){while(s+1<n-1&&x>=X[s+1])s++;while(s>0&&x<X[s])s--;return s;}
static int pointok(int x,int y,int s){int64_t a=X[s+1]-X[s],b=x-X[s];int64_t q=(int64_t)2*y*a;return q>=(int64_t)L[s]*a+(int64_t)(L[s+1]-L[s])*b&&q<=(int64_t)U[s]*a+(int64_t)(U[s+1]-U[s])*b;}
static inline int crossok(int x,int y,int dx,int dy,int j){int64_t q=2*((int64_t)y*dx+(int64_t)dy*(X[j]-x));int64_t l=(int64_t)L[j]*dx,u=(int64_t)U[j]*dx;return dx>0?(q>=l&&q<=u):(q<=l&&q>=u);}
static inline int moveok(int x,int y,int dx,int dy,int s,int *ns){int xx=x+dx,yy=y+dy;if(xx<0)return 0;if(dx>0){while(s+1<n&&X[s+1]<=xx){if(!crossok(x,y,dx,dy,s+1))return 0;if(++s==n-1){*ns=s;return 1;}}}else if(dx<0){while(s>0&&X[s]>xx){if(!crossok(x,y,dx,dy,s))return 0;--s;} }*ns=s;return pointok(xx,yy,s);}
static int norm(int a){return a<0?a+360:(a>=360?a-360:a);}
static double adiff(double a,double b){double t=fabs(a-b);return t>180?360-t:t;}
static void guide(int margin){np=1;px[0]=0;py[0]=0;int j=1;while(j<n){int ax=px[np-1],ay=py[np-1],li=j,ui=j;double lo=-1e30,hi=1e30;int k;for(k=j;k<n;k++){int m=margin;if(m>(U[k]-L[k])/4-1)m=(U[k]-L[k])/4-1;if(m<0)m=0;double l=(L[k]*.5+m-ay)/(X[k]-ax),u=(U[k]*.5-m-ay)/(X[k]-ax);if(l>hi){px[np]=X[ui];py[np++]=(int)floor(U[ui]*.5-fmin(margin,fmax(0,(U[ui]-L[ui])/4-1)));j=ui+1;break;}if(u<lo){px[np]=X[li];py[np++]=(int)ceil(L[li]*.5+fmin(margin,fmax(0,(U[li]-L[li])/4-1)));j=li+1;break;}if(l>lo){lo=l;li=k;}if(u<hi){hi=u;ui=k;}}
if(k==n){double a=fmax(lo,fmin(0.,hi));px[np]=X[n-1];py[np++]=(int)llround(ay+a*(X[n-1]-ax));break;}}
rem[np-1]=0;for(int i=np-2;i>=0;i--){double dx=px[i+1]-px[i],dy=py[i+1]-py[i];plen[i]=hypot(dx,dy);pa[i]=atan2(dy,dx)*180/M_PI;if(pa[i]<0)pa[i]+=360;rem[i]=rem[i+1]+plen[i];}int k=0;for(int i=0;i<n;i++){while(k+1<np-1&&X[i]>=px[k+1])k++;segpath[i]=k;}}
typedef struct{int x,y;unsigned short s,a;unsigned char v,cmd;unsigned short parent;float score;} State;
static State beam[2][MAXB],cand[MAXC];static int hidx[HS],hstamp[HS],stamp=0;static uint64_t hkey[HS];static unsigned short *hist;static unsigned char bestcmd[MAXK],tmpcmd[MAXK];static int bestk;static double besttime=1e30;static double started;
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
static inline double score(int x,int y,int s,int a,int v,int mode){int k=segpath[s];while(k+1<np-1&&x>=px[k+1])k++;while(k>0&&x<px[k])k--;double dx=px[k+1]-x,dy=py[k+1]-y;double dist=sqrt(dx*dx+dy*dy);double rr=dist+rem[k+1];double gd=py[k]+(double)(py[k+1]-py[k])*(x-px[k])/(px[k+1]-px[k]);double off=fabs(y-gd);double desired=pa[k]; /* target next path point, blend heading at bends */
if(dist<4000||off>150){desired=atan2(dy,dx)*180/M_PI;if(desired<0)desired+=360;}
if(k+2<np&&dist<1200){double blend=(1200-dist)/1200*.45;double dd=pa[k+1]-desired;if(dd>180)dd-=360;if(dd< -180)dd+=360;desired+=dd*blend;if(desired<0)desired+=360;if(desired>=360)desired-=360;}
 double ang=adiff(a,desired);double penalty=ang*(3.0+v*1.9);double speedbonus=(mode==1?65:45)*v;double turnpen=0;if(k+2<np){double turn=adiff(pa[k],pa[k+1]);if(turn>18){double safe=dist/(100.+turn*3.)+fmax(1.0,10.-turn*.12);double ex=v-safe;if(ex>0)turnpen=ex*ex*25.;}}return rr+off*(mode==2?.4:.10)+penalty-speedbonus+turnpen;}
/* A cheap stopping-envelope check. Try braking with several steering choices. */
static int brakeok(State p){int x=p.x,y=p.y,s=p.s,a=p.a;for(int v=p.v-1;v>0;--v){int k=segpath[s];while(k+1<np-1&&x>=px[k+1])k++;while(k>0&&x<px[k])k--;double target=atan2((double)py[k+1]-y,(double)px[k+1]-x)*180/M_PI;int want=(int)lround(target);if(want<0)want+=360;int delta=want-a;if(delta>180)delta-=360;if(delta< -180)delta+=360;if(delta>15)delta=15;if(delta< -15)delta=-15;int best=-1,bs=0;double bv=1e30;for(int z=0;z<7;z++){int d=z==0?delta:z==1?-15:z==2?15:z==3?0:z==4?-8:z==5?8:delta/2;int aa=norm(a+d),ns,dx=DX[v][aa],dy=DY[v][aa];if(!moveok(x,y,dx,dy,s,&ns))continue;if(ns==n-1)return 1;double val=score(x+dx,y+dy,ns,aa,v,0);if(val<bv){bv=val;best=aa;bs=ns;}}if(best<0)return 0;x+=DX[v][best];y+=DY[v][best];s=bs;a=best;}return 1;}
static inline uint64_t key(int x,int y,int a,int v,int cell,int ab){uint64_t xx=(unsigned)(x/cell),yy=(unsigned)((y+1000000)/cell);return (xx<<32)|(yy<<12)|((unsigned)(a/ab)<<4)|v;}
static inline uint64_t mix(uint64_t a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}
static void selectk(State *p,int n,int k){int l=0,r=n-1;while(l<r){float pivot=p[(l+r)/2].score;int i=l,j=r;while(i<=j){while(p[i].score<pivot)i++;while(p[j].score>pivot)j--;if(i<=j){State t=p[i];p[i++]=p[j];p[j--]=t;}}if(k<=j)r=j;else if(k>=i)l=i;else break;}}
static void save(int t,int parent,int cmd,double tm,int B){if(tm>=besttime)return;tmpcmd[t]=cmd;for(int i=t-1;i>=0;i--){unsigned short h=hist[(size_t)i*B+parent];tmpcmd[i]=h&127;parent=h>>7;}besttime=tm;bestk=t+1;memcpy(bestcmd,tmpcmd,bestk);}
static void search(int B,int cell,int ab,int margin,int mode,double deadline){guide(margin);hist=malloc((size_t)MAXK*B*sizeof(*hist));if(!hist)return;int bn=1;beam[0][0]=(State){0,0,0,0,0,0,0,0};int side=0;double bestprog=1e30;int stall=0;for(int t=0;t<MAXK&&t*.1<besttime;t++){if((t&31)==0&&now()-started>deadline)break;int cn=0;double ft=besttime;int fp=-1,fc=0;++stamp;for(int i=0;i<bn;i++){State p=beam[side][i];for(int dv=-1;dv<=1;dv++){int v=p.v+dv;if(v<0||v>10||(mode==4&&v>4))continue;for(int d=-15;d<=15;d++){int a=norm(p.a+d),dx=DX[v][a],dy=DY[v][a],s;if(!v&&d==0&&p.v==0)continue;int cmd=(dv+1)*31+d+15;if(!moveok(p.x,p.y,dx,dy,p.s,&s))continue;int x=p.x+dx,y=p.y+dy;if(s==n-1){double tm=.1*(t+(double)(X[n-1]-p.x)/dx);if(tm<ft){ft=tm;fp=i;fc=cmd;}continue;}float sc=(float)score(x,y,s,a,v,mode);uint64_t hk=key(x,y,a,v,cell,ab);unsigned h=mix(hk)&(HS-1);while(hstamp[h]==stamp&&hkey[h]!=hk)h=(h+1)&(HS-1);int ci;if(hstamp[h]==stamp){ci=hidx[h];if(cand[ci].score<=sc)continue;}else{hstamp[h]=stamp;hkey[h]=hk;ci=hidx[h]=cn++;}cand[ci]=(State){x,y,s,a,v,cmd,i,sc};}}}if(fp>=0){save(t,fp,fc,ft,B);break;}if(!cn)break;int take=cn<B?cn:B;if(mode>=3){int pool=cn<B*(mode==4?5:3)?cn:B*(mode==4?5:3);if(cn>pool)selectk(cand,cn,pool-1);for(int i=0;i<pool;i++)if(cand[i].v>1&&!brakeok(cand[i]))cand[i].score+=1800+100*cand[i].v;if(pool>take)selectk(cand,pool,take-1);}else if(cn>take)selectk(cand,cn,take-1);side^=1;float min=INFINITY;for(int i=0;i<take;i++){beam[side][i]=cand[i];hist[(size_t)t*B+i]=(cand[i].parent<<7)|cand[i].cmd;if(cand[i].score<min)min=cand[i].score;}bn=take;if(min<bestprog-10){bestprog=min;stall=0;}else if(++stall>140)break;}free(hist);}
static int straight(void){int x=0,y=0,s=0;int k=0,v=0;while(x<X[n-1]&&k<MAXK){int nv=v<10?v+1:10;int dx=nv*100,ns;if(!moveok(x,y,dx,0,s,&ns))return 0;tmpcmd[k++]=(nv!=v?2:1)*31+15;if(ns==n-1){besttime=.1*(k-1+(double)(X[n-1]-x)/dx);bestk=k;memcpy(bestcmd,tmpcmd,k);return 1;}x+=dx;s=ns;v=nv;}return 0;}
// Lower bound on travel time, in seconds. Project each path portion
// onto a unit vector from the existing guide. At every section the
// coefficient of y is known, so minimize it over the whole gate.
// This also holds if the skater crosses some sections repeatedly.
static double lower_time(void){
 guide(0);
 double D=0,prev=0;
 int j=0;
 for(int i=0;i<n;i++){
  if(i && j+1<np && X[i]==px[j+1])j++;
  double sy=0;
  if(i<n-1){
   double len=plen[j];
   sy=(py[j+1]-py[j])/len;
   D+=(X[i+1]-X[i])*((px[j+1]-px[j])/len);
  }
  if(i)D+=(prev-sy)*(prev>=sy?L[i]:U[i])*.5;
  prev=sy;
 }
 // Use the fastest actual rounded displacement for each speed.
 double tm=0,reach=0;
 D-=.001;
 for(int v=1;v<=10;v++){
  for(int a=0;a<360;a++){
   double d=hypot(DX[v][a],DY[v][a]);if(d>reach)reach=d;
  }
  if(D<=reach||v==10)return .1*(tm+D/reach);
  D-=reach;tm++;
 }
 return 0;
}
static inline int turn(int a,int goal){
 int d=goal-a;if(d>180)d-=360;if(d< -180)d+=360;
 return d>15?15:d< -15?-15:d;
}
// Width-one advance on the original guide. Try steering corrections
// in order of deviation. Test every crossed gate with moveok.
static int sprint(int margin,int style){
 guide(margin);
 int x=0,y=0,s=0,a=0,v=0;
 for(int t=0;t<MAXK&&t*.1<besttime;t++){
  int k=segpath[s],nv=v<10?v+1:10;
  double ux=px[k+1]-x,uy=py[k+1]-y;
  if(!style&&k+2<np){
   double d=sqrt(ux*ux+uy*uy);
   if(d<100*nv){
    double f=(100*nv-d)/plen[k+1];
    ux+=f*(px[k+2]-px[k+1]);uy+=f*(py[k+2]-py[k+1]);
   }
  }
  int goal=norm((int)lround(atan2(uy,ux)*(180/M_PI)));
  int want=turn(a,goal),ok=0;
  for(int z=0;z<=60;z++){
   int da=want+((z&1)?(z+1)/2:-z/2);
   if(da>15||da< -15)continue;
   int na=norm(a+da),dx=DX[nv][na],dy=DY[nv][na],ns;
   if(!moveok(x,y,dx,dy,s,&ns))continue;
   tmpcmd[t]=(nv-v+1)*31+da+15;
   if(ns==n-1){
    double tm=.1*(t+(double)(X[n-1]-x)/dx);
    if(tm<besttime){besttime=tm;bestk=t+1;memcpy(bestcmd,tmpcmd,bestk);}
    return 1;
   }
   x+=dx;y+=dy;s=ns;a=na;v=nv;ok=1;break;
  }
  if(!ok)return 0;
 }
 return 0;
}
// Specialize the original stopping-envelope test for one deterministic
// steering policy. If acceleration fails, reuse the tested braking step.
static inline int drive(State *st,int v,double look){
 int k=segpath[st->s],a=st->a;
 double ux=px[k+1]-st->x,uy=py[k+1]-st->y;
 if(k+2<np){
  double d=sqrt(ux*ux+uy*uy);
  if(d<look*v){
   double f=(look*v-d)/plen[k+1];if(f>1)f=1;
   ux+=f*(px[k+2]-px[k+1]);uy+=f*(py[k+2]-py[k+1]);
  }
 }
 int aim=norm((int)lround(atan2(uy,ux)*(180/M_PI)));
 int want=turn(a,aim);
 if(st->v==0&&v&&adiff(aim,a)>20)return 0;
 for(int z=0;z<=60;z++){
  int da=want+((z&1)?(z+1)/2:-z/2);
  if(da>15||da< -15)continue;
  int na=norm(a+da),dx=DX[v][na],dy=DY[v][na],ns;
  if(!moveok(st->x,st->y,dx,dy,st->s,&ns))continue;
  st->cmd=(v-st->v+1)*31+da+15;
  st->x+=dx;st->y+=dy;st->s=ns;st->a=na;st->v=v;
  return 1;
 }
 return 0;
}
static inline int reserve(State st,double look){
 while(st.s!=n-1&&st.v>1)if(!drive(&st,st.v-1,look))return 0;
 return 1;
}
static void controlled(int margin,double look,double deadline){
 guide(margin);
 State cur={0};
 int high=0,lost=0;
 for(int t=0;t<MAXK&&t*.1<besttime;t++){
  if(!(t&255)&&now()-started>deadline)return;
  for(int v=cur.v==10?10:cur.v+1;v>=0&&v>=cur.v-1;v--){
   State q=cur;
   if(!drive(&q,v,look))continue;
   if(v>=cur.v&&!reserve(q,look))continue;
   tmpcmd[t]=q.cmd;
   if(q.s==n-1){
    double tm=.1*(t+(double)(X[n-1]-cur.x)/(q.x-cur.x));
    if(tm<besttime){besttime=tm;bestk=t+1;memcpy(bestcmd,tmpcmd,bestk);}
    return;
   }
   cur=q;break;
  }
  if(cur.x>high){high=cur.x;lost=0;}else if(++lost>64)return;
 }
}
static void optimize9(void){
 double limit=1.14999*lower_time();
 #define GOOD (bestk&&besttime<=limit)
 #ifdef REPORT
 fprintf(stderr,"lower %.2f limit %.2f ",limit/1.14999,limit);
 #endif
 sprint(40,0);
 if(!GOOD)sprint(180,0);
 if(!GOOD)sprint(40,1);
 if(!GOOD)sprint(500,0);
 #ifdef REPORT
 fprintf(stderr,"sprint %.2f ",bestk?besttime:0);
 #endif
 if(!GOOD)controlled(100,120,.12);
 if(!GOOD)controlled(350,150,.22);
 if(!GOOD)controlled(45,90,.32);
 #ifdef REPORT
 fprintf(stderr,"ctrl %.2f ",bestk?besttime:0);
 #endif
 if(!GOOD)search(2,100,6,40,0,.32);
 #ifdef REPORT
 fprintf(stderr,"b2 %.2f ",bestk?besttime:0);
 #endif
 if(!GOOD)search(5,100,6,40,0,.70);
 #ifdef REPORT
 fprintf(stderr,"b5 %.2f\n",bestk?besttime:0);
 #endif
 if(GOOD)return;
 // Keep an uncertified candidate separately so it cannot suppress
 // the original fallback searches or prematurely bound their time.
 static unsigned char backup[MAXK];
 int bk=bestk;double bt=besttime;
 if(bk)memcpy(backup,bestcmd,bk);
 bestk=0;besttime=1e30;
int longtrack=X[n-1]>1000000;search(longtrack?24:64,100,6,40,0,longtrack?5.0:3.0);if(!bestk||(!longtrack&&now()-started<3.2))search(longtrack?40:128,70,5,20,1,6.3);if(!bestk||(!longtrack&&now()-started<6.4))search(longtrack?48:128,50,5,45,3,7.2);if(!bestk&&now()-started<7.2)search(longtrack?48:256,30,3,20,3,8.1);if(!bestk&&now()-started<8.1)search(longtrack?48:192,30,3,45,4,8.8);
 if(bt<besttime){besttime=bt;bestk=bk;memcpy(bestcmd,backup,bk);}
}
__attribute__((visibility("default"))) int run_solver(void){started=now();int len=0,r;while(len<(int)sizeof(input)-1&&(r=read(0,input+len,sizeof(input)-1-len))>0)len+=r;input[len]=0;ip=0;n=readmm()/1000;if(n<2||n>N)return 1;for(int i=0;i<n;i++){X[i]=readmm();int c=readmm(),w=readmm();L[i]=2*c-w;U[i]=2*c+w;}for(int v=0;v<=10;v++)for(int a=0;a<360;a++){DX[v][a]=(int)lround(100*v*cos(a*M_PI/180));DY[v][a]=(int)lround(100*v*sin(a*M_PI/180));}if(!straight()){optimize9();}
if(!bestk)return 2;int p=sprintf(out,"%d\n",bestk);for(int i=0;i<bestk;i++){int c=bestcmd[i],d=c%31-15;out[p++]="S-W"[c/31];out[p++]=' ';if(d<0){out[p++]='-';d=-d;}if(d>=10)out[p++]='1';out[p++]='0'+d%10;out[p++]='\n';}for(int q=0;q<p;){int z=write(1,out+q,p-q);if(z<=0)break;q+=z;}return 0;}
#ifdef STANDALONE
int main(void){return run_solver();}
#endif
