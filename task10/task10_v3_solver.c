// CodeRun 10. Integer grid at rest, analytic continuous collision detection.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <unistd.h>
typedef uint64_t U;
typedef struct {int x,y,z;} V;
static inline V plus(V a,V b){return (V){a.x+b.x,a.y+b.y,a.z+b.z};}
static inline V neg(V a){return (V){-a.x,-a.y,-a.z};}
static inline int dot(V a,V b){return a.x*b.x+a.y*b.y+a.z*b.z;}
static inline V cross(V a,V b){return (V){a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x};}
static inline V rot(V a,int k){
 switch(k&3){
 case 1:return (V){-a.y,a.x,a.z};
 case 2:return (V){-a.x,-a.y,a.z};
 case 3:return (V){a.y,-a.x,a.z};
 default:return a;
 }
}
static const V unit[3]={{1,0,0},{0,1,0},{0,0,1}};
// Normal codes: one zero coordinate and two signed unit coordinates.
static inline int code(V d){
 return !d.x ? 2*(d.y<0)+(d.z<0) :
        !d.y ? 4+2*(d.z<0)+(d.x<0) : 8+2*(d.x<0)+(d.y<0);
}
static V normal[12],vertex[12][6];
static int rotated[4][12];
typedef struct {int8_t x[3][5];} Test;
typedef struct {int count;Test t[48];} Tests;
static Tests tab[12][12][2];
static int support(int id,V n){
 int best=-1000,r=0;
 for(int i=0;i<6;i++){int v=dot(vertex[id][i],n);if(v>best)best=v,r=i;}
 return r;
}
// All separating directions are face normals or cross products of edges.
// In the local frames a support vertex can change only when the direction
// is perpendicular to an edge. On this grid these events are multiples
// of 45 degrees (edge triples give 0, +/-sin, +/-cos, +/-1 and sums).
static void initgeom(void){
 for(int i=0;i<12;i++){
  V a=unit[(i/4+1)%3],b=unit[(i/4+2)%3],h=unit[i/4];
  if(i&2)a=neg(a);if(i&1)b=neg(b);
  normal[i]=plus(a,b);
  for(int j=0;j<6;j++){
   // The cube centre is (1/2,1/2,0), not the centroid.
   // In thirtieths: (1/15,13/15) -> (-13,+11), |z| <= 12.
   int u=j/2==1?11:-13,v=j/2==2?11:-13,w=j&1?12:-12;
   vertex[i][j]=(V){a.x*u+b.x*v+h.x*w,a.y*u+b.y*v+h.y*w,a.z*u+b.z*v+h.z*w};
  }
  for(int k=0;k<4;k++)rotated[k][i]=code(rot(normal[i],k));
 }
 for(int a=0;a<12;a++)for(int b=0;b<12;b++)for(int half=0;half<2;half++){
  Tests *set=&tab[a][b][half];
  V da=normal[a],db=normal[b];
  V ea[4]={unit[0],unit[1],unit[2],cross(da,unit[a/4])};
  V eb[4]={unit[0],unit[1],unit[2],cross(db,unit[b/4])};
  for(int j=0;j<22;j++){
   V A[3],B[3];
   for(int k=0;k<3;k++){
    V n=j<3?(j==2?da:unit[j]):j<6?rot(j==5?db:unit[j-3],k):
         cross(ea[(j-6)/4],rot(eb[(j-6)%4],k));
    A[k]=neg(n);B[k]=rot(n,-k);
   }
   if(!(A[0].x|A[0].y|A[1].x|A[1].y|A[2].x|A[2].y))continue;
   for(int sign=-1;sign<=1;sign+=2){
    // 5 times the axis at (cos,sin)=(4/5,3/5) or (3/5,4/5).
    int w0=half?2:3,w1=half?4:3,w2=-1;
    // weights (5+cos*5-sin*5)/2, sin*5, (5-cos*5-sin*5)/2
    #define REP(X,f) (sign*(w0*X[0].f+w1*X[1].f+w2*X[2].f))
    V va=vertex[a][support(a,(V){REP(A,x),REP(A,y),REP(A,z)})];
    V vb=vertex[b][support(b,(V){REP(B,x),REP(B,y),REP(B,z)})];
    #undef REP
    Test t;
    for(int k=0;k<3;k++){
     t.x[k][0]=sign*A[k].x;t.x[k][1]=sign*A[k].y;
     t.x[k][2]=sign*B[k].x;t.x[k][3]=sign*B[k].y;
     t.x[k][4]=sign*(dot(va,A[k])+dot(vb,B[k]));
    }
    int dup=0;
    for(int i=0;i<set->count;i++)if(!memcmp(&set->t[i],&t,sizeof(t))){dup=1;break;}
    if(!dup)set->t[set->count++]=t;
   }
  }
 }
}
// The projection overlap is c+u*cos(theta)+v*sin(theta)>0.
// tan(theta/2) reduces this to strict quadratic inequalities.
static int overlap(int x,int y,int z,int w,int a,int b,int half){
 const Tests *s=&tab[a][b][half];
 double lo=0,hi=0.4142135623730950488;
 double left[48],right[48];int gaps=0;
 for(int k=0;k<s->count;k++){
  const Test *t=&s->t[k];
  #define D(i) (30*(t->x[i][0]*x+t->x[i][1]*y+t->x[i][2]*z+t->x[i][3]*w)+t->x[i][4])
  int d0=D(0),d1=D(1),d2=D(2);
  #undef D
  int c=(d0+d2)/2,u=half?d1-c:d0-c,v=half?d0-c:d1-c;
  int p=c-u,r=c+u;
  if(!p){
   if(!v){if(r<=0)return 0;continue;}
   double t0=-(double)r/(2*v);
   if(v>0){if(t0>lo)lo=t0;}else if(t0<hi)hi=t0;
  }else{
   int disc=v*v-p*r;
   if(disc<=0){if(p<0)return 0;continue;}
   double inv=1.0/p,mid=-v*inv,h=sqrt((double)disc)*fabs(inv);
   double l=mid-h,f=mid+h;
   if(p<0){if(l>lo)lo=l;if(f<hi)hi=f;}
   else if(l<hi&&f>lo){
    if(l<=lo)lo=f;
    else if(f>=hi)hi=l;
    else{left[gaps]=l;right[gaps++]=f;}
   }
  }
  if(lo+1e-12>=hi)return 0;
 }
 for(int j=0;j<gaps;j++)
  if(left[j]<=lo+1e-12&&right[j]>lo){lo=right[j];j=-1;}
 return lo+1e-12<hi;
}
typedef unsigned I;
#define LOG 17
static I geomkeys[1<<LOG];
static unsigned char geomval[1<<LOG];
static inline int canonical(int x,int y){
 return x>0?(y>=0?0:1):x<0?(y<=0?2:3):(y>0?3:y<0?1:0);
}
static inline V plane(V a,int axis){
 return axis==0?(V){a.y,a.z,a.x}:axis==1?(V){a.z,a.x,a.y}:a;
}
static inline I roll4(I mask,int s){return ((mask|(mask<<4))>>(s&3))&15;}
// Bits for the four forbidden quarter arcs with the second piece moving.
static int arcs(V A,V B,int a,int b){
 int x=A.x,y=A.y,z=B.x,w=B.y;
 int ra=x*x+y*y,rb=z*z+w*w;
 // Each planar radius <= 13 sqrt(2)/30. Even a centre on
 // the hinge can collide with an off-axis piece during rotation.
 int r=225*(ra+rb)-338;
 if(r>0&&(int64_t)r*r>=202500LL*ra*rb)return 0;
 int i=canonical(x,y),j=canonical(z,w);
 A=rot(A,i);B=rot(B,j);
 a=rotated[i][a];b=rotated[j][b];
 I key=1+((I)A.x<<23)+((I)A.y<<18)+((I)B.x<<13)+((I)B.y<<8)+a*16+b;
 I slot=key*2654435769u>>(32-LOG);
 if(geomkeys[slot]==key)return roll4(geomval[slot],i-j);
 I hit=0;
 x=A.x;y=A.y;
 for(int k=0;k<4;k++){
  V p=rot(B,k);
  int d=x*p.x+y*p.y,e=y*p.x-x*p.y;
  if((d<0||e<0)&&ra+rb-2*(d>e?d:e)>=2)continue;
  int t=rotated[k][b];
  if((ra+rb==2*d && (a^3)!=t)||(ra+rb==2*e && (a^3)!=rotated[1][t])
    ||overlap(x,y,p.x,p.y,a,t,0)||overlap(x,y,p.x,p.y,a,t,1))hit|=1u<<k;
 }
 geomkeys[slot]=key;geomval[slot]=hit;
 return roll4(hit,i-j);
}
static int N;
typedef struct {V p[32];int d[32],axis[32];I layer[3][65];} Shape;
static inline int coord(V v,int k){return k==0?v.x:k==1?v.y:v.z;}
static inline int orient(V v){return v.x?(v.x<0):v.y?2+(v.y<0):4+(v.z<0);}
static int normplane[3][12];
// The incoming and outgoing unit directions specify a half cube.
// Its center and the next center differ by exactly the outgoing direction.
static int build(Shape *s,U q,int check){
 V in={1,0,0},out={0,-1,0},p={0};
 memset(s->layer,0,sizeof s->layer);
 for(int i=0;i<N;i++){
  int d=code(plus(in,neg(out)));
  I *x=&s->layer[0][32+p.x],*y=&s->layer[1][32+p.y],*z=&s->layer[2][32+p.z];
  if(check){
   I same=*x & *y & *z;
   if(same&&((same&(same-1))||(s->d[__builtin_ctz(same)]^3)!=d))return 0;
  }
  I bit=1u<<i;*x|=bit;*y|=bit;*z|=bit;
  s->p[i]=p;s->axis[i]=orient(out);s->d[i]=d;
  V next=(q&1)?cross(out,in):in;
  if(q&2)next=neg(next);
  p=plus(p,out);in=out;out=next;q>>=2;
 }
 return 1;
}
// Fix the prefix. Only pairs in the same axial slab can intersect.
static inline int blocked_span(const Shape *s,int i,int l0,int r0){
 int dir=s->axis[i],ax=dir/2;
 V base=s->p[i];int hit=0;
 I pre=((2u<<i)-1)^((1u<<l0)-1),post=((1ULL<<(r0+1))-1)^((2u<<i)-1);
 I outer=post,inner=pre;
 if(i-l0+1<r0-i)outer=pre,inner=post;
 while(outer){
  int j=__builtin_ctz(outer);outer&=outer-1;
  I m=s->layer[ax][32+coord(s->p[j],ax)]&inner;
  if(!m)continue;
  V b=plane(plus(s->p[j],neg(base)),ax);int db=normplane[ax][s->d[j]];
  while(m){
   int l=__builtin_ctz(m);m&=m-1;
   V a=plane(plus(s->p[l],neg(base)),ax);
   hit|=arcs(a,b,normplane[ax][s->d[l]],db);
   if((hit&9)==9)return 15;
  }
 }
 if((dir&1)^(inner==post))hit=((hit&1)<<3)|((hit&2)<<1)|((hit&4)>>1)|((hit&8)>>3);
 return hit;
}
static signed char way[16][4];
static void init(void){
 initgeom();
 for(int k=0;k<3;k++)for(int d=0;d<12;d++)normplane[k][d]=code(plane(normal[d],k));
 for(int m=0;m<16;m++)for(int j=3;j>=1;j--){
  int mask=(1<<j)-1;
  if(!(m&(mask<<(4-j))))way[m][4-j]=-j;
  if(!(m&mask))way[m][j]=j;
 }
}

static inline int blocked(const Shape *s,int i){return blocked_span(s,i,0,N-1);}
// If an internal chain cannot move, no external hinge changes that fact.
// A movable hinge cannot belong to a frozen interval: split at it.
static int frozen(Shape *s,U q,int l,int r){
 if(r-l<=2)return 0; // two links and three links always have a free outer joint
 U mask=((1ULL<<(2*(r-l)))-1)<<(2*l);
 if(!(q&mask))return 0;
 for(int t=0;t<r-l;t++){
  int i=(t&1)?r-1-t/2:l+t/2;
  int m=blocked_span(s,i,l,r);
  if((m&9)!=9)return frozen(s,q,l,i)||frozen(s,q,i+1,r);
 }
 return 1;
}
typedef struct {U state;I parent;int move;} Node;
static Node *list;
static I *slots,cap,used,found;
static inline I bucket(U x){
 x=(x^(x>>31))*0x9e3779b97f4a7c15ULL;
 return (I)(x^(x>>32))&(cap-1);
}
static void grow(void){
 cap=cap?cap*2:1024;
 list=realloc(list,(cap/2+1)*sizeof(Node));
 free(slots);slots=calloc(cap,sizeof(I));
 for(I i=1;i<=used;i++){
  I h=bucket(list[i].state);
  while(slots[h])h=(h+1)&(cap-1);
  slots[h]=i;
 }
}
#ifdef STATS
static long long calls;
#endif
// Search from the target. For a state with h nonzero hinges the
// priority is commands already used + h. It never decreases.
// Reset edges cost 0 in this metric; their recursion depth is <=31.
static int close_zero(U q,I parent,int move){
 if(used==cap/2)grow();
 I h=bucket(q);
 while(slots[h]){
  if(list[slots[h]].state==q)return 0;
  h=(h+1)&(cap-1);
 }
 I id=slots[h]=++used;
 list[id]=(Node){q,parent,move};
 if(!q){found=id;return 1;}
 Shape s;build(&s,q,0);
 for(int t=0;t<N-1;t++){
  // Small chains: split at the middle joint first, then alternate sides.
  // Long chains: release the outer joints first to limit collision pairs.
  int i=N<=10 ? (N-2)/2+((t&1)?(t+1)/2:-t/2) : ((t&1)?N-2-t/2:t/2);
  int sh=2*i,v=(q>>sh)&3;
  if(!v)continue;
  #ifdef STATS
  calls++;
  #endif
  int d=way[blocked(&s,i)][4-v];
  if(d&&close_zero(q^((U)v<<sh),id,i*8+3-d))return 1;
 }
 return 0;
}
// Other moves have excess cost 1 (nonzero to nonzero) or 2
// (change a zero hinge). Generate these only when that layer is due.
static int detours(I first,I end,int zero){
 for(I id=first;id<end;id++){
  U q=list[id].state;
  Shape s;build(&s,q,0);
  for(int i=0;i<N-1;i++){
   int sh=2*i,v=(q>>sh)&3;
   if((v==0)!=zero)continue;
   int m=blocked(&s,i);
   for(int a=1;a<=3;a++){
    int d=way[m][(a-v)&3];
    if(d&&close_zero(q^((U)(v^a)<<sh),id,i*8+3-d))return 1;
   }
  }
 }
 return 0;
}
static int solve(U q){
 Shape s;
 if(!build(&s,q,1))return 0;
 if(cap>65536){free(list);free(slots);slots=NULL;list=NULL;cap=0;}
 if(cap)memset(slots,0,cap*sizeof(I));
 used=0;
 if(close_zero(q,0,0))return 1;
 if(frozen(&s,q,0,N-1))return 0;
 I prev=1,cur=1;
 while(prev<=used){
  I next=used+1;
  if(detours(cur,next,0)||detours(prev,cur,1))return 1;
  prev=cur;cur=next;
 }
 return 0;
}
static void run(void){
 int t;if(scanf("%d",&t)!=1)return;
 init();
 for(int id=0;id<t;id++){
  char word[40]={0};
  if(scanf("%d",&N)!=1)return;
  if(N>1&&scanf("%31s",word)!=1)return;
  U q=0;
  for(int i=N-2;i>=0;i--)q=q*4+word[i]-'0';
  if(!solve(q))puts("IMPOSSIBLE");
  else{
   int depth=0;
   for(I j=found;list[j].parent;j=list[j].parent)depth++;
   printf("%d\n",depth);
   for(I j=found;list[j].parent;j=list[j].parent){
    int k=list[j].move/8,d=list[j].move%8-3;
    printf("%d%c%d\n",(k+1)/2+1,(k&1)?'L':'R',(k&1)?-d:d);
   }
  }
  #ifdef STATS
  fprintf(stderr,"%d %s %u\n",id,word,used);
  #endif
 }
 fflush(stdout);
}
#ifdef STANDALONE
int main(void){run();return 0;}
#else
__attribute__((constructor)) static void start_snake(void){run();}
#endif
