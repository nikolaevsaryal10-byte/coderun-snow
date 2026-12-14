// CodeRun Snow 7, v7. Linux x86-64-v3. Build with -DSTANDALONE for tests.
// Each selected vertex covers its incident edges. Queries ask for the
// length of the path minus the largest affordable number of covered edges.
// The general solver is derived from the supplied v2. Extra routines
// certify easy cases before allocating the general segment tree.
#define _GNU_SOURCE
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <limits.h>
#include <stdio.h>
#include <immintrin.h>
typedef int64_t I;
#define INF (INT64_C(1)<<60)
#define MAXN 200005
static uint32_t c[MAXN];
typedef struct { I cost; uint32_t p,k; } H;
typedef struct { I *f; H *h; int len,hn; } S;
typedef struct { I cost; uint32_t kd; int32_t d[3]; } Joint;
static inline int jd(const Joint *j,int t){return (j->kd>>(18+2*t))&3;}
static inline int jk(const Joint *j){return j->kd&262143;}
typedef struct { S s[4]; int lo,hi,left,right,ji,jn; } Node;
static uint32_t *bins; static uint32_t shift[2*MAXN];static Joint *ja;static uint32_t *pa;static size_t jp,jcap;
static Node nodes[2*MAXN]; static int nn;
static I *fa; static H *ha; static size_t fp,hp,fcap,hcap;
static inline I *allocf(int n){I *r=fa+fp;fp+=n;if(fp>fcap)abort();return r;}
static inline H *alloch(int n){H *r=ha+hp;hp+=n;if(hp>hcap)abort();return r;}
static inline I mn(I a,I b){return a<b?a:b;}
// Convex min-plus convolution on parity subsequences.
static inline void conv(I *out,const S *a,const S *b,int pa,int pb,int z,I extra){
 if(a->len<pa||b->len<pb)return;
 int i=pa,j=pb,k=pa+pb+2*z; const I *x=a->f,*y=b->f; I v=x[i]+y[j]+extra;
 if(v<out[k])out[k]=v;
 while(i+2<=a->len && j+2<=b->len){
  I dx=x[i+2]-x[i],dy=y[j+2]-y[j]; unsigned take=dx<=dy; v+=take?dx:dy;i+=2*take;j+=2*(1-take);k+=2;out[k]=mn(v,out[k]);
 }
 while(i+2<=a->len){i+=2;k+=2;v=x[i]+y[j]+extra;if(v<out[k])out[k]=v;}
 while(j+2<=b->len){j+=2;k+=2;v=x[i]+y[j]+extra;if(v<out[k])out[k]=v;}
}
static uint32_t diffs[4*(MAXN+8)];
static inline void convdiff(I *out,const S *a,const S *b,const uint32_t *da,const uint32_t *db,int pa,int pb,int z,I extra){
 if(a->len<pa||b->len<pb)return;
 int i=pa,j=pb,k=pa+pb+2*z;I v=a->f[i]+b->f[j]+extra;
 out[k]=mn(v,out[k]);int steps=(a->len-pa)/2+(b->len-pb)/2;
 for(int t=0;t<steps;t++){uint32_t dx=da[i],dy=db[j];unsigned take=dx<=dy;v+=take?dx:dy;i+=2*take;j+=2*(1-take);k+=2;out[k]=mn(v,out[k]);}
}
static void *arena(size_t n){
 void*p=mmap(0,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
 if(p==MAP_FAILED)abort();madvise(p,n,MADV_HUGEPAGE);return p;
}
static void hull(S *s){
 if(s->len<0)return;
 // A hull edge has integral doubled slope: matching exchanges change cardinality by at most two.
 H *h=ha+hp; int t=0; I *f=s->f;
 // The adjacent slopes in either parity are monotone. A supported
 // point needs only its two closest neighbors on either side.
 for(int k=0;k<=s->len;k++){
   I l=k?2*(f[k]-f[k-1]):0;
   if(k>=2 && l<f[k]-f[k-2])l=f[k]-f[k-2];
   I r=k<s->len?2*(f[k+1]-f[k]):INF;
   if(k+2<=s->len && r>f[k+2]-f[k])r=f[k+2]-f[k];
   if(l<r)h[t++]=(H){f[k],(uint32_t)l,(uint32_t)k};
 }
 s->h=alloch(t);s->hn=t;
}
static void joint(Node *v){
 int ix[4]={0};v->ji=jp;v->jn=0;
 while(1){uint32_t p=UINT32_MAX;for(int j=0;j<4;j++)if(ix[j]<v->s[j].hn && v->s[j].h[ix[j]].p<p)p=v->s[j].h[ix[j]].p;if(p==UINT32_MAX)break;
  if(jp>=jcap)abort();
  pa[jp]=p;Joint *d=ja+jp++;
  const H *h[4];for(int j=0;j<4;j++){S *s=v->s+j;if(!s->hn){h[j]=NULL;continue;}if(ix[j]<s->hn&&s->h[ix[j]].p==p)ix[j]++;h[j]=s->h+ix[j]-1;}
  d->cost=h[0]->cost;d->kd=h[0]->k;
  for(int j=1;j<4;j++){const H *a=h[j==3?1:0],*b=h[j];if(!b){d->kd|=3u<<(18+2*(j-1));d->d[j-1]=0;continue;}I dc=b->cost-a->cost;int dk=(int)a->k-(int)b->k;if(dc<INT32_MIN||dc>INT32_MAX||dk<0||dk>2)abort();d->d[j-1]=(int32_t)dc;d->kd|=(uint32_t)dk<<(18+2*(j-1));}
  v->jn++;
 }
 if(v->jn>=8){
   uint32_t last=pa[v->ji+v->jn-1];
   int sh=0;while((last>>sh)>=(uint32_t)v->jn)sh++;
   shift[v-nodes]=sh;
   int t=0;
   for(int i=0;i<v->jn;i++){
     while(t+1<v->jn && (pa[v->ji+t+1]>>sh)<=(unsigned)i)t++;
     bins[v->ji+i]=t;
   }
 }
}
static unsigned char required[4*MAXN];
static void mark(int l,int r,int a,int b,int id){
 if(l<=a&&b<=r){required[id]|=1;return;}
 required[id]|=2;int m=(a+b)/2;
 if(l<m)mark(l,r,a,m,id*2);
 if(r>m)mark(l,r,m,b,id*2+1);
}
static int build(int l,int r,int idx,int parent){
 int need=parent|(required[idx]&1);if(!need&&!required[idx])return 0;
 int id=++nn;Node *v=nodes+id;v->lo=l;v->hi=r;int m=r-l;
 if(m==1){
  I w=mn(c[l],c[l+1]);v->s[0].len=1;v->s[0].f=allocf(2);v->s[0].f[0]=0;v->s[0].f[1]=w;
  v->s[1].len=v->s[2].len=0;v->s[1].f=v->s[2].f=v->s[0].f;v->s[3].len=-1;
  if(!(required[idx]&1))return id;v->ji=jp;v->jn=2;pa[jp]=0;ja[jp++]=(Joint){.kd=3u<<22};pa[jp]=(uint32_t)(2*w);ja[jp++]=(Joint){.cost=w,.kd=1u|(1u<<18)|(1u<<20)|(3u<<22),.d={-(int32_t)w,-(int32_t)w,0}};return id;
 }
 int mid=(l+r)/2; v->left=build(l,mid,idx*2,need);v->right=build(mid,r,idx*2+1,need);if(!need)return id;Node *a=nodes+v->left,*b=nodes+v->right;hp=0;
 if(m==2){I x=c[l],y=c[l+1],z=c[r];I *f=allocf(8);v->s[0].len=2;v->s[0].f=f;f[0]=0;f[1]=mn(mn(x,y),z);f[2]=mn(y,x+z);v->s[1].len=v->s[2].len=1;v->s[1].f=f+3;v->s[2].f=f+5;f[3]=f[5]=f[7]=0;f[4]=mn(x,y);f[6]=mn(y,z);v->s[3].len=0;v->s[3].f=f+7;if(required[idx]&1){for(int s=0;s<4;s++)hull(v->s+s);joint(v);}return id;}
 const uint32_t *ds[2][4];
 if(m>=32){uint32_t *w=diffs;for(int e=0;e<2;e++){Node *u=e?b:a;for(int j=0;j<4;j++){S *t=u->s+j;ds[e][j]=w;for(int k=0;k+2<=t->len;k++)w[k]=t->f[k+2]-t->f[k];if(t->len>=1)w[t->len-1]=UINT32_MAX;if(t->len>=0)w[t->len]=UINT32_MAX;w+=t->len+1;}}}
 for(int s=0;s<4;s++){int x=s>>1,y=s&1;S *d=v->s+s;d->len=m-x-y;d->f=allocf(d->len+1);for(int k=0;k<=d->len;k++)d->f[k]=INF;
  for(int z=0;z<2;z++){const S *u=a->s+2*x+z,*w=b->s+2*z+y;if(u->len<0||w->len<0)continue;
   for(int p=0;p<2;p++)for(int q=0;q<2;q++){if(m>=32)convdiff(d->f,u,w,ds[0][2*x+z],ds[1][2*z+y],p,q,z,z?(I)c[mid]:0);else conv(d->f,u,w,p,q,z,z?(I)c[mid]:0);}
  }
  if(required[idx]&1)hull(d);
 }
 if(required[idx]&1)joint(v);return id;
}
// For equal penalized value favor maximum coverage. Pack score and coverage separately to avoid overflow.
typedef struct {I v; int k;} V;
typedef struct {const Node *a[40];int n;} Range;
static void collect(Range *q,int id,int l,int r){const Node *v=nodes+id;if(l<=v->lo&&v->hi<=r){q->a[q->n++]=v;return;}int mid=(v->lo+v->hi)/2;if(l<mid)collect(q,v->left,l,r);if(r>mid)collect(q,v->right,l,r);}
typedef struct {const Joint *h; const uint32_t *p; uint32_t start,n,sh,last;int edge;} Cache;
static inline const Joint *cached(Cache *s,uint32_t p){
 const uint32_t *ps=s->p;unsigned n=s->n,k=s->last;
 if(ps[k]<=p&&(k+1==n||ps[k+1]>p))return s->h+k;
 unsigned l=0,r=n-1;
 if(n>=8){
   unsigned t=p>>s->sh;
   if(t>=n)l=r;
   else{
     r=bins[s->start+t];
     l=t?bins[s->start+t-1]:0;
   }
 }
 while(l<r){unsigned m=(l+r+1)>>1;if(ps[m]<=p)l=m;else r=m-1;}
 s->last=l;return s->h+l;
}
static inline I rel(const Joint *j,int t,uint32_t p){return (2*(I)j->d[t]+(I)p*jd(j,t))*256+jd(j,t);}
static inline V evaluate(const Range *q,Cache *s,uint32_t p){
 const Joint *j=cached(s,p); I base=2*j->cost-(I)p*jk(j); int bk=jk(j);
 I d0=0,d1=rel(j,0,p);
 for(int i=1;i<q->n;i++){
  j=cached(s+i,p);base+=2*j->cost-(I)p*jk(j);bk+=jk(j);
  I cross=d1+(2*(I)s[i].edge-2*(I)p)*256-2;
  I t0=mn(d0,cross+rel(j,1,p));
  if(i==q->n-1){I v=(t0+128)>>8;return (V){base+v,bk+(int)(v*256-t0)};}
  d1=(jd(j,2)==3?d0:mn(d0,cross+rel(j,2,p)))+rel(j,0,p);d0=t0;
 }
 return (V){base,bk};
}
// Matchings differ by alternating paths/cycles. Any opposite-parity
// optimum differs by an odd path whose exchange alone changes k by exactly 1.
static inline void both(const S *s,int k,uint32_t p,I *u){
 if(s->len<0){u[0]=u[1]=INF;return;}
 const I *f=s->f;I v=2*f[k]-(I)p*k;u[k&1]=v;I w=INF;
 if(k>0)w=2*f[k-1]-(I)p*(k-1);
 if(k<s->len)w=mn(w,2*f[k+1]-(I)p*(k+1));
 u[(k&1)^1]=w;
}
static inline I parity_eval(const Range *q,Cache *cc,uint32_t p,int parity){
 const Node *a=q->a[0];const Joint *j=cached(cc,p);int k=jk(j);I d[2][2];both(a->s,k,p,d[0]);both(a->s+1,k-jd(j,0),p,d[1]);
 for(int i=1;i<q->n;i++){
  a=q->a[i];j=cached(cc+i,p);k=jk(j);I e[2][2]={{INF,INF},{INF,INF}},w=2*(I)c[a->lo]-2*(I)p;
  int ks[4]={k,k-jd(j,0),k-jd(j,1),k-jd(j,0)-jd(j,2)};
  for(int x=0;x<2;x++)for(int y=0;y<2;y++){
   if(i==q->n-1&&y)continue;
   I u[2];both(a->s+2*x+y,ks[2*x+y],p,u);
   for(int t=0;t<2;t++)for(int z=0;z<2;z++)e[y][t^z]=mn(e[y][t^z],d[x][z]+u[t]+(x?w:0));
  }
  memcpy(d,e,sizeof(d));
 }
 return d[0][parity];
}
static inline I cost(V a,uint32_t p){return (a.v+(I)p*a.k)/2;}
static int answer(int l,int r,I x){
 int m=r-l;if(!m)return 0;Range q={.n=0};collect(&q,1,l,r);
 if(q.n==1){const S *s=q.a[0]->s;int lo=0,hi=m+1;while(lo+1<hi){int k=(lo+hi)>>1;if(s->f[k]<=x)lo=k;else hi=k;}return m-lo;}
 Cache cc[40];for(int i=0;i<q.n;i++){const Node *z=q.a[i];cc[i]=(Cache){ja+z->ji,pa+z->ji,z->ji,z->jn,shift[z-nodes],z->jn-1,c[z->lo]};}
 uint32_t low=0,high=2000000000U;V a={0,0},b=evaluate(&q,cc,high);I ca=0,cb=cost(b,high);if(cb<=x)return 0;
 // Secant on the cost/coverage hull, with a binary fallback for bounded worst case.
 int iter=0;
 const Node *root=q.a[0];
 for(int i=1;i<q.n;i++)if(q.a[i]->jn>root->jn)root=q.a[i];
 I need=(I)((__int128)x*(root->hi-root->lo)/m);
 unsigned al=0,ar=root->jn;
 while(al+1<ar){unsigned u=(al+ar)>>1;if(ja[root->ji+u].cost<=need)al=u;else ar=u;}
 uint32_t estimate=pa[root->ji+al];
 while(low+1<high){
  uint32_t p; if(!iter && estimate>0 && estimate<high){p=estimate;iter++;}else if(iter>=24){++iter;p=low+(high-low)/2;}else if(iter++<5 && b.k-a.k>12){double t=(double)(x-ca)/(double)(cb-ca); if(t<0.000001)t=0.000001;if(t>0.999999)t=0.999999;I sec=low+(I)((high-low)*t);if(sec<=low)sec=low+1;if(sec>=high)sec=high-1;p=(uint32_t)sec;}else {I sec=2*(cb-ca)/(b.k-a.k);if(sec<=low)sec=low+1;if(sec>=high)sec=high-1;p=(uint32_t)sec;}
  V v=evaluate(&q,cc,p);I cv=cost(v,p);
  if(cv==x)return m-v.k;
  if(cv>x && v.v==2*ca-(I)p*a.k){high=p;b=v;break;}
  if(cv<=x){low=p;a=v;ca=cv;}else{high=p;b=v;cb=cv;}
 }
 // Interpolate on the supporting line. The matching exchange lemma guarantees
 // that only the opposite parity can be missing inside a hull edge.
 I rem=2*x-b.v;int k=(int)(rem/high);if(k>b.k)k=b.k;if(k<a.k)k=a.k;
 if(k>a.k&&k<b.k&&((k^b.k)&1)){
  I odd=parity_eval(&q,cc,high,k&1);if(odd+(I)high*k>2*x)--k;
 }
 return m-k;
}
// Fixed price p per covered edge, doubled sand costs. The difference
// between ending selected and unselected stays bounded. Low bits
// encode the coverage tie break; only differences need this scaling.
static V scan_price(int l,int r,I p){
 const I radix=1LL<<20;
 I diff=2*(I)c[l]*radix, val=0, step=p*radix+1;
 int k=0;
 for(int i=l+1;i<=r;i++){
   I change=mn(0,diff-step);
   I dv=(change+radix/2)>>20;
   val+=dv;k+=(int)(dv*radix-change);
   diff=2*(I)c[i]*radix-step+mn(0,diff)-change;
 }
 I change=mn(0,diff);
 I dv=(change+radix/2)>>20;
 return (V){val+dv,k+(int)(dv*radix-change)};
}
static I scan_parity(int l,int r,I p,int parity){
 I a=0,b=INF,d=2*(I)c[l],e=INF;
 for(int i=l+1;i<=r;i++){
   I na=mn(a,e-p),nb=mn(b,d-p);
   I nd=mn(b,e)+2*(I)c[i]-p,ne=mn(a,d)+2*(I)c[i]-p;
   a=na;b=nb;d=nd;e=ne;
 }
 return parity?mn(b,e):mn(a,d);
}
static int scan_answer(int l,int r,I x){
 int m=r-l;uint32_t low=0,high=2000000000U;
 V a={0,0},b=scan_price(l,r,high);I ca=0,cb=cost(b,high);
 if(cb<=x)return 0;
 for(int i=0;low+1<high;i++){
   uint32_t p=i<20?2*(cb-ca)/(b.k-a.k):low+(high-low)/2;
   if(p<=low)p=low+1;if(p>=high)p=high-1;
   V v=scan_price(l,r,p);I cv=cost(v,p);
   if(cv==x)return m-v.k;
   if(cv>x && v.v==2*ca-(I)p*a.k){high=p;b=v;break;}
   if(cv<=x){low=p;a=v;ca=cv;}else{high=p;b=v;cb=cv;}
 }
 int k=(2*x-b.v)/high;if(k>b.k)k=b.k;if(k<a.k)k=a.k;
 if(k>a.k&&k<b.k&&((k^b.k)&1)&&scan_parity(l,r,high,k&1)+high*(I)k>2*x)--k;
 return m-k;
}

// Minimum cost of a full cover. For a path starting at l the
// forward differences satisfy d[i]=max(0,c[i]-d[i-1]) for MWIS.
// Equivalently a maximum edge packing uses min(residual,c[i+1]).
// Once the residual matches the global scan, the suffix is shared.
static I pref[MAXN],alt[MAXN+2],pack[MAXN];
static int up[MAXN],down[MAXN],hasrun;
static uint32_t rem[MAXN];
static void prepare(int n){
 for(int i=0;i<n;i++){
   pref[i+1]=pref[i]+c[i];
   I f=i?(rem[i-1]<c[i]?rem[i-1]:c[i]):0;
   rem[i]=c[i]-f;pack[i]=i?pack[i-1]+f:0;
   }
 int inc=0,dec=0;
 for(int i=1;i<n;i++){
   inc=c[i]>=c[i-1]?inc+1:0;dec=c[i]<=c[i-1]?dec+1:0;
   if(inc>=24||dec>=24){hasrun=1;break;}
 }
 if(hasrun)for(int i=0;i<n;i++){
   alt[i+2]=alt[i]+c[i];
   if(i){up[i]=c[i]>=c[i-1]?up[i-1]:i;down[i]=c[i]<=c[i-1]?down[i-1]:i;}
 }
}
static inline I fullcost(int l,int r){
 uint32_t d=c[l];I v=0;
 for(int i=l;i<r;i++){
   if(d==rem[i])return v+pack[r]-pack[i];
   if(i-l==32)return -1;
   uint32_t t=d<c[i+1]?d:c[i+1];v+=t;d=c[i+1]-t;
 }
 return v;
}
// In a nondecreasing interval the cheapest way to cover k edges
// selects every other vertex ending at l+k-1. Mirror for decreasing.
static int monotone(int l,int r,I x,int rev){
 int a=0,b=r-l+1;
 while(a+1<b){
  int k=(a+b)/2;
  I price=rev?alt[r+2-(k%2==0)]-alt[r-k+1]:alt[l+k+1]-alt[l+1-(k&1)];
  if(price<=x)a=k;else b=k;
 }
 return r-l-a;
}
static int short_dp(int l,int r,I x){
 I f[2][2][165];
 f[0][0][0]=0;f[0][1][0]=c[l];
 for(int j=1;j<=r-l;j++){
  I (*a)[165]=f[(j-1)&1],(*b)[165]=f[j&1];
  b[0][0]=a[0][0];b[1][0]=INF;
  for(int k=1;k<=j;k++){
    b[0][k]=k==j?a[1][k-1]:mn(a[0][k],a[1][k-1]);
    b[1][k]=mn(a[0][k-1],a[1][k-1])+c[l+j];
  }
 }
 I (*a)[165]=f[(r-l)&1];int m=r-l;
 while(mn(a[0][m],a[1][m])>x)--m;
 return r-l-m;
}
static int quick(int l,int r,I x){
 if(l==r)return 0;
 I sum=pref[r+1]-pref[l];
 if(x>=sum/2)return 0;
 if(hasrun&&(up[r]<=l||down[r]<=l))return monotone(l,r,x,down[r]<=l);
 if(r-l<=100)return short_dp(l,r,x);
 if(x>=sum/16){
   I v=fullcost(l,r);
   if(v>=0&&v<=x)return 0;
 }
 return -1;
}

typedef struct {I x;uint64_t key;int l,r,id;} Query;
// A dominated internal vertex can always be replaced by its two neighbours.
// The remaining independent paths contribute sorted convex hull steps.
// Prices and marginal costs are doubled to avoid fractions.
#define CLIM 160
typedef struct {I f[CLIM+1];int k[CLIM+2],h;unsigned p[CLIM+2];} Curve;
static int curve(Curve *v,int l,int r,int lf,int rf){
 I d[2][2][CLIM+1];int m=r-l;
 d[0][0][0]=0;d[0][1][0]=lf?c[l]:INF;
 for(int j=1;j<=m;j++){
  I (*a)[CLIM+1]=d[(j-1)&1],(*b)[CLIM+1]=d[j&1];
  b[0][0]=0;b[1][0]=INF;
  I w=(j<m||rf)?c[l+j]:INF;
  a[0][j]=INF;
  for(int k=1;k<=j;k++){
   b[0][k]=mn(a[0][k],a[1][k-1]);
   b[1][k]=mn(a[0][k-1],a[1][k-1])+w;
  }
 }
 I (*a)[CLIM+1]=d[m&1],z=INF,*f=v->f;
 for(int j=m;j>=0;j--)f[j]=z=mn(z,mn(a[0][j],a[1][j]));
 int h=0,*s=v->k;s[0]=0;
 // The parity-convex profile has hull steps of length one or two.
 for(int j=0;j<m;){
  I one=2*(f[j+1]-f[j]),two=j+2<=m?f[j+2]-f[j]:INF;
  v->p[h]=mn(one,two);j+=1+(two<one);s[++h]=j;
 }
 v->p[h]=UINT_MAX;v->h=h;return 1;
}
typedef struct {unsigned p,id:30,len:2;unsigned back,next;} Step;
typedef struct {I sum;unsigned count,len;} Row;
typedef struct {unsigned back,next;} Pair7;
static inline Pair7 combine7(Pair7 a,Pair7 b){
 return (Pair7){a.back>b.back?a.back:b.back,a.next<b.next?a.next:b.next};
}
typedef struct {int a,b,id,link;unsigned lo,hi;} Pending;

static inline int close7(Curve *v,int j,I lo,I hi){
 int k=v->k[j];I *f=v->f;
 return (k&&2*(f[k]-f[k-1])>=lo)||(j<v->h&&2*(f[k+1]-f[k])<=hi);
}
static inline Pair7 group7(const Pair7 *p){
 unsigned hi=0,lo=UINT_MAX;
 for(int i=0;i<16;i++){
  if(p[i].back>hi)hi=p[i].back;
  if(p[i].next<lo)lo=p[i].next;
 }
 return (Pair7){hi,lo};
}
// Fixed-price DP from a forbidden cut toward a free endpoint.
// The low ten bits break ties by preferring larger coverage.
static inline I endscore(int cut,int end,int dir,I p){
 I a=0,b=INF,s=p*1024+1;
 for(int j=cut+dir;j!=end+dir;j+=dir){
  I next=mn(a,b)+2048*(I)c[j]-s;
  a=mn(a,b-s);b=next;
 }
 return mn(a,b);
}
static inline I endgap(int cut,int end,int dir,I p){
 I a=0,b=INF,d=INF,e=INF;
 for(int j=cut+dir;j!=end+dir;j+=dir){
  I w=2*(I)c[j]-p;
  I na=mn(a,e-p),nb=mn(b,d-p);
  I nd=mn(b,e)+w,ne=mn(a,d)+w;
  a=na;b=nb;d=nd;e=ne;
 }
 I h=mn(a,d)-mn(b,e);return h<0?-h:h;
}
static int islands(Query *qs,int q,int *ans,int n){
 static int cuts[MAXN],before[MAXN],off[MAXN],head7[MAXN];
 static Step e[MAXN],tmp[MAXN];
 static unsigned hist[65536];static uint64_t ix[MAXN+1],iy[MAXN+1];
 static Pair7 tr[MAXN+256],mid[MAXN/16+32],top[MAXN/256+4];static Pending pend[30005];
 int m=0;I work=0;
 for(int i=1;i<n;i++){
  before[i]=m;
  if(i+1<n&&c[i]>=c[i-1]+c[i+1]){
   if(m){int z=i-cuts[m-1];if(z>CLIM)return 0;work+=z*z;}
   cuts[m++]=i;
  }
 }
 if(m<2)return 0;
 int first=before[qs[0].l+1],last=before[qs[0].r]-1,same=first<last;
 for(int i=0;i<q;i++){
  int l=qs[i].l,r=qs[i].r,a=before[l+1],b=before[r]-1;
  if(a!=first||b!=last)same=0;
  int u=a>b?r-l:cuts[a]-l,v=a>b?0:r-cuts[b];
  if(u>CLIM||v>CLIM)return 0;
  work+=u*u+v*v;
 }
 if(work>65000000)return 0;
 int t=0;Curve x,y;int xl=-1,yr=-1;
 for(int i=0;i<m-1;i++){
  off[i]=t;if(!curve(&x,cuts[i],cuts[i+1],0,0))return 0;
  tr[i]=(Pair7){0,2*x.f[1]};
  for(int j=0;j<x.h;j++){
   int k=x.k[j+1];
   e[t++]=(Step){x.p[j],i,k-x.k[j],2*(x.f[k]-x.f[k-1]),j+1<x.h?2*(x.f[k+1]-x.f[k]):UINT_MAX};
  }
 }
 off[m-1]=t;
 for(int j=m-1;j<((m+255)&~255);j++)tr[j]=(Pair7){0,UINT_MAX};
 for(int j=0;j<((m+255)&~255);j+=16)mid[j/16]=group7(tr+j);
 for(int j=0;j<m;j+=256)top[j/256]=group7(mid+j/16);
 for(int b=0;b<=16;b+=16){
  Step *src=b?tmp:e,*dst=b?e:tmp;
  memset(hist,0,sizeof hist);
  for(int i=0;i<t;i++)hist[(src[i].p>>b)&65535]++;
  unsigned z=0;
  for(int i=0;i<65536;i++){unsigned a=hist[i];hist[i]=z;z+=a;}
  for(int i=0;i<t;i++)dst[hist[(src[i].p>>b)&65535]++]=src[i];
 }
 // Wavelet matrix over price ranks. Scan the final small bucket directly.
 int levels=0;int block=same?2:8;while((block<<levels)<t)levels++;
 int sparse=0;
 for(int i=0;i<q;i++)sparse+=qs[i].r-qs[i].l<n/32;
 int narrow=sparse>q/5&&!same;
 // Merge the two boundary curves. Each entry describes the state
 // before its next step, including both one-edge corrections.
 typedef struct {I cost;unsigned p,k,back,next;} Fringe;
 typedef struct {I rem;int L,R,base,k,j;} State;
 static State st[30005];
 Fringe *fr=NULL;
 if(narrow){
 size_t cap=0;
 for(int i=0;i<q;i++){
  Query u=qs[i];int a=before[u.l+1],b=before[u.r]-1;
  if(a<=b)cap+=1+cuts[a]-u.l+u.r-cuts[b];
 }
 fr=malloc(cap*sizeof(Fringe));int used7=0;
 for(int i=0;i<q;i++){
  Query u=qs[i];int a=before[u.l+1],b=before[u.r]-1;
  if(a>b){xl=-1;ans[u.id]=short_dp(u.l,u.r,u.x);st[i]=(State){.L=-1,.R=-1};continue;}
  st[i]=(State){u.x,off[a],off[b],0,0,used7};
  if(xl==u.l&&yr==u.r){st[i].j=st[i-1].j;continue;}
  if(!curve(&x,u.l,cuts[a],1,0)||!curve(&y,cuts[b],u.r,0,1)){free(fr);return 0;}
  xl=u.l;yr=u.r;
  int s=0,g=0;Pair7 z1={0,2*x.f[1]},z2={0,2*y.f[1]};
  for(;;){
   int l=x.k[s],r=y.k[g];Pair7 z=combine7(z1,z2);
   unsigned p=mn(x.p[s],y.p[g]);
   fr[used7++]=(Fringe){x.f[l]+y.f[r],p,l+r,z.back,z.next};
   if(p==UINT_MAX)break;
   if(p==x.p[s]){
    l=x.k[++s];z1=(Pair7){2*(x.f[l]-x.f[l-1]),s==x.h?UINT_MAX:2*(x.f[l+1]-x.f[l])};
   }else{
    r=y.k[++g];z2=(Pair7){2*(y.f[r]-y.f[r-1]),g==y.h?UINT_MAX:2*(y.f[r+1]-y.f[r])};
   }
  }
 }
 }else{
 for(int i=0;i<q;i++){
  Query u=qs[i];int a=before[u.l+1],b=before[u.r]-1;
  if(a>b){ans[u.id]=short_dp(u.l,u.r,u.x);st[i]=(State){.L=-1,.R=-1};continue;}
  st[i]=(State){u.x,off[a],off[b],0,0};
 }
 }
 Row *w=malloc((size_t)(t+1)*sizeof(Row));
 uint64_t *src=ix,*dst=iy;
 if(same){
  Row z={0};w[0]=z;
  for(int i=0;i<t;i++){
   if(e[i].id>=(unsigned)first&&e[i].id<(unsigned)last){
    z.count++;z.len+=e[i].len;z.sum+=(I)e[i].p*e[i].len/2;
   }
   w[i+1]=z;
  }
 }else{
  for(int i=0;i<t;i++)src[off[e[i].id]++]=((uint64_t)((I)e[i].p*e[i].len/2)<<32)|(e[i].len<<20)|i;
 }
 for(int h=levels-1;h>=0;h--){
  unsigned bit=block<<h;
  if(!same){
   Row z={0};w[0]=z;
   int left=0,right=1+(t/(2*bit))*bit+mn(t%(2*bit),bit);
   for(int i=0;i<t;i++){
    uint64_t j=src[i];unsigned take=(j&bit)==0;
    dst[left]=j;dst[right]=j;left+=take;right+=1-take;
    z.count=left;z.len+=take*(unsigned)(j>>20&3);z.sum+=(j>>32)&(0u-take);
    w[i+1]=z;
   }
   memmove(dst+left,dst+left+1,(t-left)*8);
   uint64_t *swap=src;src=dst;dst=swap;
  }
  unsigned zeros=w[t].count;
  if(narrow){
  for(int i=0;i<q;i++){
   if(!same&&i+12<q&&st[i+12].L>=0){
    __builtin_prefetch(w+st[i+12].L);
    __builtin_prefetch(w+st[i+12].R);
    __builtin_prefetch(fr+st[i+12].j);
   }
   State v=st[i];if(v.L>=v.R)continue;
   int split=v.base+bit;unsigned p=split<t?e[split].p:UINT_MAX;
   Row l=w[same?v.base:v.L],r=w[same?(split<t?split:t):v.R];
   int j=v.j;
   if(fr[j].p<p){do{j++;}while(fr[j].p<p);}
   I cost=r.sum-l.sum;
   if(cost+fr[j].cost<=v.rem){
    v.rem-=cost;v.j=j;v.k+=r.len-l.len;v.base=split;
    if(same)v.L+=r.count-l.count;
    else{v.L+=zeros-l.count;v.R+=zeros-r.count;}
   }else if(same)v.R=v.L+r.count-l.count;else{v.L=l.count;v.R=r.count;}
   st[i]=v;
  }
  }else
  for(int i=0;i<q;i++){
   if(!same&&i+12<q&&st[i+12].L>=0){
    __builtin_prefetch(w+st[i+12].L);
    __builtin_prefetch(w+st[i+12].R);

   }
   State v=st[i];if(v.L>=v.R)continue;
   int split=v.base+bit;
   Row l=w[same?v.base:v.L],r=w[same?(split<t?split:t):v.R];
   I cost=r.sum-l.sum;
   if(cost<=v.rem){
    v.rem-=cost;v.k+=r.len-l.len;v.base=split;
    if(same)v.L+=r.count-l.count;
    else{v.L+=zeros-l.count;v.R+=zeros-r.count;}
   }else if(same)v.R=v.L+r.count-l.count;else{v.L=l.count;v.R=r.count;}
   st[i]=v;
  }
 }
 memset(head7,-1,(t+1)*sizeof(int));int np=0;
 if(narrow){
 for(int i=0;i<q;i++){
  State v=st[i];if(v.L<0)continue;
  Query u=qs[i];int a=before[u.l+1],b=before[u.r]-1;
  int L=v.L,R=v.R,k=v.k,base=v.base,j=base;unsigned p;
  Fringe *f=fr+v.j;I rem=v.rem-f->cost;
  for(;;){
   if(L<R)while(e[j].id<(unsigned)a||e[j].id>=(unsigned)b)j++;
   unsigned z=L<R?e[j].p:UINT_MAX;
   p=mn(z,f->p);
   if(p==UINT_MAX)break;
   int len=p==f->p?f[1].k-f->k:e[j].len;
   I cost=(I)p*len/2;if(cost>rem)break;
   rem-=cost;
   if(p==f->p)f++;else{k+=len;L++;j++;}
  }
  ans[u.id]=u.r-u.l-k-f->k;
  if(p==UINT_MAX||2*rem<p)continue;
  I lo=2*(I)p-2*rem,hi=2*rem;
  if(f->back>=lo||f->next<=hi){ans[u.id]--;continue;}
  if(a==b)continue;
  int l=base,r=t;
  if(l>t||(l&&e[l-1].p>p))l=0;
  if(l+16<t&&e[l+16].p>p)r=l+16;
  while(l<r){int d=(l+r)/2;if(e[d].p<=p)l=d+1;else r=d;}
  pend[np]=(Pending){a,b,u.id,head7[l],lo,hi};head7[l]=np++;
 }
 free(fr);
 }else{
 I scans=0;
 for(int i=0;i<q;i++){
  State v=st[i];if(v.L<0)continue;
  Query u=qs[i];int a=before[u.l+1],b=before[u.r]-1;
  int L=v.L,R=v.R,k=v.k,base=mn(v.base,t),j=base;
  if(!same&&b-a>m/32&&cuts[a]-u.l+u.r-cuts[b]>=5){
   // Guess a supporting price from the complete-component prefix.
   // Accept only if both fringes together still minimize the objective
   // at the actual first unaffordable step.
   unsigned guess=base<t?e[base].p:2000000000U;
   I z=endscore(cuts[a],u.l,-1,guess)+endscore(cuts[b],u.r,1,guess);
   int cnt=(int)(-z&1023);
   I pay=(((z+cnt)>>10)+(I)cnt*guess)/2;
   I left=v.rem-pay;
   int tpos=base,covered=k;
   unsigned price=0;
   if(left<0){
    while(left<0&&covered){
     do{--tpos;}while(e[tpos].id<(unsigned)a||e[tpos].id>=(unsigned)b);
     price=e[tpos].p;covered-=e[tpos].len;left+=(I)price*e[tpos].len/2;
    }
    scans+=base-tpos;
   }else{
    int todo=R-L;
    while(todo--){
     while(e[tpos].id<(unsigned)a||e[tpos].id>=(unsigned)b)tpos++;
     I cost=(I)e[tpos].p*e[tpos].len/2;
     if(cost>left){price=e[tpos].p;break;}
     left-=cost;covered+=e[tpos++].len;
    }
   }
   if(price&&left>=0&&(price==guess||
      endscore(cuts[a],u.l,-1,price)+endscore(cuts[b],u.r,1,price)==
      (2*pay-(I)price*cnt)*1024-cnt)){
    ans[u.id]=u.r-u.l-covered-cnt;
    if(2*left<price)continue;
    I slack=2*left-price;
    if(endgap(cuts[a],u.l,-1,price)<=slack||endgap(cuts[b],u.r,1,price)<=slack){
     ans[u.id]--;continue;
    }
    int at=tpos+1;
    if(at<t&&e[at].p==price){
     int r=t;while(at<r){int d=(at+r)/2;if(e[d].p<=price)at=d+1;else r=d;}
    }
    pend[np]=(Pending){a,b,u.id,head7[at],price-slack,price+slack};head7[at]=np++;
    continue;
   }
  }
  if(xl!=u.l){curve(&x,u.l,cuts[a],1,0);xl=u.l;}
  if(yr!=u.r){curve(&y,cuts[b],u.r,0,1);yr=u.r;}
  unsigned p=base<t?e[base].p:UINT_MAX;
  int s=0,g=0;
  while(x.p[s]<p)s++;
  while(y.p[g]<p)g++;
  I rem=v.rem-x.f[x.k[s]]-y.f[y.k[g]];
  if(rem<0){
   // Remove the most expensive step until the prefix is affordable.
   int prev=base;
   do{
    if(k&&prev==j){
     do{prev--;}while(e[prev].id<(unsigned)a||e[prev].id>=(unsigned)b);
    }
    unsigned z=k?e[prev].p:0;
    unsigned px=s?x.p[s-1]:0,py=g?y.p[g-1]:0;
    if(z>=px&&z>=py){
     p=z;j=prev;k-=e[j].len;rem+=(I)p*e[j].len/2;
    }else if(px>=py){
     p=px;rem+=x.f[x.k[s]]-x.f[x.k[s-1]];s--;
    }else{
     p=py;rem+=y.f[y.k[g]]-y.f[y.k[g-1]];g--;
    }
   }while(rem<0);
   scans+=base-prev;
   if(scans>60000000){free(w);return 0;}
  }else{
   for(;;){
    if(L<R)while(e[j].id<(unsigned)a||e[j].id>=(unsigned)b)j++;
    unsigned z=L<R?e[j].p:UINT_MAX;
    p=mn(z,mn(x.p[s],y.p[g]));
    if(p==UINT_MAX)break;
    int len=p==x.p[s]?x.k[s+1]-x.k[s]:p==y.p[g]?y.k[g+1]-y.k[g]:e[j].len;
    I cost=(I)p*len/2;if(cost>rem)break;
    rem-=cost;
    if(p==x.p[s])s++;
    else if(p==y.p[g])g++;
    else{k+=len;L++;j++;}
   }
  }
  ans[u.id]=u.r-u.l-k-x.k[s]-y.k[g];
  if(p==UINT_MAX||2*rem<p)continue;
  I lo=2*(I)p-2*rem,hi=2*rem;
  if(close7(&x,s,lo,hi)||close7(&y,g,lo,hi)){ans[u.id]--;continue;}
  if(a==b)continue;
  int l=0,r=t;
  if(j<t&&e[j].p==p&&(j+1==t||e[j+1].p>p))l=j+1;
  else{while(l<r){int d=(l+r)/2;if(e[d].p<=p)l=d+1;else r=d;}}
  pend[np]=(Pending){a,b,u.id,head7[l],lo,hi};head7[l]=np++;
 }
 }
 free(w);
 // One missing edge inside a two-edge step: check both adjacent
 // cardinalities in every component at the common supporting slope.
 // Two levels of summaries. Only rescan a group when an extremum expires.
 for(int i=0;i<=t&&np;i++){
  for(int j=head7[i];j!=-1;j=pend[j].link){
   Pending u=pend[j];int a=u.a,b=u.b;Pair7 z={0,UINT_MAX};
   while(a<b&&(a&15))z=combine7(z,tr[a++]);
   while(a<b&&(b&15))z=combine7(z,tr[--b]);
   a>>=4;b>>=4;
   while(a<b&&(a&15))z=combine7(z,mid[a++]);
   while(a<b&&(b&15))z=combine7(z,mid[--b]);
   for(a>>=4,b>>=4;a<b;a++){
    z=combine7(z,top[a]);if(z.back>=u.lo||z.next<=u.hi)break;
   }
   ans[u.id]-=(z.back>=u.lo||z.next<=u.hi);np--;
  }
  if(i==t)break;
  int j=e[i].id;Pair7 old=tr[j],v={e[i].back,e[i].next};tr[j]=v;
  Pair7 prev=mid[j>>4],z=combine7(prev,v);
  if((prev.back==old.back&&v.back<old.back)||(prev.next==old.next&&v.next>old.next))z=group7(tr+(j&~15));
  if(z.back==prev.back&&z.next==prev.next)continue;
  j>>=4;mid[j]=z;
  Pair7 last=top[j>>4];
  top[j>>4]=(last.back==prev.back||last.next==prev.next)?group7(mid+(j&~15)):combine7(last,z);
 }
 return 1;
}

// At cutoff T, an isolated interior vertex covers two private edges
// among cheap vertices. If their total price is at least x, dropping
// e expensive purchases leaves more than e*T worth of unused isolates.
// Taking e of them restores at least as many edges at lower cost.
#define LIM 80
typedef struct {I sum;int a,b,cnt;} Price;
static Price *tr;
static unsigned char pairRole[MAXN];
static int rt[MAXN],cntbad[MAXN],ex[MAXN],used;
static I cert[MAXN];
static int insert_price(int old,unsigned w,unsigned bit){
 int u=++used;tr[u]=tr[old];tr[u].sum+=w;tr[u].cnt++;
 if(bit){
   if(w&bit)tr[u].b=insert_price(tr[u].b,w,bit>>1);
   else tr[u].a=insert_price(tr[u].a,w,bit>>1);
 }
 return u;
}
// The accepted prefix consists of O(log T) subtrees. Read its
// largest entries by a downward traversal instead of restarting.
typedef struct {int a,b;} Pair;
typedef struct {Pair p[64];int n,repeat;I val;} Cursor;
static inline void save(Cursor *s,int a,int b){
 if(tr[b].cnt>tr[a].cnt)s->p[s->n++]=(Pair){a,b};
}
static inline I drop(Cursor*s){
 if(s->repeat){s->repeat--;return s->val;}
 Pair p=s->p[--s->n];int a=p.a,b=p.b;
 while(tr[b].cnt-tr[a].cnt>1 && (tr[b].a||tr[b].b)){
   int l=tr[a].a,r=tr[b].a,i=tr[a].b,j=tr[b].b;
   if(tr[j].cnt>tr[i].cnt){save(s,l,r);a=i;b=j;}else{a=l;b=r;}
 }
 int cnt=tr[b].cnt-tr[a].cnt;
 s->repeat=cnt-1;s->val=(tr[b].sum-tr[a].sum)/cnt;return s->val;
}
// For each attainable exceptional coverage, try the cheapest isolates.
// Dropping one isolate loses two edges, so at most LIM drops matter.
static __attribute__((noinline)) int cheap_answer(int l,int r,I x,unsigned T,unsigned bit){
 int a=cntbad[l+1],b=cntbad[r],e=b-a+(c[l]<=T)+(c[r]<=T)+(pairRole[r]==2);
 if(e>LIM)return -1;
 int u=rt[l+1],v=rt[r-(pairRole[r]==2)],k=0;
 Cursor cur;cur.n=cur.repeat=0;I money=x;
 for(unsigned d=bit;d && tr[v].cnt-tr[u].cnt>1;d>>=1){
   if(tr[v].sum-tr[u].sum<=money){save(&cur,u,v);money-=tr[v].sum-tr[u].sum;k+=tr[v].cnt-tr[u].cnt;u=v;break;}
   int i=tr[u].a,j=tr[v].a;I cost=tr[j].sum-tr[i].sum;
   if(cost<=money){save(&cur,i,j);money-=cost;k+=tr[j].cnt-tr[i].cnt;u=tr[u].b;v=tr[v].b;}
   else{u=i;v=j;}
 }
 int cnt=tr[v].cnt-tr[u].cnt;
 if(cnt){I price=(tr[v].sum-tr[u].sum)/cnt;int take=mn(cnt,money/price);cur.repeat=take;cur.val=price;money-=take*price;k+=take;}
 if(!e)return r-l-2*k;
 int pos[LIM+2],z=0;
 if(c[l]<=T)pos[z++]=l;
 for(int i=a;i<b;i++)pos[z++]=ex[i];
 if(pairRole[r]==2)pos[z++]=r-1;
 if(c[r]<=T)pos[z++]=r;
 // For a pair of adjacent interior candidates the cheaper one
 // pays for two edges and the upgrade pays for one. The upgrade
 // cannot be preferable to the first purchase on its own.
 uint32_t first[LIM],single[LIM];int nf=0,ns=0,simple=1;
 for(int i=0;i<z;){
   int p=pos[i++];
   if(pairRole[p]==2 && p>l+1 && p<r){
     single[ns++]=c[p]>c[p-1]?c[p]:c[p-1];continue;
   }
   if(i<z && pos[i]==p+1){
     if(p==l||p+1==r||(i+1<z&&pos[i+1]==p+2)){simple=0;break;}
     uint32_t a=c[p],b=c[p+1];i++;
     first[nf++]=a<b?a:b;single[ns++]=a<b?b:a;
   }else if(p==l||p==r)single[ns++]=c[p];
   else first[nf++]=c[p];
 }
 if(simple){
   for(int g=0;g<2;g++){
     int m=g?ns:nf;uint32_t *p=g?single:first;
     for(int i=1;i<m;i++){
       uint32_t v=p[i];int j=i;
       while(j&&p[j-1]>v){p[j]=p[j-1];--j;}p[j]=v;
     }
   }
   int best=k*2,ii=0;
   // For t dropped isolates use the cheapest exceptional doubles,
   // then trade doubles for pairs of singles only when profitable.
   I fs[LIM+1],ss[LIM+1];fs[0]=ss[0]=0;
   for(int i=0;i<nf;i++)fs[i+1]=fs[i]+first[i];
   for(int i=0;i<ns;i++)ss[i+1]=ss[i]+single[i];
   for(int t=0;t<=k && 2*(k-t)+2*nf+ns>best;t++){
     while(ii<nf&&fs[ii+1]<=money)ii++;
     int j=0;
     for(int i=ii;i>=0 && 2*(k-t+i)+ns>best;i--){
       while(j<ns&&fs[i]+ss[j+1]<=money)j++;
       if(2*(k-t+i)+j>best)best=2*(k-t+i)+j;
     }
     if(t==k||2*(k-t-1)+2*nf+ns<=best)break;
     money+=drop(&cur);
   }
   return r-l-best;
 }
 // Costs for choosing or skipping the most recently considered vertex.
 I f[2][2][2*LIM+3];int maxk=0,prev=-10;
 f[0][0][0]=0;f[0][1][0]=INF;
 for(int i=0;i<z;i++){
   int p=pos[i],upgrade=pairRole[p]==2 && p>l+1 && p<r;
   int deg=2-(p==l)-(p==r)-upgrade,touch=p==prev+1;
   I price=upgrade&&c[p-1]>c[p]?c[p-1]:c[p];
   I (*in)[2*LIM+3]=f[i&1],(*out)[2*LIM+3]=f[(i+1)&1];
   for(int j=0;j<=maxk;j++)out[0][j]=mn(in[0][j],in[1][j]);
   for(int j=maxk+1;j<=maxk+deg;j++)out[0][j]=INF;
   out[1][0]=out[1][1]=INF;
   if(touch){
     out[1][deg-1]=in[1][0]+price;
     for(int j=0;j<maxk;j++)out[1][j+deg]=mn(in[0][j],in[1][j+1])+price;
     out[1][maxk+deg]=in[0][maxk]+price;
   }else for(int j=0;j<=maxk;j++)out[1][j+deg]=out[0][j]+price;
   maxk+=deg;prev=p;
 }
 int best=2*k;
 for(int t=0;t<=k && 2*t<maxk;t++){
   int j=maxk;
   I (*d)[2*LIM+3]=f[z&1];
   while(j>best-2*(k-t)&&mn(d[0][j],d[1][j])>money)--j;
   if(j+2*(k-t)>best)best=j+2*(k-t);
   if(t==k||2*(k-t-1)+maxk<=best)break;
   money+=drop(&cur);
 }
 return r-l-best;
}
static int lowbudget(Query*qs,int q,int*ans,int n,unsigned top){
 if(!q)return 0;
 int sample=0;
 for(int i=0;i<q;i++)sample+=qs[i].x<=(I)top*(qs[i].r-qs[i].l+1)/100;
 if(sample<q/16)return q;
 tr=arena(32ull*MAXN*sizeof(Price));
 for(unsigned T=1u<<((31-__builtin_clz(top))>9?(31-__builtin_clz(top))-9:0);q&&T<=2ull*top;T*=2){
  int bad=0;
  for(int i=0;i<n;i++){
   pairRole[i]=0;cert[i+1]=cert[i];
   if(c[i]<=T){
    if(i>0&&i+1<n&&c[i-1]>T&&c[i+1]>T){cert[i+1]+=c[i];}
    else if(i+1<n && c[i+1]<=T && (!i||c[i-1]>T) && (i+2>=n||c[i+2]>T))pairRole[i]=1;
    else{if(i&&pairRole[i-1]==1)pairRole[i]=2;ex[bad++]=i;}
   }
   cntbad[i+1]=bad;
  }
  int need=0;
  for(int i=0;i<q;i++){
    int l=qs[i].l,r=qs[i].r;
    if((qs[i].x<=T||qs[i].x<=cert[r]-cert[l+1])&&cntbad[r]-cntbad[l+1]<=LIM){need++;break;}
  }
  if(need){
   used=0;
   for(int i=0;i<n;i++){
     if(pairRole[i]==1)rt[i+1]=insert_price(rt[i],mn(c[i],c[i+1]),T);
     else rt[i+1]=cert[i+1]!=cert[i]?insert_price(rt[i],c[i],T):rt[i];
   }
   int left=0;
   for(int i=0;i<q;i++){
    Query u=qs[i];int v=-1;
    if(u.x<=T||u.x<=cert[u.r]-cert[u.l+1])v=cheap_answer(u.l,u.r,u.x,T,T);
    if(v>=0)ans[u.id]=v;else qs[left++]=u;
   }
   q=left;
  }
  if(T>=top||bad>n/3)break;
 }
 munmap(tr,32ull*MAXN*sizeof(Price));return q;
}

// If all but a small residue are certified at the same price cutoff,
// replace each run of unavailable vertices by one sentinel. A kept
// vertex can still cover each of its original incident edges.
// Unrepresented edges are uncovered and added back in the output.
static int mapid[MAXN],delta[MAXN];
static int shrink(Query *qs,int *count,int *ans,int n,unsigned top){
 int q=*count;
 if(!q)return n;
 for(unsigned T=top/32;T<=top/4 && T>0;T*=2){
  int cheap=0;
  for(int i=0;i<n;i++){
   cheap+=c[i]<=T;
   cert[i+1]=cert[i]+((i>0&&i+1<n&&c[i]<=T&&c[i-1]>T&&c[i+1]>T)?c[i]:0);
  }
  if(cheap*3>=n)return n;
  I residue=0;
  for(int j=0;j<q;j++){
   Query u=qs[j];
   if(u.x>T&&u.x>cert[u.r]-cert[u.l+1])residue+=u.r-u.l;
  }
  if(residue>900000)continue;
  int k=0;
  for(int j=0;j<q;j++){
   Query u=qs[j];
   if(u.x>T&&u.x>cert[u.r]-cert[u.l+1])ans[u.id]=scan_answer(u.l,u.r,u.x);
   else qs[k++]=u;
  }
  int m=0,skip=0;
  for(int i=0;i<n;i++){
    unsigned w=c[i];
    if(w<=T || !skip)c[m++]=w<=T?w:1000000000;
    mapid[i]=m-1;skip=w>T;
  }
  int out=0;
  for(int j=0;j<k;j++){
    Query u=qs[j];int l=mapid[u.l],r=mapid[u.r];
    delta[u.id]=u.r-u.l-r+l;u.l=l;u.r=r;
    if(l==r)ans[u.id]=0;
    else qs[out++]=u;
  }
  *count=out;return m;
 }
 return n;
}

static unsigned char *in;static size_t pos,isz;
static inline uint64_t num(void){while(pos<isz&&in[pos]<=32)pos++;uint64_t x=0;while(pos<isz&&in[pos]>32)x=x*10+(in[pos++]-'0');return x;}
// Decode the first eight digits in parallel when the token is long.
static inline unsigned cost7(void){
 while(pos<isz&&in[pos]<=32)pos++;
 unsigned v=0;
 if(pos+8<=isz&&in[pos+7]>32){
  __m128i x=_mm_sub_epi8(_mm_loadl_epi64((const __m128i*)(in+pos)),_mm_set1_epi8(48));
  if(!(_mm_movemask_epi8(x)&255)){
   x=_mm_maddubs_epi16(x,_mm_set1_epi16(266));
   x=_mm_madd_epi16(x,_mm_set1_epi32(65636));
   v=(unsigned)_mm_cvtsi128_si32(x)*10000+_mm_extract_epi32(x,1);
   pos+=8;
  }
 }
 while(pos<isz&&in[pos]>32)v=v*10+in[pos++]-48;
 return v;
}
static inline char *putnum(char *p,unsigned v){char b[12];int n=0;do{b[n++]=(char)('0'+v%10);v/=10;}while(v);while(n)*p++=b[--n];*p++='\n';return p;}
__attribute__((visibility("default"))) void run_solver(void){
 struct stat st;int mapped=0;pos=0;nn=0;fp=hp=jp=jcap=0;ja=NULL;pa=NULL;
 if(fstat(0,&st)==0&&S_ISREG(st.st_mode)&&st.st_size>0){isz=st.st_size;in=mmap(NULL,isz,PROT_READ,MAP_PRIVATE,0,0);if(in!=MAP_FAILED)mapped=1;}
 if(!mapped){size_t cap=4*1024*1024;in=malloc(cap);isz=0;for(;;){if(isz==cap){cap*=2;in=realloc(in,cap);}ssize_t t=read(0,in+isz,cap-isz);if(t<=0)break;isz+=t;}}
 int n=num(),q=num();uint32_t minc=UINT32_MAX,maxc=0;
 for(int i=0;i<n;i++){c[i]=cost7();if(c[i]<minc)minc=c[i];if(c[i]>maxc)maxc=c[i];}
 if(minc==maxc||q==0){
  char *out=malloc((size_t)q*8+8),*p=out;
  for(int i=0;i<q;i++){
    int l=num(),r=num(),m=r-l;uint64_t x=num();
    p=putnum(p,(!minc||x/minc>=(unsigned)(m+1)/2)?0:m-2*(x/minc));
  }
  for(size_t a=0;a<(size_t)(p-out);){ssize_t t=write(1,out+a,p-out-a);if(t<=0)break;a+=t;}free(out);return;
 }
 char *out=malloc((size_t)q*8+8),*p=out;
 Query *qs=malloc(q*sizeof(Query));int *ans=malloc(q*sizeof(int));
 prepare(n);int total=q;q=0;
 for(int i=0;i<total;i++){
   int l=num()-1,r=num()-1;I x=num();int v=x<minc?r-l:quick(l,r,x);
   if(v>=0){ans[i]=v;continue;}
   qs[q++]=(Query){x,((uint64_t)(l>>10)<<28)|((uint64_t)(r>>10)<<18)|(l&1023),l,r,i};
 }
 int small=0;
 for(int i=0;i<q;i++)small+=qs[i].x<=2LL*maxc;
 int early=q&&small==q;
 if(early)q=lowbudget(qs,q,ans,n,maxc);
 if(q&&(!early||q>1000)&&islands(qs,q,ans,n))q=0;
 if(!early)q=lowbudget(qs,q,ans,n,maxc);
 I work=0;
 for(int i=0;i<q;i++)work+=qs[i].r-qs[i].l;
 if(work<=1800000){
   for(int i=0;i<q;i++)ans[qs[i].id]=scan_answer(qs[i].l,qs[i].r,qs[i].x);
   q=0;
 }
 n=shrink(qs,&q,ans,n,maxc);
#ifdef PROF
 fprintf(stderr,"remain %d n %d\n",q,n);
#endif
 if(q){
 if(n>1){int lg=0;while((1u<<lg)<(unsigned)n)++lg;fcap=(size_t)4*n*(lg+3);hcap=4*(size_t)n+16;jcap=fcap;bins=arena(jcap*sizeof(*bins));ja=arena(jcap*sizeof(Joint));pa=arena(jcap*sizeof(uint32_t));if(!ja||!pa)abort();fa=arena((fcap+8)*sizeof(I));ha=malloc((hcap+8)*sizeof(H));if(!fa||!ha)abort();for(int u=0;u<q;u++)mark(qs[u].l,qs[u].r,0,n-1,1);build(0,n-1,1,0);free(ha);}
 Query*buf=malloc(q*sizeof(Query));unsigned hist[65536]={0};
 for(int i=0;i<q;i++)hist[qs[i].key>>22]++;
 for(int i=1;i<65536;i++)hist[i]+=hist[i-1];
 for(int i=q-1;i>=0;i--)buf[--hist[qs[i].key>>22]]=qs[i];
 free(qs);qs=buf;
 for(int i=0;i<q;i++)ans[qs[i].id]=answer(qs[i].l,qs[i].r,qs[i].x);
 }
 for(int i=0;i<total;i++)p=putnum(p,ans[i]+delta[i]);free(qs);free(ans);
 size_t len=p-out;for(size_t o=0;o<len;){ssize_t w=write(1,out+o,len-o);if(w<=0)break;o+=w;}
 free(out);if(mapped)munmap(in,isz);else free(in);
}
#ifdef STANDALONE
int main(void){run_solver();return 0;}
#endif

#ifndef STANDALONE
__attribute__((constructor)) static void start(void){run_solver();}
#endif
