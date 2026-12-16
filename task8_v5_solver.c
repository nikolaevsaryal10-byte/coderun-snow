#define _GNU_SOURCE
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/stat.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <errno.h>
#include <limits.h>

#define NMAX 150005
#define VMAX (2*NMAX)
#define EMAX (6*NMAX+32)
#ifndef GLOBAL_FACTOR
#define GLOBAL_FACTOR 3
#endif

typedef struct {int to,next;} Edge;
typedef struct {int a,b;} Pair;
static Edge ed[EMAX];
static Pair clauses[NMAX], xe[NMAX];
static int head[VMAX], ec, nv, nc, nx;
static int units[VMAX], nu, deadline[VMAX], src[VMAX], ns;
static int parent[NMAX], sz[NMAX], par[NMAX];
static int first[NMAX], second[NMAX], appear[NMAX], pos[NMAX];
static unsigned char forbidden[NMAX], needed[NMAX], answer[NMAX], seen[VMAX];
static int order[VMAX], comp[VMAX], stk[VMAX], iter[VMAX];
static int label[VMAX], upper[VMAX], early[VMAX], limit[VMAX], baduntil, ncomp;
static int filtered, floor_time;
static int sorted_src[VMAX], buckets[NMAX+2];
static unsigned char *inbuf; static const unsigned char *ip,*iend;
static char outbuf[2000000]; static size_t olen;

static inline int nextint(void){
    const unsigned char *p=ip;
    while(p<iend && *p<=32) ++p;
    unsigned x=0;
    while(p<iend){unsigned d=(unsigned)*p-'0'; if(d>9)break; x=x*10+d; ++p;}
    ip=p; return (int)x;
}
static void input_init(void){
    struct stat s;
    if(syscall(SYS_fstat,0,&s)==0 && S_ISREG(s.st_mode) && s.st_size>0){
        void *p=mmap(0,(size_t)s.st_size,PROT_READ,MAP_PRIVATE,0,0);
        if(p!=MAP_FAILED){ip=p;iend=ip+s.st_size;return;}
    }
    size_t cap=1<<20, len=0; inbuf=malloc(cap);
    for(;;){if(len==cap){cap*=2;inbuf=realloc(inbuf,cap);} ssize_t r=read(0,inbuf+len,cap-len);if(r>0)len+=(size_t)r;else if(r<0&&errno==EINTR)continue;else break;}
    ip=inbuf;iend=inbuf+len;
}
static inline void outint(unsigned x){char tmp[12];int n=0;do{tmp[n++]=(char)('0'+x%10);x/=10;}while(x);while(n)outbuf[olen++]=tmp[--n];}
static void flushout(void){size_t off=0;while(off<olen){ssize_t w=write(1,outbuf+off,olen-off);if(w>0)off+=(size_t)w;else if(w<0&&errno==EINTR)continue;else break;}olen=0;}
static inline void add(int a,int b){if(filtered&&(limit[a]<=floor_time||limit[a^1]<=floor_time||limit[b]<=floor_time||limit[b^1]<=floor_time))return;ed[ec]=(Edge){b,head[a]};head[a]=ec++;}
static inline void addxor(int a,int b){add(a,b^1);add(b,a^1);add(a^1,b);add(b^1,a);}
static void build(int j){
    memset(head,255,(size_t)nv*4);ec=0;
    for(int i=0;i<nc;i++){int a=clauses[i].a,b=clauses[i].b;add(a^1,b);add(b^1,a);}
    for(int i=0;i<nu;i++){int a=units[i];add(a^1,a);}
    for(int i=1;i<=j;i++)addxor(xe[i].a,xe[i].b);
}
static int root(int v,int *p){int x=v,w=0;while(parent[x]!=x){w^=par[x];x=parent[x];}*p=w;while(parent[v]!=v){int u=parent[v],z=par[v];parent[v]=x;par[v]=w;w^=z;v=u;}return x;}
/* Return 1 for a new independent constraint, 0 for redundant, -1 for contradiction. */
static int child[NMAX],up[NMAX];
static int unite(int a,int b){int x,y;int ra=root(a,&x),rb=root(b,&y);if(ra==rb)return (x^y)==1?0:-1;if(sz[ra]<sz[rb]){int t=ra;ra=rb;rb=t;}child[nx+1]=rb;up[nx+1]=2*ra+(x^y^1);parent[rb]=ra;par[rb]=x^y^1;sz[ra]+=sz[rb];return 1;}

/* SCC using skew symmetry: the reverse of u->v is obtained from ~v->~u. */
static int scc(void){
    memset(seen,0,(size_t)nv);int no=0;
    for(int v=0;v<nv;v++)if(!seen[v]){
        int sp=0;seen[v]=1;stk[sp]=v;iter[sp++]=head[v];
        while(sp){int e=iter[sp-1];if(e<0){order[no++]=stk[--sp];continue;}iter[sp-1]=ed[e].next;int u=ed[e].to;if(!seen[u]){seen[u]=1;stk[sp]=u;iter[sp++]=head[u];}}
    }
    memset(comp,255,(size_t)nv*4);int c=0;
    for(int i=no-1;i>=0;i--){int v=order[i];if(comp[v]>=0)continue;int sp=0;comp[v]=c;stk[sp++]=v;while(sp){int u=stk[--sp];for(int e=head[u^1];e>=0;e=ed[e].next){int w=ed[e].to^1;if(comp[w]<0){comp[w]=c;stk[sp++]=w;}}}c++;}
    ncomp=c;
    for(int v=0;v<nv;v+=2)if(comp[v]==comp[v^1])return 0;
    return 1;
}
/* The XOR forest gives equivalence classes of literals. Contract them before
   the static SAT checks: no XOR implication edges need to be traversed. */
// Number roots by reverse time of removal. The surviving roots for
// prefix j then have consecutive IDs [0,n-j).
static Pair reduced[NMAX];
static int fixedUnits[VMAX], linkto[NMAX], mapped[NMAX], initial;
static void prepare(int begin){
 int n=nv/2,c=0;initial=begin;
 for(int i=0;i<n;i++)if(parent[i]==i)first[i]=c++;
 for(int i=nx;i>0;i--){
  int id=n-i;
  first[child[i]]=id;
  linkto[id]=2*first[up[i]>>1]+(up[i]&1);
 }
 for(int i=0;i<n;i++)mapped[i]=2*i;
 for(int i=n-begin;i<n;i++){int p=linkto[i];mapped[i]=mapped[p>>1]^(p&1);}
 for(int i=0;i<n;i++)second[i]=mapped[first[i]];
 for(int i=0;i<nc;i++)reduced[i]=(Pair){second[clauses[i].a/2],second[clauses[i].b/2]};
 for(int i=0;i<nu;i++)fixedUnits[i]=second[units[i]/2]^(units[i]&1);
}
static int force(int v,int *top,int *budget){
 int start=*top;
 if(seen[v])return 1;
 if(seen[v^1])return 0;
 seen[v]=1;stk[(*top)++]=v;
 for(int i=start;i<*top;i++)
  for(int e=head[stk[i]];e>=0;e=ed[e].next){
   if(--*budget<0)return 0;
   int u=ed[e].to;
   if(seen[u])continue;
   if(seen[u^1])return 0;
   seen[u]=1;stk[(*top)++]=u;
  }
 return 1;
}
static int witness;
static int assign(int j){
 witness=j;
 int n=nv/2,c=n-j,top=0;
 for(int i=0;i<c;i++)mapped[i]=2*i;
 for(int i=c;i<n-initial;i++){int p=linkto[i];mapped[i]=mapped[p>>1]^(p&1);}
 memset(seen,0,2*c);memset(head,255,8*c);ec=0;
 for(int i=0;i<nu;i++){
  int x=fixedUnits[i],u=mapped[x/2]^(x&1);
  if(seen[u^1])return 0;
  if(!seen[u]){seen[u]=1;stk[top++]=u;}
 }
 for(int i=0;i<nc;i++){
  int x=reduced[i].a,y=reduced[i].b;
  int a=mapped[x/2]^(x&1),b=mapped[y/2]^(y&1);
  if(a==(b^1)||seen[a]||seen[b])continue;
  if(a==b||seen[a^1]||seen[b^1]){
   int u=seen[a^1]?b:a;
   if(seen[u^1])return 0;
   seen[u]=1;stk[top++]=u;
  }else{add(a^1,b);add(b^1,a);}
 }
 for(int i=0;i<top;i++)for(int e=head[stk[i]];e>=0;e=ed[e].next){
  int u=ed[e].to;if(seen[u^1])return 0;
  if(!seen[u]){seen[u]=1;stk[top++]=u;}
 }
 int forced=top,budget=3*ec+1000;
 for(int i=0;i<2*c;i+=2){
  if(seen[i]|seen[i+1])continue;
  int v=i+(head[i+1]<0),old=top;
  if(force(v,&top,&budget))continue;
  while(top>old)seen[stk[--top]]=0;
  if(budget>=0&&force(v^1,&top,&budget))continue;
  if(budget>=0)return 0;
  for(int k=0;k<forced;k++)add(stk[k]^1,stk[k]);
  int save=nv;nv=2*c;int ok=scc();nv=save;return ok;
 }
 // The same assignment remains a witness up to the first failed merge.
 for(int i=j+1;i<=nx;i++){
  int x=n-i,y=linkto[x];
  if(seen[2*x]!=seen[y])break;
  witness=i;
 }
 return 1;
}
static inline void setlabel(int v,int d){label[v]=d;int z=label[v^1];if(z>d)z=d;if(z>baduntil)baduntil=z;}
/* Flood a new deadline. Labels never decrease, and expired labels never propagate. */
static int flood(int v,int d,long long *budget,int stop){
    if(d>limit[v])d=limit[v];
    if(label[v]>=d || d<=floor_time || d<=baduntil || d<=early[v^1])return 1;
    int sp=0;setlabel(v,d);stk[sp++]=v;
    while(sp){int u=stk[--sp],du=label[u];if(--*budget<0)return 0;if(baduntil>stop)return 1;if(du<=baduntil)continue;
        for(int e=head[u];e>=0;e=ed[e].next){--*budget;int w=ed[e].to,z=du<limit[w]?du:limit[w];if(z>floor_time&&z>baduntil&&z>early[w^1]&&label[w]<z){setlabel(w,z);stk[sp++]=w;}}
    }
    return 1;
}
static void sort_sources(int maxd){
    memset(buckets,0,(size_t)(maxd+1)*4);
    for(int i=0;i<ns;i++)buckets[deadline[src[i]]]++;
    int s=0;for(int d=maxd;d>=0;d--){int x=buckets[d];buckets[d]=s;s+=x;}
    for(int i=0;i<ns;i++){int v=src[i];sorted_src[buckets[deadline[v]]++]=v;}
}
/* The final implication graph is an upper bound on every earlier graph.
   Compute the greatest possible source lifetime at every literal. A witness
   path can only pass through vertices whose opposite is also reachable.
   Along an implication, the opposite's upper bound cannot increase, by
   contraposition. Thus clipping a propagated deadline is exact. */
static void early_flood(int sp,int tm,int edgeLimit){
    while(sp){int u=stk[--sp],e=head[u];while(e>=edgeLimit)e=ed[e].next;
        for(;e>=0;e=ed[e].next){int v=ed[e].to;if(early[v]>tm){early[v]=tm;stk[sp++]=v;}}}
}
static void earliest(int begin,int last){
    memset(early,0x3f,(size_t)nv*4);int sp=0,base=2*nc+nu;
    for(int i=0;i<ns;i++){int v=src[i];if(deadline[v]>begin){early[v]=begin;stk[sp++]=v;}}
    early_flood(sp,begin,base+4*begin);
    for(int j=begin+1;j<=last;j++){
        int a=xe[j].a,b=xe[j].b;sp=0;
        const int from[4]={a,b,a^1,b^1},to[4]={b^1,a^1,b,a};
        for(int i=0;i<4;i++)if(early[from[i]]<=j&&early[to[i]]>j){early[to[i]]=j;stk[sp++]=to[i];}
        if(sp)early_flood(sp,j,base+4*j);
    }
}
static int prune(int begin,int last){
    build(last);memset(upper,0,(size_t)nv*4);
    for(int i=0;i<ns;i++){int v=sorted_src[i],d=deadline[v];if(d<=begin)break;if(upper[v]>=d)continue;int sp=0;upper[v]=d;stk[sp++]=v;
        while(sp){int u=stk[--sp];for(int e=head[u];e>=0;e=ed[e].next){int w=ed[e].to;if(upper[w]<d){upper[w]=d;stk[sp++]=w;}}}}
    int cnt=0;
    for(int v=0;v<nv;v+=2){int a=upper[v],b=upper[v+1];if(a<=begin||b<=begin)limit[v]=limit[v+1]=0;else{limit[v]=b;limit[v+1]=a;cnt+=2;}}
    if(!cnt)return 0;
    earliest(begin,last);
    cnt=0;
    for(int v=0;v<nv;v+=2)if(limit[v]){int l=early[v]>early[v+1]?early[v]:early[v+1];int h=limit[v]<limit[v+1]?limit[v]:limit[v+1];if(h<=l)limit[v]=limit[v+1]=0;else cnt+=2;}
    if(!cnt)return 0;
    int z=0;for(int i=0;i<ns;i++){int v=sorted_src[i];if(limit[v]>begin)sorted_src[z++]=v;}ns=z;
    for(int i=0;i<ns;i++)src[i]=sorted_src[i];
    filtered=1;floor_time=begin;return 1;
}
static int initlabels(int l,int r,long long *budget){
    memset(label,0,(size_t)nv*4);baduntil=0;
    for(int i=0;i<ns;i++){int v=sorted_src[i],d=deadline[v];if(d<=l||d<=baduntil)break;if(d>r+1)d=r+1;
        if(!flood(v,d,budget,r))return 0;
        if(baduntil>r)return 1;
    }
    return 1;
}
/* Return the first prefix not completed, or r+1. */
static int incremental(int l,int r,long long budget){
    floor_time=l;build(l);
    if(!initlabels(l,r,&budget))return l+1;
    for(int j=l+1;j<=r;j++){
        if(baduntil>r){memset(answer+j,0,(size_t)(r-j+1));return r+1;}
        floor_time=j;int a=xe[j].a,b=xe[j].b;addxor(a,b);
        const int from[4]={a,b,a^1,b^1};const int to[4]={b^1,a^1,b,a};
        for(int i=0;i<4;i++){int d=label[from[i]];if(d>j && d>baduntil && limit[to[i]]>j && label[to[i]]<d){if(!flood(to[i],d,&budget,r))return j;if(baduntil>r)break;}}
        answer[j]=(unsigned char)(baduntil<=j);
    }
    return r+1;
}
#ifndef TBL
#define TBL 1024
#endif
#define TW ((TBL+63)/64)
static uint64_t *tmasks; static size_t tcap;
static int fcomp[VMAX], opp[VMAX], unionc[VMAX], uhead[VMAX], unext[VMAX];
static int thead[VMAX], tto[EMAX], tnxt[EMAX], tstart[EMAX], tec;
static int tq[VMAX], tin[VMAX];
static inline void tadd(int a,int b,int start){if(a==b)return;tto[tec]=b;tstart[tec]=start;tnxt[tec]=thead[a];thead[a]=tec++;}
/* Contract permanent XOR edges and fixed SCCs. */
static int base_l;
static inline void unite_signed(int a,int b){
    int x,y,ra=root(a>>1,&x),rb=root(b>>1,&y);if(ra==rb)return;
    if(sz[ra]<sz[rb]){int t=ra;ra=rb;rb=t;}child[nx+1]=rb;up[nx+1]=2*ra+(x^y^1);parent[rb]=ra;par[rb]=x^y^1^(a&1)^(b&1);sz[ra]+=sz[rb];
}
static int fixed_map(int j){
    int n=nv>>1;
    for(int i=0;i<n;i++){parent[i]=i;sz[i]=1;par[i]=0;first[i]=-1;}
    for(int i=base_l+1;i<=j;i++)if(xe[i].a>=0)unite_signed(xe[i].a,xe[i].b);
    int c=0;for(int i=0;i<n;i++){int p,r=root(i,&p);if(first[r]<0)first[r]=c++;second[i]=(first[r]<<1)^p;}
    int old=nv;nv=c*2;memset(head,255,(size_t)nv*4);ec=0;
    int save=filtered;filtered=0;
    for(int i=0;i<nc;i++){int a=second[clauses[i].a>>1]^(clauses[i].a&1),b=second[clauses[i].b>>1]^(clauses[i].b&1);if(a==(b^1))continue;add(a^1,b);if(a!=b)add(b^1,a);}
    filtered=save; scc();
    for(int v=0;v<nv;v++)opp[comp[v]]=comp[v^1];
    for(int i=0;i<n;i++){int v=second[i];fcomp[i*2]=comp[v];fcomp[i*2+1]=comp[v^1];}
    nv=old;return ncomp;
}
static int union_scc(int n){
    memset(seen,0,(size_t)n);int no=0;
    for(int v=0;v<n;v++)if(!seen[v]){
        int sp=0;seen[v]=1;stk[sp]=v;iter[sp++]=thead[v];
        while(sp){int e=iter[sp-1];if(e<0){order[no++]=stk[--sp];continue;}iter[sp-1]=tnxt[e];int u=tto[e];if(!seen[u]){seen[u]=1;stk[sp]=u;iter[sp++]=thead[u];}}
    }
    memset(unionc,255,(size_t)n*4);int c=0;
    for(int i=no-1;i>=0;i--){int v=order[i];if(unionc[v]>=0)continue;int sp=0;unionc[v]=c;stk[sp++]=v;while(sp){int u=stk[--sp];for(int e=thead[opp[u]];e>=0;e=tnxt[e]){int w=opp[tto[e]];if(unionc[w]<0){unionc[w]=c;stk[sp++]=w;}}}c++;}
    return c;
}
static inline void mask_prefix(uint64_t *p,int d,int w){int full=d>>6;for(int i=0;i<full;i++)p[i]=UINT64_MAX;if((d&63)&&full<w)p[full]|=(UINT64_C(1)<<(d&63))-1;}
static inline int mask_relax(uint64_t *restrict dst,const uint64_t *restrict from,int start,int w){
    int a=start>>6;uint64_t old=dst[a],v=old|(from[a]&(UINT64_MAX<<(start&63))),change=old^v;dst[a]=v;
    for(int i=a+1;i<w;i++){old=dst[i];v=old|from[i];change|=old^v;dst[i]=v;}return change!=0;
}
static inline int mask_relax_fixed(uint64_t *restrict dst,const uint64_t *restrict from,int w){
    uint64_t change=0;
    for(int i=0;i<w;i++){uint64_t old=dst[i],v=old|from[i];change|=old^v;dst[i]=v;}return change!=0;
}
static int temporal_block(int l,int r){
    int len=r-l,w=(len+63)>>6,c=fixed_map(l);
    memset(thead,255,(size_t)c*4);tec=0;
    for(int i=0;i<nc;i++){int a=fcomp[clauses[i].a],b=fcomp[clauses[i].b];if(a==opp[b])continue;tadd(opp[a],b,0);if(a!=b)tadd(opp[b],a,0);}
    for(int j=l+1;j<=r;j++)if(xe[j].a>=0){int a=fcomp[xe[j].a],b=fcomp[xe[j].b],s=j-l-1;tadd(a,opp[b],s);tadd(b,opp[a],s);tadd(opp[a],b,s);tadd(opp[b],a,s);}
    int uc=union_scc(c);
    size_t words=(size_t)c*w;if(words>tcap){free(tmasks);tmasks=malloc(words*8);tcap=words;}memset(tmasks,0,words*8);
    for(int v=0;v<nv;v++){int d=deadline[v]-l-1;if(d>0){if(d>len)d=len;mask_prefix(tmasks+(size_t)fcomp[v]*w,d,w);}}
    memset(uhead,255,(size_t)uc*4);memset(tin,0,(size_t)c*4);
    for(int v=c-1;v>=0;v--){int u=unionc[v];unext[v]=uhead[u];uhead[u]=v;}
    long long budget=12LL*(c+tec)+100000;
    for(int u=0;u<uc;u++){
        int a=uhead[u],read=0,write=0;
        for(int v=a;v>=0;v=unext[v]){tq[write++]=v;tin[v]=1;}
        int cap=write,ri=0,wi=0;
        while(read<write){int v=tq[ri];if(++ri==cap)ri=0;read++;tin[v]=0;const uint64_t *p=tmasks+(size_t)v*w;
            uint64_t any=0;for(int i=0;i<w;i++)any|=p[i];if(!any)continue;
            for(int e=thead[v];e>=0;e=tnxt[e]){if(--budget<0&&len>1)return 0;int z=tto[e];uint64_t *dst=tmasks+(size_t)z*w;int s=tstart[e];int changed=s?mask_relax(dst,p,s,w):mask_relax_fixed(dst,p,w);
                if(changed&&unionc[z]==u&&!tin[z]){tin[z]=1;tq[wi]=z;if(++wi==cap)wi=0;write++;}
            }
        }
    }
    uint64_t bad[TW]={0};
    for(int v=0;v<c;v++){int z=opp[v];if(v>=z)continue;const uint64_t *a=tmasks+(size_t)v*w,*b=tmasks+(size_t)z*w;for(int i=0;i<w;i++)bad[i]|=a[i]&b[i];}
    for(int i=0;i<len;i++)answer[l+1+i]=(unsigned char)(!(bad[i>>6]>>(i&63)&1));
    return 1;
}
static int conflict_at(int edge_time,int source_time){
    int c=fixed_map(edge_time);memset(seen,0,(size_t)c);
    for(int v=0;v<nv;v++)if(deadline[v]>source_time){int a=fcomp[v];if(!seen[a]){if(seen[opp[a]])return 1;seen[a]=1;}}
    memset(thead,255,(size_t)c*4);tec=0;
    for(int i=0;i<nc;i++){int a=fcomp[clauses[i].a],b=fcomp[clauses[i].b];if(a==opp[b])continue;tadd(opp[a],b,0);if(a!=b)tadd(opp[b],a,0);}
    for(int v=0;v<c;v++)if(seen[v]){for(int e=thead[v];e>=0;e=tnxt[e]){int z=tto[e];if(!seen[z]){if(seen[opp[z]])return 1;seen[z]=1;}}}
    return 0;
}
static void temporal_range(int l,int r){
    if(l>=r)return;
    if(r-l<=TBL){if(temporal_block(l,r))return;int mid=(l+r)>>1;temporal_range(l,mid);temporal_range(mid,r);return;}
    if(r-l>4*TBL){
        if(!conflict_at(r,l+1)){memset(answer+l+1,1,(size_t)(r-l));return;}
        if(conflict_at(l+1,r)){memset(answer+l+1,0,(size_t)(r-l));return;}
    }
    int mid=l+((r-l)/2/TBL)*TBL;if(mid<=l)mid=l+TBL;
    temporal_range(l,mid);temporal_range(mid,r);
}

/* At fallback entry, contract every permanent equality and SCC. Then eliminate
   unchanging variables by exact 2-SAT resolution. Low-degree elimination is
   linear: a variable with one positive (or negative) occurrence can be
   resolved away without increasing the number of clauses. */
static int rdead[VMAX], rmap[VMAX], rh[VMAX], rd[VMAX];
static int rnxt[2*NMAX], rprev[2*NMAX], rq[NMAX];
static unsigned char rkeep[NMAX], rinq[NMAX];
static int qr,qw,qn,rvars;
static inline int rlit(int e){return (e&1)?clauses[e>>1].b:clauses[e>>1].a;}
static inline void rqueue(int v){
    if(rkeep[v]||rinq[v])return;
    int a=rd[v*2],b=rd[v*2+1];
    if(a+b==0 || (a&&b&&(a+b>8 || (a>1&&b>1))))return;
    rinq[v]=1;rq[qw]=v;if(++qw==rvars)qw=0;qn++;
}
static inline void rlink(int e,int a){
    if(e&1)clauses[e>>1].b=a;else clauses[e>>1].a=a;
    int h=rh[a];rnxt[e]=h;rprev[e]=-1;if(h>=0)rprev[h]=e;rh[a]=e;rd[a]++;
}
static inline void runlink(int e){
    int a=rlit(e),p=rprev[e],n=rnxt[e];if(p>=0)rnxt[p]=n;else rh[a]=n;if(n>=0)rprev[n]=p;rd[a]--;rqueue(a>>1);
}
static inline void rremove(int e){int i=e>>1;runlink(i*2);runlink(i*2+1);clauses[i].a=clauses[i].b=-1;}
/* Exact windowed transitive reduction on the fixed SCC DAG. Every removed
   edge is either a duplicate (stable clause order), or has a path of at
   least two edges with strictly smaller topological spans. Thus simultaneous
   removal, including the contrapositives, preserves every implication. */
#ifndef TRWIN
#define TRWIN 512
#endif
#define TRW (TRWIN/64)
static unsigned char redundant[NMAX];
static uint64_t trrows[TRWIN][TRW];
static inline void tr_add(int a,int b,int i){if(a==b)return;int e=tec++;ed[e].to=a;tstart[e]=i;tto[e]=b;tnxt[e]=uhead[b];uhead[b]=e;}
static void transitive_reduce(int c){
    memset(redundant,0,(size_t)nc);
    if(nc<32)return;
    memset(uhead,255,(size_t)c*4);memset(thead,255,(size_t)c*4);tec=0;
    for(int i=0;i<nc;i++){int a=fcomp[clauses[i].a],b=fcomp[clauses[i].b];if(a==opp[b])continue;tr_add(opp[a],b,i);if(a!=b)tr_add(opp[b],a,i);}
    for(int v=c-1;v>=0;v--)for(int e=uhead[v];e>=0;){int next=tnxt[e],u=ed[e].to;tnxt[e]=thead[u];thead[u]=e;e=next;}
    for(int u=c-1;u>=0;u--){uint64_t *p=trrows[u&(TRWIN-1)];memset(p,0,sizeof(trrows[0]));p[0]=1;int prev=-1;
        for(int e=thead[u];e>=0;e=tnxt[e]){int v=tto[e],d=v-u;if(v==prev){redundant[tstart[e]]=1;continue;}prev=v;if(d<=0||d>=TRWIN)continue;
            int a=d>>6,b=d&63;if(p[a]&(UINT64_C(1)<<b)){redundant[tstart[e]]=1;continue;}
            const uint64_t *q=trrows[v&(TRWIN-1)];
            if(!b){for(int j=a;j<TRW;j++)p[j]|=q[j-a];}
            else{p[a]|=q[0]<<b;for(int j=a+1;j<TRW;j++)p[j]|=(q[j-a]<<b)|(q[j-a-1]>>(64-b));}
        }
    }
}

static void reduce_graph(int l,int last){
    int c=fixed_map(l),n=0;transitive_reduce(c);
    memset(rmap,255,(size_t)c*4);
    for(int a=0;a<c;a++)if(rmap[a]<0){rmap[a]=2*n;rmap[opp[a]]=2*n+1;n++;}
    rvars=n;memset(rkeep,0,(size_t)n);memset(rinq,0,(size_t)n);memset(rdead,0,(size_t)n*8);
    memset(rh,255,(size_t)n*8);memset(rd,0,(size_t)n*8);qr=qw=qn=0;
    for(int v=0;v<nv;v++)if(deadline[v]>l+1){int a=rmap[fcomp[v]];if(rdead[a]<deadline[v])rdead[a]=deadline[v];rkeep[a>>1]=1;}
    for(int j=l+1;j<=last;j++){
        int a=rmap[fcomp[xe[j].a]],b=rmap[fcomp[xe[j].b]];
        if(a==(b^1)){xe[j].a=xe[j].b=-1;continue;}
        xe[j]=(Pair){a,b};rkeep[a>>1]=rkeep[b>>1]=1;
    }
    for(int i=0;i<nc;i++){
        if(redundant[i]){clauses[i].a=clauses[i].b=-1;continue;}
        int a=rmap[fcomp[clauses[i].a]],b=rmap[fcomp[clauses[i].b]];
        if(a==(b^1)){clauses[i].a=clauses[i].b=-1;continue;}
        if(a==b){if(rdead[a]<last+1)rdead[a]=last+1;rkeep[a>>1]=1;clauses[i].a=clauses[i].b=-1;continue;}
        rlink(i*2,a);rlink(i*2+1,b);
    }
    for(int v=0;v<n;v++)rqueue(v);
    while(qn){
        int v=rq[qr];if(++qr==rvars)qr=0;qn--;rinq[v]=0;if(rkeep[v])continue;
        int x=v*2;if(rd[x]>rd[x^1])x^=1;int a=rd[x],b=rd[x^1];
        if(!a){while(rh[x^1]>=0)rremove(rh[x^1]);continue;}
        if(a!=1||a+b>8)continue;
        int e=rh[x],y=rlit(e^1);rremove(e);
        while((e=rh[x^1])>=0){
            int z=rlit(e^1);
            if(z==y){rkeep[y>>1]=1;if(rdead[y]<last+1)rdead[y]=last+1;rremove(e);}
            else if(z==(y^1))rremove(e);
            else{runlink(e);rlink(e,y);rqueue(y>>1);}
        }
    }
    int nn=0;
    for(int v=0;v<n;v++){if(rkeep[v]||rd[v*2]||rd[v*2+1]){rmap[v*2]=nn*2;rmap[v*2+1]=nn*2+1;nn++;}else rmap[v*2]=rmap[v*2+1]=-1;}
    int cn=0;for(int i=0;i<nc;i++)if(clauses[i].a>=0)clauses[cn++]=(Pair){rmap[clauses[i].a],rmap[clauses[i].b]};nc=cn;
    for(int j=l+1;j<=last;j++)if(xe[j].a>=0){xe[j].a=rmap[xe[j].a];xe[j].b=rmap[xe[j].b];}
    memset(deadline,0,(size_t)nn*8);for(int a=0;a<n*2;a++)if(rmap[a]>=0)deadline[rmap[a]]=rdead[a];
    nv=nn*2;base_l=l;
}

// Sweep only the literals left after the initial XOR prefix.
// Later merges are indexed by their removed root, independent of input order.
static int sweep(int begin,int last){
 int n=nv/2,count=2*(n-begin);
 memset(head,255,count*4);memset(label,0,count*4);
 memset(early,0,count*4);memset(limit,0x3f,count*4);
 ec=baduntil=0;floor_time=begin;
 for(int i=0;i<nc;i++){
  int a=reduced[i].a,b=reduced[i].b;
  if(a==(b^1))continue;
  add(a^1,b);if(a!=b)add(b^1,a);
 }
 long long budget=2LL*(count+ec+4*(last-begin))+5000;
 for(int i=0;i<ns;i++){
  int v=sorted_src[i],d=deadline[v];
  if(d<=begin||d<=baduntil)break;
  if(d>last)d=last+1;
  int a=second[v>>1]^(v&1);
  if(!flood(a,d,&budget,last))return 0;
 }
 answer[begin]=baduntil<=begin;
 for(int j=begin+1;j<=last;j++){
  if(baduntil>last)break;
  int a=2*(n-j),b=linkto[n-j];
  floor_time=j;
  addxor(a,b^1);
  for(int z=0;z<2;z++){
   int u=a^z,v=b^z;
   if(label[u]<label[v]){int t=u;u=v;v=t;}
   if(label[u]>label[v]&&label[u]>j&&label[u]>baduntil)
    if(!flood(v,label[u],&budget,last))return 0;
  }
  answer[j]=baduntil<=j;
 }
 return 1;
}
static void solve(void){
    int n=nextint(),m=nextint(),q=nextint(),k=nextint();(void)m;nv=n*2;base_l=0;nx=nc=nu=ns=0;filtered=0;floor_time=0;
    memset(first,255,(size_t)k*4);memset(second,255,(size_t)k*4);
    memset(forbidden,0,(size_t)n);memset(needed,0,(size_t)n);memset(appear,0,(size_t)n*4);memset(deadline,0,(size_t)nv*4);
    for(int i=0;i<n;i++){
        parent[i]=i;sz[i]=1;par[i]=0;int c=nextint();while(c--){int x=nextint();if(x<k){if(first[x]<0)first[x]=i;else second[x]=i;}else if(x==k)forbidden[i]=1;}
    }
    int end=q+1;
    for(int j=1;j<=q;j++){
        int a=nextint()-1,b=nextint()-1;if(end<=q)continue;int v=unite(a,b);if(v<0){end=j;continue;}if(v){++nx;xe[nx]=(Pair){a*2,b*2};pos[nx]=j;if(!appear[a])appear[a]=nx;if(!appear[b])appear[b]=nx;}
    }
    if(!nx){outbuf[olen++]='0';outbuf[olen++]='\n';outbuf[olen++]='\n';return;}
    pos[nx+1]=end;
    for(int i=0;i<n;i++)if(!appear[i])appear[i]=nx+1;
    int begin=1,impossible=0;
    for(int i=0;i<n;i++)if(forbidden[i]&&appear[i]<=nx){int v=i*2+1;units[nu++]=v;deadline[v]=nx+1;}
    for(int x=0;x<k;x++){
        int a=first[x],b=second[x];
        if(a>=0&&(forbidden[a]||appear[a]>nx))a=-1;
        if(b>=0&&(forbidden[b]||appear[b]>nx))b=-1;
        if(a<0){a=b;b=-1;}if(a<0){impossible=1;break;}
        if(a==b)b=-1;
        if(b<0){int v=a*2;if(deadline[v]!=nx+1){units[nu++]=v;deadline[v]=nx+1;}if(appear[a]>begin)begin=appear[a];}
        else{clauses[nc++]=(Pair){a*2,b*2};needed[a]=needed[b]=1;int z=appear[a]<appear[b]?appear[a]:appear[b];if(z>begin)begin=z;}
    }
    if(impossible){outbuf[olen++]='0';outbuf[olen++]='\n';outbuf[olen++]='\n';return;}
    for(int i=0;i<n;i++)if(needed[i]&&appear[i]>begin&&deadline[i*2+1]==0)deadline[i*2+1]=appear[i];
    for(int i=0;i<nv;i++)if(deadline[i])src[ns++]=i;
    int last=nx;
    if(nc||nu){prepare(begin);if(!assign(nx)){
        if(!assign(begin)){outbuf[olen++]='0';outbuf[olen++]='\n';outbuf[olen++]='\n';return;}
        int lo=witness,hi=nx;
        int pivot=n/2;
        if(lo<pivot&&pivot<hi){if(assign(pivot))lo=witness;else hi=pivot;}
        if(hi-lo>8){if(assign(lo+1))lo=witness;else hi=lo+1;}
        while(hi-lo>1){int mid=(lo+hi)>>1;if(assign(mid))lo=witness;else hi=mid;}last=lo;
    }}
    memset(answer+begin,0,(size_t)(last-begin+1));
    int dynamic=0;for(int i=0;i<ns;i++)if(deadline[src[i]]<=nx)dynamic++;
    if(!dynamic)memset(answer+begin,1,(size_t)(last-begin+1));
    else{
        sort_sources(nx+1);
        if(sweep(begin,last))goto output;
        memset(answer+begin,0,last-begin+1);
        floor_time=0;
        if(!prune(begin,last)){memset(answer+begin,1,(size_t)(last-begin+1));goto output;}
        long long scale=(long long)nv+2LL*nc+nu+4LL*last;
        #ifdef FORCE_COMPRESSED
        int j=begin;
#else
        int j=incremental(begin-1,last,GLOBAL_FACTOR*scale+100000);
#endif
        if(j<=last){reduce_graph(j-1,last);if(nv)temporal_range(j-1,last);else memset(answer+j,1,(size_t)(last-j+1));}
    }
output:;
    int count=0;for(int j=begin;j<=last;j++)if(answer[j])count+=pos[j+1]-pos[j];
    outint(count);outbuf[olen++]='\n';int sep=0;
    for(int j=begin;j<=last;j++)if(answer[j])for(int p=pos[j];p<pos[j+1];p++){if(sep)outbuf[olen++]=' ';outint((unsigned)p);sep=1;}
    outbuf[olen++]='\n';
}
__attribute__((visibility("default"))) void run_solver(void){input_init();int t=nextint();while(t--){solve();if(olen>500000)flushout();}flushout();}
#ifdef STANDALONE
int main(void){run_solver();return 0;}
#endif

#ifndef STANDALONE
__attribute__((constructor)) static void start8(void){run_solver();}
#endif
