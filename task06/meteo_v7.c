// CodeRun 6, Meteo v7. GCC 14 -O3 -fno-math-errno -march=x86-64-v3 -mtune=icelake-server -fPIC -shared, PGO.
#define LUT4 1
#define _GNU_SOURCE
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <errno.h>
#include <stddef.h>

#define INBUF (1u<<20)
#define OUTBUF (1u<<20)
#define MASK 0x3fffffffu
#define FLAG 0x40000000u
#define DONE 0x80000000u
static unsigned char ib[INBUF+64], ob[OUTBUF+64];
static const unsigned char *ip,*ie; static void *mapping; static size_t maplen;
static unsigned char *op; static uint16_t digit2[100];
static int failed;
#ifdef LUT4
static uint32_t digit4[10000];
#endif
static void input_init(void){
 mapping=NULL; maplen=0;
 // Seekable stdin can be mapped without requiring a recent glibc fstat ABI.
 off_t pos=lseek(0,0,SEEK_CUR);
 if(pos==0){
  off_t end=lseek(0,0,SEEK_END);
  if(end>=0&&lseek(0,0,SEEK_SET)==0&&end>0){
   maplen=(size_t)end;mapping=mmap(NULL,maplen,PROT_READ,MAP_PRIVATE,0,0);
   if(mapping!=MAP_FAILED){ip=mapping;ie=ip+maplen;return;}mapping=NULL;
  }
 }
 ip=ie=ib;
}
static __attribute__((noinline)) int refill(void){
 if(mapping)return 0;
 size_t rem=(size_t)(ie-ip); if(rem)memmove(ib,ip,rem);
 ssize_t r; do{r=read(0,ib+rem,INBUF-rem);}while(r<0&&errno==EINTR);
 if(r<0){failed=1;r=0;} ip=ib;ie=ib+rem+r; return r>0;
}
static inline unsigned num_slow(void){
 unsigned v=0;
 while(1){if(ip==ie&&!refill())return 0;if(*ip>32)break;++ip;}
 while(1){if(ip==ie&&!refill())break;unsigned d=(unsigned)*ip-'0';if(d>9){++ip;break;}v=v*10+d;++ip;}return v;
}
static inline unsigned num(void){
 if(__builtin_expect(ie-ip<16,0)){if(!mapping)refill();if(ie-ip<16)return num_slow();}
 const unsigned char *p=ip;while(p<ie&&*p<=32)++p;
 // Input tokens are at most 7 digits. Guard unusual long whitespace.
 if(__builtin_expect(ie-p<8,0)){ip=p;return num_slow();}

 uint64_t f;memcpy(&f,p,8);
 if((f&0x0010101010101010ull)==0x0000101010101010ull){
  f&=0x00000f0f0f0f0f0full;
  f=(f*10+(f>>8))&0x000000ff00ff00ffull;
  unsigned a=(unsigned)f&255,b=(unsigned)(f>>16)&255,c=(unsigned)(f>>32)&255;
  ip=p+7;return a*10000+b*100+c;
 }
 unsigned v=*p++-'0',d;
 while((d=(unsigned)*p++-'0')<=9)v=v*10+d;
 ip=p;return v;
}

#include <immintrin.h>
static __m128i sh[8][16];
static void init_sh(void){
 for(int a=1;a<=7;a++)for(int b=a+2;b<=a+8;b++){
   unsigned char t[16];memset(t,128,16);
   for(int i=0;i<a;i++)t[8-a+i]=i;
   for(int i=a+1;i<b;i++)t[16-b+i]=i;
   sh[a][b]=_mm_loadu_si128((void*)t);
 }
}
static inline void readpair(unsigned *u,unsigned *v){
 if(__builtin_expect(ie-ip>=16,1)){
  __m128i x=_mm_loadu_si128((void*)ip);
  unsigned m=_mm_movemask_epi8(_mm_cmpgt_epi8(_mm_set1_epi8(33),x))|65536;
  unsigned a=_tzcnt_u32(m), b=_tzcnt_u32(_blsr_u32(m));
  if(__builtin_expect(a && a<8 && b-a-2<7,1)){
   ip+=b+1;
   x=_mm_shuffle_epi8(_mm_sub_epi8(x,_mm_set1_epi8(48)),sh[a][b]);
   x=_mm_maddubs_epi16(x,_mm_set1_epi16(266));
   x=_mm_madd_epi16(x,_mm_set1_epi32(65636));
   x=_mm_packus_epi32(x,x);
   x=_mm_madd_epi16(x,_mm_set1_epi32(75536));
   *u=_mm_cvtsi128_si32(x);*v=_mm_extract_epi32(x,1);return;
  }
 }
 *u=num();*v=num();
}

// Parse four tokens together. Repeated whitespace and short buffers take the scalar path.
static inline void read4(unsigned *b){
 if(__builtin_expect(ie-ip>=32,1)){
  __m256i x=_mm256_loadu_si256((void*)ip);
  unsigned m=_mm256_movemask_epi8(_mm256_cmpgt_epi8(_mm256_set1_epi8(33),x));
  unsigned i=_tzcnt_u32(m);m=_blsr_u32(m);
  unsigned j=_tzcnt_u32(m);m=_blsr_u32(m);
  unsigned k=_tzcnt_u32(m);m=_blsr_u32(m);
  unsigned l=_tzcnt_u32(m);
  if(__builtin_expect(i-1<7 && j-i-2<7 && k-j-2<7 && l-k-2<7 && l<32,1)){
   x=_mm256_inserti128_si256(x,_mm_loadu_si128((void*)(ip+j+1)),1);
   ip+=l+1;
   __m256i sel=_mm256_set_m128i(sh[k-j-1][l-j-1],sh[i][j]);
   x=_mm256_shuffle_epi8(_mm256_sub_epi8(x,_mm256_set1_epi8(48)),sel);
   x=_mm256_maddubs_epi16(x,_mm256_set1_epi16(266));
   x=_mm256_madd_epi16(x,_mm256_set1_epi32(65636));
   __m128i y=_mm_packus_epi32(_mm256_castsi256_si128(x),_mm256_extracti128_si256(x,1));
   _mm_storeu_si128((void*)b,_mm_madd_epi16(y,_mm_set1_epi32(75536)));return;
  }
 }
 readpair(b,b+1);readpair(b+2,b+3);
}
static void flush(void){size_t n=op-ob;unsigned char *p=ob;while(n){ssize_t k=write(1,p,n);if(k<0&&errno==EINTR)continue;if(k<=0){failed=1;break;}p+=k;n-=k;}op=ob;}
static inline void pair(unsigned char *p,unsigned x){memcpy(p,digit2+x,2);}
static uint32_t hi[1001],lo[1000];
static inline void out(unsigned x,unsigned char sep){
 if(__builtin_expect(op>=ob+OUTBUF,0))flush();
 if(x>=1000 && x<1000000){
   unsigned q=x/1000,r=x-q*1000;
   unsigned a=hi[q],b=lo[r]|((unsigned)sep<<24);
   memcpy(op,&a,4);op+=a>>24;memcpy(op,&b,4);op+=4;
 }else if(x<1000){
   unsigned a=hi[x];memcpy(op,&a,4);op+=a>>24;*op++=sep;
 }else{
   unsigned q=x/10000,r=x-q*10000;
   *op++='0'+q/100;pair(op,q%100);op+=2;
   memcpy(op,digit4+r,4);op+=4;*op++=sep;
 }
}
static inline void edgeout(unsigned a,unsigned b){out(a,' ');out(b,'\n');}

static uint32_t *par,*bits,*path;
static uint64_t *state,*extra,*stack;
static unsigned cap;
static void *allocbuf(size_t size){
 void *p=NULL; if(size>=2000000)size=(size+2097151)&~2097151ull;
 if(posix_memalign(&p,size>=2000000?2097152:4096,size))_exit(2);
 if(size>=1000000)madvise(p,size,MADV_HUGEPAGE);
 return p;
}
static void release(void){free(state);free(extra);free(stack);free(path);free(bits);free(par);cap=0;}
static void reserve(unsigned n,unsigned m){
 if(n<=cap)return;
 release();cap=n+n/8+64;
 par=allocbuf(cap*4ull);bits=allocbuf(cap*4ull);
 path=allocbuf(cap*4ull);state=allocbuf(cap*8ull);
 extra=allocbuf(cap*8ull);stack=allocbuf(cap*8ull);
}
static inline unsigned logfloor(unsigned n){return 31u-(unsigned)__builtin_clz(n);}
// Upper 12 bits count incident edges. Use bits[] only for high degrees.
static inline void inc(unsigned u,unsigned v){
 unsigned w=par[u]^v;
 if(w>=0xffe00000u){
  if(w>=0xfff00000u){bits[u]++;par[u]=w;return;}
  bits[u]=1;
 }
 par[u]=w+(1u<<20);
}
static void tree_peel(unsigned n,unsigned m){
 memset(par,0,(n+1)*4ull);
 unsigned buf[512];
 for(unsigned offset=0;offset<m;offset+=256){
  unsigned cnt=m-offset<256?m-offset:256;
  for(unsigned i=0;i+1<cnt;i+=2){
    unsigned *p=buf+i*2;read4(p);
    for(unsigned j=0;j<4;j++)__builtin_prefetch(par+p[j],1,3);
  }
  if(cnt&1)readpair(buf+2*cnt-2,buf+2*cnt-1);
  for(unsigned i=0;i<cnt;i++){
   unsigned u=buf[i*2],v=buf[i*2+1];
   inc(u,v);inc(v,u);}
 }
 uint32_t *q=path;unsigned h=0,t=0;
 for(unsigned i=2;i<=n;i++){q[t]=i;t+=(par[i]>>20)==1;}
 while(h<t){unsigned u=q[h++],v=par[u]&0xfffff;unsigned w=par[v]^u;
 if(w<0xfff00000u || --bits[v]==0)w-=1u<<20;
 par[v]=w;q[t]=v;t+=((w>>20)==1)&(v!=1);}
 

}
#define ID 0xfffffu
#define LINK (1u<<20)
#define SLOT 0x1fffffu
#define VIS (1ull<<63)
#define CYCLE (1ull<<62)
// During construction, each 64-bit word stores up to three 21-bit slots.
// A full word spills into extra. Links always follow all inline neighbors.
// At most sum(max(degree-2,0)) <= n-3 spills for a cyclic simple cactus.
static inline void add(unsigned u,unsigned v,unsigned *k){
 uint64_t x=state[u];


 unsigned full=x>=(1ull<<42);
 unsigned linked=x>>62;
 extra[*k+1]=linked?x:x>>21;
 *k+=full;
 uint64_t a=*k|LINK;
 x=full?(linked?a:(a<<21)|(x&ID)):x;
 state[u]=(x<<21)|v;
}
// For a cactus with c cycles and n=2c+1, every block is a triangle.
// One additional vertex allows either a bridge or a quadrilateral.
// At degree <=2 the first two power sums fit in 21+41 bits.
// Higher degrees may wrap: subtraction restores both fields exactly.
static inline uint64_t term(unsigned x){return ((uint64_t)x<<41)+(uint64_t)x*x;}
static inline uint64_t unpack(uint64_t a){
 uint64_t sum=a>>41;
 uint64_t sq=a&((1ull<<41)-1);
 unsigned diff=(unsigned)__builtin_sqrt((double)(2*sq-sum*sum));
 return ((sum+diff)>>1)|(((sum-diff)>>1)<<20);
}
// Degrees of 255 or more use an overflow counter.
static inline void count_up(unsigned char *d,unsigned i){
 if(d[i]<254)d[i]++;
 else if(d[i]==254){d[i]=255;bits[i]=255;}
 else bits[i]++;
}
static inline unsigned count_down(unsigned char *d,unsigned i,unsigned k){
 if(d[i]!=255)return d[i]-=k;
 unsigned x=bits[i]-=k;
 if(x<255)d[i]=x;
 return x;
}
static int triangles(unsigned n,unsigned m){
 unsigned char *deg8=(unsigned char*)par;
 unsigned slack=3*(n-1)-2*m;
 memset(state,0,8ull*(n+1));memset(deg8,0,n+1);
 unsigned *q=path,h=0,t=0;

 for(unsigned offset=0;offset<m;offset+=256){
  unsigned cnt=m-offset<256?m-offset:256,buf[512];
  for(unsigned i=0;i+1<cnt;i+=2){
    unsigned *p=buf+i*2;read4(p);
    for(unsigned j=0;j<4;j++){__builtin_prefetch(state+p[j],1,3);__builtin_prefetch(deg8+p[j],1,3);}
  }
  if(cnt&1)readpair(buf+2*cnt-2,buf+2*cnt-1);
  for(unsigned i=0;i<cnt;i++){
   unsigned u=buf[i*2],v=buf[i*2+1];

   state[u]+=term(v);state[v]+=term(u);count_up(deg8,u);count_up(deg8,v);
  }
 }
 unsigned odd=(deg8[1]==255?bits[1]:deg8[1])&1;
 for(unsigned i=2;i<=n;i++){q[t]=i;t+=deg8[i]<=2;odd+=(deg8[i]==255?bits[i]:deg8[i])&1;}
 int square=slack&&!odd;
 deg8[1]=255;bits[1]=0x7fffffffu;
 while(h<t){
   if(h+16<t)__builtin_prefetch(state+q[h+16],1,3);
   unsigned u=q[h++];unsigned deg=deg8[u];if(!deg)continue;
   if(deg==1){
     unsigned v=state[u]>>41;state[u]=v;deg8[u]=0;
     state[v]-=term(u);q[t]=v;t+=count_down(deg8,v,1)==2;continue;
   }
   uint64_t a=unpack(state[u]);unsigned v=a&ID,w=a>>20;
   if(deg8[v]!=2){if(deg8[w]!=2)continue;unsigned tmp=w;w=v;v=tmp;}
   if(square && state[v]!=term(u)+term(w)){
     unsigned a=(state[v]-term(u))>>41;
     if(deg8[a]==2){
       deg8[a]=deg8[v]=deg8[u]=0;
       state[a]=v|CYCLE;state[v]=u|CYCLE;state[u]=w;
       state[w]-=term(u)+term(a);count_down(deg8,w,2);
       q[t]=w;t+=deg8[w]<=2;
     }else if(deg8[w]==2){
       deg8[w]=deg8[u]=deg8[v]=0;
       state[w]=u|CYCLE;state[u]=v|CYCLE;state[v]=a;
       state[a]-=term(v)+term(w);count_down(deg8,a,2);
       q[t]=a;t+=deg8[a]<=2;
     }else continue;
     square=0;continue;
   }
   deg8[u]=deg8[v]=0;state[u]=CYCLE|v;state[v]=w;
   state[w]-=term(u)+term(v);count_down(deg8,w,2);
   q[t]=w;t+=deg8[w]<=2;
 }
 return 1;
}

// Follow a degree-two chain. A deferred chain keeps its two end
// vertices and their outside neighbors in the low 40 bits.
// The sum in the high field is unchanged, so walking it is reversible.
static inline uint64_t follow(unsigned char *d,unsigned p,unsigned x){
 while(d[x]==0||d[x]==2){
   if(!d[x]){
     uint64_t s=state[x];
     unsigned far=s&ID;
     if(far!=x){p=far;x=(s>>20)&ID;continue;}
   }
   unsigned y=(state[x]>>41)-p;
   d[x]=0;p=x;x=y;
 }
 return ((uint64_t)p<<20)|x;
}
static inline void join(unsigned a,unsigned b,unsigned c){
 state[a]=(state[a]&(~0ull<<41))|b|((uint64_t)c<<20);
}
// Keep vertex 1 as the root. Remove a chain if it ends in a leaf or both ends meet the same vertex. Otherwise save it until one endpoint changes degree.
static void peel(unsigned n,unsigned m){
 unsigned char *d=(unsigned char*)par;
 unsigned *q=(unsigned*)stack;
 unsigned h=0,t=0;
 memset(state,0,8ull*(n+1));memset(d,0,n+1);
 for(unsigned offset=0;offset<m;offset+=256){
  unsigned cnt=m-offset<256?m-offset:256,buf[512];
  for(unsigned i=0;i+1<cnt;i+=2){
    unsigned *p=buf+i*2;read4(p);
    for(unsigned j=0;j<4;j++){__builtin_prefetch(state+p[j],1,3);__builtin_prefetch(d+p[j],1,3);}
  }
  if(cnt&1)readpair(buf+2*cnt-2,buf+2*cnt-1);
  for(unsigned i=0;i<cnt;i++){
   unsigned u=buf[i*2],v=buf[i*2+1];
   state[u]+=term(v);state[v]+=term(u);count_up(d,u);count_up(d,v);
  }
 }
 for(unsigned i=2;i<=n;i++){q[t]=i;t+=d[i]<=2;}
 d[1]=255;bits[1]=0x7fffffffu;
 while(h<t){
   if(h+16<t)__builtin_prefetch(state+q[h+16],1,3);
   unsigned u=q[h++];unsigned deg=d[u];if(!deg)continue;
   if(deg==1){
     unsigned v=state[u]>>41;
     while(d[v]<=2){
       unsigned x=(state[v]>>41)-u;
       state[u]=v;d[u]=0;u=v;v=x;
     }
     state[u]=v;d[u]=0;
     state[v]-=term(u);q[t]=v;t+=count_down(d,v,1)==2;continue;
   }
   uint64_t a=unpack(state[u]);unsigned v=a&ID,w=a>>20;
   if(d[v]>2 && d[w]>2)continue;
   if(d[v]!=2){unsigned z=v;v=w;w=z;}
   if(d[v]==2 && (state[v]>>41)==u+w){
     d[u]=d[v]=0;state[u]=CYCLE|v;state[v]=w;
     state[w]-=term(u)+term(v);q[t]=w;t+=count_down(d,w,2)<=2;
     continue;
   }
   uint64_t l=follow(d,u,v),r=follow(d,u,w);
   unsigned x=l&ID,y=r&ID,i=l>>20,j=r>>20;
   d[u]=0;
   if(x!=y){
     join(i,j,y);join(j,i,x);continue;
   }
   unsigned p=x,c=i;
   while(c!=x){
     unsigned next=(state[c]>>41)-p;
     state[c]=p|(p==x?0:CYCLE);p=c;c=next;
   }
   state[x]-=term(i)+term(j);q[t]=x;t+=count_down(d,x,2)<=2;
 }
}

// Top slot is a link only when another block follows.
static void cactus_dfs(unsigned n,unsigned m){
 if(n>=4096 && 3*(n-1)-2*m<=1){triangles(n,m);return;}
 // The crossover between chain contraction and DFS is empirical.
 if(n>=4096 && m-n>=n*34/100){peel(n,m);return;}
 memset(state,0,(n+1)*8ull);
 unsigned k=0;
 unsigned buf[512];
 for(unsigned offset=0;offset<m;offset+=256){
  unsigned cnt=m-offset<256?m-offset:256;
  for(unsigned i=0;i+1<cnt;i+=2){
    unsigned *p=buf+i*2;read4(p);
    for(unsigned j=0;j<4;j++)__builtin_prefetch(state+p[j],1,3);
  }
  if(cnt&1)readpair(buf+2*cnt-2,buf+2*cnt-1);
  for(unsigned i=0;i<cnt;i++){
   unsigned u=buf[i*2],v=buf[i*2+1];
   add(u,v,&k);add(v,u,&k);
 }
 }
 
 // A connected 2-regular graph is one cycle. Walk it from both sides.
 if(m==n && n>=4096){
   unsigned i=1;
   while(i<=n && (state[i]>>21)-1<ID)i++;
   if(i>n){
    unsigned a=state[1]&ID,b=state[1]>>21,l=1,r=1;
    for(unsigned j=1;j<n/2;j++){
     uint64_t x=state[a],y=state[b];
     unsigned na=(x&ID)^(x>>21)^l,nb=(y&ID)^(y>>21)^r;
     state[a]=l|(j>1?CYCLE:0);
     state[b]=nb|CYCLE;
     l=a;r=b;a=na;b=nb;
    }
    state[a]=l|CYCLE;
    if(a!=b)state[b]=a|CYCLE;
    return;
   }
 }
 // A visited vertex stores its depth and parent. Save only branch points.
 // The unconsumed suffix fits in 42 bits, leaving 20 for its depth.
 path[0]=0;unsigned u=1,d=1,p=0,top=0;uint64_t x=state[1];
 enter:
 path[d]=u;
 state[u]=VIS|((uint64_t)d<<20)|p;
 if(x<(1ull<<41) && p){
   unsigned v=(x&ID)^(x>>21)^p;
   if(!v)goto pop;
   uint64_t y=state[v];
   if(!(y&VIS)){d++;p=u;u=v;x=y;goto enter;}
   unsigned start=((y>>20)&ID)+2;
   for(unsigned j=start;j<=d;j++)state[path[j]]|=CYCLE;
   goto pop;
 }
 if(x>>62)__builtin_prefetch(extra+((x>>42)&ID),0,3);
 if((x>>21) && (x&ID)==p)x>>=21;
 resume: while(x){
  unsigned v=x&SLOT;
  if(v&LINK){x=extra[v&ID];continue;}
  x>>=21;
  if(v==p)continue;
  uint64_t y=state[v];
  if(!(y&VIS)){
   if(x && x!=p){
    stack[top++]=(x<<20)|d;
    __builtin_prefetch(state+(x&ID),0,3);
   }
   d++;p=u;u=v;x=y;goto enter;
  }
  // DFS in an undirected graph has no cross edges. Only an ancestor
  // closes a cycle. Exclude its first child from the marked path.
  unsigned start=((y>>20)&ID)+2;
  for(unsigned j=start;j<=d;j++)state[path[j]]|=CYCLE;
 }
 pop:
 if(top){
  uint64_t a=stack[--top];d=a&ID;x=a>>20;u=path[d];p=path[d-1];
  // Resume without re-entering the vertex.
  goto resume;
 }
 
}
static void encode(unsigned n,unsigned m){
 if(n==1){out(1,'\n');out(1,'\n');return;}
 if(n==2){(void)num();(void)num();out(2,'\n');out(2,' ');out(1,'\n');return;}

 reserve(n,m);
 unsigned groups=0;
 if(m==n-1)tree_peel(n,m);
 else{
 cactus_dfs(n,m);
 unsigned b=logfloor(n),cnt=(n-2)/b+1;
  unsigned v=2;for(unsigned g=0;g<cnt;g++){unsigned w=0,k=n-v+1;if(k>b)k=b;for(unsigned j=0;j<k;j++,v++)w|=((unsigned)(state[v]>>62)&1u)<<j;bits[g]=w;if(w)groups=g+1;}
 }
 out(n+groups,'\n');out(n,n==1?'\n':' ');
 for(unsigned i=2;i<=n;i++)out((m==n-1?par[i]:state[i])&ID,(i==n&&!groups)?'\n':' ');
 for(unsigned i=0;i<groups;i++)out(bits[i]+1,i+1==groups?'\n':' ');
}
static void decode(unsigned k){
 unsigned n=num();if(n==1){out(1,' ');out(0,'\n');return;}
 reserve(n,0);par[1]=1;unsigned ii=2;for(;ii+3<=n;ii+=4)read4(par+ii);for(;ii<n;ii+=2)readpair(par+ii,par+ii+1);if(ii==n)par[ii]=num();
 unsigned g=k-n;if(!g){out(n,' ');out(n-1,'\n');for(unsigned i=2;i<=n;i++)edgeout(i,par[i]);return;}
 unsigned b=logfloor(n),v=2,ends=0;
 for(unsigned i=0;i<g;i++){unsigned w=num()-1;while(w){unsigned j=(unsigned)__builtin_ctz(w);unsigned x=v+j;par[x]|=FLAG;par[par[x]&MASK]|=DONE;w&=w-1;}v+=b;}
 for(unsigned i=2;i<=n;i++){bits[ends]=i;ends+=(par[i]>>30)==1;}
 out(n,' ');out(n-1+ends,'\n');
 for(unsigned i=2;i<=n;i++)edgeout(i,par[i]&MASK);
 // For one cycle, only its first child is DONE without FLAG.
 if(ends==1){
  for(unsigned j=2;j<=n;j++)if((par[j]>>30)==2){edgeout(bits[0],par[j]&MASK);return;}
 }
 // Interleave independent chain walks on long cycles.
 if(ends>1 && ends<n/12){
  for(unsigned j=0;j<ends;j++)path[j]=par[bits[j]]&MASK;
  unsigned active=ends;
  while(active>=8){
   unsigned next=0;
   for(unsigned j=0;j<active;j++){
    unsigned i=bits[j],a=par[path[j]];
    if(a&FLAG){bits[next]=i;path[next++]=a&MASK;}
    else edgeout(i,a&MASK);
   }
   active=next;
  }
  for(unsigned j=0;j<active;j++){
   unsigned x=path[j];while(par[x]&FLAG)x=par[x]&MASK;
   edgeout(bits[j],par[x]&MASK);
  }
  return;
 }
 for(unsigned j=0;j<ends;j++){unsigned i=bits[j];unsigned x=par[i]&MASK;while(par[x]&FLAG)x=par[x]&MASK;edgeout(i,par[x]&MASK);}
}
__attribute__((visibility("default"))) int run_solver(void){
 init_sh();failed=0;input_init();op=ob;for(unsigned i=0;i<100;i++)digit2[i]=(uint16_t)('0'+i/10)|((uint16_t)('0'+i%10)<<8);
 
#ifdef LUT4
 for(unsigned i=0;i<10000;i++)digit4[i]=(uint32_t)digit2[i/100]|((uint32_t)digit2[i%100]<<16);
#endif
 for(unsigned i=0;i<1000;i++){
   lo[i]=digit4[i]>>8;
   unsigned skip=(i<100)+(i<10);
   hi[i]=(lo[i]>>(skip*8))|((3-skip)<<24);
 }
 while(ip==ie&&refill()){}while(ip<ie&&*ip<=32)++ip;int enc=ip<ie&&*ip=='e';while(1){if(ip==ie&&!refill())break;if(*ip<=32){++ip;break;}++ip;}
 unsigned t=num();if(enc){for(unsigned i=0;i<t;i++){unsigned n=num(),m=num();encode(n,m);}}else{for(unsigned i=0;i<t;i++)decode(num());}
 flush();if(mapping){munmap(mapping,maplen);mapping=NULL;}
 release();return failed;
}
#ifndef STANDALONE
__attribute__((constructor)) static void meteo_main(void){
 if(run_solver()!=0)_exit(1);
}
#endif
