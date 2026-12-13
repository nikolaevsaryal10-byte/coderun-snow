// Skyline v19. GCC -O3 -march=x86-64-v3 -mtune=icelake-server -fPIC -shared, PGO.
// Define STANDALONE to build an executable.
#define STREAM 1
#define _GNU_SOURCE
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <errno.h>
#include <limits.h>
#include <immintrin.h>
typedef uint32_t u32; typedef uint64_t u64;
typedef struct {u32 l,r,h;} Rect;
typedef struct {u32 x,h;} Point;
static const unsigned char *p,*end;
static unsigned char *owned; static size_t mapped;
static int pipe_eof;
static const unsigned char *scanq; static u32 scanmask;
static void refill(void){scanq=0;scanmask=0;size_t n=end-p;memmove(owned,p,n);while(n<(1u<<20)&&!pipe_eof){ssize_t z=read(0,owned+n,(1u<<20)-n);if(z<0&&errno==EINTR)continue;if(z<=0){pipe_eof=1;break;}n+=z;}p=owned;end=p+n;}
static int input(void){struct stat st; if(!fstat(0,&st)&&S_ISREG(st.st_mode)&&st.st_size>0){off_t off=lseek(0,0,SEEK_CUR);if(off==0){void *v=mmap(0,st.st_size,PROT_READ,MAP_PRIVATE,0,0);if(v!=MAP_FAILED){p=v;end=p+st.st_size;mapped=st.st_size;return 0;}}}
#ifdef STREAM
owned=malloc(1u<<20);if(!owned)return 1;p=end=owned;pipe_eof=0;refill();return 0;
#else
size_t cap=1<<20,n=0;owned=malloc(cap+16);if(!owned)return 1;for(;;){if(n==cap){cap*=2;void *v=realloc(owned,cap+16);if(!v)return 1;owned=v;}ssize_t z=read(0,owned+n,cap-n);if(z<0&&errno==EINTR)continue;if(z<0)return 1;if(!z)break;n+=z;}memset(owned+n,0,16);p=owned;end=p+n;return 0;
#endif
}
static inline void ws(void){
#ifdef STREAM
if(__builtin_expect(end-p<64,0)&&owned&&!pipe_eof)refill();
while(p<end&&*p<=32){++p;if(__builtin_expect(end-p<64,0)&&owned&&!pipe_eof)refill();}
#else
while(p<end&&*p<=32)++p;
#endif
}
static inline u64 load8(const void *p){u64 x;memcpy(&x,p,8);return x;}
static inline void code(void){ws();for(;;){while(p<end&&*p>32)++p;if(p<end||!owned||pipe_eof)return;refill();}}
static inline u32 eight(u64 v){v&=0x0f0f0f0f0f0f0f0fULL;v=(v*10+(v>>8))&0x00ff00ff00ff00ffULL;v=(v*100+(v>>16))&0x0000ffff0000ffffULL;return (u32)((v*10000+(v>>32))&0xffffffff);}
static inline u32 num(void){ws();u32 v=0;if(end-p>=8){u64 x=load8(p);u64 m=~x&0x1010101010101010ULL;if(m){unsigned d=__builtin_ctzll(m)>>3; if(d){p+=d;return eight(x<<((8-d)*8));}return 0;}v=eight(x);p+=8;}while(p<end&&(unsigned)(*p-'0')<=9){v=v*10+*p-'0';++p;}return v;}
static unsigned char ob[1<<20];static size_t op;
static u32 hi[4295],lo[1000];
static void init_digits(void){
 for(u32 i=0;i<1000;i++){
   lo[i]=('0'+i/100)|(('0'+i/10%10)<<8)|(('0'+i%10)<<16);
   u32 skip=(i<10)+(i<100);hi[i]=(lo[i]>>(skip*8))|((3-skip)<<24);
 }
 for(u32 i=1000;i<=4294;i++)hi[i]=(48+i/1000)|(lo[i%1000]<<8);
}
static void flush(void){size_t i=0;while(i<op){ssize_t z=write(1,ob+i,op-i);if(z<0&&errno==EINTR)continue;if(z<=0)_exit(1);i+=z;}op=0;}
static inline void out(u32 x,unsigned char sep){
 if(x>=1000000){
   u32 a=x/1000000,b=x/1000,lead=hi[a];
   memcpy(ob+op,&lead,4);op+=a>=1000?4:lead>>24;
   memcpy(ob+op,lo+b-a*1000,4);op+=3;
   u32 tail=lo[x-b*1000]|((u32)sep<<24);memcpy(ob+op,&tail,4);op+=4;
 }else if(x>=1000){
   u32 a=x/1000,lead=hi[a];memcpy(ob+op,&lead,4);op+=lead>>24;
   u32 tail=lo[x-a*1000]|((u32)sep<<24);memcpy(ob+op,&tail,4);op+=4;
 }else{
   u32 lead=hi[x];memcpy(ob+op,&lead,4);op+=lead>>24;ob[op++]=sep;
 }
}
static inline void outpair(u32 x,u32 h){
 if(op+32>=sizeof ob)flush();
 out(x,32);if(!h){ob[op++]='0';ob[op++]=10;}else out(h,10);
}
static inline void push(u64*heap,u32*s,u64 key){u32 i=(*s)++;while(i){u32 j=(i-1)>>2;u64 v=heap[j];if(v>=key)break;heap[i]=v;i=j;}heap[i]=key;}
static inline void pop(u64*heap,u32*s){u32 n=--*s;if(!n)return;u64 key=heap[n];u32 i=0;while(1){u32 c=4*i+1;if(c>=n)break;u32 best=c;u64 v=heap[c];if(c+3<n){u64 a=heap[c+1],b=heap[c+2],d=heap[c+3];if(a>v){v=a;best=c+1;}if(b>v){v=b;best=c+2;}if(d>v){v=d;best=c+3;}}else for(u32 j=c+1;j<n;j++)if(heap[j]>v){v=heap[j];best=j;}if(key>=v)break;heap[i]=v;i=best;}heap[i]=key;}
// A small Pareto frontier: decreasing right ends, increasing heights.
// A dominated active interval cannot become visible at any future x.
static u32 sweep(Rect*a,u32 n,Point*pts){
    u64 small[64],*heap=0;u32 i=0,s=0,k=0,last=0;
    while(i<n||s){
        if(!s&&i<n){while(i<n){Rect v=a[i];if(i+1<n&&a[i+1].l<v.r)break;if(last!=v.h)pts[k++]=(Point){v.l,v.h};last=v.h;++i;if(i==n||a[i].l>v.r){pts[k++]=(Point){v.r,0};last=0;}}if(i==n)break;}
        u64 top=s?(heap?heap[0]:small[s-1]):0;
        u32 l=i<n?a[i].l:UINT32_MAX,r=s?(u32)top:UINT32_MAX,x=l<r?l:r;
        if(heap){while(s&&(u32)heap[0]<=x)pop(heap,&s);}else while(s&&(u32)small[s-1]<=x)--s;
        while(i<n&&a[i].l==x){Rect v=a[i++];u64 key=((u64)v.h<<32)|v.r;
            if(heap){if(s){u64 t=heap[0];if((u32)(t>>32)>=v.h&&(u32)t>=v.r)continue;if(key>=t&&v.r>=(u32)t){heap[0]=key;continue;}}push(heap,&s,key);continue;}
            if(s){u64 t=small[s-1];if((u32)(t>>32)>=v.h&&(u32)t>=v.r)continue;
                if(v.r>=(u32)t&&v.h>=(u32)(t>>32)){while(s&&(u32)small[s-1]<=v.r)--s;small[s++]=key;continue;}}
            u32 j=s;while(j&&(u32)small[j-1]<v.r)--j;
            if(j&&(u32)(small[j-1]>>32)>=v.h)continue;
            if(j&&(u32)small[j-1]==v.r)--j;
            u32 z=j;while(z<s&&(u32)(small[z]>>32)<=v.h)++z;
            if(s==64&&z==j){heap=malloc((size_t)n*8);if(!heap)exit(1);s=0;for(u32 t=0;t<64;t++)push(heap,&s,small[t]);push(heap,&s,key);continue;}
            if(z<s)memmove(small+j+1,small+z,(size_t)(s-z)*8);
            small[j]=key;s=s-z+j+1;
        }
        u32 h=s?(u32)((heap?heap[0]:small[s-1])>>32):0;
        if(h!=last){pts[k++]=(Point){x,h};last=h;}
    }free(heap);return k;
}
// A conservative lower envelope obtained from at most two witnesses per tile.
#define TILE_SHIFT 17
#define NT (1u<<(30-TILE_SHIFT))
static Rect witnesses[NT][2];
static u32 tree[2*NT],rmq[14][NT];
static void range_max(u32 l,u32 r,u32 h){for(l+=NT,r+=NT;l<r;l>>=1,r>>=1){if(l&1){if(tree[l]<h)tree[l]=h;l++;}if(r&1){--r;if(tree[r]<h)tree[r]=h;}}}
static void build_filter(Rect*a,u32 n){
    memset(witnesses,0,sizeof witnesses);memset(tree,0,sizeof tree);
    for(u32 i=0;i<n;i++){Rect v=a[i];Rect *w=witnesses[v.l>>TILE_SHIFT];if(v.h>w[0].h||(v.h==w[0].h&&v.r>w[0].r))w[0]=v;if(v.r>w[1].r||(v.r==w[1].r&&v.h>w[1].h))w[1]=v;}
    for(u32 i=0;i<NT;i++)for(u32 j=0;j<2;j++){Rect v=witnesses[i][j];u32 l=(v.l+((1u<<TILE_SHIFT)-1))>>TILE_SHIFT,r=v.r>>TILE_SHIFT;if(l<r)range_max(l,r,v.h);}
    for(u32 i=1;i<NT;i++){if(tree[i*2]<tree[i])tree[i*2]=tree[i];if(tree[i*2+1]<tree[i])tree[i*2+1]=tree[i];}
    memcpy(rmq[0],tree+NT,sizeof rmq[0]);
    for(u32 j=1;j<14;j++){u32 half=1u<<(j-1),len=half*2;for(u32 i=0;i+len<=NT;i++){u32 x=rmq[j-1][i],y=rmq[j-1][i+half];rmq[j][i]=x<y?x:y;}}
 }
static inline int hidden(Rect v){
    u32 l=v.l>>TILE_SHIFT,r=(v.r-1)>>TILE_SHIFT;
    if(v.h>=rmq[0][l]||v.h>=rmq[0][r])return 0;
    u32 len=r-l+1,j=31-__builtin_clz(len);
    return v.h<rmq[j][l]&&v.h<rmq[j][r+1-(1u<<j)];
}
static u32 filter_rect(Rect*a,u32 n){build_filter(a,n);u32 k=0;for(u32 i=0;i<n;i++){Rect v=a[i];if(!hidden(v))a[k++]=v;}return k;}
static int direct_disjoint(Rect*a,u32 n){
 if(!n)return 0;
 u32 k=2,prevR=a[0].r,prevH=a[0].h;
 for(u32 i=1;i<n;i++){
 Rect v=a[i];if(v.l<prevR)return 0;
 k+=(v.l>prevR)?2:(v.h!=prevH);prevR=v.r;prevH=v.h;
 }
 init_digits();out(k,10);prevR=a[0].r;prevH=a[0].h;outpair(a[0].l,prevH);
 for(u32 i=1;i<n;i++){Rect v=a[i];if(v.l>prevR){outpair(prevR,0);outpair(v.l,v.h);}else if(v.h!=prevH)outpair(v.l,v.h);prevR=v.r;prevH=v.h;}
 outpair(prevR,0);flush();return 1;
}
static const u64 ms[]={0,0,0xf00000000000000ULL,0xf0f000000000000ULL,0xf0f0f0000000000ULL,0xf0f0f0f00000000ULL,0xf0f0f0f0f000000ULL,0xf0f0f0f0f0f0000ULL,0xf0f0f0f0f0f0f00ULL,0xf0f0f0f0f0f0f0fULL,0xf0f0f0f0f0f0f0fULL};
// AVX2 parses the final eight digits of three fields in parallel.
static inline Rect readrect(void){
 const unsigned char*q=p;
 if(end-q>=64){
   __m256i sp=_mm256_set1_epi8(33);
   u64 m=(u32)_mm256_movemask_epi8(_mm256_cmpgt_epi8(sp,_mm256_loadu_si256((void*)q)))|
      ((u64)(u32)_mm256_movemask_epi8(_mm256_cmpgt_epi8(sp,_mm256_loadu_si256((void*)(q+32))))<<32);
   unsigned a=_tzcnt_u64(m);m=_blsr_u64(m);
   unsigned b=_tzcnt_u64(m);m=_blsr_u64(m);
   unsigned c=_tzcnt_u64(m);m=_blsr_u64(m);
   unsigned d=_tzcnt_u64(m);
   if(a && b>=9 && b-a-2<9 && c-b-2<9 && d-c-2<9 && d<64){
     p=q+d+1;
     __m256i x=_mm256_set_epi64x(0,load8(q+d-8),load8(q+c-8),load8(q+b-8));
     __m256i mask=_mm256_set_epi64x(0,ms[d-c],ms[c-b],ms[b-a]);
     x=_mm256_and_si256(x,mask);
     x=_mm256_maddubs_epi16(x,_mm256_set1_epi16(266));
     x=_mm256_madd_epi16(x,_mm256_set1_epi32(65636));
     __m128i y=_mm_packus_epi32(_mm256_castsi256_si128(x),_mm256_extracti128_si256(x,1));
     y=_mm_madd_epi16(y,_mm_set1_epi32(75536));
     return (Rect){(q[b-9]&-(b-a==10)&15)*100000000u+_mm_cvtsi128_si32(y),(q[c-9]&-(c-b==10)&15)*100000000u+_mm_extract_epi32(y,1),(q[d-9]&-(d-c==10)&15)*100000000u+_mm_extract_epi32(y,2)};
   }
 }
 code();u32 l=num(),r=num(),h=num();if(p<end)p++;return (Rect){l,r,h};
}
#define SHIFT 20
#define NBU (1u<<(30-SHIFT))
#define BLOCK 512
typedef struct Page{struct Page*next;u32 n;Rect a[BLOCK];}Page;
static Page *head[NBU],*tail[NBU],*mem;static Rect *cur[NBU],*lim[NBU];
static u32 size[NBU],used;
static void *allocbig(size_t n){
 void*t=mmap(0,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
 if(t==MAP_FAILED)_exit(1);madvise(t,n,MADV_HUGEPAGE);return t;
}
static inline void add(Rect v){
 u32 j=v.l>>SHIFT;Rect*dst=cur[j];
 if(dst==lim[j]){Page*b=tail[j];
   Page*t=mem+used++;if(b)b->next=t;else head[j]=t;
   if(b)b->n=BLOCK;tail[j]=t;dst=t->a;lim[j]=dst+BLOCK;
 }
 *dst=v;cur[j]=dst+1;
}
static u32 threshold;
static int cmpu(const void*a,const void*b){u32 x=*(u32*)a,y=*(u32*)b;return (x>y)-(x<y);}
// Only remove an interval when a union of taller intervals covers it.
// Round their left endpoints up and the query start down.
static void prune(u32 j){
 u32 reach[2049]={0};u32 base=j<<SHIFT;
 for(Page*b=head[j];b;b=b->next)for(u32 i=0;i<b->n;i++){
  Rect v=b->a[i];unsigned x=(v.l-base+511)>>9;
  u32 y=v.h>=threshold?v.r:0;
  if(reach[x]<y)reach[x]=y;
 }
 u32 r=0;
 for(unsigned i=0;i<2048;i++){
   
   if(reach[i]>r)r=reach[i];
   reach[i]=r;
 }
 for(unsigned i=2047;i>0;i--)if(reach[i-1]>=base+i*512 && reach[i]>reach[i-1])reach[i-1]=reach[i];
 for(Page*b=head[j];b;b=b->next){
   u32 k=0;
   for(u32 i=0;i<b->n;i++){
    Rect v=b->a[i];b->a[k]=v;k+=(v.h>=threshold)|(v.r>reach[(v.l-base)>>9]);
   }
   b->n=k;
 }
}
// Distribute on the upper ten bits at input, then sort each bucket locally.
static Rect *sortall(u32 *nn){u32 n=*nn;
 Rect*a=allocbig((size_t)n*12);u32 max=0;
 for(unsigned j=0;j<NBU;j++)if(head[j]){tail[j]->n=cur[j]-tail[j]->a;for(Page*b=head[j];b;b=b->next)size[j]+=b->n;if(size[j]>max)max=size[j];}
 Rect*tmp=allocbig((size_t)max*12+16);
 u32 k=0;
 for(u32 j=0;j<NBU;j++){
  if(!head[j])continue;
  if(threshold)prune(j);
  u32 c0[1024]={0},c1[1024]={0},prev=0;int sorted=1;
  for(Page*b=head[j];b;b=b->next)for(u32 i=0;i<b->n;i++){
    u32 l=b->a[i].l;c0[l&1023]++;c1[(l>>10)&1023]++;sorted&=l>=prev;prev=l;
  }
  if(sorted){for(Page*b=head[j];b;b=b->next){memcpy(a+k,b->a,12*b->n);k+=b->n;}continue;}
  // Integer grids with unique consecutive starts can be placed directly.
  if(size[j]>16384 && !threshold){
    u32 min=UINT_MAX,max=0;
    for(Page*b=head[j];b;b=b->next)for(u32 i=0;i<b->n;i++){
      u32 x=b->a[i].l;if(x<min)min=x;if(x>max)max=x;
    }
    if(max-min+1==size[j]){
      int ok=1;
      for(Page*b=head[j];b;b=b->next)for(u32 i=0;i<b->n;i++){
        Rect v=b->a[i];Rect*t=a+k+(v.l-min);ok&=!t->r;*t=v;
      }
      if(ok){k+=size[j];continue;}
    }
  }
  u32 s=0,t=k;
  for(int i=0;i<1024;i++){u32 x=c0[i],y=c1[i];c0[i]=s;c1[i]=t;s+=x;t+=y;}
  for(Page*b=head[j];b;b=b->next)for(u32 i=0;i<b->n;i++){Rect v=b->a[i];tmp[c0[v.l&1023]++]=v;}
  for(u32 i=0;i<s;i++){Rect v=tmp[i];a[c1[(v.l>>10)&1023]++]=v;}
  k=t;
 }
 *nn=k;munmap(tmp,(size_t)max*12+16);return a;
}
// If right endpoints are also ordered, pending maxima form a deque.
static u32 deep(Rect*a,u32 n,Point*pts){
 // Strictly nested levels can be emitted in opposite orders, without a heap.
 int decreasing=1,increasing=1;
 for(u32 i=1;i<n;i++){
   decreasing&=a[i].r<=a[i-1].r;
   increasing&=a[i].r>=a[i-1].r;
 }
 if(decreasing){
   u32 top=0,k=0,last=0;
   for(u32 i=0;i<n;i++){
     Rect v=a[i];
     if(v.h<=last)continue;
     if(k&&pts[k-1].x==v.l)--k;
     pts[k++]=(Point){v.l,v.h};last=v.h;
     if(top&&a[top-1].r==v.r)--top;
     a[top++]=v;
   }
   while(top){--top;pts[k++]=(Point){a[top].r,top?a[top-1].h:0};}
   return k;
 }
 if(!increasing)return sweep(a,n,pts);
 u32 *q=allocbig((size_t)n*4);u32 first=0,t=0,k=0,last=0;
 for(u32 i=0;i<n;){
   u32 x=a[i].l;
   while(first<t&&a[q[first]].r<=x){
     u32 r=a[q[first++]].r;
     while(first<t&&a[q[first]].r==r)first++;
     if(r<x){last=first<t?a[q[first]].h:0;pts[k++]=(Point){r,last};}
   }
   do{
     while(t>first&&a[q[t-1]].h<=a[i].h)--t;
     q[t++]=i++;
   }while(i<n&&a[i].l==x);
   u32 h=a[q[first]].h;
   if(last!=h){last=h;pts[k++]=(Point){x,h};}
 }
 while(first<t){
   u32 r=a[q[first++]].r;while(first<t&&a[q[first]].r==r)first++;
   pts[k++]=(Point){r,first<t?a[q[first]].h:0};
 }
 return k;
}

static u32 skyline(Rect*a,u32 n,Point*pts){
 u32 k=0,last=0;
 // Active candidates ordered by decreasing right endpoint.
 Rect st[130];u32 s=0;
 st[0]=(Rect){0,UINT_MAX,0};
 for(u32 i=0;i<n;i++){
   Rect v=a[i];
   while(st[s].r<=v.l){
     u32 x=st[s--].r;
     if(x<v.l){last=st[s].h;pts[k++]=(Point){x,last};}
   }
   if(v.h>=st[s].h){
     while(st[s].r<=v.r)--s;
     if(v.h!=st[s].h){
       if(s==128)return deep(a,n,pts);
       st[++s]=v;
     }
   }else if(v.r>st[s].r){
     u32 j=s-1;while(st[j].r<v.r)--j;
     if(st[j].h<v.h){
       if(st[j].r==v.r)--j;
       u32 z=j+1;while(st[z].h<=v.h)++z;
       u32 rem=s+1-z;
       if(j+1+rem>128)return deep(a,n,pts);
       if(z!=j+2)memmove(st+j+2,st+z,rem*sizeof(Rect));
       st[j+1]=v;s=j+1+rem;
     }
   }
   // Emit only after every start at this coordinate has been processed.
   if(st[s].h!=last && (i+1==n || a[i+1].l!=v.l)){
     last=st[s].h;
     pts[k++]=(Point){v.l,last};
   }
 }
 while(s){u32 x=st[s--].r;pts[k++]=(Point){x,st[s].h};}
 return k;
}

#ifdef PROF
#include <stdio.h>
#include <time.h>
#define T fprintf(stderr,"%d ",(int)(clock()/1000))
#else
#define T
#endif
int run_solver(void){
 if(input())return 1;const unsigned char*base=p,*released=p;
 u32 n=num();if(!n)return 0;ws();
 size_t bytes=(n/BLOCK+NBU+1)*sizeof(Page);
 mem=allocbig(bytes);
 u32 keep=0;int dense=0;u64 width=0;
 Rect sample[32768];
 for(u32 i=0;i<n;i++){
   Rect v=readrect();
   if(i<32768){sample[i]=v;width+=v.r-v.l;}
   if(i==32767&&width>32768ull*200000){
     build_filter(sample,32768);unsigned hidden_count=0;
     for(unsigned j=0;j<32768;j++)hidden_count+=hidden(sample[j]);
     dense=hidden_count>8192;
   }
   if(!dense||!hidden(v)){add(v);keep++;}
   if(mapped&&(i&65535)==65535){const unsigned char*t=(void*)((uintptr_t)p&~4095ull);madvise((void*)released,t-released,MADV_DONTNEED);released=t;}
 }
 if(mapped)munmap((void*)base,mapped);free(owned);T;
 if(n>=100000&&width>32768ull*1400&&keep>=n/2&&width<=32768ull*200000){
   u32 h[4096];for(int i=0;i<4096;i++)h[i]=sample[i].h;
   qsort(h,4096,4,cmpu);
   threshold=h[width>=32768ull*15000?3920:width>=32768ull*6500?3650:width>=32768ull*3000?3200:2500];
 }
 n=keep;Rect*a=sortall(&n);munmap(mem,bytes);T;
 if(direct_disjoint(a,n))return 0;
 Point*pts=allocbig((size_t)n*16);u32 k=skyline(a,n,pts);T;
 init_digits();out(k,10);for(u32 i=0;i<k;i++)outpair(pts[i].x,pts[i].h);flush();T;return 0;
}
#ifdef STANDALONE
int main(){return run_solver();}
#else
__attribute__((constructor)) static void start_solver(void){if(run_solver())_exit(1);}
#endif
