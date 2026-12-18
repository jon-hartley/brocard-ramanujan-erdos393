// Sieve n in [n0,N]: does n! = g(a) or -n! = g(a) have a solution mod p, g(a)=a(a+1)(a+s)?
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
typedef unsigned __int128 u128;
static int isprime(uint64_t m){ if(m<2)return 0; for(uint64_t i=2;i*i<=m;i++) if(m%i==0) return 0; return 1;}
static inline uint64_t mulmod(uint64_t a,uint64_t b,uint64_t p,uint64_t mu){ // a,b<p<2^32
  uint64_t x=a*b; uint64_t q=(uint64_t)(((u128)x*mu)>>64); uint64_t r=x-q*p; if(r>=p) r-=p; return r;}
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[1],0,10), n0=strtoull(argv[2],0,10); int o1=atoi(argv[3]), o2=atoi(argv[4]); int maxp=atoi(argv[5]);
  uint64_t W=(N>>6)+1;
  uint64_t *S1=malloc(W*8),*S2=malloc(W*8);
  memset(S1,0,W*8); memset(S2,0,W*8);
  for(uint64_t n=n0;n<=N;n++){S1[n>>6]|=1ULL<<(n&63); S2[n>>6]|=1ULL<<(n&63);}
  uint64_t ps[4096]; int np=0; for(uint64_t p=N+1; np<maxp; p++) if(isprime(p)) ps[np++]=p;
  volatile int done=0;
  #pragma omp parallel for schedule(dynamic,1)
  for(int k=0;k<np;k++){
    if(done) continue;
    uint64_t p=ps[k]; uint64_t mu=(uint64_t)(((u128)1<<64)/p);
    uint64_t IW=(p>>6)+1; uint64_t *I=calloc(IW,8);
    for(uint64_t a=0;a<p;a++){ uint64_t g=mulmod(mulmod(a,(a+o1)%p,p,mu),(a+o2)%p,p,mu); I[g>>6]|=1ULL<<(g&63);}
    uint64_t f=1, img=0; for(uint64_t w=0;w<IW;w++) img+=__builtin_popcountll(I[w]);
    for(uint64_t n=1;n<=N;n++){ f=mulmod(f,n,p,mu);
      uint64_t w=n>>6, b=1ULL<<(n&63);
      if((S1[w]|S2[w])&b){
        if((S1[w]&b) && !((I[f>>6]>>(f&63))&1)) __atomic_fetch_and(&S1[w],~b,__ATOMIC_RELAXED);
        uint64_t g=(p-f)%p;
        if((S2[w]&b) && !((I[g>>6]>>(g&63))&1)) __atomic_fetch_and(&S2[w],~b,__ATOMIC_RELAXED);
      }}
    free(I);
    uint64_t c1=0,c2=0; for(uint64_t w=0;w<W;w++){c1+=__builtin_popcountll(S1[w]);c2+=__builtin_popcountll(S2[w]);}
    #pragma omp critical
    { printf("prime %d p=%llu image %.4f survivors eq1 %llu eq2 %llu\n",k,(unsigned long long)p,(double)img/p,(unsigned long long)c1,(unsigned long long)c2); fflush(stdout);
      if(c1==0&&c2==0) done=1; }
  }
  for(uint64_t n=0;n<=N;n++){ if((S1[n>>6]>>(n&63))&1) printf("SURV1 %llu\n",(unsigned long long)n); if((S2[n>>6]>>(n&63))&1) printf("SURV2 %llu\n",(unsigned long long)n);}
}
