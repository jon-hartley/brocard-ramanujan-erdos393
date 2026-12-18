#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int isprime(uint64_t m){ if(m<2)return 0; for(uint64_t i=2;i*i<=m;i++) if(m%i==0) return 0; return 1;}
int main(int argc,char**argv){ // N, then offsets
  int N=atoi(argv[1]); int t=argc-2; int off[16]; for(int i=0;i<t;i++) off[i]=atoi(argv[2+i]);
  char*alive=malloc(N+1); memset(alive,1,N+1); alive[0]=0;
  int found=0; uint64_t p=N+1; int used=0; long left=N;
  while(left>0 && used<400){ while(!isprime(p)) p++;
    char*I=calloc(p,1); for(uint64_t a=0;a<p;a++){uint64_t g=1; for(int i=0;i<t;i++) g=g*((a+off[i])%p)%p; I[g]=1;}
    uint64_t f=1; left=0; for(int n=1;n<=N;n++){ f=f*n%p; if(alive[n]&&!I[f]) alive[n]=0; left+=alive[n]; }
    free(I); p++; used++;
    // stop when survivors stable small: keep going until survivors unchanged for 40 primes
    static long prev=-1; static int stable=0; if(left==prev) stable++; else stable=0; prev=left; if(stable>=40) break; }
  printf("primes %d survivors:",used); for(int n=1;n<=N;n++) if(alive[n]) printf(" %d",n); printf("\n");
}
