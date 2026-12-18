// Same output as low.c/low2.c. Phase 1: two-pointer sweep for primes <= 50.
// Phase 2: for each surviving top b, each larger prime p: walk down the smooth multiples of p.
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  long n=atol(argv[1]), bmin=atol(argv[2]), B=atol(argv[3]), amin=atol(argv[4]), M=atol(argv[5]);
  int *lpf=calloc(B+1,sizeof(int)); int *amax=malloc((B+1)*sizeof(int)); int *pre=malloc((B+1)*sizeof(int));
  for(long i=2;i<=B;i++) if(!lpf[i]) for(long k=i;k<=B;k+=i) lpf[k]=i;
  // largest prime factor <= n check: x is n-smooth iff its largest prime factor <= n
  // compute via repeated division by lpf (only when needed)
  #define SMOOTH(x) smooth_(x,lpf,n)
  for(long b=0;b<=B;b++) amax[b]=(int)b;
  for(long p=2;p<=n && p<=50;p++){ if(lpf[p]!=p) continue;
    long need=0,q=n; while(q){q/=p;need+=q;}
    pre[0]=0;
    for(long x=1;x<=B;x++){ int v=0;
      if(x>1 && x%p==0){ long y=x; int big=0; while(y>1){ long r=lpf[y]; if(r>n){big=1;break;} y/=r; }
        if(!big){ y=x; while(y%p==0){y/=p;v++;} } }
      pre[x]=pre[x-1]+v; }
    long a=1;
    for(long b=1;b<=B;b++){
      if(pre[b]<need){ amax[b]=-1; continue; }
      if(a>b) a=b;
      while(a+1<=b && pre[b]-pre[a]>=need) a++;
      if(amax[b]>=0 && a<amax[b]) amax[b]=(int)a;
    }
  }
  long cnt=0,best=1L<<60, alive=0;
  for(long b=bmin;b<=B;b++){
    // b must be n-smooth
    { long y=b; int big=0; while(y>1){ long r=lpf[y]; if(r>n){big=1;break;} y/=r; } if(big) continue; }
    long L = b-M; if(L<amin) L=amin;
    if(amax[b]<L) continue;
    alive++;
    long am=amax[b]; int dead=0;
    for(long p=51;p<=n && !dead;p++){ if(lpf[p]!=p) continue;
      long need=0,q=n; while(q){q/=p;need+=q;}
      long s=0, x=(b/p)*p, ap=-1;
      for(; x>=L && x>0; x-=p){
        long y=x; int big=0; while(y>1){ long r=lpf[y]; if(r>n){big=1;break;} y/=r; }
        if(big) continue;
        y=x; while(y%p==0){y/=p;s++;}
        if(s>=need){ ap=x; break; }
      }
      if(ap<0){ dead=1; break; }
      if(ap<am) am=ap;
      if(am<L) dead=1;
    }
    if(dead) continue;
    long w=b-am; if(w<best) best=w;
    if(w<=M){ printf("%ld %ld %ld\n",b,am,w); cnt++; }
  }
  fprintf(stderr,"tops surviving primes<=50: %ld; candidates with width<=%ld: %ld; narrowest: %ld\n",alive,M,cnt,best);
}
