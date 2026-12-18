// Same output as low.c, but one prime at a time with a two-pointer sweep (memory O(B)).
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  long n=atol(argv[1]), bmin=atol(argv[2]), B=atol(argv[3]), amin=atol(argv[4]), M=atol(argv[5]);
  int *lpf=calloc(B+1,sizeof(int)); long *amax=malloc((B+1)*sizeof(long)); int *pre=malloc((B+1)*sizeof(int));
  for(long i=2;i<=B;i++) if(!lpf[i]) for(long k=i;k<=B;k+=i) lpf[k]=i;
  for(long b=0;b<=B;b++) amax[b]=b;
  for(long p=2;p<=n;p++){ if(lpf[p]!=p) continue;
    long need=0,q=n; while(q){q/=p;need+=q;}
    pre[0]=0;
    for(long x=1;x<=B;x++){ int v=0; if(x>1 && lpf[x]<=n){ long y=x; while(y%p==0){y/=p;v++;} } pre[x]=pre[x-1]+v; }
    long a=1;
    for(long b=1;b<=B;b++){
      if(pre[b]<need){ amax[b]=-1; continue; }
      if(a>b) a=b;
      while(a+1<=b && pre[b]-pre[a]>=need) a++;      // sum over [a+1,b] still enough
      if(a<amax[b]) amax[b]=a;
    }
  }
  long cnt=0,best=1L<<60;
  for(long b=bmin;b<=B;b++){
    if(lpf[b]>n || amax[b]<amin) continue;
    long w=b-amax[b]; if(w<best) best=w;
    if(w<=M){ printf("%ld %ld %ld\n",b,amax[b],w); cnt++; }
  }
  fprintf(stderr,"candidates with width<=%ld: %ld; narrowest possible width: %ld\n",M,cnt,best);
}
