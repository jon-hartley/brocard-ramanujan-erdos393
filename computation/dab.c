#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define NMAX 60000
#define AMAX 10000
#define NP 64
int isprime(int m){for(int i=2;i*i<=m;i++)if(m%i==0)return 0;return m>1;}
int main(){int ps[NP];int c=0;for(int p=NMAX+1;c<NP;p++)if(isprime(p))ps[c++]=p;
 static int f[NP][NMAX+1]; static int a2[NP][AMAX+1]; char*qr[NP];
 for(int i=0;i<NP;i++){int p=ps[i];qr[i]=calloc(p,1);for(long x=0;x<p;x++)qr[i][x*x%p]=1;
  f[i][0]=1;for(int n=1;n<=NMAX;n++)f[i][n]=(long)f[i][n-1]*n%p;
  for(long a=0;a<=AMAX;a++)a2[i][a]=a*a%p;}
 long pairs=0,surv=0;
 for(int n=1;n<NMAX;n++){int amin=(n<8040)?1:(n/6+1);
  for(int a=amin;a<=AMAX;a++){pairs++;int ok=1;
   for(int i=0;i<NP;i++){int p=ps[i];int v=f[i][n]+a2[i][a];if(v>=p)v-=p;if(!qr[i][v]){ok=0;break;}}
   if(ok){surv++;printf("%d %d\n",n,a);}}}
 fprintf(stderr,"pairs %ld survivors %ld\n",pairs,surv);}
