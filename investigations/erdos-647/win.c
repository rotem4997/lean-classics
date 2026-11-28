// n with tau(n-j) <= j+2 for j=1..J (window condition), n in (30, N]; print forms of n-j
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64;
int main(int c,char**v){ u64 N=strtod(v[1],0); int J=atoi(v[2]); u64 W=1<<24; uint16_t *t=malloc((W+64)*2);
  u64 cnt=0, bad24=0;
  for(u64 L=1; L<=N; L+=W){ u64 R=L+W+J; if(R>N+1+J) R=N+1+J;
    for(u64 i=0;i<R-L;i++) t[i]=0;
    u64 s=(u64)sqrtl((long double)R)+1;
    for(u64 d=1; d<=s; d++){ u64 d2=d*d; if(d2>=R) break; u64 st=(L+d-1)/d*d; if(st<d2) st=d2; for(u64 m=st;m<R;m+=d) t[m-L]+=(m==d2)?1:2; }
    u64 hi=L+W; if(hi>N+1) hi=N+1;
    for(u64 n=(L>31?L:31); n<hi; n++){ if(n<L+J) continue; int ok=1; for(int j=1;j<=J;j++) if(t[n-j-L]>j+2){ok=0;break;}
      if(ok){ cnt++; if(n%24) bad24++; if(cnt<=12){ printf("n=%llu n%%24=%llu tau(n-j):",n,n%24); for(int j=1;j<=J;j++) printf(" %d",t[n-j-L]); printf("\n"); } } } }
  fprintf(stderr,"N=%llu J=%d: window-admissible n in (30,N]: %llu, not divisible by 24: %llu\n",N,J,cnt,bad24); }
