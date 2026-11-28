// Erdős #647: find n > 24 with max_{m<n} (m + tau(m)) <= n + 2.
// g(n) := max_{m<n}(m+tau(m)) - n satisfies g(n+1) = max(g(n)-1, tau(n)-1). Want g(n) <= 2.
// tau by segmented sieve.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64;
int main(int c,char**v){ u64 N=strtod(v[1],0); u64 W=1<<24; uint16_t *t=malloc(W*2);
  long long g; // g(1): max over m<1 of empty -> use m=0 term: 0+tau(0)=0 -> g(1) = -1
  g=-1; u64 hits=0;
  for(u64 L=1; L<=N; L+=W){ u64 R=L+W; if(R>N+1) R=N+1;
    for(u64 i=0;i<R-L;i++) t[i]=0;
    u64 s=(u64)sqrtl((long double)R)+1;
    for(u64 d=1; d<=s; d++){ u64 d2=d*d; if(d2>=R) break;
      u64 start = (L+d-1)/d*d; if(start<d2) start=d2;
      for(u64 m=start; m<R; m+=d){ t[m-L]+= (m==d2)?1:2; } }
    for(u64 n=L;n<R;n++){ // here g = g(n); check then advance
      if(n>24 && g<=2){ hits++; printf("HIT n=%llu g=%lld\n",n,g); fflush(stdout); }
      long long a=g-1, b=(long long)t[n-L]-1; g = a>b? a:b; } }
  fprintf(stderr,"checked 25..%llu: hits %llu\n",N,hits); }
