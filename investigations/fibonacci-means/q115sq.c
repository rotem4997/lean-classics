// odd n = k^2 - 1 (k even, k = 0 mod 30): test sum_{i<=n} i^2 | sum_{i<=n} F_i^3
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 M;
static inline u64 mm(u64 a,u64 b){return (u128)a*b%M;}
static u64 fibm(u64 k){ if(!k) return 0; u64 a=0,b=1%M; for(int i=63-__builtin_clzll(k);i>=0;i--){ u64 c=mm(a,(2*b%M+M-a)%M), d=(mm(a,a)+mm(b,b))%M; if((k>>i)&1){a=d;b=(c+d)%M;} else {a=c;b=d;} } return a;}
static int divS(u64 n,u64 m){ if(m==1) return 1; M=10*m; u64 x=fibm(3*n+2), y=fibm(n-1); u64 num=(x+(u128)6*y%M+5)%M; return num==0; }
int main(int c,char**v){ u64 K0=strtod(v[1],0), K1=strtod(v[2],0); u64 hits=0, t=0;
  for(u64 k=K0-K0%30; k<K1; k+=30){ if(k==0) continue; u64 n=k*k-1;
    u64 a=n, b=(n+1)/2, cc=2*n+1;
    if(a%3==0) a/=3; else if(b%3==0) b/=3; else cc/=3;
    t++;
    if(!divS(n,b)) continue;      // (n+1)/2 = k^2/2: smooth, likely passes
    if(!divS(n,a)) continue;
    if(!divS(n,cc)) continue;
    hits++; printf("ODD HIT n=%llu (k=%llu)\n",n,k); fflush(stdout); }
  fprintf(stderr,"k in [%llu,%llu) step 30: tested %llu, hits %llu\n",K0,K1,t,hits); }
