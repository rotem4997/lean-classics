#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 M;
static inline u64 mm(u64 a,u64 b){return (u128)a*b%M;}
static u64 fibm(u64 k){u64 a=0,b=1%M; for(int i=63-__builtin_clzll(k);i>=0;i--){ u64 c=mm(a,(2*b%M+M-a)%M), d=(mm(a,a)+mm(b,b))%M; if((k>>i)&1){a=d;b=(c+d)%M;} else {a=c;b=d;} } return a;}
static int inA(u64 n){ M=n; return fibm(n+2)==1%n; }
int main(){ double xs[]={1e8,1e10,1e12,1e14,1e16,1e18}; 
  for(int i=0;i<6;i++){ u64 X=(u64)xs[i]; X-=X%24; u64 hit=0,N=2000000; for(u64 j=0;j<N;j++) hit+=inA(X+24*j);
    printf("X=%.0e  P(e in A | e=0 mod 24) = %.2e\n",xs[i],(double)hit/N); fflush(stdout);} }
