// n with D=n(n+1)(2n+1)/6 dividing S=sum_{i<=n}F_i^3 = (F_{3n+2} + (-1)^{n+1} 6 F_{n-1} + 5)/10
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 M;
static inline u64 mm(u64 a,u64 b){return (u128)a*b%M;}
static u64 fibm(u64 k){ if(!k) return 0; u64 a=0,b=1%M; for(int i=63-__builtin_clzll(k);i>=0;i--){ u64 c=mm(a,(2*b%M+M-a)%M), d=(mm(a,a)+mm(b,b))%M; if((k>>i)&1){a=d;b=(c+d)%M;} else {a=c;b=d;} } return a;}
int main(int c,char**v){ u64 N=strtod(v[1],0); u64 cnt=0, cn=0,cn1=0,c2n1=0;
  for(u64 n=2;n<=N;n++){ u64 D=n*(n+1)/2; D = (D%3==0)? D/3*(2*n+1) : D*((2*n+1)/3);
    M=10*D; u64 x=fibm(3*n+2); u64 y=fibm(n-1); u64 t=(6*y)%M;
    u64 num = (n%2)? (x+t+5)%M : (x+M-t+5)%M;   // (-1)^{n+1}: n odd -> +, n even -> -
    if(num==0){cnt++; printf("HIT %llu\n",n); fflush(stdout);} }
  fprintf(stderr,"n<=%llu hits %llu\n",N,cnt); }
