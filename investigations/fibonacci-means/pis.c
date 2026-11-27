// Pisano periods pi(p) for primes p <= B (p != 2,5). Output: p pi(p)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 M;
static inline u64 mm(u64 a,u64 b){return (u128)a*b%M;}
static void fib2(u64 k,u64*f,u64*g){u64 a=0,b=1%M; if(k){for(int i=63-__builtin_clzll(k);i>=0;i--){ u64 c=mm(a,(2*b%M+M-a)%M), d=(mm(a,a)+mm(b,b))%M; if((k>>i)&1){a=d;b=(c+d)%M;} else {a=c;b=d;} }} *f=a;*g=b;}
static int per(u64 d){u64 f,g; fib2(d,&f,&g); return f==0&&g==1;}
int main(int c,char**v){ u64 B=strtod(v[1],0); u64 S=2*B+4; uint32_t*spf=calloc(S+1,4);
  for(u64 i=2;i<=S;i++) if(!spf[i]) for(u64 j=i;j<=S;j+=i) if(!spf[j]) spf[j]=i;
  for(u64 p=7;p<=B;p++){ if(spf[p]!=p) continue; M=p; u64 N=(p%5==1||p%5==4)? p-1 : 2*(p+1);
    u64 d=N, t=N; while(t>1){ u64 r=spf[t]; while(t%r==0) t/=r; while(d%r==0 && per(d/r)) d/=r; }
    printf("%llu %llu\n",p,d); } }
