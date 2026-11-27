#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 M;
static inline u64 mm(u64 a,u64 b){return (u128)a*b%M;}
static void fib(u64 k,u64*f,u64*g){u64 a=0,b=1%M; for(int i=63;i>=0;i--){ u64 c=mm(a,(2*b%M+M-a)%M), d=(mm(a,a)+mm(b,b))%M; a=c;b=d; if((k>>i)&1){u64 t=(a+b)%M;a=b;b=t;} } *f=a;*g=b;}
static int inA(u64 n){ M=n; u64 f,g; fib(n+2,&f,&g); return f==1%n; }
int main(int c,char**v){ u64 r=atoll(v[1]), L=atoll(v[2]), N=strtod(v[3],0); u64 cnt=0;
  for(u64 n=r; n<=N; n+=L) if(n>1 && inA(n)){cnt++; printf("%llu\n",n); fflush(stdout);}
  fprintf(stderr,"class %llu mod %llu up to %llu: %llu members\n",r,L,N,cnt); }
