#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 M;
static inline u64 mm(u64 a,u64 b){return (u128)a*b%M;}
static void fib(u64 k,u64*f,u64*g){ /* f=F_k,g=F_{k+1} mod M */
  u64 a=0,b=1%M; for(int i=63;i>=0;i--){ u64 c=mm(a,(2*b%M+M-a)%M), d=(mm(a,a)+mm(b,b))%M; a=c;b=d; if((k>>i)&1){u64 t=(a+b)%M;a=b;b=t;} } *f=a;*g=b;}
static int inA(u64 n){ M=n; u64 f,g; fib(n+2,&f,&g); return f==1%n; }
int main(int c,char**v){ u64 lo=strtoull(v[1],0,10), hi=strtod(v[2],0); u64 ea=0,pr=0;
  for(u64 e=lo+(lo&1); e<=hi; e+=2){ if(!inA(e)) continue; ea++;
    if(inA(e+1)){pr++; printf("EVEN-ODD %llu (e%%24=%llu)\n",e,e%24); fflush(stdout);} }
  fprintf(stderr,"range %llu..%llu even-in-A %llu even-odd pairs %llu\n",lo,hi,ea,pr); }
