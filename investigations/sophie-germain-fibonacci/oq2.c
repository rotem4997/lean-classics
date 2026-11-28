// OQ2 of arXiv:2604.17847: find primes q (odd, q != 5) and primes p = k q + 1 (k >= 2) with z(p) | pi(q).
// Scan all primes p <= B. For each odd prime q | p-1, q != 5, cheap filter z(p) | (q-1) or z(p) | 2(q+1),
// then compute pi(q) exactly and test z(p) | pi(q). Report k (k = 2 expected).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 M;
static inline u64 mm(u64 a,u64 b){return (u128)a*b%M;}
static void fib2(u64 k,u64*f,u64*g){u64 a=0,b=1%M; if(k){for(int i=63-__builtin_clzll(k);i>=0;i--){ u64 c=mm(a,(2*b%M+M-a)%M), d=(mm(a,a)+mm(b,b))%M; if((k>>i)&1){a=d;b=(c+d)%M;} else {a=c;b=d;} }} *f=a;*g=b;}
static uint32_t *spf; static u64 S;
static int isz(u64 d){u64 f,g; fib2(d,&f,&g); return f==0;}
static int isper(u64 d){u64 f,g; fib2(d,&f,&g); return f==0&&g==1;}
static u64 reduce(u64 N,int (*t)(u64)){ u64 d=N, x=N; while(x>1){ u64 r=spf[x]; while(x%r==0) x/=r; while(d%r==0 && t(d/r)) d/=r; } return d; }
static u64 rank(u64 p){ M=p; if(p==2) return 3; if(p==5) return 5; u64 N=(p%5==1||p%5==4)? p-1 : p+1; return reduce(N,isz); }
static u64 pisano(u64 q){ M=q; if(q==2) return 3; if(q==5) return 20; u64 N=(q%5==1||q%5==4)? q-1 : 2*(q+1); return reduce(N,isper); }
int main(int c,char**v){ u64 B=strtod(v[1],0); S=2*B+4; spf=calloc(S+1,4);
  for(u64 i=2;i<=S;i++) if(!spf[i]) for(u64 j=i;j<=S;j+=i) if(!spf[j]) spf[j]=i;
  u64 cnt2=0,cntbad=0;
  for(u64 p=3;p<=B;p+=2){ if(spf[p]!=p) continue; u64 z=0; u64 x=p-1;
    while(x>1){ u64 q=spf[x]; while(x%q==0) x/=q; if(q==2||q==5) continue; u64 k=(p-1)/q;
      if(!z) z=rank(p);
      if((q-1)%z!=0 && (2*(q+1))%z!=0) continue;
      u64 P=pisano(q); if(P%z) continue;
      if(k==2) cnt2++; else { cntbad++; printf("COUNTEREXAMPLE? q=%llu p=%llu k=%llu z(p)=%llu pi(q)=%llu\n",q,p,k,z,P); fflush(stdout);} } }
  fprintf(stderr,"p<=%llu: k=2 witnesses %llu, k>=3 cases %llu\n",B,cnt2,cntbad); }
