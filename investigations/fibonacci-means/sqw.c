// Designed windows near squares. For every j, look for triples n,n+1,n+2 inside [j^2-4, j^2+4],
// using Theorem 1.24: n = 0,13,23 mod 24, and test the even member(s) first (rarest).
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 M;
static inline u64 mm(u64 a,u64 b){return (u128)a*b%M;}
static u64 fibm(u64 k){u64 a=0,b=1%M; for(int i=63-__builtin_clzll(k);i>=0;i--){ u64 c=mm(a,(2*b%M+M-a)%M), d=(mm(a,a)+mm(b,b))%M; if((k>>i)&1){a=d;b=(c+d)%M;} else {a=c;b=d;} } return a;}
static int inA(u64 n){ if(n<2) return 0; M=n; return fibm(n+2)==1%n; }
int main(int c,char**v){ u64 J0=strtod(v[1],0), J1=strtod(v[2],0); u64 pairsEO=0, tests=0;
  for(u64 j=J0;j<J1;j++){ u64 s=j*j;
    for(long d=-4; d<=2; d++){ u64 n=s+d; if((long long)n<2) continue; u64 r=n%24;
      if(r!=0 && r!=13 && r!=23) continue;
      u64 e = (n%2==0)? n : n+1;           // the even member that must satisfy e,e+1 in A
      if(e%24!=0 && e%24!=14) continue;
      tests++;
      if(!inA(e) || !inA(e+1)) continue;
      pairsEO++; printf("EVEN-ODD pair e=%llu (j=%llu, d=%ld)\n",e,j,d); fflush(stdout);
      if(inA(n) && inA(n+1) && inA(n+2)) { printf("TRIPLE n=%llu\n",n); fflush(stdout);} } }
  fprintf(stderr,"j in [%llu,%llu): window tests %llu, even-odd pairs %llu\n",J0,J1,tests,pairsEO); }
