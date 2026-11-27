// Triples of A around squares: windows that Theorem 1.24 allows. mode 0: k = 0 mod 12; mode 1: gcd(k,6)=1
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 M;
static inline u64 mm(u64 a,u64 b){return (u128)a*b%M;}
static u64 fibm(u64 k){u64 a=0,b=1%M; for(int i=63-__builtin_clzll(k);i>=0;i--){ u64 c=mm(a,(2*b%M+M-a)%M), d=(mm(a,a)+mm(b,b))%M; if((k>>i)&1){a=d;b=(c+d)%M;} else {a=c;b=d;} } return a;}
static int inA(u64 n){ if(n<2) return 0; M=n; return fibm(n+2)==1%n; }
int main(int c,char**v){ int mode=atoi(v[1]); u64 K0=strtod(v[2],0), K1=strtod(v[3],0); u64 pairs=0,cand=0;
  for(u64 k=K0;k<K1;k++){
    if(mode==0 && k%12) continue;
    if(mode==1 && (k%2==0 || k%3==0)) continue;
    u64 s=k*k;
    if(mode==0){ if(!inA(s)) continue; cand++;
      int lo=inA(s-1), hi=inA(s+1);
      if(lo||hi){pairs++; printf("PAIR k=%llu s=%llu lo=%d hi=%d\n",k,s,lo,hi);}
      if(hi && (lo || inA(s+2))) printf("TRIPLE k=%llu\n",k);
      else if(lo && hi) printf("TRIPLE k=%llu\n",k);
    } else { // odd square s = 1 mod 24: windows (s-2,s-1,s) and (s-1,s,s+1); s-1 must be in A
      if(!inA(s)) continue; cand++;
      if(!inA(s-1)) continue; pairs++; printf("PAIR k=%llu s-1,s\n",k);
      if(inA(s-2)||inA(s+1)) printf("TRIPLE k=%llu\n",k);
    }
    fflush(stdout);
  }
  fprintf(stderr,"mode %d k in [%llu,%llu): square in A %llu, pairs %llu\n",mode,K0,K1,cand,pairs); }
