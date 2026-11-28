// odd n with n | sum_{i<=n} F_{3i+r}^3  (r = 0, -1, -2), brute force with running sums mod n is O(n^2);
// use matrix: F_{3i+r} mod n computed incrementally per n (O(n) per n) -> O(N^2). Fine for N ~ 2e4..1e5? use fast: per n O(n).
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
int main(int c,char**v){ u64 N=atoll(v[1]); int r=atoi(v[2]);
  for(u64 n=3;n<=N;n+=2){ u64 a=0,b=1; // F_0,F_1 mod n
    // advance to F_{3+r}
    u64 f0=0,f1=1%n; for(int t=0;t<3+r;t++){u64 t2=(f0+f1)%n; f0=f1; f1=t2;}
    u64 s=0;
    for(u64 i=1;i<=n;i++){ u64 x=f0; s=(s+(u128)x*x%n*x)%n; // add F_{3i+r}^3
      for(int t=0;t<3;t++){u64 t2=(f0+f1)%n; f0=f1; f1=t2;} }
    if(s==0) printf("%llu\n",n); }
}
