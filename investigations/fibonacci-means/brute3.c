#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
int main(int c,char**v){ u64 n=strtoull(v[1],0,10); u64 f0=0,f1=1,s=0; // F_j mod n
  for(u64 j=1;j<=3*n;j++){ u64 t=(f0+f1)%n; f0=f1; f1=t; if(j%3==0) s=(s+(u128)f0*f0%n*f0)%n; }
  printf("n=%llu  sum_{i<=n} F_{3i}^3 mod n = %llu\n",n,s); }
