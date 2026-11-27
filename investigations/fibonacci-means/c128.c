// Conjecture 1.28 (Mandal-Mohan): no odd m >= 5 with F_m in A.
// For odd m, F_m in A  <=>  F_m == -3 (mod 4m) if 3 does not divide m, or F_m == 2m-4 (mod 4m) if 3 | m
// (the paper's Theorem 1.27(1) gives necessity; sufficiency for 3 !| m follows from F_{k+4m} == F_k mod F_m).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static inline u64 mulm(u64 a,u64 b,u64 m){return (u64)((u128)a*b%m);}
static u64 fibm(u64 k,u64 m){u64 a=0,b=1%m;int bit=63;while(bit>=0&&!((k>>bit)&1))bit--;for(;bit>=0;bit--){u64 t=(2*b%m+m-a)%m;u64 c=mulm(a,t,m);u64 d=(mulm(a,a,m)+mulm(b,b,m))%m;if((k>>bit)&1){a=d;b=(c+d)%m;}else{a=c;b=d;}}return a;}
int main(int argc,char**argv){
  u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10);
  if(lo<5) lo=5; if(lo%2==0) lo++;
  u64 near=0;
  for(u64 m=lo;m<hi;m+=2){
    u64 M=4*m, r=fibm(m,M);
    u64 target = (m%3) ? M-3 : 2*m-4;
    if(r==target){ printf("HIT %llu\n",(unsigned long long)m); fflush(stdout); }
    if((r%m)==((m%3)? m-3 : m-4)) near++;   // weaker condition m | F_m + 3 (or +4)
  }
  fprintf(stderr,"[%llu,%llu) weaker-condition count %llu\n",(unsigned long long)lo,(unsigned long long)hi,(unsigned long long)near);
}
