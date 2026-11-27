// Search for n with n, n+1, n+2 all in A = {n >= 2 : n | F_{n+2} - 1}  (Luca-Marques question).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static inline u64 mulm(u64 a,u64 b,u64 m){return (u64)((u128)a*b%m);}
// returns F_k mod m via fast doubling
static u64 fibm(u64 k,u64 m){
  u64 a=0,b=1%m; // F(0),F(1)
  int bit=63; while(bit>=0 && !((k>>bit)&1)) bit--;
  for(;bit>=0;bit--){
    u64 t=(2*b%m + m - a)%m;      // 2F(n+1)-F(n)
    u64 c=mulm(a,t,m);            // F(2n)
    u64 d=(mulm(a,a,m)+mulm(b,b,m))%m; // F(2n+1)
    if((k>>bit)&1){a=d;b=(c+d)%m;} else {a=c;b=d;}
  }
  return a;
}
static int inA(u64 n){ if(n<2) return 0; return fibm(n+2,n)==1%n; }
int main(int argc,char**argv){
  u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10);
  u64 pairs=0, a=0;
  for(u64 n=lo;n<hi;n++){
    u64 r=n%24;
    if(r!=0 && r!=13 && r!=23) continue;
    if(!inA(n)) continue;
    a++;
    int b1=inA(n+1);
    if(b1){ pairs++; if(inA(n+2)){ printf("TRIPLE %llu\n",(unsigned long long)n); fflush(stdout);} }
  }
  fprintf(stderr,"range [%llu,%llu): A-candidates %llu, pairs(n,n+1) %llu\n",(unsigned long long)lo,(unsigned long long)hi,(unsigned long long)a,(unsigned long long)pairs);
  return 0;
}
