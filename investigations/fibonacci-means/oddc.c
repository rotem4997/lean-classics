#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 M;
static inline u64 mm(u64 a,u64 b){return (u128)a*b%M;}
static u64 fibm(u64 k){u64 a=0,b=1%M; for(int i=63-__builtin_clzll(k);i>=0;i--){ u64 c=mm(a,(2*b%M+M-a)%M), d=(mm(a,a)+mm(b,b))%M; if((k>>i)&1){a=d;b=(c+d)%M;} else {a=c;b=d;} } return a;}
static int inA(u64 n){ M=n; return fibm(n+2)==1%n; }
/* odd n = e+1 with n = r mod 24 (r=1 or 15); print every odd member and whether n-1 in A */
int main(int c,char**v){ u64 r=atoll(v[1]), lo=strtod(v[2],0), hi=strtod(v[3],0); u64 n=lo-lo%24+r; if(n<lo) n+=24; if(n<24) n+=24; u64 cnt=0,pr=0;
  for(;n<hi;n+=24) if(inA(n)){ cnt++; int p=inA(n-1); pr+=p; printf("%llu %d\n",n,p); fflush(stdout);} 
  fprintf(stderr,"r=%llu [%llu,%llu): odd members %llu, (even,odd) pairs %llu\n",r,lo,hi,cnt,pr); }
