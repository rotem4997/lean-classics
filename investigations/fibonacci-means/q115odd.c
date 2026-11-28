// odd n: test D = n(n+1)(2n+1)/6 | S_n = sum F_i^3 via the three (nearly coprime) factors separately.
// 10 S_n = F_{3n+2} + (-1)^{n+1} 6 F_{n-1} + 5 ; for odd n: + 6F_{n-1}.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 M;
static inline u64 mm(u64 a,u64 b){return (u128)a*b%M;}
static u64 fibm(u64 k){ if(!k) return 0; u64 a=0,b=1%M; for(int i=63-__builtin_clzll(k);i>=0;i--){ u64 c=mm(a,(2*b%M+M-a)%M), d=(mm(a,a)+mm(b,b))%M; if((k>>i)&1){a=d;b=(c+d)%M;} else {a=c;b=d;} } return a;}
static u64 gcd(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
// does m divide S_n ?  (n odd)
static int divS(u64 n,u64 m){ if(m==1) return 1; M=10*m; u64 x=fibm(3*n+2), y=fibm(n-1); u64 num=(x+(u128)6*y%M+5)%M; return num==0; }
int main(int c,char**v){ u64 lo=strtod(v[1],0), hi=strtod(v[2],0); u64 hitsA=0,hits=0; if(lo%2==0) lo++; if(lo<3) lo=3;
  for(u64 n=lo;n<hi;n+=2){
    // split D into coprime parts: a = n, b = (n+1)/2, c = 2n+1, then remove one factor 3 from whichever is divisible by 3
    u64 a=n, b=(n+1)/2, cc=2*n+1;
    if(a%3==0) a/=3; else if(b%3==0) b/=3; else cc/=3;
    if(!divS(n,a)) continue; hitsA++;
    if(!divS(n,cc)) continue;
    if(!divS(n,b)) continue;
    hits++; printf("ODD HIT %llu\n",n); fflush(stdout); }
  fprintf(stderr,"[%llu,%llu): n-part ok %llu, full hits %llu\n",lo,hi,hitsA,hits); }
