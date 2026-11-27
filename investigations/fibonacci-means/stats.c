#include <stdio.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static inline u64 mulm(u64 a,u64 b,u64 m){return (u64)((u128)a*b%m);}
static u64 fibm(u64 k,u64 m){u64 a=0,b=1%m;int bit=63;while(bit>=0&&!((k>>bit)&1))bit--;for(;bit>=0;bit--){u64 t=(2*b%m+m-a)%m;u64 c=mulm(a,t,m);u64 d=(mulm(a,a,m)+mulm(b,b,m))%m;if((k>>bit)&1){a=d;b=(c+d)%m;}else{a=c;b=d;}}return a;}
int main(){ for(int a=-8;a<=8;a++){ int c=0; u64 first=0; for(u64 m=7;m<400000;m+=2){ u64 r=fibm(m,m); long long v=((long long)r + a)%(long long)m; if(v<0) v+=m; if(v==0 && m%2){ c++; if(!first) first=m; } } printf("a=%+d: odd composite-ish solutions %d (first %llu)\n",a,c,(unsigned long long)first);} }
