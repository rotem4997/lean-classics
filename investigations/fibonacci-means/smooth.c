// Out-of-box search: triples in A around smooth even numbers.
// Every observed pair (n, n+1) in A has an even member that is (mostly) a smooth number = 0 mod 24.
// Enumerate e = 24*s with s B-smooth, e <= X, test e in A, then the neighbours.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static inline u64 mulm(u64 a,u64 b,u64 m){return (u64)((u128)a*b%m);}
static u64 fibm(u64 k,u64 m){u64 a=0,b=1%m;int bit=63;while(bit>=0&&!((k>>bit)&1))bit--;for(;bit>=0;bit--){u64 t=(2*b%m+m-a)%m;u64 c=mulm(a,t,m);u64 d=(mulm(a,a,m)+mulm(b,b,m))%m;if((k>>bit)&1){a=d;b=(c+d)%m;}else{a=c;b=d;}}return a;}
static int inA(u64 n){ if(n<2) return 0; return fibm(n+2,n)==1%n; }
static int P[200],np; static u64 X, cnt=0, inAcnt=0, pairs=0;
static void test(u64 e){
  cnt++;
  if(!inA(e)) return; inAcnt++;
  int lo=inA(e-1), hi=inA(e+1);
  if(lo||hi){ pairs++; printf("PAIR %llu (%s)\n",(unsigned long long)e, lo&&hi?"both":(lo?"e-1,e":"e,e+1")); }
  if(lo&&hi) printf("TRIPLE %llu %llu %llu\n",(unsigned long long)(e-1),(unsigned long long)e,(unsigned long long)(e+1));
  if(lo && inA(e-2)) printf("TRIPLE %llu %llu %llu\n",(unsigned long long)(e-2),(unsigned long long)(e-1),(unsigned long long)e);
  if(hi && inA(e+2)) printf("TRIPLE %llu %llu %llu\n",(unsigned long long)e,(unsigned long long)(e+1),(unsigned long long)(e+2));
  fflush(stdout);
}
static void dfs(int i,u64 v){ // v = 24*s, extend with primes P[j], j>=i
  test(v);
  for(int j=i;j<np;j++){ u64 p=P[j]; if(v>X/p) break; u64 w=v; while(w<=X/p){ w*=p; dfs(j+1,w);} }
}
int main(int argc,char**argv){ int B=atoi(argv[1]); X=strtoull(argv[2],0,10);
  for(int q=2;q<=B;q++){int pr=1;for(int d=2;d*d<=q;d++) if(q%d==0){pr=0;break;} if(pr) P[np++]=q;}
  dfs(0,24);
  fprintf(stderr,"B=%d X=%llu tested %llu inA %llu pairs %llu\n",B,(unsigned long long)X,(unsigned long long)cnt,(unsigned long long)inAcnt,(unsigned long long)pairs);
}
