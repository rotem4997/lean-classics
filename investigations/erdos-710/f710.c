// Erdős #710: f(n) = minimal f such that (n, n+f) contains distinct a_1..a_n with k | a_k.
// Incremental bipartite matching: right vertices x = n+1, n+2, ...; left k=1..n, edge if k | x.
// When x is added, search an augmenting path starting at x (alternating: x -> divisor k -> match[k]=y -> divisor k' of y ...).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n; static int *matchK; // matchK[k] = x matched to k, or 0
static int *matchX; // matchX[x-n] = k
static int *seen; static int stamp;
static int MAXL;
// divisors <= n of x, enumerated on the fly
static int dfs(int x){ // try to match right vertex x
  for(int k=1;k<=n && k<=x;k++){ if(x%k) continue; if(seen[k]==stamp) continue; seen[k]=stamp;
    if(matchK[k]==0 || dfs(matchK[k])){ matchK[k]=x; matchX[x-n]=k; return 1; } }
  return 0; }
int main(int c,char**v){ int N0=atoi(v[1]), N1=atoi(v[2]);
  for(n=N0;n<=N1;n++){ MAXL=4*n+100; matchK=calloc(n+1,sizeof(int)); matchX=calloc(MAXL+2,sizeof(int)); seen=calloc(n+1,sizeof(int)); stamp=0;
    int size=0, x=n;
    while(size<n){ x++; stamp++; if(dfs(x)) size++; }
    // a_k in [n+1, x]; open interval (n, n+f) means x <= n+f-1  =>  f = x - n + 1
    printf("%d %d\n", n, x-n+1); fflush(stdout);
    free(matchK); free(matchX); free(seen); }
}
