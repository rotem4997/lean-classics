// Erdős #710 via Hopcroft-Karp + binary search on the window [n+1, n+L].
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { int *off, *adj; } G;
static int n, L; static int *mL, *mR, *dist, *q, *it;
static int *off,*adj; // left k -> list of right indices (x-n-1)
static void build(){ // edges k | x, x in [n+1, n+L]
  int *deg=calloc(n+2,sizeof(int));
  for(int k=1;k<=n;k++){ int first=((n/k)+1)*k; deg[k]= first>n+L?0: (n+L-first)/k+1; }
  off=malloc((n+2)*sizeof(int)); off[1]=0; for(int k=1;k<=n;k++) off[k+1]=off[k]+deg[k];
  adj=malloc((size_t)off[n+1]*sizeof(int));
  for(int k=1;k<=n;k++){ int p=off[k]; for(long x=((n/k)+1)*(long)k; x<=n+L; x+=k) adj[p++]=(int)(x-n-1); }
  free(deg); }
static int bfs(){ int h=0,t=0, found=0; for(int k=1;k<=n;k++){ if(mL[k]<0){dist[k]=0;q[t++]=k;} else dist[k]=-1; }
  while(h<t){ int k=q[h++]; for(int e=off[k];e<off[k+1];e++){ int r=adj[e]; int k2=mR[r]; if(k2<0) found=1; else if(dist[k2]<0){dist[k2]=dist[k]+1;q[t++]=k2;} } }
  return found; }
static int dfs(int k){ for(int *e=&it[k]; *e<off[k+1]; (*e)++){ int r=adj[*e]; int k2=mR[r];
    if(k2<0 || (dist[k2]==dist[k]+1 && dfs(k2))){ mL[k]=r; mR[r]=k; (*e)++; return 1; } }
  dist[k]=-1; return 0; }
static int feasible(int LL){ L=LL; build(); mL=malloc((n+1)*sizeof(int)); mR=malloc((L+1)*sizeof(int)); dist=malloc((n+1)*sizeof(int)); q=malloc((n+1)*sizeof(int)); it=malloc((n+2)*sizeof(int));
  for(int k=0;k<=n;k++) mL[k]=-1; for(int r=0;r<=L;r++) mR[r]=-1; int size=0;
  // greedy init: large k first
  for(int k=n;k>=1;k--) for(int e=off[k];e<off[k+1];e++) if(mR[adj[e]]<0){mR[adj[e]]=k;mL[k]=adj[e];size++;break;}
  while(bfs()){ for(int k=1;k<=n;k++) it[k]=off[k]; for(int k=1;k<=n;k++) if(mL[k]<0 && dfs(k)) size++; }
  free(off);free(adj);free(mL);free(mR);free(dist);free(q);free(it); return size==n; }
int main(int c,char**v){ for(int i=1;i<c;i++){ n=atoi(v[i]); int lo=n-1, hi=8*n+100; // lo infeasible, hi feasible
    while(hi-lo>1){ int mid=lo+(hi-lo)/2; if(feasible(mid)) hi=mid; else lo=mid; }
    printf("%d %d\n", n, hi+1); fflush(stdout); } }   // a(n) = L_min + 1
