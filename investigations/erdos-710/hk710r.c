// Erdős #710 via Hopcroft-Karp + binary search on the window [n+1, n+L].
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { int *off, *adj; } G;
static int n, L; static int *LP; static int Y=0, MODE=0; static int keep(int k){ if(!MODE) return 1; int sm = (k==1)||(LP[k]<=Y); return MODE==1? !sm : sm; } static int *mL, *mR, *dist, *q, *it;
static int *off,*adj; // left k -> list of right indices (x-n-1)
static void build(){ // edges k | x, x in [n+1, n+L]
  int *deg=calloc(n+2,sizeof(int));
  for(int k=1;k<=n;k++){ if(!keep(k)){deg[k]=0;continue;} int first=((n/k)+1)*k; deg[k]= first>n+L?0: (n+L-first)/k+1; }
  off=malloc((n+2)*sizeof(int)); off[1]=0; for(int k=1;k<=n;k++) off[k+1]=off[k]+deg[k];
  adj=malloc((size_t)off[n+1]*sizeof(int));
  for(int k=1;k<=n;k++){ if(!keep(k)) continue; int p=off[k]; for(long x=((n/k)+1)*(long)k; x<=n+L; x+=k) adj[p++]=(int)(x-n-1); }
  free(deg); }
static int bfs(){ int h=0,t=0, found=0; for(int k=1;k<=n;k++){ if(mL[k]<0 && keep(k)){dist[k]=0;q[t++]=k;} else dist[k]=-1; }
  while(h<t){ int k=q[h++]; for(int e=off[k];e<off[k+1];e++){ int r=adj[e]; int k2=mR[r]; if(k2<0) found=1; else if(dist[k2]<0){dist[k2]=dist[k]+1;q[t++]=k2;} } }
  return found; }
static int dfs(int k){ for(int *e=&it[k]; *e<off[k+1]; (*e)++){ int r=adj[*e]; int k2=mR[r];
    if(k2<0 || (dist[k2]==dist[k]+1 && dfs(k2))){ mL[k]=r; mR[r]=k; (*e)++; return 1; } }
  dist[k]=-1; return 0; }
static int feasible(int LL){ L=LL; build(); mL=malloc((n+1)*sizeof(int)); mR=malloc((L+1)*sizeof(int)); dist=malloc((n+1)*sizeof(int)); q=malloc((n+1)*sizeof(int)); it=malloc((n+2)*sizeof(int));
  for(int k=0;k<=n;k++) mL[k]=-1; for(int r=0;r<=L;r++) mR[r]=-1; int size=0;
  // greedy init: large k first
  for(int k=n;k>=1;k--) for(int e=off[k];e<off[k+1];e++) if(mR[adj[e]]<0){mR[adj[e]]=k;mL[k]=adj[e];size++;break;}
  while(bfs()){ for(int k=1;k<=n;k++) it[k]=off[k]; for(int k=1;k<=n;k++) if(mL[k]<0 && keep(k) && dfs(k)) size++; }
  int need=0; for(int k=1;k<=n;k++) need+=keep(k); free(off);free(adj);free(mL);free(mR);free(dist);free(q);free(it); return size==need; }
int main(int c,char**v){ MODE=atoi(v[1]); Y=atoi(v[2]); for(int i=3;i<c;i++){ n=atoi(v[i]); LP=calloc(n+1,sizeof(int)); for(int a=2;a<=n;a++) if(!LP[a]) for(int b=a;b<=n;b+=a) LP[b]=a; int lo=0, hi=8*n+100; // lo infeasible, hi feasible
    while(hi-lo>1){ int mid=lo+(hi-lo)/2; if(feasible(mid)) hi=mid; else lo=mid; }
    printf("mode=%s y=%d n=%d f=%d f/n=%.4f\n", MODE==1?"nonsmooth":"smooth", Y, n, hi+1, (double)(hi+1)/n); fflush(stdout); free(LP);} }   // a(n) = L_min + 1
