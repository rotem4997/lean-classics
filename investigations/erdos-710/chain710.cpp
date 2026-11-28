// Compare EP single-multiplier scheme vs "stacked prime chain" for Erdős 710.
// Large k in (n/A, n] get an explicit injective assignment; small i <= n/A are matched
// (Hopcroft-Karp) to free targets i*p, p prime, in (n, n+L]. Reports minimal L/(n sqrt(ln n)).
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
vector<char> comp; 
ll nextprime(ll x){ ll y=x+1; while(comp[y]) y++; return y; }
int main(int argc,char**argv){
  ll n=atoll(argv[1]); double a=atof(argv[2]); int mode=atoi(argv[3]); // 0=EP, 1=chain
  double s=sqrt(log((double)n)); ll A=(ll)(a*s); if(A<2)A=2; ll small=n/A;
  ll LIM=40*n; comp.assign(LIM+1,0); for(ll p=2;p*p<=LIM;p++) if(!comp[p]) for(ll x=p*p;x<=LIM;x+=p) comp[x]=1;
  vector<ll> tgt(n+1,0);
  if(mode==0){ ll m=nextprime(A); for(ll k=small+1;k<=n;k++) tgt[k]=k*m; }
  else { ll m=2, hi=n, lo=n/2; for(ll k=lo+1;k<=hi;k++) tgt[k]=k*m;
    while(lo>small){ ll mp=nextprime(m); while((double)mp*lo<=(double)m*hi) mp=nextprime(mp);
      ll lo2=(m*hi)/mp; if(lo2<small) lo2=small; for(ll k=lo2+1;k<=lo;k++) tgt[k]=k*mp; m=mp; hi=lo; lo=lo2; } }
  ll maxT=0; for(ll k=small+1;k<=n;k++) maxT=max(maxT,tgt[k]);
  auto feasible=[&](ll L)->bool{
    if(maxT>n+L) return false;
    vector<char> used(L+1,0); for(ll k=small+1;k<=n;k++) used[tgt[k]-n]=1;
    // adjacency
    vector<int> st(small+2,0); vector<int> adj;
    for(ll i=1;i<=small;i++){ st[i]=adj.size(); for(ll p=n/i+1;p*i<=n+L;p++) if(!comp[p]&&!used[p*i-n]) adj.push_back(p*i-n); }
    st[small+1]=adj.size();
    vector<int> mu(small+1,-1), mv(L+1,-1), dist(small+1);
    // greedy init
    for(ll i=1;i<=small;i++) for(int e=st[i];e<st[i+1];e++) if(mv[adj[e]]<0){mu[i]=adj[e];mv[adj[e]]=i;break;}
    while(true){ queue<int> q; bool found=false;
      for(ll i=1;i<=small;i++){ if(mu[i]<0){dist[i]=0;q.push(i);} else dist[i]=-1; }
      while(!q.empty()){int u=q.front();q.pop(); for(int e=st[u];e<st[u+1];e++){int w=mv[adj[e]]; if(w<0) found=true; else if(dist[w]<0){dist[w]=dist[u]+1;q.push(w);}}}
      if(!found) break;
      function<bool(int)> dfs=[&](int u)->bool{ for(int e=st[u];e<st[u+1];e++){int v=adj[e],w=mv[v]; if(w<0||(dist[w]==dist[u]+1&&dfs(w))){mu[u]=v;mv[v]=u;return true;}} dist[u]=-1; return false; };
      int aug=0; for(ll i=1;i<=small;i++) if(mu[i]<0&&dfs(i)) aug++; if(!aug) break; }
    for(ll i=1;i<=small;i++) if(mu[i]<0) return false; return true; };
  ll lo=n/2,hi=30*n; while(!feasible(hi)) hi*=2;
  while(hi-lo>n/500){ ll m=(lo+hi)/2; if(feasible(m)) hi=m; else lo=m; }
  printf("n=%lld a=%.2f mode=%s A=%lld maxLargeTarget/n=%.2f  L/n=%.3f  c=L/(n sqrt ln n)=%.3f\n",n,a,mode?"chain":"EP",A,(double)maxT/n,(double)hi/n,(double)hi/(n*s));
}
