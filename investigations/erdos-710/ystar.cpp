// Lower bound for Erdős 710 (rigorous): f(n) >= f_{y,T}(n), the window needed to match only the
// y-smooth k in (n/T, n] to distinct multiples in (n, n+L]. Empirically equal to f(n) for y ~ 31, T ~ 32.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
static vector<ll> K; static ll n; static int T;
static vector<int> primes;
void gen(int i, ll v){ if(v > n) return; if(v > n/T && v > 1) K.push_back(v);
  for(int j=i;j<(int)primes.size();j++){ if(v > n/primes[j]) break; gen(j, v*primes[j]); } }
// Hopcroft-Karp on left = K, right = distinct multiples in (n, n+L]
static vector<int> off, adj, mL, mR, dist_;
static bool bfs(int nl){ queue<int> q; bool f=false; for(int i=0;i<nl;i++){ if(mL[i]<0){dist_[i]=0;q.push(i);} else dist_[i]=-1; }
  while(!q.empty()){ int i=q.front(); q.pop(); for(int e=off[i];e<off[i+1];e++){ int r=adj[e]; int j=mR[r]; if(j<0) f=true; else if(dist_[j]<0){dist_[j]=dist_[i]+1;q.push(j);} } } return f; }
static vector<int> itp;
static bool dfs(int i){ for(int &e=itp[i]; e<off[i+1]; e++){ int r=adj[e]; int j=mR[r]; if(j<0 || (dist_[j]==dist_[i]+1 && dfs(j))){ mL[i]=r; mR[r]=i; e++; return true; } } dist_[i]=-1; return false; }
bool feasible(ll L){ int nl=K.size(); vector<ll> xs; xs.reserve(nl*8);
  vector<pair<int,ll>> ed;
  for(int i=0;i<nl;i++){ ll k=K[i]; for(ll x=(n/k+1)*k; x<=n+L; x+=k) xs.push_back(x); }
  sort(xs.begin(),xs.end()); xs.erase(unique(xs.begin(),xs.end()),xs.end());
  off.assign(nl+1,0); adj.clear();
  for(int i=0;i<nl;i++){ ll k=K[i]; off[i]=adj.size(); for(ll x=(n/k+1)*k; x<=n+L; x+=k) adj.push_back(lower_bound(xs.begin(),xs.end(),x)-xs.begin()); }
  off[nl]=adj.size();
  if((ll)xs.size() < nl) return false;
  mL.assign(nl,-1); mR.assign(xs.size(),-1); dist_.assign(nl,0); itp.assign(nl,0); int sz=0;
  for(int i=nl-1;i>=0;i--) for(int e=off[i];e<off[i+1];e++) if(mR[adj[e]]<0){mR[adj[e]]=i;mL[i]=adj[e];sz++;break;}
  while(bfs(nl)){ for(int i=0;i<nl;i++) itp[i]=off[i]; for(int i=0;i<nl;i++) if(mL[i]<0 && dfs(i)) sz++; }
  return sz==nl; }
int main(int argc,char**argv){ int N0=atoi(argv[1]), N1=atoi(argv[2]); T=1000000000;
  // read exact values
  map<ll,ll> ex; { FILE*f=fopen("b390246.txt","r"); ll a,b; while(fscanf(f,"%lld %lld",&a,&b)==2) ex[a]=b; fclose(f); }
  vector<int> allp; for(int p=2;p<=400;p++){ bool pr=true; for(int d=2;d*d<=p;d++) if(p%d==0){pr=false;break;} if(pr) allp.push_back(p); }
  for(ll nn=N0; nn<=N1; nn++){ n=nn; int ystar=-1;
    for(int yi=0; yi<(int)allp.size(); yi++){ primes.assign(allp.begin(), allp.begin()+yi+1);
      K.clear(); gen(0,1); K.push_back(1); sort(K.begin(),K.end());
      // feasibility at exact f-2 must FAIL for equality (restricted problem needs full window)
      ll Lcrit = ex[nn]-2;  // largest infeasible window for the full problem
      if(!feasible(Lcrit)){ ystar=allp[yi]; break; } }
    printf("%lld %d\n", nn, ystar); fflush(stdout); } }
