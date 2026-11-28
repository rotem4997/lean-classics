// Rigorous lower bounds for Erdős 710 at huge n (128-bit): f(n) >= window needed to give the
// y-smooth k in (n/T, n] distinct multiples in (n, n+L]. All multiples are used (smooth or not),
// so this is a valid lower bound for any y, T. Usage: smooth128 <log10 n> <y> <T> <start lambda guess (must be infeasible)>
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 u128; typedef long long ll;
static vector<u128> K; static u128 n; static ll T; static vector<int> pr;
void gen(size_t i,u128 v){ if(v>n/T) K.push_back(v);
  for(size_t j=i;j<pr.size();j++){ if(v>n/pr[j]) break; gen(j,v*pr[j]); } }
static vector<int> off,adj,mL,mR,dst,itp;
bool bfs(int nl){queue<int>q;bool f=false;for(int i=0;i<nl;i++){if(mL[i]<0){dst[i]=0;q.push(i);}else dst[i]=-1;}
 while(!q.empty()){int i=q.front();q.pop();for(int e=off[i];e<off[i+1];e++){int j=mR[adj[e]];if(j<0)f=true;else if(dst[j]<0){dst[j]=dst[i]+1;q.push(j);}}}return f;}
bool dfs(int i){for(int&e=itp[i];e<off[i+1];e++){int r=adj[e],j=mR[r];if(j<0||(dst[j]==dst[i]+1&&dfs(j))){mL[i]=r;mR[r]=i;e++;return true;}}dst[i]=-1;return false;}
static map<u128,int> keep; // matched target value per k (warm start)
static vector<u128> kv;
bool feasible(u128 L){ int nl=K.size(); vector<u128> xs;
  for(int i=0;i<nl;i++){u128 k=K[i];for(u128 x=(n/k+1)*k;x<=n+L;x+=k)xs.push_back(x);}
  sort(xs.begin(),xs.end());xs.erase(unique(xs.begin(),xs.end()),xs.end());
  off.assign(nl+1,0);adj.clear();
  for(int i=0;i<nl;i++){u128 k=K[i];off[i]=adj.size();for(u128 x=(n/k+1)*k;x<=n+L;x+=k)adj.push_back(lower_bound(xs.begin(),xs.end(),x)-xs.begin());}
  off[nl]=adj.size(); mL.assign(nl,-1);mR.assign(xs.size(),-1);dst.assign(nl,0);
  int m=0;
  if(kv.size()==(size_t)nl) for(int i=0;i<nl;i++) if(kv[i]&&kv[i]<=n+L){int r=lower_bound(xs.begin(),xs.end(),kv[i])-xs.begin(); if(mR[r]<0){mL[i]=r;mR[r]=i;m++;}}
  while(bfs(nl)){itp.assign(off.begin(),off.end()-1);for(int i=0;i<nl;i++)if(mL[i]<0&&dfs(i))m++;}
  if(m==nl){} else { kv.assign(nl,0); for(int i=0;i<nl;i++) if(mL[i]>=0) kv[i]=xs[mL[i]]; }
  return m==nl; }
int main(int c,char**v){ int e=atoi(v[1]); int y=atoi(v[2]); T=atoll(v[3]);
  n=1; for(int i=0;i<e;i++) n*=10;
  for(int p=2;p<=y;p++){bool ok=true;for(int q=2;q*q<=p;q++)if(p%q==0)ok=false;if(ok)pr.push_back(p);}
  gen(0,1); long double nd=(long double)n;
  double g=atof(v[4]); u128 step=n/(u128)atoll(v[5]); u128 lo=(u128)(g*(long double)n);
  while(!feasible(lo+step)) lo+=step;  // warm-started upward sweep; lo is infeasible
  if(lo==(u128)(g*(long double)n)) printf("WARNING: start guess already feasible, lower it\n");
  long double lam=(long double)lo/nd, ln=logl(nd), lln=logl(ln);
  printf("n=1e%d y=%d T=%lld |K|=%zu  f(n)/n > %.4Lf   /sqrt(ln n)=%.4Lf   /sqrt(ln n/lnln n)=%.4Lf\n",
         e,y,T,K.size(),lam,lam/sqrtl(ln),lam/sqrtl(ln/lln)); }
