// Exact Hall check for "half-space" sets S = {k in (n/T,n] y-smooth : sum_{p|k} e_p*phi(p) <= theta},
// phi(p) = max(0, log(p/a)). Largest lambda with |N(S)| < |S|.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
ll n,T; vector<int> pr; vector<double> ph; double th; vector<ll> S;
void gen(size_t i,ll v,double sc){ if(v>n/T) S.push_back(v);
  for(size_t j=i;j<pr.size();j++){ if(v>n/pr[j]) break; if(sc+ph[j]>th+1e-9) continue; gen(j,v*pr[j],sc+ph[j]); } }
int main(int c,char**v){ n=atoll(v[1]); int y=atoi(v[2]); double a=atof(v[3]); th=atof(v[4]); T=atoll(v[5]);
  for(int p=2;p<=y;p++){bool ok=true;for(int q=2;q*q<=p;q++)if(p%q==0)ok=false; if(ok){pr.push_back(p); ph.push_back(max(0.0,log(p/a)));}}
  gen(0,1,0);
  auto NS=[&](double lam){ ll L=(ll)(lam*n); vector<ll> xs; for(ll k:S) for(ll x=(n/k+1)*k;x<=n+L;x+=k) xs.push_back(x);
    sort(xs.begin(),xs.end()); return (ll)(unique(xs.begin(),xs.end())-xs.begin()); };
  double lo=0.5,hi=8; if(NS(lo)>=(ll)S.size()){printf("a=%g th=%g T=%lld none\n",a,th,T);return 0;}
  while(hi-lo>0.002){double m=(lo+hi)/2; if(NS(m)<(ll)S.size()) lo=m; else hi=m;}
  printf("n=%lld y=%d a=%.0f theta=%.2f T=%lld |S|=%zu  violation up to lam=%.3f\n",n,y,a,th,T,S.size(),lo); }
