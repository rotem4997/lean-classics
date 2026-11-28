// Exact Hall check for the two-tier family S = {k in (n/T,n]: k = s*r, s y1-smooth,
// r = product of <= j primes in (y1,y2]}. Finds the largest lambda with |N(S)| < |S|.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
ll n; vector<int> sm, md; int J; ll T; vector<ll> S;
void genr(size_t i,ll v,int cnt){ if(v>n/T) S.push_back(v); if(cnt==J) { /* only small primes now */ }
  for(size_t a=i;a<sm.size()+md.size();a++){ int p = a<sm.size()? sm[a] : md[a-sm.size()];
    bool isMed = a>=sm.size(); if(isMed && cnt==J) continue; if(v>n/p) { if(!isMed) continue; else break; }
    genr(a,v*p,cnt+(isMed?1:0)); } }
int main(int c,char**v){ n=atoll(v[1]); int y1=atoi(v[2]), y2=atoi(v[3]); J=atoi(v[4]); T=atoll(v[5]);
  for(int p=2;p<=y2;p++){bool ok=true;for(int q=2;q*q<=p;q++)if(p%q==0)ok=false; if(ok){ if(p<=y1) sm.push_back(p); else md.push_back(p);} }
  genr(0,1,0); sort(S.begin(),S.end()); S.erase(unique(S.begin(),S.end()),S.end());
  auto NS=[&](double lam){ ll L=(ll)(lam*n); vector<ll> xs; for(ll k:S) for(ll x=(n/k+1)*k;x<=n+L;x+=k) xs.push_back(x);
    sort(xs.begin(),xs.end()); return (ll)(unique(xs.begin(),xs.end())-xs.begin()); };
  double lo=0.5,hi=8; if(NS(lo)>=(ll)S.size()){printf("no violation\n");return 0;}
  while(hi-lo>0.002){double m=(lo+hi)/2; if(NS(m)<(ll)S.size()) lo=m; else hi=m;}
  printf("n=%lld y1=%d y2=%d j=%d T=%lld |S|=%zu  violation up to lam=%.3f\n",n,y1,y2,J,T,S.size(),lo); }
