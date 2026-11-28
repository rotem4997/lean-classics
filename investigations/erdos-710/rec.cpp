// Append-a-prime round, then recursive rounds on the leftover:
// R1: q=nextprime(max(P+(u),n/k)); R2: leftover tries every prime multiplier (small->large);
// R3: leftover tries any multiplier (small->large). Reports leftover after each round,
// and the least lambda at which everything is placed (bisection).
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
ll n; vector<int> spf, nxt;
array<ll,4> run(double lam){ ll L=(ll)(lam*n); vector<char> used(L+2,0); vector<ll> left;
  for(ll k=n;k>=1;k--){ double th=(double)(n+L)/k; ll x=k,pu=1;
    while(x>1){int p=spf[x];while(x%p==0)x/=p; if(p<=th)pu=max(pu,(ll)p);}
    ll q=nxt[max(pu,n/k)+1]; ll t=k*q;
    if((double)q<=th && t>n && t<=n+L && !used[t-n]){used[t-n]=1;} else left.push_back(k);}
  ll r1=left.size(); vector<ll> l2;
  for(ll k:left){ bool ok=false; for(ll q=n/k+1;q*k<=n+L;q++) if(spf[q]==q && !used[q*k-n]){used[q*k-n]=1;ok=true;break;} if(!ok)l2.push_back(k);}
  ll r2=l2.size(); ll r3=0;
  for(ll k:l2){ bool ok=false; for(ll t=(n/k+1)*k;t<=n+L;t+=k) if(!used[t-n]){used[t-n]=1;ok=true;break;} if(!ok)r3++;}
  return {r1,r2,r3,0}; }
int main(int c,char**v){ n=atoll(v[1]); ll LIM=40*n; spf.assign(LIM+1,0);
  for(ll i=2;i<=LIM;i++) if(!spf[i]) for(ll j=i;j<=LIM;j+=i) if(!spf[j]) spf[j]=i;
  nxt.assign(LIM+2,0); int np=0; for(ll i=LIM;i>=0;i--){ if(i>=2&&spf[i]==i) np=i; nxt[i]=np; }
  for(int i=2;i<c;i++){ double lam=atof(v[i]); auto r=run(lam); printf("n=%lld lam=%.2f leftover R1=%lld R2=%lld R3=%lld\n",n,lam,r[0],r[1],r[2]); }
  double lo=1,hi=30; while(hi-lo>0.005){double m=(lo+hi)/2; if(run(m)[2]==0)hi=m; else lo=m;}
  printf("  least lam with full placement: %.3f\n",hi); }
