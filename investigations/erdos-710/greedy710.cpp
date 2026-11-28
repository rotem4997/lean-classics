// Greedy: k = n down to 1, take the smallest free multiple in (n, n+L]. Order variants: 0=decreasing k, 1=increasing #multiples then decreasing k (same), 2=smooth-first.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){ ll n=atoll(v[1]),f=atoll(v[2]); int mode=atoi(v[3]);
 vector<int> P(n+1,1); for(ll p=2;p<=n;p++) if(P[p]==1) for(ll x=p;x<=n;x+=p) P[x]=p;
 vector<ll> ord(n); iota(ord.begin(),ord.end(),1);
 if(mode==0) sort(ord.begin(),ord.end(),greater<ll>());
 else sort(ord.begin(),ord.end(),[&](ll a,ll b){ if((P[a]<=31)!=(P[b]<=31)) return P[a]<=31; return a>b; });
 auto ok=[&](ll L){ vector<char> u(L+1,0); for(ll k:ord){ bool g=false; for(ll t=(n/k+1)*k;t<=n+L;t+=k) if(!u[t-n]){u[t-n]=1;g=true;break;} if(!g) return false;} return true; };
 ll lo=n,hi=20*n; while(hi-lo>max(1LL,n/5000)){ll m=(lo+hi)/2; if(ok(m)) hi=m; else lo=m;}
 printf("n=%lld mode=%d L_greedy=%lld ratio=%.3f\n",n,mode,hi,(double)(hi+1)/f); }
