// Explicit fractional matching: k spreads 1 unit over its multiples t in (n,n+L] with weights W(t)=tau_n(t)^(-beta).
// Feasible (=> f(n) <= L+1 by integrality of bipartite matching polytope) iff max_t load(t) <= 1.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){ ll n=atoll(v[1]); double beta=atof(v[2]); ll f=atoll(v[3]); double A=c>4?atof(v[4]):0; ll Y=c>5?atoll(v[5]):31;
 auto maxload=[&](ll L){ vector<int> tau(L,0); ll M=n+L;
   for(ll k=1;k<=n;k++) for(ll t=(n/k+1)*k;t<=M;t+=k) tau[t-n-1]++;
   vector<double> W(L),H(L,0); if(A>0){ for(ll i=0;i<L;i++){ ll t=n+1+i,x=t,sp=1; for(ll p=2;p<=Y;p++) while(x%p==0){x/=p;sp*=p;} W[i]=min(1.0,pow(A/(double)sp,beta)); } }
   else if(beta<=-10){ int K=(int)(-beta)-10; for(ll i=0;i<L;i++) W[i]=1;
     for(int r=0;r<K;r++){ vector<double> ld(L,0); for(ll k=1;k<=n;k++){ double Z=0; for(ll t=(n/k+1)*k;t<=M;t+=k) Z+=W[t-n-1]; for(ll t=(n/k+1)*k;t<=M;t+=k) ld[t-n-1]+=W[t-n-1]/Z; } for(ll i=0;i<L;i++) W[i]=min(1.0,W[i]/ld[i]); } }
   else if(beta<0){ for(ll k=1;k<=n;k++){ ll m=M/k-n/k; for(ll t=(n/k+1)*k;t<=M;t+=k) H[t-n-1]+=1.0/m; } for(ll i=0;i<L;i++) W[i]=min(1.0,-beta/H[i]); }
   else for(ll i=0;i<L;i++) W[i]=pow((double)tau[i],-beta);
   vector<double> load(L,0);
   for(ll k=1;k<=n;k++){ double Z=0; for(ll t=(n/k+1)*k;t<=M;t+=k) Z+=W[t-n-1]; if(Z==0) return 1e9;
     for(ll t=(n/k+1)*k;t<=M;t+=k) load[t-n-1]+=W[t-n-1]/Z; }
   return *max_element(load.begin(),load.end()); };
 ll lo=n, hi=40*n; while(hi-lo>max(1LL,n/2000)){ ll m=(lo+hi)/2; if(maxload(m)<=1) hi=m; else lo=m; }
 printf("n=%lld beta=%.1f  L_frac=%lld  ratio to f=%.3f\n",n,beta,hi,(double)hi/f); }
