// "Append a prime" scheme: for k, theta=(n+L)/k, u=part of k with primes<=theta,
// q = nextprime(max(P+(u), n/k)); need k*q in (n,n+L]. Count stuck k and collisions.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){ ll n=atoll(v[1]); double lam=atof(v[2]); ll L=(ll)(lam*n);
 ll LIM=n+L+10; vector<int> spf(LIM+1,0); for(ll i=2;i<=LIM;i++) if(!spf[i]) for(ll j=i;j<=LIM;j+=i) if(!spf[j]) spf[j]=i;
 vector<int> nxt(LIM+2); int np=0; for(ll i=LIM;i>=0;i--){ if(i>=2&&spf[i]==i) np=i; nxt[i]=np; }
 unordered_map<ll,int> owner; owner.reserve(2*n); ll stuck=0, coll=0, stuckTop=0;
 for(ll k=1;k<=n;k++){ double th=(double)(n+L)/k; ll x=k, pu=1;
   while(x>1){ int p=spf[x]; while(x%p==0) x/=p; if(p<=th) pu=max(pu,(ll)p); }
   ll lo=max(pu, n/k); ll q = nxt[lo+1]; // smallest prime > lo
   if(q==0 || (double)q>th || k*q<=n){ stuck++; if(k>n/4) stuckTop++; continue; }
   ll t=k*q; auto it=owner.find(t); if(it!=owner.end()) coll++; else owner[t]=k; }
 printf("n=%lld lam=%.2f stuck=%lld (%.4f%%, top quarter %lld) collisions=%lld (%.4f%%)\n",n,lam,stuck,100.0*stuck/n,stuckTop,coll,100.0*coll/n);
}
