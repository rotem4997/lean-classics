// Multiplicative-weights load balancing for the fractional matching at window L; then dump features of W(t).
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){ ll n=atoll(v[1]),L=atoll(v[2]); int it=atoi(v[3]); ll M=n+L;
 vector<int> tau(L,0); for(ll k=1;k<=n;k++) for(ll t=(n/k+1)*k;t<=M;t+=k) tau[t-n-1]++;
 vector<double> W(L,1.0), load(L);
 for(int r=0;r<it;r++){ fill(load.begin(),load.end(),0);
   for(ll k=1;k<=n;k++){ double Z=0; for(ll t=(n/k+1)*k;t<=M;t+=k) Z+=W[t-n-1];
     for(ll t=(n/k+1)*k;t<=M;t+=k) load[t-n-1]+=W[t-n-1]/Z; }
   double mx=*max_element(load.begin(),load.end());
   if(r%25==0||r==it-1) fprintf(stderr,"iter %d maxload %.4f\n",r,mx);
   for(ll i=0;i<L;i++) W[i]=min(1.0,W[i]/max(load[i],1e-12)); }
 // features: tau_n, largest prime factor, smallest prime factor
 FILE*fo=fopen("mwu_feat.txt","w"); for(ll i=0;i<L;i++){ ll t=n+1+i,x=t,lp=1,sp=0; for(ll p=2;p*p<=x;p++) while(x%p==0){ if(!sp) sp=p; lp=p; x/=p;} if(x>1){ if(!sp) sp=x; lp=max(lp,x);} 
   fprintf(fo,"%lld %d %lld %lld %.6g %.4f\n",t,tau[i],lp,sp,W[i],load[i]); } fclose(fo); }
