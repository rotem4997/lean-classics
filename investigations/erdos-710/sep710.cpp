// Separation by largest prime factor: k with P+(k)=p (p>w) matched only to targets t with P+(t)=p;
// w-smooth k matched to w-smooth targets. Parts are disjoint, so feasibility of all parts => f(n) <= L+1.
// Usage: ./sep710 n L w   -> prints feasible parts / first failing class
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
static vector<int> off,adj,mL,mR,dst,itp;
static bool bfs(int nl){deque<int>q;bool f=false;for(int i=0;i<nl;i++){if(mL[i]<0){dst[i]=0;q.push_back(i);}else dst[i]=-1;}
 while(!q.empty()){int i=q.front();q.pop_front();for(int e=off[i];e<off[i+1];e++){int j=mR[adj[e]];if(j<0)f=true;else if(dst[j]<0){dst[j]=dst[i]+1;q.push_back(j);}}}return f;}
static bool dfs(int i){for(int&e=itp[i];e<off[i+1];e++){int r=adj[e],j=mR[r];if(j<0||(dst[j]==dst[i]+1&&dfs(j))){mL[i]=r;mR[r]=i;e++;return true;}}dst[i]=-1;return false;}
static int hk(int nl,int nr){mL.assign(nl,-1);mR.assign(nr,-1);dst.assign(nl,0);itp.assign(nl,0);int s=0;
 for(int i=0;i<nl;i++)for(int e=off[i];e<off[i+1];e++)if(mR[adj[e]]<0){mR[adj[e]]=i;mL[i]=adj[e];s++;break;}
 while(s<nl&&bfs(nl)){for(int i=0;i<nl;i++)itp[i]=off[i];for(int i=0;i<nl;i++)if(mL[i]<0&&dfs(i))s++;}return s;}
int main(int c,char**v){ll n=atoll(v[1]),L=atoll(v[2]),w=atoll(v[3]),M=n+L;
 vector<int> P(M+1,1); for(ll p=2;p<=M;p++) if(P[p]==1) for(ll x=p;x<=M;x+=p) P[x]=p; // largest prime factor
 // group k by class: class = P+(k) if > w, else 0
 map<ll,vector<ll>> K; for(ll k=1;k<=n;k++){ll cl=P[k]>w?P[k]:0; K[cl].push_back(k);}
 vector<int> tid(L,-1); ll fails=0,worst=-1; ll tot=0;
 for(auto&[cl,ks]:K){ int nl=ks.size(); off.assign(nl+1,0); adj.clear(); int nr=0; vector<ll> ts;
   // targets of this class
   if(cl==0){ for(ll t=n+1;t<=M;t++) if(P[t]<=w){tid[t-n-1]=nr++;} }
   else { for(ll t=((n/cl)+1)*cl;t<=M;t+=cl) if(P[t]==cl) tid[t-n-1]=nr++; }
   for(int i=0;i<nl;i++){ll k=ks[i]; off[i]=adj.size(); for(ll t=(n/k+1)*k;t<=M;t+=k){int id=tid[t-n-1]; if(id>=0) adj.push_back(id);} }
   off[nl]=adj.size(); int s=(nr>=nl)?hk(nl,nr):-1;
   if(s!=nl){fails++; if(fails<=8) printf("  class %lld: |K|=%d targets=%d matched=%d\n",cl,nl,nr,s);}
   // reset tid
   if(cl==0){ for(ll t=n+1;t<=M;t++) tid[t-n-1]=-1; } else { for(ll t=((n/cl)+1)*cl;t<=M;t+=cl) tid[t-n-1]=-1; }
 }
 printf("n=%lld L=%lld w=%lld classes=%zu failures=%lld %s\n",n,L,w,K.size(),fails,fails?"":"CERTIFIED");}
