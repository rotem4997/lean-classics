// For each prime p in (w, pmax], minimal global window L_p such that class p (k with P+(k)=p -> t with P+(t)=p) is feasible.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
static vector<int> off,adj,mL,mR,dst,itp;
static bool bfs(int nl){deque<int>q;bool f=false;for(int i=0;i<nl;i++){if(mL[i]<0){dst[i]=0;q.push_back(i);}else dst[i]=-1;}
 while(!q.empty()){int i=q.front();q.pop_front();for(int e=off[i];e<off[i+1];e++){int j=mR[adj[e]];if(j<0)f=true;else if(dst[j]<0){dst[j]=dst[i]+1;q.push_back(j);}}}return f;}
static bool dfs(int i){for(int&e=itp[i];e<off[i+1];e++){int r=adj[e],j=mR[r];if(j<0||(dst[j]==dst[i]+1&&dfs(j))){mL[i]=r;mR[r]=i;e++;return true;}}dst[i]=-1;return false;}
static int hk(int nl,int nr){mL.assign(nl,-1);mR.assign(nr,-1);dst.assign(nl,0);itp.assign(nl,0);int s=0;
 for(int i=0;i<nl;i++)for(int e=off[i];e<off[i+1];e++)if(mR[adj[e]]<0){mR[adj[e]]=i;mL[i]=adj[e];s++;break;}
 while(s<nl&&bfs(nl)){for(int i=0;i<nl;i++)itp[i]=off[i];for(int i=0;i<nl;i++)if(mL[i]<0&&dfs(i))s++;}return s;}
vector<int> P;
bool feas(ll n,ll p,ll L){ // r <= n/p with P+(r)<=p ; m in (n/p,(n+L)/p] with P+(m)<=p
 ll N=n/p, lo=N+1, hi=(n+L)/p; vector<int> id(max(0LL,hi-lo+1),-1); int nr=0;
 for(ll m=lo;m<=hi;m++) if(P[m]<=p) id[m-lo]=nr++;
 vector<ll> R; for(ll r=1;r<=N;r++) if(P[r]<=p) R.push_back(r);
 int nl=R.size(); if(nr<nl) return false; off.assign(nl+1,0); adj.clear();
 for(int i=0;i<nl;i++){ll r=R[i];off[i]=adj.size();for(ll m=((lo+r-1)/r)*r;m<=hi;m+=r) if(id[m-lo]>=0) adj.push_back(id[m-lo]);}
 off[nl]=adj.size(); return hk(nl,nr)==nl;}
int main(int c,char**v){ll n=atoll(v[1]),L=atoll(v[2]),w=atoll(v[3]),pmax=atoll(v[4]); ll M=(n+L)/w+10;
 P.assign(M+1,1); for(ll q=2;q<=M;q++) if(P[q]==1) for(ll x=q;x<=M;x+=q) P[x]=q;
 double worst=0; ll pw=0;
 for(ll p=w+1;p<=pmax;p++){ if(P[p]!=p) continue; ll a=0,b=L; while(b-a>1){ll m=(a+b)/2; if(feas(n,p,m)) b=m; else a=m;}
   double r=(double)b/L; if(r>worst){worst=r;pw=p;} if(p<w+40||p%500<2) printf("p=%lld N=%lld L_p/L=%.3f\n",p,n/p,r); }
 printf("max over p in (%lld,%lld]: L_p/L=%.3f at p=%lld\n",w,pmax,worst,pw);}
