// Extract the Hall violator (Konig) for y-smooth k in (n/T,n] at window L, and profile it.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
ll n; int T; vector<int> pr; vector<ll> K;
void gen(size_t i,ll v){ if(v>n/T) K.push_back(v); for(size_t j=i;j<pr.size();j++){ if(v>n/pr[j]) break; gen(j,v*pr[j]); } }
vector<int> off,adj,mL,mR,dst,itp;
bool bfs(int nl){queue<int>q;bool f=false;for(int i=0;i<nl;i++){if(mL[i]<0){dst[i]=0;q.push(i);}else dst[i]=-1;}
 while(!q.empty()){int i=q.front();q.pop();for(int e=off[i];e<off[i+1];e++){int j=mR[adj[e]];if(j<0)f=true;else if(dst[j]<0){dst[j]=dst[i]+1;q.push(j);}}}return f;}
bool dfs(int i){for(int&e=itp[i];e<off[i+1];e++){int r=adj[e],j=mR[r];if(j<0||(dst[j]==dst[i]+1&&dfs(j))){mL[i]=r;mR[r]=i;e++;return true;}}dst[i]=-1;return false;}
int main(int c,char**v){ n=atoll(v[1]); int y=atoi(v[2]); T=atoi(v[3]); double lam=atof(v[4]); ll L=(ll)(lam*n);
 for(int p=2;p<=y;p++){bool ok=true;for(int q=2;q*q<=p;q++)if(p%q==0)ok=false;if(ok)pr.push_back(p);}
 gen(0,1); int nl=K.size(); vector<ll> xs;
 for(ll k:K) for(ll x=(n/k+1)*k;x<=n+L;x+=k) xs.push_back(x);
 sort(xs.begin(),xs.end()); xs.erase(unique(xs.begin(),xs.end()),xs.end());
 off.assign(nl+1,0); for(int i=0;i<nl;i++){off[i]=adj.size(); for(ll x=(n/K[i]+1)*K[i];x<=n+L;x+=K[i]) adj.push_back(lower_bound(xs.begin(),xs.end(),x)-xs.begin());} off[nl]=adj.size();
 mL.assign(nl,-1); mR.assign(xs.size(),-1); dst.assign(nl,0); int m=0;
 while(bfs(nl)){itp.assign(off.begin(),off.end()-1); for(int i=0;i<nl;i++) if(mL[i]<0&&dfs(i)) m++;}
 // Konig: Z = left vertices reachable from unmatched left via alternating paths
 vector<char> inZ(nl,0); queue<int> q; for(int i=0;i<nl;i++) if(mL[i]<0){inZ[i]=1;q.push(i);}
 vector<char> seenR(xs.size(),0);
 while(!q.empty()){int i=q.front();q.pop(); for(int e=off[i];e<off[i+1];e++){int r=adj[e]; if(seenR[r]) continue; seenR[r]=1; int j=mR[r]; if(j>=0&&!inZ[j]){inZ[j]=1;q.push(j);}}}
 ll Z=0,NZ=0; for(int i=0;i<nl;i++) Z+=inZ[i]; for(size_t r=0;r<xs.size();r++) NZ+=seenR[r];
 printf("n=%lld y=%d T=%d lam=%.3f |K|=%d matched=%d deficiency=%d |Z|=%lld |N(Z)|=%lld\n",n,y,T,lam,nl,m,nl-m,Z,NZ);
 // profile Z vs K: by w=n/k bucket and by largest prime factor
 map<int,pair<ll,ll>> byW, byP;
 for(int i=0;i<nl;i++){ int wb=(int)floor(2*log2((double)n/K[i])); ll x=K[i]; int P=1; for(int p:pr) if(x%p==0) P=p;
   byW[wb].first++; byP[P].first++; if(inZ[i]){byW[wb].second++; byP[P].second++;} }
 map<int,pair<ll,ll>> byR; for(int i=0;i<nl;i++){ if((double)n/K[i]>8) continue; ll x=K[i], r=1; for(int p:pr) if(p>13) while(x%p==0){x/=p; r*=p;} int b=(int)floor(log(r)); auto&t=byR[b]; t.first++; if(inZ[i]) t.second++; }
 printf("w<8: by ln(r), r = part with primes in (13,y]:\n"); for(auto&[b,pq]:byR) printf("  ln r in [%2d,%2d): %7lld %.3f\n",b,b+1,pq.first,(double)pq.second/pq.first);
 map<int,pair<ll,ll>> byC; for(int i=0;i<nl;i++){ if((double)n/K[i]>8) continue; ll x=K[i]; int cnt=0; for(int p:pr) if(p>13) while(x%p==0){x/=p; cnt++;} auto&t=byC[cnt]; t.first++; if(inZ[i]) t.second++; }
 printf("w<8: by number of prime factors >13 (with multiplicity):\n"); for(auto&[b,pq]:byC) printf("  %d: %7lld %.3f\n",b,pq.first,(double)pq.second/pq.first);
 printf("w=n/k bucket [2^(b/2)] : |K|  |Z|  fraction\n"); for(auto&[b,pq]:byW) printf("  w~%6.2f  %7lld %7lld  %.3f\n",pow(2,b/2.0),pq.first,pq.second,(double)pq.second/pq.first);
 printf("largest prime P : |K| |Z| fraction\n"); for(auto&[P,pq]:byP) printf("  P=%3d  %7lld %7lld  %.3f\n",P,pq.first,pq.second,(double)pq.second/pq.first);
}
