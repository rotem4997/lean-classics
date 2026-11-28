// Erdős 710 — rigorous upper-bound certificate via the large-prime decomposition.
//
// Window W = (n, n+L] (integers n+1..n+L); f(n) = L_min + 1.
// Let z = least integer with z*z >= n+L.  Every t <= n+L has at most one prime factor > z,
// because two such primes p, q >= z+1 give pq > z^2 >= n+L.
//
//   Part 0 : the z-smooth k <= n, matched only to z-smooth targets in W.
//   Part p : for each prime p in (z, n], the k = p*r (1 <= r <= N = floor(n/p)), matched to
//            multiples p*m in W.  Since r <= n/p < z < p, these are exactly the k with P+(k) = p.
//            Here pr | pm iff r | m, so Part p is the instance "match r in [1,N] to distinct
//            m in (n/p, (n+L)/p]".
//
// Targets of different parts are disjoint: Part 0 uses z-smooth targets, Part p uses
// multiples of p (which are not z-smooth), and no target is divisible by two primes > z.
// So matchings of all parts together form a full matching, which proves f(n) <= L + 1.
// Any subgraph matching is a valid certificate, so we may cap the edges per k (cap C).
// Every matching found is re-verified edge by edge before success is reported.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;

static vector<int> off, adj, mL, mR, dist_, itp;
static bool bfs(int nl){ deque<int> q; bool f=false; for(int i=0;i<nl;i++){ if(mL[i]<0){dist_[i]=0;q.push_back(i);} else dist_[i]=-1; }
  while(!q.empty()){ int i=q.front(); q.pop_front(); for(int e=off[i];e<off[i+1];e++){ int r=adj[e]; int j=mR[r]; if(j<0) f=true; else if(dist_[j]<0){dist_[j]=dist_[i]+1;q.push_back(j);} } } return f; }
static bool dfs(int i){ for(int &e=itp[i]; e<off[i+1]; e++){ int r=adj[e]; int j=mR[r]; if(j<0 || (dist_[j]==dist_[i]+1 && dfs(j))){ mL[i]=r; mR[r]=i; e++; return true; } } dist_[i]=-1; return false; }
static int hk(int nl,int nr){ mL.assign(nl,-1); mR.assign(nr,-1); dist_.assign(nl,0); itp.assign(nl,0); int sz=0;
  for(int i=0;i<nl;i++) for(int e=off[i];e<off[i+1];e++) if(mR[adj[e]]<0){mR[adj[e]]=i;mL[i]=adj[e];sz++;break;}
  while(sz<nl && bfs(nl)){ for(int i=0;i<nl;i++) itp[i]=off[i]; for(int i=0;i<nl;i++) if(mL[i]<0 && dfs(i)) sz++; }
  return sz; }

int main(int argc,char**argv){
  ll n=atoll(argv[1]), L=atoll(argv[2]); int C=argc>3?atoi(argv[3]):24; ll D=argc>4?atoll(argv[4]):0; int C2=argc>5?atoi(argv[5]):C; ll M=n+L;
  ll z=(ll)sqrtl((long double)M); while(z*z<M) z++; while((z-1)*(z-1)>=M) z--;
  // primes up to M (odd-only bit sieve), then mark non-z-smooth numbers
  vector<uint8_t> comp((M>>1)+1,0);
  for(ll i=3;i*i<=M;i+=2) if(!comp[i>>1]) for(ll j=i*i;j<=M;j+=2*i) comp[j>>1]=1;
  auto isprime=[&](ll x){ return x==2 || (x>2 && (x&1) && !comp[x>>1]); };
  vector<uint64_t> bad((M>>6)+1,0); // bit x set <=> P+(x) > z
  auto setb=[&](ll x){ bad[x>>6]|=1ULL<<(x&63); }; auto isbad=[&](ll x){ return (bad[x>>6]>>(x&63))&1; };
  for(ll p=z+1;p<=M;p++) if(isprime(p)) for(ll x=p;x<=M;x+=p) setb(x);
  fprintf(stderr,"n=%lld L=%lld z=%lld sieve done\n",n,L,z);
  // ---- Part 0
  vector<int> widx(L,-1); int nr=0; for(ll x=n+1;x<=M;x++) if(!isbad(x)) widx[x-n-1]=nr++;
  vector<ll> K; for(ll k=n;k>=1;k--) if(!isbad(k)) K.push_back(k);
  int nl=K.size(); off.assign(nl+1,0); adj.clear();
  for(int i=0;i<nl;i++){ ll k=K[i]; off[i]=adj.size(); ll first=n/k+1, last=M/k, cnt=last-first+1;
    int Ck=(D>0 && k<=n/D)?C2:C; ll stride=max(1LL,cnt/(4LL*Ck)); int took=0;
    for(ll m=first;m<=last && took<Ck;m+=stride){ int id=widx[k*m-n-1]; if(id>=0){adj.push_back(id);took++;} } }
  off[nl]=adj.size();
  fprintf(stderr,"part0: |K|=%d targets=%d edges=%zu\n",nl,nr,adj.size());
  vector<ll> tgt(nr); for(ll x=n+1;x<=M;x++) if(widx[x-n-1]>=0) tgt[widx[x-n-1]]=x;
  vector<int>().swap(widx);
  int sz=hk(nl,nr);
  bool ok0 = (sz==nl);
  if(!ok0){ ll mx=0,mn=LLONG_MAX; for(int i=0;i<nl;i++) if(mL[i]<0){mx=max(mx,K[i]);mn=min(mn,K[i]);} fprintf(stderr,"unmatched k range [%lld,%lld]\n",mn,mx); printf("unmatched k in [%lld,%lld]\n",mn,mx); }
  if(ok0){ vector<char> used(nr,0); for(int i=0;i<nl;i++){ int r=mL[i]; ll x=tgt[r];
      if(r<0||used[r]||x%K[i]||x<=n||x>M||isbad(x)){ok0=false;break;} used[r]=1; } }
  printf("n=%lld L=%lld z=%lld part0 |K|=%d matched=%d %s\n",n,L,z,nl,sz,ok0?"OK(verified)":"FAIL"); fflush(stdout);
  vector<ll>().swap(K); vector<ll>().swap(tgt);
  // ---- Parts p
  ll nprimes=0, fails=0; ll worstN=0; double minslack=1e9; ll pworst=0;
  vector<int> mloc; vector<char> usedm;
  for(ll p=z+1;p<=n;p++){ if(!isprime(p)) continue; nprimes++;
    ll N=n/p, lo=n/p+1, hi=M/p, W=hi-lo+1;
    if(W<N){ fails++; continue; }
    // greedy r = N..1 taking the first free multiple, then HK fallback if needed
    usedm.assign(W,0); bool g=true;
    for(ll r=N;r>=1;r--){ ll m=((lo+r-1)/r)*r; bool f=false; for(;m<=hi;m+=r) if(!usedm[m-lo]){usedm[m-lo]=1;f=true;break;} if(!f){g=false;break;} }
    if(!g){ off.assign(N+1,0); adj.clear();
      for(ll r=1;r<=N;r++){ off[r-1]=adj.size(); for(ll m=((lo+r-1)/r)*r;m<=hi;m+=r) adj.push_back(m-lo); } off[N]=adj.size();
      int s=hk(N,W); bool okp=(s==N);
      if(okp){ vector<char> u(W,0); for(ll r=1;r<=N;r++){ int t=mL[r-1]; if(t<0||u[t]||(lo+t)%r){okp=false;break;} u[t]=1; } }
      if(!okp){ fails++; if(fails<=5) printf("  part p=%lld N=%lld FAILS\n",p,N); } }
    double sl=(double)W/max(1LL,N); if(N>=2 && sl<minslack){minslack=sl;pworst=p;worstN=N;}
  }
  printf("parts p in (z,n]: %lld primes, %lld failures; min window/N ratio %.3f at p=%lld (N=%lld)\n",nprimes,fails,minslack,pworst,worstN);
  printf("%s\n", (ok0&&fails==0)? "CERTIFIED: f(n) <= L+1" : "not certified");
}
