// Erdős-style construction of odd n in A: n = product of distinct primes p with pi(p) | L,
// and n = -c (mod L) [c=3: F_{n+2}=F_{-1}=1; c=1: F_{n+2}=F_1=1], n = R (mod 24).
// For each constructed n we test whether n-1 (and n+1, n-2) are in A.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 M;
static inline u64 mm(u64 a,u64 b){return (u128)a*b%M;}
static u64 fibm(u64 k){u64 a=0,b=1%M; for(int i=63-__builtin_clzll(k);i>=0;i--){ u64 c=mm(a,(2*b%M+M-a)%M), d=(mm(a,a)+mm(b,b))%M; if((k>>i)&1){a=d;b=(c+d)%M;} else {a=c;b=d;} } return a;}
static int inA(u64 n){ if(n<2) return 0; M=n; return fibm(n+2)==1%n; }
static long long egcd(long long a,long long b,long long&x,long long&y){ if(!b){x=1;y=0;return a;} long long x1,y1; long long g=egcd(b,a%b,x1,y1); x=y1; y=x1-(a/b)*y1; return g; }
static u64 inv(u64 a,u64 m){ long long x,y; egcd((long long)(a%m),(long long)m,x,y); x%=(long long)m; if(x<0)x+=m; return x; }
vector<u64> P; u64 Lm, X, Y1, Y2;
void enumh(const vector<u64>&h, size_t i, u64 prod, u64 lim, vector<u64>&out){
  out.push_back(prod);
  for(size_t j=i;j<h.size();j++){ if(prod > lim/h[j]) break; enumh(h,j+1,prod*h[j],lim,out); } }
int main(int argc,char**argv){
  u64 L=strtoull(argv[1],0,10); int c=atoi(argv[2]); int R=atoi(argv[3]); X=strtod(argv[4],0); Y1=strtod(argv[5],0);
  { ifstream f("pis.txt"); u64 p,pi; while(f>>p>>pi) if(L%pi==0 && L%p && p%3) P.push_back(p); }
  // modulus m = lcm(L,24); target residue t with t = -c mod L, t = R mod 24
  u64 g=__gcd(L,(u64)24); Lm=L/g*24; u64 t=0; bool ok=false;
  for(u64 k=0;k<Lm/L;k++){ u64 x=(L*k + (L - c%L))%Lm; if(x%24==(u64)R){t=x;ok=true;break;} }
  if(!ok){fprintf(stderr,"incompatible\n");return 1;}
  vector<u64> h1,h2; for(size_t i=0;i<P.size();i++) (i%2?h2:h1).push_back(P[i]);
  vector<u64> s1,s2; enumh(h1,0,1,Y1,s1); Y2=X/Y1; enumh(h2,0,1,Y2,s2);
  fprintf(stderr,"L=%llu m=%llu primes=%zu |S1|=%zu |S2|=%zu target=%llu\n",L,Lm,P.size(),s1.size(),s2.size(),t);
  unordered_map<u64, vector<u64>> H; H.reserve(s2.size()*2);
  for(u64 b: s2) H[b%Lm].push_back(b);
  u64 made=0, pairsEO=0, pairsOE=0, bad=0;
  for(u64 a: s1){ u64 need = (u128)t*inv(a%Lm,Lm)%Lm; auto it=H.find(need); if(it==H.end()) continue;
    for(u64 b: it->second){ if(a>X/b) continue; u64 n=a*b; if(n<1000) continue; made++;
      if(!inA(n)){bad++; continue;}
      int lo=inA(n-1), hi=inA(n+1);
      if(lo){pairsEO++; printf("EVEN-ODD pair e=%llu, n=e+1=%llu\n",n-1,n); if(inA(n-2)||hi) printf("TRIPLE near %llu\n",n);}
      if(hi){pairsOE++; printf("ODD-EVEN pair %llu,%llu\n",n,n+1);} fflush(stdout);} }
  fprintf(stderr,"constructed %llu odd members (failed check %llu); (even,odd) pairs %llu; (odd,even) %llu\n",made,bad,pairsEO,pairsOE);
}
