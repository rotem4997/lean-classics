// Smooth Hall model for Erdős 710: for y (prime bound) and t, A = #{k in (n/t, n] : P+(k) <= y};
// B(L) = #{x in (n, n+L] : x has a divisor k in (n/t, n] with P+(k) <= y}. Hall violated if B(L) < A.
// Output max over (y,t) of Lstar = min{L : B(L) >= A}; compare to f(n)-1 (largest infeasible L is f(n)-2).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c,char**v){ int n=atoi(v[1]); int Lmax=atoi(v[2]); int T=atoi(v[3]); int PMAX=c>4?atoi(v[4]):400;
  int M=n+Lmax+1; int *P=calloc(M+1,sizeof(int)); // largest prime factor
  for(int i=2;i<=M;i++) if(!P[i]) for(int j=i;j<=M;j+=i) P[j]=i;
  int primes[200],np=0; for(int p=2;p<=PMAX && np<200;p++) if(P[p]==p) primes[np++]=p;
  char *hit=malloc(Lmax+2); int bestL=-1,by=0,bt=0;
  for(int yi=0;yi<np;yi++){ int y=primes[yi];
    for(int t=2;t<=T;t++){ int lo=n/t+1; int A=0; for(int k=lo;k<=n;k++) if(P[k]<=y || k==1) A++;
      memset(hit,0,Lmax+2);
      for(int k=lo;k<=n;k++) if(P[k]<=y) for(long x=((long)n/k+1)*k; x<=n+Lmax; x+=k) hit[x-n]=1;
      int B=0, Ls=-1; for(int L=1;L<=Lmax;L++){ B+=hit[L]; if(B>=A){Ls=L;break;} }
      if(Ls<0) Ls=Lmax+1;
      if(Ls>bestL){bestL=Ls;by=y;bt=t;} } }
  printf("n=%d  model: max_{y,t} L* = %d at y=%d t=%d  => predicted f(n) >= %d\n",n,bestL,by,bt,bestL+1);
}
