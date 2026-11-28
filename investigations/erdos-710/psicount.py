# Counting lower bound: S = y-smooth k in (n/T, n]. If T(1+lam) <= y, every multiple of k in the
# window is y-smooth, so |N(S)| <= Psi(n(1+lam), y) - Psi(n, y). Hall fails if that is < |S|.
import sys
from functools import lru_cache
from math import log, sqrt
sys.setrecursionlimit(100000)
P=[p for p in range(2,400) if all(p%q for q in range(2,int(p**.5)+1))]
@lru_cache(maxsize=None)
def psi(x,i):            # numbers <= x with all prime factors in P[0..i]
    if x<1: return 0
    if i<0: return 1
    if P[i]==2: return x.bit_length()   # powers of 2 up to x
    return psi(x,i-1)+psi(x//P[i],i)
def lam_count(n):
    best=(0,None)
    for i,y in enumerate(P):
        if y>8*log(n): break
        for T in range(2,y):
            # largest lam with T(1+lam)<=y and targets < sources
            S=psi(n,i)-psi(n//T,i); lo,hi=0.0,y/T-1
            if hi<=0: continue
            if psi(int(n*(1+hi)),i)-psi(n,i) < S: lam=hi
            else:
                for _ in range(40):
                    m=(lo+hi)/2
                    if psi(int(n*(1+m)),i)-psi(n,i) < S: lo=m
                    else: hi=m
                lam=lo
            if lam>best[0]: best=(lam,(y,T))
    return best
for e in [5,6,7,8,10,12,15,20,30,40]:
    n=10**e; l,(y,T)=lam_count(n); ln=log(n); ll=log(ln)
    print(f"1e{e}: counting LB f/n>{l:.4f} (y={y},T={T})  /sqrt(ln/lnln)={l/sqrt(ln/ll):.4f}", flush=True)
