# Exact-representation superset for N(S), S = half-space {phi <= theta} in (n/T,n]:
# t in N(S) => t = q*t' with q = largest prime of t in (a,M] (M=T(1+lam)), t' has no prime in (q,M],
# phi(t') <= theta;  or t has no prime in (a,M] and phi(t) <= theta.  Each t counted once.
import numpy as np, warnings, sys
from math import log, sqrt, exp
from scipy.optimize import brentq
from scipy.special import logsumexp
from saddle import P_upto
import importlib.util,types
exec(open('asym3.py').read().split('for logn in')[0])
warnings.filterwarnings("ignore")
def prefix_tables(a,theta,dphi):
    R=P_upto(a*exp(theta)+1e-9); R=R[R>a]; nb=int(theta/dphi)+1
    Omax=min(400,int(theta/max(np.log(R/a).min(),1e-9))+1) if len(R) else 0
    cnt=np.zeros((Omax+1,nb)); cnt[0,0]=1.0; snaps=[cnt.copy()]
    for r in R:
        b=max(1,int(round(log(r/a)/dphi)))
        for O in range(1,Omax+1): cnt[O,b:]+=cnt[O-1,:nb-b]
        snaps.append(cnt.copy())
    return R,snaps        # snaps[j] = table using the first j primes of R
def logsum_table(tab,G,H,h,a,dphi,extra=0.0):
    O,B=np.nonzero(tab); w=np.log(tab[O,B]); sh=O*log(a)+B*dphi+extra
    return logsumexp(w+slab(G,H+h-sh,H-sh))
def lam_c(H,a,theta,T,G,dphi=0.004):
    R,snaps=prefix_tables(a,max(theta,1e-9),dphi)
    full=snaps[-1]
    O,B=np.nonzero(full); w=np.log(full[O,B]); sh=O*log(a)+B*dphi
    lsrc=logsumexp(w+slab(G,H-sh,H-log(T)-sh))
    Qall=P_upto(int(a*T*10)); Qall=Qall[Qall>a]
    def deficit(lam):
        M=T*(1+lam); h=log(1+lam)
        # no qualifying prime: rough primes only from (M, a e^theta]
        hiR=R[R>M]
        if len(hiR)==0: parts=[slab(G,np.array([H+h]),np.array([H]))]
        else:
            # small table over hiR only
            nb=snaps[0].shape[1]; c=np.zeros_like(snaps[0]); c[0,0]=1
            for r in hiR:
                b=max(1,int(round(log(r/a)/dphi)))
                for o in range(1,c.shape[0]): c[o,b:]+=c[o-1,:nb-b]
            parts=[np.array([logsum_table(c,G,H,h,a,dphi)])]
        for q in Qall[Qall<=M]:
            j=np.searchsorted(R,q,side='right')       # primes of R that are <= q
            tab=snaps[j]
            hiR=R[R>M]
            if len(hiR):     # t' may also use rough primes above M
                tab=tab.copy(); nb=tab.shape[1]
                for r in hiR:
                    if r<=q: continue
                    b=max(1,int(round(log(r/a)/dphi)))
                    for o in range(1,tab.shape[0]): tab[o,b:]+=tab[o-1,:nb-b]
            parts.append(np.array([logsum_table(tab,G,H,h,a,dphi,extra=log(q))]))
        return logsumexp(np.concatenate(parts))-lsrc
    if deficit(0.05)>=0: return 0.0
    hi=0.05
    while deficit(hi)<0 and hi<1e5: hi*=1.3
    return brentq(deficit,hi/1.3,hi,xtol=1e-4)
if __name__=="__main__":
    for logn in [float(x) for x in sys.argv[1:]]:
        H=logn; ll=log(H); lam0=sqrt(H/ll); a0=4*H/ll; res={}
        for th in [0.0,0.15,0.3,0.6]:
            best=(0,None)
            for fa in (0.35,0.5,0.7,1.0,1.4):
                a=a0*fa; G=PsiGrid(a,H+5)
                for fT in (0.5,0.8,1.2,1.7,2.4,3.4,5):
                    T=lam0*fT
                    try: l=lam_c(H,a,th,T,G)
                    except Exception as e: continue
                    if l>best[0]: best=(l,(round(a,1),round(T,1)))
            res[th]=best
        print(f"log n={H:9.1f} "+"  ".join(f"th={th}: {v[0]/lam0:.4f}{v[1]}" for th,v in res.items()),flush=True)
