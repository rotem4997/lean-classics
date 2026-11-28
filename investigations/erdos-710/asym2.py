import numpy as np, warnings
from math import log, sqrt, exp, pi
from scipy.optimize import brentq
from scipy.special import logsumexp
from saddle import P_upto
warnings.filterwarnings("ignore")
_ps={}
def logPsi(Hs,a):
    """log Psi(e^H, a) via 1-D saddle point, vectorised over Hs."""
    lp=np.log(P_upto(a))
    out=[]
    for H in np.atleast_1d(Hs):
        if H<=0: out.append(0.0 if H>=0 else -np.inf); continue
        g=lambda s:(lp*np.exp(-s*lp)/(1-np.exp(-s*lp))).sum()-H
        s=brentq(g,1e-10,20); z=np.exp(-s*lp); d=(lp*lp*z/(1-z)**2).sum()
        out.append(s*H-np.log(1-z).sum()-log(s*sqrt(2*pi*d)))
    return np.array(out)
def rough_table(a,thmax,dphi=0.01):
    """count[O][b] = number of products of O primes >a with total penalty in bin b (penalty=log(q/a))."""
    Q=P_upto(a*exp(thmax)); Q=Q[Q>a]; ph=np.log(Q/a)
    nb=int(thmax/dphi)+1; Omax=int(thmax/max(ph.min(),1e-9))+1; Omax=min(Omax,400)
    cnt=np.zeros((Omax+1,nb)); cnt[0,0]=1.0
    for f in ph:                       # unbounded knapsack over primes
        b=int(round(f/dphi))
        if b<1: b=1
        for O in range(1,Omax+1):
            cnt[O,b:]+=cnt[O-1,:nb-b]
    return cnt,dphi
def logN(H,a,theta,tab):
    cnt,dphi=tab; nb=int(theta/dphi)+1
    O,B=np.nonzero(cnt[:,:nb])
    if len(O)==0: return -np.inf
    shift=O*log(a)+B*dphi
    return logsumexp(np.log(cnt[O,B])+logPsi(H-shift,a))
def lam_c(H,a,theta,T,tab):
    src=np.logaddexp(logN(H,a,theta,tab), 0)  # placeholder to keep types
    ls1=logN(H,a,theta,tab); ls0=logN(H-log(T),a,theta,tab)
    lsrc=ls1+np.log1p(-np.exp(ls0-ls1))
    def deficit(lam):
        Phi=max(0.0,log(T*(1+lam)/a)); th2=theta+Phi
        lt1=logN(H+log(1+lam),a,th2,tab); lt0=logN(H,a,th2,tab)
        return lt1+np.log1p(-np.exp(lt0-lt1))-lsrc
    if deficit(0.05)>=0: return 0.0
    hi=0.05
    while deficit(hi)<0 and hi<1e5: hi*=1.4
    return brentq(deficit,hi/1.4,hi,xtol=1e-4)
if __name__=="__main__":
    import sys
    for logn in [float(x) for x in sys.argv[1:]]:
        H=logn; ll=log(H); lam0=sqrt(H/ll); a0=4*H/ll
        res={}
        for th in [0.0,0.25,0.5,1.0]:
            best=(0,None)
            for fa in (0.5,0.7,1.0,1.4,2.0,2.8):
                a=a0*fa
                Phimax=log(a)+2  # generous
                tab=rough_table(a,th+Phimax,0.01 if a<2000 else 0.02)
                for fT in (0.6,1.0,1.5,2.2,3.2,4.5,6.5):
                    T=lam0*fT
                    try: l=lam_c(H,a,th,T,tab)
                    except Exception as e: continue
                    if l>best[0]: best=(l,(round(a,1),round(T,2)))
            res[th]=best
        print(f"log n={H:9.1f}  "+"  ".join(f"theta={th}: {v[0]/lam0:.4f}{v[1]}" for th,v in res.items()),flush=True)
