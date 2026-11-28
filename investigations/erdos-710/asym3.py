# Sharper criterion for half-space S = {k in (n/T,n] : phi(k) <= theta}, phi(k)=sum_{p>a} e_p log(p/a).
# A target t is in N(S) only if t = k*m with m | t, m <= M := T(1+lam); since M < a^2, m carries
# at most one prime q > a. Hence |N(S)| <= #{t: phi(t)<=theta} + sum_{a<q<=M} #{t = q*t': phi(t')<=theta}.
import numpy as np, warnings, sys
from math import log, sqrt, exp, pi
from scipy.optimize import brentq
from scipy.special import logsumexp
from saddle import P_upto
from asym2 import rough_table
warnings.filterwarnings("ignore")
class PsiGrid:
    def __init__(s,a,Hmax):
        lp=np.log(P_upto(a)); s.Hs=np.linspace(0.5,Hmax,2000); vals=[]
        for H in s.Hs:
            g=lambda x:(lp*np.exp(-x*lp)/(1-np.exp(-x*lp))).sum()-H
            x=brentq(g,1e-12,30); z=np.exp(-x*lp); d=(lp*lp*z/(1-z)**2).sum()
            vals.append(x*H-np.log(1-z).sum()-log(x*sqrt(2*pi*d)))
        s.v=np.array(vals)
    def __call__(s,H):
        H=np.asarray(H,float); out=np.interp(H,s.Hs,s.v)
        out=np.where(H<s.Hs[0],np.log(np.maximum(np.exp(H),1.0)) if False else np.where(H<0,-np.inf,0.0),out)
        return out
def slab(G,H1,H0):   # log of Psi(e^H1)-Psi(e^H0), H1>H0
    l1=G(H1); l0=G(H0); return l1+np.log1p(-np.exp(np.minimum(l0-l1,0)-1e-15))
def lam_c(H,a,theta,T,tab,G):
    cnt,dphi=tab; nb=int(theta/dphi)+1; O,B=np.nonzero(cnt[:,:nb]); w=np.log(cnt[O,B]); sh=O*log(a)+B*dphi
    lsrc=logsumexp(w+slab(G,H-sh,H-log(T)-sh))
    Qall=P_upto(a*T*20); Qall=Qall[Qall>a]
    def deficit(lam):
        M=T*(1+lam); Q=Qall[Qall<=M]; h=log(1+lam)
        parts=[w+slab(G,H+h-sh,H-sh)]
        if len(Q): 
            lq=np.log(Q)[:,None]; parts.append((w[None,:]+slab(G,H+h-sh[None,:]-lq,H-sh[None,:]-lq)).ravel())
        return logsumexp(np.concatenate(parts))-lsrc
    if deficit(0.05)>=0: return 0.0
    hi=0.05
    while deficit(hi)<0 and hi<1e5: hi*=1.3
    return brentq(deficit,hi/1.3,hi,xtol=1e-4)
for logn in [float(x) for x in sys.argv[1:]]:
    H=logn; ll=log(H); lam0=sqrt(H/ll); a0=4*H/ll; res={}
    for th in [0.0,0.15,0.3,0.6]:
        best=(0,None)
        for fa in (0.35,0.5,0.7,1.0,1.4,2.0):
            a=a0*fa; G=PsiGrid(a,H+5); tab=rough_table(a,max(th,0.01),0.005 if a<3000 else 0.01)
            for fT in (0.5,0.8,1.2,1.7,2.4,3.4,5,7):
                T=lam0*fT
                if T*(1+3*lam0)>=a*a: continue
                try: l=lam_c(H,a,th,T,tab,G)
                except Exception: continue
                if l>best[0]: best=(l,(round(a,1),round(T,1)))
        res[th]=best
    print(f"log n={H:9.1f} "+"  ".join(f"th={th}: {v[0]/lam0:.4f}{v[1]}" for th,v in res.items()),flush=True)
