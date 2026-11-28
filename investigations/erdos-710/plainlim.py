import numpy as np, sys, warnings
from math import log, sqrt
from scipy.optimize import brentq, minimize_scalar
exec(open('asym3.py').read().split('for logn in')[0])
warnings.filterwarnings("ignore")
def lam_plain(H,a,T,G):
    # S = a-smooth in (n/T,n]; N(S) within (T(1+lam))... use exact containment: targets are
    # max(a,T(1+lam))-smooth; for T(1+lam)<=a they are a-smooth.
    ls=slab(G,np.array([H]),np.array([H-log(T)]))[0]
    f=lambda lam: slab(G,np.array([H+log(1+lam)]),np.array([H]))[0]-ls
    hi=a/T-1
    if hi<=0 or f(1e-3)>=0: return 0.0
    if f(hi)<0: return hi
    return brentq(f,1e-3,hi,xtol=1e-5)
from math import exp
for H in [float(x) for x in sys.argv[1:]]:
    ll=log(H); lam0=sqrt(H/ll); best=0
    for fa in np.linspace(0.3,3,19):
        a=4*H/ll*fa; G=PsiGrid(a,H+5)
        r=minimize_scalar(lambda lt:-lam_plain(H,a,exp(lt),G),bounds=(0.1,log(a)),method='bounded')
        best=max(best,-r.fun)
    print(f"log n={H:9.1f}  plain-smooth counting bound / lam0 = {best/lam0:.4f}   (limit 2/sqrt(e)=1.2131)",flush=True)
