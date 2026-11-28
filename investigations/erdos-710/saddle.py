# Saddle-point counts for "half-space" sets:
#   N(H,theta) = #{k : log k <= H, sum_{p>a} e_p log(p/a) <= theta}
# p<=a free; p>a penalised by log(p/a) (only primes with penalty <= theta can occur).
import numpy as np
from math import log, sqrt, pi, exp
from scipy.optimize import brentq, fsolve
_c={}
def P_upto(x):
    x=int(x)
    if x not in _c:
        m=np.ones(x+1,bool); m[:2]=False
        for i in range(2,int(x**.5)+1):
            if m[i]: m[i*i::i]=False
        _c[x]=np.nonzero(m)[0].astype(float)
    return _c[x]
def logN(H,a,theta):
    P=P_upto(a*exp(theta)+1e-9); lp=np.log(P); ph=np.maximum(0.0,np.log(P/a))
    if theta<=1e-12:
        lp=lp[P<=a]
        g=lambda s: (lp*np.exp(-s*lp)/(1-np.exp(-s*lp))).sum()-H
        s=brentq(g,1e-8,5); z=np.exp(-s*lp)
        d=(lp*lp*z/(1-z)**2).sum()
        return s*H-np.log(1-z).sum()-log(s*sqrt(2*pi*d))
    def eqs(x):
        s,b=np.exp(x); z=np.exp(-s*lp-b*ph); g=z/(1-z)
        return [(lp*g).sum()-H,(ph*g).sum()-theta]
    x=fsolve(eqs,[log(0.3),log(2.0)],xtol=1e-12); s,b=np.exp(x)
    z=np.exp(-s*lp-b*ph); g2=z/(1-z)**2
    a11=(lp*lp*g2).sum(); a12=(lp*ph*g2).sum(); a22=(ph*ph*g2).sum()
    return s*H+b*theta-np.log(1-z).sum()-log(s*b*2*pi*sqrt(a11*a22-a12*a12))
if __name__=="__main__":
    print("Psi(1e8,37): saddle", exp(logN(log(1e8),37,0)), " exact 152482")
