# Constant in the conditional theorem (CONDITIONAL_PROOF.md).
# sigma*: 2*s*(1-log s) = 1 (smallest log-share of primes whose preceding gaps can carry
# all chain blocks, under exponential gap statistics).  C(a) solves
#   C/(C-a) * log(1 + (1 - sigma* a^2)/(a C)) = 1;   c1 = min_a C(a).
# Also checks by brute force that the full-blocking point is the maximiser of the load.
import numpy as np
from math import log, sqrt
from scipy.optimize import brentq, minimize_scalar
ss = brentq(lambda s: 2*s*(1-log(s))-1, 1e-9, 0.5)
Cof = lambda a: brentq(lambda C: C/(C-a)*log(1+(1-ss*a*a)/(a*C))-1, a+1e-9, 5)
r = minimize_scalar(Cof, bounds=(0.3, 1.5), method='bounded')
print(f"sigma* = {ss:.6f},  a* = {r.x:.4f},  c1 = {r.fun:.5f}   (EP: 1.73981)")

def Bcurve(V, nmu=400, nv=800):           # Lagrangian bound B(beta) on blocking measure
    v = np.linspace(0, V, nv+1)[1:]; F = 2*v; out = []
    for mu in np.concatenate([[0], np.logspace(-4, 3, nmu)]):
        sig = np.maximum(np.minimum(np.exp(-mu*F/2), ss), 1e-300)
        lam = np.minimum(1, 2*sig*(1-np.log(sig)))
        out.append((np.trapezoid(F*sig, v), np.trapezoid(lam, v)))
    return out
def Phi(C, a, nu=300):
    w, arg = 0, None
    for u in np.linspace(1e-4, C, nu):
        Q = a*u; V = sqrt(min(Q, a*a))
        for beta, b in Bcurve(V):
            if beta > 1: continue
            P = Q+1-beta; bH = max(0.0, sqrt(min(P, a*a))-sqrt(Q)) if Q < a*a else 0.0
            val = u/(C-b-bH)*log(P/Q)
            if val > w: w, arg = val, (round(u, 4), round(beta, 4), round(b, 4), round(bH, 4))
    return w, arg
for C in (1.645, 1.65):
    print(f"Phi({C}, {r.x:.3f}) = {Phi(C, r.x)}")
