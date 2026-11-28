# Load model for Erdős–Pomerance-type upper bounds on f(n) (Erdős #710).
# Window (n, n + C s n], s = sqrt(log n). Large k > n/A (A = a s) get an explicit injective
# assignment; small i <= n/A send weight 1/D_i to each free target i*p (p prime).
# Worst-case load at j = n s u is  (u/|F|) * log(1 + (1-beta)/(a u)) + o(1),
#   |F| = free u-measure for the class of j's neighbours, beta = share of log n spent on that
#   class's multiplier primes. See UPPER_BOUND_NOTES.md.
import numpy as np
from math import log, sqrt, exp
from scipy.optimize import brentq

def bisect(ok, lo, hi, it=40):
    for _ in range(it):
        m = (lo+hi)/2
        if ok(m): hi = m
        else: lo = m
    return hi

# 1. EP: one multiplier m ~ A. Classes: m does not divide i (|F|=C), m | i (|F|=C-a).
def ep_ok(C, a): return C/(C-a)*log(1+1/(a*C)) <= 1 and log(1+1/(a*C)) <= 1
r = brentq(lambda x: x*exp(x)-1, 0, 1)
ep = min(bisect(lambda C: ep_ok(C, t*C) if t*C < C else False, 0.5, 3) for t in np.linspace(0.01, 0.99, 981))
print(f"EP model optimum {ep:.5f}   sqrt(r)/(1-r) = {sqrt(r)/(1-r):.5f}")
print(f"without the class m|i: 1/sqrt(e-1) = {1/sqrt(exp(1)-1):.5f}")

# 2. Stacked prime chain mu(k) ~ (n/k)^2: prime q blocks u-length log q/(2 s sqrt q) at u = sqrt(q)/s,
#    so blocking measure b costs >= b^2 of the log-budget.
def chain_worst(C, a, nb=200, nu=200):
    w = 0
    for u in np.linspace(1e-3, C, nu):
        Q = a*u                       # Q/s^2: smallest p with j/p <= n/A
        for b in np.linspace(0, min(sqrt(Q), a, 1), nb):   # blocking by multiplier primes < Q
            P = Q + 1 - b*b                                  # consecutive primes Q..P exhaust the budget
            bH = max(0.0, sqrt(min(P, a*a)) - sqrt(Q)) if Q < a*a else 0.0  # blocking by multipliers in [Q,P]
            if b + bH >= C: return 9
            w = max(w, u/(C-b-bH)*log(P/Q))
    return w
best = min((bisect(lambda C, a=a: chain_worst(C, a) <= 1, a, 3, 30), a) for a in np.linspace(0.6, 0.95, 15))
print(f"chain model optimum C = {best[0]:.4f} at a = {best[1]:.3f}")
