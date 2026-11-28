# OQ2 search via prime factors of F_z: primes p with z(p) = z, q | p-1 prime, k=(p-1)/q >= 3, z | pi(q).
import sys, signal
from sympy import factorint, isprime, fibonacci, divisors
from sympy.ntheory import primefactors
import gmpy2
def matmul(A,B,m):
    return ((A[0]*B[0]+A[1]*B[2])%m,(A[0]*B[1]+A[1]*B[3])%m,(A[2]*B[0]+A[3]*B[2])%m,(A[2]*B[1]+A[3]*B[3])%m)
def qpow(e,m):
    R=(1,0,0,1); A=(1,1,1,0)
    while e:
        if e&1: R=matmul(R,A,m)
        A=matmul(A,A,m); e>>=1
    return R
def z_divides_pi(z,q):
    # pi(q) | N with N = q-1 if (5/q)=1 else 2(q+1); z | pi(q) iff for each prime l^a || z, Q^(N/l^(v_l(N)-a+1)) != I
    leg = pow(5,(q-1)//2,q)
    N = q-1 if leg==1 else 2*(q+1)
    if N % z: return False
    I=(1,0,0,1)
    for l,a in factorint(z).items():
        v=0; t=N
        while t%l==0: t//=l; v+=1
        if qpow(N//l**(v-a+1),q)==I: return False
    return True
class TO(Exception): pass
def handler(s,f): raise TO()
signal.signal(signal.SIGALRM, handler)
Z0,Z1,T=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
hits=0; incomplete=[]
for z in range(Z0,Z1+1):
    F=fibonacci(z)
    signal.alarm(T)
    try:
        fac=factorint(F, use_ecm=True)
        signal.alarm(0)
    except TO:
        fac=factorint(F, limit=10**6); incomplete.append(z)
    for p in fac:
        if not isprime(p) or p<7: continue
        # primitive: z(p)=z
        if any(fibonacci(d)%p==0 for d in divisors(z)[:-1]): continue
        # primes q dividing p-1: small factors by trial, cofactor if prime
        m=p-1; qs=set(); r=m
        for f,e in factorint(m, limit=10**6).items():
            if isprime(f): qs.add(f)
        for q in qs:
            if q in (2,5): continue
            k=(p-1)//q
            if k<2: continue
            if z_divides_pi(z,q):
                if k==2: pass
                else:
                    hits+=1; print("COUNTEREXAMPLE z=%d p=%d q=%d k=%d"%(z,p,q,k), flush=True)
print("z in [%d,%d]: k>=3 hits %d; factorization incomplete for z=%s"%(Z0,Z1,hits,incomplete), flush=True)
