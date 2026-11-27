from sympy import factorint, isprime, n_order
from sympy import divisors
def fibpair(k,m):
    a,b=0,1
    for bit in bin(k)[2:]:
        c=a*(2*b-a)%m; d=(a*a+b*b)%m
        a,b=(d,(c+d)%m) if bit=='1' else (c,d)
    return a,b
def pisano(p):
    if p==2: return 3
    if p==5: return 20
    N = p-1 if p%5 in (1,4) else 2*(p+1)
    for d in divisors(N):
        if fibpair(d,p)==(0,1): return d
ks=[int(x) for x in open('sqk.txt')]; k5=sorted(k for k in ks if k%5==0)
stats={'prime':0,'blocked_by_period':0,'other':0}; others=[]
for k in k5:
    n=k*k+1
    if isprime(n): stats['prime']+=1; continue
    f=factorint(n, limit=10**7)
    blk=False
    for p in f:
        if not isprime(p): continue
        P=pisano(p) if p<10**12 else None
        if P and (k*k)%P==0: blk=True; break
    if blk: stats['blocked_by_period']+=1
    else:
        stats['other']+=1
        # which prime fails, and residue of n+2 mod pi(p)
        info=[]
        for p in f:
            if isprime(p) and p<10**12:
                P=pisano(p); r=(n+2)%P; info.append((p,P,r,fibpair(n+2,p)[0]))
        others.append((k,info))
print(stats)
for k,info in others[:8]: print(k, info)
