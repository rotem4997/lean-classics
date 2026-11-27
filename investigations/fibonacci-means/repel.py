import random
from sympy import primerange, divisors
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
PR=[(p,pisano(p)) for p in primerange(7,2000)]
def blocked(e):  # some prime p | e+1 with pi(p) | e  => F_{e+3} = F_3 = 2 mod p
    n=e+1
    return any(n%p==0 and e%P==0 for p,P in PR)
def any_small(e):
    n=e+1; return any(n%p==0 for p,P in PR)
eA=[int(x) for x in open('eA.txt')]
rnd=[24*random.randrange(10**9//24, 10**9//24+10**6) for _ in range(len(eA))]
for name,S in (("e in A",eA),("random e=0 mod 24",rnd)):
    b=sum(map(blocked,S)); s=sum(map(any_small,S))
    print(f"{name}: n=e+1 has small prime factor {s/len(S):.3f}; blocked (pi(p)|e) {b/len(S):.3f}; blocked among those with small factor {b/max(s,1):.3f}")
