import sys
from sympy import factorint, divisors
def fibmod(k,m):
    a,b=0,1
    for bit in bin(k)[2:]:
        c=a*(2*b-a)%m; d=(a*a+b*b)%m
        a,b=(d,(c+d)%m) if bit=='1' else (c,d)
    return a
def z(p):
    if p==5: return 5
    N = p-1 if p%5 in (1,4) else p+1
    for d in divisors(N):
        if fibmod(d,p)==0: return d
def nu2(x):
    c=0
    while x%2==0: x//=2;c+=1
    return c
bad=0
for line in sys.stdin:
    n=int(line.split()[0]); fs=[p for p in factorint(n) if p!=2]
    v=[(p,nu2(z(p))) for p in fs]
    ok=all(t<=1 for _,t in v); bad+= not ok
    print(n, n%8, n%4, v, "OK" if ok else "VIOLATION")
print("violations",bad)
