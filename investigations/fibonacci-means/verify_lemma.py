from sympy import primerange, divisors
F=[0,1]; L=[2,1]
for i in range(2,400): F.append(F[-1]+F[-2]); L.append(L[-1]+L[-2])
for k in range(1,95):
    assert F[4*k+3]-1==F[2*k+2]*L[2*k+1]
    assert F[4*k]-1==F[2*k+1]*L[2*k-1]
    assert F[4*k+1]-1==F[2*k]*L[2*k+1]
print("identities ok")
def fibmod(k,m):
    a,b=0,1
    for bit in bin(k)[2:]:
        c=a*(2*b-a)%m; d=(a*a+b*b)%m
        a,b=(d,(c+d)%m) if bit=='1' else (c,d)
    return a
def z(p):
    N = p-1 if p%5 in (1,4) else p+1
    for d in divisors(N):
        if fibmod(d,p)==0: return d
def nu2(x):
    c=0
    while x%2==0: x//=2;c+=1
    return c
cnt={0:0,1:0,2:0}; tot=0; bad=0
for p in primerange(7,2_000_000):
    v=nu2(z(p)); tot+=1; cnt[min(v,2)]+=1
    if p%20 in (3,7) and v<2: bad+=1
    if p%20 in (13,17) and v!=0: bad+=1
    if p%20 in (11,19) and v!=1: bad+=1
print("dichotomy violations",bad)
print("density nu2=0 %.4f, nu2=1 %.4f, nu2>=2 %.4f"%(cnt[0]/tot,cnt[1]/tot,cnt[2]/tot))
