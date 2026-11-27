from fractions import Fraction
from sympy import prevprime, isprime
F=[0,1]
for i in range(2,400): F.append(F[-1]+F[-2])
bad=0
for k in range(1,9):
    S=Fraction(0)
    for n in range(1,301):
        S+=Fraction(1,F[n]**k)
        q=Fraction(n**k)/S
        integer = (q.denominator==1)
        if integer and n>2: print("INTEGER",n,k)
        if n>=5:
            p=prevprime(n+1) if not isprime(n) else n
            assert 2*p>n
            if S.denominator % (F[p]**k): bad+=1; print("den fail",n,k)
            if S.numerator < F[p]**k: bad+=1
print("checks done, failures:",bad)
