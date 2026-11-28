from cubesfast import ok
from sympy import fibonacci, primerange
for p in primerange(5,200):
    if p%3==2 and p%5 in (2,3):
        print(p, p%30, "F_2p:", ok(fibonacci(2*p)), " F_4p:", ok(fibonacci(4*p)))
