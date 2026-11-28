import sys
from sympy import primerange
def matmul(A,B,m):
    return [[sum(A[i][k]*B[k][j] for k in range(3))%m for j in range(3)] for i in range(3)]
def matpow(A,e,m):
    R=[[1 if i==j else 0 for j in range(3)] for i in range(3)]
    while e:
        if e&1: R=matmul(R,A,m)
        A=matmul(A,A,m); e>>=1
    return R
def seqsum(c, g1, g0, n, m):
    # x_{i+1} = c x_i + x_{i-1}; x_0=g0, x_1=g1; return sum_{i=1}^n x_i mod m
    # state (x_i, x_{i-1}, S_{i-1}) -> (x_{i+1}, x_i, S_i)
    T=[[c%m,1,0],[1,0,0],[1,0,1]]
    P=matpow(T,n,m)
    # start state i=1: (x1, x0, S0=0); after n steps S_n
    return (P[2][0]*g1 + P[2][1]*g0) % m
def ok(n):
    m=5*n
    A=seqsum(76, 34, 0, n, m)          # F_{9i}: F_9=34, F_0=0
    B=seqsum(-4, -2, 0, n, m)          # (-1)^i F_{3i}: i=1 -> -F_3=-2, i=0 -> 0
    X=(A-3*B)%m
    assert X%5==0
    return (X//5)%n==0
if __name__=="__main__":
    # sanity vs brute list
    brute=[39,63,69,207,279,783,2079,2407,2743,3069]
    print([n for n in range(3,3100,2) if ok(n)]==brute)
