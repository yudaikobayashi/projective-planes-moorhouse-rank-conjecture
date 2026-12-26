# Sanity check of the pole counts (Lemma P): number of solutions WITH multiplicity over the algebraic closure
# (= dim of the quotient algebra, via a Groebner basis mod p) of the systems (L, Q, C, G) for random coefficients.
# Expected generic values: |J|=5 no zero pair-sum: 24;  one pair {1,2}: 20;  pairs {12},{13}: 16;  c=(1,-1,-1,-1,2): 12;
#   (I) |J|=4, e!=0, no zero pair-sum: 18;  c=(1,-1,lam,-lam): <= 15;   (C1) e=0, a_5!=0: 12;   |J|=3: 12.
import random, itertools, sys, ctypes
ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)  # Idle priority
from sympy import symbols, groebner, Poly, GF, Rational
p = int(sys.argv[1]) if len(sys.argv) > 1 else 101
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
x2, x3, x4, x5 = symbols('x2 x3 x4 x5')
inv = lambda a: pow(a % p, p-2, p)
def qdim(polys, gens):
    G = groebner(polys, *gens, modulus=p, order='grevlex')
    lms = [Poly(g, *gens, modulus=p).monoms(order='grevlex')[0] for g in G.exprs]
    if any(sum(m) == 0 for m in lms): return 0
    # zero-dimensional iff each variable has a pure power among leading monomials
    n = len(gens); bound = []
    for i in range(n):
        pw = [m[i] for m in lms if sum(m) == m[i]]
        if not pw: return -1          # positive dimensional
        bound.append(min(pw))
    cnt = 0
    for mon in itertools.product(*[range(b) for b in bound]):
        if not any(all(mon[i] >= m[i] for i in range(n)) for m in lms): cnt += 1
    return cnt
def system(c, b, a, a1, a2s, Asum=None):
    # x1 = 0 ; unknowns x2..x5 ; equations: m^3, m^2, m^1, m^0 coefficients
    x = [0, x2, x3, x4, x5]
    L = sum(c[j]*x[j] + b[j] for j in range(5))
    Q = sum(c[j]*x[j]**2*inv(2) + b[j]*x[j] + a[j] for j in range(5))
    C = sum(c[j]*x[j]**3*inv(6) + b[j]*x[j]**2*inv(2) + a[j]*x[j] + a1[j] for j in range(5))
    G = sum(c[j]*x[j]**4*inv(24) + b[j]*x[j]**3*inv(6) + a[j]*x[j]**2*inv(2) + a1[j]*x[j] for j in range(5)) + a2s
    return [L, Q, C, G]
R = lambda: random.randrange(p)
Rn = lambda: random.randrange(1, p)
def trial(name, cgen, bgen, ntr=6, a5zero=False):
    res = []
    for _ in range(ntr):
        c = cgen(); b = bgen(); a = [R() for _ in range(5)]; a1 = [R() for _ in range(5)]
        res.append(qdim(system(c, b, a, a1, R()), [x2, x3, x4, x5]))
    print(name, res); sys.stdout.flush()
def c5_generic():
    while True:
        c = [Rn() for _ in range(4)]; c.append(-sum(c) % p)
        if c[4] and all((c[i]+c[j]) % p for i in range(5) for j in range(i)): return c
def c5_onepair():
    while True:
        c = [1, p-1, Rn(), Rn()]; c.append(-sum(c) % p)
        if c[4] and sum(1 for i in range(5) for j in range(i) if (c[i]+c[j]) % p == 0) == 1: return c
def c5_twopair():
    while True:
        c = [1, p-1, p-1, Rn()]; c.append(-sum(c) % p)
        if c[4] and sum(1 for i in range(5) for j in range(i) if (c[i]+c[j]) % p == 0) == 2: return c
def c4_generic():
    while True:
        c = [Rn() for _ in range(3)]; c.append(-sum(c) % p); c.append(0)
        if c[3] and all((c[i]+c[j]) % p for i in range(4) for j in range(i)): return c
def c4_pair():
    while True:
        lam = Rn()
        if lam not in (1, p-1): return [1, p-1, lam, p-lam, 0]
def c3():
    while True:
        c = [Rn(), Rn()]; c.append(-sum(c) % p)
        if c[2]: return c + [0, 0]
z = lambda: [0]*5
trial('|J|=5 generic (24)', c5_generic, z)
trial('|J|=5 one pair (20)', c5_onepair, z)
trial('|J|=5 two pairs (16)', c5_twopair, z)
trial('|J|=5 c=(1,-1,-1,-1,2) (12)', lambda: [1, p-1, p-1, p-1, 2], z)
trial('(I) generic (18)', c4_generic, lambda: [0, 0, 0, 0, Rn()])
trial('(I) c=(1,-1,lam,-lam) (<=15)', c4_pair, lambda: [0, 0, 0, 0, Rn()])
trial('(I) c=(1,-1,-1,1) (0: impossible only with the permutation property; here just a count)', lambda: [1, p-1, p-1, 1, 0], lambda: [0, 0, 0, 0, Rn()])
trial('(C1) e=0 (12)', c4_generic, z)
trial('|J|=3 (12)', c3, lambda: [0, 0, 0, Rn(), Rn()])
