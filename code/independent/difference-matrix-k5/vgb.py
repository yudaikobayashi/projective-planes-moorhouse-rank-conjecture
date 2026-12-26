# Independent check of the pole counts: number of solutions with multiplicity (dim of quotient ring)
# of E_3=E_2=E_1=E_0=0 (+ variants) for random coefficients, via Groebner bases over GF(P).
import sys, random, ctypes, itertools
from sympy import symbols, groebner, Poly, GF, factorial, expand
ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
P = 10007
x = symbols('x1:6'); X = x[1:]          # x1 = 0 representative
def inv(a): return pow(a % P, P - 2, P)
def rnd(nz=True):
    while True:
        v = random.randrange(P)
        if v or not nz: return v
def E(i, c, b, a, a1, a0):
    # sum_j f_j^{(i)}(x_j), f_j = c X^4/24 + b X^3/6 + a X^2/2 + a1 X + a0_j
    xs = (0,) + X
    tot = 0
    for j in range(5):
        co = [a0 if j == 0 else 0, a1[j], a[j], b[j], c[j]]
        for d in range(i, 5):
            tot += co[d] * inv(int(factorial(d - i))) * xs[j] ** (d - i)
    return expand(tot)
def qdim(polys, gens=X):
    G = groebner(polys, *gens, modulus=P, order='grevlex')
    lms = [Poly(g, *gens, modulus=P).monoms(order='grevlex')[0] for g in G.exprs]
    if any(sum(m) == 0 for m in lms): return 0
    n = len(gens)
    # zero-dimensional test: pure powers of every variable
    for k in range(n):
        if not any(all(m[i] == 0 for i in range(n) if i != k) for m in lms): return -1
    cnt = 0; D = 0
    while True:
        new = 0
        for m in itertools.product(range(D + 1), repeat=n):
            if sum(m) != D: continue
            if not any(all(m[i] >= l[i] for i in range(n)) for l in lms): new += 1
        if new == 0: break
        cnt += new; D += 1
    return cnt
def pars(c, b=None, zeroA=()):
    b = b or [0] * 5
    a = [rnd() for _ in range(5)]
    for (i, j) in zeroA: pass
    if zeroA:   # impose a_1 + a_j = 0 for listed j
        for (i, j) in zeroA: a[j] = (-a[0]) % P
    a1 = [rnd() for _ in range(5)]; a0 = rnd()
    return c, b, a, a1, a0
def sys4(pr): return [E(3, *pr), E(2, *pr), E(1, *pr), E(0, *pr)]
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
out = []
def rep(name, val, pred): 
    print(name, val, "predicted", pred, flush=True)
# support 5
while True:
    c = [rnd() for _ in range(4)]; c.append((-sum(c)) % P)
    if c[4] and all((c[i] + c[j]) % P for i in range(5) for j in range(i)): break
rep("supp5 no pair: zeros of G", qdim(sys4(pars(c))), 24)
c3 = rnd(); c4 = rnd(); c = [1, P - 1, c3, c4, (-c3 - c4) % P]
pr = pars(c); L, Q, C, G = sys4(pr)
rep("supp5 one pair {12}: zeros of G", qdim([L, Q, C, G]), 20)
t = -X[0]; s = X[0] - 2 * X[3]; y3 = X[1] - X[3]; A12 = (pr[2][0] + pr[2][1]) % P
rep("  deg of t=x1-x2 on E (Lemma T(1))", qdim([L, Q, C, t - rnd()]), 4)
rep("  deg of y3=x3-x5 on E (Lemma T(1))", qdim([L, Q, C, y3 - rnd()]), 4)
rep("  deg of s on E", qdim([L, Q, C, s - rnd()]), 6)
rep("  deg of t*s on E (bounded at 1_12)", qdim([L, Q, C, expand(t * s) - rnd()]), 8)
rep("  deg of s*(c1 t s + 4 A12) on E (Lemma T(2))", qdim([L, Q, C, expand(s * (c[0] * t * s + 4 * A12)) - rnd()]), 12)
rep("  deg of s*(c1 t s + 4 A12 + 1) on E (control)", qdim([L, Q, C, expand(s * (c[0] * t * s + 4 * A12 + 1)) - rnd()]), 14)
rep("  deg of G - A12 s^2/24 on E (Lemma T(3))", qdim([L, Q, C, expand(G - A12 * inv(24) * s * s)]), 18)
rep("supp5 one pair, A12=0: zeros of G", qdim(sys4(pars(c, zeroA=[(0, 1)]))), 18)
c = [1, P - 1, P - 1, c4, (1 - c4) % P]
rep("supp5 pairs {12},{13}: zeros of G", qdim(sys4(pars(c))), 16)
rep("supp5 pairs {12},{13}, A12=A13=0", qdim(sys4(pars(c, zeroA=[(0, 1), (0, 2)]))), 12)
c = [1, P - 1, P - 1, P - 1, 2]
pr = pars(c); L, Q, C, G = sys4(pr)
rep("supp5 (1,-1,-1,-1,2): zeros of G", qdim([L, Q, C, G]), 12)
rep("  deg of t2=x1-x2 on E", qdim([L, Q, C, -X[0] - rnd()]), 4)
rep("  deg of sigma2=2(x5-x2) on E", qdim([L, Q, C, 2 * (X[3] - X[0]) - rnd()]), 2)
rep("supp5 (1,-1,-1,-1,2), A1j=0", qdim(sys4(pars(c, zeroA=[(0, 1), (0, 2), (0, 3)]))), 6)
# support 4, e != 0
while True:
    c = [rnd() for _ in range(3)]; c.append((-sum(c)) % P)
    if c[3] and all((c[i] + c[j]) % P for i in range(4) for j in range(i)): break
rep("supp4 e!=0 no pair: zeros of G", qdim(sys4(pars(c + [0], [0, 0, 0, 0, rnd()]))), 18)
lam = rnd()
rep("supp4 e!=0 (1,-1,lam,-lam): zeros of G", qdim(sys4(pars([1, P - 1, lam, P - lam, 0], [0, 0, 0, 0, rnd()]))), "<=15")
rep("supp4 e!=0 (1,-1,-1,1): zeros of G", qdim(sys4(pars([1, P - 1, P - 1, 1, 0], [0, 0, 0, 0, rnd()]))), "(no bound used)")
rep("supp4 e=0: zeros of G", qdim(sys4(pars(c + [0]))), 12)
while True:
    c = [rnd(), rnd()]; c.append((-sum(c)) % P)
    if c[2]: break
rep("supp3 b4 b5 (b4+b5)!=0: zeros of G", qdim(sys4(pars(c + [0, 0], [0, 0, 0, rnd(), rnd()]))), 12)
