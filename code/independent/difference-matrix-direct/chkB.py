# Theorem B(a) check: direct ranks. usage: python chkB.py p [maxcases]
import sys, itertools, random
import numpy as np
from chk_lib import rank_mod_p_factory
p = int(sys.argv[1]); maxc = int(sys.argv[2]) if len(sys.argv) > 2 else 40
rank = rank_mod_p_factory(p)
def inc(rows):
    L = []
    for D in rows:
        A = np.zeros((p, p*p), dtype=np.int64)
        for l in range(p):
            for m in range(p):
                A[(m + D[l]) % p, l*p+m] = 1
        L.append(A)
    return L
g = next(x for x in range(2, p) if len({pow(x, e, p) for e in range(p-1)}) == p-1)
cases = []
for idx in range(2, (p-1)//6 + 1):
    if (p-1) % idx: continue
    order = (p-1)//idx
    if order % 2 or order < 6: continue
    Lam = sorted({pow(g, idx*e, p) for e in range(order)})
    cosets = []
    seen = set()
    for x in range(1, p):
        if x not in seen:
            c = frozenset(x*l % p for l in Lam); cosets.append(c); seen |= c
    for b, c in itertools.permutations(Lam, 2):
        if len({1, p-1, b, p-b, c, p-c}) < 6: continue
        for r in range(1, len(cosets)):
            for S2c in itertools.combinations(cosets, r):
                cases.append((idx, b, c, frozenset().union(*S2c)))
random.seed(1); random.shuffle(cases)
print("p", p, "total cases", len(cases), "testing", min(maxc, len(cases)))
ok = 0
for idx, b, c, S2 in cases[:maxc]:
    U = (0, (b+c) % p, (1+c) % p, (1+b) % p)
    V = (0, (b+c) % p, b*(1+c) % p, c*(1+b) % p)
    rows = [[(l*(V[j] if l in S2 else U[j])) % p for l in range(p)] for j in range(4)]
    for i in range(4):
        for j in range(i):
            assert len({(rows[i][l]-rows[j][l]) % p for l in range(p)}) == p, "not a difference matrix"
    L = inc(rows)
    f = rank(np.vstack(L)); s = [rank(np.vstack(L[:i]+L[i+1:])) for i in range(4)]
    assert f == 4*p-5 and all(x == 3*p-2 for x in s), (idx, b, c, sorted(S2), f, s)
    ok += 1
print("all", ok, "cases: difference matrix, rank 4p-5 =", 4*p-5, ", all 3-subnets rank 3p-2")
