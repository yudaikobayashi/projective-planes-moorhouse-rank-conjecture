# Nets predicted by the classification theorem (Theorem 2 of NOTES.md), in normal form.
import itertools; from netlib2 import *
def canon(D, p, t=0):
    # ordered rows -> normal form [0, l, sigma, row4] with sigma(0)=row4(0)=0  (row shifts + relabelling of l only).
    # The normal form depends on which column is called l=0: t selects it (p normal forms per net).
    E = [[(D[j][l]-D[0][l]) % p for l in range(p)] for j in range(4)]
    perm = {(E[1][l]-t) % p: l for l in range(p)}
    F = [[E[j][perm[x]] for x in range(p)] for j in range(4)]
    F = [[(v-r[0]) % p for v in r] for r in F]
    return tuple(tuple(r) for r in F)
def theory_nets(p, scal=True):
    out = set()
    for a, b, c in itertools.product(range(1, p), repeat=3):
        if len({a, b, c}) < 3 or (a+b) % p == 0 or (a+c) % p == 0 or (b+c) % p == 0: continue
        ia = pow(a, p-2, p); gens = [p-1, b*ia % p, c*ia % p]; K = {1}; fr = [1]     # K0 = <-1, b/a, c/a>
        while fr:
            x = fr.pop()
            for g in gens:
                y = x*g % p
                if y not in K: K.add(y); fr.append(y)
        if len(K) == p-1: continue
        cos = []; seen = set()
        for x in range(1, p):
            if x not in seen:
                cs = frozenset(x*k % p for k in K); cos.append(cs); seen |= cs
        U = [0, (b+c) % p, (a+c) % p, (a+b) % p]; V = [0, a*(b+c) % p, b*(a+c) % p, c*(a+b) % p]
        for r in range(1, len(cos)):
            for sel in itertools.combinations(range(len(cos)), r):
                S2 = set().union(*[cos[i] for i in sel])           # v-values on line 2
                S1 = set(range(p)) - {a*v % p for v in S2}         # u-values on line 1 (contains 0)
                for lam in (range(1, p) if scal else [1]):
                    pts = [[lam*u*U[j] % p for u in sorted(S1)] + [lam*v*V[j] % p for v in sorted(S2)] for j in range(4)]
                    if not is_diffmat(pts, p): print('THEORY NET NOT A DIFFMAT', a, b, c); continue
                    [out.add(canon(pts, p, t)) for t in range(p)]
    return out
