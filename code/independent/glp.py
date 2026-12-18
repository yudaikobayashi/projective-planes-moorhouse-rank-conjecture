# Independent re-implementation of notes/lemma_x.md, Prop. 3.3: list the quadruples (g_1..g_4) for which q >= 0 with the six 2-dim marginals p^2 g_i g_j exists.
# g_i : F_p -> Z>=0, sum = m, not concentrated at one point. No normalisation by shifts or permutations. Usage: python glp.py p m
# q(c1,c2,c3,c4) on {sum c = 0}; marginal (i,j) = p^2 g_i(ci) g_j(cj).
import sys, itertools
import numpy as np
from scipy.optimize import linprog

p, m = int(sys.argv[1]), int(sys.argv[2])

def comps(total, parts):
    if parts == 1:
        yield (total,); return
    for a in range(total+1):
        for rest in comps(total-a, parts-1):
            yield (a,)+rest
G = [g for g in comps(m, p) if max(g) < m]
print('p m', p, m, 'number of g', len(G), flush=True)

def conv(a, b):
    c = [0]*p
    for x in range(p):
        for y in range(p):
            c[(x+y) % p] += a[x]*b[y]
    return tuple(c)
def refl(a):
    return tuple(a[(-x) % p] for x in range(p))

nG = len(G)
C = {}
for i in range(nG):
    for j in range(nG):
        C[(i,j)] = conv(G[i], G[j])
# index: reflected conv -> list of (k,l)
R = {}
for (k,l), c in C.items():
    R.setdefault(refl(c), []).append((k,l))
cands = []
for (i,j), c in C.items():
    for (k,l) in R.get(c, []):
        if C[(i,k)] == refl(C[(j,l)]) and C[(i,l)] == refl(C[(j,k)]):
            cands.append((i,j,k,l))
print('after convolution filter', len(cands), flush=True)

# LP variables: q over (c1,c2,c3) in F_p^3, c4 = -(c1+c2+c3)
cells = list(itertools.product(range(p), repeat=3))
def cvec(c):
    return (c[0], c[1], c[2], (-sum(c)) % p)
pairs = list(itertools.combinations(range(4), 2))
rows_idx = {}
A = np.zeros((6*p*p, len(cells)))
for v, c in enumerate(cells):
    cc = cvec(c)
    for pi, (i,j) in enumerate(pairs):
        A[pi*p*p + cc[i]*p + cc[j], v] = 1
feas = []
for t in cands:
    g = [G[x] for x in t]
    b = np.zeros(6*p*p)
    for pi, (i,j) in enumerate(pairs):
        for x in range(p):
            for y in range(p):
                b[pi*p*p + x*p + y] = p*p*g[i][x]*g[j][y]
    res = linprog(np.zeros(len(cells)), A_eq=A, b_eq=b, bounds=(0, None), method='highs')
    if res.status == 0:
        feas.append(g)
    elif res.status != 2:
        print('LP status', res.status, g, flush=True)
print('feasible quadruples', len(feas), flush=True)
shapes = {}
for g in feas:
    # describe each g modulo J
    desc = []
    for gi in g:
        mn = min(gi)
        desc.append(tuple(x - mn for x in gi))
    key = tuple(sorted(tuple(sorted(d)) for d in desc))
    shapes[key] = shapes.get(key, 0) + 1
for k, v in shapes.items():
    print('shape (g - min, sorted values per class)', k, 'count', v)
# check J - x^u form and sum u = 0 for (5,4)
ok = 0
for g in feas:
    us = []
    for gi in g:
        if sorted(gi) == [0] + [1]*(p-1) and m == p-1:
            us.append(gi.index(0))
        elif sorted(gi) == [1]*(p-1) + [2] and m == p+1:
            us.append(gi.index(2))
        else:
            us = None; break
    if us is not None:
        ok += 1
        if sum(us) % p != 0:
            print('sum u != 0', g)
print('quadruples of form J -/+ x^u:', ok, 'of', len(feas))
