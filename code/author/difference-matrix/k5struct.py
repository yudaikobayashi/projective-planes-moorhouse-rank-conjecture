# Structure of 5-row cyclotomic (e=2) difference matrices: maximal degree of relations, support of the leading vector,
# and (for full support, degree 3 = equality in the conjecture) how the p points of H/<1> sit on lines.
import sys, itertools; from collections import Counter; from netlib2 import *
idle(1500)
p = int(sys.argv[1]); e = 2
g = next(g for g in range(2, p) if len({pow(g, k, p) for k in range(p-1)}) == p-1)
lg = {pow(g, k, p): k for k in range(p-1)}
def okpair(a, b):
    seen = set()
    for c in range(e):
        d = (a[c]-b[c]) % p
        if d == 0: return False
        t = (lg[d]+c) % e
        if t in seen: return False
        seen.add(t)
    return True
def nullspace(rows, ncol):
    rows = [r[:] for r in rows]; piv = []; rk = 0
    for c in range(ncol):
        pv = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if pv is None: continue
        rows[rk], rows[pv] = rows[pv], rows[rk]; iv = pow(rows[rk][c], p-2, p); rows[rk] = [v*iv % p for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c]; rows[i] = [(a-f*b) % p for a, b in zip(rows[i], rows[rk])]
        piv.append(c); rk += 1
    free = [c for c in range(ncol) if c not in piv]; ns = []
    for fc in free:
        v = [0]*ncol; v[fc] = 1
        for i, pc in enumerate(piv): v[pc] = (-rows[i][fc]) % p
        ns.append(v)
    return ns
from math import comb
def sol(D, n):   # relations with all components of degree <= n: unknown a[j][r]
    k = len(D); rows = []
    for l in range(p):
        for i in range(n+1):
            r = [0]*(k*(n+1))
            for j in range(k):
                for t in range(i, n+1): r[j*(n+1)+t] = comb(t, i)*pow(D[j][l], t-i, p) % p
            rows.append(r)
    return nullspace(rows, k*(n+1))
zero = (0,)*e; cands = [b for b in itertools.product(range(p), repeat=e) if okpair(zero, b)]
row = lambda b: [0]+[b[lg[l] % e]*l % p for l in range(1, p)]
res = Counter(); ex = {}
for b1 in cands:
    if b1[0] != 1: continue
    c2 = [b for b in cands if b != b1 and okpair(b1, b)]
    for b2, b3, b4 in itertools.combinations(c2, 3):
        if not (okpair(b2, b3) and okpair(b2, b4) and okpair(b3, b4)): continue
        B = [zero, b1, b2, b3, b4]; D = [row(b) for b in B]
        dims = [len(sol(D, n)) for n in range(5)]            # n = 0..4
        maxdeg = max(n for n in range(1, 5) if dims[n] > dims[n-1]) if dims[4] > dims[0] else 0
        d = dims[4]-4
        # leading vectors of relations of maximal degree
        ns = sol(D, maxdeg); lead = [tuple(v[j*(maxdeg+1)+maxdeg] for j in range(5)) for v in ns]
        sup = sorted({sum(1 for x in c if x) for c in lead if any(c)})
        lin = all(len(set(b)) == 1 for b in B)
        key = (d, maxdeg, tuple(sup), lin); res[key] += 1; ex.setdefault(key, B)
print('p', p, 'e', e, ' key = (d, max degree, support sizes of leading vectors (basis), Desarguesian)')
for k_, v in sorted(res.items()): print(' ', k_, v, ' e.g.', ex[k_])
