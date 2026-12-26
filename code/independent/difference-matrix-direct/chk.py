# Independent small check (tidy2, 2026-12-27). Direct p-ranks, no theory.
# usage: python chk.py p
import sys, itertools
import numpy as np
p = int(sys.argv[1])

def rank_mod_p(M):
    M = M.copy() % p
    r = 0
    rows, cols = M.shape
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i, c]:
                piv = i; break
        if piv is None: continue
        if piv != r: M[[r, piv]] = M[[piv, r]]
        M[r] = (M[r] * pow(int(M[r, c]), -1, p)) % p
        nz = np.nonzero(M[:, c])[0]
        for i in nz:
            if i != r:
                M[i] = (M[i] - M[i, c] * M[r]) % p
        r += 1
        if r == rows: break
    return r

def net_rank(rows, plus=False):
    # lines x points incidence; points (l,m)
    k = len(rows)
    L = []
    for D in rows:
        A = np.zeros((p, p * p), dtype=np.int64)
        for l in range(p):
            for m in range(p):
                A[(m + D[l]) % p, l * p + m] = 1
        L.append(A)
    if plus:
        A = np.zeros((p, p * p), dtype=np.int64)
        for l in range(p):
            for m in range(p):
                A[l, l * p + m] = 1
        L.append(A)
    return L

def ranks(rows, plus=False):
    L = net_rank(rows, plus)
    full = rank_mod_p(np.vstack(L))
    subs = [rank_mod_p(np.vstack(L[:i] + L[i+1:])) for i in range(len(L))]
    return full, subs

# orthomorphisms s of Z_p with s(0)=0: s and s - id bijections
orth = []
def gen(s, used_v, used_d):
    l = len(s)
    if l == p:
        orth.append(tuple(s)); return
    for v in range(p):
        if not used_v[v] and not used_d[(v - l) % p]:
            used_v[v] = used_d[(v - l) % p] = True
            s.append(v); gen(s, used_v, used_d); s.pop()
            used_v[v] = used_d[(v - l) % p] = False
uv = [False]*p; ud = [False]*p; uv[0] = ud[0] = True
gen([0], uv, ud)
print("p", p, "orthomorphisms fixing 0:", len(orth))
O = np.array(orth)
n = len(orth)
def compat(i):
    d = (O - O[i]) % p
    srt = np.sort(d, axis=1)
    return np.nonzero((srt == np.arange(p)).all(axis=1))[0]
adj = [set(compat(i).tolist()) for i in range(n)]
zero = tuple([0]*p); ident = tuple(range(p))
# k = 4: pairs i<j
c4 = 0; mind4 = None; stat4 = {}
minplus = None
for i in range(n):
    for j in adj[i]:
        if j > i:
            c4 += 1
            rows = [zero, ident, orth[i], orth[j]]
            f, s = ranks(rows)
            d = [f - x for x in s]
            mind4 = min(d) if mind4 is None else min(mind4, min(d))
            key = (4*(p-1)+1 - f, sum(1 for x in s if x == 3*p-3))
            stat4[key] = stat4.get(key, 0) + 1
            if p <= 7:
                f2, s2 = ranks(rows, plus=True)
                d2 = min(f2 - x for x in s2)
                minplus = d2 if minplus is None else min(minplus, d2)
                assert f2 == f + p - 4
print("k=4: matrices", c4, "min rank diff", mind4, "(p-3 =", p-3, ") stats (d, #cyclic 3-subnets):", sorted(stat4.items()))
if minplus is not None: print("N^+ of 4xp: min diff", minplus, "(p-4 =", p-4, ")")
# k = 5: triples i<j<l
c5 = 0; mind5 = None; stat5 = {}
for i in range(n):
    for j in adj[i]:
        if j > i:
            for l in adj[i] & adj[j]:
                if l > j:
                    c5 += 1
                    f, s = ranks([zero, ident, orth[i], orth[j], orth[l]])
                    d = tuple(sorted(f - x for x in s))
                    mind5 = d[0] if mind5 is None else min(mind5, d[0])
                    stat5[d] = stat5.get(d, 0) + 1
print("k=5: matrices", c5, "min rank diff", mind5, "(p-4 =", p-4, ") diff patterns:", sorted(stat5.items()))
