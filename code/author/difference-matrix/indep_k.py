# Independent check (python, brute-force ranks only, no polynomial theory) of Moorhouse's inequality
#   rank N_k - rank N_{k-1} >= p-k+1  for ALL k x p difference matrices over Z_p, k = 4 and 5 (own enumeration, not cliq.cpp).
import sys, itertools; from collections import Counter; from netlib2 import *
idle(1700)
p = int(sys.argv[1]); kmax = int(sys.argv[2])
orth = []
def rec(l, sg, uv, ud):
    if l == p: orth.append(tuple(sg)); return
    for v in range(1, p):
        if v in uv or (v-l) % p in ud: continue
        rec(l+1, sg+[v], uv | {v}, ud | {(v-l) % p})
rec(1, [0], {0}, {0})
def ok(a, b): return len({(x-y) % p for x, y in zip(a, b)}) == p
n = len(orth); adj = [[j for j in range(i+1, n) if ok(orth[i], orth[j])] for i in range(n)]
print('p', p, 'orthomorphisms', n, flush=True)
cnt = Counter(); viol = Counter(); rk_cache = {}
def rk(rows):
    key = tuple(rows)
    if key not in rk_cache: rk_cache[key] = rank_net([list(r) for r in rows], p)
    return rk_cache[key]
base = (tuple([0]*p), tuple(range(p)))
def test(rows):
    k = len(rows); r = rk(rows); cnt[k] += 1
    for o in range(k):
        sub = rows[:o]+rows[o+1:]
        if r - rank_net([list(x) for x in sub], p) < p-k+1: viol[k] += 1; print('VIOLATION', rows, flush=True)
def ext(rows, cand):
    if len(rows) >= 4: test(rows)
    if len(rows) == kmax: return
    for a, i in enumerate(cand):
        ext(rows+(orth[i],), [j for j in cand[a+1:] if j in adjs[i]])
adjs = [set(a) for a in adj]
only5 = len(sys.argv) > 3
for i in range(n):
    for a, j in enumerate(adj[i]):
        rows = base+(orth[i], orth[j])
        if not only5: test(rows)
        if kmax >= 5:
            for l in adj[i][a+1:]:
                if l in adjs[j]: test(rows+(orth[l],))
print('p', p, 'counts', dict(cnt), 'violations', dict(viol))
