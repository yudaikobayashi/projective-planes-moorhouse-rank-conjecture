# Order 12, G = Z_3 x Z_2^2: every difference-matrix net (rows 0, id, clique of orthomorphisms; cliques of size 0..4, complete list).
# Checks every top-level stage inequality of Moorhouse's conjecture (p = 3); subsets are themselves in the list up to equivalence.
import pickle, sys, time, collections
from chardec import dims
d = pickle.load(open('../../moorhouse_multiclass_2026-12-26/orth12.pkl','rb'))
orth = d['orth']; p = 3
zero = tuple([0]*12); ident = tuple(range(12))
cache = {}
def D(rows):
    key = frozenset(rows)
    if key not in cache: cache[key] = dims(p, list(rows))
    return cache[key]
cl = [()] + [(i,) for i in range(len(orth))]
for i, a in enumerate(d['adj']):
    cl += [(i, int(j)) for j in a if j > i]
cl += [tuple(c) for c in d['k3']] + [tuple(c) for c in d['k4']]
print('cliques', collections.Counter(len(c) for c in cl), flush=True)
stat = collections.Counter(); viol = 0; t0 = time.time()
for num, c in enumerate(cl):
    S = [zero, ident] + [orth[i] for i in c]; r = len(S)
    t, w, prof = D(S)
    stat[(r, t, w, tuple(prof))] += 1
    if w - t > r: viol += 1; print('VIOL centre', c)
    for i in range(r):
        T = S[:i] + S[i+1:]
        t2, w2, _ = D(T)
        if t - t2 > r - 1: viol += 1; print('VIOL rows', c, i, t, t2)
        if w - w2 > r: viol += 1; print('VIOL inf', c, i, w, w2)
    if num % 5000 == 0: print(num, time.time() - t0, flush=True)
print('violations', viol)
for k, v in sorted(stat.items()): print(k, v)
