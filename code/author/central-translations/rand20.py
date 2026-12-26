# Random difference matrices over G (order 20): rows e, id, theta_1, ..., found by randomised depth-first search.
# For abelian G = Z_5 x Z_2^2: character profiles + direct rank cross-check + stage inequalities for all subsets.
import sys, time, random, itertools, collections
from lib import *
from chardec import dims
name = sys.argv[1]; target = int(sys.argv[2]); count = int(sys.argv[3]); seed = int(sys.argv[4])
p = 5; n = 20
G = abelian(5) if name == 'ab' else dihedral(10)
rng = random.Random(seed)
def extend(rows, budget=200000):
    """one more row th (th(0)=0), th * r^{-1} bijective for all r in rows"""
    k = len(rows); th = [0] * n; usedv = [False] * n
    usedd = [[False] * n for _ in rows]
    for q, r in enumerate(rows): usedd[q][G.mul[0, G.inv[r[0]]]] = True
    usedv[0] = True; cnt = [0]
    order = list(range(1, n)); rng.shuffle(order)
    def rec(t):
        cnt[0] += 1
        if cnt[0] > budget: return None
        if t == len(order): return tuple(th)
        x = order[t]; vs = list(range(1, n)); rng.shuffle(vs)
        for v in vs:
            if usedv[v]: continue
            ds = [G.mul[v, G.inv[r[x]]] for r in rows]
            if any(usedd[q][dd] for q, dd in enumerate(ds)): continue
            usedv[v] = True
            for q, dd in enumerate(ds): usedd[q][dd] = True
            th[x] = v
            res = rec(t + 1)
            if res is not None: return res
            usedv[v] = False
            for q, dd in enumerate(ds): usedd[q][dd] = False
        return None
    return rec(0)
e = tuple([0] * n); ident = tuple(range(n))
stat = collections.Counter(); viol = 0; found = 0; t0 = time.time()
while found < count and time.time() - t0 < 150:
    rows = [e, ident]
    while len(rows) < target:
        th = extend(rows)
        if th is None: break
        rows.append(th)
    if len(rows) < target: continue
    found += 1
    cls = net_lines(G, rows, True); assert check_net(cls, n)
    k = len(cls); dm = {}
    for sz in range(1, k + 1):
        for S in itertools.combinations(range(k), sz):
            if name == 'ab':
                R = [rows[i - 1] for i in S if i > 0]
                t, w, prof = dims(p, R) if R else (0, 0, None)
                dm[S] = w if 0 in S else t
                if sz == k or (sz == k - 1 and 0 not in S):
                    key = (sz, 0 in S, dm[S], tuple(prof))
                    stat[key] += 1
                    if found <= 3: assert dimN([cls[i] for i in S], n, p) == dm[S]
            else:
                dm[S] = dimN([cls[i] for i in S], n, p)
                if sz >= k - 1: stat[(sz, 0 in S, dm[S])] += 1
    for S in dm:
        for i in S:
            T = tuple(j for j in S if j != i)
            if T and dm[S] - dm[T] > len(S) - 1: viol += 1; print('VIOL', rows, S, i, dm[S], dm[T], flush=True)
print(name, 'rows', target, 'nets', found, 'violations', viol, 'time', time.time() - t0)
for key, v in sorted(stat.items(), key=str): print(key, v)
