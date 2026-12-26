"""Arrays in Z0 for monomial graphs A = {(x, x^e)} that are invariant under the scalings x -> t x.

usage: python homogeneous_search.py p e [node_limit]

A is identified with F_p by x; chi(x) = x^e. Z0 = {(a,b,c,d) : a+b = c+d, chi(a)+chi(b) = chi(c)+chi(d)}.
F_p^* acts on Z0 by scaling. An invariant array is the zero row together with p+1 orbits of rows with at
most one zero entry, such that for each of the six pairs of coordinates the ratios (r_s : r_t) of the p+1
orbits are the p+1 points of the projective line. This is an exact cover problem; it is solved completely
(or cut off at node_limit).
"""
import sys
sys.setrecursionlimit(10000)
p, e = int(sys.argv[1]), int(sys.argv[2])
node_limit = int(sys.argv[3]) if len(sys.argv) > 3 else 20000000
chi = [pow(x, e, p) for x in range(p)]
inv = [0] + [pow(x, p - 2, p) for x in range(1, p)]
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def pt(u, v):
    return ('inf',) if v == 0 else (u * inv[v] % p,)
opts = {}
def add_row(r):
    if sum(1 for x in r if x == 0) > 1: return
    assert (r[0] + r[1] - r[2] - r[3]) % p == 0 and (chi[r[0]] + chi[r[1]] - chi[r[2]] - chi[r[3]]) % p == 0
    opts[r] = [(k,) + pt(r[s], r[t]) for k, (s, t) in enumerate(PAIRS)]
for c in range(p):
    if (chi[c] + chi[(1 - c) % p] - 1) % p == 0: add_row((0, 1, c, (1 - c) % p))
for b in range(p):
    for c in range(p):
        d = (1 + b - c) % p
        if (chi[c] + chi[d] - 1 - chi[b]) % p == 0: add_row((1, b, c, d))
X = {}
for r, cols in opts.items():
    for c in cols: X.setdefault(c, set()).add(r)
print("p=%d e=%d: %d candidate orbits, %d of %d items coverable" % (p, e, len(opts), len(X), 6 * (p + 1)), flush=True)
nodes = 0
found = None
class Cut(Exception): pass
def solve(sol):
    global nodes, found
    nodes += 1
    if nodes > node_limit: raise Cut
    if not X:
        found = list(sol); return True
    c = min(X, key=lambda c: len(X[c]))
    for r in list(X[c]):
        sol.append(r)
        removed = []
        for j in opts[r]:
            for i in X[j]:
                for k in opts[i]:
                    if k != j: X[k].discard(i)
            removed.append(X.pop(j))
        if solve(sol): return True
        for j in reversed(opts[r]):
            X[j] = removed.pop()
            for i in X[j]:
                for k in opts[i]:
                    if k != j: X[k].add(i)
        sol.pop()
    return False
if len(X) < 6 * (p + 1):
    print("RESULT p=%d e=%d: no invariant array (an item has no candidate)" % (p, e))
else:
    try:
        ok = solve([])
        if ok:
            rows = {(0, 0, 0, 0)} | {tuple(t * x % p for x in r) for r in found for t in range(1, p)}
            assert len(rows) == p * p
            for s, t in PAIRS: assert len({(r[s], r[t]) for r in rows}) == p * p
            print("RESULT p=%d e=%d: INVARIANT ARRAY FOUND, nodes=%d; orbit representatives:" % (p, e, nodes), sorted(found))
        else:
            print("RESULT p=%d e=%d: no invariant array (complete search, %d nodes)" % (p, e, nodes))
    except Cut:
        print("RESULT p=%d e=%d: undecided (cut off after %d nodes)" % (p, e, node_limit))
