"""Exact search for an array in Z0 for a monomial graph A = {(x, x^e)} in F_p^2 (no symmetry assumed).

usage: python monomial_full_search.py p e node_limit
Also prints the pointwise form of Theorem R(iii): for every x in A the number of y with Delta(x-y) = 2.
"""
import sys
from collections import Counter
sys.setrecursionlimit(100000)
p, e, node_limit = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
chi = [pow(x, e, p) for x in range(p)]
D = Counter(((a - b) % p, (chi[a] - chi[b]) % p) for a in range(p) for b in range(p) if a != b)
deg2 = [sum(1 for y in range(p) if y != x and D[(x - y) % p, (chi[x] - chi[y]) % p] == 2) for x in range(p)]
print("p=%d e=%d: profile %s; max over x of #{y : Delta(x-y)=2} = %d" % (p, e, sorted(Counter(D.values()).items()), max(deg2)), flush=True)
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
idx = {}
for c in range(p):
    for d in range(p):
        idx.setdefault(((c + d) % p, (chi[c] + chi[d]) % p), []).append((c, d))
Y = {}
X = {}
for a in range(p):
    for b in range(p):
        for (c, d) in idx[(a + b) % p, (chi[a] + chi[b]) % p]:
            r = (a, b, c, d)
            Y[r] = [(k, r[s], r[t]) for k, (s, t) in enumerate(PAIRS)]
            for col in Y[r]: X.setdefault(col, set()).add(r)
print("rows of Z0: %d" % len(Y), flush=True)
nodes = 0
maxdepth = 0
class Cut(Exception): pass
def solve(depth):
    global nodes, maxdepth
    nodes += 1
    maxdepth = max(maxdepth, depth)
    if nodes > node_limit: raise Cut
    if not X: return True
    c = min(X, key=lambda c: len(X[c]))
    for r in list(X[c]):
        removed = []
        for j in Y[r]:
            for i in X[j]:
                for k in Y[i]:
                    if k != j: X[k].discard(i)
            removed.append(X.pop(j))
        if solve(depth + 1): return True
        for j in reversed(Y[r]):
            X[j] = removed.pop()
            for i in X[j]:
                for k in Y[i]:
                    if k != j: X[k].add(i)
    return False
try:
    print("RESULT p=%d e=%d:" % (p, e), "ARRAY FOUND" if solve(0) else "no array (complete search)", "nodes=%d" % nodes)
except Cut:
    print("RESULT p=%d e=%d: undecided, cut off after %d nodes, max depth %d of %d" % (p, e, node_limit, maxdepth, p * p))
