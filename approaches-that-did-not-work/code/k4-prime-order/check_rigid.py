# Sanity checks for Theorem N (rigid Sidon case) and the arc-rigidity lemma.
import itertools, sys
from collections import Counter
def moment(p): return [(t % p, t*t % p, t*t*t % p) for t in range(p)]
add = lambda x, y, p: tuple((s + t) % p for s, t in zip(x, y))
sub = lambda x, y, p: tuple((s - t) % p for s, t in zip(x, y))
def stats(A, p):
    D = Counter(sub(a, b, p) for a in A for b in A if a != b)
    sid = max(D.values()) == 1
    T3 = sum(D[g1] * D[g2] * D.get(tuple((-s - t) % p for s, t in zip(g1, g2)), 0) for g1 in D for g2 in D)
    return sid, T3, 2 * p * (p - 1) * (p - 2)
for p in [7, 11, 13]:
    A = moment(p); sid, T3, triv = stats(A, p)
    print('p', p, 'moment curve: Sidon', sid, 'T3', T3, 'trivial', triv)
    # rigid families eps=(+,e2,e3,e4), all shifts c: is every pair (i,j) covered (r_ij>=1)? necessary for a net.
    for eps in [(1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, -1)]:
        S = [[tuple((e * s) % p for s in a) for a in A] for e in eps]
        feasible = 0
        # sums of classes 3,4
        c34 = Counter(add(a, b, p) for a in S[2] for b in S[3])
        c12 = Counter(add(a, b, p) for a in S[0] for b in S[1])
        c13 = Counter(add(a, b, p) for a in S[0] for b in S[2]); c24 = Counter(add(a, b, p) for a in S[1] for b in S[3])
        c14 = Counter(add(a, b, p) for a in S[0] for b in S[3]); c23 = Counter(add(a, b, p) for a in S[1] for b in S[2])
        for c in itertools.product(range(p), repeat=3):
            ok = True
            for (X, Y) in [(c12, c34), (c13, c24), (c14, c23)]:
                # zero-sum with shift: s + s' = c ; every sum s of X must have c - s in Y and vice versa
                if any(tuple((ci - si) % p for ci, si in zip(c, s)) not in Y for s in X): ok = False; break
                if any(tuple((ci - si) % p for ci, si in zip(c, s)) not in X for s in Y): ok = False; break
            feasible += ok
        print('   eps', eps, ': shifts c with all pairs covered:', feasible, 'of', p ** 3)
# arc-rigidity lemma: common-neighbour counts in the "head-to-tail" graph on arcs of the complete digraph
for p in [5, 7, 11]:
    arcs = [(a, b) for a in range(p) for b in range(p) if a != b]
    nb = {e: set() for e in arcs}
    for (a, b) in arcs:
        for c in range(p):
            if c != a and c != b: nb[(a, b)].add((b, c)); nb[(a, b)].add((c, a))
    cnt = Counter()
    for e in arcs:
        for f in arcs:
            if e < f:
                (a, b), (c, d) = e, f
                if a == c: typ = 'same tail'
                elif b == d: typ = 'same head'
                elif (a, b) == (d, c): typ = 'reverse'
                elif b == c or d == a: typ = 'head-to-tail'
                else: typ = 'disjoint'
                cnt[(typ, len(nb[e] & nb[f]), f in nb[e])] += 1
    print('p', p, dict(cnt))
