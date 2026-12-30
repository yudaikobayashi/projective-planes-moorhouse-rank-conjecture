# 4x4 contingency tables M (V4 x V4, all margins p odd): support of the Fourier transform on the 9
# nontrivial character pairs.  Which supports occur, and which pairs of supports are disjoint.
import sys, itertools, collections
import numpy as np

V = [(0, 0), (0, 1), (1, 0), (1, 1)]
CH = np.array([[(-1) ** (a[0] * v[0] + a[1] * v[1]) for v in V] for a in V])  # CH[a, v]

def tables(p):
    # rows of a 4x4 nonneg int matrix with row sums p and column sums p
    comps = [c for c in itertools.product(range(p + 1), repeat=4) if sum(c) == p]
    def rec(rows, colrem):
        if len(rows) == 3:
            last = tuple(colrem)
            if min(last) >= 0:
                yield rows + [last]
            return
        for c in comps:
            if all(c[j] <= colrem[j] for j in range(4)):
                yield from rec(rows + [c], [colrem[j] - c[j] for j in range(4)])
    yield from rec([], [p] * 4)

def support(M):
    F = CH @ np.array(M) @ CH.T   # F[a, b] = sum M[u,v] chi_a(u) chi_b(v)
    return frozenset((a, b) for a in range(1, 4) for b in range(1, 4) if F[a, b] != 0), F

if __name__ == "__main__":
    for p in [int(x) for x in sys.argv[1:]]:
        cnt = collections.Counter(); ex = {}
        for M in tables(p):
            s, F = support(M)
            cnt[s] += 1; ex.setdefault(s, M)
        sizes = collections.Counter(len(s) for s in cnt)
        print("p =", p, "tables:", sum(cnt.values()), "distinct supports:", len(cnt), "by size:", sorted(sizes.items()))
        small = [s for s in cnt if len(s) <= 4]
        for s in sorted(small, key=len):
            print("   size", len(s), sorted(s), "count", cnt[s], "example", ex[s])
        sups = list(cnt)
        disj = [(s, t) for s in sups for t in sups if not (s & t) and len(s) <= len(t)]
        print("   disjoint support pairs (s, t) with |s|<=|t|:", len(disj))
        print("   sizes:", collections.Counter((len(s), len(t)) for s, t in disj))
