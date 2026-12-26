# Exact (integer) version of lp5.py for degree 3, p = 5.  For every normal form (c, e, kappa):
#   W = orbits (x mod (1,1,1,1)) on which sum_i c_i (z-x_i)^3 + e_i (z-x_i) = kappa for all z.
#   Either some difference cell (pair, value) contains no orbit of W  [then no multiset exists],
#   or we enumerate all integer weights 0..4 on W with all 30 cell sums equal to 4 (depth-first).
import itertools
p = 5
orbs = [(0,) + t for t in itertools.product(range(p), repeat=3)]
pairs = [(i, l) for i in range(4) for l in range(i)]
def cells(x): return [q * p + (x[i] - x[l]) % p for q, (i, l) in enumerate(pairs)]
ncase = nempty = nsearch = nsol = 0
for c in [(1, 1, 1, 2), (1, 1, 4, 4), (1, 2, 3, 4)]:
    for e in itertools.product(range(p), repeat=4):
        for kappa in range(p):
            ncase += 1
            W = [x for x in orbs if all(sum(c[i] * pow((z - x[i]) % p, 3, p) + e[i] * ((z - x[i]) % p) for i in range(4)) % p == kappa for z in range(p))]
            cov = set(cl for x in W for cl in cells(x))
            if len(cov) < 30: nempty += 1; continue
            nsearch += 1
            cl = [cells(x) for x in W]
            last = {}   # last index of W touching each cell
            for j, cs in enumerate(cl):
                for q in cs: last[q] = j
            sums = [0] * 30; sols = []
            def rec(j):
                if j == len(W):
                    if all(s == 4 for s in sums): sols.append(1)
                    return
                for w in range(5):
                    if any(sums[q] + w > 4 for q in cl[j]): break
                    for q in cl[j]: sums[q] += w
                    if all(sums[q] == 4 for q in cl[j] if last[q] == j): rec(j + 1)
                    for q in cl[j]: sums[q] -= w
            rec(0)
            nsol += len(sols)
            print('searched', c, e, kappa, 'W =', W, 'solutions', len(sols))
print('cases', ncase, 'some cell uncovered', nempty, 'searched', nsearch, 'integer solutions', nsol)
