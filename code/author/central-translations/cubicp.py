# Check of Proposition (no cubic relation) for a prime p >= 5 by integer computation, any normal form (c, e, kappa); m = 4.
import itertools, sys, numpy as np
p = int(sys.argv[1]); m = 4
orbs = np.array([(0,) + t for t in itertools.product(range(p), repeat=3)], dtype=np.int64)
pairs = [(i, l) for i in range(4) for l in range(i)]
cellid = np.stack([q * p + (orbs[:, i] - orbs[:, l]) % p for q, (i, l) in enumerate(pairs)], axis=1)
T = (np.arange(p)[None, :, None] - orbs[:, None, :]) % p            # T[orbit, z, i] = z - x_i
T3 = (T * T % p) * T % p
cs = set()
for c in itertools.product(range(1, p), repeat=4):
    if sum(c) % p == 0:
        cs.add(min(tuple(sorted((lam * ci) % p for ci in c)) for lam in range(1, p)))
ncase = nunc = nsearch = nsol = 0
for c in sorted(cs):
    C3 = (T3 * np.array(c)).sum(axis=2) % p
    for e in itertools.product(range(p), repeat=4):
        V = (C3 + (T * np.array(e)).sum(axis=2)) % p                 # V[orbit, z]
        const = (V == V[:, :1]).all(axis=1)
        for kappa in range(p):
            ncase += 1
            idx = np.nonzero(const & (V[:, 0] == kappa))[0]
            if len(np.unique(cellid[idx])) < 6 * p: nunc += 1; continue
            nsearch += 1
            cl = [cellid[j].tolist() for j in idx]; last = {}
            for j, q in enumerate(cl):
                for qq in q: last[qq] = j
            sums = {}; sol = [0]
            def rec(j):
                if j == len(cl): sol[0] += 1; return
                for w in range(m + 1):
                    if any(sums.get(q, 0) + w > m for q in cl[j]): break
                    for q in cl[j]: sums[q] = sums.get(q, 0) + w
                    if all(sums[q] == m for q in cl[j] if last[q] == j): rec(j + 1)
                    for q in cl[j]: sums[q] -= w
            rec(0); nsol += sol[0]
            print('searched', c, e, kappa, '|W| =', len(idx), 'solutions', sol[0], flush=True)
print('p', p, 'classes', sorted(cs), 'cases', ncase, 'cell uncovered', nunc, 'searched', nsearch, 'solutions', nsol)
