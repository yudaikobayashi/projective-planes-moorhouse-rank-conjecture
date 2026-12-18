# Lemma 2.2 (notes/nets.md) in AG(2,q), q = 5, 7: W_i(J^c) = W_i(J)^perp and dim W_i(J) = |J|.
import itertools, sys
import numpy as np
for p in (5, 7):
    n = p
    src = open('chk.py', encoding='utf-8').read(); exec(src[src.index('def nullspace'):src.index('pts = ')])
    pts = [(x,y) for x in range(n) for y in range(n)]
    # classes: 0..n-1 are the lines y - s x of slope s, class n is x
    def line(c, x, y): return (y - c*x) % n if c < n else x
    def W(i, J):
        K = [i] + list(J)
        M = np.zeros((len(pts), n*len(K)), dtype=np.int64)
        for r,(x,y) in enumerate(pts):
            for t,c in enumerate(K): M[r, t*n + line(c,x,y)] = 1
        return [b[:n] for b in nullspace(M)]
    bad = 0; tot = 0
    others = list(range(1, n+1))
    for k in range(1, n):
        for J in itertools.combinations(others, k):
            Jc = [c for c in others if c not in J]
            A = W(0, J); B = W(0, Jc)
            rA = _rank(np.array(A)); rB = _rank(np.array(B))
            orth = all((int(a @ b) % p) == 0 for a in A for b in B)
            tot += 1; bad += not (rA == k and rB == n-k and orth)
    print('p', p, 'subsets', tot, 'failures', bad)
