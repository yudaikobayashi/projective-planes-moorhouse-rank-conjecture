# Lemma Q for nets of composite order n with p exactly dividing n (same proof): quick check on nets from Z_n and Z_2 x Z_m
import itertools, sys
import numpy as np
sys.path.insert(0, '.')
def nullspace_left(M, p):
    r, c = M.shape
    A = np.concatenate([M % p, np.eye(r, dtype=np.int64)], axis=1); row = 0
    for col in range(c):
        piv = next((i for i in range(row, r) if A[i, col] % p), None)
        if piv is None: continue
        A[[row, piv]] = A[[piv, row]]
        A[row] = (A[row] * pow(int(A[row, col]), -1, p)) % p
        for i in np.nonzero(A[:, col])[0]:
            if i != row: A[i] = (A[i] - A[i, col] * A[row]) % p
        row += 1
        if row == r: break
    return A[row:, c:] % p
def check(pts, n, k, p):
    M = np.zeros((k * n, n * n), dtype=np.int64)
    for j, P in enumerate(pts):
        for i in range(k): M[i * n + P[i], j] = 1
    B = nullspace_left(M, p)
    return B.shape[0], not ((B @ B.T) % p).any()
from math import gcd
for n, T in ((6, (1,)), (10, (1,)), (14, (1,)), (15, (1,)), (15, (1, 2)), (21, (1, 2)), (35, (1, 2)), (55, (1, 2, 3)), (9, (1,)), (9, (1, 2)), (25, (1, 2)), (12, (1,)), (18, (1,)), (45, (1, 2))):
    k = 2 + len(T)
    assert all(gcd(t, n) == 1 for t in T) and all(gcd(a - b, n) == 1 for a, b in itertools.combinations(T, 2))
    pts = [tuple([x, y] + [(x + t * y) % n for t in T]) for x in range(n) for y in range(n)]
    for p in [q for q in (2, 3, 5, 7) if n % q == 0]:
        dim, iso = check(pts, n, k, p)
        sharp = (n // p) % p != 0
        print('n=%d k=%d p=%d  p||n:%s  p|k-1:%s  dim V=%d (constants %d)  isotropic=%s%s' % (n, k, p, sharp, (k - 1) % p == 0, dim, k - 1, iso,
              '   <-- VIOLATION' if sharp and (k - 1) % p and not iso else ''))
