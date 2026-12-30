# Small library: F_p-relation spaces of nets, essential relations.
# A net is cls[i][P] = index (0..n-1) of the class-i line through point P (P = 0..n^2-1).
import numpy as np
from itertools import combinations

def rank_mod(M, p):
    M = np.array(M, dtype=np.int64) % p
    if M.size == 0:
        return 0
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        if r == rows:
            break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0:
            continue
        k = r + nz[0]
        if k != r:
            M[[r, k]] = M[[k, r]]
        M[r] = (M[r] * pow(int(M[r, c]), p - 2, p)) % p
        col = M[:, c].copy(); col[r] = 0
        nzr = np.nonzero(col)[0]
        if len(nzr):
            M[nzr] = (M[nzr] - np.outer(col[nzr], M[r])) % p
        r += 1
    return r

def nullspace_mod(M, p):
    """basis (rows) of {v : M v = 0 mod p}"""
    M = np.array(M, dtype=np.int64) % p
    rows, cols = M.shape
    piv = []
    r = 0
    for c in range(cols):
        if r == rows:
            break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0:
            continue
        k = r + nz[0]
        if k != r:
            M[[r, k]] = M[[k, r]]
        M[r] = (M[r] * pow(int(M[r, c]), p - 2, p)) % p
        col = M[:, c].copy(); col[r] = 0
        nzr = np.nonzero(col)[0]
        if len(nzr):
            M[nzr] = (M[nzr] - np.outer(col[nzr], M[r])) % p
        piv.append(c)
        r += 1
    pset = set(piv)
    free = [c for c in range(cols) if c not in pset]
    B = np.zeros((len(free), cols), dtype=np.int64)
    for t, f in enumerate(free):
        B[t, f] = 1
        for i, c in enumerate(piv):
            B[t, c] = (-M[i, f]) % p
    return B

def incidence(cls, n, K=None):
    if K is None:
        K = range(len(cls))
    K = list(K)
    N = len(cls[0])
    M = np.zeros((N, len(K) * n), dtype=np.int64)
    for t, i in enumerate(K):
        M[np.arange(N), t * n + np.asarray(cls[i])] = 1
    return M

def relspace(cls, n, p, K):
    """basis of N_K, as vectors of length len(cls)*n (zero outside K)"""
    K = list(K)
    B = nullspace_mod(incidence(cls, n, K), p)
    full = np.zeros((B.shape[0], len(cls) * n), dtype=np.int64)
    for t, i in enumerate(K):
        full[:, i * n:(i + 1) * n] = B[:, t * n:(t + 1) * n]
    return full

def all_dims(cls, n, p, kmin=3, kmax=None, verbose=False):
    """returns dicts d[K], e[K] (essential dimension = d(K) - dim sum_i N_{K-i}) for K tuple"""
    k = len(cls)
    if kmax is None:
        kmax = k
    bases = {}
    d = {}
    e = {}
    for s in range(2, kmax + 1):
        for K in combinations(range(k), s):
            B = relspace(cls, n, p, K)
            bases[K] = B
            d[K] = B.shape[0]
            if s >= 3:
                sub = [bases[tuple(x for x in K if x != i)] for i in K]
                S = np.vstack(sub)
                e[K] = d[K] - rank_mod(S, p)
            else:
                e[K] = 1
    return d, e, bases

def check_net(cls, n):
    k = len(cls)
    for i in range(k):
        for j in range(i + 1, k):
            s = set(zip(cls[i], cls[j]))
            if len(s) != n * n:
                return False
    return True
