# Euclidean weight mod 8 of Z/4-relations of nets.
# In a plane of order n = 4 (mod 8), every Z/4-relation f of a net K (K not all classes) lies in H_R, which is
# self-orthogonal mod 4 and spanned by pencil differences of Euclidean weight 2n = 0 (mod 8); hence
# (E8): sum_l f(l)^2 = 0 (mod 8) (values lifted to 0..3).  Here we test (E8) on nets that exist.
import sys, itertools, pickle, collections
import numpy as np
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '../multiclass'))
from netrel import rank_mod, nullspace_mod, incidence

def solve_mod2(M, b):
    """some y with M y = b (mod 2), or None"""
    M = np.array(M, dtype=np.int64) % 2; b = np.array(b, dtype=np.int64) % 2
    A = np.concatenate([M, b[:, None]], axis=1)
    rows, cols = A.shape
    piv = []; r = 0
    for c in range(cols - 1):
        if r == rows: break
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0: continue
        k = r + nz[0]
        if k != r: A[[r, k]] = A[[k, r]]
        col = A[:, c].copy(); col[r] = 0
        nzr = np.nonzero(col)[0]
        if len(nzr): A[nzr] = (A[nzr] + A[r][None, :]) % 2
        piv.append(c); r += 1
    if A[r:, -1].any(): return None
    y = np.zeros(cols - 1, dtype=np.int64)
    for i, c in enumerate(piv): y[c] = A[i, -1]
    return y

def z4_generators(M):
    """generators of {x in (Z/4)^c : M x = 0 mod 4}: lifts of liftable F_2-relations, and 2*(F_2-relations)"""
    M = np.array(M, dtype=np.int64)
    B = nullspace_mod(M, 2)                    # rows
    W = (M @ B.T) // 2 % 2                     # column i = w_i
    # c liftable iff W c in Im(M mod 2): compute basis of {c : W c in Im M}
    # augment: find kernel of [W | M] mod 2 projected to c
    K = nullspace_mod(np.concatenate([W, M % 2], axis=1), 2)
    d = B.shape[0]
    gens = []
    Cs = K[:, :d] % 2
    # independent c's
    if len(Cs):
        r = rank_mod(Cs, 2)
    for row in K:
        c = row[:d]; y = row[d:]
        if not c.any(): continue
        x = (c @ B) % 4                        # integer combination of 0/1 lifts, reduce later
        x = (B.T @ c)                          # over Z
        x = (x + 2 * y) % 4
        assert ((M @ x) % 4 == 0).all()
        gens.append(x)
    for b in B:
        gens.append((2 * b) % 4)
    return gens, B

def check(M):
    gens, B = z4_generators(M)
    G = np.array(gens, dtype=np.int64)
    dots = (G @ G.T) % 4
    selforth = not dots.any()
    q = [(int((g.astype(np.int64) ** 2).sum()) % 8) for g in gens]
    bad = sum(1 for v in q if v != 0)
    return selforth, bad, len(gens)

if __name__ == "__main__":
    from z4 import ag24_nets
    cls = ag24_nets(); n = 4
    res = collections.Counter()
    for k in range(2, 5):
        for K in itertools.combinations(range(5), k):
            res[(k,) + check(incidence(cls, n, K))[:2]] += 1
    print("AG(2,4) (k, selforth, #gens with Q!=0):", dict(res))
