# Z/4-relations of nets; checks of the Z/4 duality on PG(2,4); (h, a) profile of 3-nets of order 12.
import sys, itertools, pickle, collections
import numpy as np
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '../multiclass'))
from netrel import rank_mod, nullspace_mod, incidence

def ker_log2_z4(M):
    """log2 |{x in (Z/4)^c : M x = 0 mod 4}|"""
    M = np.array(M, dtype=np.int64) % 4
    r, c = M.shape
    u = 0
    while M.size:
        odd = np.argwhere(M % 2 == 1)
        if len(odd) == 0:
            break
        i, j = odd[0]
        M[i] = (M[i] * M[i, j]) % 4          # unit inverse = itself
        col = M[:, j].copy(); col[i] = 0
        M = (M - np.outer(col, M[i])) % 4
        M = np.delete(np.delete(M, i, 0), j, 1)
        u += 1
    t = rank_mod(M // 2, 2) if M.size else 0
    return t + 2 * (c - u - t)

def dR(cls, n, K):
    """log_4 |N^R_K| (float, may be half-integer)"""
    return ker_log2_z4(incidence(cls, n, K)) / 2

def dF(cls, n, K, p):
    M = incidence(cls, n, K)
    return M.shape[1] - rank_mod(M, p)

# ---------- PG(2,4) ----------
def f4():
    # elements 0,1,w,w^2 as 0,1,2,3 ; addition = xor, multiplication via log
    log = {1: 0, 2: 1, 3: 2}; exp = [1, 2, 3]
    def mul(a, b):
        if a == 0 or b == 0: return 0
        return exp[(log[a] + log[b]) % 3]
    return mul

def ag24_nets():
    mul = f4()
    n = 4
    pts = [(x, y) for x in range(4) for y in range(4)]
    cls = []
    # vertical x = c
    cls.append(np.array([x for (x, y) in pts]))
    for m in range(4):  # y = m x + c  -> line index c = y - m x = y xor m x
        cls.append(np.array([y ^ mul(m, x) for (x, y) in pts]))
    return cls

def pg24_incidence():
    mul = f4()
    pts = []
    for v in itertools.product(range(4), repeat=3):
        if v == (0, 0, 0): continue
        # normalise: first nonzero = 1
        f = next(t for t in v if t)
        inv = {1: 1, 2: 3, 3: 2}[f]
        w = tuple(mul(inv, t) for t in v)
        if w not in pts: pts.append(w)
    A = np.zeros((21, 21), dtype=np.int64)
    for i, P in enumerate(pts):
        for j, L in enumerate(pts):
            s = 0
            for a, b in zip(P, L): s ^= mul(a, b)
            if s == 0: A[i, j] = 1
    return A

if __name__ == "__main__":
    A = pg24_incidence()
    assert (A.sum(0) == 5).all()
    kl = ker_log2_z4(A)
    print("PG(2,4): log2|C_R| =", 2 * 21 - kl, "(predicted N+1 = 22); 2-rank =", rank_mod(A, 2))
    cls = ag24_nets(); n = 4
    I = range(5)
    bad = 0
    for k in range(1, 5):
        for K in itertools.combinations(I, k):
            Kc = tuple(i for i in I if i not in K)
            a, b = dR(cls, n, K), dR(cls, n, Kc)
            pred = n * (n + 1 - 2 * k) / 2
            if abs((b - a) - pred) > 1e-9: bad += 1
            if k <= 4:
                print(K, "d_R =", a, "C(k,2) =", k * (k - 1) // 2, "d_2 =", dF(cls, n, K, 2))
    print("duality violations:", bad)
