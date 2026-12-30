# Independent re-check (own implementation, no import from the earlier folders).
# 2-adic Smith invariants -> sizes of Z/4-modules; PG(2,q), AG(2,q) for q = 2,3,4,5,7,8,9; group 3-nets.
import itertools, sys
import numpy as np

KBITS = 24
MOD = 1 << KBITS

def two_adic_invariants(M):
    """valuations e_i of the 2-adic Smith invariants of integer matrix M (capped at KBITS)."""
    A = (np.array(M, dtype=np.int64) % MOD)
    es = []
    while A.size:
        nz = A != 0
        if not nz.any():
            break
        low = A & (-A)                      # lowest set bit
        low = np.where(nz, low, np.int64(1) << 62)
        i, j = np.unravel_index(np.argmin(low), A.shape)
        a = int(A[i, j]); e = (a & -a).bit_length() - 1
        u = a >> e
        uinv = pow(u, -1, MOD)
        row = (A[i] * uinv) % MOD           # pivot now 2^e
        col = A[:, j].copy() >> e           # factors (exact on the 2^e part)
        col[i] = 0
        A = (A - (col[:, None] * row[None, :]) % MOD) % MOD
        A = np.delete(np.delete(A, i, 0), j, 1)
        es.append(e)
    return es

def log2_image_mod4(M):
    """log2 |row space of M over Z/4| (= |column space|)."""
    return sum(2 - min(e, 2) for e in two_adic_invariants(M))

def log4_kernel_mod4(M):
    M = np.array(M); c = M.shape[1]
    return (2 * c - log2_image_mod4(M)) / 2

def rank_p(M, p):
    A = np.array(M, dtype=np.int64) % p
    r = 0; rows, cols = A.shape
    for j in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, j]: piv = i; break
        if piv is None: continue
        A[[r, piv]] = A[[piv, r]]
        A[r] = (A[r] * pow(int(A[r, j]), -1, p)) % p
        for i in range(rows):
            if i != r and A[i, j]:
                A[i] = (A[i] - A[i, j] * A[r]) % p
        r += 1
        if r == rows: break
    return r

# ---------- finite fields ----------
IRR = {4: (2, [1, 1, 1]), 8: (2, [1, 1, 0, 1]), 9: (3, [1, 0, 1])}  # coeffs low->high
def field(q):
    if q in (2, 3, 5, 7, 11, 13):
        add = [[(a + b) % q for b in range(q)] for a in range(q)]
        mul = [[(a * b) % q for b in range(q)] for a in range(q)]
        return add, mul
    p, f = IRR[q]; k = len(f) - 1
    def vec(a): return [(a // p**i) % p for i in range(k)]
    def num(v): return sum(c * p**i for i, c in enumerate(v))
    add = [[num([(x + y) % p for x, y in zip(vec(a), vec(b))]) for b in range(q)] for a in range(q)]
    def pm(a, b):
        va, vb = vec(a), vec(b); prod = [0] * (2 * k - 1)
        for i, x in enumerate(va):
            for j, y in enumerate(vb): prod[i + j] = (prod[i + j] + x * y) % p
        for d in range(2 * k - 2, k - 1, -1):      # reduce by monic f
            c = prod[d]
            if c:
                for t in range(k + 1): prod[d - k + t] = (prod[d - k + t] - c * f[t]) % p
        return num(prod[:k])
    mul = [[pm(a, b) for b in range(q)] for a in range(q)]
    return add, mul

def pg(q):
    add, mul = field(q)
    pts = []
    for v in itertools.product(range(q), repeat=3):
        if v == (0, 0, 0): continue
        f = next(t for t in v if t)
        if f == 1: pts.append(v)
    N = len(pts)
    A = np.zeros((N, N), dtype=np.int64)
    for i, P in enumerate(pts):
        for j, L in enumerate(pts):
            s = 0
            for a, b in zip(P, L): s = add[s][mul[a][b]]
            A[i, j] = (s == 0)
    assert (A.sum(0) == q + 1).all() and (A.sum(1) == q + 1).all()
    return A

def ag_classes(q):
    add, mul = field(q)
    neg = [next(b for b in range(q) if add[a][b] == 0) for a in range(q)]
    pts = [(x, y) for x in range(q) for y in range(q)]
    cls = [np.array([x for x, y in pts])]
    for m in range(q):
        cls.append(np.array([add[y][neg[mul[m][x]]] for x, y in pts]))
    return cls

def net_incidence(cls, n, K):
    M = np.zeros((n * n, len(K) * n), dtype=np.int64)
    for t, i in enumerate(K):
        M[np.arange(n * n), t * n + cls[i]] = 1
    return M

def dR(cls, n, K): return log4_kernel_mod4(net_incidence(cls, n, K))
def dp(cls, n, K, p):
    M = net_incidence(cls, n, K); return M.shape[1] - rank_p(M, p)

def v2(n):
    e = 0
    while n % 2 == 0: n //= 2; e += 1
    return e

def plane_checks(q):
    A = pg(q); N = A.shape[0]
    es = two_adic_invariants(A)
    lc = log2_image_mod4(A)
    D = A[1:] - A[0]                       # differences [P]-[P0] (rows = points)
    lh = log2_image_mod4(D)
    orth = bool(((D @ A.T) % 4 == 0).all())
    from collections import Counter
    print(f"q={q} N={N} v2(q)={v2(q)}: 2-adic invariants {dict(Counter(min(e,9) for e in es))}"
          f" log2|C_R|={lc} (N+1={N+1}), log2|H_R|={lh}, log2|C_R^perp|={2*N-lc}, H_R in C_R^perp: {orth}")

def ag_duality(q, maxk=None):
    cls = ag_classes(q); n = q; I = list(range(q + 1))
    bad = 0; tot = 0; dvals = {}
    for k in range(1, (maxk or q) + 1):
        for K in itertools.combinations(I, k):
            if q >= 7 and K[0] != 0: continue      # sample: sets containing class 0
            Kc = tuple(i for i in I if i not in K)
            a = dR(cls, n, K); b = dR(cls, n, Kc)
            tot += 1
            if abs((b - a) - n * (n + 1 - 2 * k) / 2) > 1e-9: bad += 1
            dvals.setdefault(k, set()).add(a)
    print(f"AG(2,{q}): Z/4 duality d_R(K^c)-d_R(K)=n(n+1-2k)/2 violated in {bad}/{tot} sets; d_R by k: "
          + ", ".join(f"k={k}:{sorted(v)}" for k, v in sorted(dvals.items())))

if __name__ == "__main__":
    for q in [2, 3, 4, 5, 7, 8, 9]:
        plane_checks(q)
    for q in [2, 3, 4, 5, 8, 9]:
        ag_duality(q, maxk=(q if q <= 5 else 3))
    cls = ag_classes(4)
    print("AG(2,4) d_2 by k:", {k: sorted({dp(cls, 4, K, 2) for K in itertools.combinations(range(5), k)}) for k in range(1, 5)})
