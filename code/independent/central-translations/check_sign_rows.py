"""Checks for the section "Sign rows, and five or more rows" (Lemma CT8.1 to Proposition CT8.3).

usage: python check_sign_rows.py            (all parts, a few minutes on one core)

1. h(1..6): maximal determinants of 0/1 matrices, exhaustively (exact integers).
2. The (4p,6,1) difference matrices over Z_2^2 x Z_p, p = 7, 11, 13, of the Handbook of
   Combinatorial Designs (III.3.54, 3.64, 3.70), typed from the base blocks printed in the
   SageMath database (sage/combinat/designs/database.py). For each: the difference property,
   the net axioms, independence of the sign rows mod p, Aff(K), and rank_p of all
   127 sets of classes; every stage of the conjecture for every subnet.
"""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(v, "1")
from itertools import combinations, product
import numpy as np

# ---------------------------------------------------------------- part 1
def max_det(N):
    """max |det| of 0/1 N x N matrices: all sets of N-1 distinct non-zero rows; the last
    row is chosen optimally, |det| = sum of the positive (or of the negative) cofactors."""
    V = np.array([[v >> i & 1 for i in range(N)] for v in range(1, 1 << N)], dtype=np.int64)
    if N == 1:
        return 1
    # minors[S] for the current row sets, S = column subset of size (number of rows)
    last = np.arange(len(V))
    minors = {(c,): V[:, c] for c in range(N)}
    best = 0
    for size in range(2, N):
        cols = list(combinations(range(N), size))
        parts = []
        for v in range(len(V)):
            sel = np.nonzero(last < v)[0]
            if len(sel) == 0:
                continue
            new = {}
            for S in cols:
                t = 0
                for a, c in enumerate(S):
                    if V[v, c]:
                        t = t + (-1) ** a * minors[S[:a] + S[a + 1:]][sel]
                new[S] = t if isinstance(t, np.ndarray) else np.zeros(len(sel), dtype=np.int64)
            if size == N - 1:
                C = np.array([(-1) ** c * new[tuple(x for x in range(N) if x != c)] for c in range(N)])
                best = max(best, int(np.where(C > 0, C, 0).sum(0).max()),
                           int(np.where(C < 0, -C, 0).sum(0).max()))
            else:
                parts.append((np.full(len(sel), v), new))
        if size < N - 1:
            last = np.concatenate([a for a, _ in parts])
            minors = {S: np.concatenate([d[S] for _, d in parts]) for S in cols}
    if N == 2:
        best = 1
    return best

# ---------------------------------------------------------------- part 2
def rank_mod(A, p):
    A = np.array(A, dtype=np.int32) % p
    r = 0
    for c in range(A.shape[1]):
        if r == A.shape[0]:
            break
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        k = r + nz[0]
        if k != r:
            A[[r, k]] = A[[k, r]]
        A[r, c:] = A[r, c:] * pow(int(A[r, c]), -1, p) % p
        rows = r + 1 + np.nonzero(A[r + 1:, c])[0]
        A[rows, c:] = (A[rows, c:] - np.outer(A[rows, c], A[r, c:])) % p
        r += 1
    return r

# F_4 = {0,1,2,3} with z = 2, z+1 = z^2 = 3; addition is XOR
def f4mul(a, b):
    r = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return r ^ 7 if r & 4 else r

def dm28():
    M = [[(0,0),(3,6),(1,1),(1,1),(1,3),(1,4),(0,0),(1,4),(2,5)],
         [(2,2),(0,0),(1,5),(2,1),(2,2),(2,6),(3,3),(0,0),(2,1)],
         [(2,3),(3,4),(0,0),(3,5),(3,2),(3,4),(3,2),(1,6),(0,0)],
         [(0,5),(2,6),(0,5),(0,6),(2,3),(0,0),(0,4),(1,5),(3,4)],
         [(0,3),(0,3),(3,5),(0,0),(0,5),(3,6),(1,1),(0,1),(2,3)],
         [(1,3),(0,6),(0,6),(1,5),(0,0),(0,3),(3,6),(2,2),(0,2)]]
    out = [[(0, 0)] * 6]
    for a, b, c, d, e, f in zip(*M):
        out += [[a, b, c, d, e, f], [b, c, a, f, d, e], [c, a, b, e, f, d]]
    return 7, out

def dm44():
    M = ["000 000 000 000 000 000 000 000", "114 014 117 106 119 012 015 011",
         "106 013 100 019 111 014 119 109", "116 119 012 110 010 115 004 009",
         "109 002 001 102 007 116 110 107", "101 106 113 015 005 013 010 110"]
    M = [[(2 * int(w[0]) + int(w[1]), int(w[2])) for w in L.split()] for L in M]
    out = []
    for R in zip(*M):
        R = list(R)
        for _ in range(5):
            out.append(R)
            S = [(e, 5 * z % 11) for e, z in R]
            R = [S[4], S[0], S[1], S[2], S[3], S[5]]
    for e, z in [(0, 0), (2, 1), (3, 2), (0, 8)]:
        out.append([(e, m * z % 11) for m in (1, 5, 3, 4, 9)] + [(0, 0)])
    return 11, out

def dm52():
    z, zz = 2, 3
    M = [[(0,0),(0,0),(0,0),(0,0),(0,0)],
         [(zz,10),(0,7),(1,10),(z,10),(zz,3)],
         [(z,10),(zz,2),(1,11),(z,2),(zz,7)],
         [(z,8),(zz,12),(0,10),(zz,11),(zz,6)],
         [(1,2),(0,2),(zz,8),(z,3),(z,7)],
         [(1,6),(z,12),(0,7),(zz,6),(z,2)]]
    M2 = [[(1,1),(zz,11)], [(z,3),(1,7)], [(zz,9),(z,8)],
          [(1,4),(zz,3)], [(z,12),(1,9)], [(zz,10),(z,1)]]
    def t1(R):
        S = [(f4mul(z, e), 3 * y % 13) for e, y in R]
        return [S[2], S[0], S[1], S[5], S[3], S[4]]
    def t2(R):
        return [R[2], R[0], R[1], R[4], R[5], R[3]]
    out = [[(0, 0)] * 6]
    for R in zip(*M):
        for c1, c2 in product((1, 2, 3), repeat=2):
            S = list(R)
            for _ in range(c1): S = t1(S)
            for _ in range(c2): S = t2(S)
            out.append(S)
    for R in zip(*M2):
        S = list(R)
        for _ in range(3):
            S = t2(S)
            out.append(S)
    return 13, out

def analyse(p, cols):
    n, r = 4 * p, 6
    a = np.array([[c[i][1] for c in cols] for i in range(r)])
    e = np.array([[c[i][0] for c in cols] for i in range(r)])
    assert a.shape == (r, n)
    for i, l in combinations(range(r), 2):
        assert len({(int(u), int(v)) for u, v in zip(e[i] ^ e[l], (a[i] - a[l]) % p)}) == n
    # sign rows
    for ch in (1, 2, 3):
        S = np.array([[(-1) ** bin(ch & int(v)).count("1") for v in row] for row in e])
        assert (S @ S.T == n * np.eye(r, dtype=int)).all()
        assert rank_mod(S, p) == r, "sign rows dependent"
    # net: line of row i through (x,(f,t)) is (f+e_i, t-a_i)
    M = np.zeros((7 * n, n * n), dtype=np.int32)
    for x in range(n):
        for f in range(4):
            for t in range(p):
                P = x * n + f * p + t
                for i in range(r):
                    M[i * n + (f ^ int(e[i, x])) * p + (t - int(a[i, x])) % p, P] = 1
                M[r * n + x, P] = 1
    G = M @ M.T
    want = np.ones_like(G)
    for c in range(7):
        want[c * n:(c + 1) * n, c * n:(c + 1) * n] = n * np.eye(n, dtype=G.dtype)
    assert (G == want).all()
    D = {}
    for size in range(1, 8):
        for C in combinations(range(7), size):
            rows = np.concatenate([np.arange(c * n, (c + 1) * n) for c in C])
            D[C] = size * n - rank_mod(M[rows], p)
    aff = {}
    for size in range(2, 7):
        for K in combinations(range(r), size):
            A = [[1] * size + [0]] + [[int(a[i, x]) for i in K] + [1] for x in range(n)]
            aff[K] = size + 1 - rank_mod(A, p)
    bad = [(C, i) for C in D if len(C) > 1 for i in C
           if D[C] - D[tuple(c for c in C if c != i)] > len(C) - 1]
    print(f"p={p} n={n}: difference matrix with 6 rows, net axioms, sign rows independent: ok")
    for size in range(3, 7):
        print(f"  {size} rows: dim Aff {sorted({aff[K] for K in aff if len(K)==size})}, "
              f"dim N_K {sorted({D[C] for C in D if len(C)==size and 6 not in C})}, "
              f"dim N_(K+inf) {sorted({D[C] for C in D if len(C)==size+1 and 6 in C})}")
    print(f"  violations of a stage: {len(bad)} of {sum(len(C) for C in D if len(C) > 1)} pairs", flush=True)

if __name__ == "__main__":
    print("maximal determinants of 0/1 matrices, sizes 1..6:", [max_det(N) for N in range(1, 7)], flush=True)
    for f in (dm28, dm44, dm52):
        analyse(*f())
