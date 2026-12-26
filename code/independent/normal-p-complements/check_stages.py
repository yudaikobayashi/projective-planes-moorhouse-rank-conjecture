"""Direct check of Theorems CN1 and CN3 and of Lemma CN2 on nets of difference matrices.

For each net the space N of ALL relations of the full net (rows and centre class) is computed by
elimination on the point-line incidence matrix over F_p.  For a set S of classes,
dim N_S = dim N - rank(N restricted to the lines outside S).  Every set of classes is used.

Usage: python check_stages.py [seed]        (numpy; one thread; a few minutes)
"""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import sys, itertools, random, time
import numpy as np

# ---------------------------------------------------------------- linear algebra mod p
def rref(A, p):
    A = np.array(A, dtype=np.int32) % p
    piv = []
    r = 0
    for c in range(A.shape[1]):
        if r == A.shape[0]:
            break
        nz = np.flatnonzero(A[r:, c])
        if nz.size == 0:
            continue
        k = r + nz[0]
        if k != r:
            A[[r, k]] = A[[k, r]]
        A[r] = A[r] * pow(int(A[r, c]), -1, p) % p
        rows = np.flatnonzero(A[:, c])
        rows = rows[rows != r]
        if rows.size:
            A[rows] = (A[rows] - np.outer(A[rows, c], A[r])) % p
        piv.append(c)
        r += 1
    return A[:r], piv

def rank(A, p):
    return 0 if A.size == 0 else len(rref(A, p)[1])

def nullspace(blocks, ncol, p):
    R = np.zeros((0, ncol), dtype=np.int32)
    piv = []
    for B in blocks:
        R, piv = rref(np.vstack([R, B]), p)
    free = [c for c in range(ncol) if c not in set(piv)]
    N = np.zeros((len(free), ncol), dtype=np.int32)
    for k, c in enumerate(free):
        N[k, c] = 1
        N[k, piv] = (-R[:, c]) % p
    return N

# ---------------------------------------------------------------- groups: elements 0..n-1, table mul
class Group:
    """G with a normal subgroup Q of index p; z[g] = image of g in G/Q = Z_p."""
    def __init__(self, elts, op, zmap, p):
        self.elts = list(elts); self.p = p; self.n = len(self.elts)
        ix = {g: i for i, g in enumerate(self.elts)}
        self.ix = ix
        self.mul = np.array([[ix[op(a, b)] for b in self.elts] for a in self.elts])
        e = next(i for i in range(self.n) if (self.mul[i] == np.arange(self.n)).all())
        self.inv = np.array([int(np.flatnonzero(self.mul[i] == e)[0]) for i in range(self.n)])
        self.z = np.array([zmap(g) % p for g in self.elts])
        assert (self.z[self.mul] == (self.z[:, None] + self.z[None, :]) % p).all()
        assert (np.bincount(self.z) == self.n // p).all() and (p == 1 or (self.n // p) % p)

def abelian(mod, p):
    """product of cyclic groups; the coordinate (possibly of order p*k) with p | order gives Z_p"""
    c = [i for i, m in enumerate(mod) if m % p == 0]
    assert len(c) == 1
    return Group(itertools.product(*map(range, mod)),
                 lambda a, b: tuple((x + y) % m for x, y, m in zip(a, b, mod)),
                 lambda g: g[c[0]], p)

def times_Zp(Qe, Qop, p):
    return Group([(z, q) for z in range(p) for q in Qe],
                 lambda a, b: ((a[0] + b[0]) % p, Qop(a[1], b[1])), lambda g: g[0], p)

def perm_group(gens):
    comp = lambda a, b: tuple(a[i] for i in b)
    e = tuple(range(len(gens[0]))); S = {e}; todo = [e]
    while todo:
        g = todo.pop()
        for s in gens:
            h = comp(g, s)
            if h not in S:
                S.add(h); todo.append(h)
    return sorted(S), comp

D4 = perm_group([(1, 2, 3, 0), (0, 3, 2, 1)])
Q8 = perm_group([(1, 2, 3, 0, 5, 6, 7, 4), (4, 7, 6, 5, 2, 1, 0, 3)])
A4 = perm_group([(1, 2, 0, 3), (1, 0, 3, 2)])
S3 = perm_group([(1, 2, 0), (1, 0, 2)])
assert [len(g[0]) for g in (D4, Q8, A4, S3)] == [8, 8, 12, 6]
def frob(q, k):                                   # Z_q : Z_k
    t = next(a for a in range(2, q) if pow(a, k, q) == 1 and all(pow(a, j, q) != 1 for j in range(1, k)))
    return ([(a, b) for a in range(q) for b in range(k)],
            lambda x, y: ((x[0] + pow(t, x[1], q) * y[0]) % q, (x[1] + y[1]) % k))

class GF:
    """F_q, q = 2^m (integers as bit vectors) or q prime"""
    POLY = {4: 7, 8: 11, 16: 19}
    def __init__(self, q):
        self.q = q; self.two = q in self.POLY
    def add(self, a, b): return a ^ b if self.two else (a + b) % self.q
    def mul(self, a, b):
        if not self.two: return a * b % self.q
        r = 0; P = self.POLY[self.q]
        while b:
            if b & 1: r ^= a
            a <<= 1
            if a & self.q: a ^= P
            b >>= 1
        return r
    def pw(self, a, k):
        r = 1
        for _ in range(k): r = self.mul(r, a)
        return r

def affine(q, p):
    """F_q : Z_p, tau acting as multiplication by an element of order p; Q = F_q is a normal p-complement"""
    F = GF(q)
    al = next(a for a in range(2, q) if F.pw(a, p) == 1)
    return Group([(e, z) for e in range(q) for z in range(p)],
                 lambda a, b: (F.add(a[0], F.mul(F.pw(al, a[1]), b[0])), (a[1] + b[1]) % p),
                 lambda g: g[1], p), F

# ---------------------------------------------------------------- the check
def dimensions(G, U):
    """basis N of the relations of the full net and the function S -> dim N_S (S = bit mask of classes, bit r = centre)"""
    p, n, r = G.p, G.n, len(U)
    def blocks():
        y = np.arange(n)
        for x in range(n):
            B = np.zeros((n, (r + 1) * n), dtype=np.int32)
            for i in range(r):
                B[y, i * n + G.mul[y, U[i][x]]] = 1
            B[:, r * n + x] = 1
            yield B
    def grouped(it, k=8):
        buf = []
        for b in it:
            buf.append(b)
            if len(buf) == k:
                yield np.vstack(buf); buf = []
        if buf: yield np.vstack(buf)
    N = nullspace(grouped(blocks()), (r + 1) * n, p)
    dim = {}
    def d(S):
        if S not in dim:
            cols = [c for i in range(r + 1) if not S >> i & 1 for c in range(i * n, i * n + n)]
            dim[S] = N.shape[0] - (rank(N[:, cols], p) if cols else 0)
        return dim[S]
    return N, d

STAT = {"pairs": 0, "plus1": 0, "less": 0}

def check(name, G, U, note=""):
    """U: r rows, U[i][x] = index of u_i(x); u_l^{-1}u_i bijective; lines y*u_i(x)"""
    t0 = time.time()
    p, n, r = G.p, G.n, len(U)
    U = np.array(U)
    for i, l in itertools.combinations(range(r), 2):
        assert len(set(G.mul[G.inv[U[l]], U[i]])) == n, "not a difference matrix"
    N, d = dimensions(G, U)
    inf = 1 << r
    # Lambda_1: functions phi_i on Z_p with sum phi_i(z + a_i(x)) = 0; top[S] : some component of degree p-1
    a = G.z[U]
    pat = sorted({tuple((a[:, x] - a[0, x]) % p) for x in range(n)})
    A1 = np.zeros((len(pat) * p, r * p), dtype=np.int32)
    for k, t in enumerate(pat):
        for z in range(p):
            for i in range(r):
                A1[k * p + z, i * p + (z + t[i]) % p] += 1
    L1 = nullspace([A1], r * p, p)
    def lam(S):                                          # basis of Lambda_1(S)
        out = [c for i in range(r) if not S >> i & 1 for c in range(i * p, i * p + p)]
        if not out: return L1
        T = L1[:, out]
        ker = nullspace([T.T.copy()], L1.shape[0], p)
        return ker @ L1 % p
    L = {S: lam(S) for S in range(1, inf)}
    excess = -99; bad = []; ndimle = 0
    for S in range(1, inf):
        k = bin(S).count("1")
        LS = L[S]
        topdeg = any(LS[:, i * p:(i + 1) * p].sum(1).astype(int).__mod__(p).any() for i in range(r))
        inc_inf = d(S | inf) - d(S)
        assert 1 <= inc_inf <= k, "CT1"
        for i in range(r):
            if not S >> i & 1: continue
            T = S ^ (1 << i)
            a0 = d(S) - (d(T) if T else 0)
            a1 = d(S | inf) - (d(T | inf) if T else 0)
            if not T: a1 = d(S | inf)                     # the net {inf} has no relations
            STAT["pairs"] += 1
            assert a1 <= a0 + 1, ("Theorem CN1 violated", name, S, i)
            if not topdeg: assert a1 == a0 + 1, ("equality in CN1", name, S, i)
            STAT["plus1" if a1 == a0 + 1 else "less"] += 1
            D1 = rank(LS[:, i * p:(i + 1) * p], p) - 1    # dim of a uniserial space = degree + 1
            assert a0 >= D1 + 1
            if d(S) == LS.shape[0]: assert a0 == D1 + 1
            ex = max(a0 - (k - 1), a1 - k)
            excess = max(excess, ex)
            if ex > 0: bad.append((S, i))
        excess = max(excess, inc_inf - k)
    inv = sum(d(S) == L[S].shape[0] for S in L)
    print(f"{name:34s} n={n:3d} p={p:2d} rows={r} dim N={N.shape[0]:3d} max excess={excess} violations={len(bad)} "
          f"sets with N_K=Lambda_1: {inv}/{len(L)} dims4={sorted({d(S) for S in L if bin(S).count('1') == 4})} {time.time()-t0:.0f}s {note}", flush=True)
    return bad

# ---------------------------------------------------------------- nets
def semilinear(p, q, r, rng, kind):
    """Z_p x F_q, u_i(w,j) = (lam_i(j) w + k_i(j), mu_i j)"""
    F = GF(q)
    G = Group([(z, e) for z in range(p) for e in range(q)],
              lambda a, b: ((a[0] + b[0]) % p, F.add(a[1], b[1])), lambda g: g[0], p)
    mu = rng.sample(range(q), r)
    base = rng.sample(range(p), r)
    lam = [base if kind in ("same", "linear") else rng.sample(range(p), r) for _ in range(q)]
    if kind in ("two", "two0"):
        other = rng.sample(range(p), r); lam = [rng.choice([base, other]) for _ in range(q)]
    if kind == "UV":                                    # Proposition CT4.6(c), beta = 2, gamma = 3
        lam = [rng.choice([(0, 5, 4, 3), (0, 5, 8, 9)]) for _ in range(q)]
        lam[0], lam[1] = (0, 5, 4, 3), (0, 5, 8, 9)
    k = [[0 if kind in ("linear", "two0", "UV") else rng.randrange(p) for _ in range(q)] for _ in range(r)]
    return G, [[G.ix[((lam[j][i] * w + k[i][j]) % p, F.mul(mu[i], j))] for w in range(p) for j in range(q)] for i in range(r)]

def aff_net(q, p, r, rng):
    G, F = affine(q, p)
    lam = rng.sample(range(p), r)
    mu = [rng.sample(range(q), r) for _ in range(p)]
    ka = [[rng.randrange(q) for _ in range(p)] for _ in range(r)]
    return G, [[G.ix[(F.add(F.mul(mu[w][i], j), ka[i][w]), lam[i] * w % p)] for w in range(p) for j in range(q)] for i in range(r)]

def random_third_row(G, rng, tries=2000, limit=20000):
    """rows 1, id, theta with theta and x^{-1}theta(x) bijective (randomised backtracking)"""
    n = G.n
    for _ in range(tries):
        th = [None] * n; used = set(); du = set(); nodes = 0
        free = set(range(n))
        def rec():
            nonlocal nodes
            if not free: return True
            nodes += 1
            if nodes > limit: return False
            best = None
            for x in rng.sample(sorted(free), min(len(free), 6)):
                c = [y for y in range(n) if y not in used and G.mul[G.inv[x], y] not in du]
                if best is None or len(c) < len(best[1]): best = (x, c)
                if not c: return False
            x, c = best; rng.shuffle(c); free.discard(x)
            for y in c:
                v = G.mul[G.inv[x], y]
                used.add(y); du.add(v); th[x] = y
                if rec(): return True
                used.discard(y); du.discard(v)
            free.add(x)
            return False
        if rec():
            e = int(np.flatnonzero((G.mul == np.arange(n)).all(1))[0])
            return [[e] * n, list(range(n)), th]
    raise RuntimeError("no row found")

def product_rows(p, Qe, Qop, Qrows, rng):
    G = times_Zp(Qe, Qop, p)
    r = len(Qrows)
    lam = [rng.sample(range(p), r) for _ in Qe]
    k = [[rng.randrange(p) for _ in Qe] for _ in range(r)]
    return G, [[G.ix[((lam[j][i] * w + k[i][j]) % p, Qrows[i][j])] for w in range(p) for j in range(len(Qe))] for i in range(r)]

def powers(Qe, Qop, exps):
    e = next(a for a in Qe if all(Qop(a, b) == b for b in Qe))
    rows = []
    for c in exps:
        row = []
        for x in Qe:
            y = e
            for _ in range(c): y = Qop(y, x)
            row.append(y)
        rows.append(row)
    return rows

def database():
    """known matrices (Handbook of Combinatorial Designs III.3; base blocks as in the SageMath database)"""
    def cyc(mod, p, cols):
        G = abelian(mod, p)
        return G, [[G.ix[tuple(v % m for v, m in zip(c[i], mod))] for c in cols] for i in range(len(cols[0]))]
    # (12,6,1)
    M = ["00 00 00 00 00 00", "00 01 10 03 12 04", "00 02 12 10 01 15", "00 03 02 01 15 14", "00 04 11 13 05 02",
         "00 05 01 15 13 11", "00 10 13 02 03 12", "00 11 15 12 14 10", "00 12 04 05 02 13", "00 13 14 04 11 01",
         "00 14 05 11 10 03", "00 15 03 14 04 05"]
    yield ("Z_12-type (12,6,1)", *cyc((2, 6), 3, [[(int(s[0]), int(s[1])) for s in l.split()] for l in M]))
    # (21,6,1)
    M = [[8, 17, 20, 2], [9, 16, 4, 15], [11, 5, 10, 6], [14, 1, 3, 13], [18, 19, 12, 7]]
    cols = [[(0,)] * 6]
    for t in zip(*M):
        for s in range(5): cols.append([(t[(j + s) % 5],) for j in range(5)] + [(0,)])
    yield ("Z_21 (21,6,1)", *cyc((21,), 7, cols))
    yield ("Z_21 (21,6,1)", *cyc((21,), 3, cols))
    # (24,8,1)
    T = """0000 0000 0000 0000 0000 0000 0000 0000 0000 0000 0000 0000
           0000 0010 0100 0110 1000 1010 1100 1110 2000 2010 2100 2110
           0000 0011 1001 2110 0111 2011 2111 1000 0100 1100 1101 2010
           0000 1010 1011 2000 1101 2110 0001 0101 2100 2001 0111 1100
           0000 0001 2010 1111 2111 2100 1101 0011 1010 2101 1000 0110
           0000 1000 2001 1011 0100 1100 0110 2101 2111 0010 1111 2011
           0000 1001 0111 2100 2000 0010 1110 2011 1100 1011 0101 2111
           0000 1011 2101 0100 2110 1001 2000 0110 0101 1111 2011 1010""".split()
    T = [[tuple(map(int, s)) for s in T[12 * i:12 * i + 12]] for i in range(8)]
    sh = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]
    cols = [list(R) for R in zip(*T)]
    cols += [[(a, b + s, c + t, d + u) for (a, b, c, d), (s, t, u) in zip(R, sh)] for R in zip(*T)]
    yield ("Z_3 x Z_2^3 (24,8,1)", *cyc((3, 2, 2, 2), 3, cols))
    # (28,6,1)
    M = [["00", "36", "11", "11", "13", "14", "00", "14", "25"], ["22", "00", "15", "21", "22", "26", "33", "00", "21"],
         ["23", "34", "00", "35", "32", "34", "32", "16", "00"], ["05", "26", "05", "06", "23", "00", "04", "15", "34"],
         ["03", "03", "35", "00", "05", "36", "11", "01", "23"], ["13", "06", "06", "15", "00", "03", "36", "22", "02"]]
    cols = [[(0, 0, 0)] * 6]
    for t in zip(*M):
        a, b, c, d, e, f = [(int(s[0]) // 2, int(s[0]) % 2, int(s[1])) for s in t]
        cols += [[a, b, c, d, e, f], [b, c, a, f, d, e], [c, a, b, e, f, d]]
    yield ("Z_7 x Z_2^2 (28,6,1)", *cyc((2, 2, 7), 7, cols))
    # (39,6,1)
    M = [[0, 0, 0, 0, 0, 0], [4, 23, 13, 5, 12, 11], [25, 11, 22, 34, 23, 6], [13, 4, 20, 17, 15, 29],
         [27, 21, 8, 16, 19, 26], [16, 19, 34, 38, 26, 21]]
    cols = [[0] * 6, [1, 16, 22, 17, 38, 23], [-1, -16, -22, -17, -38, -23]]
    for t in zip(*M):
        t = list(t)
        for _ in range(3):
            cols += [t, [-v for v in t]]
            a, b, c, d, e, f = t
            t = [16 * v for v in (c, a, b, f, d, e)]
    cols = [[(v,) for v in c] for c in cols]
    yield ("Z_39 (39,6,1)", *cyc((39,), 13, cols))
    yield ("Z_39 (39,6,1)", *cyc((39,), 3, cols))
    # (45,7,1)
    M = ["000 221 311 412 401 011 021 322", "000 121 422 120 410 311 300 212", "000 411 221 320 120 210 100 321",
         "000 010 211 400 002 422 322 122", "000 312 210 022 421 021 201 112", "000 211 122 301 201 100 421 110",
         "000 000 000 000 000 000 000 000"]
    M = [[tuple(map(int, s)) for s in l.split()] for l in M]
    M2 = [list(l) for l in M]
    for i in range(6): M2[i] = M2[i] + (M2[5 - i][1:8])
    M2[6] = M2[6] + M2[6][1:8]
    sh = [(0, 1), (2, 0), (1, 2), (2, 1), (1, 0), (0, 2), (0, 0)]
    cols = [[(x, y + s * i, z + t * i) for (x, y, z), (s, t) in zip(R, sh)] for R in zip(*M2) for i in range(3)]
    yield ("Z_5 x Z_3^2 (45,7,1)", *cyc((5, 3, 3), 5, cols))
    # (75,8,1)
    M = ["200 000 000 100 000 100 100 000", "023 144 113 104 243 003 144 000", "132 211 140 030 104 241 012 000",
         "024 131 202 001 240 122 000 000", "112 223 031 142 210 143 244 000", "014 044 241 130 131 200 240 000",
         "044 201 233 232 002 212 142 000", "242 241 231 122 130 002 242 000"]
    M = [[tuple(map(int, s)) for s in l.split()] for l in M]
    M = [M[i] + M[7 - i][:7] for i in range(8)]
    sh = [(0, 1), (1, 0), (1, 2), (2, 2), (3, 3), (4, 3), (4, 0), (0, 4)]
    cols = [[(a, b + s * x, c + t * x) for (a, b, c), (s, t) in zip(R, sh)] for R in zip(*M) for x in range(5)]
    yield ("Z_3 x Z_5^2 (75,8,1)", *cyc((3, 5, 5), 3, cols))
    # (48,9,1)
    F = GF(16); bit4 = lambda e: tuple(e >> i & 1 for i in range(4))
    A = """0,4 2,2 2,2 0,13 0,4 2,13 0,1 0,7 1,7 2,2 0,6 2,9
           2,7 0,9 2,7 2,3 0,3 0,9 1,12 0,6 0,12 2,14 2,7 0,11
           2,12 2,12 0,14 0,14 2,8 0,8 0,2 1,2 0,11 0,1 2,4 2,12
           1,3 0,2 0,10 0,14 0,9 1,3 0,12 2,13 2,1 2,9 2,0 1,7
           0,0 1,8 0,7 1,8 0,4 0,14 2,6 0,2 2,3 1,12 2,14 2,5
           0,12 0,5 1,13 0,4 1,13 0,9 2,8 2,11 0,7 2,10 1,2 2,4
           1,12 2,0 1,14 0,6 1,9 0,14 1,4 0,5 1,8 1,3 2,1 1,1
           1,4 1,2 2,5 0,4 0,11 1,14 1,13 1,9 0,10 1,6 1,8 2,6
           2,10 1,9 1,7 1,4 0,9 0,1 0,0 1,3 1,14 2,11 1,11 1,13""".split()
    A = [[tuple(map(int, s.split(","))) for s in A[12 * i:12 * i + 12]] for i in range(9)]
    V = [12, 2, 7, 0, 5, 10, 3, 8, 13]
    cols = []
    for R in zip(*A):
        cols.append([(a,) + bit4(F.pw(2, b)) for a, b in R])
        cols += [[(a,) + bit4(F.pw(2, b) ^ F.pw(2, x + u)) for (a, b), x in zip(R, V)] for u in (0, 1, 4)]
    yield ("Z_3 x Z_2^4 (48,9,1)", *cyc((3, 2, 2, 2, 2), 3, cols))
    # (56,8,1)
    F = GF(8); w = [F.pw(2, k) for k in range(7)]
    bits = lambda e: (e >> 2 & 1, e >> 1 & 1, e & 1)
    second = [[0] * 8, [1, 6, 1, 1, 6, 1, 6, 6], [4, 3, 4, 4, 3, 4, 3, 3], [2, 5, 2, 2, 5, 2, 5, 5],
              [2, 5, 2, 2, 5, 2, 5, 5], [4, 3, 4, 4, 3, 4, 3, 3], [1, 6, 1, 1, 6, 1, 6, 6], [0] * 8]
    M = [[(0 if c == 0 else w[(row + c - 1) % 7], second[row][c]) for c in range(8)] for row in range(7)] + [[(1, 0)] * 8]
    cols = []
    for R in zip(*M):
        R = list(R)
        for _ in range(7):
            cols.append([bits(e) + (z,) for e, z in R])
            R = [(F.mul(2, R[(j - 1) % 7][0]), R[(j - 1) % 7][1]) for j in range(7)] + [(F.mul(2, R[7][0]), R[7][1])]
    yield ("Z_7 x Z_2^3 (56,8,1)", *cyc((2, 2, 2, 7), 7, cols))

def control(p):
    """The violating 5-net of order 4p over the dihedral group of order 4p (no normal p-complement)."""
    class H: pass
    op = lambda a, b: (a[0] ^ b[0], a[1] ^ b[1], ((-a[2] if b[1] else a[2]) + b[2]) % p)   # c^x s^y tau^z
    G = H(); G.p = p; G.n = 4 * p
    E = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in range(p)]; ix = {e: i for i, e in enumerate(E)}
    G.mul = np.array([[ix[op(a, b)] for b in E] for a in E])
    gg = [(0, 0), (1, 1), (1, 0), (0, 1)]; aa = [(0, 0), (1, 0), (0, 1), (1, 1)]
    dot = lambda u, v: (u[0] * v[0] + u[1] * v[1]) % 2
    U = [[ix[(dot(gg[i], j), dot(aa[i], j), (1 - 2 * dot(aa[i], j)) * (i * w + (1 - 2 * dot(aa[3], j)) * (i == 1)) % p)]
          for j in itertools.product((0, 1), repeat=2) for w in range(p)] for i in range(4)]
    U = np.array(U)
    inv = np.argmax(G.mul == ix[(0, 0, 0)], axis=1)
    for i, l in itertools.combinations(range(4), 2):
        assert len(set(G.mul[inv[U[l]], U[i]])) == 4 * p
    _, d = dimensions(G, U)
    print(f"control, dihedral group of order {4*p}: row 4 has the increment {d(15) - d(7)} without and {d(31) - d(23)} with the centre class (bound 4)")
    assert (d(15) - d(7), d(31) - d(23)) == (3, 5)

if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    rng = random.Random(seed)
    viol = 0
    print("known matrices, abelian groups")
    for name, G, U in database():
        viol += len(check(name, G, U))
    print("Z_p x F_q, rows (lam_i(j) w + k_i(j), mu_i j)")
    for p, q, r, kinds in [(3, 4, 3, 4), (5, 4, 4, 9), (3, 8, 3, 3), (5, 8, 5, 6), (7, 4, 4, 12), (11, 4, 4, 6), (13, 4, 4, 4), (7, 8, 6, 2),
                           (5, 3, 3, 4), (7, 3, 3, 4), (13, 3, 3, 2), (7, 5, 5, 4), (3, 5, 3, 3), (11, 5, 5, 2), (3, 7, 3, 2), (2, 7, 2, 2), (2, 5, 2, 2)]:
        for t in range(kinds):
            kind = ["linear", "same", "two0", "any", "two"][t % 5]
            G, U = semilinear(p, q, r, rng, kind)
            viol += len(check(f"Z_{p} x F_{q} {kind}", G, U))
    for p, q in [(7, 4), (13, 4), (7, 8), (11, 5)]:
        G, U = semilinear(p, q, 4, rng, "UV")
        viol += len(check(f"Z_{p} x F_{q} CT4.6(c)", G, U))
    print("Z_4 and S_3: two rows only (cyclic Sylow 2-subgroup)")
    for nm, G in [("Z_3 x Z_4", abelian((3, 4), 3)), ("Z_5 x Z_4", abelian((5, 4), 5)), ("Z_5 x S_3", times_Zp(*S3, 5))]:
        e = int(np.flatnonzero((G.mul == np.arange(G.n)).all(1))[0])
        viol += len(check(nm, G, [[e] * G.n, list(range(G.n))]))
    print("random third row")
    for nm, G, k in [("Z_15", abelian((15,), 5), 4), ("Z_15", abelian((15,), 3), 4), ("Z_3 x Z_2^2", abelian((3, 2, 2), 3), 10),
                     ("Z_5 x Z_2^2", abelian((5, 2, 2), 5), 3), ("Z_3 x Z_2^3", abelian((3, 2, 2, 2), 3), 4), ("Z_3 x Z_2 x Z_4", abelian((3, 2, 4), 3), 4),
                     ("Z_3 x D_4", times_Zp(*D4, 3), 4), ("Z_3 x Q_8", times_Zp(*Q8, 3), 4), ("A_4 = Z_2^2 : Z_3", affine(4, 3)[0], 25),
                     ("Z_7 : Z_3", affine(7, 3)[0], 8)]:
        for _ in range(k):
            viol += len(check(nm + " random", G, random_third_row(G, rng)))
    print("Z_p x Q, Q non-abelian")
    for nm, Q, p, k in [("D_4", D4, 5, 3), ("Q_8", Q8, 5, 3), ("A_4", A4, 5, 2)]:
        H = Group(Q[0], Q[1], lambda g: 0, 1)
        for _ in range(k):
            rows = [[H.elts[v] for v in row] for row in random_third_row(H, rng)]
            G, U = product_rows(p, *Q, rows, rng)
            viol += len(check(f"Z_{p} x {nm}", G, U))
    Q = frob(7, 3)
    G, U = product_rows(5, *Q, powers(*Q, (0, 1, 2)), rng)
    viol += len(check("Z_5 x (Z_7 : Z_3)", G, U))
    print("F_q : Z_p (normal p-complement, not a direct product)")
    for q, p, r, k in [(4, 3, 3, 6), (7, 3, 3, 4), (8, 7, 6, 3), (11, 5, 5, 3), (16, 3, 3, 2), (16, 5, 5, 1)]:
        for _ in range(k):
            G, U = aff_net(q, p, r, rng)
            viol += len(check(f"F_{q} : Z_{p}", G, U))
    control(5); control(7)
    print("pairs (K, row) checked:", STAT["pairs"], " increment exactly +1:", STAT["plus1"], " smaller:", STAT["less"])
    print("violations of a stage:", viol)
