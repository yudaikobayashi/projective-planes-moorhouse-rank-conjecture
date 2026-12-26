"""Independent checks for the note cl-transitive-planes-of-order-20.md.

numpy only, one thread, about a minute.  Nothing is read from disk.
Vectors of R^J, R = F_p[tau]/(tau^p - 1), are integer arrays of length n*p,
index j*p + a for the coefficient of tau^a in column j.
"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import itertools, random, sys, time
import numpy as np

T0 = time.time(); random.seed(20); FAIL = []
def say(ok, text):
    if not ok: FAIL.append(text)
    print(("ok    " if ok else "FAIL  ") + text, flush=True)

def rref(A, p):
    A = np.array(A, dtype=np.int64) % p; r = 0
    if A.size == 0: return A[:0], []
    piv = []
    for c in range(A.shape[1]):
        nz = np.nonzero(A[r:, c])[0]
        if not len(nz): continue
        k = r + nz[0]; A[[r, k]] = A[[k, r]]
        A[r] = A[r] * pow(int(A[r, c]), -1, p) % p
        f = A[:, c].copy(); f[r] = 0; A = (A - np.outer(f, A[r])) % p
        piv.append(c); r += 1
        if r == A.shape[0]: break
    return A[:r], piv
def rank(A, p): return len(rref(A, p)[1])

# ---------------------------------------------------------------- modules over R
def row_gens(S, E, p):
    """S signs, E exponents (k x n).  Returns the k*p shifted rows as a (k*p) x (n*p) matrix."""
    k, n = E.shape; M = np.zeros((k * p, n * p), dtype=np.int64)
    for i in range(k):
        for b in range(p): M[i * p + b, np.arange(n) * p + (E[i] + b) % p] = S[i]
    return M
def delta_matrix(p):
    """Rows: coefficients of Delta^k = (tau-1)^k, k = 0..p-1 (a basis of R)."""
    B = [[1] + [0] * (p - 1)]
    for _ in range(p - 1): v = B[-1]; B.append([(v[(a - 1) % p] - v[a]) % p for a in range(p)])
    return np.array(B)
def filtration(W, n, p):
    """A_0, ..., A_{p-1} for the module spanned (over F_p) by the rows of W."""
    inv = rref(np.hstack([delta_matrix(p), np.eye(p, dtype=np.int64)]), p)[0][:, p:]
    X = (W.reshape(-1, p) @ inv % p).reshape(W.shape)          # coordinates in Delta^0..Delta^{p-1}
    X = X.reshape(-1, n, p).transpose(0, 2, 1).reshape(-1, n * p)  # block k = coefficient vector of Delta^k
    R, piv = rref(X, p); out = []
    for k in range(p):
        rows = [R[i, k * n:(k + 1) * n] for i, c in enumerate(piv) if k * n <= c < (k + 1) * n]
        out.append(np.array(rows, dtype=np.int64).reshape(-1, n))
    return out
def same_space(A, B, p):
    r = rank(A, p); return r == rank(B, p) == rank(np.vstack([A, B]), p)
def is_perp(A, B, n, p): return not ((A @ B.T) % p).any() and rank(A, p) + rank(B, p) == n

# ---------------------------------------------------------------- examples
def paley(q):
    qr = {x * x % q for x in range(1, q)}; f = lambda x: 0 if x % q == 0 else (1 if x % q in qr else -1)
    H = np.array([[0] + [1] * q] + [[-1] + [f(j - i) for j in range(q)] for i in range(q)])
    return H + np.eye(q + 1, dtype=int)
def scrambled(H, p):
    """A matrix (+- tau^a) with M M* = n I over Z[Z_p], in general not of the form D1 H D2.
    Two orthogonal rows h, h': multiplying both by tau^c in the columns with h = h' keeps the
    row space over Q[Z_p] up to a unitary 2 x 2 matrix, so all inner products are kept."""
    n = len(H); E = np.zeros((n, n), dtype=np.int64); rows = list(range(n)); random.shuffle(rows)
    for i, l in zip(rows[::2], rows[1::2]):
        E[np.ix_([i, l], np.nonzero(H[i] == H[l])[0])] += random.randrange(1, p)
    E += np.array([random.randrange(p) for _ in range(n)])[:, None] + np.array([random.randrange(p) for _ in range(n)])
    return H, E % p
def gram_over_Z(S, E, p):
    n = len(S); G = np.zeros((n, n, p), dtype=np.int64)
    for i in range(n):
        for l in range(n): np.add.at(G[i, l], (E[i] - E[l]) % p, S[i] * S[l])
    return G
def is_gh(E, p):
    n = len(E); return all((np.bincount((E[i] - E[l]) % p, minlength=p) == n // p).all() for i in range(n) for l in range(i))
def gh_2p(p):   # Jungnickel 1979, Theorem 2.4
    ns = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1); q4 = pow(4, -1, p); iv = pow(ns, -1, p)
    A = [[[0] * p for _ in range(p)] for _ in range(4)]
    for x in range(p):
        for y in range(p):
            A[0][x][y] = (x * y + x * x * q4) % p; A[1][x][y] = (x * y + ns * x * x * q4) % p
            A[2][x][y] = (x * y - y * y - x * x * q4) % p; A[3][x][y] = (x * y - y * y - x * x * q4) * iv % p
    A = np.array(A); return np.block([[A[0], A[1]], [A[2], A[3]]])
def gh_4p(p):
    """GH(4p; Z_p) in 4 x 4 blocks a x^2 + b x z + c z^2, by a meet-in-the-middle search."""
    opts = [(a, b, c) for a in range(p) for b in range(1, p) for c in range(p)]
    x, z = np.meshgrid(np.arange(p), np.arange(p), indexing="ij")
    tab = {o: (o[0] * x * x + o[1] * x * z + o[2] * z * z) % p for o in opts}
    def cnt(o1, o2):
        V = (tab[o1][:, None, :] - tab[o2][None, :, :]) % p
        return np.stack([(V == v).sum(2) for v in range(p)], 2).astype(np.int8).ravel()
    for al in itertools.product(range(p), repeat=3):
        first = [(0, 1, 0)] + [(a, 1, 0) for a in al]
        C = [np.array([cnt(f, o) for o in opts]) for f in first]
        d = {}
        for i in range(len(opts)):
            for j in range(len(opts)): d.setdefault((C[0][i] + C[1][j]).tobytes(), []).append((i, j))
        good = [(i, j, k, l) for k in range(len(opts)) for l in range(len(opts)) for (i, j) in d.get((4 - C[2][k] - C[3][l]).astype(np.int8).tobytes(), ())]
        if not good: continue
        random.shuffle(good); memo = {}
        def cc(a, b):
            if (a, b) not in memo: memo[a, b] = cnt(opts[a], opts[b])
            return memo[a, b]
        comp = lambda r, s: (sum(cc(a, b).astype(int) for a, b in zip(r, s)) == 4).all()
        for r in good[:40]:
            c2 = [s for s in good if comp(r, s)]
            for s in c2[:40]:
                for t in c2:
                    if comp(s, t): return np.block([[tab[o] for o in row] for row in [first] + [[opts[i] for i in w] for w in (r, s, t)]])
    return None
def gh_random(n, p, tries=400):
    """GH(n; Z_p) for small n by randomised row-by-row search (first row and column 0)."""
    lam = n // p
    vecs = []
    def gen(v, c):
        if len(v) == n: vecs.append(tuple(v)); return
        for a in range(p):
            if c[a] < lam: c[a] += 1; v.append(a); gen(v, c); v.pop(); c[a] -= 1
    c0 = [0] * p; c0[0] = 1; gen([0], c0); V = np.array(vecs, dtype=np.int8)
    for _ in range(tries):
        rows = [np.zeros(n, dtype=np.int8)]; C = V
        while len(C) and len(rows) < n:
            r = C[random.randrange(len(C))]; rows.append(r); D = (C - r) % p
            C = C[np.all([(D == a).sum(1) == lam for a in range(p)], axis=0)]
        if len(rows) == n: return np.array(rows, dtype=np.int64)
    return None

# ================================================================= 1. characters chi != 1
print("1. Theorem 3.1 (a)-(c): matrices M of entries +-tau^a with M M* = n I over Z[Z_p]")
for q, p in ((11, 3), (19, 5), (27, 7)):
    if q == 27: # Sylvester-type product with Paley 13 is not available; use Paley II-free order 28 from GF(27)
        els = list(itertools.product(range(3), repeat=3))
        def mul(a, b):   # x^3 = x + 2 over F_3 (x^3 - x + 1 irreducible)
            c = [0] * 5
            for i in range(3):
                for j in range(3): c[i + j] += a[i] * b[j]
            for d in (4, 3): c[d - 2] += c[d]; c[d - 3] += 2 * c[d]; c[d] = 0
            return tuple(t % 3 for t in c[:3])
        sq = {mul(a, a) for a in els if any(a)}; assert len(sq) == 13
        f = lambda a, b: 0 if a == b else (1 if tuple((y - x) % 3 for x, y in zip(a, b)) in sq else -1)
        H = np.array([[0] + [1] * 27] + [[-1] + [f(a, b) for b in els] for a in els]) + np.eye(28, dtype=int)
    else: H = paley(q)
    n = q + 1; assert (H @ H.T == n * np.eye(n)).all()
    S, E = scrambled(H, p); G = gram_over_Z(S, E, p); I = np.zeros_like(G); I[np.arange(n), np.arange(n), 0] = n
    say((G == I).all(), f"n={n} p={p}: M M* = n I over Z[Z_p]")
    triv = all((E[i, j] - E[i, 0] - E[0, j] + E[0, 0]) % p == 0 for i in range(n) for j in range(n))
    say(not triv, f"n={n} p={p}: M is not of the form D1 H D2")
    W = row_gens(S, E, p); A = filtration(W, n, p); h = H % p
    say(rank(W, p) == n * p // 2, f"n={n} p={p}: dim C = np/2 = {n*p//2}")
    say(not ((W @ W.T) % p).any(), f"n={n} p={p}: C is self-orthogonal, so self-dual")
    say(all(same_space(a, h, p) for a in A) and rank(h, p) == n // 2, f"n={n} p={p}: A_0 = ... = A_(p-1) = row space of H, dimension n/2 (free module)")
    d = lambda K: len(K) * p - rank(W[[i * p + b for i in K for b in range(p)]], p) if K else 0
    bad = small = 0; seen = set()
    for k in range(n + 1):
        for _ in range(4):
            K = random.sample(range(n), k); Kc = [i for i in range(n) if i not in K]; dk = d(K); seen.add((k, dk))
            bad += dk - d(Kc) != p * (k - n // 2)
            if k <= (5 if p >= 5 else 4): small += dk != 0
    say(bad == 0 and small == 0, f"n={n} p={p}: d(K) - d(K^c) = p(k - n/2) for {4*(n+1)} random K; d(K) = 0 for |K| <= {5 if p>=5 else 4}")

# ================================================================= 2. the character chi = 1
print("2. Theorem 3.1 (d): generalized Hadamard matrices GH(lambda p; Z_p), p not dividing lambda")
ex = [("GH(5;Z_5)", 5, np.array([[i * j % 5 for j in range(5)] for i in range(5)])), ("GH(7;Z_7)", 7, np.array([[i * j % 7 for j in range(7)] for i in range(7)])),
      ("GH(6;Z_3)", 3, gh_2p(3)), ("GH(10;Z_5)", 5, gh_2p(5)), ("GH(14;Z_7)", 7, gh_2p(7)), ("GH(12;Z_3)", 3, gh_random(12, 3)), ("GH(20;Z_5)", 5, gh_4p(5))]
for name, p, E in ex:
    if E is None: print("      " + name + ": no example found, skipped"); continue
    n = len(E); assert is_gh(E, p); S = np.ones((n, n), dtype=np.int64)
    W = row_gens(S, E, p); soc = np.kron(np.eye(n, dtype=np.int64), np.ones((1, p), dtype=np.int64)); r = rank(W, p)
    say(r == n * (p + 1) // 2 and rank(np.vstack([W, soc]), p) == r, f"{name}: dim W_1 = n(p+1)/2 = {r}, the socle is inside the row module")
    A = filtration(W, n, p); one = np.ones((1, n), dtype=np.int64); cA = np.vstack([one, (E - E[0]) % p])
    say(all(is_perp(A[k], A[p - 2 - k], n, p) for k in range(p - 1)) and same_space(A[0], one, p) and same_space(A[1], cA, p) and len(A[p - 1]) == n,
        f"{name}: A_(p-2-k) = A_k^perp, A_0 = <1>, A_1 = <1, a_i>; dimensions {[len(a) for a in A]}")
    d = lambda K, c: len(K) * p + (n if c else 0) - (rank(np.vstack([W[[i * p + b for i in K for b in range(p)]]] + ([soc] if c else [])), p) if K or c else 0)
    bad = 0
    for k in range(n + 1):
        for _ in range(3):
            K = random.sample(range(n), k); Kc = [i for i in range(n) if i not in K]
            bad += d(Kc, True) - d(K, False) != n * (p + 1) // 2 - k * p
    say(bad == 0, f"{name}: d_1(K^c + oo) - d_1(K) = n(p+1)/2 - kp for {3*(n+1)} random K")

# ================================================================= 3. three rows, actual nets
print("3. Theorem 3.1 (e): 3-nets of difference matrices with 3 rows over G, relations of the whole net")
def group_ab(p, s): # Z_p x Z_2^s
    els = [(a, q) for a in range(p) for q in range(2 ** s)]; ix = {e: i for i, e in enumerate(els)}
    mul = np.array([[ix[(a + c) % p, q ^ r] for (c, r) in els] for (a, q) in els]); return els, mul
def group_dih(p):   # Z_p : Z_2^2, bit 0 inverts
    els = [(a, q) for a in range(p) for q in range(4)]; ix = {e: i for i, e in enumerate(els)}
    mul = np.array([[ix[(a + (-c if q & 1 else c)) % p, q ^ r] for (c, r) in els] for (a, q) in els]); return els, mul
def dim_rel(rows, mul, p, centre):
    n = len(mul); k = len(rows); M = np.zeros((n * n, k * n + (n if centre else 0)), dtype=np.int64)
    for j in range(n):
        for i, u in enumerate(rows): M[j * n + mul[np.arange(n), u[j]], i * n + np.arange(n)] = 1
        if centre: M[j * n:(j + 1) * n, k * n + j] = 1
    return M.shape[1] - rank(M, p)
def random_third(mul):
    """rows 1, x_j = j, y_j : y a bijection with j -> y_j x_j^(-1) a bijection (min-conflict DFS with restarts)."""
    n = len(mul); inv = [int(np.nonzero(mul[i] == 0)[0][0]) for i in range(n)]
    while True:
        U = set(range(n)); V = set(range(n)); y = [None] * n; todo = set(range(n)); steps = 0
        def go():
            nonlocal steps
            if not todo: return True
            steps += 1
            if steps > 3000: return False
            best = None
            for j in todo:
                c = [w for w in U if int(mul[w, inv[j]]) in V]
                if best is None or len(c) < len(best[1]): best = (j, c)
                if not c: return False
            j, c = best; random.shuffle(c); todo.remove(j)
            for w in c:
                v = int(mul[w, inv[j]]); U.remove(w); V.remove(v); y[j] = w
                if go(): return True
                U.add(w); V.add(v)
            todo.add(j); return False
        if go(): return y
for p, s in ((3, 2), (5, 2), (7, 2), (3, 3)):
    els, mul = group_ab(p, s); n = len(els); tot = col = bad = 0; e = [0] * n; idr = list(range(n))
    cubes = {2: lambda q: ((q << 1) ^ (7 if q & 2 else 0)) & 3, 3: lambda q: ((q << 1) ^ (11 if q & 4 else 0)) & 7}[s]  # multiplication by a generator of GF(2^s)
    thirds = [random_third(mul) for _ in range(12)]
    thirds += [[els.index((al * a % p, cubes(q) ^ (a % 2 ** s))) for (a, q) in els] for al in range(2, p)]            # collinear by construction
    for y in thirds:
        b = [els[j][0] for j in range(n)]; c = [els[w][0] for w in y]
        cl = rank([[1] * n, b, c], p) <= 2; d3 = dim_rel([e, idr, y], mul, p, False); d4 = dim_rel([e, idr, y], mul, p, True)
        tot += 1; col += cl; bad += (d3, d4) != ((3, 6) if cl else (2, 5))
    say(bad == 0 and 0 < col < tot, f"Z_{p} x Z_2^{s}: {tot} triples, {col} collinear; (d, d with oo) = (3,6) if collinear, (2,5) if not")
    say(dim_rel([e, idr], mul, p, True) == 3 and dim_rel([e], mul, p, True) == 1, f"Z_{p} x Z_2^{s}: d(oo,a,b) = 3, d(oo,a) = 1")
for p in (3, 5, 7):
    els, mul = group_dih(p); n = len(els)
    say(dim_rel([[0] * n, list(range(n))], mul, p, True) == 2, f"Z_{p} : Z_2^2 (dihedral): d(oo,a,b) = 2")

# ================================================================= 4. Paley matrix of order 20
print("4. Paley type Hadamard matrix of order 20 modulo 5")
H = paley(19) % 5; aug, piv = rref(np.hstack([H, np.eye(20, dtype=np.int64)]), 5); ker = aug[[i for i, c in enumerate(piv) if c >= 20], 20:]
say(len(ker) == 10 and not ((ker @ H) % 5).any(), "left kernel has dimension 10")
w = np.zeros(21, dtype=np.int64); low = np.array(list(itertools.product(range(5), repeat=5))) @ ker[:5] % 5; hi = np.array(list(itertools.product(range(5), repeat=5))) @ ker[5:] % 5
for v in hi: w += np.bincount((((low + v) % 5) != 0).sum(1), minlength=21)
print("      weight distribution of the left kernel:", {i: int(x) for i, x in enumerate(w) if x})
say(not w[1:8].any() and w[8] // 4 == 570, "every 7 rows are independent; 570 minimal dependent sets of 8 rows")
print(f"{'ALL OK' if not FAIL else 'FAILURES: ' + str(FAIL)}   ({time.time()-T0:.0f} s)")
