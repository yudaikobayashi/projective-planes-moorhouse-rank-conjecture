# Independent check of notes/codes.md (Lemma 1.2, Theorem 1.3) from incidence matrices of projective planes.
# For a point X and a set K of lines through X it computes d(K) = dim of H-words supported on the lines of K minus X,
# d'(K) = same for C^perp, and dim N_K (net relations), and checks the general duality
# d'(K^c) - d(K) = (n+1-k) n - dim H, N_K = d'(K) for k <= n, and, when p || n, d = d' and the formula of Theorem 1.3.
# Planes: PG(2,q) for q = 2,3,4,5,7,8,9, the Hall plane of order 9 and its dual.
import sys, itertools, random
import numpy as np

def rank_mod(M, p):
    M = np.array(M, dtype=np.int64) % p
    r = 0; rows, cols = M.shape
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i, c]: piv = i; break
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r] = (M[r] * inv) % p
        nz = np.nonzero(M[:, c])[0]
        for i in nz:
            if i != r: M[i] = (M[i] - M[i, c] * M[r]) % p
        r += 1
        if r == rows: break
    return r

# ---- GF(q) ----
def make_gf(p, e):
    polys = {(3, 2): [2, 2, 1], (2, 2): [1, 1, 1], (2, 3): [1, 1, 0, 1]}  # x^2+2x+2? use check below
    if e == 1:
        els = list(range(p)); add = lambda a, b: (a + b) % p; mul = lambda a, b: (a * b) % p
        return els, add, mul
    # search irreducible monic poly of degree e
    def irreducible(f):
        for a in itertools.product(range(p), repeat=e):
            pass
        return True
    for coeffs in itertools.product(range(p), repeat=e):
        f = list(coeffs) + [1]  # f0..f_{e-1}, 1
        if f[0] == 0: continue
        # check no roots and (for e<=3) irreducible
        ok = all(sum(f[i] * pow(x, i, p) for i in range(e + 1)) % p for x in range(p))
        if ok: break
    els = list(itertools.product(range(p), repeat=e))
    def add(a, b): return tuple((x + y) % p for x, y in zip(a, b))
    def mul(a, b):
        r = [0] * (2 * e - 1)
        for i in range(e):
            for j in range(e): r[i + j] = (r[i + j] + a[i] * b[j]) % p
        for d in range(2 * e - 2, e - 1, -1):
            c = r[d]
            if c:
                for i in range(e): r[d - e + i] = (r[d - e + i] - c * f[i]) % p
                r[d] = 0
        return tuple(r[:e])
    return els, add, mul

def pg2(p, e):
    els, add, mul = make_gf(p, e)
    zero, one = els[0], (els[1] if e == 1 else tuple([1] + [0] * (e - 1)))
    pts = []
    for a in els:
        for b in els: pts.append((one, a, b))
    for b in els: pts.append((zero, one, b))
    pts.append((zero, zero, one))
    lines = pts
    def dot(u, v):
        s = zero
        for x, y in zip(u, v): s = add(s, mul(x, y))
        return s
    inc = [[1 if dot(L, P) == zero else 0 for P in pts] for L in lines]
    return np.array(inc, dtype=np.int64)

def hall9():
    p = 3
    els, add, mul = make_gf(3, 2)
    zero = (0, 0)
    vecs = [tuple(v) for v in itertools.product(range(3), repeat=4)]
    # GF(9)^2 as GF(3)^4: (x, y) with x=(x0,x1), y=(y0,y1)
    comps = []
    for m in els:
        S = frozenset(x + mul(m, x) for x in els)
        comps.append(S)
    comps.append(frozenset(zero + y for y in els))
    sub = [c for c in comps[:]]
    base = [frozenset(x + mul((a, 0), x) for x in els) for a in range(3)] + [comps[-1]]
    union = set().union(*base)
    # enumerate all 2-dim subspaces
    def span(u, v):
        return frozenset(tuple((a * u[i] + b * v[i]) % 3 for i in range(4)) for a in range(3) for b in range(3))
    subs = set()
    nz = [v for v in vecs if any(v)]
    for u in nz:
        for v in nz:
            S = span(u, v)
            if len(S) == 9: subs.add(S)
    opp = [S for S in subs if S <= union and S not in base]
    assert len(opp) == 4, len(opp)
    spread = [c for c in comps if c not in base] + opp
    assert len(spread) == 10
    cov = set().union(*spread); assert len(cov) == 81
    pts = list(vecs) + [('inf', i) for i in range(10)]
    idx = {P: i for i, P in enumerate(pts)}
    lines = []
    for si, S in enumerate(spread):
        seen = set()
        for v in vecs:
            if v in seen: continue
            L = frozenset(tuple((v[i] + s[i]) % 3 for i in range(4)) for s in S)
            seen |= L
            lines.append([idx[x] for x in L] + [idx[('inf', si)]])
    lines.append([idx[('inf', i)] for i in range(10)])
    M = np.zeros((91, 91), dtype=np.int64)
    for li, L in enumerate(lines):
        for x in L: M[li, x] = 1
    # check plane
    G = M.T @ M
    assert (G[~np.eye(91, dtype=bool)] == 1).all()
    return M

def analyse(name, A, p, Xs, maxK=None, rng=None):
    v = A.shape[1]
    n = int(A[0].sum()) - 1
    rkC = rank_mod(A, p)
    D = (A[1:] - A[0]) % p  # spans H
    dimH = rank_mod(D, p)
    dimCperp = v - rkC
    print(f"== {name}: n={n} p={p} dimC={rkC} dimH={dimH} dimCperp={dimCperp} (n^2+n+2)/2={(n*n+n+2)//2}")
    bad = 0; tested = 0; epsK = {}
    for X in Xs:
        ms = [i for i in range(A.shape[0]) if A[i, X]]
        notX = [i for i in range(A.shape[0]) if not A[i, X]]
        allK = range(1, n + 2)
        Ks = []
        if n + 1 <= 10:
            for k in allK:
                Ks += list(itertools.combinations(range(n + 1), k))
        else:
            for k in allK:
                for _ in range(6): Ks.append(tuple(sorted(rng.sample(range(n + 1), k))))
        cache = {}
        def stats(K):
            K = tuple(sorted(K))
            if K in cache: return cache[K]
            S = sorted(set(j for i in K for j in np.nonzero(A[ms[i]])[0]) - {X})
            comp = [j for j in range(v) if j not in set(S)]
            d = dimH - (rank_mod(D[:, comp], p) if comp else 0)       # H words supported in S
            dp = len(S) - rank_mod(A[:, S], p)                          # C^perp words supported in S
            N = len(S) - rank_mod(A[np.ix_(notX, S)], p)                # net relations
            cache[K] = (d, dp, N)
            return cache[K]
        for K in Ks:
            k = len(K)
            d, dp, N = stats(K)
            tested += 1
            if k <= n:
                Kc = tuple(i for i in range(n + 1) if i not in K)
                dc, dpc, Nc = stats(Kc)
                gen = (dpc - d == (n + 1 - k) * n - dimH)
                if not gen: bad += 1; print("general duality FAIL", X, K)
                if N != dp: bad += 1; print("N_K != d'(K) FAIL", X, K, N, dp)
                if p * p != n and n % p == 0 and (n // p) % p != 0:
                    if not (d == dp and dc - d == n * (n + 1 - 2 * k) // 2): bad += 1; print("pn-duality FAIL", K)
                    if n == p and d != k * (k - 1) // 2: bad += 1; print("C(k,2) FAIL", K, d)
                epsK.setdefault(k, set()).add((dp - d, N - d))
            else:
                epsK.setdefault(k, set()).add((dp - d, N - d))
    print(f"   tested {tested} K's, failures {bad}")
    print("   k: {(d'-d, N-d)} =", {k: sorted(s) for k, s in sorted(epsK.items())})

if __name__ == "__main__":
    rng = random.Random(1)
    for (p, e) in [(3, 1), (5, 1), (7, 1), (2, 1), (2, 2), (2, 3), (3, 2)]:
        A = pg2(p, e)
        analyse(f"PG(2,{p**e})", A, p, [0], rng=rng)
    A = hall9()
    # points 0..80 affine, 81..89 infinite on derived/non-derived dirs, check several X
    analyse("Hall(9)", A, 3, [0, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90], rng=rng)
    # dual Hall plane
    analyse("dual Hall(9)", A.T.copy(), 3, [0, 81, 90, 5], rng=rng)
