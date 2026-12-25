# Control on real nets of order 4p: G = Z_p x Z_2 x Z_2
# usage: python v4p_ctrl_real.py seed nth p
# classes x, y, x+y, x+theta_1(y), x+theta_2(y), ...
# (theta_i random orthomorphisms, theta_i - theta_j bijective).  For every 3 classes: special or not (F_5).
# For every 4 classes with >= 3 special triples: dimension of the span of their relations mod constants (Theorem V: 2).
# For every class u: the link graph must be diamond-free.
import itertools, random, sys
import numpy as np
p = int(sys.argv[3]) if len(sys.argv) > 3 else 5
n = 4 * p
G = [(a, b, c) for a in range(p) for b in range(2) for c in range(2)]
idx = {g: i for i, g in enumerate(G)}
def add(g, h): return ((g[0] + h[0]) % p, (g[1] + h[1]) % 2, (g[2] + h[2]) % 2)
def sub(g, h): return ((g[0] - h[0]) % p, (g[1] - h[1]) % 2, (g[2] - h[2]) % 2)
def rand_orth(prev, rng, tries=200000):
    # theta bijective, theta - id bijective (so that x+theta(y) is orthogonal to x+y... ) and theta - prev_i bijective
    order = list(range(n));
    th = [None] * n; used = set(); useds = [set() for _ in range(len(prev) + 1)]
    cnt = [0]
    def rec(k):
        cnt[0] += 1
        if cnt[0] > tries: return False
        if k == n: return True
        y = G[order[k]]
        cand = list(range(n)); rng.shuffle(cand)
        for v in cand:
            if v in used: continue
            gv = G[v]
            ds = [idx[sub(gv, y)]] + [idx[sub(gv, G[pr[order[k]]])] for pr in prev]
            if any(d in useds[i] for i, d in enumerate(ds)): continue
            used.add(v); th[order[k]] = v
            for i, d in enumerate(ds): useds[i].add(d)
            if rec(k + 1): return True
            used.discard(v)
            for i, d in enumerate(ds): useds[i].discard(d)
        return False
    return th if rec(0) else None
def nullspace_mod(M):
    M = M.copy() % p; rows, cols = M.shape; piv = []; r = 0
    for c in range(cols):
        pr = None
        for i in range(r, rows):
            if M[i, c] % p: pr = i; break
        if pr is None: continue
        M[[r, pr]] = M[[pr, r]]
        M[r] = (M[r] * pow(int(M[r, c]), p - 2, p)) % p
        for i in range(rows):
            if i != r and M[i, c] % p: M[i] = (M[i] - M[i, c] * M[r]) % p
        piv.append(c); r += 1
        if r == rows: break
    free = [c for c in range(cols) if c not in piv]
    basis = []
    for f in free:
        v = np.zeros(cols, dtype=np.int64); v[f] = 1
        for i, c in enumerate(piv): v[c] = (-M[i, f]) % p
        basis.append(v)
    return basis
def rank_mod(vs):
    if not vs: return 0
    M = np.array(vs) % p
    return M.shape[1] - len(nullspace_mod(M))
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
nth = int(sys.argv[2]) if len(sys.argv) > 2 else 2
thetas = []
while len(thetas) < nth:
    t = rand_orth(thetas, rng)
    if t is None:
        print("no further orthomorphism found; using", len(thetas)); break
    thetas.append(t)
# classes: 0: x, 1: y, 2: x+y, 3..: x+theta_i(y)
def line(cls, x, y):
    if cls == 0: return x
    if cls == 1: return y
    if cls == 2: return idx[add(G[x], G[y])]
    return idx[add(G[x], G[thetas[cls - 3][y]])]
K = 3 + len(thetas)
pts = [(x, y) for x in range(n) for y in range(n)]
def relspace(classes):
    M = np.zeros((n * n, n * len(classes)), dtype=np.int64)
    for i, (x, y) in enumerate(pts):
        for k, c in enumerate(classes): M[i, n * k + line(c, x, y)] = 1
    return nullspace_mod(M)
def consts(k):
    out = []
    for i in range(1, k):
        v = np.zeros(n * k, dtype=np.int64); v[:n] = 1; v[n * i:n * i + n] = p - 1; out.append(v)
    return out
special = {}
rel = {}
for T in itertools.combinations(range(K), 3):
    ns = relspace(T)
    special[T] = (len(ns) == 3)
    if special[T]: rel[T] = ns
print("classes", K, "special triples", sum(special.values()), "of", len(special))
for Q in itertools.combinations(range(K), 4):
    sp = [T for T in itertools.combinations(Q, 3) if special[T]]
    if len(sp) >= 3:
        vs = []
        for T in sp:
            for v in rel[T]:
                w = np.zeros(4 * n, dtype=np.int64)
                for k, c in enumerate(T):
                    j = Q.index(c); w[n * j:n * j + n] = v[n * k:n * k + n]
                vs.append(w)
        d = rank_mod(vs + consts(4)) - 3
        dimN = len(relspace(Q))
        print(" 4-set", Q, "special", len(sp), "dim V =", d, "dim N =", dimN, "OK" if d == 2 else "VIOLATION")
viol = 0
for u in range(K):
    rest = [v for v in range(K) if v != u]
    adj = lambda a, b: special[tuple(sorted((u, a, b)))]
    for y, w in itertools.combinations(rest, 2):
        if not adj(y, w): continue
        for x, z in itertools.combinations([v for v in rest if v not in (y, w)], 2):
            if adj(y, x) and adj(y, z) and adj(w, x) and adj(w, z) and not adj(x, z): viol += 1
print("diamonds in link graphs:", viol)
print("special:", [T for T in special if special[T]])
