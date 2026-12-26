# Nets from difference matrices over a group G (central translation group G, centre class "inf").
# Points (x, y) in G x G.  Class inf: lines x = const.  Row i (a map s_i : G -> G): lines { (x, g*s_i(x)) }, g in G.
# Abelian G written additively: line of row i through (x, y) has label y - s_i(x).
import numpy as np, itertools

def rank_mod(M, p):
    M = np.array(M, dtype=np.int64) % p
    r = 0
    rows, cols = M.shape
    for c in range(cols):
        piv = None
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0:
            continue
        piv = r + nz[0]
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r] = (M[r] * inv) % p
        f = M[:, c].copy(); f[r] = 0
        idx = np.nonzero(f)[0]
        if len(idx):
            M[idx] = (M[idx] - np.outer(f[idx], M[r])) % p
        r += 1
        if r == rows:
            break
    return r

def nullspace_mod(M, p):
    """basis of {v : M v = 0} over F_p, M is rows x cols"""
    M = np.array(M, dtype=np.int64) % p
    rows, cols = M.shape
    r = 0; pivs = []
    for c in range(cols):
        if r == rows: break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        piv = r + nz[0]
        if piv != r: M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r] = (M[r] * inv) % p
        f = M[:, c].copy(); f[r] = 0
        idx = np.nonzero(f)[0]
        if len(idx): M[idx] = (M[idx] - np.outer(f[idx], M[r])) % p
        pivs.append(c); r += 1
    free = [c for c in range(cols) if c not in pivs]
    B = []
    for fcol in free:
        v = np.zeros(cols, dtype=np.int64); v[fcol] = 1
        for i, pc in enumerate(pivs):
            v[pc] = (-M[i, fcol]) % p
        B.append(v)
    return np.array(B, dtype=np.int64).reshape(len(B), cols)

class Group:
    def __init__(self, els, mul):
        self.els = els; self.n = len(els)
        idx = {e: i for i, e in enumerate(els)}
        n = self.n
        self.mul = np.array([[idx[mul(a, b)] for b in els] for a in els], dtype=np.int64)
        self.e = [i for i in range(n) if all(self.mul[i, j] == j for j in range(n))][0]
        self.inv = np.array([int(np.nonzero(self.mul[i] == self.e)[0][0]) for i in range(n)])

def abelian(p):  # Z_p x Z_2 x Z_2, element (a,b,c)
    els = [(a, b, c) for a in range(p) for b in range(2) for c in range(2)]
    return Group(els, lambda x, y: ((x[0] + y[0]) % p, x[1] ^ y[1], x[2] ^ y[2]))

def dihedral(N):  # dihedral group of order 2N: (r, s): r in Z_N, s in Z_2 ; (r1,s1)(r2,s2) = (r1 + (-1)^s1 r2, s1+s2)
    els = [(r, s) for r in range(N) for s in range(2)]
    return Group(els, lambda x, y: ((x[0] + (y[0] if x[1] == 0 else -y[0])) % N, x[1] ^ y[1]))

def alt4():
    perms = [q for q in itertools.permutations(range(4)) if sum(1 for i in range(4) for j in range(i) if q[j] > q[i]) % 2 == 0]
    return Group(perms, lambda x, y: tuple(x[y[i]] for i in range(4)))

def net_lines(G, rows, with_inf=True):
    """list of classes; each class = array L[x,y] = line label of the point (x,y)"""
    n = G.n
    cls = []
    if with_inf:
        cls.append(np.repeat(np.arange(n)[:, None], n, axis=1))
    for s in rows:
        s = np.asarray(s)
        # line label g with y = g * s(x)  ->  g = y * s(x)^{-1}
        L = G.mul[np.arange(n)[None, :], G.inv[s][:, None]]   # L[x, y] = y * s(x)^{-1}
        cls.append(L)
    return cls

def check_net(cls, n):
    for a in range(len(cls)):
        for b in range(a):
            if len(set((cls[a] * n + cls[b]).ravel().tolist())) != n * n:
                return False
    return True

def incidence(cls, n):
    k = len(cls)
    M = np.zeros((n * n, k * n), dtype=np.int64)
    pts = np.arange(n * n)
    for c, L in enumerate(cls):
        M[pts, c * n + L.ravel()] = 1
    return M

def dimN(cls, n, p):
    if len(cls) == 0: return 0
    return len(cls) * n - rank_mod(incidence(cls, n), p)

def orthomorphisms(G, limit=None, rng=None):
    """bijections th with th(e)=e (identity index G.e must be 0) and x -> th(x) x^{-1} bijective. all (or random order with limit)"""
    n = G.n; assert G.e == 0
    res = []
    th = [0] * n; usedv = [False] * n; usedd = [False] * n
    usedv[0] = usedd[0] = True
    def rec(x):
        if limit is not None and len(res) >= limit: return
        if x == n:
            res.append(tuple(th)); return
        vs = list(range(1, n))
        if rng is not None: rng.shuffle(vs)
        for v in vs:
            if usedv[v]: continue
            dd = G.mul[v, G.inv[x]]
            if usedd[dd]: continue
            usedv[v] = usedd[dd] = True; th[x] = v
            rec(x + 1)
            usedv[v] = usedd[dd] = False
            if limit is not None and len(res) >= limit: return
    rec(1)
    return res

def orthogonal(G, s, t):
    """x -> s(x) t(x)^{-1} bijective"""
    d = G.mul[np.asarray(s), G.inv[np.asarray(t)]]
    return len(set(d.tolist())) == G.n
