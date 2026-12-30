# beta(Pi) = Dickson(g mod 2 on 1^perp/1) + [det A < 0]  (n odd)
import numpy as np, sys, glob, os, itertools, random
def rank2(M):
    M = M.copy() % 2; M = M.astype(np.uint8); r = 0; rows, cols = M.shape
    for c in range(cols):
        p = None
        for i in range(r, rows):
            if M[i, c]: p = i; break
        if p is None: continue
        M[[r, p]] = M[[p, r]]
        idx = np.nonzero(M[:, c])[0]; idx = idx[idx != r]
        M[idx] ^= M[r]
        r += 1
        if r == rows: break
    return r
def pg(p):
    pts = [(1, a, b) for a in range(p) for b in range(p)] + [(0, 1, a) for a in range(p)] + [(0, 0, 1)]
    N = len(pts); A = np.zeros((N, N), dtype=np.int64)
    for i, P in enumerate(pts):
        for j, L in enumerate(pts):
            if sum(x * y for x, y in zip(P, L)) % p == 0: A[i, j] = 1
    return A
def load(fn):
    with open(fn) as f:
        n, N = map(int, f.readline().split())
        A = np.zeros((N, N), dtype=np.int64)
        for j in range(N):
            for x in map(int, f.readline().split()): A[x, j] = 1
    return A
def beta(A):
    N = A.shape[0]; n = int(A[0].sum()) - 1; m = N + 1
    assert n % 2 == 1
    g = np.zeros((m, m), dtype=np.int64); g[:N, :N] = A; g[:N, N] = 1; g[N, :N] = 1; g[N, N] = n + 1
    gb = g % 2
    assert ((gb @ gb.T) % 2 == np.eye(m, dtype=np.int64)).all()
    # basis of 1^perp: e_i + e_0, i=1..m-1
    B = np.zeros((m - 1, m), dtype=np.int64); B[:, 0] = 1
    for i in range(1, m): B[i - 1, i] = 1
    img = (B @ ((gb.T + np.eye(m, dtype=np.int64)) % 2)) % 2   # rows: (g-1) applied to basis vectors (as row vectors x -> g x)
    img = (((gb + np.eye(m, dtype=np.int64)) % 2) @ B.T).T % 2
    r_with1 = rank2(np.vstack([img, np.ones((1, m), dtype=np.int64)]))
    D = (r_with1 - 1) % 2
    s, _ = np.linalg.slogdet(A.astype(float))
    return D, int(s), (D + (1 if s < 0 else 0)) % 2, r_with1 - 1
if __name__ == "__main__":
    random.seed(1)
    tests = [("PG(2,%d)" % p, pg(p)) for p in (3, 5, 7, 11, 13)]
    base = "planes/"  # incidence matrices of the non-Desarguesian planes (not included, see code/README.md)
    tests.append(("hughes9", np.load(base + "hughes9.npy").astype(np.int64)))
    for fn in sorted(glob.glob(base + "*.txt")):
        nm = os.path.basename(fn)
        if "hall16" in nm: continue
        if "hall25" in nm and len(sys.argv) < 2: continue
        try: tests.append((nm, load(fn)))
        except Exception as e: print("skip", nm, e)
    for nm, A in tests:
        N = A.shape[0]
        if (int(A[0].sum()) - 1) % 2 == 0: continue
        res = []
        for t in range(3):
            pr = np.random.permutation(N); pc = np.random.permutation(N)
            res.append(beta(A[pr][:, pc]))
        bT = beta(A.T)
        print(nm, "N", N, "beta", [r[2] for r in res], "dual", bT[2], "(D,sign,rk)", res[0][0], res[0][1], res[0][3])
