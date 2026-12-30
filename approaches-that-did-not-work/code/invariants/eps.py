# eps_{3,5} on symmetric 2-(59,29,14) designs (n = 15 = 3*5): relative class of two designs on the same point set
import numpy as np, random
def rankp(M, p):
    M = np.array(M, dtype=np.int64) % p; r = 0; R, C = M.shape
    for c in range(C):
        piv = None
        for i in range(r, R):
            if M[i, c]: piv = i; break
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        M[r] = (M[r] * pow(int(M[r, c]), -1, p)) % p
        for i in range(R):
            if i != r and M[i, c]: M[i] = (M[i] - M[i, c] * M[r]) % p
        r += 1
        if r == R: break
    return r
def paley1(q):
    qr = {(x * x) % q for x in range(1, q)}
    chi = lambda x: 0 if x % q == 0 else (1 if x % q in qr else -1)
    S = np.array([[chi(i - j) for j in range(q)] for i in range(q)])
    H = np.ones((q + 1, q + 1), dtype=np.int64); H[1:, 1:] = S + np.eye(q, dtype=np.int64); H[1:,0] = -1  # skew type
    return H
def paley2(q):
    qr = {(x * x) % q for x in range(1, q)}
    chi = lambda x: 0 if x % q == 0 else (1 if x % q in qr else -1)
    C = np.zeros((q + 1, q + 1), dtype=np.int64); C[0, 1:] = 1; C[1:, 0] = 1
    C[1:, 1:] = np.array([[chi(i - j) for j in range(q)] for i in range(q)])
    I = np.eye(q + 1, dtype=np.int64)
    return np.block([[C + I, C - I], [C - I, -C - I]])
def design(H, r, c):
    H = H.copy(); m = H.shape[0]
    assert (H @ H.T == m * np.eye(m, dtype=np.int64)).all()
    H = H * H[r][None, :]; H = H * H[:, c][:, None]
    core = np.delete(np.delete(H, r, 0), c, 1)
    A = (core == 1).astype(np.int64)
    if A[0].sum() != m // 2 - 1: A = 1 - A
    v = m - 1; k = m // 2 - 1; lam = m // 4 - 1
    assert (A @ A.T == (k - lam) * np.eye(v, dtype=np.int64) + lam).all()
    return A
def gmat(A):
    v = A.shape[0]; k = int(A[0].sum()); lam = int((A[0] * A[1]).sum())
    g = np.zeros((v + 1, v + 1), dtype=np.int64); g[:v, :v] = A; g[:v, v] = lam; g[v, :v] = 1; g[v, v] = k
    return g
def classdiff(g1, g2, p):
    k = g1.shape[0] // 2
    r1 = rankp(g1.T, p); r2 = rankp(g2.T, p)   # column spaces: rows of g^T
    assert r1 == k and r2 == k, (r1, r2)
    return (2 * k - rankp(np.vstack([g1.T, g2.T]), p) ) # dim of intersection
if __name__ == '__main__':
    random.seed(0); np.random.seed(0)
    H1 = paley1(59); H2 = paley2(29)
    D = {"P1(0,0)": design(H1, 0, 0), "P2(0,0)": design(H2, 0, 0), "P2(0,31)": design(H2, 0, 31), "P2(5,40)": design(H2, 5, 40), "P2(33,2)": design(H2, 33, 2)}
    D["P1^T"] = D["P1(0,0)"].T.copy(); D["P2(0,0)^T"] = D["P2(0,0)"].T.copy()
    names = list(D); G = {k: gmat(D[k]) for k in names}
    ref = G["P1(0,0)"]
    for nm in names:
        out = []
        for t in range(6):
            pr = np.random.permutation(59); sg = 0
            # parity of permutation
            seen = [False] * 59; cyc = 0
            for i in range(59):
                if not seen[i]:
                    cyc += 1; j = i
                    while not seen[j]: seen[j] = True; j = pr[j]
            sg = (59 - cyc) % 2
            A2 = D[nm][pr]            # relabel points
            A2 = A2[:, np.random.permutation(59)]
            g2 = gmat(A2)
            d3 = classdiff(ref, g2, 3); d5 = classdiff(ref, g2, 5)
            out.append(((30 - d3) % 2, (30 - d5) % 2, sg, ((30 - d3) + (30 - d5)) % 2))
        print(nm, out)
