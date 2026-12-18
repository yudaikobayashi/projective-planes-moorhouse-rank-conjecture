# Control: the direct product net (4 classes of AG(2,4) x 4 classes of AG(2,3), order 12): dim N over F_3 and the type of the 4-net.
# Expected: all 3-subnets special (dim 3), dim N_4 = 6, coherent type (the t_i span 2 dimensions mod constants), consistent with Lemma X.
import itertools, numpy as np
P = 3
def rank_mod(M, p=P):
    M = M.copy() % p; r = 0; rows, cols = M.shape
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i, c]), None)
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]; M[r] = (M[r] * pow(int(M[r, c]), p - 2, p)) % p
        for i in range(rows):
            if i != r and M[i, c]: M[i] = (M[i] - M[i, c] * M[r]) % p
        r += 1
    return r
def nullspace_mod(M, p=P):
    M = M.copy() % p; rows, cols = M.shape; r = 0; pivs = []
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i, c]), None)
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]; M[r] = (M[r] * pow(int(M[r, c]), p - 2, p)) % p
        for i in range(rows):
            if i != r and M[i, c]: M[i] = (M[i] - M[i, c] * M[r]) % p
        pivs.append(c); r += 1
    free = [c for c in range(cols) if c not in pivs]; basis = []
    for f in free:
        v = np.zeros(cols, dtype=np.int64); v[f] = 1
        for i, c in enumerate(pivs): v[c] = (-M[i, f]) % p
        basis.append(v)
    return basis
# GF(4) = {0,1,w,w^2} as 0..3, addition = XOR, multiplication table
mul4 = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
pts = [(x4, y4, x3, y3) for x4 in range(4) for y4 in range(4) for x3 in range(3) for y3 in range(3)]
# classes: slope s4 in {inf,0,1,w}, s3 in {inf,0,1,2}; line index = (intercept4, intercept3)
S4 = ['inf', 0, 1, 2]; S3 = ['inf', 0, 1, 2]
def line(cls, pt):
    s4, s3 = S4[cls], S3[cls]; x4, y4, x3, y3 = pt
    i4 = x4 if s4 == 'inf' else (y4 ^ mul4[s4][x4])
    i3 = x3 if s3 == 'inf' else (y3 - s3 * x3) % 3
    return i4 * 3 + i3
n = 12
def incid(K):
    M = np.zeros((n * n, len(K) * n), dtype=np.int64)
    for r, pt in enumerate(pts):
        for k, c in enumerate(K): M[r, k * n + line(c, pt)] = 1
    return M
for K in itertools.combinations(range(4), 3):
    print('3-subnet', K, 'dim N =', 3 * n - rank_mod(incid(K)))
M4 = incid(range(4)); print('4-net dim N =', 4 * n - rank_mod(M4))
# t_i: the nonconstant relation of the 3-net without class i, as a relation of the 4-net; dimension of their span mod constants
ts = []
for i in range(4):
    K = [c for c in range(4) if c != i]
    for v in nullspace_mod(incid(K)):
        vv = np.zeros(4 * n, dtype=np.int64)
        for k, c in enumerate(K): vv[c * n:(c + 1) * n] = v[k * n:(k + 1) * n]
        if any(len(set(vv[c * n:(c + 1) * n])) > 1 for c in K): ts.append(vv); break
consts = []
for c in range(4):
    v = np.zeros(4 * n, dtype=np.int64); v[c * n:(c + 1) * n] = 1; consts.append(v)
print('dim span(t_1..t_4) mod constants =', rank_mod(np.array(ts + consts)) - rank_mod(np.array(consts)), '(2 means coherent type)')
