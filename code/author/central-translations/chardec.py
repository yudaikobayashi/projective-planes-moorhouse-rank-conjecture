# Character decomposition for G = Z_p x Z_2^2 (element index = 4a + 2b + c).
# For a set of rows (maps G -> G) and a character chi of E = Z_2^2:
#   Lambda_chi = { (phi_i : Z_p -> F_p)_i : sum_i chi(e_i(x)) phi_i(z - a_i(x)) = 0 for all x in G, z in Z_p }.
# profile = (v_0, ..., v_{p-1}),  v_s = dim(Lambda ∩ {deg <= s}) - dim(Lambda ∩ {deg <= s-1})   (degree as polynomial in z)
import numpy as np
from lib import rank_mod
CH = [(0, 0), (0, 1), (1, 0), (1, 1)]
_polyc = {}
def degmat(p, s):
    """matrix whose kernel = functions Z_p -> F_p of degree <= s : the (s+1)-th finite difference"""
    if (p, s) in _polyc: return _polyc[(p, s)]
    D = np.zeros((p, p), dtype=np.int64)
    for z in range(p): D[z, z] = -1; D[z, (z + 1) % p] = 1
    M = np.eye(p, dtype=np.int64)
    for _ in range(s + 1): M = (D @ M) % p
    _polyc[(p, s)] = M
    return M
def sysmat(p, rows, chi):
    n = 4 * p; r = len(rows)
    A = np.zeros((n * p, r * p), dtype=np.int64)
    for i, srow in enumerate(rows):
        for x in range(n):
            g = srow[x]; a = g // 4; b = (g >> 1) & 1; c = g & 1
            sg = -1 if (chi[0] * b + chi[1] * c) % 2 else 1
            for z in range(p):
                A[x * p + z, i * p + (z - a) % p] = sg
    return A % p
def profile(p, rows, chi):
    r = len(rows)
    if r == 0: return (0,) * p
    A = sysmat(p, rows, chi)
    dims = []
    for s in range(p):
        if s == p - 1:
            B = A
        else:
            Dm = degmat(p, s)
            blk = np.zeros((r * p, r * p), dtype=np.int64)
            for i in range(r): blk[i * p:(i + 1) * p, i * p:(i + 1) * p] = Dm
            B = np.vstack([A, blk])
        dims.append(r * p - rank_mod(B, p))
    return tuple(dims[s] - (dims[s - 1] if s else 0) for s in range(p))
def dims(p, rows):
    """(dim N_K, dim N_{K u inf}, profiles) for the rows K"""
    prof = [profile(p, rows, chi) for chi in CH]
    tot = sum(sum(q) for q in prof)
    r = len(rows)
    # with inf: nontrivial characters unchanged; trivial: r + (relations of degree <= p-2)
    winf = sum(sum(q) for q in prof[1:]) + r + sum(prof[0][:p - 1])
    return tot, winf, prof
