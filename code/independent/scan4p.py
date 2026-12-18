# Independent re-check of (*) for m=4 (order 4p), notes/order_4p.md, Sec. 5.3. Does not use mscan.py.
# Usage: python scan4p.py B|noB|full p1 p2 ...  (B: with the Lemma B prefilter; noB: without; full: no normalisation at all)
# g_1 is normalised under AGL(1,p); g_2, g_3, g_4 run over the whole homometric class (no normalisation).
# (*) relaxation: g_1..g_4 multisets of size m on F_p (not concentrated), and q>=0 on
# (c1,c2,c3,c4), sum c = 0 mod p, with every pairwise marginal = g_i(c_i) g_j(c_j) (scaled).
import sys, itertools, math
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

M = 4
def multisets(p, m):
    for c in itertools.combinations_with_replacement(range(p), m):
        if c[0] != c[-1]: yield c
def vec(ms, p):
    v = [0]*p
    for x in ms: v[x] += 1
    return tuple(v)
def autocorr(g, p):
    return tuple(sum(g[x]*g[(x+d) % p] for x in range(p)) for d in range(p))
def maxB(g, p):  # max_{t!=0} |g^(zeta^t)|^2 via autocorrelation
    A = autocorr(g, p)
    return max(sum(A[d]*math.cos(2*math.pi*t*d/p) for d in range(p)) for t in range(1, p))
def canon_agl(ms, p):
    best = None
    for a in range(1, p):
        for b in range(p):
            c = tuple(sorted((a*x+b) % p for x in ms))
            if best is None or c < best: best = c
    return best
def conv(g, h, p):
    r = [0]*p
    for x in range(p):
        if g[x]:
            for y in range(p):
                if h[y]: r[(x+y) % p] += g[x]*h[y]
    return tuple(r)
def refl(g, p): return tuple(g[(-x) % p] for x in range(p))

def lp_and_cert(G, p):
    """Feasibility of q. Returns (True,None) or (False, exact Farkas certificate verified)."""
    S = [[c for c in range(p) if G[i][c]] for i in range(4)]
    vars_ = []
    for c1 in S[0]:
        for c2 in S[1]:
            for c3 in S[2]:
                c4 = (-c1-c2-c3) % p
                if G[3][c4]: vars_.append((c1, c2, c3, c4))
    rows, rhs = [], []
    for i, j in itertools.combinations(range(4), 2):
        for a in S[i]:
            for b in S[j]:
                rows.append([1 if (v[i] == a and v[j] == b) else 0 for v in vars_])
                rhs.append(G[i][a]*G[j][b])   # q normalised to total m^2
    if not vars_:
        return False, "no variables (marginal (1,2) needs mass)"
    A = np.array(rows, float); b = np.array(rhs, float)
    r = linprog(np.zeros(len(vars_)), A_eq=A, b_eq=b, bounds=(0, None), method="highs")
    if r.status == 0:
        return True, None
    # Farkas: y with A^T y >= 0, b^T y = -1
    r2 = linprog(np.zeros(len(rows)), A_ub=-A.T, b_ub=np.zeros(len(vars_)), A_eq=b[None, :], b_eq=[-1.0],
                 bounds=(-1, 1), method="highs-ds")
    if r2.status != 0:
        return False, "LP infeasible but certificate LP failed (UNVERIFIED)"
    cands = []
    for lim in (12, 100, 1000, 10**4, 10**5):
        cands.append([Fraction(v).limit_denominator(lim) for v in r2.x])
    for den in (1, 2, 3, 4, 6, 8, 12, 16, 24, 48, 96, 240, 720, 5040, 10**6):
        cands.append([Fraction(round(v*den), den) for v in r2.x])
    for den, y in enumerate(cands):
        ok = all(sum(rows[k][j]*y[k] for k in range(len(rows))) >= 0 for j in range(len(vars_)))
        bt = sum(rhs[k]*y[k] for k in range(len(rows)))
        if ok and bt < 0:
            return False, "exact certificate den=%d b.y=%s" % (den, bt)
    return False, "LP infeasible, rounding failed (UNVERIFIED)"

def scan(p, useB=True, normalise=True, verbose=False):
    allms = list(multisets(p, M))
    gv = {ms: vec(ms, p) for ms in allms}
    ac = {ms: autocorr(gv[ms], p) for ms in allms}
    bnd = M*M/3
    if useB:
        good = [ms for ms in allms if maxB(gv[ms], p) <= bnd]
        # margin record
    else:
        good = allms
    classes = {}
    for ms in good: classes.setdefault(ac[ms], []).append(ms)
    if normalise:
        reps = sorted({canon_agl(ms, p) for ms in good})
    else:
        reps = good
    nfeas, nquad, uncert, feas_list = 0, 0, [], []
    for r1 in reps:
        cls = classes[ac[r1]]
        g1 = gv[r1]
        c12 = {ms: conv(g1, gv[ms], p) for ms in cls}
        rc34 = {}
        for m3 in cls:
            for m4 in cls:
                rc34.setdefault(refl(conv(gv[m3], gv[m4], p), p), []).append((m3, m4))
        for m2 in cls:
            for (m3, m4) in rc34.get(c12[m2], []):
                # other two "sum" conditions: psi1+psi3 = -(psi2+psi4), psi1+psi4 = -(psi2+psi3)
                if conv(g1, gv[m3], p) != refl(conv(gv[m2], gv[m4], p), p): continue
                if conv(g1, gv[m4], p) != refl(conv(gv[m2], gv[m3], p), p): continue
                nquad += 1
                f, cert = lp_and_cert((g1, gv[m2], gv[m3], gv[m4]), p)
                if f:
                    nfeas += 1; feas_list.append((r1, m2, m3, m4))
                elif "UNVERIFIED" in cert:
                    uncert.append(((r1, m2, m3, m4), cert))
    return dict(p=p, nms=len(allms), nB=len(good), reps=len(reps), quads=nquad, feas=nfeas,
                uncert=len(uncert), feas_list=feas_list[:5], uncert_list=uncert[:3])

if __name__ == "__main__":
    mode = sys.argv[1]
    for p in map(int, sys.argv[2:]):
        if mode == "B": res = scan(p, True, True)
        elif mode == "noB": res = scan(p, False, True)
        elif mode == "full": res = scan(p, False, False)
        print(mode, res, flush=True)
