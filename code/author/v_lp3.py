# Three special 3-subnets {1,2,3},{1,2,4},{1,3,4} of a 4-net of order 20 (p=5), independent case (iii).
# A word w in T has components psi_1..psi_4 (sum 0 at every point), pairwise independent over the 400 points.
# Distributions h_i on Z_5 (sum 20).  Necessary: q>=0 on F_5^3 with the six pair marginals h_i(u)h_j(v).
# k=1: h_i = 5 g_i (i=2,3,4), g_i sum 4, not concentrated.  k=2: h_i = 2+5(delta_u+delta_v) (i=2,3,4).
# h_1 is forced by h_1*h_2 = refl(h_3*h_4) (deconvolution).
import itertools, sys
import numpy as np
from scipy.optimize import linprog
p = 5
def comps(total, parts):
    if parts == 1:
        yield (total,); return
    for a in range(total + 1):
        for r in comps(total - a, parts - 1):
            yield (a,) + r
def conv(f, g):
    r = [0] * p
    for i in range(p):
        for j in range(p):
            r[(i + j) % p] += f[i] * g[j]
    return r
def refl(f):
    return [f[(-i) % p] for i in range(p)]
def deconv(h2, h3, h4):
    F2, F3, F4 = np.fft.fft(h2), np.fft.fft(h3), np.fft.fft(h4)
    if np.min(np.abs(F2)) < 1e-9:
        return None
    # h1*h2 = refl(h3*h4): F1*F2 = conj(F3*F4)
    F1 = np.conj(F3 * F4) / F2
    h1 = np.fft.ifft(F1)
    if np.max(np.abs(h1.imag)) > 1e-7: return None
    r = np.round(h1.real)
    if np.max(np.abs(h1.real - r)) > 1e-7 or r.min() < 0: return None
    return tuple(int(x) for x in r)
def lp(h):
    idx = {c: i for i, c in enumerate(itertools.product(range(p), repeat=3))}
    A = []; b = []
    def val(c, i):
        return c[i] if i < 3 else (-(c[0] + c[1] + c[2])) % p
    for i in range(4):
        for j in range(i + 1, 4):
            for u in range(p):
                for v in range(p):
                    row = np.zeros(125)
                    for c, k in idx.items():
                        if val(c, i) == u and val(c, j) == v:
                            row[k] = 1
                    A.append(row); b.append(h[i][u] * h[j][v])
    res = linprog(np.zeros(125), A_eq=np.array(A), b_eq=np.array(b), bounds=(0, None), method="highs")
    return res.status == 0
def run(cands, label):
    seen = 0; ok = []
    for h2 in cands:
        for h3 in cands:
            for h4 in cands:
                h1 = deconv(h2, h3, h4)
                if h1 is None: continue
                if conv(h1, h3) != refl(conv(h2, h4)): continue
                if conv(h1, h4) != refl(conv(h2, h3)): continue
                seen += 1
                if lp((h1, h2, h3, h4)):
                    ok.append((h1, h2, h3, h4))
    print(label, "candidates after convolution filter:", seen, "LP feasible:", len(ok))
    shapes = {}
    for q in ok:
        key = tuple(tuple(sorted(h)) for h in q)
        shapes[key] = shapes.get(key, 0) + 1
    for k, v in sorted(shapes.items()):
        print("  shape", k, "count", v)
    return ok
if __name__ == "__main__":
    k1 = [tuple(5 * x for x in g) for g in comps(4, p) if max(g) < 4]
    ok1 = run(k1, "k=1")
    for q in ok1[:400]:
        pass
    # sum of the 'holes'
    import collections
    k2 = []
    for u in range(p):
        for v in range(u, p):
            h = [2] * p; h[u] += 5; h[v] += 5; k2.append(tuple(h))
    ok2 = run(k2, "k=2")
    with open("lp3_feasible.txt", "w") as f:
        for q in ok1: f.write("k1 " + str(q) + "\n")
        for q in ok2: f.write("k2 " + str(q) + "\n")
