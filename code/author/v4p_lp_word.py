# LP for a word w = (psi1..psi4) of T: psi_i pairwise independent over the n^2 points, sum 0, distributions h_i.
# Necessary: q >= 0 on F_p^3 with the six pair marginals h_i(u) h_j(v).
# usage: python v4p_lp_word.py 3        -> all 12^4 quadruples h_i = 3 g_i, g_i of sum 4 not concentrated (order 12, k = 1)
#        python v4p_lp_word.py 7        -> order 28: (a) k = 1 with class-1 distribution 1 + 7 g1 (sum g1 = 3) [difference sets]
#                                      (b) k = 2: cross / parallel pair, all translates, class 1 of the same shape
#        python v4p_lp_word.py 7 star   -> order 28, k = 1, all four h_i = 7 g_i (structure (*)), with prefilters
import sys, itertools
import numpy as np
from scipy.optimize import linprog
p = int(sys.argv[1]); mode = sys.argv[2] if len(sys.argv) > 2 else ""
def comps(total, parts):
    if parts == 1:
        yield (total,); return
    for a in range(total + 1):
        for r in comps(total - a, parts - 1): yield (a,) + r
cells = list(itertools.product(range(p), repeat=3))
def val(c, i): return c[i] if i < 3 else (-(c[0] + c[1] + c[2])) % p
rows = []
for i in range(4):
    for j in range(i + 1, 4):
        for u in range(p):
            for v in range(p):
                row = np.zeros(len(cells))
                for k, c in enumerate(cells):
                    if val(c, i) == u and val(c, j) == v: row[k] = 1
                rows.append(((i, j, u, v), row))
A = np.array([r for _, r in rows])
def lp(h):
    b = np.array([h[i][u] * h[j][v] for (i, j, u, v), _ in rows], dtype=float)
    res = linprog(np.zeros(len(cells)), A_eq=A, b_eq=b, bounds=(0, None), method="highs")
    return res.status == 0
def conv(f, gg): return tuple(sum(f[i] * gg[(s - i) % p] for i in range(p)) for s in range(p))
def refl(f): return tuple(f[(-i) % p] for i in range(p))
def convok(h):
    return (conv(h[0], h[1]) == refl(conv(h[2], h[3])) and conv(h[0], h[2]) == refl(conv(h[1], h[3]))
            and conv(h[0], h[3]) == refl(conv(h[1], h[2])))
def auto(f): return tuple(sum(f[i] * f[(i + d) % p] for i in range(p)) for d in range(p))
if p == 3:
    G = [g for g in comps(4, 3) if max(g) < 4]
    ok = []; n = 0
    for q in itertools.product(G, repeat=4):
        n += 1
        h = [tuple(3 * x for x in g) for g in q]
        if lp(h): ok.append(q)
    print("p=3: quadruples", n, "LP feasible", len(ok))
    print(" shapes:", sorted({tuple(tuple(sorted(g)) for g in q) for q in ok}))
    print(" positions of the value 2 sum to 0 in all:", all(sum(g.index(2) for g in q) % 3 == 0 for q in ok))
elif p == 7 and mode == "":
    # (a) k = 1, m' = 3: g2,g3,g4 with autocorrelation (4,2,2,2,2,2,2), g1 with (3,1,1,1,1,1,1)
    G4 = [g for g in comps(4, 7) if auto(g) == (4, 2, 2, 2, 2, 2, 2)]
    G3 = [g for g in comps(3, 7) if auto(g) == (3, 1, 1, 1, 1, 1, 1)]
    print("p=7 k=1 m'=3: (7,4,2) sets", len(G4), "(7,3,1) sets", len(G3))
    n = 0; nf = 0; ok = 0
    for g1 in G3:
        h1 = tuple(1 + 7 * x for x in g1)
        for q in itertools.product(G4, repeat=3):
            n += 1
            h = [h1] + [tuple(7 * x for x in g) for g in q]
            if not convok(h): continue
            nf += 1
            if lp(h): ok += 1
    print("  quadruples", n, "pass the convolution identities", nf, "LP feasible", ok)
    # (b) k = 2: h = 2 + 7(delta_u + delta_v), all four classes, |u-v| common up to sign (u = v: cross)
    for D in range(0, 4):
        S = [tuple(2 + 7 * ((y == u) + (y == (u + D) % 7)) for y in range(7)) for u in range(7)]
        n = 0; nf = 0; ok = 0
        for q in itertools.product(S, repeat=4):
            n += 1
            if not convok(q): continue
            nf += 1
            if lp(q): ok += 1
        print("p=7 k=2 spacing", D, ": quadruples", n, "pass convolution", nf, "LP feasible", ok)
elif p == 7 and mode == "star":
    G = [g for g in comps(4, 7) if max(g) < 4]
    byauto = {}
    for g in G: byauto.setdefault(auto(g), []).append(g)
    # normalisation: g1 up to the affine group x -> a x + b (scaling all psi_i by a; translating psi1 by b, psi4 by -b)
    def orbit_rep(g):
        best = None
        for a in range(1, 7):
            for b in range(7):
                gg = tuple(g[((y - b) * pow(a, 5, 7)) % 7] for y in range(7))
                if best is None or gg > best: best = gg
        return best
    reps = sorted({orbit_rep(g) for g in G})
    n = 0; nf = 0; ok = 0
    for g1 in reps:
        cls = byauto[auto(g1)]
        for q in itertools.product(cls, repeat=3):
            n += 1
            h = [tuple(7 * x for x in g) for g in (g1,) + q]
            if not convok(h): continue
            nf += 1
            if lp(h): ok += 1
    print("p=7 (*): multisets", len(G), "orbits", len(reps), "homometric quadruples", n, "pass convolution", nf, "LP feasible", ok)
