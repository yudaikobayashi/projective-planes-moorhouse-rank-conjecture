# Independent checks for the case analysis of Theorem V (order 20, p = 5).
# 1. support sets: nonempty A2, A3, A4 in F_5^* with "two of [s in A2, t in A3, t/s in A4] imply the third"
#    are cosets of one subgroup H (|H| = 1, 2, 4).
# 2. k = 2: h = 2 + 5(delta_u + delta_v) on classes 2,3,4; h1 searched over ALL distributions with sum 20
#    (no deconvolution); integer feasibility of q with the six pair marginals by CP-SAT.
# 3. k = 2 shapes: c_+ in {1,3} impossible (homometry of F_+ and F_-).
import itertools, cmath, math
from ortools.sat.python import cp_model
p = 5
inv = {s: pow(s, p - 2, p) for s in range(1, p)}
subs = [set(c) for r in range(1, p) for c in itertools.combinations(range(1, p), r)]
good = []
for A2 in subs:
    for A3 in subs:
        for A4 in subs:
            ok = True
            for s in range(1, p):
                for t in range(1, p):
                    c = [s in A2, t in A3, (t * inv[s]) % p in A4]
                    if sum(c) == 2: ok = False
            if ok: good.append((A2, A3, A4))
print("support triples:", len(good), "sizes:", sorted({(len(a), len(b), len(c)) for a, b, c in good}))
def is_coset(A):
    H = {(x * inv[y]) % p for x in A for y in A}
    return len(H) == len(A)
print("all cosets of a subgroup:", all(is_coset(a) and is_coset(b) and is_coset(c) for a, b, c in good))
# 3. homometry
def ft2(F, al):
    return abs(sum(F[x] * cmath.exp(2j * math.pi * al * x / p) for x in range(p))) ** 2
def comps(total, parts):
    if parts == 1:
        yield (total,); return
    for a in range(total + 1):
        for r in comps(total - a, parts - 1): yield (a,) + r
bad = 0
for Fp in comps(3, p):
    for Fm in comps(1, p):
        if all(abs(ft2(Fp, al) - ft2(Fm, al)) < 1e-9 for al in (1, 2)): bad += 1
print("homometric pairs with totals (3,1):", bad)
pairs22 = set()
for Fp in comps(2, p):
    for Fm in comps(2, p):
        if all(abs(ft2(Fp, al) - ft2(Fm, al)) < 1e-9 for al in (1, 2)):
            pairs22.add((tuple(sorted(Fp)), tuple(sorted(Fm))))
print("homometric pairs with totals (2,2), shapes:", pairs22)
# 2. integer feasibility for k = 2
def conv(f, g):
    r = [0] * p
    for i in range(p):
        for j in range(p): r[(i + j) % p] += f[i] * g[j]
    return r
def refl(f): return [f[(-i) % p] for i in range(p)]
k2 = []
for u in range(p):
    for v in range(u, p):
        h = [2] * p; h[u] += 5; h[v] += 5; k2.append(tuple(h))
allh = list(comps(20, p))
byconv = {}
def feasible(h):
    m = cp_model.CpModel()
    q = {c: m.NewIntVar(0, 400, "") for c in itertools.product(range(p), repeat=3)}
    def val(c, i): return c[i] if i < 3 else (-(c[0] + c[1] + c[2])) % p
    for i in range(4):
        for j in range(i + 1, 4):
            for u in range(p):
                for v in range(p):
                    m.Add(sum(q[c] for c in q if val(c, i) == u and val(c, j) == v) == h[i][u] * h[j][v])
    s = cp_model.CpSolver(); s.parameters.num_workers = 2
    return s.Solve(m) in (cp_model.OPTIMAL, cp_model.FEASIBLE)
cand = 0; feas = 0
for h2 in k2:
    for h3 in k2:
        for h4 in k2:
            target = refl(conv(h3, h4))
            for h1 in allh:
                if conv(h1, h2) != target: continue
                if conv(h1, h3) != refl(conv(h2, h4)): continue
                if conv(h1, h4) != refl(conv(h2, h3)): continue
                cand += 1
                if feasible((h1, h2, h3, h4)): feas += 1
print("k=2: quadruples passing the three convolution identities:", cand, "integer-feasible:", feas)
