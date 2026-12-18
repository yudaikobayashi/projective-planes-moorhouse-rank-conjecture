# Independent check of the classification in theorem_u_4p.md Prop. 8.3 (k = 2), WITHOUT the flatness assumption.
# N : F_p^2 -> Z>=0, sum 4p. Pushforward along functional x1 + s*x2 is uniform (=4 each value)
# for every s not in H and for the functional x2. (Fourier support of N = origin + k lines (1,s), s in H.)
# Post-filters (necessary conditions from (R)): pushforward h_s (s in H) has hat != 0 at all c != 0,
# |hat h_s(c)|^2 same for all s in H, and R(c) = R(c*h) for h in H.
# usage: python plane2d.py p k [maxsol]
import sys, itertools, cmath
from ortools.sat.python import cp_model

p = int(sys.argv[1]); k = int(sys.argv[2]); maxsol = int(sys.argv[3]) if len(sys.argv) > 3 else 10**7
g = next(x for x in range(2, p) if all(pow(x, (p-1)//q, p) != 1 for q in range(2, p) if (p-1) % q == 0 and all(q % r for r in range(2, q))))
H = sorted({pow(g, (p-1)//k*i, p) for i in range(k)})
m = 4
M = cp_model.CpModel()
N = {(a, b): M.NewIntVar(0, m*p, f"n{a}_{b}") for a in range(p) for b in range(p)}
M.Add(sum(N.values()) == m*p)
for s in range(p):
    if s in H: continue
    for y in range(p):
        M.Add(sum(N[a, b] for a in range(p) for b in range(p) if (a + s*b) % p == y) == m)
for y in range(p):
    M.Add(sum(N[a, y] for a in range(p)) == m)
# symmetry break: translations. require N(0,0) >= 1 is not a full break; we canonicalize afterwards.
M.Add(N[0, 0] >= 1)

z = cmath.exp(2j*cmath.pi/p)
def hat(h, c): return sum(h[y]*z**(c*y % p) for y in range(p))

sols = []
class CB(cp_model.CpSolverSolutionCallback):
    def __init__(s_): super().__init__()
    def on_solution_callback(s_):
        sols.append(tuple(s_.Value(N[a, b]) for a in range(p) for b in range(p)))
        if len(sols) >= maxsol: s_.StopSearch()
S = cp_model.CpSolver()
S.parameters.enumerate_all_solutions = True
S.parameters.num_workers = 1
st = S.Solve(M, CB())
print("p", p, "k", k, "H", H, "status", S.StatusName(st), "raw sols (N(0,0)>=1)", len(sols), flush=True)

def canon(v):
    best = None
    for u1 in range(p):
        for u2 in range(p):
            w = tuple(v[((a+u1) % p)*p + (b+u2) % p] for a in range(p) for b in range(p))
            if best is None or w > best: best = w
    return best

shapes = {}
for v in sols:
    hs = {}
    for s in H:
        h = [0]*p
        for a in range(p):
            for b in range(p):
                h[(a + s*b) % p] += v[a*p + b]
        hs[s] = h
    ok = True
    R = {}
    for c in range(1, p):
        vals = [abs(hat(hs[s], c))**2 for s in H]
        if min(vals) < 1e-6 or max(vals) - min(vals) > 1e-6: ok = False; break
        R[c] = vals[0]
    if ok:
        for c in range(1, p):
            for hh in H:
                if abs(R[c] - R[c*hh % p]) > 1e-6: ok = False
    if not ok: continue
    cv = canon(v)
    if cv not in shapes:
        desc = {s: tuple(hs[s]) for s in H}
        shapes[cv] = desc
print("shapes mod translation passing filters:", len(shapes))
for cv, desc in shapes.items():
    resid = {s: sorted(set(x % p for x in h)) for s, h in desc.items()}
    flat = len({round(abs(hat(list(desc[H[0]]), c))**2, 6) for c in range(1, p)}) == 1
    print(" support size", sum(1 for x in cv if x), "values", sorted(set(cv)), "flat", flat)
    for s, h in desc.items(): print("   s", s, "h_s", h, "residues", resid[s])
