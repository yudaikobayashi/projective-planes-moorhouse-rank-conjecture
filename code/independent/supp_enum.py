# Independent enumeration of supports (S_1..S_4), notes/theorem_u.md, Prop. 6.2.
# Rules: (F1) S_i avoids the 3 coordinate points of P^2; (F2) S_i meets every line of P^2;
# (R) for every delta in P^3(F_p): #{i : delta^(i)=0 or [delta^(i)] in S_i} in {0,1,4}.
# Usage: python supp_enum.py p
import sys, itertools, json
from ortools.sat.python import cp_model

p = int(sys.argv[1])

def norm(v):
    for a in v:
        if a % p:
            inv = pow(a, p - 2, p)
            return tuple((x * inv) % p for x in v)
    return None

def proj_points(d):
    pts = set()
    for v in itertools.product(range(p), repeat=d):
        n = norm(v)
        if n is not None:
            pts.add(n)
    return sorted(pts)

P2 = proj_points(3)
P3 = proj_points(4)
idx2 = {u: k for k, u in enumerate(P2)}
coord_pts = [u for u in P2 if sum(1 for a in u if a) == 1]
# lines of P^2 = points of dual; line l contains u iff l.u = 0
lines = [[u for u in P2 if sum(a * b for a, b in zip(l, u)) % p == 0] for l in P2]

m = cp_model.CpModel()
x = [[m.NewBoolVar(f"x{i}_{k}") for k in range(len(P2))] for i in range(4)]
for i in range(4):
    for u in coord_pts:
        m.Add(x[i][idx2[u]] == 0)
    for L in lines:
        m.AddBoolOr([x[i][idx2[u]] for u in L])
for d in P3:
    lits = []
    const = 0
    for i in range(4):
        di = tuple(d[j] for j in range(4) if j != i)
        n = norm(di)
        if n is None:
            const += 1
        else:
            lits.append(x[i][idx2[n]])
    b = m.NewBoolVar("")
    s = sum(lits) + const
    m.Add(s >= 4 * b)
    m.Add(s <= 1 + 3 * b)

class CB(cp_model.CpSolverSolutionCallback):
    def __init__(self):
        super().__init__(); self.sols = []
    def on_solution_callback(self):
        self.sols.append(tuple(frozenset(P2[k] for k in range(len(P2)) if self.Value(x[i][k])) for i in range(4)))

sv = cp_model.CpSolver()
sv.parameters.enumerate_all_solutions = True
sv.parameters.num_workers = 1
cb = CB()
st = sv.Solve(m, cb)
sols = cb.sols
print("status", sv.StatusName(st), "raw solutions", len(sols), flush=True)

# torus action: c in (F_p^*)^4, coordinate j of class i scaled by c_j
units = list(range(1, p))
def act_torus(sol, c):
    out = []
    for i in range(4):
        js = [j for j in range(4) if j != i]
        out.append(frozenset(norm(tuple(u[k] * c[js[k]] % p for k in range(3))) for u in sol[i]))
    return tuple(out)

def act_perm(sol, sg):
    # class i -> sg[i]; coordinate j -> sg[j]
    new = [None] * 4
    for i in range(4):
        js = [j for j in range(4) if j != i]
        ti = sg[i]
        tjs = [j for j in range(4) if j != ti]
        pts = set()
        for u in sol[i]:
            v = [0, 0, 0]
            for k, j in enumerate(js):
                v[tjs.index(sg[j])] = u[k]
            pts.add(norm(tuple(v)))
        new[ti] = frozenset(pts)
    return tuple(new)

def key(sol):
    return tuple(tuple(sorted(s)) for s in sol)

solset = set(key(s) for s in sols)
torus = [(1,) + c for c in itertools.product(units, repeat=3)]
seen = set(); orbits = []
for s in sols:
    k = key(s)
    if k in seen: continue
    orb = set(key(act_torus(s, c)) for c in torus)
    assert orb <= solset
    seen |= orb
    orbits.append((s, len(orb)))
print("torus orbits", len(orbits), "sizes", [o[1] for o in orbits])

def is_line(S):
    if len(S) != p + 1: return False
    return any(set(L) == set(S) for L in lines)

def kvals(sol):
    # for coordinate plane delta_l = 0, count projective delta in T
    res = []
    for l in range(4):
        cnt = 0
        for d in P3:
            if d[l]: continue
            ok = True
            for i in range(4):
                di = tuple(d[j] for j in range(4) if j != i)
                n = norm(di)
                if n is None or n not in sol[i]:
                    ok = False; break
            if ok: cnt += 1
        res.append(cnt)
    return res

for s, sz in orbits:
    print("orbit size", sz, "|S_i|", [len(S) for S in s], "lines", [is_line(S) for S in s], "|T cap {d_l=0}|", kvals(s))

# orbits under torus x S_4
perms = list(itertools.permutations(range(4)))
seen2 = set(); full = 0
for s in sols:
    k = key(s)
    if k in seen2: continue
    full += 1
    for sg in perms:
        t = act_perm(s, sg)
        assert key(t) in solset
        for c in torus:
            seen2.add(key(act_torus(t, c)))
print("orbits under torus x S4:", full)
json.dump([[sorted(S) for S in s] for s, _ in orbits], open(f"supp_orbits_{p}.json", "w"))
