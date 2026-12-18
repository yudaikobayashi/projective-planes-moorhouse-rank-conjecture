# Independent encoding of notes/lemma_x.md, Prop. 3.4-3.5, straight from the definition of a net.
# Point P = (a1,c1,a2,c2), c in V (V = F_p^*: order 20; V = F_p: the order-25 control).
# Unknown: F(P) in V. Label of the class-3 line: (a3, F), a3 = -a1-a2. Label of the class-4 line: (a4, G),
# a4 = -(k1 a1 + k2 a2 + l1 c1 + l2 c2), and G = -c1-c2-F must lie in V.
# Net condition: for all 6 pairs of classes (i,j), each pair of labels occurs at most once (hence exactly once, by counting).
# Usage: python net_sat.py main | ctrl25 | ctrldrop
import sys, itertools, json, time
from ortools.sat.python import cp_model

p = 5
def build(k1, k2, l1, l2, full=False, drop=()):
    V = list(range(p)) if full else list(range(1, p))
    m = cp_model.CpModel()
    items = []  # (var, labels)
    pts = list(itertools.product(range(p), V, range(p), V))
    for P in pts:
        a1, c1, a2, c2 = P
        vs = []
        for f in V:
            g = (-c1 - c2 - f) % p
            if g not in V:
                continue
            a3 = (-a1 - a2) % p
            a4 = (-(k1*a1 + k2*a2 + l1*c1 + l2*c2)) % p
            v = m.NewBoolVar('')
            vs.append(v)
            items.append((v, ((a1, c1), (a2, c2), (a3, f), (a4, g)), P, f))
        m.AddExactlyOne(vs)
    for (i, j) in itertools.combinations(range(4), 2):
        if (i, j) in drop:
            continue
        grp = {}
        for v, lab, P, f in items:
            grp.setdefault((lab[i], lab[j]), []).append(v)
        for key, vs in grp.items():
            m.AddAtMostOne(vs)
    return m, items

def solve(m, items, tl=600):
    s = cp_model.CpSolver()
    s.parameters.num_workers = 2
    s.parameters.max_time_in_seconds = tl
    r = s.Solve(m)
    sol = None
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        sol = {}
        for v, lab, P, f in items:
            if s.Value(v):
                sol[P] = lab
    return s.StatusName(r), s.WallTime(), sol

def verify_net(sol, n):
    # independent check: for all 6 pairs the labels give a bijection
    labs = list(sol.values())
    assert len(labs) == n*n
    for i, j in itertools.combinations(range(4), 2):
        s = set((L[i], L[j]) for L in labs)
        if len(s) != n*n:
            return False
        if len(set(L[i] for L in labs)) != n:
            return False
    return True

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'main':
        out = []
        for k1, k2, l1, l2 in itertools.product(range(1, p), repeat=4):
            m, items = build(k1, k2, l1, l2)
            st, wt, sol = solve(m, items)
            ok = verify_net(sol, 20) if sol else None
            print(k1, k2, l1, l2, st, round(wt, 3), ok, flush=True)
            out.append((k1, k2, l1, l2, st))
        from collections import Counter
        print('summary k1!=k2:', Counter(o[4] for o in out if o[0] != o[1]))
        print('summary k1==k2:', Counter(o[4] for o in out if o[0] == o[1]))
    elif mode == 'ctrl25':
        for par in [(1, 2, 1, 1), (1, 2, 1, 3), (2, 3, 4, 1), (1, 1, 1, 1)]:
            m, items = build(*par, full=True)
            st, wt, sol = solve(m, items)
            print('order25', par, st, round(wt, 3), 'net ok' if sol and verify_net(sol, 25) else '-', flush=True)
    elif mode == 'ctrldrop':
        for par in [(1, 2, 1, 1), (1, 2, 1, 3), (2, 3, 4, 1)]:
            for drop in [((2, 3),), ((0, 3), (1, 3)), ((0, 2),)]:
                m, items = build(*par, drop=drop)
                st, wt, sol = solve(m, items, tl=300)
                print('order20 drop', par, drop, st, round(wt, 3), flush=True)
