# n = 12 (p = 3, m = 4), g_i = J + x^{u_i}, encoded straight from the definition of a net (notes/lemma_x.md, Sec. 3.6).
# Line labels of class i: (a, c, e) with a, c in F_3; e in {0,1} only when c = u_i (multiplicity 2), otherwise e = 0. 12 lines per class.
# Point = (label of class 1, label of class 2) (144 points). Unknowns per point: F = psi_3, e3, e4.
# Class 3: (a3, F, e3), a3 = -(a1 + a2) (relation t4). Class 4: (a4, G, e4), a4 = -(k1 a1 + l1 c1 + k2 a2 + l2 c2) (relation t3), G = -(c1 + c2 + F) (relation w*).
# Condition: for all 6 pairs of classes each pair of labels occurs at most once (hence a bijection, as there are 144 points).
# u = (0,0,0,u4) (no loss of generality by shifting psi_1, psi_2, psi_3; the LP gives sum u = 0, so u4 = 0 suffices, u4 = 1, 2 are extra).
# The order-9 control (m = 3, g = J) uses the same functions.
# Usage: python net12.py main | ctrl9 | ctrldrop
import sys, itertools
from ortools.sat.python import cp_model
p = 3
def labels(mult2, u):
    return [(a, c, e) for a in range(p) for c in range(p) for e in ((0, 1) if (mult2 and c == u) else (0,))]
def build(k1, k2, l1, l2, u4=0, mult2=True, drop=()):
    L1, L2 = labels(mult2, 0), labels(mult2, 0)
    L3, L4 = set(labels(mult2, 0)), set(labels(mult2, u4))
    md = cp_model.CpModel(); items = []
    for (a1, c1, e1) in L1:
        for (a2, c2, e2) in L2:
            vs = []
            a3 = (-(a1 + a2)) % p
            a4 = (-(k1 * a1 + l1 * c1 + k2 * a2 + l2 * c2)) % p
            for F in range(p):
                G = (-(c1 + c2 + F)) % p
                for e3 in (0, 1):
                    for e4 in (0, 1):
                        lab3, lab4 = (a3, F, e3), (a4, G, e4)
                        if lab3 in L3 and lab4 in L4:
                            v = md.NewBoolVar(''); vs.append(v)
                            items.append((v, ((a1, c1, e1), (a2, c2, e2), lab3, lab4)))
            md.AddExactlyOne(vs)
    for (i, j) in itertools.combinations(range(4), 2):
        if (i, j) in drop: continue
        grp = {}
        for v, lab in items: grp.setdefault((lab[i], lab[j]), []).append(v)
        for vs in grp.values():
            if len(vs) > 1: md.AddAtMostOne(vs)
    return md, items
def solve(md, items, tl=300):
    s = cp_model.CpSolver(); s.parameters.num_workers = 2; s.parameters.max_time_in_seconds = tl
    r = s.Solve(md)
    sol = [lab for v, lab in items if s.Value(v)] if r in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
    return s.StatusName(r), round(s.WallTime(), 3), sol
def is_net(sol, n):
    if len(sol) != n * n: return False
    for i, j in itertools.combinations(range(4), 2):
        if len(set((L[i], L[j]) for L in sol)) != n * n or len(set(L[i] for L in sol)) != n: return False
    return True
if __name__ == '__main__':
    mode = sys.argv[1]
    from collections import Counter
    if mode == 'main':
        cnt = Counter()
        for u4 in range(p):
            for k1, k2, l1, l2 in itertools.product((1, 2), repeat=4):
                st, wt, sol = solve(*build(k1, k2, l1, l2, u4))
                print('n=12 u4', u4, (k1, k2, l1, l2), st, wt, ('net ok' if sol and is_net(sol, 12) else ''), flush=True)
                cnt[(u4, st)] += 1
        print('summary', dict(cnt))
    elif mode == 'ctrl9':
        cnt = Counter()
        for k1, k2, l1, l2 in itertools.product((1, 2), repeat=4):
            st, wt, sol = solve(*build(k1, k2, l1, l2, 0, mult2=False))
            ok = sol is not None and is_net(sol, 9)
            print('order 9 g=J', (k1, k2, l1, l2), st, wt, 'net ok' if ok else '', flush=True)
            cnt[(st, ok)] += 1
        print('summary', dict(cnt))
    elif mode == 'ctrldrop':
        for par in [(1, 1, 1, 2), (1, 2, 1, 1), (2, 2, 1, 2)]:
            for drop in [((2, 3),), ((0, 3), (1, 3)), ((0, 2),), ((1, 2),)]:
                st, wt, sol = solve(*build(*par, 0, drop=drop))
                print('n=12 drop', par, drop, st, wt, flush=True)
