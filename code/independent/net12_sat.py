# The model of net12.py without CP-SAT: clauses written by hand (ExactlyOne = one clause + pairwise negations), solved with CaDiCaL (PySAT).
# Also runs the order-9 control and checks found assignments are 4-nets.
import itertools, sys
from pysat.solvers import Cadical153
sys.argv = ['x']; exec(open('net12.py', encoding='utf-8').read().split("if __name__")[0])
def run(k1, k2, l1, l2, u4=0, mult2=True):
    L1 = labels(mult2, 0); L3 = set(labels(mult2, 0)); L4 = set(labels(mult2, u4))
    cls, items, nv = [], [], 0
    for (a1, c1, e1) in L1:
        for (a2, c2, e2) in L1:
            vs = []
            a3 = (-(a1 + a2)) % p; a4 = (-(k1*a1 + l1*c1 + k2*a2 + l2*c2)) % p
            for F in range(p):
                G = (-(c1 + c2 + F)) % p
                for e3 in (0, 1):
                    for e4 in (0, 1):
                        if (a3, F, e3) in L3 and (a4, G, e4) in L4:
                            nv += 1; vs.append(nv); items.append((nv, ((a1,c1,e1),(a2,c2,e2),(a3,F,e3),(a4,G,e4))))
            cls.append(vs); cls += [[-x, -y] for x, y in itertools.combinations(vs, 2)]
    for i, j in itertools.combinations(range(4), 2):
        grp = {}
        for v, lab in items: grp.setdefault((lab[i], lab[j]), []).append(v)
        for vs in grp.values(): cls += [[-x, -y] for x, y in itertools.combinations(vs, 2)]
    with Cadical153(bootstrap_with=cls) as s:
        r = s.solve()
        sol = None
        if r:
            M = set(x for x in s.get_model() if x > 0); sol = [lab for v, lab in items if v in M]
        return r, sol
from collections import Counter
c = Counter()
for k in itertools.product((1, 2), repeat=4):
    r, sol = run(*k); c[('n12', r)] += 1
    r9, sol9 = run(*k, mult2=False); c[('n9', r9, bool(sol9) and is_net(sol9, 9))] += 1
    print(k, 'n12', 'SAT' if r else 'UNSAT', '| n9', 'SAT' if r9 else 'UNSAT', flush=True)
print(dict(c))
