# p = 5, four rows a_1..a_4 : X -> Z_5 (|X| = 20), all differences a_i - a_l balanced (each value 4 times).
# Is there a polynomial relation sum_i phi_i(z - a_i(x)) = 0 of degree exactly 3 (leading coefficients c, all nonzero, sum 0)?
# Normal form: phi_i(t) = c_i t^3 + e_i t + const (the t^2-term is removed by translating row i; total constant kappa).
# Columns x -> point (a_1..a_4) in F_5^4 mod (1,1,1,1).  LP: mu >= 0 on the orbits where the relation holds for all z,
# with all difference-marginals equal to 4.
import itertools, numpy as np, sys
from scipy.optimize import linprog
p = 5
deg = int(sys.argv[1]) if len(sys.argv) > 1 else 3
orbs = [(0,) + t for t in itertools.product(range(p), repeat=3)]
pairs = [(i, l) for i in range(4) for l in range(i)]
Aeq_full = np.zeros((len(pairs) * p, len(orbs)))
for j, x in enumerate(orbs):
    for q, (i, l) in enumerate(pairs):
        Aeq_full[q * p + (x[i] - x[l]) % p, j] = 1
beq = np.full(len(pairs) * p, 4.0)
cs = set()
for c in itertools.product(range(1, p), repeat=4):
    if sum(c) % p: continue
    best = min(tuple(sorted((lam * ci) % p for ci in c)) for lam in range(1, p))
    cs.add(best)
print('leading coefficient classes', sorted(cs))
feas = 0; tot = 0; examples = []
for c in sorted(cs):
    for e in itertools.product(range(p), repeat=4):
        if deg == 2 and any(e): continue
        for kappa in range(p):
            ok = []
            for j, x in enumerate(orbs):
                good = True
                for z in range(p):
                    v = 0
                    for i in range(4):
                        t = (z - x[i]) % p
                        v += c[i] * pow(t, deg, p) + e[i] * t
                    if (v - kappa) % p: good = False; break
                if good: ok.append(j)
            tot += 1
            if not ok: continue
            A = Aeq_full[:, ok]
            if (A.sum(axis=1) == 0).any(): continue
            res = linprog(np.zeros(len(ok)), A_eq=A, b_eq=beq, bounds=(0, None), method='highs')
            if res.status == 0:
                feas += 1
                if len(examples) < 5: examples.append((c, e, kappa, len(ok), [(orbs[ok[j]], round(v, 3)) for j, v in enumerate(res.x) if v > 1e-9]))
print('degree', deg, 'cases', tot, 'LP feasible', feas)
for ex in examples: print(ex)
