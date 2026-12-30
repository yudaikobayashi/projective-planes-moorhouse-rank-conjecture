# p = 3, k = 4, order n = 3m: all value distributions (h_1..h_4) of a single 4-class F_3-relation
# that are compatible with pairwise independence + sum zero (joint distribution mu on {psi in F_3^4: sum = 0}).
# For p = 3, k = 4 every character of the hyperplane has a representative of weight <= 2, so mu is determined by the h_i.
import itertools, sys, cmath, collections
m = int(sys.argv[1]) if len(sys.argv) > 1 else 4
n = 3 * m
w = cmath.exp(2j * cmath.pi / 3)
comps = [(a, b, n - a - b) for a in range(n + 1) for b in range(n + 1 - a)]
def S(h, c): return sum(h[v] * w ** (c * v) for v in range(3))
H = [ps for ps in itertools.product(range(3), repeat=4) if sum(ps) % 3 == 0]
classes = []
seen = set()
for xi in itertools.product(range(3), repeat=4):
    if xi in seen: continue
    reps = [tuple((x + c) % 3 for x in xi) for c in range(3)]
    seen.update(reps)
    reps.sort(key=lambda r: sum(1 for x in r if x))
    classes.append(reps)
def mu_of(hs):
    hat = []
    for reps in classes:
        vals = []
        for r in reps:
            sup = [i for i in range(4) if r[i]]
            if len(sup) == 0: vals.append(n * n)
            elif len(sup) == 1: vals.append(n * S(hs[sup[0]], r[sup[0]]))
            elif len(sup) == 2: vals.append(S(hs[sup[0]], r[sup[0]]) * S(hs[sup[1]], r[sup[1]]))
        if max(abs(v - vals[0]) for v in vals) > 1e-6: return None   # (R) fails
        hat.append((reps[0], vals[0]))
    mu = {}
    for ps in H:
        t = sum(v * w ** (-sum(a * b for a, b in zip(r, ps))) for r, v in hat) / 27
        if abs(t.imag) > 1e-6: return None
        x = t.real
        if x < -1e-6 or abs(x - round(x)) > 1e-6: return None
        mu[ps] = round(x)
    return mu
# canonical form: translate each h cyclically (adding constants), global negation, permuting classes
def canon(hs):
    best = None
    for neg in (0, 1):
        hh = []
        for h in hs:
            if neg: h = (h[0], h[2], h[1])
            hh.append(min((h[s], h[(s + 1) % 3], h[(s + 2) % 3]) for s in range(3)))
        # note: translation of one component must be compensated; distributions only, so allowed up to total shift 0 (we ignore this subtlety: constants can be moved between classes)
        t = tuple(sorted(hh))
        if best is None or t < best: best = t
    return best
byabs = collections.defaultdict(list)
for h in comps:
    if max(h) == n: continue
    byabs[round(abs(S(h, 1)) ** 2)].append(h)
found = collections.Counter()
bal = (m, m, m)
# case: exactly one unbalanced component
for h in comps:
    if max(h) == n or h == bal: continue
    hs = (bal, bal, bal, h)
    if mu_of(hs) is not None: found[canon(hs)] += 1
# case: four unbalanced with equal |S|
for r2, L in byabs.items():
    if r2 == 0: continue
    for hs in itertools.product(L, repeat=4):
        if mu_of(hs) is not None: found[canon(hs)] += 1
print("order", n, ": feasible distribution types (canonical, each h up to cyclic shift, global negation, class order):")
for t, c in sorted(found.items()): print("  ", t, " count", c)
