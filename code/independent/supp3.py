# Enumeration of the support patterns of notes/lemma_x.md, Prop. 3.2, written differently from supp_check.py.
# Relation space W = F_p^3; t_i is the relation of the 3-net without class i; component space on X_i = W/<t_i>.
# Directions: w ~ w' (class i) <=> w' - c w in <t_i> (c != 0). Component 0 <=> w in <t_i> (S = n != 0).
# Degenerate directions = images of t_j (j != i) (balanced, S = 0). Enumerate all nonempty sets S_i of non-degenerate directions,
# and check that for every w the number of classes with S != 0 is 0, 1 or 4 (Lemma 3.1).
import itertools, sys
def run(p, typ):
    W = [w for w in itertools.product(range(p), repeat=3) if any(w)]
    add = lambda u, v: tuple((x + y) % p for x, y in zip(u, v))
    mul = lambda c, u: tuple((c * x) % p for x in u)
    e1, e2, e3 = (1,0,0), (0,1,0), (0,0,1)
    if typ == 'I':
        t = [e1, e2, e3, mul(p-1, add(add(e1, e2), e3))]       # relation t1+t2+t3+t4=0 (all coefficients != 0)
    else:
        t = [e1, e2, mul(p-1, add(e1, e2)), e3]                # II_4: t1+t2+t3=0, t4 independent
    span = [set(mul(c, t[i]) for c in range(p)) for i in range(4)]
    def dirkey(i, w):
        if w in span[i] : return None
        # representative: the smallest element of {c w + s t_i}
        return min(add(mul(c, w), mul(s, t[i])) for c in range(1, p) for s in range(p))
    dirs = [sorted(set(dirkey(i, w) for w in W if dirkey(i, w) is not None)) for i in range(4)]
    deg = [set(dirkey(i, t[j]) for j in range(4) if j != i) for i in range(4)]
    free = [[d for d in dirs[i] if d not in deg[i]] for i in range(4)]
    subs = [[set(c) for r in range(1, len(f)+1) for c in itertools.combinations(f, r)] for f in free]
    sols = []
    for S in itertools.product(*subs):
        ok = True
        for w in W:
            cnt = sum(1 for i in range(4) if (dirkey(i, w) is None) or (dirkey(i, w) in S[i]))
            if cnt in (2, 3): ok = False; break
        if ok: sols.append(S)
    print(p, typ, 'dirs', [len(d) for d in dirs], 'free', [len(f) for f in free],
          'combos', len(list(itertools.product(*subs))) if p < 7 else '-', 'solutions', len(sols),
          'sizes', sorted(set(tuple(len(s) for s in S) for S in sols)), flush=True)
    # for each pattern: is there exactly one w* (up to scalars) lying in the support for all four classes?
    for S in sols:
        ws = [w for w in W if all((dirkey(i, w) is not None) and dirkey(i, w) in S[i] for i in range(4))]
        lines = set(min(mul(c, w) for c in range(1, p)) for w in ws)
        if len(lines) != 1: print('  w* not unique', S, lines)
for p in (3, 5):
    for typ in ('I', 'II'):
        run(p, typ)
