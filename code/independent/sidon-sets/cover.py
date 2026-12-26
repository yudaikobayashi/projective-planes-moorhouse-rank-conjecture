# Lemma C (covering) test: random Sidon p-sets in F_p^3 not in a plane; follow the proof's construction,
# then verify: product of the affine forms vanishes on A\{a0}, not at a0, degree <= (p-3)/2.
import random, itertools, sys
def rank_aff(pts, p):
    # affine dimension
    if not pts: return -1
    rows = [[(x-y) % p for x, y in zip(q, pts[0])] for q in pts[1:]]
    r = 0
    for c in range(3):
        k = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if k is None: continue
        rows[r], rows[k] = rows[k], rows[r]
        inv = pow(rows[r][c], p-2, p); rows[r] = [x*inv % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]; rows[i] = [(x-f*y) % p for x, y in zip(rows[i], rows[r])]
        r += 1
    return r
def form_through(pts, a0, p):
    # affine form l(x)=u.x+c vanishing on pts, nonzero at a0 (brute force over u, small p)
    for u in itertools.product(range(p), repeat=3):
        if not any(u): continue
        c = (-sum(x*y for x, y in zip(u, pts[0]))) % p
        if all((sum(x*y for x, y in zip(u, q)) + c) % p == 0 for q in pts) and (sum(x*y for x, y in zip(u, a0)) + c) % p:
            return u + (c,)
    return None
def rand_sidon(p, rng):
    while True:
        A = []; D = set()
        tries = 0
        while len(A) < p and tries < 5000:
            tries += 1
            x = tuple(rng.randrange(p) for _ in range(3))
            if x in A: continue
            new = set(); ok = True
            for a in A:
                for dd in (tuple((s-t) % p for s, t in zip(x, a)), tuple((t-s) % p for s, t in zip(x, a))):
                    if dd in D or dd in new: ok = False
                    new.add(dd)
            if ok: A.append(x); D |= new
        if len(A) == p and rank_aff(A, p) == 3: return A
def cover(A, p):
    for quad in itertools.combinations(A, 4):
        if rank_aff(list(quad), p) == 3: break
    a0, b1, b2, b3 = quad
    R = [x for x in A if x not in quad]
    T2 = next((t for t in itertools.combinations(R, 3) if rank_aff(list(t)+[a0], p) > rank_aff(list(t), p)), None)
    forms = []
    if T2 is not None:
        forms.append(form_through([b1, b2, b3], a0, p)); forms.append(form_through(list(T2), a0, p))
        rest = [x for x in R if x not in T2]
        def cls(x):
            v = [(s-t) % p for s, t in zip(x, a0)]
            k = next(i for i in range(3) if v[i]); inv = pow(v[k], p-2, p)
            return tuple(s*inv % p for s in v)
        rest.sort(key=cls); h = len(rest)//2
        assert len(rest) % 2 == 0
        for i in range(h):
            x, y = rest[i], rest[i+h]; assert cls(x) != cls(y)
            forms.append(form_through([x, y], a0, p))
        case = 'i'
    else:
        b = next(q for q in (b1, b2, b3) if rank_aff(R+[a0, q], p) == 3)
        assert rank_aff(R+[a0], p) == 2
        forms.append(form_through(R+[a0], b, p))
        for q in (b1, b2, b3):
            if q != b: forms.append(form_through([q], b, p))
        a0 = b; case = 'ii'
    assert all(f is not None for f in forms)
    ev = lambda f, x: (f[0]*x[0]+f[1]*x[1]+f[2]*x[2]+f[3]) % p
    def P(x):
        r = 1
        for f in forms: r = r*ev(f, x) % p
        return r
    assert P(a0) != 0 and all(P(x) == 0 for x in A if x != a0)
    assert len(forms) <= (p-3)//2
    return case, len(forms)
rng = random.Random(1)
for p, n in ((13, 300), (19, 60), (31, 10)):
    from collections import Counter
    c = Counter(cover(rand_sidon(p, rng), p) for _ in range(n))
    print(p, "(p-3)/2 =", (p-3)//2, dict(c))
