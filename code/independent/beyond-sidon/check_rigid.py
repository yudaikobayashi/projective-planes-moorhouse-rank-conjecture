"""Independent check of Theorem R (rigid type) and its corollaries.

usage: python check_rigid.py [part ...]     parts: local p5 p7 norm9 relaxed quad   (default: all)

A is an n-point subset of an abelian group G = Z_m1 x ... x Z_mk of odd order,
Z0 = {(a,b,c,e) in A^4 : a+b = c+e}.  An "array" is a set of n^2 rows of Z0 in which every pair of
coordinates is a bijection onto A^2; a "relaxed array" asks this for all pairs except (3,4).
"""
import sys, itertools, random
from collections import Counter

def gadd(u, v, mod): return tuple((x + y) % m for x, y, m in zip(u, v, mod))
def gsub(u, v, mod): return tuple((x - y) % m for x, y, m in zip(u, v, mod))
def gneg(u, mod): return tuple((-x) % m for x, m in zip(u, mod))

def delta(A, mod):
    return Counter(gsub(x, y, mod) for x in A for y in A if x != y)

def profile(A, mod):
    return Counter(delta(A, mod).values())

def zrows(A, mod, eps=(1, 1, -1, -1), c=None):
    """rows (indices) of Z_{eps,c}"""
    n = len(A)
    if c is None: c = tuple(0 for _ in mod)
    sg = lambda e, v: v if e == 1 else gneg(v, mod)
    idx = {}
    for k in range(n):
        for l in range(n):
            idx.setdefault(gadd(sg(eps[2], A[k]), sg(eps[3], A[l]), mod), []).append((k, l))
    rows = []
    for i in range(n):
        for j in range(n):
            v = gsub(c, gadd(sg(eps[0], A[i]), sg(eps[1], A[j]), mod), mod)
            for (k, l) in idx.get(v, ()):
                rows.append((i, j, k, l))
    return rows

ALL6 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
FIVE = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]

def exact_covers(rows, n, pairs=ALL6, limit=1, node_limit=None):
    """all (up to limit) subsets of rows covering every (pair, value) exactly once. Algorithm X."""
    X = {}
    Y = {}
    for r in rows:
        cols = [(s, t, r[s], r[t]) for (s, t) in pairs]
        Y[r] = cols
        for c in cols:
            X.setdefault(c, set()).add(r)
    if len(X) < len(pairs) * n * n:
        return []
    out = []
    nodes = [0]
    def select(r):
        removed = []
        for j in Y[r]:
            for i in X[j]:
                for k in Y[i]:
                    if k != j:
                        X[k].discard(i)
            removed.append(X.pop(j))
        return removed
    def deselect(r, removed):
        for j in reversed(Y[r]):
            X[j] = removed.pop()
            for i in X[j]:
                for k in Y[i]:
                    if k != j:
                        X[k].add(i)
    def solve(sol):
        if len(out) >= limit: return
        nodes[0] += 1
        if node_limit and nodes[0] > node_limit:
            raise TimeoutError
        if not X:
            out.append(list(sol)); return
        c = min(X, key=lambda c: len(X[c]))
        for r in list(X[c]):
            sol.append(r)
            rem = select(r)
            solve(sol)
            deselect(r, rem)
            sol.pop()
            if len(out) >= limit: return
    solve([])
    return out

def is_line(A, mod):
    D = delta(A, mod)
    return len(A) == mod[0] and len(set(mod)) == 1 and max(D.values()) == len(A)

def check_conclusions(A, mod, N, relaxed=False):
    """(i) first part, rows of type I / II, (ii), (iii), (iv) on a concrete (relaxed) array N (index rows)."""
    n = len(A)
    D = delta(A, mod)
    zero = tuple(0 for _ in mod)
    Ns = set(N)
    assert len(Ns) == n * n
    for (s, t) in (FIVE if relaxed else ALL6):
        assert len({(r[s], r[t]) for r in Ns}) == n * n
    for r in Ns:
        assert gadd(A[r[0]], A[r[1]], mod) == gadd(A[r[2]], A[r[3]], mod)
    # n*a = sigma for every a  (sum over the rows through a)
    sig = zero
    for a in A: sig = gadd(sig, a, mod)
    for a in A:
        na = zero
        for _ in range(n): na = gadd(na, a, mod)
        assert na == sig
    t1 = [r for r in Ns if r[0] == r[2]]
    t2 = [r for r in Ns if r[0] == r[3]]
    assert len(t1) == n and all(r[1] == r[3] for r in t1) and len({r[1] for r in t1}) == n
    assert len(t2) == n and all(r[1] == r[2] for r in t2) and len({r[1] for r in t2}) == n
    pi = {r[0]: r[1] for r in t1}
    tau = {r[0]: r[1] for r in t2}
    f = sum(1 for i in range(n) if (i, i, i, i) in Ns)
    assert f == sum(1 for i in range(n) if pi[i] == i) == sum(1 for i in range(n) if tau[i] == i)
    prof = Counter(D.values())
    assert prof[1] == 0, "(ii) fails"
    assert prof[2] <= n - f, "(iii) fails"
    for g, c in D.items():
        if c == 2:
            Dg = [(i, j) for i in range(n) for j in range(n) if gsub(A[i], A[j], mod) == g]
            assert all(tau[i] == j for i, j in Dg) != all(pi[i] == j for i, j in Dg), "(iii) structure fails"
    # (iv): sums with exactly two representations, and the pointwise bound w(x) <= 2
    R = Counter(gadd(x, y, mod) for x in A for y in A)
    for i in range(n):
        if R[gadd(A[i], A[i], mod)] == 1:
            assert (i, i, i, i) in Ns, "(iv) diagonal fails"
        w = 0
        for j in range(n):
            if j == i: continue
            u = R[gadd(A[i], A[j], mod)] == 2
            if u:
                assert (pi[i] == j and pi[j] == i) != (tau[i] == j and tau[j] == i), "(iv) fails"
            if u or D[gsub(A[i], A[j], mod)] == 2:
                assert j in (pi[i], tau[i])
                w += 1
        assert w <= 2 and (w == 0 or pi[i] != i), "pointwise bound fails"
    return prof, f

def w_max(A, mod):
    """max over x of w(x) = #{y != x : Delta(x-y) = 2 or R_A(x+y) = 2}"""
    D = delta(A, mod)
    R = Counter(gadd(x, y, mod) for x in A for y in A)
    return max(sum(1 for y in A if y != x and (D[gsub(x, y, mod)] == 2 or R[gadd(x, y, mod)] == 2)) for x in A)

# ---------------------------------------------------------------- part: local
def part_local():
    """The local statement behind (ii), (iii): let g != 0, D_g the pairs of difference g. Take the rows of Z0
    whose (1,3)-pair or (1,4)-pair lies in D_g. Enumerate ALL subsets S of these rows such that every pair of
    D_g occurs exactly once as (1,3)-pair, as (4,2)-pair, as (1,4)-pair and as (3,2)-pair of a row of S, and
    no (1,2)-pair is repeated. Claim: none if |D_g| = 1; if |D_g| = 2, S contains both rows (x,y,y,x) or both
    rows (x,y,x,y), (x,y) in D_g.  For |D_g| = 3 the claim "S contains a row (x,y,y,x) or (x,y,x,y)" is
    recorded (it is false in general)."""
    random.seed(7)
    st = Counter()
    groups = [((5, 5), 5), ((7, 7), 7), ((7, 7, 7), 7), ((11, 11), 11), ((13, 13), 13), ((13, 13, 13), 13),
              ((9,), 5), ((9,), 6), ((15,), 7), ((3, 3, 3), 9), ((3, 3, 3), 6), ((5, 5), 10), ((9, 3), 9), ((21,), 9)]
    for mod, n in groups:
        G = list(itertools.product(*[range(m) for m in mod]))
        for trial in range(120):
            A = random.sample(G, n)
            if trial % 4 == 0 and len(mod) >= 1:        # plant progressions / parallelograms
                g = random.choice([x for x in G if any(x)])
                b = random.choice(G)
                A = list(dict.fromkeys([A[0], gadd(A[0], g, mod), gadd(A[0], gadd(g, g, mod), mod), b, gadd(b, g, mod)] + A))[:n]
            D = delta(A, mod)
            pos = {a: i for i, a in enumerate(A)}
            for g, cnt in D.items():
                if cnt > 3: continue
                Dg = [(x, gsub(x, g, mod)) for x in A if gsub(x, g, mod) in pos]
                assert len(Dg) == cnt
                Dset = set(Dg)
                cand = set()
                for (a, c) in Dg:                       # (1,3)-pair in D_g  => (4,2)-pair in D_g
                    for (e, b) in Dg: cand.add((a, b, c, e))
                for (a, e) in Dg:                       # (1,4)-pair in D_g  => (3,2)-pair in D_g
                    for (c, b) in Dg: cand.add((a, b, c, e))
                cand = sorted(cand)
                for r in cand:
                    assert gadd(r[0], r[1], mod) == gadd(r[2], r[3], mod)
                good = []
                if cnt <= 2:        # all subsets of the candidate rows
                    subsets = ([cand[i] for i in range(len(cand)) if mask >> i & 1] for mask in range(1 << len(cand)))
                else:               # |D_g| = 3: a valid S is the union of one (1,3)-row and one (1,4)-row per pair
                    def unions():
                        for f13 in itertools.product(Dg, repeat=cnt):
                            for f14 in itertools.product(Dg, repeat=cnt):
                                yield sorted({(a, b, c, e) for (a, c), (e, b) in zip(Dg, f13)} |
                                             {(a, b, c, e) for (a, e), (c, b) in zip(Dg, f14)})
                    subsets = unions()
                for S in subsets:
                    if len({(r[0], r[1]) for r in S}) != len(S): continue
                    ok = True
                    for proj in ((0, 2), (3, 1), (0, 3), (2, 1)):
                        c2 = Counter((r[proj[0]], r[proj[1]]) for r in S if (r[proj[0]], r[proj[1]]) in Dset)
                        if any(c2[q] != 1 for q in Dg): ok = False; break
                    if ok: good.append(S)
                if cnt == 1:
                    assert not good
                    st['|D_g|=1: no local solution'] += 1
                elif cnt == 2:
                    for S in good:
                        tII = all((x, y, y, x) in S for x, y in Dg)
                        tI = all((x, y, x, y) in S for x, y in Dg)
                        assert tI or tII
                    st['|D_g|=2: checked (number of local solutions %d)' % len(good)] += 1
                else:
                    free = any(not any((x, y, y, x) in S or (x, y, x, y) in S for x, y in Dg) for S in good)
                    st['|D_g|=3: a local solution without rows of type I, II exists: %s' % free] += 1
    for k, v in sorted(st.items()): print("  ", k, ":", v)
    # the local statement behind (iv): a != b with R_A(a+b) = 2. Take the rows of Z0 whose (1,2)-pair or
    # (3,4)-pair is (a,b) or (b,a); enumerate all subsets S in which each of these four pairs occurs exactly
    # once (as (1,2)-pair, resp. as (3,4)-pair). Claim: S = {(a,b,a,b), (b,a,b,a)} or {(a,b,b,a), (b,a,a,b)}.
    st = Counter()
    for mod, n in groups:
        G = list(itertools.product(*[range(m) for m in mod]))
        for trial in range(60):
            A = random.sample(G, n)
            R = {}
            for x in A:
                for y in A: R.setdefault(gadd(x, y, mod), []).append((x, y))
            for v, reps in R.items():
                if len(reps) == 1:
                    (x, y), = reps
                    assert x == y
                    st['R=1: the only row through the (1,2)-pair (a,a) is (a,a,a,a)'] += 1
                if len(reps) != 2: continue
                (a, b), (b2, a2) = reps
                assert (a, b) == (a2, b2) and a != b
                cand = sorted({(x, y, z, t) for (x, y) in reps for (z, t) in reps})
                sols = []
                for mask in range(1 << len(cand)):
                    S = [cand[i] for i in range(len(cand)) if mask >> i & 1]
                    if sorted((r[0], r[1]) for r in S) == sorted(reps) and sorted((r[2], r[3]) for r in S) == sorted(reps):
                        sols.append(sorted(S))
                assert sorted(sols) == sorted([sorted([(a, b, a, b), (b, a, b, a)]), sorted([(a, b, b, a), (b, a, a, b)])])
                st['R=2: exactly the two local solutions (type I pair, type II pair)'] += 1
    for k, v in sorted(st.items()): print("  ", k, ":", v)

# ---------------------------------------------------------------- part: p5
def std_sets(p, d):
    """all p-point sets in F_p^d containing 0, e_1, ..., e_d"""
    base = [tuple(0 for _ in range(d))] + [tuple(1 if i == j else 0 for i in range(d)) for j in range(d)]
    rest = [x for x in itertools.product(range(p), repeat=d) if x not in base]
    for extra in itertools.combinations(rest, p - d - 1):
        yield base + list(extra)

def part_p5():
    p = 5
    tot = Counter()
    for d in (2, 3, 4):
        mod = (p,) * d
        for A in std_sets(p, d):
            pr = profile(A, mod)
            tot[d, 'sets'] += 1
            if pr[1] == 0: tot[d, 'n1=0'] += 1
            if pr[1] == 0 and pr[2] <= p: tot[d, 'n1=0 and n2<=p'] += 1
            if w_max(A, mod) <= 2: tot[d, 'w(x)<=2 for all x'] += 1
            # exact search in every Z_{eps,c}
            for eps in ((1, 1, -1, -1), (1, 1, 1, -1), (1, 1, 1, 1)):
                for c in itertools.product(range(p), repeat=d):
                    rows = zrows(A, mod, eps, c)
                    tot[d, 'Z_{eps,c} searched'] += 1
                    if len(rows) >= p * p and exact_covers(rows, p):
                        tot[d, 'ARRAY FOUND'] += 1
            if exact_covers(zrows(A, mod), p, pairs=FIVE):
                tot[d, 'RELAXED ARRAY FOUND'] += 1
    for k, v in sorted(tot.items()): print("  ", k, v)
    assert not any('FOUND' in k[1] for k in tot)
    # positive control: lines carry arrays, and they satisfy the conclusions
    for p in (5, 7):
        A = [(t, 0) for t in range(p)]
        sols = exact_covers(zrows(A, (p, p)), p, limit=200)
        assert sols
        for N in sols: check_conclusions(A, (p, p), N)
        print("   control: line, p=%d: %d arrays listed (limit 200), conclusions hold" % (p, len(sols)))

# ---------------------------------------------------------------- part: p7
def part_p7():
    import numpy as np
    p = 7
    for d in (2, 3, 4, 5, 6):
        base = [tuple(0 for _ in range(d))] + [tuple(1 if i == j else 0 for i in range(d)) for j in range(d)]
        rest = [x for x in itertools.product(range(p), repeat=d) if x not in base]
        k = p - d - 1
        basearr = np.array(base, dtype=np.int16)
        restarr = np.array(rest, dtype=np.int16)
        w = np.array([p ** i for i in range(d)], dtype=np.int64)
        iu = np.array([(i, j) for i in range(p) for j in range(p) if i != j])
        n_sets = n1zero = both = 0
        survivors = []
        it = itertools.combinations(range(len(rest)), k)
        while True:
            chunk = list(itertools.islice(it, 200000))
            if not chunk: break
            idx = np.array(chunk, dtype=np.int64).reshape(len(chunk), k)
            pts = np.concatenate([np.broadcast_to(basearr, (len(chunk), d + 1, d)), restarr[idx]], axis=1)
            diff = (pts[:, iu[:, 0], :] - pts[:, iu[:, 1], :]) % p
            code = np.sort((diff * w).sum(axis=2), axis=1)
            eqn = code[:, 1:] == code[:, :-1]
            left = np.concatenate([np.zeros((len(chunk), 1), bool), eqn], axis=1)
            right = np.concatenate([eqn, np.zeros((len(chunk), 1), bool)], axis=1)
            uniq = ~left & ~right
            ok = ~uniq.any(axis=1)
            n_sets += len(chunk); n1zero += int(ok.sum())
            for row in np.nonzero(ok)[0]:
                A = [tuple(int(v) for v in q) for q in pts[row]]
                pr = profile(A, (p,) * d)
                assert pr[1] == 0
                if pr[2] <= p:
                    both += 1
                survivors.append(A)
        print("   p=7 d=%d: %d sets, %d with n1=0, %d with n1=0 and n2<=7" % (d, n_sets, n1zero, both), flush=True)
        assert both == 0
        if d == 2:
            prs = Counter(tuple(sorted(profile(A, (p, p)).items())) for A in survivors)
            print("      profiles {k: n_k} of the sets with n1=0:", dict(prs))
            print("      max_x w(x) for these sets:", dict(Counter(w_max(A, (p, p)) for A in survivors)))
            for A in survivors:
                assert not exact_covers(zrows(A, (p, p)), p, pairs=FIVE)
            print("      none of them carries a relaxed array in Z0 (exact search)")

# ---------------------------------------------------------------- part: norm9
def part_norm9():
    # F_9 = F_3[i], i^2 = -1; elements (x0, x1) = x0 + x1 i
    F9 = [(a, b) for a in range(3) for b in range(3)]
    mul = lambda x, y: ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)
    add = lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)
    def pw(x, e):
        r = (1, 0)
        for _ in range(e): r = mul(r, x)
        return r
    norm = lambda x: pw(x, 4)
    assert all(norm(x)[1] == 0 for x in F9)
    one = (1, 0)
    om = lambda x: add(one, ((-x[0]) % 3, (-x[1]) % 3))       # 1 - x
    mod = (3, 3, 3)
    A = [(x[0], x[1], norm(x)[0]) for x in F9]
    pos = {a: i for i, a in enumerate(A)}
    lift = lambda x: pos[(x[0], x[1], norm(x)[0])]
    pr = profile(A, mod)
    print("   A = graph of the norm, profile {k: n_k} =", dict(pr))
    assert dict(pr) == {3: 24}
    # not a coset
    assert not all(gadd(gsub(a, A[0], mod), gsub(b, A[0], mod), mod) in {gsub(c, A[0], mod) for c in A} for a in A for b in A)
    good = []
    for lam in F9:
        for mu in F9:
            c1 = add(norm(lam), norm(om(lam))) == one and add(norm(mu), norm(om(mu))) == one
            c2 = add(mul(lam, pw(mu, 3)), mul(om(lam), pw(om(mu), 3))) == (0, 0)
            nz = all(v != (0, 0) for v in (lam, mu, om(lam), om(mu), add(lam, ((-mu[0]) % 3, (-mu[1]) % 3))))
            if c1 and c2 and nz:
                N = [(lift(a), lift(b), lift(add(mul(lam, a), mul(mu, b))), lift(add(mul(om(lam), a), mul(om(mu), b))))
                     for a in F9 for b in F9]
                prof, f = check_conclusions(A, mod, N)
                good.append((lam, mu, f))
    print("   unitary pairs (lambda, mu, f):", good)
    assert ((2, 1), (2, 2)) in [(l, m) for l, m, f in good]
    # all arrays in Z0
    sols = exact_covers(zrows(A, mod), 9, limit=100000)
    for N in sols: check_conclusions(A, mod, N)
    print("   number of arrays in Z0:", len(sols), "; values of f:", dict(Counter(check_conclusions(A, mod, N)[1] for N in sols)))
    # Theorem R(0) on this set: A + c != A for c != 0 and A != c - A, so the other Z_{eps,c} carry no array
    cnt = Counter()
    for eps in ((1, 1, -1, -1), (1, 1, 1, -1), (1, 1, 1, 1)):
        for c in itertools.product(range(3), repeat=3):
            has = bool(exact_covers(zrows(A, mod, eps, c), 9))
            sym_shift = set(gadd(a, c, mod) for a in A) == set(A)
            sym_cent = set(gsub(c, a, mod) for a in A) == set(A)           # A = c - A
            sym_half = set(gsub(gneg(c, mod), a, mod) for a in A) == set(A)  # A = c/2 - A (c/2 = -c in Z_3)
            pred = {(1, 1, -1, -1): sym_shift, (1, 1, 1, -1): sym_cent, (1, 1, 1, 1): sym_half}[eps]
            assert (not has) or pred
            cnt[eps, has] += 1
    print("   Z_{eps,c} with / without array:", dict(cnt))

# ---------------------------------------------------------------- part: relaxed
def part_relaxed():
    """Exhaustive / random search for (relaxed) arrays in Z0 for small sets in groups of exponent 3, 5, 9,
    to obtain instances with n2 > 0 on which (ii), (iii) can be tested."""
    random.seed(11)
    res = Counter()
    examples = {}
    def trial(A, mod, tag, limit=2000):
        n = len(A)
        pr = profile(A, mod)
        rows = zrows(A, mod)
        try:
            sols = exact_covers(rows, n, pairs=FIVE, limit=limit, node_limit=300000)
        except TimeoutError:
            res[tag, 'search cut off'] += 1
            return
        key = 'n1=0' if pr[1] == 0 else 'n1>0'
        key += ', n2=0' if pr[2] == 0 else ', n2>0'
        res[tag, key, 'sets'] += 1
        if sols:
            res[tag, key, 'sets with a relaxed array'] += 1
            full = 0
            for N in sols:
                check_conclusions(A, mod, N, relaxed=True)
                if len({(r[2], r[3]) for r in N}) == n * n:
                    full += 1
            if full: res[tag, key, 'sets with an array'] += 1
            if pr[2] > 0:
                examples.setdefault(tag, (A, dict(pr), len(sols), full))
    # n = 6, all 6-point sets of Z_3^2 and Z_3^3 that contain 0, e_i (affine representatives)
    for d in (2, 3):
        mod = (3,) * d
        base = [tuple(0 for _ in range(d))] + [tuple(1 if i == j else 0 for i in range(d)) for j in range(d)]
        rest = [x for x in itertools.product(range(3), repeat=d) if x not in base]
        for extra in itertools.combinations(rest, 6 - d - 1):
            trial(base + list(extra), mod, 'n=6 in Z_3^%d (all)' % d)
    # n = 6, 9 in other groups, random
    for mod, n, cnt in (((3, 3, 3, 3), 6, 3000), ((3, 3, 3), 9, 3000), ((3, 3, 3, 3), 9, 1500), ((9, 3), 9, 1500),
                        ((9,), 9, 1), ((3, 3), 9, 1), ((9, 9), 9, 1000), ((5, 5), 10, 300), ((3, 3, 3), 12, 300)):
        G = list(itertools.product(*[range(m) for m in mod]))
        for _ in range(cnt):
            A = random.sample(G, n)
            if profile(A, mod)[1] > 0 and random.random() < 0.9:
                res['%s n=%d (random)' % (mod, n), 'skipped (n1>0, a 10%% sample of these is searched)'] += 1
                continue
            trial(A, mod, '%s n=%d (random)' % (mod, n), limit=200)
    for k, v in sorted(res.items(), key=str): print("  ", k, v)
    for tag, ex in examples.items():
        print("   example with n2>0 and a relaxed array:", tag, ex)
    if not examples:
        print("   no instance with n2 > 0 found")

# ---------------------------------------------------------------- part: quad
def part_quad():
    """Remark R.2: A = (I x {0}) u (J x {1}), I = squares and 0, J = non-squares."""
    for p in [q for q in range(5, 200) if all(q % r for r in range(2, int(q ** 0.5) + 1))]:
        sq = {x * x % p for x in range(p)}
        A = [(x, 0) for x in sq] + [(x, 1) for x in range(p) if x not in sq]
        assert len(A) == p
        pr = profile(A, (p, p))
        s = (sum(a[0] for a in A) % p, sum(a[1] for a in A) % p)
        q2 = (sum(a[0] * a[0] for a in A) % p, sum(a[0] * a[1] for a in A) % p, sum(a[1] * a[1] for a in A) % p)
        mn = min(delta(A, (p, p)).values())
        if p < 45 or p > 190:
            print("   p=%d: n1=%d n2=%d min positive Delta=%d sum=%s second moments=%s" % (p, pr[1], pr[2], mn, s, q2))
        assert s != (0, 0)
        if p >= 17:
            assert pr[1] == 0 and pr[2] == 0 and mn >= (p - 5) // 4

parts = dict(local=part_local, p5=part_p5, p7=part_p7, norm9=part_norm9, relaxed=part_relaxed, quad=part_quad)
for name in (sys.argv[1:] or list(parts)):
    print("==", name, flush=True)
    parts[name]()
    print("== %s: passed" % name, flush=True)
