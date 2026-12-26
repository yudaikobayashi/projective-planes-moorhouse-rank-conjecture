"""Independent check of the counting identities (Theorem Z), Theorem B and Proposition B2.

usage: python check_counting.py [net files ...]

Instances (zero-sum orthogonal arrays with maps a_i : X_i -> F_p^d):
  * stored 4-nets (optional arguments; see load_net), embedded by their full relation space;
  * the arrays (m+s, m+w s, m+w^2 s, m) on (A, A, A, -3A), A the parabola, p = 7, 13, 19;
  * Desarguesian 4-nets x, y, x+y, x+ty embedded by their full relation space (not homometric);
  * all 1-dimensional projections u.a_i of the above (non-injective maps).
Everything is computed by brute force from the definitions.
"""
import sys, json, itertools, random
from collections import Counter

def nullspace_mod(rows, ncols, p):
    rows = [r[:] for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        k = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [(v * inv) % p for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for i, pc in enumerate(piv):
            v[pc] = (-rows[i][fc]) % p
        basis.append(v)
    return basis

def embed(N, p):
    """maps a_i : {0..p-1} -> F_p^d from a basis of the relations modulo constants."""
    eqs = []
    for row in N:
        e = [0] * (4 * p)
        for i, x in enumerate(row):
            e[i * p + x] = 1
        eqs.append(e)
    for i in range(3):          # kill the constant tuples: f_1(0) = f_2(0) = f_3(0) = 0
        e = [0] * (4 * p)
        e[i * p] = 1
        eqs.append(e)
    B = nullspace_mod(eqs, 4 * p, p)
    d = len(B)
    a = [[tuple(B[k][i * p + x] for k in range(d)) for x in range(p)] for i in range(4)]
    return d, a

def load_net(path):
    """a k-net as p^2 rows of line indices: a JSON list of rows, a JSON object with key 'points' or 'pts',
    or a text file with two Latin squares (symbols 0-9, a-z)."""
    txt = open(path).read()
    if path.lower().endswith('.json'):
        x = json.loads(txt)
        if isinstance(x, dict): x = x.get('points') or x.get('pts')
        return [tuple(r) for r in x]
    lines = [line.strip() for line in txt.splitlines() if line.strip()]
    p = len(lines[0])
    sq = []
    for line in lines:                      # squares first; anything after them is a comment
        if len(line) != p or not line.isalnum(): break
        sq.append([int(ch, 36) for ch in line])
    m = len(sq) // p
    assert len(sq) == m * p
    return [(r, c) + tuple(sq[k * p + r][c] for k in range(m)) for r in range(p) for c in range(p)]

def cyclic_subnets(N, p):
    """number of 3-subnets with a nonzero relation (= cyclic 3-subnets, [M10, Theorem 3.3])"""
    s = 0
    for omit in range(4):
        cls = [i for i in range(4) if i != omit]
        eqs = []
        for row in N:
            e = [0] * (3 * p)
            for k, i in enumerate(cls): e[k * p + row[i]] = 1
            eqs.append(e)
        for k in range(2):
            e = [0] * (3 * p); e[k * p] = 1; eqs.append(e)
        if nullspace_mod(eqs, 3 * p, p): s += 1
    return s

def add(u, v, p): return tuple((x + y) % p for x, y in zip(u, v))
def sub(u, v, p): return tuple((x - y) % p for x, y in zip(u, v))
def neg(u, p): return tuple((-x) % p for x in u)

def check(name, N, a, p, stats):
    d = len(a[0][0])
    X = range(p)
    zero = (0,) * d
    Nset = set(map(tuple, N))
    assert len(Nset) == p * p
    for i, j in itertools.combinations(range(4), 2):
        assert len({(r[i], r[j]) for r in Nset}) == p * p, "not an orthogonal array"
    for r in Nset:
        s = zero
        for i in range(4):
            s = add(s, a[i][r[i]], p)
        assert s == zero, "not zero-sum"
    # brute-force Z
    idx34 = {}
    for z in X:
        for w in X:
            idx34.setdefault(add(a[2][z], a[3][w], p), []).append((z, w))
    Z = set()
    for x in X:
        for y in X:
            v = neg(add(a[0][x], a[1][y], p), p)
            for (z, w) in idx34.get(v, ()):
                Z.add((x, y, z, w))
    assert Nset <= Z
    Delta = [Counter(sub(a[i][x], a[i][xx], p) for x in X for xx in X) for i in range(4)]
    R = {}
    for i in range(4):
        for j in range(4):
            if i != j:
                R[i, j] = Counter(add(a[i][x], a[j][y], p) for x in X for y in X)
    # [SN] Lemma 1.1 and 1.2
    for i, j in itertools.combinations(range(4), 2):
        k, l = [m for m in range(4) if m not in (i, j)]
        for v in set(R[i, j]) | {neg(w, p) for w in R[k, l]}:
            assert R[i, j][v] == R[k, l][neg(v, p)], "Lemma 1.1"
    if p != 3:
        for i in range(4):
            s = zero
            for x in X:
                s = add(s, a[i][x], p)
            assert s == zero, "Lemma 1.2"
    # second moments: sum_i sum_x a_i(x) (x) a_i(x) = 0   (Lemma 1.4 of the note)
    if p != 3:
        for e in range(d):
            for f in range(d):
                assert sum(a[i][x][e] * a[i][x][f] for i in range(4) for x in X) % p == 0, "second moment"
    homo = all(Delta[i] == Delta[0] for i in range(4))
    inj = [len(set(a[i])) == p for i in range(4)]
    # r_ij(P) for P in Z, by brute force
    cnt = {}
    for i, j in itertools.combinations(range(4), 2):
        cnt[i, j] = Counter((r[i], r[j]) for r in Z)
    # (Z1) |Z| = sum_g Delta_i(g) Delta_j(g)
    for i, j in itertools.combinations(range(4), 2):
        assert len(Z) == sum(Delta[i][g] * Delta[j][g] for g in Delta[i]), "Z1"
        for r in Z:
            k, l = [m for m in range(4) if m not in (i, j)]
            assert cnt[i, j][r[i], r[j]] == R[i, j][add(a[i][r[i]], a[j][r[j]], p)] == cnt[k, l][r[k], r[l]]
    # (Z2) lines
    ell = [Counter(r[i] for r in Z) for i in range(4)]
    for i in range(4):
        for j in range(4):
            if i == j: continue
            for x in X:
                s1 = sum(R[i, j][add(a[i][x], a[j][y], p)] for y in X)
                s2 = sum(Delta[j][sub(a[i][xx], a[i][x], p)] for xx in X)
                assert ell[i][x] == s1 == s2, "Z2"
    # (Z3)
    for i, j in itertools.combinations(range(4), 2):
        lhs = sum(cnt[i, j][r[i], r[j]] - 2 for r in Nset)
        mid = sum(c * (c - 2) for c in R[i, j].values())
        assert lhs == mid == len(Z) - 2 * p * p, "Z3"
        if homo:
            K = Delta[0][zero]
            assert lhs == K * K - K - p * p + sum(c * (c - 1) for g, c in Delta[0].items() if g != zero)
    # (Z4) blocks, three partitions
    for (i, j, k, l) in [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]:
        blocksN = {}
        for r in Nset:
            blocksN.setdefault(add(a[i][r[i]], a[j][r[j]], p), []).append(r)
        nonN = set()
        for v, rows in blocksN.items():
            assert len(rows) == R[i, j][v] == R[k, l][neg(v, p)]
            assert len({(r[i], r[j]) for r in rows}) == len(rows) == len({(r[k], r[l]) for r in rows})
            for P in rows:
                for Q in rows:
                    if P != Q:
                        t = [0] * 4
                        t[i], t[j], t[k], t[l] = P[i], P[j], Q[k], Q[l]
                        nonN.add(tuple(t))
        assert nonN == Z - Nset and len(nonN) == sum(len(r) * (len(r) - 1) for r in blocksN.values()), "Z4"
    # (Z5) the matrix M for 12|34
    M = Counter()
    blocksN = {}
    for r in Nset:
        blocksN.setdefault(add(a[0][r[0]], a[1][r[1]], p), []).append(r)
    for rows in blocksN.values():
        for P in rows:
            for Q in rows:
                g = sub(a[0][Q[0]], a[0][P[0]], p)
                assert g == sub(a[1][P[1]], a[1][Q[1]], p)
                g2 = sub(a[2][Q[2]], a[2][P[2]], p)
                assert g2 == sub(a[3][P[3]], a[3][Q[3]], p)
                M[g, g2] += 1
    rs, cs = Counter(), Counter()
    for (g, g2), c in M.items():
        rs[g] += c; cs[g2] += c
        assert c <= Delta[0][g] * Delta[2][g2] and c <= Delta[1][g] * Delta[3][g2], "Z5 bound"
    for g in set(Delta[0]) | set(Delta[1]):
        assert rs[g] == Delta[0][g] * Delta[1][g], "Z5 rows"
    for g in set(Delta[2]) | set(Delta[3]):
        assert cs[g] == Delta[2][g] * Delta[3][g], "Z5 cols"
    # Theorem B and Corollary B1(ii)
    maxR = {ij: max(c.values()) for ij, c in R.items()}
    sidon = all(inj) and all(c <= 1 for i in range(4) for g, c in Delta[i].items() if g != zero)
    if homo:
        if any(m <= 2 for m in maxR.values()):
            assert sidon, "Theorem B"
            stats['B: fibres<=2, Sidon'] += 1
        if not sidon:
            assert all(m >= 3 for m in maxR.values()), "Cor B1"
            stats['B: not Sidon, all six R_ij have a fibre >=3'] += 1
            for i in range(4):          # pointwise form (Lemma B0)
                for x in X:
                    t = ell[i][x] - (2 * p - 1)
                    for j in range(4):
                        if j != i and t >= 2:
                            assert max(R[i, j][add(a[i][x], a[j][y], p)] for y in X) >= 3
    # Proposition B2
    if homo and all(inj) and p >= 5:
        for i in range(4):
            others = [j for j in range(4) if j != i]
            for x in X:
                if all(Delta[0][sub(a[i][xx], a[i][x], p)] == 1 for xx in X if xx != x) and \
                   all(R[i, j][add(a[i][x], a[j][y], p)] <= 2 for j in others for y in X):
                    ys = {}
                    for j in others:
                        c = [y for y in X if R[i, j][add(a[i][x], a[j][y], p)] == 1]
                        assert len(c) == 1, "B2 unique"
                        ys[j] = c[0]
                    row = [0] * 4
                    row[i] = x
                    for j in others: row[j] = ys[j]
                    assert tuple(row) in Nset, "B2 row in N"
                    for j in others:
                        for y in X:
                            assert cnt[min(i, j), max(i, j)][(x, y) if i < j else (y, x)] == (1 if y == ys[j] else 2)
                    stats['B2 points'] += 1
    stats['instances'] += 1
    stats['homometric' if homo else 'not homometric'] += 1
    if homo and not all(inj): stats['homometric, non-injective'] += 1
    return dict(name=name, p=p, d=d, homometric=homo, injective=all(inj), sidon=sidon, Z=len(Z),
                K=[Delta[i][zero] for i in range(4)], maxR=max(maxR.values()), minmaxR=min(maxR.values()))

def projections(N, a, p):
    d = len(a[0][0])
    seen = set()
    for u in itertools.product(range(p), repeat=d):
        if not any(u): continue
        lead = next(x for x in u if x)
        un = tuple(x * pow(lead, p - 2, p) % p for x in u)
        if un in seen: continue
        seen.add(un)
        yield un, [[(sum(c * v for c, v in zip(un, a[i][x])) % p,) for x in range(p)] for i in range(4)]

def run(name, N, p, stats, a=None):
    if a is None:
        d, a = embed(N, p)
    info = check(name, N, a, p, stats)
    print(info, flush=True)
    d = len(a[0][0])
    if d >= 2:
        prof = Counter()
        for u, b in projections(N, a, p):
            if d > 2 and random.random() > 40 / p ** (d - 1): continue
            i2 = check(name + " proj", N, b, p, stats)
            prof[(i2['homometric'], i2['injective'], i2['sidon'], tuple(i2['K']), i2['Z'], i2['minmaxR'])] += 1
        for k, c in sorted(prof.items()):
            print("   projections (homometric, injective, Sidon, K, |Z|, min over ij of max R_ij):", k, "x", c)

def main():
    random.seed(1)
    stats = Counter()
    tab = Counter()
    for path in sys.argv[1:]:
      rows = load_net(path)
      for cols in itertools.combinations(range(len(rows[0])), 4):
        N = [tuple(r[c] for c in cols) for r in rows]
        p = max(max(r) for r in N) + 1
        d, a = embed(N, p)
        info = check("stored net", N, a, p, stats)
        s = cyclic_subnets(N, p)
        tab[(p, s, d, info['homometric'], info['injective'], info['sidon'], tuple(info['K']), info['Z'],
             info['minmaxR'], info['maxR'])] += 1
        if s == 0 and d >= 2:
            run("stored net of order %d (%s)" % (p, path.replace("\\", "/").split("/")[-1]), N, p, stats)
    if tab:
        print("stored nets: (p, cyclic 3-subnets, d, homometric, injective, Sidon, K_i, |Z|, min/max over ij of max R_ij): count")
        for k, c in sorted(tab.items()): print("  ", k, ":", c)
    for p in (7, 13, 19):
        w = next(x for x in range(2, p) if (x * x + x + 1) % p == 0)
        par = [(t, t * t % p) for t in range(p)]
        m3 = [((-3 * t) % p, (-3 * t * t) % p) for t in range(p)]
        N = [((m + s) % p, (m + w * s) % p, (m + w * w * s) % p, m) for m in range(p) for s in range(p)]
        run("parabola (A,A,A,-3A) p=%d" % p, N, p, stats, a=[par, par, par, m3])
    for p, t in ((5, 2), (5, 3), (7, 2), (7, 3), (11, 2), (11, 5), (13, 2), (13, 6)):
        N = [(x, y, (x + y) % p, (x + t * y) % p) for x in range(p) for y in range(p)]
        run("Desarguesian p=%d t=%d" % (p, t), N, p, stats)
    # the combinatorial step of Theorem B on random sets: not Sidon => some point with t(x) >= 2;
    # and t(x) = 1 does occur (end points of 3-term progressions)
    c = Counter()
    for p in (5, 7, 11, 13):
        for d in (2, 3):
            for _ in range(2000):
                pts = random.sample(list(itertools.product(range(p), repeat=d)), p)
                D = Counter(sub(x, y, p) for x in pts for y in pts if x != y)
                tt = [sum(D[sub(y, x, p)] - 1 for y in pts if y != x) for x in pts]
                if max(D.values()) >= 2:
                    assert max(tt) >= 2
                    c['non-Sidon sets'] += 1
                    if 1 in tt: c['non-Sidon sets with a point t(x)=1'] += 1
                else:
                    assert max(tt) == 0
                    c['Sidon sets'] += 1
                R = Counter(add(x, y, p) for x in pts for y in pts)
                assert (max(R.values()) <= 2) == (max(D.values()) <= 1)   # R_A <= 2 iff Sidon
    print("random sets:", dict(c))
    print("summary:", dict(stats))
    print("ALL CHECKS PASSED")

main()
