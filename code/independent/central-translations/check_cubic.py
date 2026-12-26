"""check_cubic.py p [m]  -- independent check of the cubic proposition (Proposition CT4.5).

Setting.  c in (F_p^*)^4 with sum 0 (normalised to c_1 = 1; NOT reduced by
permutations), e in F_p^4, kappa in F_p,
    Phi(y) = sum_i (c_i y_i^3 + e_i y_i),  L(y) = sum c_i y_i,  q(y) = sum c_i y_i^2,
    eps = sum e_i.
A cubic relation of four rows with all differences balanced (multiplicity m)
would give a multiset of m*p points of Hbar = ker L / F.1 such that
    (1) every point of its support lies in
            W = { ybar : 3 q(y) + eps = 0 and Phi(y) = kappa },
    (2) every line { y_i - y_l = delta } (6 pairs, p values of delta) carries
        exactly m points of the multiset.
For every (c, e, kappa) the program computes W and decides whether weights
w : W -> {0, 1, ..., m} with all 6p line sums equal to m exist:
    - if some line misses W: impossible;
    - otherwise an exhaustive depth-first search over the weights.
It also decides the rational relaxation (w >= 0 real, line sums 1), which
covers every multiplicity m at once, by an exact computation where the linear
system has at most one solution and by reporting the case otherwise.

Output: number of cases, number with an uncovered line, number searched,
number of solutions; the same split by the number of zero-sum pairs of c.
"""
import sys
from fractions import Fraction
from itertools import product

p = int(sys.argv[1])
m = int(sys.argv[2]) if len(sys.argv) > 2 else 4
F = range(p)
inv = {a: pow(a, p - 2, p) for a in range(1, p)}
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def solve_exact(points, lines_of_point, nlines):
    """rational solutions of: sum of w over each line = 1.  Returns
    ('none',) / ('unique', w) / ('many', dim)."""
    n = len(points)
    rows = [[Fraction(0)] * (n + 1) for _ in range(nlines)]
    for j in range(n):
        for l in lines_of_point[j]:
            rows[l][j] = Fraction(1)
    for l in range(nlines):
        rows[l][n] = Fraction(1)
    piv = []
    r = 0
    for col in range(n):
        k = next((i for i in range(r, nlines) if rows[i][col] != 0), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        pv = rows[r][col]
        rows[r] = [a / pv for a in rows[r]]
        for i in range(nlines):
            if i != r and rows[i][col] != 0:
                f = rows[i][col]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        piv.append(col)
        r += 1
    for i in range(r, nlines):
        if rows[i][n] != 0:
            return ('none',)
    if len(piv) < n:
        return ('many', n - len(piv))
    return ('unique', [rows[i][n] for i in range(n)])


def search(points, lines_of_point, nlines):
    """number of integer weightings 0..m with all line sums m"""
    n = len(points)
    # last point index on each line, to test completion
    last = [-1] * nlines
    for j in range(n):
        for l in lines_of_point[j]:
            last[l] = j
    sums = [0] * nlines
    count = 0

    def rec(j):
        nonlocal count
        if j == n:
            count += 1
            return
        for w in range(m + 1):
            ok = True
            for l in lines_of_point[j]:
                s = sums[l] + w
                if s > m or (last[l] == j and s != m):
                    ok = False
                    break
            if ok:
                for l in lines_of_point[j]:
                    sums[l] += w
                rec(j + 1)
                for l in lines_of_point[j]:
                    sums[l] -= w
    rec(0)
    return count


stats = {}
ncases = 0
many_cases = []
for c2, c3 in product(range(1, p), repeat=2):
    c = (1, c2, c3, (-1 - c2 - c3) % p)
    if c[3] == 0:
        continue
    nzs = sum(1 for (i, l) in PAIRS if (c[i] + c[l]) % p == 0)
    # points of Hbar: representatives with y_4 = 0
    pts = []
    for y1, y2 in product(F, repeat=2):
        y3 = (-(c[0] * y1 + c[1] * y2) * inv[c[2]]) % p
        pts.append((y1, y2, y3, 0))
    qv = [sum(c[i] * y[i] * y[i] for i in range(4)) % p for y in pts]
    cub = [sum(c[i] * y[i] ** 3 for i in range(4)) % p for y in pts]
    lineidx = [[k * p + (y[i] - y[l]) % p for k, (i, l) in enumerate(PAIRS)] for y in pts]
    # number of distinct directions among the six forms (as partitions of the points)
    parts = set()
    for k in range(6):
        parts.add(frozenset(frozenset(j for j in range(p * p) if lineidx[j][k] == k * p + d) for d in F))
    ndir = len(parts)
    key = (nzs, ndir)
    st = stats.setdefault(key, dict(c=0, cases=0, uncovered=0, searched=0, sol=0, relax_feasible=0, relax_many=0))
    st['c'] += 1
    for e in product(F, repeat=4):
        eps = sum(e) % p
        lin = [sum(e[i] * y[i] for i in range(4)) % p for y in pts]
        on_conic = [j for j in range(p * p) if (3 * qv[j] + eps) % p == 0]
        for kappa in F:
            ncases += 1
            st['cases'] += 1
            W = [j for j in on_conic if (cub[j] + lin[j]) % p == kappa]
            covered = set()
            for j in W:
                covered.update(lineidx[j])
            if len(covered) < 6 * p:
                st['uncovered'] += 1
                continue
            st['searched'] += 1
            lop = [lineidx[j] for j in W]
            st['sol'] += search(W, lop, 6 * p)
            res = solve_exact(W, lop, 6 * p)
            if res[0] == 'unique' and all(w >= 0 for w in res[1]):
                st['relax_feasible'] += 1
            elif res[0] == 'many':
                st['relax_many'] += 1
                many_cases.append((c, e, kappa, len(W), res[1]))

print(f"p = {p}, m = {m}: {ncases} cases (c with c_1 = 1, all e, all kappa)")
print("(zero-sum pairs of c, distinct directions): vectors c, cases, uncovered line, searched, integer solutions, "
      "rational relaxation feasible (unique solution >= 0), relaxation undetermined")
for key in sorted(stats):
    st = stats[key]
    print(f"  {key}: {st['c']}, {st['cases']}, {st['uncovered']}, {st['searched']}, {st['sol']}, "
          f"{st['relax_feasible']}, {st['relax_many']}")
tot = {k: sum(st[k] for st in stats.values()) for k in ('cases', 'uncovered', 'searched', 'sol', 'relax_feasible', 'relax_many')}
print("total:", tot)
for t in many_cases[:10]:
    print("  relaxation with a solution space of positive dimension:", t)
