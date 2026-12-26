"""check_quadratic.py p [m]  -- can case (c) of Theorem CT3 have dim N_K = 5 ?

A relation of degree 2 of four rows whose Aff is spanned by a vector c without
zero coordinate gives (after adding constants to the rows) a multiset of m*p
points of the plane Hbar = ker L / F.1 (L(y) = sum c_i y_i) such that
    (1) its support lies on the conic  q(y) = sum c_i y_i^2 = kappa,
    (2) every line { y_i - y_l = delta } carries exactly m points,
    (3) its support is not contained in a line (otherwise dim Aff = 2).
Conversely such a multiset is an array with a relation of degree 2 and dim Aff = 1.
The program lists, for every c (c_1 = 1, no zero coordinate, sum 0) and every
kappa, the number of weightings w : conic -> {0..m} with (2), and how many of
them satisfy (3).  This is a statement about arrays (multiplicity m); whether an
array extends to a difference matrix over Z_p x Z_2^2 is a further question.
"""
import sys
from itertools import product

p = int(sys.argv[1])
m = int(sys.argv[2]) if len(sys.argv) > 2 else 4
F = range(p)
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def solutions(points, lines_of_point, nlines, limit=10 ** 6):
    n = len(points)
    last = [-1] * nlines
    for j in range(n):
        for l in lines_of_point[j]:
            last[l] = j
    if min(last) < 0:
        return []
    sums = [0] * nlines
    w = [0] * n
    out = []

    def rec(j):
        if len(out) >= limit:
            return
        if j == n:
            out.append(tuple(w))
            return
        for v in range(m + 1):
            ok = True
            for l in set(lines_of_point[j]):
                s = sums[l] + v
                if s > m or (last[l] == j and s != m):
                    ok = False
                    break
            if ok:
                for l in set(lines_of_point[j]):
                    sums[l] += v
                w[j] = v
                rec(j + 1)
                for l in set(lines_of_point[j]):
                    sums[l] -= v
        w[j] = 0
    rec(0)
    return out


def collinear(pts):
    """pts: list of (y1, y2) coordinates in the plane"""
    if len(pts) <= 2:
        return True
    (a, b) = pts[0]
    d = None
    for (x, y) in pts[1:]:
        v = ((x - a) % p, (y - b) % p)
        if v == (0, 0):
            continue
        if d is None:
            d = v
        elif (d[0] * v[1] - d[1] * v[0]) % p:
            return False
    return True


tot = 0
tot_nc = 0
ncases = 0
examples = []
for c2, c3 in product(range(1, p), repeat=2):
    c = (1, c2, c3, (-1 - c2 - c3) % p)
    if c[3] == 0:
        continue
    pts = []
    for y1, y2 in product(F, repeat=2):
        y3 = (-(c[0] * y1 + c[1] * y2) * pow(c[2], p - 2, p)) % p
        pts.append((y1, y2, y3, 0))
    for kappa in F:
        ncases += 1
        W = [y for y in pts if sum(c[i] * y[i] * y[i] for i in range(4)) % p == kappa]
        # merge parallel forms: line index = (pair, value); proportional forms give the same
        # partition, which only repeats a constraint
        lop = [[k * p + (y[i] - y[l]) % p for k, (i, l) in enumerate(PAIRS)] for y in W]
        sols = solutions(W, lop, 6 * p)
        nc = 0
        for w in sols:
            supp = [(W[j][0], W[j][1]) for j in range(len(W)) if w[j]]
            if not collinear(supp):
                nc += 1
                if len(examples) < 5:
                    examples.append((c, kappa, [(W[j], w[j]) for j in range(len(W)) if w[j]]))
        tot += len(sols)
        tot_nc += nc
print(f"p = {p}, m = {m}: {ncases} pairs (c, kappa); weightings with all line sums m: {tot}; "
      f"with support not on a line: {tot_nc}")
for ex in examples:
    print("  example:", ex)
