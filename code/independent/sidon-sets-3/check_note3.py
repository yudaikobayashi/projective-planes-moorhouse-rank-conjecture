#!/usr/bin/env python3
"""Numerical checks for sidon-sets-and-4-nets-3.md (sections 17-26).

Python 3 with numpy, single thread, about 15 seconds.  Usage:  python check_note3.py
All parts are exact integer arithmetic, except the cubic periods in part B.
Every part prints OK or raises AssertionError.
"""
import itertools
import math
import random
import sys

import numpy as np

random.seed(20261227)


def is_prime(n):
    if n < 2:
        return False
    for q in range(2, int(n ** 0.5) + 1):
        if n % q == 0:
            return False
    return True


def primes_1mod3(lo, hi):
    return [p for p in range(lo, hi) if is_prime(p) and p % 3 == 1]


def subgroup(p, gens):
    H = {1}
    frontier = [1]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = x * g % p
            if y not in H:
                H.add(y)
                frontier.append(y)
    return H


def primitive_root(p):
    for g in range(2, p):
        if len(subgroup(p, [g])) == p - 1:
            return g


# ---------------------------------------------------------------- A: arithmetic of sections 19 and 21
def part_A():
    bad3 = []
    for p in primes_1mod3(13, 700):
        e = (p - 1) // 3
        assert e % 2 == 0 and e + 1 >= 4
        # Lemma 19.1, f >= 4: b hyperplanes of size 2e+1, p+1-b of size e+1, all >= f
        sols = [(b, f) for b in range(0, p + 2) for f in range(4, e + 2)
                if (p + 1 - b) * (e + 1 - f) + b * (2 * e + 1 - f) == p - f]
        assert sols == [(2, e + 1)], (p, sols)
        # Lemma 19.1, f = 3: a hyperplanes of size e+1 and b of size 2e+1 carry the p-3 outside points
        s3 = [(a, b) for a in range(0, p + 2) for b in range(0, p + 2 - a)
              if a * (e - 2) + b * (2 * e - 2) == p - 3]
        if s3:
            bad3.append((p, s3))
        # (S3): e+1 collinear points impossible
        assert (e + 1) * e > p - 1
        if p >= 31:
            assert not s3
            # Lemma 19.3: codimension 3, k points, 2 <= k <= e
            for k in range(3, e + 1):
                assert (p * p + p + 1) * (e + 1 - k) != p - k
            assert (p - 2) % (e - 1) != 0
            # section 21: families of heavy planes, pairwise <= 2 common points
            best = 0
            for n2 in range(0, 6):          # planes of size 2e+1
                for n1 in range(0, 8):      # planes of size e+1
                    k = n1 + n2
                    covered = n2 * (2 * e + 1) + n1 * (e + 1) - k * (k - 1)
                    ok_all = True
                    # every subfamily must fit into A as well
                    for m2 in range(0, n2 + 1):
                        for m1 in range(0, n1 + 1):
                            kk = m1 + m2
                            if m2 * (2 * e + 1) + m1 * (e + 1) - kk * (kk - 1) > p:
                                ok_all = False
                    if ok_all:
                        best = max(best, n2 * (2 * e + 1) * (2 * e) * (2 * e - 1) + n1 * (e + 1) * e * (e - 1))
            assert best == 9 * e ** 3 - 3 * e, (p, best)
            assert p * (p - 1) * (p - 2) - best == 18 * e ** 3
            N3min = 3 * e * e
            assert 17 * N3min > 5 * p * p - 3 * p + 1
    assert [x[0] for x in bad3] == [13, 19], bad3
    print("A  OK  pencil equations, p < 700; f = 3 has solutions only for", bad3)
    # index 3 of <-1, 3>
    lst = [p for p in primes_1mod3(7, 400) if (p - 1) // len(subgroup(p, [p - 1, 3])) == 3]
    assert lst == [67, 103, 151, 367], lst
    print("A  OK  primes p < 400 with [F_p^* : <-1, 3>] = 3:", lst)
    # Remark 24.2 (index k): pencil equations
    for k in (3, 4, 5, 6):
        for p in range(k + 1, 500):
            if not is_prime(p) or (p - 1) % k:
                continue
            e = (p - 1) // k
            if e + 1 <= k:
                continue
            # flat with exactly k points: hyperplanes with a further point have t e + 1 points, 1 <= t <= k-1
            found = False

            def rec(left, tmax, cnt):
                nonlocal found
                if left == 0:
                    found = True
                    return
                if cnt > p + 1 or found:
                    return
                for t in range(tmax, 0, -1):
                    c = t * e + 1 - k
                    if c <= left:
                        rec(left - c, t, cnt + 1)
            rec(p - k, k - 1, 0)
            if e > k * k - k:
                assert not found, (k, p)
            # heavy flats (f > k): p f = e T + 1 with p + 1 <= T <= (p + 1)(k - 1)
            fs = sorted({(e * T + 1) // p for T in range(p + 1, (p + 1) * (k - 1) + 1) if (e * T + 1) % p == 0})
            assert fs == [r * e + 1 for r in range(1, k - 1)], (k, p, fs)
    print("A  OK  Remark 24.2 for index k = 3, 4, 5, 6, p < 500")


# ---------------------------------------------------------------- B: fibre types, w and F3
def XYw(n, p):
    """exact X, Y, w = Y - pX of (12.1) from the fibre sizes n_j"""
    n = np.asarray(n, dtype=np.int64)
    E1 = int((n * n).sum())
    corr = np.array([int((n * np.roll(n, -x)).sum()) for x in range(p)], dtype=object)
    E2 = int((corr * corr).sum())
    X = p * (E1 - p)
    Y = p * E2 - p ** 4
    return X, Y, Y - p * X


def part_B():
    for p in primes_1mod3(13, 200):
        e = (p - 1) // 3
        g = primitive_root(p)
        H = subgroup(p, [pow(g, 3, p)])
        cos = [sorted(pow(g, i, p) * h % p for h in H) for i in range(3)]
        # all fibre vectors with n constant on cosets of H and sum p
        types = []
        for a in itertools.product(range(0, 4), repeat=3):
            m0 = p - e * sum(a)
            if m0 < 0 or sum(a) == 0:
                continue
            types.append((m0, a))
        for m0, a in types:
            s = sum(a)
            assert (s, m0) in ((3, 1), (2, e + 1), (1, 2 * e + 1))
            n = np.zeros(p, dtype=np.int64)
            n[0] = m0
            for i in range(3):
                n[cos[i]] = a[i]
            big = [int(x) for x in n if x >= 3]
            F3 = int(sum(int(x) * (int(x) - 1) * (int(x) - 2) for x in n))
            X, Y, w = XYw(n, p)
            if sorted(a) == [0, 0, 3]:
                assert big == [3] * e and F3 == 2 * (p - 1) and w == 4 * p * p * (p - 1)
                assert X == 2 * p * (p - 1)
            elif s == 3:
                assert not big and F3 == 0
                if sorted(a) == [0, 1, 2]:
                    assert w == 0
                if sorted(a) == [1, 1, 1]:
                    assert X == 0 and Y == 0
            else:
                assert big == [m0] and m0 >= 4
            assert 4 * w >= -p * p * (p - 1)
        # cubic periods (floating point)
        z = np.exp(2j * np.pi / p)
        eta = [sum(z ** j for j in c) for c in cos]
        th = [1 + 3 * x for x in eta]
        assert max(abs(x.imag) for x in th) < 1e-8
        th = [x.real for x in th]
        assert abs(sum(th)) < 1e-7 and abs(sum(x * x for x in th) - 6 * p) < 1e-6
        assert abs(sum(x ** 4 for x in th) - 18 * p * p) < 1e-3
        # (12.1) against the definition, for the (3,0,0) fibre vector
        n = np.zeros(p)
        n[0] = 1
        n[cos[0]] = 3
        rho = np.abs(np.fft.fft(n)) ** 2
        assert abs(sum(r * (r - p) for r in rho[1:]) - 4 * p * p * (p - 1)) < 1e-3 * p ** 3
    print("B  OK  fibre types, w and F3, cubic periods, p < 200")


# ---------------------------------------------------------------- C: identities (20.1), (20.2)
def directions(p, d):
    out = []
    for lead in range(d):
        for rest in itertools.product(range(p), repeat=d - lead - 1):
            out.append((0,) * lead + (1,) + rest)
    return out


def random_sidon(p, d):
    while True:
        pts, diffs = [], set()
        tries = 0
        while len(pts) < p and tries < 20000:
            tries += 1
            x = tuple(random.randrange(p) for _ in range(d))
            if x in pts:
                continue
            new = set()
            ok = True
            for y in pts:
                for dd in (tuple((a - b) % p for a, b in zip(x, y)), tuple((b - a) % p for a, b in zip(x, y))):
                    if dd in diffs or dd in new:
                        ok = False
                    new.add(dd)
            if ok:
                pts.append(x)
                diffs |= new
        if len(pts) == p:
            return pts


def is_sidon(pts, p):
    seen = set()
    for x in pts:
        for y in pts:
            if x != y:
                dd = tuple((a - b) % p for a, b in zip(x, y))
                if dd in seen:
                    return False
                seen.add(dd)
    return True


def collinear_triples(pts, p):
    col = 0
    for x, y, z in itertools.permutations(pts, 3):
        v = [(b - a) % p for a, b in zip(x, y)]
        w = [(b - a) % p for a, b in zip(x, z)]
        i = next(i for i, t in enumerate(v) if t)
        lam = w[i] * pow(v[i], -1, p) % p
        if all((lam * a - b) % p == 0 for a, b in zip(v, w)):
            col += 1
    return col


def part_C():
    cases = [(7, 3, "random"), (11, 3, "random"), (13, 3, "random"), (7, 4, "random"), (5, 4, "random"),
             (13, 3, "moment"), (31, 3, "moment"), (37, 3, "moment"), (11, 2, "parabola"), (7, 3, "random")]
    for p, d, kind in cases:
        if kind == "random":
            pts = random_sidon(p, d)
        elif kind == "moment":
            pts = [(t, t * t % p, t ** 3 % p) for t in range(p)]
        else:
            pts = [(t, t * t % p) for t in range(p)]
        assert is_sidon(pts, p)
        A = np.array(pts, dtype=np.int64)
        sw = sF = 0
        for u in directions(p, d):
            n = np.bincount((A @ np.array(u)) % p, minlength=p)
            sw += XYw(n, p)[2]
            sF += int(sum(int(x) * (int(x) - 1) * (int(x) - 2) for x in n))
        assert sw == p ** 3 * (p - 1) * (p ** (d - 2) - 1), (p, d, kind)
        col = collinear_triples(pts, p)
        want = (p * (p - 1) * (p - 2) - col) * (p ** (d - 2) - 1) // (p - 1) + col * (p ** (d - 1) - 1) // (p - 1)
        assert sF == want, (p, d, kind, sF, want)
        if d == 3 and col == 0:
            assert sF == p * (p - 1) * (p - 2)
    print("C  OK  (20.1) and (20.2) for", len(cases), "Sidon sets")


# ---------------------------------------------------------------- D: property (Xi_H) on parabolas
def multiset_sum(p, X, Y):
    """count array of X + Y in F_p^2"""
    c = np.zeros((p, p), dtype=np.int64)
    for x in X:
        for y in Y:
            c[(x[0] + y[0]) % p, (x[1] + y[1]) % p] += 1
    return c


def part_D():
    for p in (31, 37, 43, 61, 67, 73, 103):
        g = primitive_root(p)
        Q = subgroup(p, [g * g % p])
        C3 = subgroup(p, [pow(g, 3, p)])
        A = [(t, t * t % p) for t in range(p)]
        done = exact = 0
        for mu in range(1, p):
            nu = (-2 - mu) % p
            if nu == 0 or mu == p - 1 or (mu * nu % p) not in Q:
                continue
            H = subgroup(p, [(-mu) % p, (-nu) % p])
            if not C3 <= H:
                continue
            exact += (H == C3)
            # identity (E) with c = 0
            lhs = multiset_sum(p, A, A)
            rhs = multiset_sum(p, [((-mu) * a % p, (-mu) * b % p) for a, b in A],
                               [((-nu) * a % p, (-nu) * b % p) for a, b in A])
            assert (lhs == rhs).all()
            h0 = pow(g, 3, p)
            nbij = nodd = 0
            for u in directions(p, 2):
                n = np.bincount([(u[0] * a + u[1] * b) % p for a, b in A], minlength=p)
                if (n == 1).all():
                    nbij += 1
                    continue
                centres = []
                for c in range(p):
                    m = np.roll(n, -c)                     # m_j = n_{c+j}
                    mh = m[[(h0 * j) % p for j in range(p)]]  # m_{h0 j}
                    if (mh == m).all():
                        centres.append((c, +1))
                    elif m[0] == 1 and ((mh - 1) == -(m - 1)).all():
                        centres.append((c, -1))
                assert len(centres) == 1, (p, mu, u, centres)
                c, sgn = centres[0]
                m = np.roll(n, -c)
                # Lemma 18.1
                if sgn == -1:
                    assert m.max() <= 2 and m[0] == 1
                    nodd += 1
                else:
                    assert m.max() >= 3 or sorted(set(m.tolist())) != [1]
            assert nbij == 1 and nodd == p
            done += 1
            if done == 6:
                break
        assert done >= 1, p
        print("D  OK  p =", p, "pairs (mu, nu) with <-mu, -nu> containing the cubes:", done, "equal to the cubes:", exact)


# ---------------------------------------------------------------- E: Proposition 23.1
def mat_mul(X, Y, p):
    return tuple(tuple(sum(X[i][k] * Y[k][j] for k in range(len(Y))) % p for j in range(len(Y[0])))
                 for i in range(len(X)))


def transpose(X):
    return tuple(zip(*X))


def neg(X, p):
    return tuple(tuple((-x) % p for x in r) for r in X)


def apply(X, v, p):
    return tuple(sum(X[i][k] * v[k] for k in range(len(v))) % p for i in range(len(X)))


def generate(gens, p, cap):
    d = len(gens[0])
    one = tuple(tuple(int(i == j) for j in range(d)) for i in range(d))
    G = {one}
    frontier = [one]
    while frontier and len(G) < cap:
        x = frontier.pop()
        for g in gens:
            y = mat_mul(x, g, p)
            if y not in G:
                G.add(y)
                frontier.append(y)
    return G, not frontier


def count_array(pts, p, d):
    c = np.zeros((p,) * d, dtype=np.int64)
    for x in pts:
        c[x] += 1
    return c


def sumset_counts(X, Y, p, d, shift=None):
    c = np.zeros((p,) * d, dtype=np.int64)
    sh = shift or (0,) * d
    for x in X:
        for y in Y:
            c[tuple((a + b + s) % p for a, b, s in zip(x, y, sh))] += 1
    return c


def canon(n):
    n = [int(x) for x in n]
    return min(tuple(n[j:] + n[:j]) for j in range(len(n)))


def check_L(p, d, A, M, N, label):
    A = [tuple(a) for a in A]
    mA = [apply(neg(M, p), a, p) for a in A]
    nA = [apply(neg(N, p), a, p) for a in A]
    lhs = sumset_counts(A, A, p, d)
    base = sumset_counts(mA, nA, p, d)
    cands = [(0,) * d] if (base == lhs).all() else itertools.product(range(p), repeat=d)
    cs = [c for c in cands if (np.roll(base, c, axis=tuple(range(d))) == lhs).all()]
    assert len(cs) >= 1, label                      # (EL) holds
    alpha, beta = neg(transpose(M), p), neg(transpose(N), p)
    Gamma, complete = generate([alpha, beta], p, 30000)
    abelian = mat_mul(alpha, beta, p) == mat_mul(beta, alpha, p)
    us = list(itertools.product(range(p), repeat=d))
    Aarr = np.array(A, dtype=np.int64)
    fib = {u: np.bincount((Aarr @ np.array(u)) % p, minlength=p) for u in us}
    cplus = {u: canon(fib[u]) for u in us}
    cminus = {u: canon(2 - fib[u]) for u in us}
    ones = (1,) * p
    signs = set()
    elems = list(Gamma)
    if len(elems) > 400:
        elems = random.sample(elems, 400)
    utest = us if len(us) <= 3000 else random.sample(us, 3000)
    for gm in elems:
        for u in utest:
            v = apply(gm, u, p)
            if cplus[u] == ones or cplus[v] == ones:
                assert cplus[u] == cplus[v]
                continue
            plus = cplus[v] == cplus[u]
            minus = cplus[v] == cminus[u]
            assert plus or minus, (label, gm, u)    # S(gamma u) = +-zeta^j S(u), exactly
            signs.add(+1 if plus else -1)
    # scalars in Gamma and Corollary 23.2
    H0 = sorted(h for h in range(1, p)
                if tuple(tuple(h * int(i == j) for j in range(d)) for i in range(d)) in Gamma)
    if complete and len(H0) > 1:
        for u in utest:
            n = fib[u]
            if (n == 1).all() or u == (0,) * d:
                continue
            good = 0
            for c in range(p):
                m = np.roll(n, -c)
                ok = True
                for h in H0:
                    mh = m[[(h * j) % p for j in range(p)]]
                    if not ((mh == m).all() or (mh == 2 - m).all()):
                        ok = False
                        break
                good += ok
            assert good == 1, (label, u, good)
    print("E  OK ", label, "p =", p, "d =", d, "|Gamma| =", len(Gamma), "(complete)" if complete else "(truncated)",
          "abelian" if abelian else "non-abelian", "signs", sorted(signs), "H0 =", H0 if len(H0) < 8 else len(H0))


def part_E():
    for p in (7, 11, 13, 17):
        g = primitive_root(p)
        Q = subgroup(p, [g * g % p])
        A = [(t, t * t % p) for t in range(p)]
        mus = [mu for mu in range(1, p - 1) if (-2 - mu) % p and (mu * (-2 - mu)) % p in Q]
        for mu in mus[:2]:
            nu = (-2 - mu) % p
            im, iv = pow(mu, -1, p), pow(nu, -1, p)
            for (a, b) in ((0, 0), (1, 3), (2, 0)):
                # M = diag(1, 1/mu) U_a with U_a = [[1, 0], [2a, 1]]; M A is a translate of mu A
                M = ((1, 0), (2 * a * im % p, im))
                N = ((1, 0), (2 * b * iv % p, iv))
                check_L(p, 2, A, M, N, "parabola mu=%d a=%d b=%d" % (mu, a, b))
    # parabola inside F_7^3; M, N move the third basis vector freely
    p = 7
    A = [(t, t * t % p, 0) for t in range(p)]
    M = ((1, 0, 3), (2, 1, 5), (0, 0, 2))          # mu = 1
    N = ((1, 0, 1), (6 * 2 % 7, 2, 4), (0, 0, 3))  # nu = 4, 1/nu = 2
    check_L(p, 3, A, M, N, "parabola in 3-space")
    W_perp = (0, 0, 1)
    Gamma, _ = generate([neg(transpose(M), p), neg(transpose(N), p)], p, 30000)
    assert all(apply(gm, W_perp, p)[:2] == (0, 0) for gm in Gamma)
    # the set of [SN2, section 14, Remark 1] with monomial maps (Gamma non-abelian, all signs +)
    p = 13
    A = [(0, 0, 0, 0)] + [tuple(pow(3, i, p) * int(j == k) for k in range(4)) for i in range(3) for j in range(4)]
    M = neg(((0, 3, 0, 0), (1, 0, 0, 0), (0, 0, 9, 0), (0, 0, 0, 1)), p)
    N = neg(((1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 3), (0, 9, 0, 0)), p)
    check_L(p, 4, A, M, N, "axes set")


# ---------------------------------------------------------------- F: section 22 (Theorem J)
def kappa(n, p):
    """least r in 1..p-1 with sum_j n_j j^r != 0 mod p (None if there is none)"""
    for r in range(1, p):
        if sum(int(n[j]) * pow(j, r, p) for j in range(1, p)) % p:
            return r
    return None


def part_F():
    for p in primes_1mod3(7, 200):
        e = (p - 1) // 3
        allowed = set(range(1, (p - 1) // 4 + 1)) | {(p - 1) // 2, p - 1}
        assert e not in allowed and 2 * e not in allowed
        g = primitive_root(p)
        h0 = pow(g, 3, p)
        H = subgroup(p, [h0])
        cos = [sorted(pow(g, i, p) * h % p for h in H) for i in range(3)]
        # xi = 1: constant on cosets
        for a in itertools.product(range(0, 4), repeat=3):
            m0 = p - e * sum(a)
            if m0 < 0 or sum(a) == 0:
                continue
            n = np.zeros(p, dtype=np.int64)
            n[0] = m0
            for i in range(3):
                n[cos[i]] = a[i]
            k = kappa(n, p)
            if a == (1, 1, 1):
                assert k == p - 1
            else:
                assert k in (e, 2 * e), (p, a, k)
                c = random.randrange(1, p)
                assert kappa(np.roll(n, c), p) == k          # [GAP, Fact 1.2]
        # xi != 1: n_0 = 1, e_{h j} = xi(h) e_j, xi(h0) = -1 (e is even)
        H_index = {pow(h0, i, p): i for i in range(e)}
        cnt = 0
        for s in itertools.product((-1, 0, 1), repeat=3):
            if s == (0, 0, 0):
                continue
            n = np.ones(p, dtype=np.int64)
            for i in range(3):
                x = pow(g, i, p)
                for h, idx in H_index.items():
                    n[x * h % p] = 1 + s[i] * (-1) ** idx
            assert n.sum() == p and n.max() <= 2
            assert kappa(n, p) in (e // 2, 3 * e // 2), (p, s)
            cnt += 1
        assert cnt == 26
    # parabola: no three collinear points, kappa in every direction
    for p in (7, 13, 19, 31, 37):
        A = [(t, t * t % p) for t in range(p)]
        ks = []
        for u in directions(p, 2):
            n = np.bincount([(u[0] * a + u[1] * b) % p for a, b in A], minlength=p)
            assert n.max() <= 2
            ks.append(kappa(n, p))
        assert sorted(ks) == [(p - 1) // 2] * p + [p - 1]
    print("F  OK  Lemma 22.1 and the gap set, p < 200; parabola")


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "ABCDEF"
    for name in which:
        {"A": part_A, "B": part_B, "C": part_C, "D": part_D, "E": part_E, "F": part_F}[name]()
    print("all checks passed")
