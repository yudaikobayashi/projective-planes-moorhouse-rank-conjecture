#!/usr/bin/env python3
"""Independent numerical check of the note "Sidon sets of size p in F_p^2".

Single thread, pure Python, no third-party packages.  Run:  python verify.py
Every check is an assertion; the script prints one line per block and ends with ALL OK.

Blocks
  A  Redei's lemma (Lemma 2): all multisets of size p in F_p, p = 3, 5, 7, 11.
  B  Lemma 1 (difference identity) on arbitrary p-sets, in its formal form.
  C  Parabolas and random affine images, p = 3, 5, 7, 11, 13, 17: Theorem 1, Proposition 3.1,
     every item of Theorem 2.
  D  The hypotheses matter: p-sets that are not Sidon and violate the conclusions.
  E  The valuation statement used in Theorem 3(f): exhaustive for p = 5, 7, random for 11, 13.
"""
import itertools
import cmath
import math
import random
import sys

random.seed(20261227)


def kappa(vals, p):
    """First j in 1..p-1 with nonzero power sum; None if there is none."""
    for j in range(1, p):
        if sum(pow(v, j, p) for v in vals) % p:
            return j
    return None


def directions(p):
    return [(1, c) for c in range(p)] + [(0, 1)]


def dot(u, a, p):
    return (u[0] * a[0] + u[1] * a[1]) % p


def diffs(S, p):
    return [((a[0] - b[0]) % p, (a[1] - b[1]) % p) for a in S for b in S if a != b]


def is_sidon(S, p):
    d = diffs(S, p)
    return len(set(d)) == len(d)


def T_of(S, p):
    D = set(diffs(S, p))
    return [(x, y) for x in range(p) for y in range(p) if (x, y) not in D]


def chi(c, p):
    c %= p
    if c == 0:
        return 0
    return 1 if pow(c, (p - 1) // 2, p) == 1 else -1


def rho(S, u, p):
    z = sum(cmath.exp(2j * math.pi * dot(u, a, p) / p) for a in S)
    return abs(z) ** 2


def allowed(p):
    return set(range(1, (p - 1) // 4 + 1)) | {(p - 1) // 2, p - 1}


def collinear3(S, p):
    for a, b, c in itertools.combinations(S, 3):
        if ((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])) % p == 0:
            return True
    return False


def random_affine(p):
    while True:
        A = [random.randrange(p) for _ in range(4)]
        if (A[0] * A[3] - A[1] * A[2]) % p:
            b = (random.randrange(p), random.randrange(p))
            return A, b


def apply(Ab, S, p):
    A, b = Ab
    return [((A[0] * x + A[1] * y + b[0]) % p, (A[2] * x + A[3] * y + b[1]) % p) for x, y in S]


# ---------------------------------------------------------------- A
def block_A():
    for p in (3, 5, 7, 11):
        n = 0
        for C in itertools.combinations_with_replacement(range(p), p):
            k = kappa(C, p)
            n += 1
            if k is None:
                assert len(set(C)) == 1
            elif k == p - 1:
                assert sorted(C) == list(range(p))
            else:
                assert k <= (p - 1) // 2
            # converse directions
            if len(set(C)) == 1:
                assert k is None
            if sorted(C) == list(range(p)):
                assert k == p - 1
        print(f"A  p={p}: Redei's lemma holds for all {n} multisets")


# ---------------------------------------------------------------- B
def block_B():
    for p in (5, 7, 11, 13):
        for _ in range(30):
            S = random.sample([(x, y) for x in range(p) for y in range(p)], p)
            for u in directions(p):
                mu = [sum(pow(dot(u, a, p), j, p) for a in S) % p for j in range(0, 2 * p)]
                for j in range(1, 2 * p):
                    lhs = sum((-1) ** (j - i) * math.comb(j, i) * mu[i] * mu[j - i] for i in range(1, j)) % p
                    # formal T' = V + p[0] - (S - S); its j-th moment is minus the moment of S - S
                    Fj = (-sum(pow(dot(u, ((a[0] - b[0]) % p, (a[1] - b[1]) % p), p), j, p)
                               for a in S for b in S)) % p
                    assert lhs == (-Fj) % p
        print(f"B  p={p}: difference identity (formal form) on 30 random p-sets, all directions, j < 2p")


# ---------------------------------------------------------------- C
def check_sidon_pset(S, p):
    """All claims of Theorem 1, Proposition 3.1 and Theorem 2 for a Sidon p-set that is a parabola."""
    assert len(set(S)) == p and is_sidon(S, p)
    T = T_of(S, p)
    assert len(T) == p and (0, 0) in T
    assert set(T) == {((-x) % p, (-y) % p) for x, y in T}
    types = {"a": 0, "b": 0, "c": 0}
    for u in directions(p):
        pS = [dot(u, a, p) for a in S]
        pT = [dot(u, t, p) for t in T]
        kS, kT = kappa(pS, p), kappa(pT, p)
        assert kS in allowed(p)
        # Lemma 1 with the true T
        for j in range(1, 2 * p):
            mu = [sum(pow(v, i, p) for v in pS) % p for i in range(j + 1)]
            lhs = sum((-1) ** (j - i) * math.comb(j, i) * mu[i] * mu[j - i] for i in range(1, j)) % p
            assert lhs == (-sum(pow(v, j, p) for v in pT)) % p
        if kS == p - 1 and sorted(pS) == list(range(p)):
            types["a"] += 1
            assert all(v == 0 for v in pT) and kT is None
            for t in range(1, p):
                assert rho(S, (t * u[0] % p, t * u[1] % p), p) < 1e-7
        elif kS == (p - 1) // 2:
            types["b"] += 1
            assert sorted(pT) == list(range(p)) and kT == p - 1
            for t in range(1, p):
                assert abs(rho(S, (t * u[0] % p, t * u[1] % p), p) - p) < 1e-7
            n = [pS.count(c) for c in range(p)]
            hits = [(c0, e) for c0 in range(p) for e in (1, -1)
                    if all(n[c] == 1 + e * chi(c - c0, p) for c in range(p))]
            assert len(hits) == 1
            assert max(n) <= 2
        else:
            types["c"] += 1
            k = kS
            assert k <= (p - 1) // 4 and kT == 2 * k
            F2k = sum(pow(v, 2 * k, p) for v in pT) % p
            muk = sum(pow(v, k, p) for v in pS) % p
            assert F2k == (-(-1) ** k * math.comb(2 * k, k) * muk * muk) % p
    # Theorem 2 for a parabola
    assert types == {"a": 1, "b": p, "c": 0}
    xs = {t[0] for t in T}
    assert any(all(dot(u, t, p) == 0 for t in T) for u in directions(p))          # T is a line
    for i in range(0, (p - 1) // 2):
        for j in range(0, (p - 1) // 2 - i):
            if i + j >= 1:
                assert sum(pow(a[0], i, p) * pow(a[1], j, p) for a in S) % p == 0   # moments of degree < (p-1)/2
    for x in range(p):
        for y in range(p):
            if (x, y) != (0, 0):
                assert rho(S, (x, y), p) < p + 1e-7
    assert not collinear3(S, p)
    return types


def block_C():
    for p in (3, 5, 7, 11, 13, 17):
        base = [(t, t * t % p) for t in range(p)]
        check_sidon_pset(base, p)
        reps = 20 if p <= 13 else 5
        for _ in range(reps):
            check_sidon_pset(apply(random_affine(p), base, p), p)
        print(f"C  p={p}: parabola and {reps} random affine images: Theorem 1, Prop. 3.1, Theorem 2 items all hold")


# ---------------------------------------------------------------- D
def block_D():
    # D1: a p-set that is not Sidon with kappa in the excluded range.
    for p, e in ((7, 3), (13, 3)):
        S = [(pow(t, e, p), t) for t in range(p)]
        assert not is_sidon(S, p)
        k = kappa([a[0] for a in S], p)
        assert k not in allowed(p) and k <= (p - 1) // 2
        print(f"D1 p={p}: S = {{(t^{e}, t)}} is not Sidon and kappa_S((1,0)) = {k} lies in the excluded range")
    p = 11
    found = None
    for _ in range(200000):
        C = [random.randrange(p) for _ in range(p)]
        k = kappa(C, p)
        if k in (3, 4):
            # realise C as first coordinates of p distinct points
            S = [(c, i) for i, c in enumerate(C)]
            found = (S, k)
            break
    assert found is not None and not is_sidon(found[0], 11)
    print(f"D1 p=11: a random p-set (not Sidon) with kappa_S((1,0)) = {found[1]} in the excluded range")
    # D2: an arc of size p that is not a parabola: ellipse minus a point; it is not Sidon.
    for p in (5, 7, 11, 13):
        nonres = next(c for c in range(2, p) if chi(c, p) == -1)
        E = [(x, y) for x in range(p) for y in range(p) if (x * x - nonres * y * y) % p == 1]
        assert len(E) == p + 1
        S = E[1:]
        assert not collinear3(S, p) and not is_sidon(S, p)
        print(f"D2 p={p}: ellipse minus a point is a p-arc but not a Sidon set")
    # D3: graphs of non-quadratic functions have a bijective projection but are not Sidon (p = 5, 7 exhaustive)
    for p in (5, 7):
        cnt_sidon = 0
        for f in itertools.product(range(p), repeat=p):
            if f[0] != 0:
                continue
            S = [(x, f[x]) for x in range(p)]
            if is_sidon(S, p):
                cnt_sidon += 1
                # f must be a quadratic polynomial: third finite difference vanishes, second does not
                d = list(f)
                for _ in range(2):
                    d = [(d[(x + 1) % p] - d[x]) % p for x in range(p)]
                assert len(set(d)) == 1 and d[0] != 0
        assert cnt_sidon == (p - 1) * p     # a x^2 + b x, a != 0
        print(f"D3 p={p}: the Sidon graphs (x, f(x)), f(0) = 0, are exactly the {cnt_sidon} quadratics")
    # D4: for random p-sets the items of Theorem 2 are not equivalent / fail
    p = 7
    bad = 0
    for _ in range(300):
        S = random.sample([(x, y) for x in range(p) for y in range(p)], p)
        if is_sidon(S, p):
            continue
        ks = [kappa([dot(u, a, p) for a in S], p) for u in directions(p)]
        if any(k not in allowed(p) for k in ks):
            bad += 1
    print(f"D4 p=7: {bad} of 300 random p-sets have some kappa outside the allowed set")


# ---------------------------------------------------------------- E
def norm_of(n, p):
    """Norm from Q(zeta_p) of sum_c n[c] zeta^c, computed exactly in Z[x]/(x^p - 1)."""
    prod = [1] + [0] * (p - 1)
    for t in range(1, p):
        conj = [0] * p
        for c in range(p):
            conj[c * t % p] += n[c]
        new = [0] * p
        for i, a in enumerate(prod):
            if a:
                for j, b in enumerate(conj):
                    if b:
                        new[(i + j) % p] += a * b
        prod = new
    # modulo 1 + x + ... + x^(p-1) the product is a rational integer
    assert len(set(prod[1:])) == 1
    return prod[0] - prod[1]


def vp(N, p):
    v = 0
    while N % p == 0:
        N //= p
        v += 1
    return v


def block_E():
    for p in (5, 7, 11, 13):
        if p <= 7:
            it = itertools.combinations_with_replacement(range(p), p)
        else:
            it = (tuple(random.randrange(p) for _ in range(p)) for _ in range(3000))
        cnt = 0
        for C in it:
            n = [C.count(c) for c in range(p)]
            k = kappa(C, p)
            N = norm_of(n, p)
            cnt += 1
            if k is None:
                assert N == p ** (p - 1)
            elif k == p - 1:
                assert N == 0
            else:
                assert N > 0 and vp(N, p) == k
                # sum over t != 0 of |alpha_t|^2 = p * sum n_c^2 - p^2, and AM-GM
                s = p * sum(x * x for x in n) - p * p
                assert N ** 2 <= (s / (p - 1)) ** (p - 1) * (1 + 1e-9)
        print(f"E  p={p}: v_p(Norm) = kappa and the AM-GM bound on {cnt} multisets")


if __name__ == "__main__":
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    print("ALL OK")
    sys.exit(0)
