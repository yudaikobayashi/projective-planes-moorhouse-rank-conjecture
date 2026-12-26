"""Lemma T (three-term-progression identity) and the two energy identities.

Independent check.  For p-point Sidon sets A in F_p^d (parabola, moment curve,
affine images, random greedy sets) it verifies

  (float, full grid)   sum_u S(u)^2 conj S(2u) = p^(d+1)
  (exact, line by line) sum_lines X = p^(d+1) - p^2
                        sum_lines Y = p^d (2p^2 - p) - p^4
                        sum_lines T = p^3 (p^(d-2) - 1)
where for a direction u with fibre sizes n_j = #{a : u.a = j}
  X = p(E1 - p),  Y = p E2 - p^4,  T = p * sum_{i+j=2l} n_i n_j n_l - p^3.

Usage: python check_identities.py
"""
import itertools
import random
import sys

import numpy as np

PRIMES = [5, 7, 11, 13, 17, 19, 23, 29, 31]


def is_sidon(A, p):
    seen = set()
    for a in A:
        for b in A:
            if a != b:
                g = tuple((x - y) % p for x, y in zip(a, b))
                if g in seen:
                    return False
                seen.add(g)
    return True


def random_sidon(p, d, rng):
    """Random greedy Sidon set with p points in F_p^d (restart until it has p points)."""
    while True:
        A, diffs = [], set()
        tries = 0
        while len(A) < p and tries < 20000:
            tries += 1
            x = tuple(rng.randrange(p) for _ in range(d))
            if x in A:
                continue
            new = set()
            ok = True
            for a in A:
                g = tuple((s - t) % p for s, t in zip(x, a))
                h = tuple((-s) % p for s in g)
                if g in diffs or h in diffs or g in new or h in new:
                    ok = False
                    break
                new.add(g)
                new.add(h)
            if ok:
                A.append(x)
                diffs |= new
        if len(A) == p:
            return A


def random_affine_image(A, p, d, rng):
    while True:
        M = np.array([[rng.randrange(p) for _ in range(d)] for _ in range(d)], dtype=np.int64)
        if round(np.linalg.det(M)) % p != 0:
            break
    t = np.array([rng.randrange(p) for _ in range(d)], dtype=np.int64)
    return [tuple(int(v) for v in (M @ np.array(a) + t) % p) for a in A]


def projective_points(p, d):
    """One nonzero vector on each line through 0 of F_p^d (first nonzero entry 1)."""
    for lead in range(d):
        for rest in itertools.product(range(p), repeat=d - lead - 1):
            yield (0,) * lead + (1,) + rest


def line_sums(A, p, d):
    A_np = np.array(A, dtype=np.int64)
    sx = sy = st = 0
    idx = np.arange(p)
    half = pow(2, -1, p)
    mid = ((idx[:, None] + idx[None, :]) * half) % p  # l with i + j = 2l
    for u in projective_points(p, d):
        vals = (A_np @ np.array(u, dtype=np.int64)) % p
        n = np.bincount(vals, minlength=p).astype(object)
        e1 = sum(int(v) * int(v) for v in n)
        corr = [sum(int(n[j]) * int(n[(j + x) % p]) for j in range(p)) for x in range(p)]
        e2 = sum(c * c for c in corr)
        theta = 0
        for i in range(p):
            if n[i]:
                for j in range(p):
                    if n[j]:
                        theta += int(n[i]) * int(n[j]) * int(n[mid[i, j]])
        sx += p * (e1 - p)
        sy += p * e2 - p ** 4
        st += p * theta - p ** 3
    return sx, sy, st


def grid_sum(A, p, d):
    f = np.zeros((p,) * d)
    for a in A:
        f[a] += 1
    S = np.fft.fftn(f)  # S(-u), harmless: the sum is over all u
    idx = np.indices((p,) * d)
    S2 = S[tuple((2 * idx[k]) % p for k in range(d))]
    return (S * S * np.conj(S2)).sum()


def check(name, A, p, d):
    assert len(set(A)) == p and is_sidon(A, p), name
    sx, sy, st = line_sums(A, p, d)
    ok = (sx == p ** (d + 1) - p ** 2
          and sy == p ** d * (2 * p * p - p) - p ** 4
          and st == p ** (d + 1) - p ** 3)  # = p^3 (p^(d-2) - 1)
    g = None
    if p ** d <= 2_000_000:
        g = grid_sum(A, p, d)
        ok = ok and abs(g - p ** (d + 1)) < 1e-6 * p ** (d + 1)
    print(f"p={p:2d} d={d} {name:22s} sumX,sumY,sumT exact: {'ok' if ok else 'FAIL'}"
          + ("" if g is None else f"  grid sum/p^(d+1) = {g.real / p ** (d + 1):.9f}"))
    return ok


def main():
    rng = random.Random(20261227)
    all_ok = True
    for p in PRIMES:
        par = [(t, t * t % p) for t in range(p)]
        all_ok &= check("parabola", par, p, 2)
        all_ok &= check("parabola, affine image", random_affine_image(par, p, 2, rng), p, 2)
        mom = [(t, t * t % p, t ** 3 % p) for t in range(p)]
        all_ok &= check("moment curve", mom, p, 3)
        all_ok &= check("moment curve, image", random_affine_image(mom, p, 3, rng), p, 3)
        par3 = [(t, t * t % p, 0) for t in range(p)]
        all_ok &= check("parabola inside F_p^3", par3, p, 3)
        for k in range(3):
            all_ok &= check(f"random #{k}", random_sidon(p, 3, rng), p, 3)
        if p <= 19:
            mom4 = [(t, t * t % p, t ** 3 % p, t ** 4 % p) for t in range(p)]
            all_ok &= check("moment curve", mom4, p, 4)
            for k in range(2):
                all_ok &= check(f"random #{k}", random_sidon(p, 4, rng), p, 4)
    print("ALL OK" if all_ok else "SOME CHECK FAILED")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
