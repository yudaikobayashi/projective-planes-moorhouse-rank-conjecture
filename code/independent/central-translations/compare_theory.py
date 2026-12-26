"""compare_theory.py p  -- compare the statements of the note with direct ranks.

G = Z_p x Z_2^2 (element (z, e) has index 4z + e).  Difference matrices:
  (R)  random ones from `nets4p gen` (3 and 4 rows),
  (L)  linear ones: s_i(z, e) = (lam_i z, mu_i e), lam_i distinct in F_p,
       mu_i distinct in F_4                              [case (d), p >= 5],
  (S)  semi-linear ones: s_i(z, e) = (lam_i z + u_i f(e), mu_i e), f : Z_2^2 -> F_p
       arbitrary; this is a difference matrix for every f, u  [cases (a), (b), (c)],
  (P)  piecewise linear ones: s_i(z, e) = (lam_i(e) z, mu_i e), a vector of four
       distinct slopes for every e; (Q) the same with two special slope vectors
       [case (c) with dim 5, p >= 7],
  (T)  p = 13 only: a 4 x 13 difference matrix D over Z_13 of Theorem B of
       difference-matrix-nets.md, s_i(z, e) = (D_i(z), mu_i e)   [case (c) with dim 5].
For every matrix, d(S) for all sets S of classes comes from `nets4p rank`
(Gaussian elimination on the incidence matrix).  This script computes
independently, by linear algebra mod p on the functions a_i, e_i:
  alpha = dim Aff(K), the zero pattern of Aff(K), dim Lambda_chi(K) for the four
  characters chi, and dim (Lambda_1(K) n P_{p-2}^K),
and checks:
  Lemma CT3.1(c):  d(K) = sum_chi dim Lambda_chi(K),
                   d(K + centre) = sum_{chi != 1} dim Lambda_chi(K) + |K| + dim(Lambda_1(K) n P_{p-2}^K);
  Lemma CT4.1:     Lambda_chi(K) = 0 for chi != 1, |K| <= 4;
  Theorem CT1:     1 <= d(K + centre) - d(K) <= |K|;
  Lemma CT4.2 / Theorem CT2(a):  |K| = 3: d(K) = 2 + s, d(K + centre) = 5 + s;
  Theorem CT3:     |K| = 4: the case (a)-(d) determined by Aff(K) and the value of d(K);
  all stages for all subnets.
"""
import sys
import subprocess
import itertools
import random
import os
import numpy as np

p = int(sys.argv[1])
n = 4 * p
HERE = os.path.dirname(os.path.abspath(__file__))
EXE = os.path.join(HERE, "nets4p.exe" if os.name == "nt" else "nets4p")
F4MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
rng = random.Random(2026 + p)


def rank_mod_p(A):
    A = np.array(A, dtype=np.int64) % p
    r = 0
    rows, cols = A.shape
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c]:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        A[r] = (A[r] * pow(int(A[r, c]), p - 2, p)) % p
        nz = np.nonzero(A[:, c])[0]
        for i in nz:
            if i != r:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        r += 1
        if r == rows:
            break
    return r


def is_dm(rows):
    for s, t in itertools.combinations(rows, 2):
        diffs = {4 * ((s[x] // 4 - t[x] // 4) % p) + ((s[x] % 4) ^ (t[x] % 4)) for x in range(n)}
        if len(diffs) != n:
            return False
    return True


def aff_space(a_rows):
    """basis of Aff = {c : sum c = 0, sum c_i a_i constant}: returns (dim, zero pattern info)"""
    k = len(a_rows)
    # equations: sum c_i = 0 ; sum_i c_i (a_i(x) - a_i(0)) = 0 for all x
    eqs = [[1] * k] + [[(a_rows[i][x] - a_rows[i][0]) % p for i in range(k)] for x in range(1, n)]
    r = rank_mod_p(eqs)
    return k - r


def lambda_dim(a_rows, e_rows, chi, maxdeg):
    """dim of {(phi_i) polynomials of degree <= maxdeg :
       sum_i chi(e_i(x)) phi_i(z - a_i(x)) = 0 for all x, z}   (chi has values +-1)."""
    k = len(a_rows)
    nd = maxdeg + 1
    eqs = []
    for x in range(n):
        for z in range(p):
            row = []
            for i in range(k):
                sgn = 1 if bin(chi & e_rows[i][x]).count("1") % 2 == 0 else -1
                t = (z - a_rows[i][x]) % p
                row.extend((sgn * pow(t, d, p)) % p for d in range(nd))
            eqs.append(row)
    return k * nd - rank_mod_p(eqs)


def matrices():
    mus = [0, 1, 2, 3]
    out = []
    # (R) random
    for nrows, cnt, secs in ((3, 12, 5), (4, 12 if p == 5 else 4, 10 if p == 5 else 60)):
        if p > 7:
            break
        res = subprocess.run([EXE, "gen", "ab", str(p), str(nrows), str(cnt), str(7 * p + nrows), "3000000", str(secs)],
                             capture_output=True, text=True)
        for line in res.stdout.strip().splitlines():
            v = list(map(int, line.split()))
            out.append(("R", [v[i * n:(i + 1) * n] for i in range(nrows)]))
    if p >= 5:
        # (L) linear
        for _ in range(3 if p < 13 else 1):
            lam = rng.sample(range(p), 4)
            out.append(("L", [[4 * ((lam[i] * (x // 4)) % p) + F4MUL[mus[i]][x % 4] for x in range(n)] for i in range(4)]))
        # (S) semi-linear
        for trial in range(14 if p < 13 else 3):
            lam = rng.sample(range(p), 4)
            f = [rng.randrange(p) for _ in range(4)]
            if trial % 3 == 0:
                u = [0, 0, 0, 1]                           # only the fourth row is bent: case (b)
            elif trial % 3 == 1:
                u = [(l * l) % p for l in lam]             # u = lam^2: case (c)
            else:
                u = [rng.randrange(p) for _ in range(4)]   # generic
            if trial >= 9:
                f = [0, 0, 1, 1]                           # f with two values
            out.append(("S", [[4 * ((lam[i] * (x // 4) + u[i] * f[x % 4]) % p) + F4MUL[mus[i]][x % 4] for x in range(n)]
                              for i in range(4)]))
    if p >= 5:
        # (P) piecewise linear: s_i(z, e) = (lam_i(e) z, mu_i e), one slope vector per e
        for trial in range(8 if p < 13 else 2):
            slopes = [rng.sample(range(p), 4) for _ in range(4)]
            if trial % 2:
                slopes[1] = slopes[0]; slopes[3] = slopes[2]
            out.append(("P", [[4 * ((slopes[x % 4][i] * (x // 4)) % p) + F4MUL[mus[i]][x % 4] for x in range(n)]
                              for i in range(4)]))
    if p >= 7:
        # (Q) piecewise linear with the two slope vectors U, V of Theorem B of
        # difference-matrix-nets.md (beta = 2, gamma = 3): both isotropic for the same c
        beta, gamma = 2, 3
        U = [0, (beta + gamma) % p, (1 + gamma) % p, (1 + beta) % p]
        V = [0, (beta + gamma) % p, beta * (1 + gamma) % p, gamma * (1 + beta) % p]
        for split in ((0, 0, 1, 1), (0, 1, 1, 1)):
            slopes = [U if t == 0 else V for t in split]
            out.append(("Q", [[4 * ((slopes[x % 4][i] * (x // 4)) % p) + F4MUL[mus[i]][x % 4] for x in range(n)]
                              for i in range(4)]))
    if p == 13:
        beta, gamma = 3, 4
        Lam = {1, 3, 4, 9, 10, 12}
        U = [0, (beta + gamma) % p, (1 + gamma) % p, (1 + beta) % p]
        V = [0, (beta + gamma) % p, beta * (1 + gamma) % p, gamma * (1 + beta) % p]
        S1 = {0} | Lam
        D = [[(l * (U[j] if l in S1 else V[j])) % p for l in range(p)] for j in range(4)]
        out.append(("T", [[4 * D[i][x // 4] + F4MUL[mus[i]][x % 4] for x in range(n)] for i in range(4)]))
    return out


def main():
    mats = matrices()
    by_rows = {}
    for kind, rows in mats:
        assert is_dm(rows), kind
        by_rows.setdefault(len(rows), []).append((kind, rows))
    problems = 0
    summary = {}
    for nrows, lst in sorted(by_rows.items()):
        inp = "\n".join(" ".join(str(v) for r in rows for v in r) for _, rows in lst) + "\n"
        res = subprocess.run([EXE, "rank", "ab", str(p), str(nrows)], input=inp, capture_output=True, text=True)
        lines = res.stdout.strip().splitlines()
        assert len(lines) == len(lst), res.stderr
        for (kind, rows), line in zip(lst, lines):
            left, viol = line.split("|")
            dl = [0] + list(map(int, left.split()))
            if int(viol) != 0:
                problems += 1
                print("STAGE VIOLATION", kind)
            a = [[v // 4 for v in r] for r in rows]
            e = [[v % 4 for v in r] for r in rows]
            for size in range(1, nrows + 1):
                for K in itertools.combinations(range(nrows), size):
                    S = sum(1 << (1 + i) for i in K)
                    dK, dKc = dl[S], dl[S | 1]
                    aK = [a[i] for i in K]
                    eK = [e[i] for i in K]
                    lam = [lambda_dim(aK, eK, chi, p - 1) for chi in range(4)]
                    lam1_low = lambda_dim(aK, eK, 0, p - 2)
                    ok = True
                    ok &= dK == sum(lam)
                    ok &= dKc == sum(lam[1:]) + size + lam1_low
                    ok &= 1 <= dKc - dK <= size
                    if size <= 4:
                        ok &= lam[1] == lam[2] == lam[3] == 0
                    case = ""
                    if size == 2:
                        ok &= (dK == 1 and dKc == 3)
                    if size == 3:
                        s = aff_space(aK)
                        ok &= s in (0, 1) and dK == 2 + s and dKc == 5 + s
                        case = f"s={s}"
                    if size == 4:
                        alpha = aff_space(aK)
                        trip = [aff_space([aK[j] for j in T]) for T in itertools.combinations(range(4), 3)]
                        ncoll = sum(trip)
                        if alpha == 0:
                            case = "a"; ok &= dK == 3 and ncoll == 0
                        elif alpha == 1 and ncoll == 1:
                            case = "b"; ok &= dK == 4
                        elif alpha == 1 and ncoll == 0:
                            case = "c"; ok &= dK in (4, 5)
                            case += str(dK)
                        elif alpha == 2 and ncoll == 4:
                            case = "d"; ok &= dK == 6 and p >= 5
                        else:
                            ok = False; case = "?"
                        if p >= 5:
                            ok &= dKc == dK + 4
                    key = (kind, size, case, dK, dKc)
                    summary[key] = summary.get(key, 0) + 1
                    if not ok:
                        problems += 1
                        print("MISMATCH", kind, K, case, dK, dKc, lam, lam1_low)
    print(f"p = {p}: {len(mats)} matrices; (kind, |K|, case, d(K), d(K + centre)) : number of row sets")
    for key in sorted(summary):
        print("  ", key, ":", summary[key])
    print("mismatches:", problems)


main()
