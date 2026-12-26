"""Theorem S: search for counterexamples and checks on examples.

(I)  A + A = (-mu)A + (-nu)A + c   as multisets.

1. Parabola {(t, t^2)}, p = 5..31, all (mu, nu), all c: (I) holds iff (mu, nu) = (-1, -1)
   and c = 0, or mu + nu = -2, chi(mu nu) = 1 and c = 0.  For the pairs where it holds, the
   centre c(u) and the sign character xi_u of part (b) are computed from the fibres.
2. Exhaustive, p = 5 and p = 7: every Sidon p-point set in F_p^e containing 0, e_1, ..., e_e
   (e = 2, ..., p - 1; every p-point set of affine dimension e is affinely equivalent to
   one of these), every pair mu <= nu other than (-1, -1), every c.
3. Non-vacuity of part (a): a Sidon set in F_13^4 with 3A = A.

Usage: python search_s.py            (about one minute; needs numba)
"""
import sys

import numpy as np
from numba import njit


def chi(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


# ---------------------------------------------------------------- generic test of (I)
def sums_multiset(A, B, p, shift=None):
    d = len(A[0])
    cnt = {}
    for a in A:
        for b in B:
            s = tuple((a[k] + b[k] + (shift[k] if shift else 0)) % p for k in range(d))
            cnt[s] = cnt.get(s, 0) + 1
    return cnt


def scal(l, A, p):
    return [tuple(l * x % p for x in a) for a in A]


def identity_shifts(A, mu, nu, p):
    """All c with A + A = (-mu)A + (-nu)A + c."""
    lhs = sums_multiset(A, A, p)
    rhs0 = sums_multiset(scal(-mu, A, p), scal(-nu, A, p), p)
    d = len(A[0])
    # 2a_0 has multiplicity 1 on the left, so c = 2a_0 - x for a point x of multiplicity 1
    a0 = A[0]
    out = []
    for x, m in rhs0.items():
        if m == 1:
            c = tuple((2 * a0[k] - x[k]) % p for k in range(d))
            if sums_multiset(scal(-mu, A, p), scal(-nu, A, p), p, c) == lhs:
                out.append(c)
    return out


def part1():
    ok = True
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        A = [(t, t * t % p) for t in range(p)]
        n_hold = 0
        for mu in range(1, p):
            for nu in range(1, p):
                cs = identity_shifts(A, mu, nu, p)
                trivial = (mu == p - 1 and nu == p - 1)
                expect = trivial or ((mu + nu + 2) % p == 0 and chi(mu * nu, p) == 1)
                if expect:
                    ok &= (cs == [(0, 0)])
                    n_hold += 1
                    if not trivial:
                        ok &= check_b_structure(A, mu, nu, p)
                else:
                    ok &= (cs == [])
        print(f"parabola p={p:2d}: (I) holds for {n_hold} ordered pairs (incl. (-1,-1)), always c = 0;"
              f" criterion mu+nu=-2 & chi(mu nu)=1: {'ok' if ok else 'FAIL'}")
    return ok


def check_b_structure(A, mu, nu, p):
    """Part (b) on an example: for every u with S(u) != 0 find the unique centre c(u) and
    check the fibre symmetries n_{hj} = n_j or e_{hj} = xi(h) e_j for h = -mu, -nu."""
    for u in [(0, 1)] + [(1, y) for y in range(p)]:
        fib = [0] * p
        for a in A:
            fib[(u[0] * a[0] + u[1] * a[1]) % p] += 1
        if all(v == 1 for v in fib):
            continue  # S(u) = 0
        found = []
        for c in range(p):
            n = [fib[(c + j) % p] for j in range(p)]
            for eps in (1, -1):
                good = True
                for h in ((-mu) % p, (-nu) % p):
                    for j in range(p):
                        if eps == 1 and n[h * j % p] != n[j]:
                            good = False
                        if eps == -1 and (n[h * j % p] - 1) != -(n[j] - 1):
                            good = False
                if good:
                    found.append((c, eps))
        if len(found) != 1:
            return False
    return True


# ---------------------------------------------------------------- exhaustive search
@njit(cache=True)
def _search(p, e, pairs, stats):
    npts = p ** e
    coords = np.zeros((npts, e), dtype=np.int64)
    for i in range(npts):
        x = i
        for k in range(e):
            coords[i, k] = x % p
            x //= p
    pw = np.zeros(e, dtype=np.int64)
    pw[0] = 1
    for k in range(1, e):
        pw[k] = pw[k - 1] * p

    def enc_diff(i, j):
        s = 0
        for k in range(e):
            s += ((coords[i, k] - coords[j, k]) % p) * pw[k]
        return s

    A = np.zeros(p, dtype=np.int64)
    used = np.zeros(npts, dtype=np.uint8)
    # base points 0, e_1, ..., e_e
    A[0] = 0
    for k in range(e):
        A[k + 1] = pw[k]
    m0 = e + 1
    for i in range(m0):
        for j in range(m0):
            if i != j:
                g = enc_diff(A[i], A[j])
                if used[g]:
                    return -1
                used[g] = 1
    npairs = pairs.shape[0]
    cntL = np.zeros(npts, dtype=np.int64)
    cntR = np.zeros(npts, dtype=np.int64)
    sl = np.zeros(p * p, dtype=np.int64)
    sr = np.zeros(p * p, dtype=np.int64)
    nsets = 0
    hits = 0
    nxt = np.zeros(p + 1, dtype=np.int64)
    m = m0
    nxt[m] = 1
    added = np.zeros((p, 2 * p), dtype=np.int64)
    nadded = np.zeros(p, dtype=np.int64)
    while True:
        if m == p:
            nsets += 1
            # test (I) for all pairs
            idx = 0
            for i in range(p):
                for j in range(p):
                    s = 0
                    for k in range(e):
                        s += ((coords[A[i], k] + coords[A[j], k]) % p) * pw[k]
                    sl[idx] = s
                    idx += 1
                    cntL[s] += 1
            for q in range(npairs):
                a = (-pairs[q, 0]) % p
                b = (-pairs[q, 1]) % p
                idx = 0
                for i in range(p):
                    for j in range(p):
                        s = 0
                        for k in range(e):
                            s += ((a * coords[A[i], k] + b * coords[A[j], k]) % p) * pw[k]
                        sr[idx] = s
                        idx += 1
                        cntR[s] += 1
                # 2 a_0 = 0 has multiplicity 1 on the left: c = -x, x of multiplicity 1 on the right
                for t in range(p * p):
                    x = sr[t]
                    if cntR[x] == 1:
                        good = True
                        for r in range(p * p):
                            y = sr[r]
                            s = 0
                            for k in range(e):
                                s += ((coords[y, k] - coords[x, k]) % p) * pw[k]
                            if cntL[s] != cntR[y]:
                                good = False
                                break
                        if good:
                            hits += 1
                            if hits <= stats.shape[0]:
                                stats[hits - 1, 0] = pairs[q, 0]
                                stats[hits - 1, 1] = pairs[q, 1]
                                stats[hits - 1, 2] = x  # c = -x
                                for i in range(p):
                                    stats[hits - 1, 3 + i] = A[i]
                for t in range(p * p):
                    cntR[sr[t]] = 0
            for t in range(p * p):
                cntL[sl[t]] = 0
            # backtrack
            m -= 1
            if m < m0:
                break
            for t in range(nadded[m]):
                used[added[m, t]] = 0
            continue
        x = nxt[m]
        placed = False
        while x < npts:
            # try to add x at position m
            good = True
            cnt = 0
            for i in range(m):
                if A[i] == x:
                    good = False
                    break
                g = enc_diff(x, A[i])
                h = enc_diff(A[i], x)
                if used[g] or used[h]:
                    good = False
                    break
                used[g] = 1
                used[h] = 1
                added[m, cnt] = g
                added[m, cnt + 1] = h
                cnt += 2
            if good:
                A[m] = x
                nadded[m] = cnt
                nxt[m] = x + 1
                m += 1
                if m < p:
                    nxt[m] = x + 1
                placed = True
                break
            for t in range(cnt):
                used[added[m, t]] = 0
            x += 1
        if not placed:
            m -= 1
            if m < m0:
                break
            for t in range(nadded[m]):
                used[added[m, t]] = 0
    stats[stats.shape[0] - 1, 0] = hits
    return nsets


def part2():
    ok = True
    for p in (5, 7):
        pairs = np.array([(mu, nu) for mu in range(1, p) for nu in range(mu, p)
                          if (mu, nu) != (p - 1, p - 1)], dtype=np.int64)
        for e in range(2, p):
            stats = np.zeros((64, 3 + p), dtype=np.int64)
            nsets = _search(p, e, pairs, stats)
            hits = int(stats[-1, 0])
            desc = []
            for r in range(min(hits, 63)):
                mu, nu, x = (int(v) for v in stats[r, :3])
                desc.append((mu, nu, "c=0" if x == 0 else "c!=0"))
            summary = sorted(set(desc))
            print(f"p={p} e={e}: {nsets} Sidon sets through 0, e_1..e_e; "
                  f"{len(pairs)} pairs; solutions of (I): {hits} {summary}")
            if p == 5:
                ok &= (hits == 0)
            if p == 7:
                ok &= (hits == (5 if e == 2 else 0)) and all(t == (1, 4, "c=0") for t in summary)
    return ok


def part3():
    p = 13
    A = [(0, 0, 0, 0)]
    for k in range(4):
        for l in (1, 3, 9):
            v = [0, 0, 0, 0]
            v[k] = l
            A.append(tuple(v))
    diffs = set()
    sidon = True
    for a in A:
        for b in A:
            if a != b:
                g = tuple((x - y) % p for x, y in zip(a, b))
                sidon &= g not in diffs
                diffs.add(g)
    inv = sorted(scal(3, A, p)) == sorted(A)
    res = {(mu, nu): identity_shifts(A, mu, nu, p) for mu in range(1, p) for nu in range(1, p)}
    hold = sorted(k for k, v in res.items() if v)
    print(f"F_13^4 example: Sidon={sidon}, 3A=A: {inv}; (I) holds exactly for (mu, nu) in {hold}")
    expect = sorted((mu, nu) for mu in (12, 10, 4) for nu in (12, 10, 4))
    return sidon and inv and hold == expect and all(res[k] == [(0, 0, 0, 0)] for k in hold)


def main():
    ok = part1()
    ok &= part2()
    ok &= part3()
    print("ALL OK" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
