"""Check of the finite step of Section 5.5 of notes/order_4p.md (m = 4, 17 <= p <= 131).

For every multiset e = {0, 1, a, b} in F_p, search r != 0 such that
  (ii) p^2 - Q is not a perfect square, Q = sum_{j<k} [r(e_j - e_k)]^2, and
  (i)  every multiset of size 4 homometric to e has an integer lift for r (Lemma 5.6 if it applies,
       otherwise by listing all homometric multisets).
Exact integer arithmetic. Written from the statement, not from the Lean program.
usage: python range4p.py
"""
import math
from itertools import combinations_with_replacement as cwr


def primes(lo, hi):
    return [q for q in range(lo, hi + 1) if q > 1 and all(q % d for d in range(2, math.isqrt(q) + 1))]


def square(x):
    return x >= 0 and math.isqrt(x) ** 2 == x


def diffs(p, e):
    return sorted((x - y) % p for x in e for y in e)


def main():
    for p in primes(17, 131):
        res = lambda x: (x + p // 2) % p - p // 2  # least absolute residue
        by_lemma = by_list = 0
        failed = []
        for a, b in cwr(range(p), 2):
            e = (0, 1, a, b)
            cand = []
            done = False
            for r in range(1, (p + 1) // 2):
                d = [res(r * (e[j] - e[k])) for j in range(4) for k in range(j)]
                if square(p * p - sum(x * x for x in d)):
                    continue
                s = {abs(x) for x in d} | {0}
                if not any(p - x - y in s for x in s for y in s):
                    done = True
                    break
                cand.append(r)
            if done:
                by_lemma += 1
                continue
            D = diffs(p, e)
            hom = [(0,) + t for t in cwr(sorted(set(D)), 3) if diffs(p, (0,) + t) == D]
            lifts = lambda r, f: all(res(r * (x - f[0])) - res(r * (y - f[0])) == res(r * (x - y))
                                     for x in f for y in f)
            if any(all(lifts(r, f) for f in hom) for r in cand):
                by_list += 1
            else:
                failed.append((a, b))
        print(f"p={p}: by Lemma 5.6 {by_lemma}, by listing {by_list}, failed {len(failed)} {failed[:5]}", flush=True)


if __name__ == "__main__":
    main()
