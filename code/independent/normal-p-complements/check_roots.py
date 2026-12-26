"""Exact checks for Lemma CN2 (rows of roots of unity). Pure Python, integers only.
(1) d = 3, p = 7, four rows: the finite case of part (d).
(2) an array of 40 columns with balanced quotients whose four rows of 4th roots of unity are dependent mod 5.
(3) the numerical bounds quoted in the note."""
import itertools
from math import gcd

# (1) columns (1, x2, x3, x4), x_i cube roots of unity mod 7, with 1 + s2 x2 + s3 x3 + s4 x4 = 0.
# Every pair of rows must agree in one third of the columns, so the mean number of agreeing pairs is 2,
# and the pair {1,2} must agree somewhere, but not everywhere.
mu = (1, 2, 4)
for s in itertools.product((1, -1), repeat=3):
    if s.count(-1) == 0 or s.count(-1) in (1, 3) or s.count(-1) == 2:
        C = [(1,) + t for t in itertools.product(mu, repeat=3) if (1 + sum(a * b for a, b in zip(s, t))) % 7 == 0]
        agree = [sum(c[i] == c[j] for i, j in itertools.combinations(range(4), 2)) for c in C]
        sg = (1,) + s
        same = [(i, j) for i, j in itertools.combinations(range(4), 2) if sg[i] == sg[j]]
        if sg.count(1) == 2:
            # mean 2 forces: only columns with exactly two agreeing pairs; those have no agreement inside a sign class
            ok = min(agree) == 2 and all(c[i] != c[j] for c, a in zip(C, agree) if a == 2 for i, j in same)
        else:
            ok = min(agree) > 2 or max(agree) < 2
        print("signs", sg, "agreeing pairs per column:", sorted(set(agree)), "-> impossible:", ok)
        assert ok

# (2) exponent columns (t2,t3,t4), row 1 = 1, multiplicities
S = {(0,0,1):4,(0,1,0):4,(0,2,2):2,(1,0,0):4,(1,2,3):3,(1,3,2):3,(2,0,2):2,(2,1,3):3,(2,2,0):2,(2,3,1):3,(3,1,2):3,(3,2,1):3,(3,3,3):4}
assert sum(S.values()) == 40
rows = [[0] * 40] + [[t[i] for t, w in S.items() for _ in range(w)] for i in range(3)]
for a, b in itertools.combinations(rows, 2):
    q = [(x - y) % 4 for x, y in zip(a, b)]
    assert [q.count(v) for v in range(4)] == [10] * 4
sols = [g for g in (2, 3) if all(sum(pow(g, e, 5) for e in c) % 5 == 0 for c in zip(*rows))]
assert sols
print("40 columns, 4 rows, all quotients balanced, sum of the rows = 0 mod 5 for the root", sols)

# (3) condition of part (c): p^f > r^(r phi/2) / l^(r-1), r = 4
def order(p, d):
    k, x = 1, p % d
    while x != 1: x = x * p % d; k += 1
    return k
primes = [p for p in range(3, 300) if all(p % q for q in range(2, int(p**.5) + 1))]
for d, l, phi in [(2, 2, 1), (3, 3, 2), (4, 2, 2), (5, 5, 4), (8, 2, 4), (9, 3, 6)]:
    B = 4 ** (2 * phi)
    bad = [p for p in primes if p % l and p ** (1 if d == 2 else order(p, d)) * l ** 3 <= B]
    print(f"d={d}: bound {B}/{l**3}; odd primes < 300 not covered:", bad)
