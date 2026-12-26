"""Sets passing the necessary conditions of Theorem R: monomial graphs A = {(x, x^e)} in F_p^2.

usage: python search_candidates.py [pmax_all_exponents] [pmax_sextic]

A is identified with F_p by x; chi(x) = x^e. The scalings x -> t x act on A, so all counts are invariant.
For g != 0, Delta_A(g, h) = #{t : (t+1)^e - t^e = h / g^e}, and Delta_A(0, h) = 0 for h != 0. So
n_k = (p-1) * #{values of P(t) = (t+1)^e - t^e taken exactly k times}.
(i)   sum a = 0, sum a(x)a = 0  <=>  p-1 does not divide e, 2e, e+1 (and p > 3).
(ii)  n_1 = 0;  (iii) n_2 <= p  <=>  no value of P is taken once, at most one value is taken twice.
(iv)  w(x) <= 2 for all x, where w(x) = #{y != x : Delta(x-y) = 2 or R_A(x+y) = 2}; by invariance it is
      enough to test x = 0 and x = 1.
The direct definitions are used as a cross-check for p < 40.
"""
import sys
from collections import Counter

def primes(lo, hi):
    return [q for q in range(lo, hi) if all(q % r for r in range(2, int(q ** 0.5) + 1))]

def w_values(p, pw):
    """w(0), w(1) from the definitions"""
    R = Counter(((c + d) % p, (pw[c] + pw[d]) % p) for c in range(p) for d in range(p))
    D = Counter(((c - d) % p, (pw[c] - pw[d]) % p) for c in range(p) for d in range(p) if c != d)
    out = []
    for x in (0, 1):
        out.append(sum(1 for y in range(p) if y != x and
                       (D[(x - y) % p, (pw[x] - pw[y]) % p] == 2 or R[(x + y) % p, (pw[x] + pw[y]) % p] == 2)))
    return out

def test(p, e, verbose=True):
    cond_i = all(k % (p - 1) for k in (e, 2 * e, e + 1))
    pw = [pow(t, e, p) for t in range(p)]
    vals = Counter((pw[(t + 1) % p] - pw[t]) % p for t in range(p))
    mult = Counter(vals.values())
    if p < 40:
        A = [(x, pw[x]) for x in range(p)]
        D = Counter(((a[0] - b[0]) % p, (a[1] - b[1]) % p) for a in A for b in A if a != b)
        prof = Counter(D.values())
        assert all(prof[k] == (p - 1) * mult[k] for k in set(prof) | set(mult))
        s = [sum(a[0] for a in A) % p, sum(a[1] for a in A) % p, sum(a[0] * a[0] for a in A) % p,
             sum(a[0] * a[1] for a in A) % p, sum(a[1] * a[1] for a in A) % p]
        assert (not any(s)) == cond_i
    if mult[1] == 0 and mult[2] <= 1 and len(vals) > 1:
        w = w_values(p, pw) if cond_i else None
        ok4 = cond_i and max(w) <= 2
        if verbose or ok4:
            print("p=%d e=%d: (i) %s; (ii),(iii) hold, multiplicities of the values of P: %s; w(0), w(1) = %s; (iv) %s" %
                  (p, e, cond_i, sorted(mult.items()), w, ok4 if cond_i else "-"), flush=True)
        return cond_i, ok4
    return None

pmax = int(sys.argv[1]) if len(sys.argv) > 1 else 200
pmax6 = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
res = {}
print("== all exponents 2 <= e <= p-2, primes 5 <= p < %d" % pmax)
for p in primes(5, pmax):
    for e in range(2, p - 1):
        r = test(p, e)
        if r: res[p, e] = r
print("pairs (p, e) with (ii), (iii):", len(res))
print("   with (i)-(iii):", sorted(k for k, v in res.items() if v[0]))
print("   with (i)-(iv): ", sorted(k for k, v in res.items() if v[1]))
print("== sextic and quartic characters e = (p-1)/6, (p-1)/4, primes %d <= p < %d" % (pmax, pmax6))
surv = []
for p in primes(pmax, pmax6):
    for k in (6, 4):
        if (p - 1) % k == 0:
            r = test(p, (p - 1) // k, verbose=False)
            if r and r[1]: surv.append((p, (p - 1) // k))
print("   with (i)-(iv): ", surv)
