# h-level enumeration for small p: one-direction distributions h (sum 4p) with
#  deg(h mod p) <= k-2, nonconstant, autocorrelation H-invariant (= R H-invariant),
#  k*E <= 16p(p-1) and k*E/p + 16 >= 4p, max R(c) <= 16p^2/3 (Bessel).
# Reports degree distribution (Lemma 7.1), F-types for j=0, the §8.6 relations for j=k/2,
# and the top-degree test of Prop. 8.2: choose one h per s in H (common R) with sum_s f_s(x1+s x2) == const mod p.
import itertools, sys, numpy as np
from collections import defaultdict, Counter
p = int(sys.argv[1]); ks = [int(a) for a in sys.argv[2:]]
def isprime(n): return all(n % q for q in range(2, n))
g = next(x for x in range(2, p) if all(pow(x, (p-1)//q, p) != 1 for q in range(2, p) if (p-1) % q == 0 and isprime(q)))
Y = np.arange(p)
def polyvals(coef):
    v = np.zeros(p, dtype=np.int64)
    for e, c in enumerate(coef): v = (v + c * pow_table[e]) % p
    return v
pow_table = [np.array([pow(int(y), e, p) for y in Y], dtype=np.int64) for e in range(p)]
def interp_deg(vals):
    # degree of the polynomial function vals: F_p -> F_p (via finite differences)
    a = [int(x) % p for x in vals]
    deg = -1
    # coefficients via Lagrange: c_e = -sum_y vals(y) y^{p-1-e} for e>=1 ; c_0 = vals(0)
    for e in range(p-1, 0, -1):
        c = (-sum(a[y] * pow(y, p-1-e, p) for y in range(p))) % p
        if c: return e
    return 0
def lead(vals, e):
    a = [int(x) % p for x in vals]
    return (-sum(a[y] * pow(y, p-1-e, p) for y in range(p))) % p
def compositions(r, n):
    if n == 1: yield (r,); return
    for t in range(r + 1):
        for rest in compositions(r - t, n - 1): yield (t,) + rest
zeta = np.exp(2j*np.pi*np.arange(p)/p)
for k in ks:
    d = (p-1)//k; H = sorted(pow(g, d*t, p) for t in range(k))
    maxdeg = k - 2
    found = []
    for coef in itertools.product(range(p), repeat=maxdeg+1):
        v = polyvals(coef)
        S = int(v.sum())
        if S > 4*p or (4*p - S) % p: continue
        r = (4*p - S)//p
        for comp in compositions(r, p):
            h = v + p*np.array(comp)
            if h.min() == h.max(): continue
            A = [int(np.dot(h, np.roll(h, -u))) for u in range(p)]
            if any(A[(hh*u) % p] != A[u] for hh in H for u in range(1, p)): continue
            E = int(((h-4)**2).sum())
            if k*E > 16*p*(p-1) or k*E + 16*p < 4*p*p: continue
            hc = np.fft.fft(h.astype(float))
            R = np.abs(hc)**2
            if R[1:].max() > 16*p*p/3 + 1e-6: continue
            found.append((tuple(int(x) for x in h), tuple(A), E, R))
    print(f"p={p} k={k} d={d}: h found {len(found)}")
    degs = Counter(); bydeg = defaultdict(list)
    for (h, A, E, R) in found:
        j = interp_deg(h); degs[j] += 1; bydeg[j].append((h, A, E, R))
    print("  degree distribution", dict(degs), " Lemma 8.1 allows:", {0, k//2} if k % 2 == 0 else {0})
    for (h, A, E, R) in bydeg.get(0, []):
        F = sorted((x - min(h))//p for x in h if x > min(h))
        pass
    if 0 in bydeg:
        print("  j=0 F-types:", Counter(tuple(sorted([(x - min(h))//p for x in h if x > min(h)], reverse=True)) for (h, A, E, R) in bydeg[0]))
    if k % 2 == 0 and k//2 in bydeg:
        J = k//2; bad = 0; IM = set()
        for (h, A, E, R) in bydeg[J]:
            ok = all(a % p == 0 for a in A)
            al = [a//p for a in A]
            # alpha == c0 + c1 u^k mod p, degree exactly k
            dg = interp_deg([x % p for x in al])
            i, rem = divmod(E, p*k)
            ok = ok and dg == k and rem == 0 and al[0] == 16 + k*i
            if not ok: bad += 1
            rhos = [R[pow(g, l, p)] for l in range(d)]
            M = np.prod(rhos)/float(p)**(2*d-1)
            IM.add((i, int(round(M))))
        print(f"  j=k/2: {len(bydeg[J])} h, relation failures {bad}, (i,M) set {sorted(IM)}")
        # top-degree test (Prop. 8.2): group by autocorrelation class (R common), need one h per s in H with
        # sum_s lead_s * (x1+s x2)^J == 0 i.e. sum_s lead_s s^i = 0 for i=0..J
        classes = defaultdict(list)
        for (h, A, E, R) in bydeg[J]:
            classes[A].append(lead(h, J))
        sols = 0
        for A, leads in classes.items():
            L = sorted(set(leads))
            # leads are ±a for a fixed a? check
            sq = set((x*x) % p for x in L)
            if len(L) > 4: print("  class with many leads", len(L)); continue
            for choice in itertools.product(L, repeat=k):
                if all(sum(choice[t]*pow(H[t], i, p) for t in range(k)) % p == 0 for i in range(J+1)):
                    sols += 1
        print(f"  top-degree test: autocorr classes {len(classes)}, lead^2 values per class {[len(set((x*x)%p for x in set(l))) for l in classes.values()][:10]}, tuples satisfying top-degree identity: {sols}")
