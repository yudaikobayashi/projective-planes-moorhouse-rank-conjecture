# Re-check of theorem_d.md, Lemmas 7.2 and 7.3 (valuation of hat h(1) and the lower bound for E), for small p.
# Enumerates all h : F_p -> Z>=0 with sum p*m such that (h mod p) is a polynomial of degree <= k-1
# (equivalently, the moments of order j <= p-k-1 vanish mod p, Lemma 7.1), hat h(c) != 0 for all c != 0,
# and |hat h(c)|^2 invariant under c -> c*g for g in G = <H, -1>, H the subgroup of order k of F_p^*.
# Checks: v_pi(hat h(1)) >= p - k (computed exactly in Z[zeta] = Z[pi]); E = sum (h - m)^2 >= (p-1) p^(1-1/d).
# Usage: python valuation_check.py p m [limit]   (runs every k | p-1 with p^k <= limit, default 10^5)
import sys, itertools, cmath, math
from math import comb

def prim(p):
    for g in range(2, p):
        if all(pow(g, (p-1)//q, p) != 1 for q in range(2, p) if (p-1) % q == 0 and all(q % r for r in range(2, q))):
            return g

def vp(a, p):
    if a == 0: return 10**9
    v = 0
    while a % p == 0: a //= p; v += 1
    return v

def vpi(h, p):
    # element sum h[y] zeta^y in Z[zeta]; reduce to basis zeta^0..zeta^{p-2}; then zeta = 1 + pi
    a = [h[y] - h[p-1] for y in range(p-1)]
    # expand sum a_y (1+pi)^y
    b = [0]*(p-1)
    for y in range(p-1):
        for j in range(y+1):
            b[j] += a[y]*comb(y, j)
    return min((p-1)*vp(b[j], p) + j for j in range(p-1))

def compositions(M, n):
    if n == 1:
        yield (M,); return
    for i in range(M+1):
        for rest in compositions(M-i, n-1):
            yield (i,) + rest

def run(p, m, k):
    d = (p-1)//k
    g = prim(p)
    H = {pow(g, d*i, p) for i in range(k)}
    G = H | {(-x) % p for x in H}
    z = [cmath.exp(2j*cmath.pi*y/p) for y in range(p)]
    bound = (p-1)*p**(1-1/d)
    cnt = 0; minE = None; viol_v = 0; viol_E = 0; minv = None
    comps = {}
    for coef in itertools.product(range(p), repeat=k):
        r = [sum(coef[i]*pow(y, i, p) for i in range(k)) % p for y in range(p)]
        S = sum(r)
        if S > p*m or (p*m - S) % p: continue
        M = (p*m - S)//p
        if M not in comps: comps[M] = list(compositions(M, p))
        for F in comps[M]:
            h = [r[y] + p*F[y] for y in range(p)]
            R = []
            ok = True
            for c in range(1, p):
                v = sum(h[y]*z[c*y % p] for y in range(p))
                R.append(abs(v)**2)
            if min(R) < 1e-7: continue
            for c in range(1, p):
                for gg in G:
                    if abs(R[c-1] - R[c*gg % p - 1]) > 1e-6*max(1, R[c-1]): ok = False; break
                if not ok: break
            if not ok: continue
            # moments (Lemma 7.1)
            for j in range(p-k):
                assert sum(h[y]*pow(y, j, p) for y in range(p)) % p == 0
            cnt += 1
            v = vpi(h, p)
            E = sum((x-m)**2 for x in h)
            if v < p-k: viol_v += 1
            if E < bound - 1e-9: viol_E += 1
            minE = E if minE is None else min(minE, E)
            minv = v if minv is None else min(minv, v)
    print(f"p={p} m={m} k={k} d={d} |G|={len(G)}: h passing={cnt}, min v_pi={minv} (need >= {p-k}), viol_v={viol_v}; "
          f"min E={minE} bound={bound:.2f} viol_E={viol_E}", flush=True)

if __name__ == "__main__":
    p, m = int(sys.argv[1]), int(sys.argv[2])
    for k in range(1, p-1):
        lim = int(sys.argv[3]) if len(sys.argv) > 3 else 10**5
        if (p-1) % k == 0 and p**k <= lim:
            run(p, m, k)
