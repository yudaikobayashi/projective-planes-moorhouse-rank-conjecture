# Re-check of theorem_d.md, Proposition 7.5 (the "sum of lines" shape), on small p.
# These p do NOT satisfy p > 8m^4, so this only tests whether the conclusions survive there.
# Builds N from tuples (h_s)_{s in H} (the coset aH is moved to H by scaling x2):
#   N(x) = [m + sum_s (h_s(x1 + s x2) - m)] / p,
# h_s: sum p*m, (h_s mod p) a polynomial of degree <= k-2 (forced by integrality of N for k >= 2, any p),
# hat h_s(c) != 0, |hat h_s(c)|^2 the same for all s in H and invariant under G = <H, -1>.
# Keeps N integer with 0 <= N <= m (up to translation of N). Reports: residues of h_s mod p, whether
# N = sum_s F_s(l_s(x)) (sum of lines), the m_s, and the number of lines counted without multiplicity.
# Usage: python linesum_check.py p m k
import sys, itertools, cmath
sys.setrecursionlimit(10000)

def prim(p):
    for g in range(2, p):
        if all(pow(g, (p-1)//q, p) != 1 for q in range(2, p) if (p-1) % q == 0 and all(q % r for r in range(2, q))):
            return g

def compositions(M, n):
    if n == 1:
        yield (M,); return
    for i in range(M+1):
        for rest in compositions(M-i, n-1):
            yield (i,) + rest

def canon(h):
    p = len(h)
    return max(tuple(h[(y+t) % p] for y in range(p)) for t in range(p))

def main(p, m, k):
    d = (p-1)//k
    g = prim(p)
    H = sorted({pow(g, d*i, p) for i in range(k)})
    G = set(H) | {(-x) % p for x in H}
    z = [cmath.exp(2j*cmath.pi*y/p) for y in range(p)]
    deg = max(k-2, 0)
    shapes = {}
    comps = {}
    polys = itertools.product(range(p), repeat=deg+1) if k >= 2 else [(0,)]
    for coef in polys:
        r = [sum(coef[i]*pow(y, i, p) for i in range(deg+1)) % p for y in range(p)]
        S = sum(r)
        if S > p*m or (p*m - S) % p: continue
        M = (p*m - S)//p
        if M not in comps: comps[M] = list(compositions(M, p))
        for F in comps[M]:
            h = tuple(r[y] + p*F[y] for y in range(p))
            c0 = canon(h)
            if c0 in shapes: continue
            R = [abs(sum(h[y]*z[c*y % p] for y in range(p)))**2 for c in range(1, p)]
            if min(R) < 1e-7: continue
            if any(abs(R[c-1] - R[c*gg % p - 1]) > 1e-6*max(1, R[c-1]) for c in range(1, p) for gg in G): continue
            shapes[c0] = tuple(round(x, 5) for x in R)
    groups = {}
    for sh, R in shapes.items(): groups.setdefault(R, []).append(sh)
    print(f"p={p} m={m} k={k} H={H}: shapes={len(shapes)} groups={len(groups)}", flush=True)
    found = {}
    for R, lst in groups.items():
        for choice in itertools.product(lst, repeat=k):
            # translations: tau_{H[0]} = tau_{H[1]} = 0 (normalize N translation), others free
            for taus in itertools.product(range(p), repeat=max(k-2, 0)):
                tau = [0, 0][:min(k, 2)] + list(taus)
                hs = [[choice[i][(y - tau[i]) % p] for y in range(p)] for i in range(k)]
                ok = True
                N = {}
                for x1 in range(p):
                    for x2 in range(p):
                        num = m + sum(hs[i][(x1 + H[i]*x2) % p] - m for i in range(k))
                        if num % p or num < 0 or num > p*m: ok = False; break
                        N[x1, x2] = num // p
                    if not ok: break
                if not ok: continue
                key = tuple(sorted(N.items()))
                # canonical up to translation of N
                cN = max(tuple(N[(a+u1) % p, (b+u2) % p] for a in range(p) for b in range(p)) for u1 in range(p) for u2 in range(p))
                if cN in found: continue
                res = [sorted({x % p for x in h}) for h in hs]
                const = all(len(rr) == 1 for rr in res)
                linesum = None; ms = None; nlines = None
                if const:
                    Fs = [[(x - min(h))//p for x in h] for h in hs]
                    ms = [sum(Fv) for Fv in Fs]
                    linesum = all(N[x1, x2] == sum(Fs[i][(x1 + H[i]*x2) % p] for i in range(k)) for x1 in range(p) for x2 in range(p))
                    nlines = sum(1 for Fv in Fs for v in Fv if v)
                found[cN] = (res, const, linesum, ms, nlines)
    print(f"  N (mod translation) found: {len(found)}")
    from collections import Counter
    C = Counter((str(v[0]) if not v[1] else 'const', v[2], str(v[3]), v[4]) for v in found.values())
    for kk, c in sorted(C.items(), key=str): print("   residues/const, linesum, m_s, #distinct lines:", kk, "count", c)

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
