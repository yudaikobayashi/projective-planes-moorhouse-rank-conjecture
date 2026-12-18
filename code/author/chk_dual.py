# Control (notes/codes.md, Theorem 1.3): in AG(2,p) count d(K) = dim{(f_i)_{i in K}: sum f_i(l_i(P)) = 0}
# and check d(K) = C(k,2) and the duality d(K^c) - d(K) = n(n+1-2k)/2.
import itertools, random, sys
def rank_mod(rows, p):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0])
    for c in range(ncol):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][c] % p: piv = i; break
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], p-2, p)
        rows[rk] = [(x*inv) % p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(a - f*b) % p for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk
for p in (3, 5, 7):
    n = p
    pts = [(x, y) for x in range(p) for y in range(p)]
    # parallel classes: slope m = 0..p-1 (y - m x = c) and infinity (x = c)
    def line_index(cl, P):
        x, y = P
        return x if cl == p else (y - cl*x) % p
    random.seed(1); ok = True
    Ks = [list(range(k)) for k in range(0, n+2)] + [sorted(random.sample(range(n+1), random.randint(0, n+1))) for _ in range(12)]
    for K in Ks:
        def d(K):
            if not K: return 0
            rows = []
            for P in pts:
                r = [0]*(len(K)*n)
                for a, cl in enumerate(K): r[a*n + line_index(cl, P)] = 1
                rows.append(r)
            return len(K)*n - rank_mod(rows, p)
        k = len(K); Kc = [c for c in range(n+1) if c not in K]
        dk, dkc = d(K), d(Kc)
        good = (dk == k*(k-1)//2) and (2*(dkc - dk) == n*(n+1-2*k))
        ok &= good
        if not good: print("NG", p, K, dk, dkc)
    print("p =", p, "all ok" if ok else "FAIL", "sets:", len(Ks))
