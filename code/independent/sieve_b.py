# Control sieve of theorem_u_4p.md §8.6 (one direction, degree k/2), m = 4. Written without reading the author's sieve7.py / cand7.py.
import itertools, math, sys, cmath
import mpmath as mp
mp.mp.dps = 40

def isprime(n):
    return n > 1 and all(n % q for q in range(2, int(n**0.5) + 1))

def gen(p):
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in range(2, p) if (p - 1) % q == 0 and isprime(q)):
            return g

stage1 = []
for p in range(11, 2049):
    if not isprime(p): continue
    for k in range(2, (p - 1) // 2 + 1, 2):
        if (p - 1) % k: continue
        J = k // 2
        if 16 + k * k > 16 * p: continue            # sum N^2 = 16 + k^2 i <= 16p, i >= 1
        # min sum of lifts when each residue used <= J times
        S = sum(r // J for r in range(p))
        if S > 4 * p: continue
        stage1.append((p, k))
print("stage1", len(stage1), stage1)
print("d values", sorted(set((p - 1) // k for p, k in stage1)))

surv = {}
for (p, k) in stage1:
    d = (p - 1) // k; g = gen(p); th = pow(g, k, p)
    H = [pow(g, d * t, p) for t in range(k)]
    eta = [sum(mp.cos(2 * mp.pi * (pow(g, j, p) * h % p) / p) for h in H) for j in range(d)]
    hits = []
    for i in range(1, 16 * (p - 1) // (k * k) + 1):
        if 16 + k * k * i < 4 * p: continue        # sum N^2 >= sum N
        a0 = 16 + k * i
        for b in range(1, p):
            res = [b * pow(th, j, p) % p for j in range(d)]
            # beta_j = res_j + p*t_j, 0<=beta_j<=a0, sum = i p
            base = sum(res)
            if (i * p - base) % p: continue
            T = (i * p - base) // p
            if T < 0: continue
            caps = [(a0 - r) // p if a0 >= r else -1 for r in res]
            if min(caps) < 0: continue
            def rec(j, left, cur):
                if j == d - 1:
                    if left <= caps[j]: yield cur + [left]
                    return
                for t in range(min(left, caps[j]) + 1):
                    yield from rec(j + 1, left - t, cur + [t])
            for ts in rec(0, T, []):
                beta = [res[j] + p * ts[j] for j in range(d)]
                rho = [-p * sum(beta[j] * eta[(j + l) % d] for j in range(d)) for l in range(d)]
                if min(rho) <= 0: continue
                if max(rho) > mp.mpf(16 * p * p) / 3: continue
                M = mp.fprod(rho) / mp.mpf(p) ** (2 * d - 1)
                hits.append((i, b, tuple(beta), int(mp.nint(M)), float(abs(M - mp.nint(M)))))
    if hits:
        surv[(p, k)] = hits
print("survivors", len(surv))
for key in sorted(surv):
    h = surv[key]
    print(key, len(h), "maxMerr %.2e" % max(x[4] for x in h), sorted(set((x[0], x[3]) for x in h))[:30])
