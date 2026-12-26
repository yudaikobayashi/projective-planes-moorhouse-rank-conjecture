# Independent brute force: all 5 x p difference matrices over Z_p (normalised), direct p-rank of the net
# and of every 4-subnet.  Checks rank(N5)-rank(N4) >= p-4 for all 5 subnets.  usage: python vbf.py p
import sys, ctypes, itertools, time
import numpy as np
ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
p = int(sys.argv[1]); t0 = time.time()
# orthomorphism-type rows: sigma(0)=0, sigma bijective, sigma - id bijective
rows = []
def rec(i, sig, used, usedd):
    if i == p:
        rows.append(tuple(sig)); return
    for v in range(p):
        if not used >> v & 1:
            d = (v - i) % p
            if not usedd >> d & 1:
                sig.append(v); rec(i + 1, sig, used | 1 << v, usedd | 1 << d); sig.pop()
rec(1, [0], 1, 1)
n = len(rows); print("rows", n, flush=True)
R = np.array(rows, dtype=np.int64)
def compat(i):
    d = (R - R[i]) % p            # n x p
    s = np.sort(d, axis=1)
    return np.all(s == np.arange(p), axis=1)
adj = [set(np.nonzero(compat(i))[0].tolist()) for i in range(n)]
def rank_mod(M):
    M = M.copy() % p; r = 0; nr, nc = M.shape
    for c in range(nc):
        piv = None
        for i in range(r, nr):
            if M[i, c]: piv = i; break
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        M[r] = M[r] * pow(int(M[r, c]), p - 2, p) % p
        nz = np.nonzero(M[:, c])[0]
        for i in nz:
            if i != r: M[i] = (M[i] - M[i, c] * M[r]) % p
        r += 1
        if r == nr: break
    return r
def ranks(D):
    k = len(D)
    # lines x points incidence, lines (j,v), points (l,m)
    M = np.zeros((k * p, p * p), dtype=np.int64)
    for j in range(k):
        for l in range(p):
            for m in range(p):
                M[j * p + (m + D[j][l]) % p, l * p + m] = 1
    full = rank_mod(M)
    subs = []
    for j in range(k):
        idx = [r for r in range(k * p) if r // p != j]
        subs.append(rank_mod(M[idx]))
    return full, subs
cnt = 0; viol = 0; hist = {}
zero = tuple([0] * p); ident = tuple(range(p))
for a in range(n):
    for b in adj[a]:
        if b <= a: continue
        for c in adj[a] & adj[b]:
            if c <= b: continue
            cnt += 1
            D = [zero, ident, rows[a], rows[b], rows[c]]
            full, subs = ranks(D)
            diffs = tuple(sorted(full - s for s in subs))
            hist[(full, diffs)] = hist.get((full, diffs), 0) + 1
            if min(diffs) < p - 4:
                viol += 1; print("VIOLATION", D, full, subs, flush=True)
print("p", p, "matrices", cnt, "violations", viol, "sec", round(time.time() - t0, 1))
for k_, v in sorted(hist.items()): print(" rank5", k_[0], "rank5-rank4 (sorted)", k_[1], "count", v)
