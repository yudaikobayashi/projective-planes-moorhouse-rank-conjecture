# Exhaustive p=7: all Sidon 7-point sets in F_7^e containing the frame 0,e_1..e_e (e=2..6).
# Every 7-point set of affine dimension e is affinely equivalent to one of these.
# Test the multiset identity (b) A+A = 3A-A.  Theorem M predicts: holds only for e=2.
import itertools, sys
from collections import Counter
p = 7
def run(e):
    pts = list(itertools.product(range(p), repeat=e))
    idx = {v: i for i, v in enumerate(pts)}
    sub = lambda a, b: idx[tuple((x-y) % p for x, y in zip(a, b))]
    frame = [tuple([0]*e)] + [tuple(1 if i == j else 0 for i in range(e)) for j in range(e)]
    D0 = 0
    for a in frame:
        for b in frame:
            if a != b:
                bit = 1 << sub(a, b); assert not D0 & bit; D0 |= bit
    need = p - len(frame)
    cand = []
    for x in pts:
        if x in frame: continue
        m = 0; ok = True
        for a in frame:
            for bit in (1 << sub(x, a), 1 << sub(a, x)):
                if (m | D0) & bit: ok = False
                m |= bit
        if ok: cand.append((x, m))
    def idb(A):
        L = Counter(tuple((x+y) % p for x, y in zip(a, b)) for a in A for b in A)
        R = Counter(tuple((3*x-y) % p for x, y in zip(a, b)) for a in A for b in A)
        return L == R
    nS = 0; good = []
    def rec(start, chosen, D):
        nonlocal nS
        if len(chosen) == need:
            nS += 1
            A = frame + [c for c in chosen]
            if idb(A): good.append(A)
            return
        for i in range(start, len(cand)):
            x, m = cand[i]
            if D & m: continue
            mm = m; ok = True
            for y in chosen:
                for bit in (1 << sub(x, y), 1 << sub(y, x)):
                    if (D | mm) & bit: ok = False; break
                    mm |= bit
                if not ok: break
            if ok: rec(i+1, chosen+[x], D | mm)
    rec(0, [], D0)
    zs = sum(1 for A in good if all(sum(c) % p == 0 for c in zip(*A)))
    print(f"e={e}: Sidon 7-sets with frame: {nS}; satisfying (b): {len(good)} (of which sum zero: {zs})", flush=True)
    return good
for e in (2, 3, 4, 5, 6):
    g = run(e)
    if e == 2:
        # each should be on a conic with exactly one bijective direction: check it is an affine image of the parabola
        for A in g:
            dirs = [u for u in itertools.product(range(p), repeat=2) if any(u) and len({(u[0]*a[0]+u[1]*a[1]) % p for a in A}) == p]
            print("   ", sorted(A), "bijective directions (projectively):", len(dirs)//(p-1))
