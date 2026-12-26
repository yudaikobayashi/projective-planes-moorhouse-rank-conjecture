# Corollary 2 check: 5-net = (4 x p difference-matrix net) + class {l = const} (central translation).
# Brute-force ranks: rank N5 - rank(any 4-subnet) >= p-4, and rank N5 = rank N4 + p - 4.
import sys, random; from netlib2 import *
idle(1500)
def rank5(D, p, omit=None):
    rows = []
    for l in range(p):
        for m in range(p):
            r = []
            for j in range(4):
                if omit == j: continue
                v = [0]*p; v[(m+D[j][l]) % p] = 1; r += v
            if omit != 4:
                v = [0]*p; v[l] = 1; r += v
            rows.append(r)
    return rank_mod(rows, p)
p = int(sys.argv[1]); nmax = int(sys.argv[2]); random.seed(1)
orth = []
def rec(l, sg, uv, ud):
    if l == p: orth.append(tuple(sg)); return
    for v in range(1, p):
        if v in uv or (v-l) % p in ud: continue
        rec(l+1, sg+[v], uv | {v}, ud | {(v-l) % p})
rec(1, [0], {0}, {0})
pairs = [(a, b) for i, a in enumerate(orth) for b in orth[i+1:] if len({(x-y) % p for x, y in zip(a, b)}) == p]
random.shuffle(pairs); bad = 0; n = 0; mins = []
for a, b in pairs[:nmax]:
    D = [[0]*p, list(range(p)), list(a), list(b)]; r5 = rank5(D, p); subs = [rank5(D, p, o) for o in range(5)]
    n += 1; mins.append(min(r5-s for s in subs))
    if min(r5-s for s in subs) < p-4 or r5 != subs[4]+p-4: bad += 1; print('VIOLATION', D)
print('p', p, '4-row matrices', len(pairs), 'tested', n, 'violations', bad, 'min rank difference seen', min(mins), '(bound p-4 =', p-4, ')')
