# explore the partner involutions iota_12, iota_13, iota_14 of a Sidon double net (two-plane example)
import json, sys, itertools
from collections import Counter, defaultdict
from netlib import Net
path, p = sys.argv[1], int(sys.argv[2])
pts = [tuple(P) for P in json.load(open(path))]
cl = [[P[i] for P in pts] for i in range(4)]
net = Net(p, cl, p); V = net.V0(); d = len(V)
rel = []
for r in V:
    r = r.copy() % p
    c = sum(int(r[i][pts[0][i]]) for i in range(4)) % p
    r[0] = (r[0] - c) % p
    rel.append(r)
A = [[tuple(int(r[i][l]) for r in rel) for l in range(p)] for i in range(4)]
add = lambda x, y: tuple((s + t) % p for s, t in zip(x, y))
for (i, j) in [(0, 1), (0, 2), (0, 3)]:
    fib = defaultdict(list)
    for P in pts: fib[add(A[i][P[i]], A[j][P[j]])].append(P)
    iota = {}
    for f in fib.values():
        if len(f) == 1: iota[f[0]] = f[0]
        else:
            assert len(f) == 2; iota[f[0]] = f[1]; iota[f[1]] = f[0]
    print('iota_%d%d:' % (i + 1, j + 1), end=' ')
    for k in range(4):
        for l in range(4):
            s = len(set((P[k], iota[P][l]) for P in pts))
            if s == p: print('X%d o iota = X%d;' % (l + 1, k + 1), end=' ')
            elif s == p * p: print('X%d o iota _|_ X%d;' % (l + 1, k + 1), end=' ')
            else: print('(%d,%d):%d;' % (l + 1, k + 1, s), end=' ')
    print()
print('A_i:'); 
for i in range(4): print(sorted(A[i]))
