# Lemma D (double net) check on a real s=0, d=2 net (two-plane type, p=13).
# usage: python check_double.py <net.json> <p>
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
    assert all(sum(int(r[i][P[i]]) for i in range(4)) % p == 0 for P in pts)
    rel.append(r)
A = [[tuple(int(r[i][l]) for r in rel) for l in range(p)] for i in range(4)]
print('d =', d, 'injective:', [len(set(a)) == p for a in A])
add = lambda x, y: tuple((s + t) % p for s, t in zip(x, y))
sub = lambda x, y: tuple((s - t) % p for s, t in zip(x, y))
neg = lambda x: tuple((-s) % p for s in x)
zero = tuple([0] * d)
# class sums (Moorhouse Thm 3.4): should be equal constants summing to 0; report
cs = [tuple(sum(a[k] for a in A[i]) % p for k in range(d)) for i in range(4)]
print('class sums:', cs)
D = [Counter(sub(a, b) for a in A[i] for b in A[i] if a is not b) for i in range(4)]
print('Delta equal across classes:', all(D[0] == D[i] for i in range(4)), ' Sidon:', max(D[0].values()) == 1)
idx = defaultdict(list)
for c in range(p):
    for e in range(p):
        idx[add(A[2][c], A[3][e])].append((c, e))
Z = []
for a in range(p):
    for b in range(p):
        for (c, e) in idx.get(neg(add(A[0][a], A[1][b])), []):
            Z.append((a, b, c, e))
N = set(pts); Zs = set(Z)
print('|Z| =', len(Z), ' 2p^2-p =', 2 * p * p - p, ' N subset Z:', N <= Zs)
PAIRS = list(itertools.combinations(range(4), 2))
r = {q: Counter((z[q[0]], z[q[1]]) for z in Z) for q in PAIRS}
print('max pair multiplicity r_ij:', {q: max(r[q].values()) for q in PAIRS})
U = {}
for q in PAIRS:
    U[q] = set(P for P in pts if r[q][(P[q[0]], P[q[1]])] == 1)
print('|U_ij|:', {q: len(U[q]) for q in PAIRS})
print('all U_ij equal:', all(U[q] == U[PAIRS[0]] for q in PAIRS))
U0 = U[PAIRS[0]]
print('U transversal of all 4 classes:', all(len(set(P[i] for P in U0)) == p for i in range(4)))
Np = (Zs - N) | U0
ok = len(Np) == p * p and all(len(set((P[i], P[j]) for P in Np)) == p * p for i, j in PAIRS)
print("N' = (Z minus N) union U is a 4-net:", ok)
# orthogonality claims: L (N) vs L' (N') as squares on X1 x X2 with symbols in X3; M vs M'
L = {(P[0], P[1]): P for P in pts}; Lp = {(P[0], P[1]): P for P in Np}
for (k, kk) in [(2, 2), (3, 3), (2, 3), (3, 2)]:
    s = set((L[c][k], Lp[c][kk]) for c in L)
    print('pairs (class %d of N, class %d of N\') over cells (x,y): distinct = %d of %d' % (k + 1, kk + 1, len(s), p * p))
# relation dimension / cyclic 3-subnets of N'
clp = [[P[i] for P in sorted(Np)] for i in range(4)]
netp = Net(p, clp, p)
print("N': d =", len(netp.V0()), ' cyclic 3-subnets:', [len(netp.V0(sub)) for sub in itertools.combinations(range(4), 3)])
print("N : d =", d, ' cyclic 3-subnets:', [len(net.V0(sub)) for sub in itertools.combinations(range(4), 3)])
