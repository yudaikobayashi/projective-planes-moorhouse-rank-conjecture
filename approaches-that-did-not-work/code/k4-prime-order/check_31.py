# Checks for sections 8-10 of the working log on 4-nets of prime order (summarized in notes/prime-order-4-nets.md) on a real s = 0, d = 2 net (two-plane type, 3 + 1).
# usage: python check_31.py <net.json> <p>
import json, sys, itertools
from collections import Counter, defaultdict
from netlib import Net
path, p = sys.argv[1], int(sys.argv[2])
pts = [tuple(P) for P in json.load(open(path))]
net = Net(p, [[P[i] for P in pts] for i in range(4)], p); V = net.V0(); d = len(V)
rel = []
for r in V:
    r = r.copy() % p
    c = sum(int(r[i][pts[0][i]]) for i in range(4)) % p
    r[0] = (r[0] - c) % p
    rel.append(r)
A = [[tuple(int(r[i][l]) for r in rel) for l in range(p)] for i in range(4)]
add = lambda x, y: tuple((s + t) % p for s, t in zip(x, y))
sub = lambda x, y: tuple((s - t) % p for s, t in zip(x, y))
mul = lambda k, x: tuple(k * s % p for s in x)
# --- blocks: Z minus U splits into 2 x 2 blocks for each of the three pairings
idx = defaultdict(list)
for c in range(p):
    for e in range(p): idx[add(A[2][c], A[3][e])].append((c, e))
Z = [(a, b, c, e) for a in range(p) for b in range(p) for (c, e) in idx.get(mul(-1, add(A[0][a], A[1][b])), [])]
N = set(pts)
PAIRS = list(itertools.combinations(range(4), 2))
r = {q: Counter((z[q[0]], z[q[1]]) for z in Z) for q in PAIRS}
U = set(z for z in Z if r[(0, 1)][(z[0], z[1])] == 1)
rest = [z for z in Z if z not in U]
for q, qc in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
    blocks = defaultdict(set)
    for z in rest: blocks[add(A[q[0]][z[q[0]]], A[q[1]][z[q[1]]])].add(z)
    ok = all(len(b) == 4 and len(set((z[q[0]], z[q[1]]) for z in b)) == 2 and len(set((z[qc[0]], z[qc[1]]) for z in b)) == 2
             and sum(1 for z in b if z in N) == 2 for b in blocks.values())
    print('pairing', q, qc, ': blocks =', len(blocks), ' all 2x2 with 2 points of N on a diagonal:', ok)
# --- which classes are translates of each other
def canon(S): return min(tuple(sorted(sub(s, t) for s in S)) for t in S)
cn = [canon(Ai) for Ai in A]
print('translation classes of A_1..A_4:', [cn.index(c) for c in cn])
odd = [i for i in range(4) if cn.count(cn[i]) == 1]
if len(odd) == 1:
    o = odd[0]; B = A[(o + 1) % 4]
    print('odd class:', o + 1, '  A_odd is a translate of -3 * A:', canon(A[o]) == canon([mul(-3, b) for b in B]))
    # group ring identity  A*A = A^(3) * A^(-1)
    L = Counter(add(a, b) for a in B for b in B); R = Counter(sub(mul(3, a), b) for a in B for b in B)
    print('multiset A + A == 3A - A:', L == R)
    # centroid design
    T = set()
    for a, b, c in itertools.combinations(B, 3):
        s = add(add(a, b), c)
        if any(mul(3, m) == s for m in B): T.add(frozenset((a, b, c)))
    pc = Counter(frozenset(q) for t in T for q in itertools.combinations(t, 2))
    print('centroid triples:', len(T), ' p(p-1)/3 =', p * (p - 1) // 3, ' every pair in exactly 2:', len(pc) == p * (p - 1) // 2 and set(pc.values()) == {2})
    # value distributions of u.a about a centre: invariance under H = <3, -1>
    H = set([1]);
    while True:
        H2 = set(h * k % p for h in H for k in (3, p - 1, 1))
        if H2 == H: break
        H = H2
    k = next(j for j in range(1, p) if pow(-3, j, p) == 1)
    print('H = <3,-1> has order', len(H), ' ord(-3) =', k)
    kinds = Counter()
    for u in itertools.product(range(p), repeat=d):
        if not any(u): continue
        m = Counter(sum(x * y for x, y in zip(u, a)) % p for a in B)
        if len(m) == p: kinds['bijective'] += 1; continue
        found = None
        for c in range(p):
            if all(m[(c + h * j) % p] == m[(c + j) % p] for j in range(1, p) for h in H): found = 'real (H-invariant about a centre)'
            elif m[c] == 1 and all(m[(c + j) % p] + m[(c - j) % p] == 2 and m[(c + 3 * j) % p] + m[(c + j) % p] == 2 for j in range(1, p)): found = 'imaginary'
            if found: break
        kinds[found] += 1
    print('distribution types over all u != 0:', dict(kinds))
    # moments: sum over A of monomials of degree < k vanish
    bad = 0
    for e in itertools.product(range(k), repeat=d):
        if 0 < sum(e) < k:
            if sum(pow(a[0], e[0], p) * (pow(a[1], e[1], p) if d > 1 else 1) for a in B) % p: bad += 1
    print('nonzero moments of degree < ord(-3):', bad)
