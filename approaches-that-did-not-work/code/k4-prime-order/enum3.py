# d = 3, small p (7): Sidon p-sets A in F_p^3 spanning the space, sum 0, with affine frame 0,e1,e2,e3.
# For each: all Sidon sets B (up to translation) with the same difference set; then quadruples (A,B2,B3,B4+c)
# with |Z| = 2p^2-p, and how far the double-net conditions go.
# usage: python enum3.py <p>
import sys, itertools, time
from collections import Counter, defaultdict
p = int(sys.argv[1]); n = p ** 3; t0 = time.time()
def enc(v): return (v[0] % p) + p * (v[1] % p) + p * p * (v[2] % p)
def dec(a): return (a % p, a // p % p, a // (p * p))
def add(a, b): x, y = dec(a), dec(b); return enc((x[0] + y[0], x[1] + y[1], x[2] + y[2]))
def neg(a): x = dec(a); return enc((-x[0], -x[1], -x[2]))
ADD = [[add(a, b) for b in range(n)] for a in range(n)]
NEG = [neg(a) for a in range(n)]
def sub(a, b): return ADD[a][NEG[b]]
def diffs(A):
    D = set()
    for a in A:
        for b in A:
            if a != b:
                d = sub(a, b)
                if d in D: return None
                D.add(d)
    return frozenset(D)
def canon_translate(B): return min(tuple(sorted(sub(b, t) for b in B)) for t in B)
frame = [0, 1, p, p * p]
rest = [c for c in range(n) if c not in frame]
As = []
k = p - 4
for combo in itertools.combinations(rest, k - 1):
    S = frame + list(combo)
    v = [sum(dec(a)[i] for a in S) % p for i in range(3)]
    last = enc((-v[0], -v[1], -v[2]))
    if last in S or last <= combo[-1]: continue
    A = S + [last]
    D = diffs(A)
    if D is not None: As.append((tuple(A), D))
print('p =', p, ' framed Sidon sum-0 spanning p-sets:', len(As), ' t = %.1f' % (time.time() - t0), flush=True)
def partners(D):
    out = set(); Dl = sorted(D)
    def rec(B, lo):
        if len(B) == p:
            if all(sum(dec(b)[i] for b in B) % p == 0 for i in range(3)): out.add(canon_translate(B))
            return
        for ci in range(lo, len(Dl)):
            c = Dl[ci]
            if all(sub(c, b) in D for b in B):
                B.append(c)
                if diffs(B) is not None: rec(B, ci + 1)
                B.pop()
    rec([0], 0)
    return sorted(out)
PAIRS = list(itertools.combinations(range(4), 2))
hist = Counter(); stage = Counter()
for ia, (A1, D) in enumerate(As):
    Bc = partners(D)
    cA = canon_translate(A1); cN = canon_translate([NEG[a] for a in A1])
    extra = [B for B in Bc if B != cA and B != cN]
    hist[(len(Bc), len(extra))] += 1
    if not extra: continue          # all classes are +-translates: Theorem N
    for B2, B3, B4 in itertools.product(Bc, repeat=3):
        M = Counter(ADD[ADD[a][b]][c] for a in A1 for b in B2 for c in B3)
        for c in range(n):
            A4 = [ADD[b][c] for b in B4]
            if sum(M[NEG[a]] for a in A4) != 2 * p * p - p: continue
            stage['|Z| = 2p^2-p'] += 1
            A = [list(A1), list(B2), list(B3), A4]
            idx = defaultdict(list)
            for i3 in range(p):
                for i4 in range(p): idx[ADD[A[2][i3]][A[3][i4]]].append((i3, i4))
            Z = [(i, j, k3, l) for i in range(p) for j in range(p) for (k3, l) in idx.get(NEG[ADD[A[0][i]][A[1][j]]], [])]
            r = {q: Counter((z[q[0]], z[q[1]]) for z in Z) for q in PAIRS}
            if any(len(r[q]) != p * p for q in PAIRS): stage['pairs not covered'] += 1; continue
            if any(max(r[q].values()) > 2 for q in PAIRS): stage['fiber >= 3'] += 1; continue
            stage['DOUBLE-NET CANDIDATE'] += 1
            print('candidate:', [[dec(a) for a in Ai] for Ai in A], flush=True)
    if ia % 2000 == 0: print(ia, dict(hist), dict(stage), ' t = %.1f' % (time.time() - t0), flush=True)
print('(number of translation classes with the same difference set, of which not +-A): count')
for kk, v in sorted(hist.items()): print(kk, v)
print(dict(stage)); print('t = %.1f' % (time.time() - t0))
