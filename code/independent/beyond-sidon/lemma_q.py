# Independent check of Lemma Q: relation space of a k-net of prime order p is totally isotropic
# for the standard dot product on F_p^(kp) when p does not divide k-1.
import json, glob, os, sys, itertools, collections
import numpy as np
BASE = sys.argv[1]; TWO = sys.argv[2]

def nullspace_left(M, p):
    # rows v with v M = 0 (mod p); M is r x c
    r, c = M.shape
    A = np.concatenate([M % p, np.eye(r, dtype=np.int64)], axis=1)
    row = 0
    for col in range(c):
        piv = None
        for i in range(row, r):
            if A[i, col] % p: piv = i; break
        if piv is None: continue
        A[[row, piv]] = A[[piv, row]]
        A[row] = (A[row] * pow(int(A[row, col]), -1, p)) % p
        nz = np.nonzero(A[:, col])[0]
        for i in nz:
            if i != row: A[i] = (A[i] - A[i, col] * A[row]) % p
        row += 1
        if row == r: break
    return A[row:, c:] % p

def is_net(pts, p, k):
    if len(pts) != p * p: return False
    for i, j in itertools.combinations(range(k), 2):
        if len({(P[i], P[j]) for P in pts}) != p * p: return False
    return True

def check(pts, p, k):
    M = np.zeros((k * p, p * p), dtype=np.int64)
    for n, P in enumerate(pts):
        for i in range(k): M[i * p + P[i], n] = 1
    B = nullspace_left(M, p)
    assert not ((B @ M) % p).any()
    G = (B @ B.T) % p
    # class sums of every relation
    cs = np.array([[int(b[i*p:(i+1)*p].sum()) % p for i in range(k)] for b in B])
    return B.shape[0], not G.any(), not cs.any()

def subnets(pts, k):
    for S in itertools.combinations(range(k), 4):
        yield S, [tuple(P[i] for i in S) for P in pts]

def load_json(f):
    try: o = json.load(open(f, encoding='utf8'))
    except Exception: return None
    if isinstance(o, dict):
        for key in ('pts', 'points'):
            if key in o: o = o[key]; break
        else: return None
    if isinstance(o, list) and o and isinstance(o[0], list) and len(o[0]) >= 3 and all(isinstance(x, int) for x in o[0]):
        n = len(o); p = int(round(n ** .5))
        if p * p == n and len(o[0]) <= p + 1: return [tuple(P) for P in o]
    return None

def load_mols(f):
    lines = [l.strip() for l in open(f)]
    sq = []; cur = []
    for l in lines:
        if l and all(ch in '0123456789abcdefg' for ch in l): cur.append([int(ch, 36) for ch in l])
        else:
            if cur: sq.append(cur); cur = []
    if cur: sq.append(cur)
    p = len(sq[0])
    return [tuple([r, c] + [s[r][c] for s in sq]) for r in range(p) for c in range(p)]

tot = collections.Counter(); bad = []
def run(name, pts, quiet=False):
    k = len(pts[0]); p = int(round(len(pts) ** .5))
    if not is_net(pts, p, k): tot['not a net'] += 1; return
    for S, sub in ([(tuple(range(k)), pts)] if k == 4 else list(subnets(pts, k)) + [(tuple(range(k)), pts)]):
        kk = len(S)
        dim, iso, cs0 = check(sub, p, kk)
        d = dim - (kk - 1)
        key = ('k=%d p=%d' % (kk, p), 'd=%d' % d, 'isotropic' if iso else 'NOT isotropic', 'class sums 0' if cs0 else 'class sums nonzero')
        tot[key] += 1
        if (kk - 1) % p and not iso: bad.append((name, S))

seen = set()
fs = [TWO] + sorted(glob.glob(os.path.join(BASE, '**', '*.json'), recursive=True))
for f in fs:
    pts = load_json(f)
    if pts is None: continue
    h = hash(tuple(sorted(pts)))
    if h in seen: tot['duplicate file'] += 1; continue
    seen.add(h); run(f, pts)
for f in sorted(glob.glob(os.path.join(BASE, 'bracket', 'data', '*.mols*'))):
    run(f, load_mols(f))
print('== stored nets (4-subnets and full k-nets)')
for k_, v in sorted(tot.items(), key=str): print(' ', k_, v)
print('violations with p not dividing k-1:', bad)

print('== Desarguesian k-nets (classes x, y, x+t*y for t in T), all T up to the stated size')
import random
random.seed(1)
for p in (3, 5, 7, 11, 13):
    res = collections.Counter()
    for k in range(3, p + 2):
        Ts = list(itertools.combinations(range(1, p), k - 2))
        if len(Ts) > 12: Ts = random.sample(Ts, 12)
        for T in Ts:
            pts = [tuple([x, y] + [(x + t * y) % p for t in T]) for x in range(p) for y in range(p)]
            dim, iso, cs0 = check(pts, p, k)
            res[(k, (k - 1) % p == 0, dim - (k - 1), iso)] += 1
    for (k, div, d, iso), n in sorted(res.items()):
        flag = '' if (iso or div) else '   <-- VIOLATION'
        print('  p=%d k=%d p|k-1:%s d=%d isotropic=%s  (%d nets)%s' % (p, k, div, d, iso, n, flag))
