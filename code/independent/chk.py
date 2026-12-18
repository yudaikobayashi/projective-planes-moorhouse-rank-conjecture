# Check of notes/nets.md (Lemma 2.1, Prop. 2.4, Remark 2.7) on the nets (x, y, x+y, x+theta(y)) over G = Z_p x Z_2^2.
# Usage: python chk.py p seed N_random N_pi_affine
import random, sys, itertools
import numpy as np
p = int(sys.argv[1]) if len(sys.argv) > 1 else 5
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
E = 4; n = p*E; m = E
def add(a,b): return ((a//E + b//E) % p)*E + ((a%E) ^ (b%E))
def neg(a): return ((-(a//E)) % p)*E + (a%E)
def pi(a): return a//E

def nullspace(M):
    M = M.copy() % p; r, c = M.shape; piv = []; row = 0
    for col in range(c):
        nz = [i for i in range(row, r) if M[i,col]]
        if not nz: continue
        i = nz[0]; M[[row,i]] = M[[i,row]]
        M[row] = (M[row]*pow(int(M[row,col]), p-2, p)) % p
        for k in range(r):
            if k != row and M[k,col]: M[k] = (M[k] - M[k,col]*M[row]) % p
        piv.append(col); row += 1
        if row == r: break
    free = [j for j in range(c) if j not in piv]; B = []
    for f in free:
        v = np.zeros(c, dtype=np.int64); v[f] = 1
        for k, pc in enumerate(piv): v[pc] = (-M[k,f]) % p
        B.append(v)
    return B
def rank(vs):
    if not vs: return 0
    M = np.array(vs, dtype=np.int64); return M.shape[1] - len(nullspace(M.T.copy())) if False else _rank(M)
def _rank(M):
    M = M.copy() % p; r, c = M.shape; row = 0
    for col in range(c):
        nz = [i for i in range(row, r) if M[i,col]]
        if not nz: continue
        i = nz[0]; M[[row,i]] = M[[i,row]]
        M[row] = (M[row]*pow(int(M[row,col]), p-2, p)) % p
        for k in range(r):
            if k != row and M[k,col]: M[k] = (M[k] - M[k,col]*M[row]) % p
        row += 1
        if row == r: break
    return row

pts = [(x,y) for x in range(n) for y in range(n)]
def classes(theta):
    return [lambda x,y: x, lambda x,y: y, lambda x,y: add(x,y), lambda x,y: add(x,theta[y])]
def relspace(cls, K):
    M = np.zeros((len(pts), n*len(K)), dtype=np.int64)
    for r,(x,y) in enumerate(pts):
        for t,i in enumerate(K): M[r, t*n + cls[i](x,y)] = 1
    return nullspace(M)
def const_vecs(k):
    out = []
    for t in range(k-1):
        v = np.zeros(n*k, dtype=np.int64); v[t*n:(t+1)*n] = 1; v[(k-1)*n:] = p-1; out.append(v)
    return out
def analyse(theta):
    cls = classes(theta); K4 = [0,1,2,3]
    d4 = len(relspace(cls, K4)); spec = []; ts = []
    for omit in range(4):
        K3 = [i for i in K4 if i != omit]; B = relspace(cls, K3)
        spec.append(len(B) == 3)
        if len(B) == 3:
            cv = const_vecs(3)
            w = next(b for b in B if _rank(np.array(cv+[b])) == 3)
            comps = [w[t*n:(t+1)*n] for t in range(3)]
            # does each component take every value m times (after removing the constant)?
            bal = all(sorted(np.bincount(c % p, minlength=p).tolist()) == [m]*p for c in comps)
            full = np.zeros(4*n, dtype=np.int64)
            for t,i in enumerate(K3): full[i*n:(i+1)*n] = comps[t]
            ts.append((omit, full, bal))
    typ = None
    if all(spec):
        cv = const_vecs(4); base = _rank(np.array(cv))
        span = _rank(np.array(cv + [t[1] for t in ts])) - base
        if span == 2: typ = 'coherent'
        else:
            zero = [o for o,_,_ in ts if _rank(np.array(cv + [t[1] for t in ts if t[0] != o])) - base == 2]
            typ = 'I' if not zero else 'II_%s' % zero
    return d4, spec, [b for _,_,b in ts], typ

def ortho_random(maxtries=200000):
    G = list(range(n))
    while True:
        th = [None]*n; used = set(); diff = set(); order = G[:]; random.shuffle(order); cnt = [0]
        def dfs(k):
            cnt[0] += 1
            if cnt[0] > maxtries: return False
            if k == n: return True
            y = order[k]; cand = G[:]; random.shuffle(cand)
            for t in cand:
                d = add(t, neg(y))
                if t in used or d in diff: continue
                th[y] = t; used.add(t); diff.add(d)
                if dfs(k+1): return True
                used.discard(t); diff.discard(d)
            th[y] = None; return False
        if dfs(0): return th

def is_ortho(th):
    return len(set(th)) == n and len(set(add(th[y], neg(y)) for y in range(n))) == n

res = {}
N = int(sys.argv[3]) if len(sys.argv) > 3 else 15
for it in range(N):
    th = ortho_random(); assert is_ortho(th)
    lin = len(set((pi(th[y]) - 0) for y in range(n)))
    # is pi o theta = lambda*pi + c ?
    aff = any(all((pi(th[y]) - lam*pi(y) - pi(th[0])) % p == 0 for y in range(n)) for lam in range(p))
    r = analyse(th); print('random', it, r, 'pi-affine', aff, flush=True)
# theta with pi o theta = lam*pi and a non-linear E-part (a different permutation on each layer z)
F4mul = {1:[0,1,2,3], 2:[0,2,3,1], 3:[0,3,1,2]}  # multiplication in F_4 by 1, w, w^2
for it in range(int(sys.argv[4]) if len(sys.argv) > 4 else 6):
    lam = random.choice([l for l in range(2,p)])
    # for each z choose an orthomorphism of E: e -> psi_z(e), multiplication by w or w^2 plus a constant
    th = [None]*n
    for z in range(p):
        mul = random.choice([2,3]); c = random.randrange(4)
        for e in range(4): th[z*E+e] = ((lam*z) % p)*E + (F4mul[mul][e] ^ c)
    ok = is_ortho(th)
    print('pi-affine', it, 'ortho', ok, analyse(th) if ok else '', flush=True)
