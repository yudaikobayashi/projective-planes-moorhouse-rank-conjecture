# Orthomorphisms of G = Z_3 x Z_2 x Z_2 (order 12) and of Z_5 x Z_2 x Z_2 (order 20: only sampled),
# cliques in the orthogonality graph -> nets of order 12 with classes x, y, x+y, x+theta_i(y).
import sys, itertools, pickle, time
import numpy as np

def group(p):
    els = [(a, b, c) for a in range(p) for b in range(2) for c in range(2)]
    idx = {e: i for i, e in enumerate(els)}
    n = len(els)
    add = np.zeros((n, n), dtype=np.int64)
    neg = np.zeros(n, dtype=np.int64)
    for i, (a, b, c) in enumerate(els):
        neg[i] = idx[((-a) % p, b, c)]
        for j, (a2, b2, c2) in enumerate(els):
            add[i, j] = idx[((a + a2) % p, b ^ b2, c ^ c2)]
    return els, add, neg

def orthomorphisms(add, neg):
    n = add.shape[0]
    sub = add[:, neg]  # sub[i,j] = i - j
    res = []
    th = [0] * n
    usedv = [False] * n
    usedd = [False] * n
    usedv[0] = True; usedd[0] = True
    def rec(x):
        if x == n:
            res.append(tuple(th)); return
        for v in range(1, n):
            if usedv[v]: continue
            dd = sub[v, x]
            if usedd[dd]: continue
            usedv[v] = True; usedd[dd] = True; th[x] = v
            rec(x + 1)
            usedv[v] = False; usedd[dd] = False
    rec(1)
    return res

if __name__ == "__main__":
    t0 = time.time()
    els, add, neg = group(3)
    orth = orthomorphisms(add, neg)
    print("orthomorphisms of Z3xZ2xZ2 (theta(0)=0):", len(orth), time.time() - t0, flush=True)
    A = np.array(orth, dtype=np.int64)
    sub = add[:, neg]
    m = len(orth)
    adj = []
    for i in range(m):
        D = sub[A, A[i][None, :]]  # theta_j(x) - theta_i(x)
        D.sort(axis=1)
        ok = (D == np.arange(12)[None, :]).all(axis=1)
        adj.append(np.nonzero(ok)[0])
    deg = [len(a) for a in adj]
    print("edges:", sum(deg) // 2, "time", time.time() - t0, flush=True)
    adjs = [set(a.tolist()) for a in adj]
    # cliques
    tri = 0; k4 = [];
    k3 = []
    for i in range(m):
        for j in adjs[i]:
            if j <= i: continue
            cij = adjs[i] & adjs[j]
            for l in cij:
                if l <= j: continue
                k3.append((i, j, l))
                for q in cij & adjs[l]:
                    if q > l:
                        k4.append((i, j, l, q))
    print("triangles:", len(k3), "4-cliques:", len(k4), flush=True)
    k5 = []
    for (i, j, l, q) in k4:
        for r in adjs[i] & adjs[j] & adjs[l] & adjs[q]:
            if r > q: k5.append((i, j, l, q, r))
    print("5-cliques:", len(k5))
    pickle.dump(dict(els=els, add=add, neg=neg, orth=orth, adj=[a.tolist() for a in adj], k3=k3, k4=k4), open("orth12.pkl", "wb"))
