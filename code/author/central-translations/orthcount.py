import time, sys, pickle
from lib import *
name = sys.argv[1]
G = {'A4': alt4, 'D6': lambda: dihedral(6), 'Dic3': None}[name]()
assert G.e == 0
t0 = time.time()
orth = orthomorphisms(G)
print(name, 'orthomorphisms', len(orth), time.time() - t0, flush=True)
A = np.array(orth, dtype=np.int64)
adj = []
for i in range(len(orth)):
    Dm = G.mul[A, G.inv[A[i]][None, :]]
    Dm.sort(axis=1)
    ok = (Dm == np.arange(G.n)[None, :]).all(axis=1)
    adj.append(set(np.nonzero(ok)[0].tolist()))
print('edges', sum(len(a) for a in adj) // 2, time.time() - t0, flush=True)
k3 = []; k4 = []; k5 = 0
for i in range(len(orth)):
    for j in adj[i]:
        if j <= i: continue
        for k in adj[i] & adj[j]:
            if k <= j: continue
            k3.append((i, j, k))
            for l in adj[i] & adj[j] & adj[k]:
                if l <= k: continue
                k4.append((i, j, k, l))
                k5 += len([m for m in adj[i] & adj[j] & adj[k] & adj[l] if m > l])
print('triangles', len(k3), 'K4', len(k4), 'K5', k5, time.time() - t0)
pickle.dump({'orth': orth, 'adj': adj, 'k3': k3, 'k4': k4}, open('orth_%s.pkl' % name, 'wb'))
