# order 20: random mutually orthogonal orthomorphisms of Z_5 x Z_2^2; profile of (k, nonconst dim, e) over F_5
import sys, random, collections, time, pickle
import numpy as np
from netrel import *
from orth12 import group
els, add, neg = group(5); n = 20; p = 5
sub = add[:, neg]
def rand_orth(prev, rng, tries=300000):
    th = [None] * n; used = set(); useds = [set() for _ in range(len(prev) + 1)]
    cnt = [0]
    def rec(k):
        cnt[0] += 1
        if cnt[0] > tries: return False
        if k == n: return True
        cand = list(range(n)); rng.shuffle(cand)
        for v in cand:
            if v in used: continue
            ds = [sub[v, k]] + [sub[v, pr[k]] for pr in prev]
            if any(d in useds[i] for i, d in enumerate(ds)): continue
            used.add(v); th[k] = v
            for i, d in enumerate(ds): useds[i].add(d)
            if rec(k + 1): return True
            used.discard(v)
            for i, d in enumerate(ds): useds[i].discard(d)
        return False
    return th if rec(0) else None
def net_of(thetas):
    x = np.repeat(np.arange(n), n); y = np.tile(np.arange(n), n)
    cls = [x, y, add[x, y]]
    for th in thetas: cls.append(add[x, np.array(th)[y]])
    return cls
def profile(cls):
    d, e, _ = all_dims(cls, n, p)
    prof = collections.Counter()
    for K in d:
        if len(K) >= 3: prof[(len(K), d[K] - (len(K) - 1), e[K])] += 1
    return d, e, tuple(sorted(prof.items()))
if __name__ == "__main__":
    want = int(sys.argv[1]); trials = int(sys.argv[2])
    profs = collections.Counter(); ex = {}; got = collections.Counter()
    t0 = time.time()
    for s in range(trials):
        rng = random.Random(1000 + s); th = []
        while len(th) < want:
            t = rand_orth(th, rng)
            if t is None: break
            th.append(t)
        got[len(th)] += 1
        cls = net_of(th); assert check_net(cls, n)
        d, e, pr = profile(cls); profs[(len(th), pr)] += 1; ex.setdefault((len(th), pr), th)
    print("time", time.time() - t0, "clique sizes", dict(got))
    for pr, c in profs.most_common(): print(c, pr)
    pickle.dump(ex, open("prof20_examples_%d.pkl" % want, "wb"))
