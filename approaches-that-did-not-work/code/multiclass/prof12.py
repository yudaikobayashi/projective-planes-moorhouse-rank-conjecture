import pickle, sys, collections, time
import numpy as np
from netrel import *
D = pickle.load(open("orth12.pkl","rb"))
add = D["add"]; orth = D["orth"]; n = 12; p = 3
def net_of(clique):
    x = np.repeat(np.arange(n), n); y = np.tile(np.arange(n), n)
    cls = [x, y, add[x, y]]
    for t in clique:
        th = np.array(orth[t]); cls.append(add[x, th[y]])
    return cls
def profile(cls):
    d, e, _ = all_dims(cls, n, p)
    prof = collections.Counter()
    for K in d:
        if len(K) >= 3:
            prof[(len(K), d[K] - (len(K) - 1), e[K])] += 1
    return d, e, tuple(sorted(prof.items()))
if __name__ == "__main__":
    which = sys.argv[1]; lim = int(sys.argv[2])
    cl = D[which]
    step = max(1, len(cl) // lim)
    profs = collections.Counter(); ex = {}
    t0 = time.time()
    for c in cl[::step]:
        cls = net_of(c)
        d, e, pr = profile(cls)
        profs[pr] += 1; ex.setdefault(pr, c)
    print("time", time.time() - t0)
    for pr, cnt in profs.most_common():
        print(cnt, "example", ex[pr])
        print("   (k, nonconst dim, e): count ->", pr)
