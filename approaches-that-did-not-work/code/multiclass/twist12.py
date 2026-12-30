# Order 12: 4-nets with class 3 "twisted" along three lines of class 4 (type T5 relation a+b+c = 1_A).
import itertools, random, collections
import numpy as np
from netrel import *
p = 3; n = 12
G = [(z, e1, e2) for z in range(3) for e1 in range(2) for e2 in range(2)]
idx = {g: i for i, g in enumerate(G)}
E = [(a, b) for a in range(2) for b in range(2)]
def eadd(a, b): return (a[0] ^ b[0], a[1] ^ b[1])
# orthomorphisms of E = Z_2^2 fixing 0: multiplication by w or w^2 in F_4 (+ translations)
orthE = []
for perm in itertools.permutations(E):
    th = dict(zip(E, perm))
    if len({eadd(th[e], e) for e in E}) == 4: orthE.append(th)
def build(thE, c, e0, twist=True):
    cls = [[], [], [], []]
    for x in G:
        for y in G:
            ex, ey = (x[1], x[2]), (y[1], y[2])
            ty = ((2 * y[0] + c[ey]) % 3,) + thE[ey]          # theta(y)
            inA = eadd(ex, thE[ey]) == e0
            s3 = ((x[0] + y[0] - (1 if (inA and twist) else 0)) % 3, x[1] ^ y[1], x[2] ^ y[2])
            s4 = ((x[0] + ty[0]) % 3, x[1] ^ ty[1], x[2] ^ ty[2])
            cls[0].append(idx[x]); cls[1].append(idx[y]); cls[2].append(idx[s3]); cls[3].append(idx[s4])
    return [np.array(c_) for c_ in cls]
rng = random.Random(5)
res = collections.Counter(); ex = {}
for trial in range(60):
    thE = rng.choice(orthE); c = {e: rng.randrange(3) for e in E}; e0 = rng.choice(E)
    cls = build(thE, c, e0)
    if not check_net(cls, n): res["not a net"] += 1; continue
    d, e, _ = all_dims(cls, n, p)
    key = tuple((K, d[K] - len(K) + 1, e[K]) for K in sorted(d) if len(K) >= 3)
    res[key] += 1; ex.setdefault(key, (thE, c, e0))
for k, v in res.most_common(): print(v, k)
