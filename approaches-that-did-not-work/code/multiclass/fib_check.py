# Check of the fibration lemma: N(Kbar x M) = N(Kbar) for Kbar a 4-net of order 7 (x, y, x+y, x+theta(y)), M = 4 classes of AG(2,4), over F_7.
import itertools, random
import numpy as np
from netrel import *
p = 7
# AG(2,4): F_4 = {0,1,w,w+1} as 0..3, add = xor, mul table
mul = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
M = [[], [], [], []]
for a in range(4):
    for b in range(4):
        M[0].append(a); M[1].append(b); M[2].append(a ^ b); M[3].append(a ^ mul[2][b])
def orth7(rng):
    while True:
        th = list(range(7)); rng.shuffle(th)
        if len({(th[y] - y) % 7 for y in range(7)}) == 7: return th
rng = random.Random(3)
seen = set()
for trial in range(400):
    th = orth7(rng)
    Kb = [[], [], [], []]
    for x in range(7):
        for y in range(7):
            Kb[0].append(x); Kb[1].append(y); Kb[2].append((x + y) % 7); Kb[3].append((x + th[y]) % 7)
    db, eb, _ = all_dims(Kb, 7, p)
    key = tuple(db[K] for K in sorted(db))
    if key in seen: continue
    seen.add(key)
    # product
    cls = [[], [], [], []]
    for P in range(49):
        for Q in range(16):
            for i in range(4): cls[i].append(Kb[i][P] * 4 + M[i][Q])
    assert check_net(cls, 28)
    d, e, _ = all_dims(cls, 28, p)
    print("theta", th, "base d:", [db[K] for K in sorted(db) if len(K) >= 3], "product d:", [d[K] for K in sorted(d) if len(K) >= 3], "e(4-net):", eb[(0,1,2,3)], e[(0,1,2,3)])
