# (E8) on the order-12 group-based 7-nets (G = Z3 x Z2^2) and their subnets
import sys, itertools, collections, time
import numpy as np
from q8 import check
from prof12_z4 import net_of, D, n
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '../multiclass'))
from netrel import incidence
lim = int(sys.argv[1])
k4 = D["k4"]; step = max(1, len(k4) // lim)
t0 = time.time()
res = collections.Counter(); ex = {}
for c in k4[::step][:lim]:
    cls = net_of(c)
    for k in range(3, 8):
        for K in itertools.combinations(range(7), k):
            so, bad, ng = check(incidence(cls, n, K))
            res[(k, so, bad > 0)] += 1
            if bad and (k, so) not in ex: ex[(k, so)] = (c, K)
print("time", round(time.time() - t0, 1))
for key in sorted(res): print(key, res[key])
print("examples", ex)
