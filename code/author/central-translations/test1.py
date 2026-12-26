import pickle, numpy as np, random, time
from lib import *
from chardec import *
d = pickle.load(open('../../moorhouse_multiclass_2026-12-26/orth12.pkl','rb'))
G = abelian(3); n = 12; p = 3
assert [tuple(e) for e in d['els']] == G.els
orth = d['orth']; print(type(d['k4'][0]), d['k4'][0], d['k3'][0])
zero = tuple([0]*12); ident = tuple(range(12))
random.seed(1)
t0=time.time()
for trial in range(40):
    c = random.choice(d['k4'])
    rows = [zero, ident] + [orth[i] for i in c]
    k = random.randint(1, 6)
    K = random.sample(rows, k)
    cls = net_lines(G, K, with_inf=False); assert check_net(cls, n)
    cls2 = net_lines(G, K, with_inf=True); assert check_net(cls2, n)
    a, b = dimN(cls, n, p), dimN(cls2, n, p)
    t, w, prof = dims(p, K)
    assert (a, b) == (t, w), (a, b, t, w, prof)
print('ok', time.time()-t0)
c = d['k4'][0]; rows = [zero, ident] + [orth[i] for i in c]
print(dims(p, rows))
