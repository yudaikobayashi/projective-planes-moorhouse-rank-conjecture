# Order 12, non-abelian G (A4, D6): every difference-matrix net (rows e, id, clique), direct F_3-ranks,
# top-level stage inequalities (subsets are equivalent to nets in the list, or are 3-nets / 2-nets).
import pickle, sys, time, collections
from lib import *
name = sys.argv[1]; p = 3; n = 12
G = {'A4': alt4, 'D6': lambda: dihedral(6)}[name]()
d = pickle.load(open('orth_%s.pkl' % name, 'rb')); orth = d['orth']
e = tuple([0] * n); ident = tuple(range(n))
cl = [()] + [(i,) for i in range(len(orth))] + [(i, j) for i in range(len(orth)) for j in d['adj'][i] if j > i]
stat = collections.Counter(); viol = 0; t0 = time.time()
for num, c in enumerate(cl):
    rows = [e, ident] + [orth[i] for i in c]
    cls = net_lines(G, rows, True)          # class 0 = inf
    if num % 500 == 0: assert check_net(cls, n)
    k = len(cls)
    dK = dimN(cls, n, p)
    subs = [dimN(cls[:i] + cls[i+1:], n, p) for i in range(k)]
    for i in range(k):
        if dK - subs[i] > k - 1: viol += 1; print('VIOL', c, i, dK, subs[i], flush=True)
    # rows only (no inf), top level
    dR = subs[0]; kr = k - 1
    if kr >= 4:
        for i in range(1, k):
            dd = dimN([cls[j] for j in range(1, k) if j != i], n, p)
            if dR - dd > kr - 1: viol += 1; print('VIOL rows', c, i, dR, dd, flush=True)
    stat[(k, dK, tuple(sorted(subs[1:])), subs[0])] += 1
print(name, 'nets', len(cl), 'violations', viol, time.time() - t0)
for key, v in sorted(stat.items()): print(key, v)
