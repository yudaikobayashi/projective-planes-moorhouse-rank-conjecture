# In the pseudo-model, is the F_p-span of the columns of one class closed under the entrywise product?
import sys, random
from pseudo_model import *
p = int(sys.argv[1]); rng = random.Random(1)
pts, cols, M = plane(p)
for t in range(4):
    r = make_v(p, pts, M, rng)
    if r is None: continue
    v, ls = r
    Mm = modp(reflect(M, v, ls), p)
    out = []
    for c in range(p+1):
        cl = [[Mm[i][c*p + j] for i in range(p*p)] for j in range(p)]           # p vectors of length p^2
        r1 = rank_mod(cl, p)
        sq = [[(a*b) % p for a, b in zip(cl[j], cl[k])] for j in range(p) for k in range(j, p)]
        r2 = rank_mod(cl + sq, p)
        out.append((r1, r2))
    print('trial', t, '(dim C_i, dim(C_i + C_i*C_i)) per class:', out)
