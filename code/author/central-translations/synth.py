# Synthetic balanced 4 x 20 arrays over Z_5 (not necessarily from a difference matrix over Z_5 x Z_2^2): degree profile of Lambda_1.
import numpy as np, itertools
from chardec import profile
p = 5
def prof(cols):   # cols: list of 20 points of F_5^4
    cols = np.array(cols) % p
    for i in range(4):
        for l in range(i):
            assert sorted(((cols[:, i] - cols[:, l]) % p).tolist()) == sorted(list(range(p)) * 4)
    rows = [tuple(int(4 * a) for a in cols[:, i]) for i in range(4)]
    return profile(p, rows, (0, 0))
# coherent: line t*(0,1,2,3), each point 4 times
print('coherent', prof([[0, t, 2*t, 3*t] for t in range(5)] * 4))
# two lines in the plane c.x = 0, c = (1,2,3,4), on the conic sum c_i x_i^2 = 0 (x_1 = 0): origin x4, other points x2
pts = [x for x in itertools.product(range(5), repeat=4) if x[0] == 0 and (x[1]*2 + x[2]*3 + x[3]*4) % 5 == 0 and (2*x[1]**2 + 3*x[2]**2 + 4*x[3]**2) % 5 == 0]
print(len(pts), pts)
cols = []
for x in pts: cols += [list(x)] * (4 if x == (0, 0, 0, 0) else 2)
print('two lines', prof(cols))
