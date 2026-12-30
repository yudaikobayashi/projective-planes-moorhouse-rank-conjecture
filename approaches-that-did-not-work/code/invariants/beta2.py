# check: sign det A = (-1)^{rank_2((A+I) on even-weight vectors)} for planes of odd order, any ordering
import numpy as np, glob
from beta import rank2, pg, load
base = "planes/"  # incidence matrices of the non-Desarguesian planes (not included, see code/README.md)
tests = [("PG(2,%d)" % p, pg(p)) for p in (3, 5, 7, 11)] + [("hughes9", np.load(base + "hughes9.npy").astype(np.int64))]
tests += [(f[-16:], load(f)) for f in sorted(glob.glob(base + "hall9_l0_*.txt"))[:8]]
tests += [(f[-17:], load(f)) for f in sorted(glob.glob(base + "hall25_l0_*.txt"))[:6]]
np.random.seed(5); bad = 0
for nm, A in tests:
    N = A.shape[0]
    for t in range(2):
        B = A[np.random.permutation(N)][:, np.random.permutation(N)]
        E = np.zeros((N - 1, N), dtype=np.int64); E[:, 0] = 1; E[np.arange(N - 1), np.arange(1, N)] = 1
        r = rank2((E @ ((B.T + np.eye(N, dtype=np.int64)) % 2)) % 2)
        s = np.linalg.slogdet(B.astype(float))[0]
        ok = (s < 0) == (r % 2 == 1); bad += (not ok)
        print(nm, N, "rank", r, "sign", int(s), "OK" if ok else "FAIL")
print("failures:", bad)
