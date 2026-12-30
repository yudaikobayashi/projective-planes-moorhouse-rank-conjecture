# eps_{2,3} on 2-(23,11,5) designs (n = 6) from several Hadamard matrices of order 24, several normalisations
import numpy as np, random, sys
sys.argv = sys.argv[:1]
from eps import rankp, paley1, paley2, design, gmat
def inter(g1, g2, p):
    k = g1.shape[0] // 2
    assert rankp(g1.T, p) == k and rankp(g2.T, p) == k
    return 2 * k - rankp(np.vstack([g1.T, g2.T]), p)
def psign(pr):
    n = len(pr); seen = [False] * n; cyc = 0
    for i in range(n):
        if not seen[i]:
            cyc += 1; j = i
            while not seen[j]: seen[j] = True; j = pr[j]
    return (n - cyc) % 2
np.random.seed(3)
H12 = paley1(11); H2 = np.array([[1, 1], [1, -1]])
Hs = {"P1_23": paley1(23), "H2xH12": np.kron(H2, H12)}
# a twisted doubling: [[A, B],[A, -B]] with B = signed-permuted transpose of H12
B = H12.T[np.random.permutation(12)][:, np.random.permutation(12)] * np.random.choice([-1, 1], 12)[None, :]
Hs["dbl"] = np.block([[H12, B], [H12, -B]])
B2 = H12[np.random.permutation(12)][:, np.random.permutation(12)] * np.random.choice([-1, 1], 12)[None, :] * np.random.choice([-1, 1], 12)[:, None]
Hs["dbl2"] = np.block([[H12, B2], [H12, -B2]])
Hs["dbl3"] = np.block([[H12.T, B2], [H12.T, -B2]]).T
D = {}
for nm, H in Hs.items():
    for (r, c) in [(0, 0), (3, 7), (13, 20), (22, 5)]:
        D[f"{nm}({r},{c})"] = design(H, r, c)
names = list(D); ref = gmat(D[names[0]])
for nm in names:
    A = D[nm]; out = set(); wd = None
    for t in range(4):
        pr = np.random.permutation(23); sg = psign(pr)
        g2 = gmat(A[pr][:, np.random.permutation(23)])
        d2 = (12 - inter(ref, g2, 2)) % 2; d3 = (12 - inter(ref, g2, 3)) % 2
        out.add(((d2 + sg) % 2, (d3 + sg) % 2))
    # doubly-even check
    g = gmat(A) % 2
    de = all(int(g[:, j].sum()) % 4 == 0 for j in range(24))
    print(nm, "c2,c3 =", sorted(out), "eps =", [(a + b) % 2 for a, b in out], "doubly-even gens:", de)
