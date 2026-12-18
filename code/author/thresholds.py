# notes/thresholds.md (Sec. 9): thresholds for Theorem D.
# (*) excluded (Theorem 9.5): multiplicity type = partition of m with r+1 >= 2 parts; the base point y_0 carries the largest part,
#   g_1..g_r are the other parts. Ellipsoid sum_{j>=1} g_j x_j^2 < R^2 with R^2 = m(1-1/sqrt3)/(2 pi^2); lattice Z^r + Z theta (covolume 1/p).
#   Minkowski: p > 2^r sqrt(prod g_j)/(omega_r R^r).  Hermite: p > sqrt(prod g_j) (gamma_r/R^2)^(r/2)
#   (gamma_r: classical exact values for r <= 8; for r >= 9 Blichfeldt's upper bound, used only for m >= 10).
# Independent type (Theorem 9.4): max over k | m, k >= 2, of m M (m-M) (k even) or m^3 + m M (m-M) (k odd), M = m/k, and m^2.
# Usage: python thresholds.py   (prints the table for m = 2..20)
import math
from math import gamma, pi, sqrt
G = {1: 1, 2: 4/3, 3: 2, 4: 4, 5: 8, 6: 64/3, 7: 64, 8: 256}   # gamma_r^r
def herm_pow(r):  # an upper bound for gamma_r^(r/2)
    if r in G: return sqrt(G[r])
    return ((2/pi)**(r/2))*gamma(2+r/2)       # Blichfeldt: gamma_r <= (2/pi) Gamma(2+r/2)^(2/r)
def parts(n, mx):
    if n == 0: yield (); return
    for a in range(min(n, mx), 0, -1):
        for rest in parts(n-a, a): yield (a,)+rest
def indep(m):
    best = 0
    for k in range(2, m+1):
        if m % k: continue
        M = m//k
        t = m*M*(m-M) if k % 2 == 0 else m**3+m*M*(m-M)
        best = max(best, max(t, m*m))
    return best
print("m  Mink(sets) Mink(max,shape)  Herm(sets) Herm(max,shape)  indep  7^(m-1)")
for m in range(2, 21):
    R2 = m*(1-1/sqrt(3))/(2*pi*pi); bm = (0, None); bh = (0, None)
    for pt in parts(m, m):
        if len(pt) < 2: continue
        r = len(pt)-1; pr = sqrt(math.prod(pt[1:]))
        om = pi**(r/2)/gamma(r/2+1)
        vm = 2**r*pr/(om*R2**(r/2)); vh = pr*herm_pow(r)/R2**(r/2)
        if vm > bm[0]: bm = (vm, pt)
        if vh > bh[0]: bh = (vh, pt)
    r = m-1; om = pi**(r/2)/gamma(r/2+1)
    print(m, "%.1f" % (2**r/(om*R2**(r/2))), "%.1f" % bm[0], bm[1], "%.1f" % (herm_pow(r)/R2**(r/2)), "%.1f" % bh[0], bh[1], indep(m), 7**(m-1))
