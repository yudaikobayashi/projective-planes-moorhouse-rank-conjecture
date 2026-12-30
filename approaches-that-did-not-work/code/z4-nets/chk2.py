# Group 3-nets: d_R vs 2 + log4|Hom(G,Z4)|, d_2 vs 2 + a. Lemma F on a product net; Prop T (no transversal).
import itertools
import numpy as np
from chk import dR, dp, ag_classes

def cyc(n): return list(range(n)), lambda a, b: (a + b) % n
def prod(G, H):
    (eg, mg), (eh, mh) = G, H
    els = [(a, b) for a in eg for b in eh]
    return els, lambda x, y: (mg(x[0], y[0]), mh(x[1], y[1]))
def perm_group(gens):
    idt = tuple(range(len(gens[0]))); els = {idt}; fr = [idt]
    comp = lambda p, q: tuple(p[q[i]] for i in range(len(q)))
    while fr:
        nf = []
        for x in fr:
            for g in gens:
                y = comp(g, x)
                if y not in els: els.add(y); nf.append(y)
        fr = nf
    return sorted(els), comp
def dic3():
    els = [(i, j) for i in range(6) for j in range(2)]
    def m(x, y):
        (i, j), (k, l) = x, y
        if j == 0: return ((i + k) % 6, l)
        if l == 0: return ((i - k) % 6, 1)
        return ((i - k + 3) % 6, 0)
    return els, m
def dihedral(n):  # order 2n
    r = tuple((i + 1) % n for i in range(n)); s = tuple((-i) % n for i in range(n))
    return perm_group([r, s])

def three_net(G):
    els, m = G; idx = {e: i for i, e in enumerate(els)}; n = len(els)
    x = np.repeat(np.arange(n), n); y = np.tile(np.arange(n), n)
    z = np.array([idx[m(els[a], els[b])] for a, b in zip(x, y)])
    return [x, y, z], n

# (name, group, log4|Hom(G,Z4)| from the known abelianisation, a = dim Hom(G,F2))
A4 = perm_group([(1, 2, 0, 3), (1, 0, 3, 2)])
CASES = [("Z4", cyc(4), 1.0, 1), ("Z2^2", prod(cyc(2), cyc(2)), 1.0, 2), ("Z2xZ4", prod(cyc(2), cyc(4)), 1.5, 2),
         ("D4", dihedral(4), 1.0, 2), ("Z12", cyc(12), 1.0, 1), ("Z3xZ2^2", prod(cyc(3), prod(cyc(2), cyc(2))), 1.0, 2),
         ("A4", A4, 0.0, 0), ("Dic3", dic3(), 1.0, 1), ("D6", dihedral(6), 1.0, 2), ("Z6", cyc(6), 0.5, 1),
         ("S3", dihedral(3), 0.5, 1), ("Z20", cyc(20), 1.0, 1), ("D10", dihedral(10), 1.0, 2)]

def has_transversal(cls, n, K):
    # point index = r*n + c with class 0 = r ; choose one point per class-0 line
    pts_by_row = [[P for P in range(n * n) if cls[K[0]][P] == r] for r in range(n)]
    used = [0] * len(K)
    def dfs(r):
        if r == n: return True
        for P in pts_by_row[r]:
            bits = [1 << int(cls[i][P]) for i in K[1:]]
            if all(not (used[t + 1] & b) for t, b in enumerate(bits)):
                for t, b in enumerate(bits): used[t + 1] |= b
                if dfs(r + 1): return True
                for t, b in enumerate(bits): used[t + 1] ^= b
        return False
    return dfs(0)

if __name__ == "__main__":
    for name, G, h4, a in CASES:
        cls, n = three_net(G)
        r = dR(cls, n, (0, 1, 2)); d2 = dp(cls, n, (0, 1, 2), 2)
        tr = has_transversal(cls, n, (0, 1, 2)) if n <= 12 else None
        print(f"{name:8s} n={n:2d}: d_R={r} (2+log4|Hom|={2 + h4}), 2+a/2={2 + a / 2}, d_2={d2} (2+a={2 + a}), transversal={tr}")
    # Lemma F: product of the 4 classes of AG(2,3) and 4 classes of AG(2,4)
    c3, c4 = ag_classes(3), ag_classes(4)
    pts = [(P, Q) for P in range(9) for Q in range(16)]
    cls = [np.array([c3[i][P] * 4 + c4[i][Q] for P, Q in pts]) for i in range(4)]
    n = 12
    for k in range(1, 5):
        for K in itertools.combinations(range(4), k):
            print("product", K, "d_3 =", dp(cls, n, K, 3), " base AG(2,3) d_3 =", dp(c3, 3, K, 3), " d_R =", dR(cls, n, K))
    print("product 4-net has a transversal:", has_transversal(cls, n, (0, 1, 2, 3)))
