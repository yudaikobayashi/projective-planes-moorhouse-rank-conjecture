# Check of the net version of Lemma 2.2(a) (2026-12-27; independent re-implementation).
# For a net of order n with p || n, a class i and disjoint nonempty sets J, J' of other classes:
#   W_i(J) _|_ W_i(J'),  W_i(J) = { g_i : g a relation of the subnet J + {i} }.
import itertools, random
import numpy as np
def nullspace(M, p):
    M = M.copy() % p; rows, cols = M.shape; piv = []; r = 0
    for c in range(cols):
        nz = [i for i in range(r, rows) if M[i, c]]
        if not nz: continue
        i = nz[0]
        if i != r: M[[r, i]] = M[[i, r]]
        M[r] = M[r] * pow(int(M[r, c]), -1, p) % p
        col = M[:, c].copy(); col[r] = 0
        M = (M - np.outer(col, M[r])) % p
        piv.append(c); r += 1
        if r == rows: break
    free = [c for c in range(cols) if c not in piv]
    B = np.zeros((len(free), cols), dtype=np.int64)
    for t, f in enumerate(free):
        B[t, f] = 1
        for s, c in enumerate(piv): B[t, c] = (-M[s, f]) % p
    return B
def W(classes, n, p, i, J):
    K = [i] + list(J); N = len(classes[0])
    M = np.zeros((N, len(K) * n), dtype=np.int64)       # points x lines
    for t, c in enumerate(K): M[np.arange(N), t * n + np.array(classes[c])] = 1
    B = nullspace(M, p)                                  # relations: functions on lines summing to 0 at each point
    return B[:, :n]
def rk(A, p): return A.shape[1] - len(nullspace(A, p)) if A.size else 0
def test(name, classes, n, p):
    k = len(classes); N = len(classes[0])
    for a, b in itertools.combinations(range(k), 2):
        assert len(set(zip(classes[a], classes[b]))) == N == n * n, "not a net"
    tot = bad = nontriv = 0; cache = {}
    def w(i, J):
        if (i, J) not in cache: cache[(i, J)] = W(classes, n, p, i, J)
        return cache[(i, J)]
    for i in range(k):
        oth = [c for c in range(k) if c != i]
        for r in range(1, len(oth)):
            for J in itertools.combinations(oth, r):
                rest = [c for c in oth if c not in J]
                for r2 in range(1, len(rest) + 1):
                    for J2 in itertools.combinations(rest, r2):
                        if J > J2: continue
                        A, B = w(i, J), w(i, J2); tot += 1
                        nontriv += (rk(A, p) > 1 and rk(B, p) > 1)
                        bad += bool(np.any((A @ B.T) % p))
    print("%-28s n=%d p=%d k=%d: pairs (i,J,J') %d, both with nonconstant elements %d, NOT orthogonal %d" % (name, n, p, k, tot, nontriv, bad), flush=True)
# GF(4) = {0,1,w,w+1} as 0,1,2,3
def a4(x, y): return x ^ y
def m4(x, y):
    if x == 0 or y == 0: return 0
    return [1, 2, 3][([1, 2, 3].index(x) + [1, 2, 3].index(y)) % 3]
def group_net(q, lams, oms):
    pts = [((a, u), (b, v)) for a in range(q) for u in range(4) for b in range(q) for v in range(4)]
    cl = [[x[0] * 4 + x[1] for x, y in pts], [y[0] * 4 + y[1] for x, y in pts]]
    for l, o in zip(lams, oms): cl.append([((x[0] + l * y[0]) % q) * 4 + a4(x[1], m4(o, y[1])) for x, y in pts])
    return cl
test("Z3 x F4 4-net (order 12)", group_net(3, [1, 2], [1, 2]), 12, 3)
test("Z5 x F4 5-net (order 20)", group_net(5, [1, 2, 3], [1, 2, 3]), 20, 5)
test("Z7 x F4 5-net (order 28)", group_net(7, [1, 3, 5], [1, 2, 3]), 28, 7)
# control with p^2 | n: 7 classes of AG(2,9), p = 3.  GF(9) = F_3[i], i^2 = -1, element a+bi <-> 3a+b... (a,b)
def a9(x, y): return ((x // 3 + y // 3) % 3) * 3 + (x % 3 + y % 3) % 3
def m9(x, y):
    a, b, c, d = x // 3, x % 3, y // 3, y % 3
    return ((a * c - b * d) % 3) * 3 + (a * d + b * c) % 3
pts = [(x, y) for x in range(9) for y in range(9)]
cls9 = [[x for x, y in pts]] + [[a9(y, m9(m, x)) for x, y in pts] for m in range(9)]
random.seed(5)
for t in range(3):
    K = random.sample(range(10), 7)
    test("AG(2,9) 7 classes %s (control)" % sorted(K), [cls9[c] for c in K], 9, 3)
