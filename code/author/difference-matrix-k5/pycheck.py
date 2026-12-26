# Independent python re-implementation of the k5srch search (no hand-derived formulas: the equations are obtained by
# expanding sum_j f_j(x_j + m) in m with binomials).  Prints the number of accepted partial matrices by depth,
# to be compared with the "ACCEPTED" line of k5srch.   usage: python pycheck.py p type n
import sys, itertools, ctypes
ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)  # Idle priority
from math import comb, factorial
p, typ, n = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
inv = lambda a: pow(a % p, p-2, p)
ns = next(a for a in range(2, p) if all(x*x % p != a for x in range(p)))
m = {2: 5, 1: 4, 0: 4, 3: 3}[typ]
cls = set()
for tail in itertools.product(range(1, p), repeat=m-2):
    cc = [1] + list(tail); cc.append(-sum(cc) % p)
    if cc[-1] == 0: continue
    cls.add(min(tuple(sorted(mu*x % p for x in cc)) for mu in range(1, p)))
cases = []
for a in sorted(cls):
    c = list(a) + [0]*(5-m)
    if typ in (2, 0): cases += [(c, [0]*5, (-k*inv(2)) % p) for k in (0, 1, ns)]
    elif typ == 1: cases.append((c, [0, 0, 0, 0, 1], 0))
    else: cases += [(c, [0, 0, 0, 1, b5], 0) for b5 in range(p)]
# f_j(X) = sum_r coef[j][r] X^r / r!,  r = 0..n.  coef[j][n] = c_j, coef[j][n-1] = b_j known; the rest unknown.
# unknown index: (j, r) for r <= n-2  -> j*(n-1) + r ;  NU = 5*(n-1)
NU = 5*(n-1)
def rows_for(x, c, b):
    out = []
    for i in range(n+1):      # coefficient of m^i / i! :  sum_j sum_{r>=i} coef[j][r] x_j^{r-i}/(r-i)!
        row = [0]*(NU+1)
        for j in range(5):
            for r in range(i, n+1):
                w = pow(x[j], r-i, p) * inv(factorial(r-i)) % p
                if r == n: row[NU] = (row[NU] - c[j]*w) % p
                elif r == n-1: row[NU] = (row[NU] - b[j]*w) % p
                else: row[j*(n-1)+r] = (row[j*(n-1)+r] + w) % p
        out.append(row)
    return out
def add(S, row):
    row = row[:]
    for col in range(NU):
        if row[col] == 0: continue
        if col in S:
            f = row[col]; e = S[col]; row = [(a - f*bb) % p for a, bb in zip(row, e)]
        else:
            iv = inv(row[col]); S[col] = [a*iv % p for a in row]; return True
    return row[NU] == 0
acc = [0]*(p+1)
pairs = list(itertools.combinations(range(5), 2))
def dfs(t, S, used, c, b):
    acc[t] += 1
    if t == p: return
    for x3, x4, x5 in itertools.product(range(p), repeat=3):
        x = [0, (-t) % p, x3, x4, x5]
        v = [(x[i]-x[j]) % p for i, j in pairs]
        if any(v[q] in used[q] for q in range(10)): continue
        S2 = dict(S)
        if not all(add(S2, r) for r in rows_for(x, c, b)): continue
        for q in range(10): used[q].add(v[q])
        dfs(t+1, S2, used, c, b)
        for q in range(10): used[q].discard(v[q])
for c, b, A in cases:
    S = {}
    # prescribed value of sum_j a_j, a_j = coef[j][n-2]
    row = [0]*(NU+1)
    for j in range(5): row[j*(n-1)+(n-2)] = 1
    row[NU] = A; add(S, row)
    dfs(0, S, [set() for _ in range(10)], c, b)
print('p', p, 'type', typ, 'n', n, 'ncases', len(cases), 'ACCEPTED by depth:', *acc)
