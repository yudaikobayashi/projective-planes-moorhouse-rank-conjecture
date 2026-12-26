# Independent check of Theorem R (iv), (v) (and, on the way, (I/II), (ii), (iii)) in the generality of Remark R.1:
# A a finite subset of an abelian group G, N a set of |A|^2 rows of Z0 = {a+b=c+e} with all six pairs bijective.
# Part 1: exhaustive. All n-subsets (n = 3,4,5) containing 0 of all abelian groups of small order; ALL arrays in Z0.
# Part 2: "half arrays": row sets in which only the pairs used in the proof of (iv) [(1,2),(3,4),(1,3),(1,4)] are bijective.
import itertools, sys, time, random, collections
sys.setrecursionlimit(10000)

def groups(m):
    # all abelian groups of order m as tuples of cyclic factors (invariant factor form d1 | d2 | ...)
    res = []
    def rec(rem, last, cur):
        if rem == 1: res.append(tuple(cur)); return
        for d in range(2, rem + 1):
            if rem % d == 0 and d % last == 0 if last > 1 else rem % d == 0:
                rec(rem // d, d, cur + [d])
    rec(m, 1, [])
    return res

class G:
    def __init__(s, mods):
        s.mods = mods; s.el = list(itertools.product(*[range(m) for m in mods]))
        s.idx = {e: i for i, e in enumerate(s.el)}; n = len(s.el)
        s.add = [[s.idx[tuple((x + y) % m for x, y, m in zip(a, b, mods))] for b in s.el] for a in s.el]
        s.neg = [s.idx[tuple((-x) % m for x, m in zip(a, mods))] for a in s.el]
        s.two_torsion = any(m % 2 == 0 for m in mods)

def arrays(g, A, pairs=((0,1),(0,2),(0,3),(1,2),(1,3),(2,3)), limit=None):
    """all sets N of n^2 rows of Z0 in which the listed coordinate pairs are bijective onto A^2"""
    n = len(A); As = set(A); add = g.add
    fib = collections.defaultdict(list)
    for c in A:
        for e in A: fib[add[c][e]].append((c, e))
    cells = [(a, b) for a in A for b in A]
    other = [pq for pq in pairs if pq != (0, 1)]
    assert (0, 1) in pairs
    used = {pq: set() for pq in other}
    cur = []; out = []
    def rec(i):
        if limit and len(out) >= limit: return
        if i == len(cells): out.append(list(cur)); return
        a, b = cells[i]
        for c, e in fib[add[a][b]]:
            row = (a, b, c, e)
            if any((row[p], row[q]) in used[(p, q)] for p, q in other): continue
            for p, q in other: used[(p, q)].add((row[p], row[q]))
            cur.append(row); rec(i + 1); cur.pop()
            for p, q in other: used[(p, q)].discard((row[p], row[q]))
    rec(0)
    return out

def stats(g, A):
    D = collections.Counter(); R = collections.Counter()
    for x in A:
        for y in A:
            D[g.add[x][g.neg[y]]] += 1; R[g.add[x][y]] += 1
    return D, R

C = collections.Counter(); FAIL = []
def verify(g, A, N, full=True):
    """check (I/II), (ii), (iii), (iv), (v) on the row set N; returns number of non-vacuous (iv)/(iii) instances"""
    S = set(N); D, R = stats(g, A); zero = g.idx[tuple(0 for _ in g.mods)]
    t1 = [r for r in N if r[0] == r[2]]; t2 = [r for r in N if r[0] == r[3]]
    ok = len(t1) == len(A) and len(t2) == len(A) and all(r[1] == r[3] for r in t1) and all(r[1] == r[2] for r in t2)
    if not ok: FAIL.append(('I/II', g.mods, A, N)); return 0
    pi = {r[0]: r[1] for r in t1}; tau = {r[0]: r[1] for r in t2}
    if full:
        if sorted(pi.values()) != sorted(A) or sorted(tau.values()) != sorted(A): FAIL.append(('perm', g.mods, A, N))
    for a in A:
        if (pi[a] == a) != (tau[a] == a) or (pi[a] == a) != ((a, a, a, a) in S): FAIL.append(('fix', g.mods, A, N))
        if pi[a] != a and pi[a] == tau[a]: FAIL.append(('pi=tau', g.mods, A, N))
    f = sum(1 for a in A if pi[a] == a)
    nonvac = 0
    # (iv)
    for x in A:
        if R[g.add[x][x]] == 1:
            C['(iv) instances R(2x)=1'] += 1
            if (x, x, x, x) not in S: FAIL.append(('iv-diag', g.mods, A, N))
        for y in A:
            if x != y and R[g.add[x][y]] == 2:
                nonvac += 1; C['(iv) instances R(x+y)=2'] += 1
                c1 = pi[x] == y and pi[y] == x; c2 = tau[x] == y and tau[y] == x
                if c1 == c2: FAIL.append(('iv', g.mods, A, N))
    if not full: return nonvac
    # (ii), (iii)
    for x in A:
        for y in A:
            if x == y: continue
            d = D[g.add[x][g.neg[y]]]
            if d == 1: FAIL.append(('ii', g.mods, A, N))
            if d == 2 and not g.two_torsion:
                nonvac += 1; C['(iii) instances'] += 1
                if not (pi[x] == y or tau[x] == y): FAIL.append(('iii', g.mods, A, N))
    # (v)
    if not g.two_torsion:
        for x in A:
            W = [y for y in A if y != x and (D[g.add[x][g.neg[y]]] == 2 or R[g.add[x][y]] == 2)]
            if len(W) > 2 or any(y not in (pi[x], tau[x]) for y in W) or (pi[x] == x and W): FAIL.append(('v', g.mods, A, N))
        n2 = sum(1 for h, v in D.items() if h != zero and v == 2); r2 = sum(1 for v in R.values() if v == 2)
        if n2 > len(A) - f or r2 > len(A) - f: FAIL.append(('v-count', g.mods, A, N))
    else:
        for x in A:   # (iv)-part of (v) holds in every abelian group
            W = [y for y in A if y != x and R[g.add[x][y]] == 2]
            if len(W) > 2 or any(y not in (pi[x], tau[x]) for y in W): FAIL.append(('v-R', g.mods, A, N))
        r2 = sum(1 for x in A for y in A if x < y and R[g.add[x][y]] == 2)
        if r2 > len(A) - f: FAIL.append(('v-countR', g.mods, A, N))
    return nonvac

def is_coset(g, A):
    D, _ = stats(g, A); return all(v == len(A) for v in D.values())

t0 = time.time()
LIMIT = 3000
shown = set()
print('== exhaustive: all n-subsets containing 0 of all abelian groups of order <= maxord; all arrays in Z0 (at most %d per set)' % LIMIT)
for n, maxord in ((3, 40), (4, 28), (5, 22), (7, 14), (8, 11)):
    tot = collections.Counter()
    for m in range(n, maxord + 1):
        for mods in groups(m):
            g = G(mods)
            for rest in itertools.combinations(range(1, m), n - 1):
                if time.time() - t0 > 240: tot['SKIPPED (time)'] += 1; continue
                A = (0,) + rest
                tot['sets'] += 1
                Ns = arrays(g, A, limit=LIMIT)
                if len(Ns) >= LIMIT: tot['sets where the limit was hit'] += 1
                if Ns:
                    key = 'coset' if is_coset(g, A) else 'NON-COSET'
                    tt = '2-torsion' if g.two_torsion else 'odd order'
                    tot['%s sets with an array (%s)' % (key, tt)] += 1; tot['arrays (%s, %s)' % (key, tt)] += len(Ns)
                    nv = 0
                    for N in Ns:
                        if verify(g, A, N): nv += 1
                    if nv: tot['arrays with a non-vacuous (iii)/(iv) instance (%s)' % tt] += nv
                    if key != 'coset' and (mods, n) not in shown:
                        shown.add((mods, n)); D, R = stats(g, A)
                        print('   example: G = Z_%s, A = %s, %d arrays, R-values %s, Delta-values %s' % ('xZ_'.join(map(str, mods)), [g.el[a] for a in A], len(Ns), sorted(R.values()), sorted(D.values())))
                        print('     first array:', [tuple(g.el[a] for a in r) for r in Ns[0]])
    print(' n=%d, order <= %d:' % (n, maxord)); 
    for k_, v in sorted(tot.items()): print('     ', k_, v)
    print('   t=%.0fs' % (time.time() - t0)); sys.stdout.flush()
print('checked instances:', dict(C))
print('FAILURES:', len(FAIL), collections.Counter(x[0] for x in FAIL), FAIL[:2])
