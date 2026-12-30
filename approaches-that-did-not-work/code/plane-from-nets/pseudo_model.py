# p-local pseudo-model of an affine plane of prime order p (one thread, seconds).
# M  = point-line incidence matrix of AG(2,p)  (p^2 x p(p+1), classes = blocks of p columns)
# M' = O M,  O = I - 2 v v^T/(v.v)  a rational reflection with
#      v integer, sum(v) = 0, all line sums of v divisible by p, v_p(v.v) = 1.
# Then M' is p-integral, M'^T M' = M^T M, M' M'^T = pI + J, every class block of M' has row sums 1.
# We compute d'(K) = dim of F_p-relations between the columns of the classes in K, for all K.
import sys, itertools, random
from fractions import Fraction as Fr

def rank_mod(rows, p):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] % p), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], -1, p)
        rows[rk] = [(x*inv) % p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(a - f*b) % p for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def plane(p):
    pts = [(x, y) for x in range(p) for y in range(p)]
    cols = []  # (class, line) ; class p = vertical
    for s in range(p):
        for c in range(p): cols.append((s, c))
    for c in range(p): cols.append((p, c))
    def on(P, col):
        s, c = col
        return (P[0] == c) if s == p else ((P[1] - s*P[0] - c) % p == 0)
    M = [[1 if on(P, col) else 0 for col in cols] for P in pts]
    return pts, cols, M

def profile(Mmod, p):
    n = p; res = {}
    for k in range(1, n+2):
        for K in itertools.combinations(range(n+1), k):
            idx = [c*n + j for c in K for j in range(n)]
            sub = [[row[i] for i in idx] for row in Mmod]
            res[K] = k*n - rank_mod(sub, p)
    return res

def make_v(p, pts, M, rng):
    # random polynomial of degree <= p-2 in x,y : lies in the dual of the line code
    mons = [(a, b) for a in range(p-1) for b in range(p-1) if 1 <= a+b <= p-2]
    co = {m: rng.randrange(p) for m in mons}
    v = [sum(c*pow(x, a, p)*pow(y, b, p) for (a, b), c in co.items()) % p for (x, y) in pts]
    if all(t == 0 for t in v): return None
    s = sum(v); assert s % p == 0
    order = list(range(len(v))); rng.shuffle(order)
    for i in order[: s // p]: v[i] -= p
    assert sum(v) == 0
    for _ in range(50):
        if (sum(t*t for t in v) // p) % p: break
        i, j = rng.sample(range(len(v)), 2)
        v[i] += p; v[j] -= p
    else: return None
    ls = [sum(v[i]*M[i][c] for i in range(len(v))) for c in range(len(M[0]))]
    assert all(t % p == 0 for t in ls)
    return v, ls

def reflect(M, v, ls):
    q = sum(t*t for t in v)
    return [[Fr(M[i][c]) - Fr(2*v[i]*ls[c], q) for c in range(len(M[0]))] for i in range(len(M))]

def check_identities(Mp, M, p):
    n = p; N = len(Mp); C = len(Mp[0])
    for i in range(N):
        for c in range(n+1): assert sum(Mp[i][c*n:(c+1)*n]) == 1          # class sums
    for a in range(C):
        for b in range(a, C):
            g = sum(Mp[i][a]*Mp[i][b] for i in range(N))
            g0 = sum(M[i][a]*M[i][b] for i in range(N)); assert g == g0     # M'^T M' = M^T M
    for i in range(N):
        for j in range(i, N):
            g = sum(x*y for x, y in zip(Mp[i], Mp[j])); assert g == (n+1 if i == j else 1)  # M'M'^T = nI+J
    assert all(x.denominator % p for row in Mp for x in row)               # p-integral
    return max(x.denominator for row in Mp for x in row)

def modp(Mp, p):
    return [[(x.numerator * pow(x.denominator, -1, p)) % p for x in row] for row in Mp]

def summarize(prof, p, tag):
    n = p
    bylev = {}
    for K, d in prof.items():
        bylev.setdefault(len(K), {}).setdefault(d - len(K)*(len(K)-1)//2, 0)
        bylev[len(K)][d - len(K)*(len(K)-1)//2] += 1
    full = tuple(range(n+1)); dual_ok = True
    for K, d in prof.items():
        if 1 <= len(K) <= n:
            Kc = tuple(i for i in full if i not in K)
            if prof[Kc] - d != n*(n+1-2*len(K))//2: dual_ok = False
    print(tag, 'delta distribution by level:', {k: dict(sorted(v.items())) for k, v in sorted(bylev.items())}, 'duality', dual_ok)
    return bylev

if __name__ == '__main__':
    p = int(sys.argv[1]); trials = int(sys.argv[2]); steps = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    rng = random.Random(1)
    pts, cols, M = plane(p)
    summarize(profile(M, p), p, 'AG(2,%d)' % p)
    for t in range(trials):
        cur = [[Fr(x) for x in row] for row in M]; ok = True
        for s in range(steps):
            # v must have p-divisible line sums w.r.t. the true plane; reflections commute with nothing,
            # so for steps>1 we reflect the current matrix in a vector that works for it:
            # use v' = O_prev...O_1 v0 scaled?  simpler: only steps=1 is exact here.
            r = make_v(p, pts, M, rng)
            if r is None: ok = False; break
            v, ls = r
            if s == 0:
                cur = reflect(M, v, ls)
            else:
                # line sums of v w.r.t. current matrix
                ls2 = [sum(v[i]*cur[i][c] for i in range(len(v))) for c in range(len(cur[0]))]
                if not all((x.numerator % p == 0) and (x.denominator % p) for x in ls2): ok = False; break
                q = sum(x*x for x in v)
                cur = [[cur[i][c] - Fr(2*v[i])*ls2[c]/q for c in range(len(cur[0]))] for i in range(len(cur))]
        if not ok: print('trial', t, 'skipped'); continue
        den = check_identities(cur, M, p)
        zero_one = all(x in (0, 1) for row in cur for x in row)
        prof = profile(modp(cur, p), p)
        summarize(prof, p, 'trial %d (max denominator %d, 0/1 matrix: %s)' % (t, den, zero_one))
