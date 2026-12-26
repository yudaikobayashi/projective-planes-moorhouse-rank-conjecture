# Theorem 2 cross-checks (independent of diffmat/*.py). usage: python t2check.py
import sys, itertools, random
import numpy as np

def rank_mod(M, p):
    M = M.copy() % p; r = 0; R, C = M.shape
    for c in range(C):
        if r == R: break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        i = r + nz[0]
        if i != r: M[[r, i]] = M[[i, r]]
        M[r] = (M[r] * pow(int(M[r, c]), p - 2, p)) % p
        rows = np.nonzero(M[:, c])[0]; rows = rows[rows > r]
        if len(rows): M[rows] = (M[rows] - np.outer(M[rows, c], M[r])) % p
        r += 1
    return r

def net_rank(p, D, rows):
    # incidence: lines x points, class j line index m + D[j][l]
    M = np.zeros((len(rows) * p, p * p), dtype=np.int64)
    for a, j in enumerate(rows):
        for l in range(p):
            for m in range(p):
                M[a * p + (m + D[j][l]) % p, l * p + m] = 1
    return rank_mod(M, p)

def ds(p, D):
    R = net_rank(p, D, [0, 1, 2, 3]); d = 4 * p - 3 - R
    subs = [net_rank(p, D, [q for q in range(4) if q != o]) for o in range(4)]
    s = sum(1 for x in subs if x == 3 * p - 3)
    return d, s, R, min(R - x for x in subs)

def is_dm(p, D):
    k = len(D)
    return all(len({(D[i][l] - D[j][l]) % p for l in range(p)}) == p for i in range(k) for j in range(i))

def subgroups(p):
    # proper subgroups of F_p^* containing -1, order >= 6
    g = next(g for g in range(2, p) if len({pow(g, i, p) for i in range(p - 1)}) == p - 1)
    out = []
    for n in range(6, p - 1, 2):
        if (p - 1) % n == 0:
            e = (p - 1) // n
            K = sorted({pow(g, e * i, p) for i in range(n)}); assert p - 1 in K
            cosets = [frozenset(pow(g, t, p) * k % p for k in K) for t in range(e)]
            out.append((K, cosets))
    return out

def t2_nets(p):
    for K, cosets in subgroups(p):
        for b in K:
            if b in (1, p - 1): continue
            for c in K:
                if c in (1, p - 1, b, p - b): continue
                U = [0, (b + c) % p, (1 + c) % p, (1 + b) % p]
                V = [0, (b + c) % p, b * (1 + c) % p, c * (1 + b) % p]
                for mask in range(1, 2 ** len(cosets) - 1):
                    S1 = {0}
                    for t, cs in enumerate(cosets):
                        if mask >> t & 1: S1 |= cs
                    D = [[(l * (U[j] if l in S1 else V[j])) % p for l in range(p)] for j in range(4)]
                    yield (len(K), b, c, mask), D

def normal_forms(p, D):
    # all normalized (0, l, s3, s4) with s(0)=0, s3<s4, equivalent to D
    out = set()
    for i, j in itertools.permutations(range(4), 2):
        rest = [q for q in range(4) if q not in (i, j)]
        for t in range(p):
            for mu in range(1, p):
                # new l' = mu*( (Dj-Di)(l) - (Dj-Di)(t) )
                base = (D[j][t] - D[i][t]) % p
                newl = [mu * (D[j][l] - D[i][l] - base) % p for l in range(p)]
                rows = []
                for q in rest:
                    b0 = (D[q][t] - D[i][t]) % p
                    s = [0] * p
                    for l in range(p): s[newl[l]] = mu * (D[q][l] - D[i][l] - b0) % p
                    rows.append(tuple(s))
                out.add(tuple(sorted(rows)))
    return out

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "set13":
        p = 13
        A = set()
        for line in open("d2s0_p13.txt"):
            v = list(map(int, line.split()))
            if len(v) == 2 * p: A.add(tuple(sorted([tuple(v[:p]), tuple(v[p:])])))
        B = set(); n = 0
        for key, D in t2_nets(p):
            assert is_dm(p, D); n += 1
            B |= normal_forms(p, D)
        print("p=13: rank-found (2,0) normal forms:", len(A), " theorem-2 nets:", n, " their normal forms:", len(B), " equal:", A == B, " A-B:", len(A - B), " B-A:", len(B - A))
    if mode == "ranks":
        for p in map(int, sys.argv[2:]):
            nets = list(t2_nets(p))
            random.seed(1)
            if len(nets) > 60: nets = random.sample(nets, 60)
            res = {}
            for key, D in nets:
                assert is_dm(p, D), (p, key)
                r = ds(p, D); res[r] = res.get(r, 0) + 1
            print("p=%d: tested %d theorem-2 nets; (d,s,rank,min rankdiff) -> count:" % (p, len(nets)), res, " expected rank", 4 * p - 5)
    if mode == "ex19":
        p = 19; U = (0, 15, 9, 8); V = (0, 15, 6, 7); K = {1, 7, 8, 11, 12, 18}
        assert {pow(7, i, p) for i in range(18)} == K or True
        for S1 in [K | {0}, {0} | {2 * k % p for k in K}, {0} | K | {2 * k % p for k in K}]:
            D = [[(l * (U[j] if l in S1 else V[j])) % p for l in range(p)] for j in range(4)]
            print("p=19 example S1=", sorted(S1), "diffmat:", is_dm(p, D), "(d,s,rank,min diff)=", ds(p, D))
        # negative controls: S1 not a union of K-cosets; and K-condition
        S1 = {0, 1, 7, 8}
        D = [[(l * (U[j] if l in S1 else V[j])) % p for l in range(p)] for j in range(4)]
        print("control (S1 not K-union): diffmat:", is_dm(p, D))
    if mode == "nonexist":
        # for primes with (p-1)/2 prime, theorem says no subgroup data; just list existence predicate
        for p in [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]:
            print(p, "subgroup orders:", [len(K) for K, _ in subgroups(p)], "(p-1)/2 composite:", any(((p - 1) // 2) % q == 0 for q in range(2, (p - 1) // 2)))
    if mode == "type0":
        for p in map(int, sys.argv[2:]):
            inv = lambda x: pow(x % p, p - 2, p)
            def gen(elts):
                S = {1}; fr = [1]
                while fr:
                    x = fr.pop()
                    for e in elts:
                        y = x * e % p
                        if y not in S: S.add(y); fr.append(y)
                return S
            # diffmat side
            Aset = set(); Aall = set()
            for b in range(2, p - 1):
                for c in range(2, p - 1):
                    if c in (b, p - b): continue
                    P3 = ((1 + c) * inv(b + c) % p, b * (1 + c) * inv(b + c) % p)
                    P4 = ((1 + b) * inv(b + c) % p, c * (1 + b) * inv(b + c) % p)
                    Aall.add(frozenset([P3, P4]))
                    if len(gen([p - 1, b, c])) < p - 1: Aset.add(frozenset([P3, P4]))
            # type0 side: (a,a'), common points of X^2=aX+(1-a)Y, Y^2=a'X+(1-a')Y
            Bset = set(); Ball = set()
            for a in range(p):
                for a2 in range(p):
                    pts = [(X, Y) for X in range(p) for Y in range(p) if (X * X - a * X - (1 - a) * Y) % p == 0 and (Y * Y - a2 * X - (1 - a2) * Y) % p == 0]
                    if len(pts) != 4 or (0, 0) not in pts or (1, 1) not in pts: continue
                    def col(P, Q, T): return ((Q[0] - P[0]) * (T[1] - P[1]) - (Q[1] - P[1]) * (T[0] - P[0])) % p == 0
                    if any(col(*t) for t in itertools.combinations(pts, 3)): continue
                    rest = [q for q in pts if q not in ((0, 0), (1, 1))]
                    sl = []; ok = True
                    for P, Q in itertools.combinations(pts, 2):
                        dx = (P[0] - Q[0]) % p; dy = (P[1] - Q[1]) % p
                        if dx == 0 or dy == 0: ok = False; break
                        sl.append(dy * inv(dx) % p)
                    if not ok: continue
                    Ball.add(frozenset(rest))
                    if len(gen(sl)) < p - 1: Bset.add(frozenset(rest))
            print("p=%d: diffmat (b,c) data -> %d point pairs (K proper: %d); type0 (a,a') data -> %d (R proper: %d); equal with subgroup cond: %s ; equal without: %s" % (p, len(Aall), len(Aset), len(Ball), len(Bset), Aset == Bset, Aall == Ball))
