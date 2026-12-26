# Independent check of Theorem M / Lemma D / section 9 structure. Own implementation.
import sys, json, itertools
from collections import Counter, defaultdict

def nullspace(rows, ncols, p):
    rows = [r[:] for r in rows]; piv = []; r = 0
    for c in range(ncols):
        k = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if k is None: continue
        rows[r], rows[k] = rows[k], rows[r]
        inv = pow(rows[r][c], p-2, p); rows[r] = [x*inv % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p:
                f = rows[i][c]; rows[i] = [(x - f*y) % p for x, y in zip(rows[i], rows[r])]
        piv.append(c); r += 1
        if r == len(rows): break
    free = [c for c in range(ncols) if c not in piv]; basis = []
    for f in free:
        v = [0]*ncols; v[f] = 1
        for i, c in enumerate(piv): v[c] = (-rows[i][f]) % p
        basis.append(v)
    return basis

def relspace(N, p, classes=(0,1,2,3)):
    k = len(classes); rows = []
    for P in N:
        r = [0]*(k*p)
        for j, c in enumerate(classes): r[j*p + P[c]] = 1
        rows.append(r)
    return nullspace(rows, k*p, p)

def ds(N, p):
    d = len(relspace(N, p)) - 3
    s = sum(1 for cl in itertools.combinations(range(4), 3) if len(relspace(N, p, cl)) - 2 >= 1)
    return d, s

def is_oa(N, p):
    return len(N) == p*p and all(len({(P[i], P[j]) for P in N}) == p*p for i in range(4) for j in range(i+1, 4))

def sidon(A, p):
    D = Counter(tuple((x-y) % p for x, y in zip(a, b)) for a in A for b in A if a != b)
    return len(set(A)) == len(A) and all(v == 1 for v in D.values())

def add(a, b, p, ca=1, cb=1): return tuple((ca*x + cb*y) % p for x, y in zip(a, b))

def identity_b(A, p):
    L = Counter(add(a, b, p) for a in A for b in A)
    R = Counter(add(a, b, p, 3, -1) for a in A for b in A)
    return L == R

def moments_vanish_below(A, p):
    # smallest total degree r>=1 such that some monomial moment of degree r is nonzero
    d = len(A[0])
    for r in range(1, p):
        for e in itertools.product(range(r+1), repeat=d):
            if sum(e) != r: continue
            s = 0
            for a in A:
                t = 1
                for x, k in zip(a, e): t = t*pow(x, k, p) % p
                s += t
            if s % p: return r
    return p

def order(x, p):
    k = 1; y = x % p
    while y != 1: y = y*x % p; k += 1
    return k

def dist_types(A, p):
    # for each u != 0: distribution n_j of u.a ; classify real / imaginary / bijective w.r.t. H=<3,-1>
    d = len(A[0]); res = Counter()
    inv3 = pow(3, p-2, p)
    for u in itertools.product(range(p), repeat=d):
        if not any(u): continue
        n = [0]*p
        for a in A: n[sum(x*y for x, y in zip(u, a)) % p] += 1
        if all(v == 1 for v in n): res['bijective'] += 1; continue
        typ = None
        for c in range(p):
            m = [n[(c+j) % p] for j in range(p)]
            if all(m[3*j % p] == m[j] and m[-j % p] == m[j] for j in range(p)): typ = 'real'; break
            e = [x-1 for x in m]
            if e[0] == 0 and all(e[3*j % p] == -e[j] and e[-j % p] == -e[j] for j in range(p)): typ = 'imag'; break
        res[typ] += 1
    return dict(res)

def analyse(A, B, p, label, maxnets=64):
    """A list of p vectors, B list; Z = {(i,j,k,l): A_i+A_j+A_k+B_l = 0}. index-based."""
    print(f"--- {label}: p={p}, d={len(A[0])}")
    idxB = {b: i for i, b in enumerate(B)}
    Z = []
    for i in range(p):
        for j in range(p):
            s2 = add(A[i], A[j], p)
            for k in range(p):
                t = tuple((-x) % p for x in add(s2, A[k], p))
                if t in idxB: Z.append((i, j, k, idxB[t]))
    print(" |Z| =", len(Z), " 2p^2-p =", 2*p*p-p)
    paircount = {(a, b): Counter((P[a], P[b]) for P in Z) for a in range(4) for b in range(a+1, 4)}
    covered = all(len(c) == p*p for c in paircount.values())
    maxr = max(max(c.values()) for c in paircount.values())
    print(" all pairs covered:", covered, " max fibre:", maxr)
    if not covered or maxr > 2: return None
    U = [P for P in Z if all(paircount[(a, b)][(P[a], P[b])] == 1 for a in range(4) for b in range(a+1, 4))]
    Uany = [P for P in Z if any(paircount[(a, b)][(P[a], P[b])] == 1 for a in range(4) for b in range(a+1, 4))]
    print(" |U| =", len(U), " (any-pair version:", len(Uany), ")")
    Uset = set(U); W = [P for P in Z if P not in Uset]
    # Theta
    bypair = defaultdict(list)
    for P in W:
        for a in range(4):
            for b in range(a+1, 4): bypair[(a, b, P[a], P[b])].append(P)
    assert all(len(v) == 2 for v in bypair.values())
    nb = defaultdict(list)
    for v in bypair.values(): nb[v[0]].append(v[1]); nb[v[1]].append(v[0])
    assert all(len(set(v)) == 6 for v in nb.values())
    col = {}; comps = []; bip = True
    for P in W:
        if P in col: continue
        col[P] = 0; st = [P]; comp = [P]
        while st:
            x = st.pop()
            for y in nb[x]:
                if y not in col: col[y] = 1-col[x]; st.append(y); comp.append(y)
                elif col[y] == col[x]: bip = False
        comps.append(comp)
    print(" Theta: 6-regular, components:", len(comps), " bipartite:", bip)
    if not bip: return None
    nets = []
    for bits in itertools.product((0, 1), repeat=len(comps)-1):
        bits = (0,)+bits
        N = list(U) + [P for c, comp in zip(bits, comps) for P in comp if col[P] == c]
        Np = list(U) + [P for c, comp in zip(bits, comps) for P in comp if col[P] != c]
        assert is_oa(N, p) and is_oa(Np, p)
        nets.append((N, Np))
        if len(nets) >= maxnets: break
    for N, Np in nets:
        print("  net (d,s) =", ds(N, p), " partner (d,s) =", ds(Np, p), end=";")
        # Lemma D (d): orthogonality of the Latin squares (i,j)->k of N and N'
        ok = True
        for i, j in itertools.combinations(range(4), 2):
            for k in range(4):
                if k in (i, j): continue
                m1 = {(P[i], P[j]): P[k] for P in N}; m2 = {(P[i], P[j]): P[k] for P in Np}
                if len({(m1[q], m2[q]) for q in m1}) != p*p: ok = False
                if {q for q in m1 if m1[q] == m2[q]} != {(P[i], P[j]) for P in U}: ok = False
        # 9.1 blocks: for each partition, N meets each 2x2 block in a diagonal
        vec = lambda P: (A[P[0]], A[P[1]], A[P[2]], B[P[3]])
        okb = True; Nset = set(N)
        for (a, b), (c, e) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
            blocks = defaultdict(list)
            for P in W:
                v = vec(P); blocks[add(v[a], v[b], p)].append(P)
            if len(blocks) != (p*p-p)//2: okb = False
            for bl in blocks.values():
                if len(bl) != 4: okb = False; continue
                inN = [P for P in bl if P in Nset]
                if len(inN) != 2: okb = False; continue
                P, Q = inN
                if any(P[t] == Q[t] for t in range(4)): okb = False
        # 9.4 tensor
        d = len(A[0]); 
        def tau(perm):
            T = defaultdict(int)
            for P in N:
                v = vec(P)
                for x in itertools.product(range(d), repeat=3):
                    T[x] = (T[x] + v[perm[0]][x[0]]*v[perm[1]][x[1]]*v[perm[2]][x[2]]) % p
            return T
        T = tau((0, 1, 2))
        alt = all(T[x] == (-T[(x[1], x[0], x[2])]) % p and T[x] == (-T[(x[0], x[2], x[1])]) % p for x in T)
        T4 = tau((0, 1, 3)); cls = all(T4[x] == (-T[x]) % p for x in T)
        print(" orth+coincide-on-U:", ok, " blocks:", okb, " tau alternating:", alt, " tau_124=-tau_123:", cls,
              " tau zero:", not any(T.values()))
    return nets

def parabola(p): return [(t, t*t % p) for t in range(p)]

if __name__ == "__main__":
    print("primes p=1 mod 3, p<130, with ord_p(-3) = (p-1)/2:",
          [p for p in range(5, 130) if all(p % q for q in range(2, p)) and p % 3 == 1 and order(-3, p) == (p-1)//2])
    print("primes p=1 mod 3, p<130, other:",
          [(p, order(-3, p)) for p in range(5, 130) if all(p % q for q in range(2, p)) and p % 3 == 1 and order(-3, p) != (p-1)//2])
    for p in (5, 7, 11, 13, 17, 19, 31, 37):
        A = parabola(p)
        k = order(-3, p)
        print(f"parabola p={p}: Sidon {sidon(A,p)}, sum zero {all(sum(a[i] for a in A)%p==0 for i in range(2))}, "
              f"identity (b) {identity_b(A,p)}, ord(-3)={k}, first nonzero moment degree {moments_vanish_below(A,p)}",
              (dist_types(A, p) if p <= 37 else ''))
    for p in (7, 13, 19):
        A = parabola(p); B = [add(a, a, p, -3, 0) for a in A]
        analyse(A, B, p, "parabola 3+1")
    for p in (11,):
        A = parabola(p); B = [add(a, a, p, -3, 0) for a in A]
        analyse(A, B, p, "parabola 3+1 (p=2 mod 3, expect failure)")
    # twoplane13
    p = 13
    N = [tuple(P) for P in json.load(open(sys.argv[1]))]
    print("twoplane13: OA", is_oa(N, p), " (d,s) =", ds(N, p))
    basis = relspace(N, p)
    # reduce mod constants: pick 2 vectors independent mod the constant tuples
    consts = [[1]*p + [0]*p*3]  # we only need a complement; brute: choose vectors, normalise each class to sum zero
    def normalise(v):
        v = v[:]
        for c in range(4):
            # shift class c so that value at line 0 ... we instead make class sums of (value) zero is automatic; use f(0)=0 for classes 0..2 and fix class 3 by the relation
            pass
        return v
    # project out constants: subtract per-class value at index 0 for classes 0,1,2, and matching on class 3 so sum stays 0
    red = []
    for v in basis:
        c = [v[j*p] for j in range(3)]
        w = [(v[j*p+i] - c[j]) % p for j in range(3) for i in range(p)] + [(v[3*p+i] + sum(c)) % p for i in range(p)]
        red.append(w)
    # choose independent ones
    ind = []
    for w in red:
        if any(w) and len(nullspace(ind+[w], 4*p, p)) == 4*p - len(ind) - 1: ind.append(w)
    print(" independent relations mod constants:", len(ind))
    As = [[tuple(w[j*p+i] for w in ind) for i in range(p)] for j in range(4)]
    print(" injective/Sidon per class:", [sidon(Ai, p) for Ai in As])
    assert all(all(sum(x) % p == 0 for x in zip(*[As[j][P[j]] for j in range(4)])) for P in N)
    def translate_of(X, Y, c=1):
        S = set(Y)
        for y in Y:
            t = add(y, X[0], p, 1, -c)
            if {add(add(x, x, p, c, 0), t, p) for x in X} == S: return t
        return None
    for j in range(4):
        for l in range(4):
            if j != l:
                for c in (1, -1, -3):
                    t = translate_of(As[j], As[l], c)
                    if t is not None: print(f"  A_{l+1} = {c}*A_{j+1} + {t}")
    for j in range(4):
        print(f"  class {j+1}: identity (b) {identity_b(As[j], p)}, first nonzero moment degree (after centring not needed) {moments_vanish_below(As[j], p)}, types {dist_types(As[j], p)}")
