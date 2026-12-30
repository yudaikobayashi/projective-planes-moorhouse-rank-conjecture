# Small checks of the lattice formulation.
# Overlattices M of L_n (Gram nI+J) <-> codes K in (Z/n)^N, 1 in K, |K| = n^((N+1)/2),
#   c.c' = (sum c)(sum c') mod n  for all c,c' in K   (b-Lagrangian)
# type I (w characteristic): extended binary part doubly even (n = 2 mod 4).
# unit vectors of M <-> integer c with c mod n in K, (n+1) | sum c, |c|^2 - s^2 = n, s = sum c/(n+1).
import itertools, random, sys, math
import numpy as np

def n2():
    N = 7
    vecs = [v for v in range(1, 128)]
    one = 127
    def wt(x): return bin(x).count("1")
    def ok_pair(a, b): return (wt(a & b) - wt(a) * wt(b)) % 2 == 0
    # 4-dim subspaces containing 1: choose 3 more generators, canonicalise by span set
    seen = set()
    for a, b, c in itertools.combinations(range(1, 127), 3):
        span = set()
        for ea in (0, 1):
            for eb in (0, 1):
                for ec in (0, 1):
                    for eo in (0, 1):
                        span.add((a * ea) ^ (b * eb) ^ (c * ec) ^ (one * eo))
        if len(span) != 16: continue
        seen.add(frozenset(span))
    allsub = len(seen)
    lag = [S for S in seen if all(ok_pair(x, y) for x in S for y in S)]
    def typeI(S):
        for x in S:
            w = wt(x)
            if w % 2 == 0 and w % 4 != 0: return False
            if w % 2 == 1 and w % 4 != 3: return False
        return True
    t1 = [S for S in lag if typeI(S)]
    print("n=2: 4-dim subspaces containing 1:", allsub, " b-Lagrangian:", len(lag), " type I (q_w):", len(t1))
    # unit vectors: 0/1 weight 3 words (s=1) and e_i - e_j (s=0) <-> weight-2 words
    from collections import Counter
    cnt = Counter()
    for S in lag:
        w3 = sum(1 for x in S if wt(x) == 3)
        w2 = sum(1 for x in S if wt(x) == 2)
        cnt[(typeI(S), w3, w2)] += 1
    print("  (typeI, #weight-3 words, #weight-2 words) -> count:", dict(cnt))
    print("  unit-vector pairs = w3 + w2 must be 7 (M = Z^7 always)")

def rand_lagrangian(p, N, rng):
    # beta(c,c') = c.c' - (sum c)(sum c') on F_p^N, radical <1>
    one = np.ones(N, dtype=np.int64)
    B = np.eye(N, dtype=np.int64) - np.ones((N, N), dtype=np.int64)
    K = [one.copy()]
    target = (N + 1) // 2
    while len(K) < target:
        Km = np.array(K) % p
        # perp of K: solve Km B x = 0 mod p ; sample random x in nullspace
        M = (Km @ B) % p
        null = nullspace_mod(M, p)
        while True:
            coef = rng.integers(0, p, size=len(null))
            v = (coef @ null) % p
            if int(v @ B @ v) % p != 0: continue
            if rank_mod(np.vstack([Km, v]), p) == len(K): continue
            K.append(v); break
    return np.array(K) % p

def rank_mod(M, p):
    M = M.copy() % p; r = 0
    rows, cols = M.shape
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i, c] % p: piv = i; break
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        M[r] = (M[r] * pow(int(M[r, c]), -1, p)) % p
        for i in range(rows):
            if i != r and M[i, c]: M[i] = (M[i] - M[i, c] * M[r]) % p
        r += 1
        if r == rows: break
    return r

def nullspace_mod(M, p):
    M = M.copy() % p
    rows, cols = M.shape
    pivs = []; r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i, c] % p: piv = i; break
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        M[r] = (M[r] * pow(int(M[r, c]), -1, p)) % p
        for i in range(rows):
            if i != r and M[i, c]: M[i] = (M[i] - M[i, c] * M[r]) % p
        pivs.append(c); r += 1
        if r == rows: break
    free = [c for c in range(cols) if c not in pivs]
    basis = []
    for f in free:
        v = np.zeros(cols, dtype=np.int64); v[f] = 1
        for i, c in enumerate(pivs): v[c] = (-M[i, f]) % p
        basis.append(v)
    return np.array(basis)

def count_unit(K, p, N, n):
    # count 0/1 words of weight n+1 in K (p = n prime): check membership via parity-check
    H = nullspace_mod(K, p)  # H c = 0 iff c in K (K = (H rows)^perp, standard dot)
    cnt = 0
    for supp in itertools.combinations(range(N), n + 1):
        s = H[:, list(supp)].sum(axis=1) % p
        if not s.any(): cnt += 1
    # columns 1 - e_i (s = n) are unit vectors too: e_i in K
    for i in range(N):
        if not (H[:, i] % p).any(): cnt += 1
    return cnt

def nprime(p, trials, seed):
    N = p * p + p + 1
    rng = np.random.default_rng(seed)
    from collections import Counter
    cnt = Counter()
    for t in range(trials):
        K = rand_lagrangian(p, N, rng)
        cnt[count_unit(K, p, N, p)] += 1
    print(f"n={p}: N={N}, {trials} random Lagrangians; #unit-vector pairs -> count:", dict(sorted(cnt.items())))

if __name__ == "__main__":
    n2()
    nprime(3, int(sys.argv[1]) if len(sys.argv) > 1 else 3000, 1)
