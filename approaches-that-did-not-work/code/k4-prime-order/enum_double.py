# Enumerate all "double nets" with a 2-dim relation space at small p (Sidon case):
#   A_1..A_4 in F_p^2, |A_i| = p, Sidon, common difference set, class sums 0,
#   Z = zero-sum quadruples, |Z| = 2p^2-p, every cross pair in 1 or 2 elements of Z.
# Then nets inside Z = proper 2-colourings of the graph Theta on Z minus U.
# usage: python enum_double.py <p> [maxA]
import sys, itertools, time
from collections import Counter, defaultdict
from netlib import Net
p = int(sys.argv[1]); n = p * p
maxA = int(sys.argv[2]) if len(sys.argv) > 2 else None
t0 = time.time()
def enc(x, y): return (x % p) + p * (y % p)
ADD = [[enc(a % p + b % p, a // p + b // p) for b in range(n)] for a in range(n)]
NEG = [enc(-(a % p), -(a // p)) for a in range(n)]
SUB = [[ADD[a][NEG[b]] for b in range(n)] for a in range(n)]

def sidon_sets(start, cand_all, need_sum0=True):
    """all Sidon p-sets containing `start` (list), further elements increasing from cand_all"""
    out = []
    used0 = set()
    for a in start:
        for b in start:
            if a != b:
                d = SUB[a][b]
                if d in used0: return out
                used0.add(d)
    def rec(A, used, lo):
        if len(A) == p:
            if not need_sum0 or (sum(a % p for a in A) % p == 0 and sum(a // p for a in A) % p == 0):
                out.append(tuple(A))
            return
        for ci in range(lo, len(cand_all)):
            c = cand_all[ci]
            if c in A: continue
            new = set(); ok = True
            for a in A:
                d = SUB[c][a]; e = SUB[a][c]
                if d in used or e in used or d in new or e in new:
                    ok = False; break
                new.add(d); new.add(e)
            if ok:
                A.append(c); rec(A, used | new, ci + 1); A.pop()
    rec(list(start), used0, 0)
    return out

# step 1: A_1 with affine frame 0, e1, e2
import os
if os.path.exists('sidon%d_sets.txt' % p):      # produced by sidon2.c (same enumeration in C)
    A1s = [tuple(int(t) for t in line.split()) for line in open('sidon%d_sets.txt' % p) if line.strip()]
else:
    A1s = sidon_sets([0, 1, p], [c for c in range(n) if c not in (0, 1, p)])
print('p =', p, ' Sidon p-sets with frame and sum 0:', len(A1s), ' t = %.1f' % (time.time() - t0), flush=True)

def canon_translate(B):
    return min(tuple(sorted(SUB[b][t] for b in B)) for t in B)

# affine canonical form (to dedupe A_1): brute force over frames
GL = [(a, b, c, d) for a in range(p) for b in range(p) for c in range(p) for d in range(p) if (a * d - b * c) % p]
def lin(g, v):
    a, b, c, d = g; x, y = v % p, v // p
    return enc(a * x + b * y, c * x + d * y)
def canon_affine(A):
    best = None
    for g in GL:
        B = [lin(g, v) for v in A]
        c = canon_translate(B)
        if best is None or c < best: best = c
    return best
cls = defaultdict(list)
for A in A1s: cls[canon_affine(A)].append(A)
reps = [v[0] for v in cls.values()]
print('affine classes of A_1:', len(reps), ' t = %.1f' % (time.time() - t0), flush=True)
def on_conic(A):
    rows = [[1, a % p, a // p, (a % p) ** 2 % p, (a % p) * (a // p) % p, (a // p) ** 2 % p] for a in A]
    rk = 0; rows = [r[:] for r in rows]
    for c in range(6):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], p - 2, p)
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c] * inv % p
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk < 6
def inj_dirs(A):
    return sum(1 for (ux, uy) in [(1, k) for k in range(p)] + [(0, 1)] if len(set((ux * (a % p) + uy * (a // p)) % p for a in A)) == p)
for A in reps: print('  rep:', [(a % p, a // p) for a in A], ' on a conic:', on_conic(A), ' injective directions:', inj_dirs(A))
ALLB = set()
for A in reps:
    for g in GL: ALLB.add(canon_translate([lin(g, v) for v in A]))
print('Sidon sum-0 p-sets up to translation:', len(ALLB), ' t = %.1f' % (time.time() - t0), flush=True)
if maxA: reps = reps[:maxA]

def diffset(A): return frozenset(SUB[a][b] for a in A for b in A if a != b)

PAIRS = list(itertools.combinations(range(4), 2))
summary = Counter(); examples = {}
for ia, A1 in enumerate(reps):
    D = diffset(A1)
    Bc = sorted(B for B in ALLB if diffset(B) == D)
    print('A_1 #%d: translation classes with the same difference set: %d  t = %.1f' % (ia, len(Bc), time.time() - t0), flush=True)
    for B2, B3, B4 in itertools.product(Bc, repeat=3):
        M = Counter(ADD[ADD[a][b]][c] for a in A1 for b in B2 for c in B3)
        for c in range(n):
            A4 = [ADD[b][c] for b in B4]
            if sum(M[NEG[a]] for a in A4) != 2 * n - p: continue
            A = [list(A1), list(B2), list(B3), A4]
            idx = defaultdict(list)
            for k in range(p):
                for l in range(p): idx[ADD[A[2][k]][A[3][l]]].append((k, l))
            Z = [(i, j, k, l) for i in range(p) for j in range(p) for (k, l) in idx.get(NEG[ADD[A[0][i]][A[1][j]]], [])]
            r = {q: Counter((z[q[0]], z[q[1]]) for z in Z) for q in PAIRS}
            if any(len(r[q]) != n for q in PAIRS):
                summary['pairs not covered'] += 1; continue
            if any(max(r[q].values()) > 2 for q in PAIRS):
                summary['fiber >= 3'] += 1; continue
            U = set(z for z in Z if r[PAIRS[0]][(z[0], z[1])] == 1)
            rest = [z for z in Z if z not in U]
            by = {q: defaultdict(list) for q in PAIRS}
            for z in rest:
                for q in PAIRS: by[q][(z[q[0]], z[q[1]])].append(z)
            if any(len(v) != 2 for q in PAIRS for v in by[q].values()):
                summary['U mismatch'] += 1; continue
            col = {}; ncomp = 0; bip = True
            for z0 in rest:
                if z0 in col: continue
                ncomp += 1; col[z0] = (ncomp, 0); st = [z0]
                while st:
                    z = st.pop()
                    for q in PAIRS:
                        v = by[q][(z[q[0]], z[q[1]])]
                        w = v[0] if v[1] == z else v[1]
                        if w not in col: col[w] = (ncomp, 1 - col[z][1]); st.append(w)
                        elif col[w][1] == col[z][1]: bip = False
            if not bip:
                summary['Theta not bipartite (no net in Z)'] += 1; continue
            # type 0: a functional injective on all four classes
            t0flag = False
            for (ux, uy) in [(1, k) for k in range(p)] + [(0, 1)]:
                if all(len(set((ux * (a % p) + uy * (a // p)) % p for a in Ai)) == p for Ai in A):
                    t0flag = True; break
            # nets: choose colour per component (component 1 fixed)
            info = []
            for bits in range(2 ** (ncomp - 1)):
                N = [z for z in rest if ((bits >> (col[z][0] - 2)) & 1 if col[z][0] > 1 else 0) == col[z][1]] + list(U)
                N.sort()
                net = Net(p, [[P[i] for P in N] for i in range(4)], p)
                dd = len(net.V0()); s = sum(len(net.V0(sub)) for sub in itertools.combinations(range(4), 3))
                info.append((dd, s))
            key = (ncomp, t0flag, tuple(sorted(info)))
            summary[key] += 1
            if key not in examples: examples[key] = (A, sorted(U))
print('--- summary (key = (#components of Theta, type0 present, sorted (d, s) of the nets up to complement)) ---')
for k, v in sorted(summary.items(), key=str): print(v, k)
import json
json.dump({str(k): {'A': [[(a % p, a // p) for a in Ai] for Ai in A], 'U': U} for k, (A, U) in examples.items()},
          open('enum_double_%d_examples.json' % p, 'w'))
print('t = %.1f' % (time.time() - t0))
