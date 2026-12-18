# notes/theorem_u.md, sec. 6.5 (p=7, m=4, n=28): checks, written independently.
# (a) planar N with Fourier support on origin + k lines: N = [m + sum_s (h_s o l_s - m)]/p.
#     k=2: integrality => h_s = c_s + 7F_s ; enumerate all, WITHOUT assuming flatness.
#     k=3: affine-mod-7 h are not flat; constant-mod-7 flat h; Cauchy-Davenport brute force.
# (b) LP / CP-SAT for the k=2 words: psi_1..psi_4 pairwise independent, sum 0, given marginals.
import itertools, cmath, math
from fractions import Fraction
p, m = 7, 4
n = p * m
z = cmath.exp(2j * math.pi / p)

def compositions(total, parts):
    if parts == 1:
        yield (total,); return
    for a in range(total + 1):
        for r in compositions(total - a, parts - 1):
            yield (a,) + r

def autoc(h):
    return tuple(sum(h[y] * h[(y + d) % p] for y in range(p)) for d in range(p))

allh = list(compositions(n, p))
print("all h:", len(allh))
AC = {}
for h in allh:
    AC.setdefault(autoc(h), []).append(h)

# ---- k = 3: flatness justified (-1 not in H={1,2,4}); check affine-mod-7 h never flat
flat = [h for h in allh if len(set(autoc(h)[1:])) == 1 and len(set(h)) > 1]
print("flat nonconstant h (sum 28):", len(flat))
aff = [h for h in flat if len(set(v % p for v in h)) == p]
print("  of which h mod 7 is a bijection (affine nonconstant):", len(aff))
cst = [h for h in flat if len(set(v % p for v in h)) == 1]
print("  of which h mod 7 constant:", len(cst), sorted(set((h[0] % p, autoc(h)[0] - autoc(h)[1]) for h in cst)))

# Cauchy-Davenport brute force for k=3: F_s difference sets, (m_s)=(3,4,4) in some order
QR = {1, 2, 4}
ds3 = [frozenset((a * c + t) % p for a in QR) for c in (1, 3) for t in range(p)]
ds3 = list(set(ds3))
ds4 = [frozenset(range(p)) - D for D in ds3]
H = [1, 2, 4]
bad = 0; tot = 0
for a in range(1, p):
    dirs = [(1, a * h % p) for h in H]
    for which in range(3):
        for Fs in itertools.product(*[(ds3 if s == which else ds4) for s in range(3)]):
            tot += 1
            mn = min(sum(1 for s in range(3) if (x + dirs[s][1] * y) % p in Fs[s]) - 1
                     for x in range(p) for y in range(p))
            if mn >= 0:
                bad += 1
print("k=3: configs", tot, "with N>=0 everywhere:", bad)

# ---- k = 2: directions (1,a),(1,-a); integrality => h_s = c_s + 7 F_s
sols = []
consth = [h for h in allh if len(set(v % p for v in h)) == 1]
print("h with constant residue:", len(consth))
for h1 in consth:
    for h2 in consth:
        if (h1[0] + h2[0]) % p != m % p: continue
        if min(h1) + min(h2) < m: continue
        # homometric, both non-constant
        if len(set(h1)) == 1 or len(set(h2)) == 1: continue
        if autoc(h1) != autoc(h2): continue
        sols.append((h1, h2))
print("k=2 planar candidates (h_a,h_-a):", len(sols))
shapes = {}
for h1, h2 in sols:
    F1 = tuple(sorted(v // p for v in h1 if v // p)); s1 = [y for y in range(p) if h1[y] // p]
    d = (s1[1] - s1[0]) % p if len(s1) == 2 else 0
    shapes.setdefault((tuple(sorted(h1)), min(d, p - d)), 0)
    shapes[(tuple(sorted(h1)), min(d, p - d))] += 1
print("  shapes (sorted h_a, |d|) -> count:", shapes)
flat_only = [(h1, h2) for h1, h2 in sols if len(set(autoc(h1)[1:])) == 1]
print("  of which flat:", len(flat_only))
