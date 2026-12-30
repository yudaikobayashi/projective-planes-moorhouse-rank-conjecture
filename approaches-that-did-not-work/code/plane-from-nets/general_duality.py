# Check on PG(2,p), p = 5, 7:  for every point set S (random sample),
#   dim V_S + #(lines missing S) = dim H + dim V'_S,
# H = words on lines with all pencil sums 0, V_S = words of H supported on lines meeting S,
# V'_S = words of H supported on lines missing S.   One thread, seconds.
import sys, random, itertools
from pseudo_model import rank_mod
def pg2(p):
    pts = [(1, a, b) for a in range(p) for b in range(p)] + [(0, 1, a) for a in range(p)] + [(0, 0, 1)]
    inc = [[1 if sum(x*y for x, y in zip(P, L)) % p == 0 else 0 for L in pts] for P in pts]  # rows points, cols lines
    return inc
def nullity_supported(inc, cols, p):
    # dim of {f supported on cols : all pencil sums 0}
    if not cols: return 0
    sub = [[row[c] for c in cols] for row in inc]
    return len(cols) - rank_mod(sub, p)
p = int(sys.argv[1]); rng = random.Random(2)
inc = pg2(p); N = len(inc); dimH = N - rank_mod(inc, p)
print('p', p, 'N', N, 'dim H', dimH)
bad = 0
for t in range(300):
    S = rng.sample(range(N), rng.randrange(1, N))
    meet = [c for c in range(N) if any(inc[P][c] for P in S)]
    miss = [c for c in range(N) if c not in meet]
    a = nullity_supported(inc, meet, p); b = nullity_supported(inc, miss, p)
    if a + len(miss) != dimH + b: bad += 1
print('violations', bad, 'of 300')
