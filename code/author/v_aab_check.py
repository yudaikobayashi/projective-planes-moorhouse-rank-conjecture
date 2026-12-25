# The "AAB" 3-graph on 21 points: A (14 points), B (7 points); special = two points of A and one of B,
# and inside B the same rule with a 5 + 2 split.  Checks rules (A) (links diamond-free) and (B) (no complete 6-set).
import itertools
N = 21
A = set(range(14)); B1 = set(range(14, 19)); B2 = {19, 20}
def sp(T):
    T = set(T)
    if len(T & A) == 2: return True
    if len(T & A) == 0 and len(T & B1) == 2: return True
    return False
S = {T for T in itertools.combinations(range(N), 3) if sp(T)}
def s(*a): return tuple(sorted(a)) in S
viol = 0
for u in range(N):
    rest = [v for v in range(N) if v != u]
    for y, w in itertools.combinations(rest, 2):
        if not s(u, y, w): continue
        for x, z in itertools.combinations([v for v in rest if v not in (y, w)], 2):
            if s(u, y, x) and s(u, y, z) and s(u, w, x) and s(u, w, z) and not s(u, x, z): viol += 1
comp6 = sum(all(T in S for T in itertools.combinations(Q, 3)) for Q in itertools.combinations(range(N), 6))
print("special", len(S), "of 1330; diamonds", viol, "; complete 6-sets", comp6)
