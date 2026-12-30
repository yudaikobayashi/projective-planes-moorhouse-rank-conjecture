# Order 12 group-based nets (G = Z3 x Z2^2): for each 3-subnet, h = dim Hom(L,F_3), a = dim Hom(L,F_2), d_R,
# whether the loop is a group; for 4-subnets with all four triples V4-special: 2-coherence, d_R, d_2, d_3.
import sys, pickle, itertools, collections, time
import numpy as np
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '../multiclass'))
from netrel import rank_mod, nullspace_mod, incidence
from z4 import dR, dF

D = pickle.load(open("../multiclass/orth12.pkl", "rb"))
add = D["add"]; orth = D["orth"]; n = 12

def net_of(clique):
    x = np.repeat(np.arange(n), n); y = np.tile(np.arange(n), n)
    cls = [x, y, add[x, y]]
    for t in clique:
        th = np.array(orth[t]); cls.append(add[x, th[y]])
    return cls

def is_group(cls, K):
    i, j, k = K
    L = np.full((n, n), -1)
    L[cls[i], cls[j]] = cls[k]
    r0, c0 = 0, 0
    alpha = {L[a, c0]: a for a in range(n)}   # symbol -> row
    beta = {L[r0, b]: b for b in range(n)}
    mul = np.array([[L[alpha[x], beta[y]] for y in range(n)] for x in range(n)])
    # mul uses symbols as elements; identity is L[r0,c0]
    for x in range(n):
        for y in range(n):
            xy = mul[x, y]
            if not all(mul[xy, z] == mul[x, mul[y, z]] for z in range(n)):
                return False
    return True

def v4_partition(cls, K, i):
    """partition of X_i given by the nonconstant F_2-relations of the 3-net K (a frozenset of blocks) or None"""
    B = nullspace_mod(incidence(cls, n, K), 2)
    t = list(K).index(i)
    part = B[:, t * n:(t + 1) * n]       # rows = relations restricted to class i
    lab = collections.defaultdict(list)
    for l in range(n):
        lab[tuple(part[:, l])].append(l)
    return frozenset(frozenset(v) for v in lab.values())

if __name__ == "__main__":
    lim = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    k4 = D["k4"]
    step = max(1, len(k4) // lim)
    t0 = time.time()
    tri_prof = collections.Counter(); four_prof = collections.Counter()
    for c in k4[::step][:lim]:
        cls = net_of(c)
        info = {}
        for K in itertools.combinations(range(7), 3):
            h = dF(cls, n, K, 3) - 2; a = dF(cls, n, K, 2) - 2
            r = dR(cls, n, K)
            g = is_group(cls, K)
            info[K] = (h, a)
            tri_prof[(h, a, r, g)] += 1
        for Q in itertools.combinations(range(7), 4):
            subs = list(itertools.combinations(Q, 3))
            avals = tuple(sorted(info[T][1] for T in subs))
            hvals = tuple(sorted(info[T][0] for T in subs))
            coh = None
            if all(info[T][1] == 2 for T in subs):
                coh = all(len({v4_partition(cls, T, i) for T in subs if i in T}) == 1 for i in Q)
            four_prof[(hvals, avals, coh, dR(cls, n, Q), dF(cls, n, Q, 2), dF(cls, n, Q, 3))] += 1
    print("time", round(time.time() - t0, 1))
    print("3-subnets: (h, a, d_R, group) -> count")
    for k, v in sorted(tri_prof.items(), key=lambda t: -t[1]): print("  ", k, v)
    print("4-subnets: (h's, a's, 2-coherent, d_R, d_2, d_3) -> count")
    for k, v in sorted(four_prof.items(), key=lambda t: -t[1]): print("  ", k, v)
