# Independent re-implementation of notes/lemma_x.md, Prop. 3.2: list all support patterns satisfying rule (R).
# Relation space N/const = F_p^3; t_i is the relation of the 3-subnet without class i. Component space on X_i = F_p^3/<t_i>.
# Phi_i(delta) != 0 <=> the component is 0 (constant) or its direction lies in Supp_i.
# Supp_i is a nonempty set of points of the projective line, avoiding the degenerate directions (images of t_j).
import sys, itertools
import numpy as np

def run(p, typ):
    e = [np.array(v) for v in ((1,0,0),(0,1,0),(0,0,1))]
    if typ == 'I':
        t = [e[0], e[1], e[2], (-(e[0]+e[1]+e[2])) % p]
    else:  # II_4: t3 = -(t1+t2), t4 independent
        t = [e[0], e[1], (-(e[0]+e[1])) % p, e[2]]
    # quotient maps M_i: 2x3 with kernel <t_i>
    def qmap(v):
        rows = []
        for cand in itertools.product(range(p), repeat=3):
            c = np.array(cand)
            if (c @ v) % p == 0 and any(cand):
                if not rows or not is_dep(rows[0], c, p):
                    rows.append(c)
                if len(rows) == 2:
                    return np.array(rows)
    M = [qmap(t[i]) for i in range(4)]
    def ndir(v):
        v = v % p
        if not v.any(): return None
        k = next(i for i in range(2) if v[i])
        inv = pow(int(v[k]), p-2, p)
        return tuple(int(x) for x in (v*inv) % p)
    dirs = [(1, a) for a in range(p)] + [(0, 1)]
    didx = {d:i for i,d in enumerate(dirs)}
    deg = [set(didx[ndir(M[i] @ t[j])] for j in range(4) if j != i) for i in range(4)]
    free = [[d for d in range(p+1) if d not in deg[i]] for i in range(4)]
    sets = []
    for i in range(4):
        L = []
        for r in range(1, len(free[i])+1):
            for comb in itertools.combinations(free[i], r):
                L.append(sum(1 << d for d in comb))
        sets.append(np.array(L, dtype=np.int64))
    deltas = []
    for v in itertools.product(range(p), repeat=3):
        v = np.array(v)
        if v.any() and ndir3(v, p) == tuple(v): deltas.append(v)
    shape = tuple(len(s) for s in sets)
    bad = np.zeros(shape, dtype=bool)
    for d in deltas:
        cnt = np.zeros(shape, dtype=np.int8)
        for i in range(4):
            w = M[i] @ d % p
            if not w.any():
                nz = np.ones(len(sets[i]), dtype=np.int8)
            else:
                nz = ((sets[i] >> didx[ndir(w)]) & 1).astype(np.int8)
            sh = [1]*4; sh[i] = len(sets[i])
            cnt = cnt + nz.reshape(sh)
        bad |= (cnt == 2) | (cnt == 3)
    sols = np.argwhere(~bad)
    sizes = set()
    for s in sols:
        sizes.add(tuple(bin(int(sets[i][s[i]])).count('1') for i in range(4)))
    print(p, typ, 'free dirs', [len(f) for f in free], 'combos', np.prod(shape), 'solutions', len(sols), 'size patterns', sorted(sizes), flush=True)
    # also check: the unique all-4 delta exists in each solution
    return len(sols), sizes

def is_dep(a, b, p):
    for c in range(1, p):
        if not ((a*c - b) % p).any(): return True
    return False

def ndir3(v, p):
    k = next(i for i in range(3) if v[i] % p)
    inv = pow(int(v[k]), p-2, p)
    return tuple(int(x) for x in (v*inv) % p)

if __name__ == '__main__':
    for p in (3, 5, 7):
        for typ in ('I', 'II'):
            run(p, typ)
