"""Theorem S and its Corollary on a concrete 4-net of prime order.

Input: a JSON file with the p^2 points of a 4-net of prime order p, each point a list of
four line labels in range(p) (for example the net of order 13 in twoplane13.json).

The script computes the space of relations modulo constant tuples, embeds the four
classes in F_p^d, and checks: the classes are Sidon; they are (A + t1, A + t2, mu A + t3,
nu A + t4) in some order of the classes; mu + nu = -2; t1 + ... + t4 = 0; the identity (I)
with c = 0; d = 2; exactly one direction is a bijection on A; A is a parabola; chi(mu nu) = 1.

Usage: python check_net.py path/to/net.json
"""
import itertools
import json
import sys


def nullspace_mod(rows, ncols, p):
    rows = [r[:] for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        k = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        inv = pow(rows[r][c], -1, p)
        rows[r] = [x * inv % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for i, pc in enumerate(piv):
            v[pc] = (-rows[i][fc]) % p
        basis.append(v)
    return basis


def rank_mod(rows, p):
    if not rows:
        return 0
    return len(rows[0]) - len(nullspace_mod(rows, len(rows[0]), p))


def is_sidon(A, p):
    seen = set()
    for a in A:
        for b in A:
            if a != b:
                g = tuple((x - y) % p for x, y in zip(a, b))
                if g in seen:
                    return False
                seen.add(g)
    return True


def chi(a, p):
    return 1 if pow(a % p, (p - 1) // 2, p) == 1 else -1


def main():
    pts = json.load(open(sys.argv[1]))
    p = round(len(pts) ** 0.5)
    assert len(pts) == p * p and all(len(r) == 4 for r in pts)
    for i, j in itertools.combinations(range(4), 2):
        assert len({(r[i], r[j]) for r in pts}) == p * p, "not a net"
    # relations: sum_i f_i(row_i) = 0
    eqs = []
    for r in pts:
        e = [0] * (4 * p)
        for i in range(4):
            e[i * p + r[i]] = 1
        eqs.append(e)
    ns = nullspace_mod(eqs, 4 * p, p)
    consts = []
    for i in range(3):
        v = [0] * (4 * p)
        for x in range(p):
            v[i * p + x] = 1
            v[3 * p + x] = p - 1
        consts.append(v)
    d = len(ns) - 3
    print(f"order {p}: dim of relations = {len(ns)}, modulo constants d = {d}")
    # pick d relations independent modulo constants
    chosen = []
    for v in ns:
        if rank_mod(consts + chosen + [v], p) == 3 + len(chosen) + 1:
            chosen.append(v)
    assert len(chosen) == d
    cls = [[tuple(f[i * p + x] for f in chosen) for x in range(p)] for i in range(4)]
    for P in pts:
        assert all(sum(cls[i][P[i]][k] for i in range(4)) % p == 0 for k in range(d))
    print("classes are p-point sets:", [len(set(c)) == p for c in cls],
          " Sidon:", [is_sidon(c, p) for c in cls])

    def as_multiple(B, A):
        """all (lam, t) with B = lam*A + t"""
        out = []
        Bs = set(B)
        for lam in range(1, p):
            la0 = tuple(lam * x % p for x in A[0])
            for b in B:
                t = tuple((y - x) % p for x, y in zip(la0, b))
                if all(tuple((lam * x + s) % p for x, s in zip(a, t)) in Bs for a in A):
                    out.append((lam, t))
        return out

    ok = False
    par_ok = False
    for base in range(4):
        A = cls[base]
        rel = [as_multiple(cls[i], A) for i in range(4)]
        if not all(rel):
            continue
        lams = [sorted({l for l, _ in r}) for r in rel]
        print(f"base class {base}: class i = lam*A + t with lam in {lams}")
        others = [i for i in range(4) if i != base]
        for i in others:
            if 1 not in lams[i]:
                continue
            j, k = [x for x in others if x != i]
            for (mu, t3) in rel[j]:
                for (nu, t4) in rel[k]:
                    t2 = next(t for l, t in rel[i] if l == 1)
                    tsum = tuple((a + b + c) % p for a, b, c in zip(t2, t3, t4))
                    # identity (I) with c = -tsum
                    cnt = {}
                    for a in A:
                        for b in A:
                            s = tuple((x + y) % p for x, y in zip(a, b))
                            cnt[s] = cnt.get(s, 0) + 1
                            s = tuple((-mu * x - nu * y - c) % p for x, y, c in zip(a, b, tsum))
                            cnt[s] = cnt.get(s, 0) - 1
                    ident = all(v == 0 for v in cnt.values())
                    print(f"  classes ({base},{i},{j},{k}) = (A, A+t2, {mu}A+t3, {nu}A+t4): "
                          f"mu+nu = {(mu + nu) % p - p} mod {p}, sum of t = {tsum}, (I): {ident}, "
                          f"chi(mu nu) = {chi(mu * nu, p)}")
                    if (mu + nu + 2) % p == 0 and not any(tsum) and ident and chi(mu * nu, p) == 1:
                        ok = True
        # parabola test for A (d = 2)
        if d == 2:
            bij = []
            for u in [(0, 1)] + [(1, y) for y in range(p)]:
                if len({(u[0] * a[0] + u[1] * a[1]) % p for a in A}) == p:
                    bij.append(u)
            print(f"  directions that are bijective on A: {bij}")
            if len(bij) == 1:
                u = bij[0]
                w = (1, 0) if u[1] else (0, 1)  # second coordinate, independent of u
                f = {(u[0] * a[0] + u[1] * a[1]) % p: (w[0] * a[0] + w[1] * a[1]) % p for a in A}
                # second differences of f are constant iff f is quadratic
                dd = {(f[(x + 2) % p] - 2 * f[(x + 1) % p] + f[x]) % p for x in range(p)}
                print(f"  A is the graph of f over that direction; second difference of f: {dd}")
                par_ok = (len(dd) == 1 and dd != {0})
        if ok:
            break
    ok = ok and par_ok and d == 2
    print("ALL OK" if ok else "CHECK FAILED / hypotheses not met")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
