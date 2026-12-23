# Check of Prop. 11.1 (notes/homologies.md) in PG(2, p), where the hypothesis on H fails on purpose.
# Affine plane AG(2, p); axis = line at infinity; centre C = origin; H = {(x, y) -> (l x, l y)} = F_p^*.
# For three directions: dim of the relation space R (expected 3: PG(2,p) nets are special),
# dim of the H-invariant relations (expected 2: only the constant ones, as in the proof),
# and the H-eigenvalue on R/T (expected: a non-trivial character, here l -> l^{-1} or l).
# Also checks dim R = 2 + dim Hom(L, F_p) on small loops: Z_n for several n, and p with p || n gives <= 3.
import itertools, sys

def rank_mod(rows, p):
    rows = [r[:] for r in rows]; r = 0; ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [v * inv % p for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p:
                f = rows[i][c]; rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[r])]
        r += 1
    return r

def relation_dim(n, p, line_of, extra_rows=()):
    # unknowns: f[k][c], k = 0..2 classes, c = 0..n-1 lines; one equation per point
    pts = [(x, y) for x in range(n) for y in range(n)]
    rows = []
    for P in pts:
        row = [0] * (3 * n)
        for k in range(3): row[k * n + line_of(k, P)] += 1
        rows.append([v % p for v in row])
    rows += [list(r) for r in extra_rows]
    return 3 * n - rank_mod(rows, p)

ok = True
for p in (3, 5, 7, 11):
    dirs = [lambda P: P[1] % p, lambda P: P[0] % p, lambda P: (P[1] - P[0]) % p]   # y=c, x=c, y-x=c
    lo = lambda k, P: dirs[k](P)
    dR = relation_dim(p, p, lo)
    # H-invariance: f[k][c] = f[k][l c] for all l != 0, c != 0  (line through C is c = 0)
    inv_rows = []
    for k in range(3):
        for c in range(2, p):
            r = [0] * (3 * p); r[k * p + 1] = 1; r[k * p + c] = p - 1; inv_rows.append(r)
    dI = relation_dim(p, p, lo, inv_rows)
    # eigen-relation: f[k][c] = c (the loop Z_p -> F_p is the identity), with signs so that y - x - (y - x) = 0
    f = {0: lambda c: c, 1: lambda c: (-c) % p, 2: lambda c: (-c) % p}
    good = all((f[0](y) + f[1](x) + f[2]((y - x) % p)) % p == 0 for x in range(p) for y in range(p))
    # H maps line c to line l c, so f o h^{-1} = l^{-1} f: a non-trivial character of F_p^* (p > 2)
    print(f"PG(2,{p}): dim R = {dR} (expect 3), dim R^H = {dI} (expect 2), linear relation ok = {good}")
    ok &= (dR == 3 and dI == 2 and good)

# dim R = 2 + dim Hom(L, F_p) for cyclic loops Z_n (3-net x, y, x+y), and dim R <= 3 when p || n
for n in range(2, 19):
    for p in (2, 3, 5, 7):
        if n % p: continue
        lo = lambda k, P: (P[0] if k == 0 else P[1] if k == 1 else (P[0] + P[1]) % n)
        dR = relation_dim(n, p, lo)
        hom = 1  # Hom(Z_n, F_p) has dimension 1 when p | n
        e = 0; m = n
        while m % p == 0: m //= p; e += 1
        line = f"Z_{n}, p={p}: dim R = {dR}, 2 + dim Hom = {2 + hom}"
        if dR != 2 + hom: ok = False; line += "  MISMATCH"
        if e == 1 and dR > 3: ok = False; line += "  BOUND FAILS"
        print(line)
# a non-cyclic loop: Z_3 x Z_3 (p = 3, p^2 | n, so dim Hom = 2 and dim R = 4 is allowed)
n = 9; p = 3
enc = lambda a: (a // 3, a % 3); dec = lambda u: u[0] * 3 + u[1]
add = lambda a, b: dec(((enc(a)[0] + enc(b)[0]) % 3, (enc(a)[1] + enc(b)[1]) % 3))
lo = lambda k, P: (P[0] if k == 0 else P[1] if k == 1 else add(P[0], P[1]))
dR = relation_dim(n, p, lo); print(f"Z_3 x Z_3, p=3: dim R = {dR} (expect 4)"); ok &= dR == 4
print("ALL OK" if ok else "FAILED"); sys.exit(0 if ok else 1)
