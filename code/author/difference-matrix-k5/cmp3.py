# compare: orbit (row permutations, scalings, column translations, normalisation) of the matrices found by k5srch (n=3, type 2)
# against the brute-force list bf5 (lines "F3 :").  usage: python cmp3.py p search_out bf_out
import sys, itertools
p = int(sys.argv[1])
def parse(line):
    body = line.split(':', 1)[1]; rows = [list(map(int, r.split())) for r in body.split('|') if r.strip()]
    return rows
def normal(M, r1, r2, lam, k2=0):
    # rows r1 -> 0, r2 -> l ; scale by lam
    cols = range(p); N = [[(lam*(M[j][l]-M[r1][l])) % p for l in cols] for j in range(5)]
    lab = [(N[r2][l]-k2) % p for l in cols]; assert sorted(lab) == list(range(p))
    pos = [0]*p
    for l in cols: pos[lab[l]] = l
    R = [[N[j][pos[v]] for v in range(p)] for j in range(5)]
    R = [[(x - r[0]) % p for x in r] for r in R]
    rest = sorted(tuple(R[j]) for j in range(5) if j not in (r1, r2))
    assert tuple(R[r1]) == (0,)*p and tuple(R[r2]) == tuple(range(p)), (R[r1],R[r2])
    return tuple(rest)
S = set(); nf = 0
for line in open(sys.argv[2]):
    if line.startswith('FOUND'):
        nf += 1; M = parse(line)
        for r1, r2 in itertools.permutations(range(5), 2):
            for lam in range(1, p):
                for k2 in range(p): S.add(normal(M, r1, r2, lam, k2))
B = set()
for line in open(sys.argv[3]):
    if line.startswith('F3'):
        M = parse(line); B.add(tuple(tuple(r) for r in M[2:]))
print('p', p, 'found lines', nf, 'orbit set', len(S), 'brute force', len(B), 'equal', S == B, 'S-B', len(S-B), 'B-S', len(B-S))
