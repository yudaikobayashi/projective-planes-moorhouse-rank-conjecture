# T3 for the moment curve (t,t^2,t^3): number of ordered zero-sum triples of nonzero differences
for p in (7, 11, 13):
    A = [(t, t*t % p, t**3 % p) for t in range(p)]
    D = [tuple((x-y) % p for x, y in zip(a, b)) for a in A for b in A if a != b]
    assert len(set(D)) == len(D)
    S = set(D)
    T3 = sum(1 for g in D for h in D if tuple((-x-y) % p for x, y in zip(g, h)) in S)
    print(p, T3, 2*p*(p-1)*(p-2))
