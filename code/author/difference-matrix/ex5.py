# k = 5 equality example (p = 13, two slopes switched by quadratic residuosity): brute-force ranks.
from netlib2 import *
idle(600)
p = 13; QR = {x*x % p for x in range(1, p)}
U = [0, 1, 2, 3, 12]; V = [0, 1, 2, 12, 3]
D = [[(l*(U[j] if (l in QR or l == 0) else V[j])) % p for l in range(p)] for j in range(5)]
assert is_diffmat(D, p)
r = rank_net(D, p); subs = [rank_net([D[i] for i in range(5) if i != o], p) for o in range(5)]
print('p', p, 'rank N5', r, '= 5p -', 5*p-r, ' d =', 5*p-r-4, ' rank differences', [r-s for s in subs], ' bound p-4 =', p-4)
print('4-subnet d:', [4*p-s-3 for s in subs])
