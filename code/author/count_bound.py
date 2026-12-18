# Counting bound of notes/counts.md, first form (X <= 3*mu*(N-3), Remark 10.4):
# the largest s (number of special triples) with
#     C(N,2) * g(3s/C(N,2)) <= 3*(C(N,3) - s)*(N - 3),   g(d) = d(d-1)/2 - (c-1)d/2,
# in exact rational arithmetic. N = n + 1 points on a line, c = min(p, m) - 1.
from fractions import Fraction as F
from math import comb
for n,c in ((12,2),(20,3),(28,3)):
    N=n+1; T=comb(N,3); P=comb(N,2)
    best=max(s for s in range(T+1) if P*((F(3*s,P))*(F(3*s,P)-1)/2-(c-1)*F(3*s,P)/2) <= 3*(T-s)*(N-3))
    print('n',n,'N',N,'c',c,'triples',T,'max special',best,'min nonspecial',T-best,'ratio %.4f'%((T-best)/T))
