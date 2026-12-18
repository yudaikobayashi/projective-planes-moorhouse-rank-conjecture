# Lemma 2.3 (notes/nets.md): the bound |J_0| <= min(p,m)-1 is attained, and the power claim a^d in W_1(J) (Remark 2.6), on Z_5 x F_4, n = 20.
import sys
sys.argv = ['chk.py','5','1','0','0']
exec(open('chk.py', encoding='utf-8').read())
F4 = {1:[0,1,2,3], 2:[0,2,3,1], 3:[0,3,1,2]}
def phi(lam, mul): return [((lam*(y//E)) % p)*E + F4[mul][y%E] for y in range(n)]
phis = [phi(2,1), phi(3,2), phi(4,3)]
cls = [lambda x,y: x, lambda x,y: y] + [ (lambda f: (lambda x,y: add(x, f[y])))(f) for f in phis ]
# coherent? the X_0, X_1 components of the relations of the 3-nets (0,1,j) agree up to a scalar and a constant
def word(K):
    B = relspace(cls, K); cv = const_vecs(len(K))
    nt = [b for b in B if _rank(np.array(cv+[b])) == len(K)]
    return len(B), nt[0] if nt else None
ws = {}
for j in [2,3,4]:
    d, w = word([0,1,j]); ws[j] = w; print('3-net (0,1,%d) dim' % j, d)
def prop(u, v):  # u = lam v + c ?
    return any(all((u[i] - lam*v[i] - (u[0]-lam*v[0])) % p == 0 for i in range(n)) for lam in range(1,p))
for j,k in [(2,3),(2,4),(3,4)]:
    print('coherent', j, k, prop(ws[j][:n], ws[k][:n]) and prop(ws[j][n:2*n], ws[k][n:2*n]))
# powers: J = {2,3,4} (d=2), a = X_0 component. Is a^2 the X_0 component of a relation of N_{0,2,3,4}?
a = ws[2][:n] % p
B = relspace(cls, [0,2,3,4]); W0 = [b[:n] for b in B]
r0 = _rank(np.array(W0)); r1 = _rank(np.array(W0 + [(a*a) % p]))
print('dim W_0({2,3,4}) =', r0, ' a^2 in W:', r1 == r0)
# with only J = {2,3} (d=1), a^2 should not be there
B = relspace(cls, [0,2,3]); W0 = [b[:n] for b in B]
print('dim W_0({2,3}) =', _rank(np.array(W0)), ' a^2 in W:', _rank(np.array(W0+[(a*a)%p])) == _rank(np.array(W0)))
print('5-net dim N =', len(relspace(cls, [0,1,2,3,4])), ' C(5,2)=10')
