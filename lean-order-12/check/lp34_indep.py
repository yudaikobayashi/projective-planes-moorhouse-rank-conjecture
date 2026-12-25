"""Independent check of Prop. 3.3 for (p, m) = (3, 4), reduced by hand first:
Lemma B (|g^(zeta)|^2 <= 16/3) leaves the shapes (2,2,0) and (2,1,1), and homometry forces the
four g_i to have the same shape. Then the LP: q >= 0 on F_3^3 (psi_4 = -c1-c2-c3) whose six pair
marginals are p^2 g_i(u) g_j(v) (here p^2 = 9; we use the normalised version q/9 with marginals g_i g_j)."""
import itertools
from scipy.optimize import linprog
p=3
def shapes():
    out=[]
    for g in itertools.product(range(5),repeat=3):
        if sum(g)==4 and max(g)<4: out.append(g)
    return out
import cmath
z=cmath.exp(2j*cmath.pi/p)
def B(g): return max(abs(sum(g[c]*z**(t*c) for c in range(p)))**2 for t in range(1,p))
G=[g for g in shapes() if B(g)<=16/3+1e-9]
print("after Lemma B:",G)
cells=list(itertools.product(range(p),repeat=3))
def comp(c,i):
    return c[i] if i<3 else (-c[0]-c[1]-c[2])%p
res={}
for quad in itertools.product(G,repeat=4):
    A=[];b=[]
    for i,j in itertools.combinations(range(4),2):
        for u in range(p):
            for v in range(p):
                A.append([1 if (comp(c,i)==u and comp(c,j)==v) else 0 for c in cells]); b.append(quad[i][u]*quad[j][v])
    r=linprog([0]*len(cells),A_eq=A,b_eq=b,bounds=[(0,None)]*len(cells),method='highs')
    key=tuple(sorted(quad[0])),
    res.setdefault(tuple(sorted(q) for q in quad).__repr__(),[]).append(r.status==0)
    if r.status==0:
        us=[q.index(2) if sorted(q)==[1,1,2] else None for q in quad]
        print("feasible:",quad,"u =",us,"sum u mod 3 =",(sum(us)%3) if None not in us else None)
