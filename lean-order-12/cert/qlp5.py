# quotient LP for Prop 3.6: r on F_3^5 (a1,c1,a2,c2,c3) >=0, six pair marginals = mu(ci)mu(cj)
import itertools, numpy as np
from scipy.optimize import linprog
F=range(3)
def run(k1,k2,l1,l2,mu):
    pts=list(itertools.product(F,repeat=5))
    def lab(z):
        a1,c1,a2,c2,c3=z
        return [(a1,c1),(a2,c2),((-a1-a2)%3,c3),((-(k1*a1+k2*a2+l1*c1+l2*c2))%3,(-c1-c2-c3)%3)]
    rows=[];rhs=[]
    for i,j in itertools.combinations(range(4),2):
        for u in itertools.product(F,repeat=2):
            for v in itertools.product(F,repeat=2):
                row=[1.0 if (lab(z)[i]==u and lab(z)[j]==v) else 0.0 for z in pts]
                rows.append(row);rhs.append(mu[u[1]]*mu[v[1]])
    res=linprog(np.zeros(len(pts)),A_eq=np.array(rows),b_eq=np.array(rhs),bounds=(0,None),method='highs')
    return res.status
for mu in ([2,1,1],[1,1,1]):
    for k1,k2,l1,l2 in itertools.product([1,2],repeat=4):
        print(mu,k1,k2,l1,l2,'status',run(k1,k2,l1,l2,mu), 'l1k2==l2k1',(l1*k2-l2*k1)%3==0)
