# notes/theorem_u.md, sec. 6.5 counting: G = multiset of m=4 points in F_p^2; pushforwards along all p+1 directions.
import itertools, numpy as np
from scipy.optimize import linprog
from collections import Counter
# (a) p=3 LP: which g-tuples (sum 4 on F_3, not concentrated) admit q?
p,m=3,4
gs=[g for g in itertools.product(range(m+1),repeat=p) if sum(g)==m and max(g)<m]
cells=list(itertools.product(range(p),repeat=3))
def feas(G):
    A=[];b=[]
    val=lambda c,k: c[k] if k<3 else (-sum(c))%p
    for i,j in itertools.combinations(range(4),2):
        for a in range(p):
            for bb in range(p):
                A.append([1 if val(c,i)==a and val(c,j)==bb else 0 for c in cells]); b.append(p*p*G[i][a]*G[j][bb])
    return linprog(np.zeros(len(cells)),A_eq=np.array(A),b_eq=np.array(b),bounds=(0,None),method="highs").status==0
shapes=Counter()
for G in itertools.product(gs,repeat=4):
    if feas(G): shapes[tuple(tuple(sorted(g,reverse=True)) for g in G)]+=1
print("p=3 m=4 feasible ordered tuples:",sum(shapes.values()),dict(shapes))
# (b) projections
for p,allowed in [(3,{(2,1,1)}),(5,{(1,1,1,1,0)})]:
    pts=list(itertools.product(range(p),repeat=2))
    dirs=[(1,s) for s in range(p)]+[(0,1)]
    good=0
    for G in itertools.combinations_with_replacement(pts,4):
        ok=True
        for d in dirs:
            c=Counter((d[0]*x+d[1]*y)%p for x,y in G)
            if tuple(sorted([c[v] for v in range(p)],reverse=True)) not in allowed: ok=False;break
        good+=ok
    print("p=%d: multisets of 4 points with every projection of allowed type:"%p,good)
