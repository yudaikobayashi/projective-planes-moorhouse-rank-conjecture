# Finite form of Prop 3.3 for (p,m)=(3,4), as it will be stated in Lean.
# g_i : Z3 -> N, sum 4 (15 candidates, concentrated ones included).
# consistency: conv(g0,gj)(s) == conv(gk,gl)(-s) for the three pairings
# nonneg: for all c with sum 0:  -576 + 36 sum g_i(c_i) + 9 sum_{i<j} sum_u g_i(u+c_i-c_j) g_j(u) + 9 sum_{j=1..3} sum_u g_0(u) g_j(c_0+c_j-u) >= 0
import itertools
cands=[g for g in itertools.product(range(5),repeat=3) if sum(g)==4]
def conv(g,h,s): return sum(g[u]*h[(s-u)%3] for u in range(3))
def ok(g):
    for j,(k,l) in ((1,(2,3)),(2,(1,3)),(3,(1,2))):
        for s in range(3):
            if conv(g[0],g[j],s)!=conv(g[k],g[l],(-s)%3): return False
    for c in itertools.product(range(3),repeat=3):
        c=c+((-sum(c))%3,)
        v=-576+36*sum(g[i][c[i]] for i in range(4))
        for i,j in itertools.combinations(range(4),2):
            v+=9*sum(g[i][(u+c[i]-c[j])%3]*g[j][u] for u in range(3))
        for j in (1,2,3):
            v+=9*conv(g[0],g[j],(c[0]+c[j])%3)
        if v<0: return False
    return True
surv=[g for g in itertools.product(cands,repeat=4) if ok(g)]
print(len(cands),len(surv))
from collections import Counter
print(Counter(tuple(tuple(sorted(x)) for x in g) for g in surv))
print(Counter(sum(x.index(max(x)) for x in g)%3 for g in surv))
