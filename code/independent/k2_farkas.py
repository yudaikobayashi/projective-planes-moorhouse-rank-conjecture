# exact Farkas certificates for the k=2 (p=7) LPs: y with A^T y >= 0 and b.y < 0
import itertools, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
import importlib.util, sys
p=7
def sh(h,t): return tuple(h[(y-t)%p] for y in range(p))
cells=list(itertools.product(range(p),repeat=3))
def build(hs):
    A=[];b=[]
    for i,j in itertools.combinations(range(4),2):
        for a in range(p):
            for bb in range(p):
                def val(c,k): return c[k] if k<3 else (-sum(c))%p
                A.append([1 if val(c,i)==a and val(c,j)==bb else 0 for c in cells]); b.append(hs[i][a]*hs[j][bb])
    return np.array(A),np.array(b)
for name,h0 in [("cross",(16,2,2,2,2,2,2)),("pair",(9,9,2,2,2,2,2))]:
    for u4 in range(p):
        hs=(h0,h0,h0,sh(h0,u4))
        A,b=build(hs)
        r=linprog(b,A_ub=-A.T,b_ub=np.zeros(A.shape[1]),bounds=(-1,1),method="highs-ds")
        y=[Fr(v).limit_denominator(1000) for v in r.x]
        ok=all(sum(y[k]*int(A[k,c]) for k in range(len(y)) if A[k,c])>=0 for c in range(A.shape[1]))
        val=sum(y[k]*int(b[k]) for k in range(len(y)))
        print(name,u4,"certificate valid:",ok and val<0,"b.y=",val)
