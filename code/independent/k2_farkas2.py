import itertools, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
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
for name,h0,u4 in [("cross",(16,2,2,2,2,2,2),0),("pair",(9,9,2,2,2,2,2),5)]:
    hs=(h0,h0,h0,sh(h0,u4)); A,b=build(hs)
    # find y: A^T y >= 0, b.y <= -1 ; minimize sum |y| via y=yp-ym
    K=A.shape[0]
    c=np.ones(2*K)
    Aub=np.vstack([np.hstack([-A.T,A.T]), np.hstack([b,-b])[None,:]])
    bub=np.concatenate([np.zeros(A.shape[1]),[-1]])
    r=linprog(c,A_ub=Aub,b_ub=bub,bounds=(0,None),method="highs-ds")
    yr=r.x[:K]-r.x[K:]
    done=False
    for D in [10,100,1000,10**4,10**5,10**6]:
        y=[Fr(v).limit_denominator(D) for v in yr]
        ok=all(sum(y[k] for k in np.nonzero(A[:,cc])[0])>=0 for cc in range(A.shape[1]))
        val=sum(y[k]*int(b[k]) for k in range(K))
        if ok and val<0:
            print(name,u4,"exact certificate found, denom<=",D,"b.y=",val,"nonzeros",sum(1 for v in y if v)); done=True; break
    if not done: print(name,u4,"no exact certificate")
