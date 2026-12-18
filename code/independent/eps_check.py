# Prop. 8.2: count eps in {±1}^H with sum_h eps_h h^i = 0 mod p for i=0..J. J=k/2 (claim: none), control J=k/2-1.
import itertools, numpy as np
def isprime(n): return n>1 and all(n%q for q in range(2,int(n**.5)+1))
tot={}; ctrl=0; ctrl_cases=0
for p in range(11,400):
    if not isprime(p): continue
    g=next(x for x in range(2,p) if all(pow(x,(p-1)//q,p)!=1 for q in range(2,p) if (p-1)%q==0 and isprime(q)))
    for k in range(4,min(18,(p-1)//2)+1,2):
        if (p-1)%k: continue
        d=(p-1)//k; H=[pow(g,d*t,p) for t in range(k)]
        V=np.array([[pow(h,i,p) for h in H] for i in range(k//2+1)],dtype=np.int64)
        E=np.array(list(itertools.product([1,-1],repeat=k-1)),dtype=np.int64)
        E=np.hstack([np.ones((len(E),1),dtype=np.int64),E])  # eps_1 = +1 wlog
        S=(E@V.T)%p
        n_full=int(np.all(S==0,axis=1).sum())
        n_ctrl=int(np.all(S[:,:k//2]==0,axis=1).sum())
        tot[(p,k)]=n_full; ctrl+=n_ctrl>0; ctrl_cases+=1
print("cases",len(tot),"with J=k/2 solutions:",[c for c,v in tot.items() if v])
print("control J=k/2-1: cases with solutions",ctrl,"of",ctrl_cases)
