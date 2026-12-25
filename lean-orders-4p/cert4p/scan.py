import itertools,sys,numpy as np
from collections import Counter,defaultdict
def msets(p,nu):
    out=set()
    for t in itertools.combinations_with_replacement(range(p),nu):
        c=min(tuple(sorted((a-x)%p for a in t)) for x in t)
        out.add(c)
    return sorted(out)
def run(p,nu):
    mu=4-nu; n=4*p
    cl=defaultdict(list)
    for c in msets(p,nu):
        cor=Counter((a-b)%p for a in c for b in c)
        cl[tuple(cor[d] for d in range(p))].append(c)
    surv=[]
    for K,L in cl.items():
        for q in itertools.product(L,repeat=4):
            def S(i,j): return Counter((a+b)%p for a in q[i] for b in q[j])
            s01,s23,s02,s13,s03,s12=S(0,1),S(2,3),S(0,2),S(1,3),S(0,3),S(1,2)
            for E in range(p):
                if all(s01[x]==s23[(-x-E)%p] for x in range(p)) and all(s02[x]==s13[(-x-E)%p] for x in range(p)) and all(s03[x]==s12[(-x-E)%p] for x in range(p)):
                    surv.append((q,E))
    res=[]
    cs=np.arange(p)
    for q,E in surv:
        if nu==4 and all(len(set(g))==1 for g in q): continue
        if nu==1: continue
        hs=[np.array([mu+p*Counter(g)[c] for c in range(p)],dtype=np.int64) for g in q]
        killed=None
        for r in range(1,p):
            X=[];Y=[]
            for i in range(4):
                lam=np.array([[(r*(c-b))%p for c in range(p)] for b in range(p)],dtype=np.int64)
                X.append(lam@hs[i]); Y.append((lam**2)@hs[i])
            x0,x1,x2,x3=np.ix_(X[0],X[1],X[2],X[3])
            y0,y1,y2,y3=np.ix_(Y[0],Y[1],Y[2],Y[3])
            f=x0+x1+x2+x3; Q=y0+y1+y2+y3
            pair=x0*x1+x0*x2+x0*x3+x1*x2+x1*x3+x2*x3
            B=np.ix_(cs,cs,cs,cs); bs=B[0]+B[1]+B[2]+B[3]
            v0=(-r*(bs+E))%p
            v=v0+p*((f-n*v0)//(n*p))
            val=n*Q+2*pair-(2*v+p)*n*f+v*(v+p)*n*n
            if (val<0).any(): killed=r;break
        if killed is None: res.append((q,E))
    return len(surv),res
if __name__=="__main__":
    p=int(sys.argv[1])
    for nu in [int(x) for x in sys.argv[2:]] or [2,3,4]:
        ns,res=run(p,nu)
        print(p,nu,"surv",ns,"unkilled",len(res),res[:8],flush=True)
