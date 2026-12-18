# Independent of CP-SAT: depth-first search with forward checking (MRV) for F satisfying the net conditions (same model as net_sat.py).
import itertools, sys, time
sys.setrecursionlimit(10000)
p=5; V=[1,2,3,4]
def run(k1,k2,l1,l2,full=False):
    Vs=list(range(p)) if full else V
    pts=list(itertools.product(range(p),Vs,range(p),Vs))
    dom={}; keys={}
    for P in pts:
        a1,c1,a2,c2=P
        dom[P]=set()
        for f in Vs:
            g=(-c1-c2-f)%p
            if g not in Vs: continue
            lab=((a1,c1),(a2,c2),((-a1-a2)%p,f),((-(k1*a1+k2*a2+l1*c1+l2*c2))%p,g))
            dom[P].add(f)
            keys[(P,f)]=[(i,j,lab[i],lab[j]) for i,j in itertools.combinations(range(4),2) if not (i,j)==(0,1)]
    # key -> list of (P,f)
    users={}
    for (P,f),ks in keys.items():
        for k in ks: users.setdefault(k,[]).append((P,f))
    assign={}
    nodes=[0]
    def choose():
        best=None
        for P in pts:
            if P in assign: continue
            if best is None or len(dom[P])<len(dom[best]): best=P
            if len(dom[best])<=1: break
        return best
    def rec():
        nodes[0]+=1
        P=choose()
        if P is None: return True
        for f in list(dom[P]):
            removed=[]; ok=True
            assign[P]=f
            for k in keys[(P,f)]:
                for (Q,h) in users[k]:
                    if Q!=P and Q not in assign and h in dom[Q]:
                        dom[Q].discard(h); removed.append((Q,h))
                        if not dom[Q]: ok=False
            if ok and rec(): return True
            for Q,h in removed: dom[Q].add(h)
            del assign[P]
        return False
    t=time.time(); r=rec()
    return r, nodes[0], round(time.time()-t,2)
for par in [(1,2,1,1),(1,2,1,3),(2,3,4,1),(3,1,2,4)]:
    print(par, run(*par), flush=True)
print('order25 control', run(1,2,1,1,full=True))
