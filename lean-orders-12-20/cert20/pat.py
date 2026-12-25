# Support pattern instance (Prop 6.2 for p=5) as SAT, all solutions, then UNSAT with blocking clauses.
import itertools, sys
from pysat.solvers import Cadical153
p=5
inv={x:pow(x,-1,p) for x in range(1,p)}
def pidx(u):
    x,y,z=u
    if x: return 5*((y*inv[x])%p)+((z*inv[x])%p)
    if y: return 25+((z*inv[y])%p)
    assert z; return 30
reps=[None]*31
for u in itertools.product(range(p),repeat=3):
    if any(u):
        k=pidx(u)
        if reps[k] is None or True:
            pass
for k in range(25): reps[k]=(1,k//5,k%5)
for k in range(5): reps[25+k]=(0,1,k)
reps[30]=(0,0,1)
assert all(pidx(reps[k])==k for k in range(31))
def var(i,u): return 31*i+pidx(u)+1
def drop(d,i): return tuple(d[j] for j in range(4) if j!=i)
def build():
    cls=[]
    # F1
    for i in range(4):
        for e in [(1,0,0),(0,1,0),(0,0,1)]: cls.append((('f1',i,e),[-var(i,e)]))
    # F2: for each i and line (given by normal vector rep)
    for i in range(4):
        for k in range(31):
            nrm=reps[k]
            pts=sorted({pidx(u) for u in itertools.product(range(p),repeat=3) if any(u) and sum(a*b for a,b in zip(u,nrm))%p==0})
            assert len(pts)==6
            cls.append((('f2',i,k),[31*i+q+1 for q in pts]))
    # R: for each delta in F_5^4 nonzero (normalized), pairs
    seen=set()
    for d in itertools.product(range(p),repeat=4):
        if not any(d): continue
        # normalize first nonzero to 1
        f=next(x for x in d if x); dn=tuple((x*inv[f])%p for x in d)
        if dn!=d: continue
        if any(not any(drop(d,i)) for i in range(4)): continue
        for i,j in itertools.combinations(range(4),2):
            for k in range(4):
                if k in (i,j): continue
                cls.append((('r',d,i,j,k),[-var(i,drop(d,i)),-var(j,drop(d,j)),var(k,drop(d,k))]))
    return cls
def blk(d,e):
    # clause for Lambda=span(d,e)
    lits=[]
    for i in range(4):
        sp=set()
        for al in range(p):
            for be in range(p):
                if (al,be)==(0,0): continue
                u=tuple((al*x+be*y)%p for x,y in zip(drop(d,i),drop(e,i)))
                if any(u): sp.add(pidx(u))
        for q in sorted(sp): lits.append(-(31*i+q+1))
        for q in range(31):
            if q not in sp: lits.append(31*i+q+1)
    return lits
if __name__=="__main__":
    cls=build(); print(len(cls),'clauses')
    s=Cadical153(bootstrap_with=[c for _,c in cls])
    sols=[]
    while s.solve():
        m=[x>0 for x in s.get_model()[:124]]
        sols.append(m); s.add_clause([-(v+1) if m[v] else (v+1) for v in range(124)])
    print('solutions',len(sols))
    from collections import Counter
    print(Counter(tuple(sum(m[31*i:31*i+31]) for i in range(4)) for m in sols))
    # find Lambda for each solution: T = set of delta with all four true
    lam=[]
    P3=[d for d in itertools.product(range(p),repeat=4) if any(d) and d[next(i for i in range(4) if d[i])]==1]
    for m in sols:
        T=[d for d in P3 if all((not any(drop(d,i))) or m[31*i+pidx(drop(d,i))] for i in range(4))]
        assert len(T)==6,len(T)
        d,e=T[0],T[1]
        c=blk(d,e)
        assert all(((l>0)!=m[abs(l)-1]) for l in c), 'pattern not exactly linear'
        lam.append((d,e))
    import pickle; pickle.dump((sols,lam),open('pat_sols.pkl','wb'))
    print('all linear; distinct Lambda',len(set(lam)))
