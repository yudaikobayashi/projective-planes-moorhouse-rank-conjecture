"""Theorem V, p = 3 (order 12), k = 1: the search for the 4-net itself (written before reading the author's programs).
Common class 4. Classes 1,2,3: labels (a12,a13), (a21,a23), (a31,a32) in F_3^2, distribution g(x+y), g = (2,1,1) (words + translation).
Class 4: label (a41,a42,a43) = -(a21+a31, a12+a32, a13+a23); g_4 = (2,1,1), sum of the label = psi_4.
(a) label level: q(l1,l2,l3) and N_4 integers, all pair counts;  (b) line level: 12+12+12 labelled lines, class-4 lines explicit (CaDiCaL + CP-SAT).
Control: g = (1,1,1), order 9 (AG(2,3) must be found); drop: condition (3,4) removed."""
import itertools,sys,time
from ortools.sat.python import cp_model
from pysat.solvers import Cadical153
P=3
def lab(g): return [(x,y) for x in range(P) for y in range(P) for _ in range(g[(x+y)%P])]
def L4(a,b,c): return ((-b[0]-c[0])%P,(-a[0]-c[1])%P,(-a[1]-b[1])%P)
T=list(itertools.product(range(P),repeat=3))
def label_ip(g,g4,tl=300):
    n=sum(g)*P; U=sorted(set(lab(g))); N={u:g[sum(u)%P] for u in U}; m=cp_model.CpModel()
    q={t:m.NewIntVar(0,min(N[t[0]]*N[t[1]],N[t[0]]*N[t[2]],N[t[1]]*N[t[2]]),'') for t in itertools.product(U,repeat=3)}
    N4={d:m.NewIntVar(0,n,'') for d in T}
    for i,j in ((0,1),(0,2),(1,2)):
        for a in U:
            for b in U: m.Add(sum(v for t,v in q.items() if t[i]==a and t[j]==b)==N[a]*N[b])
    for i in range(3):
        for a in U:
            for d in T: m.Add(sum(v for t,v in q.items() if t[i]==a and L4(*t)==d)==N[a]*N4[d])
    if g4:
        for s in range(P): m.Add(sum(N4[d] for d in T if sum(d)%P==s)==P*g4[s])
    s=cp_model.CpSolver(); s.parameters.num_workers=8; s.parameters.max_time_in_seconds=tl; st=s.Solve(m)
    return s.StatusName(st),round(s.WallTime(),1),({d:s.Value(N4[d]) for d in T if s.Value(N4[d])} if st in(2,4) else None)
def label_lp(g):
    """the same system over the rationals (N_4 free); if infeasible, an integer Farkas vector checked exactly"""
    import numpy as np, scipy.sparse as sp
    from scipy.optimize import linprog
    U=sorted(set(lab(g))); N={u:g[sum(u)%P] for u in U}; R={}; rhs={}; var=list(itertools.product(U,repeat=3)); nv=len(var)
    for v,t in enumerate(var):
        for i,j in ((0,1),(0,2),(1,2)): R.setdefault((i,j,t[i],t[j]),[]).append((v,1)); rhs[i,j,t[i],t[j]]=N[t[i]]*N[t[j]]
        for i in range(3): R.setdefault((i,3,t[i],L4(*t)),[]).append((v,1))
    for i in range(3):
        for a in U:
            for e,d in enumerate(T): R.setdefault((i,3,a,d),[]).append((nv+e,-N[a]))
    K=list(R); I=[];J=[];W=[]
    for r,k in enumerate(K):
        for v,w in R[k]: I.append(r);J.append(v);W.append(w)
    A=sp.csr_matrix((W,(I,J)),shape=(len(K),nv+27)); b=np.array([rhs.get(k,0) for k in K]); At=A.T.tocsr()
    r=linprog(np.zeros(nv+27),A_eq=A.astype(float),b_eq=b,bounds=(0,None),method='highs')
    if r.status==0: return 'feasible',{d:round(float(r.x[nv+e]),3) for e,d in enumerate(T) if r.x[nv+e]>1e-9}
    q=linprog(b,A_ub=-At.astype(float),b_ub=np.zeros(nv+27),bounds=(-1,1),method='highs')
    for D in list(range(1,3000))+[10**5,10**6,10**7]:
        Y=np.rint(q.x*D).astype(np.int64)
        if (At.astype(np.int64)@Y).min()>=0 and int(Y@b)<0: return 'infeasible, exact Farkas certificate',D,int(Y@b)
    return 'infeasible (float)',q.fun
def dists4(g4):
    """N_4: (a_4j, psi_4) = (x,c) exactly g_4(c) times, j=1,2,3 (rule (R) at (beta,beta,alpha+beta)); up to shifts (r,s,t), r+s+t=0"""
    lev=[]
    for c in range(P):
        pl=[(x,y,(c-x-y)%P) for x in range(P) for y in range(P)]; k=g4[c]; o=[]
        for mult in itertools.product(range(k+1),repeat=9):
            if sum(mult)==P*k and all(sum(v for v,d in zip(mult,pl) if d[i]==x)==k for i in range(3) for x in range(P)): o.append([d for v,d in zip(mult,pl) for _ in range(v)])
        lev.append(o)
    seen={}
    for z in itertools.product(*lev):
        ds=sorted(sum(z,[])); 
        key=min(tuple(sorted(((d[0]+r)%P,(d[1]+s)%P,(d[2]-r-s)%P) for d in ds)) for r in range(P) for s in range(P)); seen[key]=1
    return sorted(seen)
def build(g,X4,drop=False):
    n=sum(g)*P; A=lab(g); cnt=itertools.count(1); cl=[]
    # z[a,b,c,d]: point on lines a,b,c,d of classes 1..4 ; labels must match
    by={}
    for d,l in enumerate(X4): by.setdefault(l,[]).append(d)
    V=[]
    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in by.get(L4(A[a],A[b],A[c]),[]): V.append((a,b,c,d))
    groups={}
    for v,t in enumerate(V):
        for i,j in itertools.combinations(range(4),2):
            if drop and (i,j)==(2,3): continue
            groups.setdefault((i,j,t[i],t[j]),[]).append(v)
    need=(6-(1 if drop else 0))*n*n
    return n,V,groups,need
def symbreak(g,X4,V): return []
def cadical(n,V,groups,need):
    if len(groups)<need: return False,None
    s=Cadical153(); top=[len(V)]
    def amo(L):
        if len(L)<=5:
            for a,b in itertools.combinations(L,2): s.add_clause([-a,-b])
        else:
            top[0]+=1; y=top[0]; amo(L[:4]+[y]); amo(L[4:]+[-y])
    for L in groups.values():
        L=[v+1 for v in L]; s.add_clause(L); amo(L)
    r=s.solve(); sol=[V[v-1] for v in s.get_model()[:len(V)] if v>0] if r else None; s.delete(); return r,sol
def cpsat(n,V,groups,need,tl=300):
    if len(groups)<need: return 'INFEASIBLE',None
    m=cp_model.CpModel(); x=[m.NewBoolVar('') for _ in V]
    for L in groups.values(): m.AddExactlyOne([x[v] for v in L])
    s=cp_model.CpSolver(); s.parameters.num_workers=8; s.parameters.max_time_in_seconds=tl; st=s.Solve(m)
    return s.StatusName(st),([V[v] for v in range(len(V)) if s.Value(x[v])] if st in(2,4) else None)
def is_net(n,S): return len(S)==n*n and all(len({(t[i],t[j]) for t in S})==n*n for i,j in itertools.combinations(range(4),2))
if __name__=='__main__':
    what=sys.argv[1]; t0=time.time()
    if what=='label':
        print('order 12, LP:',label_lp((2,1,1)),flush=True); print('order 9, LP:',label_lp((1,1,1))[0]); print('order 12, N_4 free:',label_ip((2,1,1),None),flush=True)
        print('order 12, label level:',label_ip((2,1,1),(2,1,1)),flush=True)
        print('order 9 control, label level:',label_ip((1,1,1),None),flush=True)
    else:
        g=(1,1,1) if what=='ctrl9' else (2,1,1); D4=dists4(g); print(what,'class-4 distributions up to shifts:',len(D4),flush=True); res=[]
        for X4 in D4:
            b=build(g,X4,what=='drop'); t=time.time()
            r,sol=cadical(*b) if 'cp' not in sys.argv else cpsat(*b); 
            if sol and what!='drop': assert is_net(b[0],sol)
            res.append(r); print(' ',X4,len(b[1]),r,round(time.time()-t,1),flush=True)
        print(what,{r:res.count(r) for r in set(res)},round(time.time()-t0,1))
