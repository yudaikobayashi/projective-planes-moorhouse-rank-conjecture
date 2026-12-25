"""Theorem V (notes/theorem_v.md), order 20, p = 5: the cases k = 2 and k = 1.
Label-level LP/IP. Unknown q(l2,l3,l4)>=0 (number of points with these labels),
N1(d)>=0 (class-1 lines with label d in F_p^3).
labels: class2 (a23,a24), class3 (a32,a34), class4 (a42,a43);
class1: a12=-(a32+a42), a13=-(a23+a43), a14=-(a24+a34)."""
import itertools
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
from ortools.sat.python import cp_model
def build(N2,N3,N4,p):
    A,B,C=[sorted(k for k in N if N[k]>0) for N in (N2,N3,N4)]
    cells=[(i,j,k,((-(b[0]+c[0]))%p,(-(a[0]+c[1]))%p,(-(a[1]+b[1]))%p))
        for i,a in enumerate(A) for j,b in enumerate(B) for k,c in enumerate(C)]
    return A,B,C,cells
def rows(N2,N3,N4,p):
    A,B,C,cells=build(N2,N3,N4,p); nq=len(cells); R={}; rhs={}
    for i,a in enumerate(A):
        for j,b in enumerate(B): rhs['23',i,j]=N2[a]*N3[b]
        for k,c in enumerate(C): rhs['24',i,k]=N2[a]*N4[c]
    for j,b in enumerate(B):
        for k,c in enumerate(C): rhs['34',j,k]=N3[b]*N4[c]
    for v,(i,j,k,d) in enumerate(cells):
        for key in (('23',i,j),('24',i,k),('34',j,k),('12',d,i),('13',d,j),('14',d,k)): R.setdefault(key,[]).append(v)
    mult={'12':[N2[a] for a in A],'13':[N3[b] for b in B],'14':[N4[c] for c in C]}
    return cells,R,rhs,mult
def dlist(p): return list(itertools.product(range(p),repeat=3))
def lp(N2,N3,N4,p):
    cells,R,rhs,mult=rows(N2,N3,N4,p); nq=len(cells); di={d:nq+i for i,d in enumerate(dlist(p))}
    I=[];J=[];V=[];b=[];r=0
    keys=list(rhs)+[(t,d,x) for t in mult for d in di for x in range(len(mult[t]))]
    for key in keys:
        for v in R.get(key,[]): I.append(r);J.append(v);V.append(1.)
        if key in rhs: b.append(rhs[key])
        else: I.append(r);J.append(di[key[1]]);V.append(-float(mult[key[0]][key[2]])); b.append(0.)
        r+=1
    M=sp.csr_matrix((V,(I,J)),shape=(r,nq+p**3))
    res=linprog(np.zeros(nq+p**3),A_eq=M,b_eq=b,bounds=(0,None),method='highs')
    return res.status,res.message[:60],(M,np.array(b))
def ip(N2,N3,N4,p,tl=600,extra=None,workers=8):
    cells,R,rhs,mult=rows(N2,N3,N4,p); m=cp_model.CpModel()
    n=sum(N2.values())
    ub=[min(rhs['23',i,j],rhs['24',i,k],rhs['34',j,k]) for i,j,k,d in cells]
    q=[m.NewIntVar(0,u,'') for u in ub]; N1={d:m.NewIntVar(0,n,'') for d in dlist(p)}
    m.Add(sum(N1.values())==n)
    for key in rhs: m.Add(sum(q[v] for v in R.get(key,[]))==rhs[key])
    for t in mult:
        for d in N1:
            for x,mu in enumerate(mult[t]): m.Add(sum(q[v] for v in R.get((t,d,x),[]))==mu*N1[d])
    if extra: extra(m,q,N1,cells)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=workers
    st=s.Solve(m)
    sol=None
    if st in (2,4): sol=({d:s.Value(N1[d]) for d in N1 if s.Value(N1[d])},[(cells[v],s.Value(q[v])) for v in range(len(q)) if s.Value(q[v])])
    return s.StatusName(st),s.WallTime(),sol
def ridge(hs,p,m):
    """hs: {slope s: h_s}; N(x,y)=(sum h_s(x+s y)-(k-1)m')/p, n=sum h"""
    n=sum(next(iter(hs.values()))); k=len(hs); N={}
    for x in range(p):
        for y in range(p):
            v=p*sum(h[(x+s*y)%p] for s,h in hs.items())-(k-1)*n
            assert v%(p*p)==0; v//=p*p; assert v>=0; N[x,y]=v
    assert sum(N.values())==n
    return N
def cert(N2,N3,N4):
    """integer y with y^T M>=0 for all columns and y.b<0, checked in exact arithmetic"""
    _,_,(M,b)=lp(N2,N3,N4,p); M=sp.csr_matrix(M); r=M.shape[0]
    # min sum|y| st y^T M>=0, y.b=-1
    A=sp.hstack([-M.T,M.T]).tocsr()
    res=linprog(np.ones(2*r),A_ub=A,b_ub=np.zeros(M.shape[1]),A_eq=np.hstack([b,-b])[None,:],b_eq=[-1],bounds=(0,None),method='highs')
    assert res.status==0,res.message
    y=res.x[:r]-res.x[r:]
    Mi=M.tocoo(); I=Mi.row;J=Mi.col;V=np.rint(Mi.data).astype(int); assert abs(V-Mi.data).max()==0
    for D in list(range(1,400))+[720,1000,5040,10000,25200,10**5,10**6]:
        for base in (1.,1/max(abs(y))):
            Y=np.rint(y*base*D).astype(object)
            col=[0]*M.shape[1]
            for i,j,v in zip(I,J,V): col[j]+=Y[i]*int(v)
            val=sum(int(Y[i])*int(round(b[i])) for i in range(r))
            if min(col)>=0 and val<0: return D,float(base),val,sum(1 for t in Y if t)
    return None
def psi_ip(gs,p):
    """the same system with integer q; number of points with psi_i=x, psi_j=y is p^2 g_i(x)g_j(y)"""
    m=cp_model.CpModel(); q={c:m.NewIntVar(0,p*p*max(map(max,gs))**2,'') for c in itertools.product(range(p),repeat=3)}
    val=lambda c:c+((-sum(c))%p,)
    for i,j in itertools.combinations(range(4),2):
        for x in range(p):
            for y in range(p): m.Add(sum(v for c,v in q.items() if val(c)[i]==x and val(c)[j]==y)==p*p*gs[i][x]*gs[j][y])
    s=cp_model.CpSolver(); s.parameters.num_workers=1; st=s.Solve(m); assert st!=0
    return st in (2,4)
def ac(g): return tuple(sum(g[c]*g[(c+d)%p] for c in range(p)) for d in range(p))
def tr(g,u): return tuple(g[(c-u)%len(g)] for c in range(len(g)))
def psi_run(p,m):
    G=[tuple(c.count(x) for x in range(p)) for c in itertools.combinations_with_replacement(range(p),m)]
    G=[g for g in G if max(g)<m]
    can=lambda g:min(tr(g,u) for u in range(p)); reps=sorted(set(map(can,G))); ok=[];tested=0
    cells=list(itertools.product(range(p),repeat=3))
    for a in reps:
        H=[g for g in reps if ac(g)==ac(a)]
        if a!=min(H): continue
        for g2,g3,g4 in itertools.product(H,repeat=3):
            for g1 in [tr(g,u) for g in H for u in range(p)]:
                A=[];b=[];gs=(g2,g3,g4,g1)
                val=[(x,y,z,(-x-y-z)%p) for x,y,z in cells]
                for i,j in itertools.combinations(range(4),2):
                    for x in range(p):
                        for y in range(p): A.append([1. if v[i]==x and v[j]==y else 0. for v in val]); b.append(gs[i][x]*gs[j][y])
                tested+=1
                r=linprog(np.zeros(len(cells)),A_eq=np.array(A),b_eq=b,bounds=(0,None),method='highs')
                e=psi_ip(gs,p)
                assert e==(r.status==0),gs
                if r.status==0: ok.append((g2,g3,g4,g1))
    print('k=1, words: p',p,'m',m,'quadruples',tested,'(LP and integer CP-SAT agree); feasible:',ok,flush=True)
if __name__=='__main__':
    p=5
    for name,F in (('{u,u}',[0,0]),('{u,u+1}',[0,1]),('{u,u+2}',[0,2])):
        h=[2+5*F.count(c) for c in range(5)]; N=ridge({1:h,4:h},p,4)
        print('k=2',name,'LP status',lp(N,N,N,p)[0],'(2 = infeasible); integer:',ip(N,N,N,p)[0],'; exact Farkas certificate (scale, base, y.b, nonzeros):',cert(N,N,N),flush=True)
    psi_run(5,4)
    g=[0,1,1,1,1]; N={(x,y):g[(x+y)%5] for x in range(5) for y in range(5)}
    print('k=1, g=J-x^0: LP status',lp(N,N,N,p)[0],'(0 = feasible); integer:',ip(N,N,N,p)[0],flush=True)
