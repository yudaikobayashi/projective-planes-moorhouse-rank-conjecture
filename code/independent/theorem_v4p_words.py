"""Theorem V for all 4p (notes/theorem_v.md, 12.5): the word systems for p = 3, 5, 7 (and controls), written before reading the author's programs.
A word (psi_1..psi_4), sum 0, has pair marginals; unknown q >= 0 on F_p^3 (psi_1,psi_2,psi_3).
Every infeasible system gets an integer Farkas vector y (y^T A >= 0, y.b < 0), checked with Python integers."""
import itertools, sys, time
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
def system(p):
    cells=list(itertools.product(range(p),repeat=3)); I=[];J=[]
    pairs=list(itertools.combinations(range(4),2))
    for v,c in enumerate(cells):
        c=c+((-sum(c))%p,)
        for t,(i,j) in enumerate(pairs): I.append(t*p*p+c[i]*p+c[j]); J.append(v)
    return pairs,sp.csr_matrix((np.ones(len(I)),(I,J)),shape=(6*p*p,p**3))
def solve(p,h,S,scale=1):
    """h: four distributions; marginals h_i(x)h_j(y)/scale. returns True (feasible) or raises if no certificate"""
    pairs,A=S; b=np.array([h[i][x]*h[j][y]//scale for i,j in pairs for x in range(p) for y in range(p)],dtype=float)
    r=linprog(np.zeros(p**3),A_eq=A,b_eq=b,bounds=(0,None),method='highs')
    if r.status==0:
        assert np.abs(A@r.x-b).max()<1e-6; return True
    n=len(b); At=A.T.tocsr()
    r=linprog(b,A_ub=-At,b_ub=np.zeros(p**3),bounds=(-1,1),method='highs')      # min y.b, y^T A>=0, |y|<=1
    assert r.status==0 and r.fun<-1e-7,(h,r.status)
    q=linprog(np.ones(2*n),A_ub=sp.hstack([-At,At]).tocsr(),b_ub=np.zeros(p**3),A_eq=np.hstack([b,-b])[None,:],b_eq=[-1],bounds=(0,None),method='highs')
    for y in [r.x]+([q.x[:n]-q.x[n:]] if q.status==0 else []):
        for base in (1.,1/np.abs(y).max()):
            for D in list(range(1,200))+[720,2520,5040,10**4,10**5,10**6,10**7]:
                Y=np.rint(y*base*D).astype(np.int64)
                # integer slack repair: raise the 12-marginal by the worst violation is not needed when min>=0
                if (At.astype(np.int64)@Y).min()>=0 and int(sum(int(u)*int(v) for u,v in zip(Y,b)))<0: return False
    # repair with a constant on the first block: sum over block 1 of y adds eps to every cell
    Y=np.rint(r.x*10**7).astype(np.int64); d=int((At.astype(np.int64)@Y).min()); Y[:p*p]-=min(d,0)
    assert (At.astype(np.int64)@Y).min()>=0 and int(sum(int(u)*int(v) for u,v in zip(Y,b)))<0,('no certificate',h)
    return False
def ac(g): p=len(g); return tuple(sum(g[c]*g[(c+d)%p] for c in range(p)) for d in range(p))
def tr(g,u): p=len(g); return tuple(g[(c-u)%p] for c in range(p))
def dists(p,m): return [tuple(c.count(x) for x in range(p)) for c in itertools.combinations_with_replacement(range(p),m)]
def conv(a,b,p): return [sum(a[x]*b[(s-x)%p] for x in range(p)) for s in range(p)]
def convok(g,p):
    for (i,j),(k,l) in (((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))):
        a=conv(g[i],g[j],p); b=conv(g[k],g[l],p)
        if any(a[s]!=b[-s%p] for s in range(p)): return False
    return True
def k1(p,m,full=False):
    S=system(p); G=[g for g in dists(p,m) if max(g)<m]; ok=[]; n=0; pre=0
    if full: it=itertools.product(G,repeat=4)
    else:   # g1,g2,g3 up to translation (compensated in g4); all four homometric
        R=sorted({min(tr(g,u) for u in range(p)) for g in G})
        it=((a,b,c,d) for a in R for b in R if ac(b)==ac(a) for c in R if ac(c)==ac(a) for d in G if ac(d)==ac(a))
    for g in it:
        pre+=1
        if not full and not convok(g,p): continue
        n+=1
        if solve(p,g,S): ok.append(g)
    print(f'k=1 p={p} m={m} {"no filter" if full else "translations, homometry"}: {pre} quadruples, {n} systems, solvable {len(ok)}',flush=True)
    return ok
def shapes(p,F,mu,name):
    """all four components are translates of mu+pF (up to reflection automatically among translates for X, Pi)"""
    S=system(p); H=sorted({tr(tuple(mu+p*F.count(c) for c in range(p)),u) for u in range(p)}); h0=tuple(mu+p*F.count(c) for c in range(p))
    r=[solve(p,(h0,h0,h0,h),S,1) for h in H]
    print(f'p={p} {name}: {len(H)} cases, solvable {sum(r)}',flush=True); return sum(r)
if __name__=='__main__':
    t=time.time()
    ok=k1(3,4,True); print('  all J+delta_u, sum u=0:',all(sorted(g)==[1,1,2] for q in ok for g in q) and all(sum(g.index(2) for g in q)%3==0 for q in ok))
    print('  up to translation:',k1(3,4))
    print('  p=5:',k1(5,4))
    ok=k1(7,4); assert not ok
    print('control n=p^2 (m=p, all g=J, solvable expected):',[solve(p,((1,)*p,)*4,system(p)) for p in (3,5,7)])
    print('control m=3,p=3:',len(k1(3,3)))
    shapes(7,[0,0],2,'cross')
    for d in (1,2,3): shapes(7,[0,d],2,f'pair, spacing {d}')
    shapes(5,[0,0],2,'cross'); shapes(5,[0,1],2,'pair 1'); shapes(5,[0,2],2,'pair 2')
    if len(sys.argv)>1:
        for p in (11,13):
            shapes(p,[0,0],2,'cross'); shapes(p,[0,1],2,'pair 1')
        shapes(13,[0],3,'IV')
    print('time',round(time.time()-t))
