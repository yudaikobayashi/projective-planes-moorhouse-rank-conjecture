"""Controls for Theorem V: real nets put into the rows() of theorem_v_lp.py: every equation must hold; then LP/IP must be feasible.
G=Z_5 x E; classes u=y (class 1), x, x+y, x+theta(y).  t_4 on {1,2,3}, t_3 on {1,2,4}, t_2 on {1,3,4}."""
import random,itertools
from collections import Counter
from theorem_v_lp import *
def rk(M,p):
    M=[list(r) for r in M];r=0
    for c in range(len(M[0]) if M else 0):
        pv=next((i for i in range(r,len(M)) if M[i][c]%p),None)
        if pv is None: continue
        M[r],M[pv]=M[pv],M[r]; iv=pow(M[r][c],-1,p); M[r]=[v*iv%p for v in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]%p: f=M[i][c]; M[i]=[(a-f*b)%p for a,b in zip(M[i],M[r])]
        r+=1
    return r
def reldim(net,cl,n,p):
    # net: list of points -> 4 line indices; relation space of the subnet cl
    rows=[]
    for P in net:
        r=[0]*(n*len(cl))
        for i,c in enumerate(cl): r[i*n+P[c]]=1
        rows.append(r)
    return n*len(cl)-rk(rows,p)
def check(net,lab,p,n,solve=True):
    """lab: component dict (class, j)->list over lines, class in 1..4, j in 2..4 (t_j)"""
    for P in net:
        for j in (2,3,4): assert sum(lab[i,j][P[i-1]] for i in range(1,5) if i!=j)%p==0
    pairs={2:(3,4),3:(2,4),4:(2,3)}
    N={i:Counter((lab[i,a][x],lab[i,b][x]) for x in range(n)) for i,(a,b) in pairs.items()}
    N=[{(x,y):N[i][x,y] for x in range(p) for y in range(p)} for i in (2,3,4)]
    # plug in
    cells,R,rhs,mult=rows(*N,p); A,B,C,_=build(*N,p)
    q=Counter(); N1=Counter(tuple(lab[1,j][x] for j in (2,3,4)) for x in range(n))
    for P in net:
        q[tuple((lab[i,a][P[i-1]],lab[i,b][P[i-1]]) for i,(a,b) in sorted(pairs.items()))]+=1
    val=[q[A[i],B[j],C[k]] for i,j,k,d in cells]; assert sum(val)==n*n
    for key in rhs: assert sum(val[v] for v in R.get(key,[]))==rhs[key],key
    for t in mult:
        for d in dlist(p):
            for x,mu in enumerate(mult[t]): assert sum(val[v] for v in R.get((t,d,x),[]))==mu*N1[d]
    M=[[lab[i,j][x] if i!=j else 0 for i in range(1,5) for x in range(n)] for j in (2,3,4)]
    const=[[1 if i==c else 0 for i in range(1,5) for x in range(n)] for c in range(1,5)]
    dimV=rk(M+const,p)-4
    out=['equations hold','dimV',dimV,'support',[sum(v>0 for v in M.values()) for M in N]]
    if solve: out+=['LP',lp(*N,p)[0]]; 
    if solve and len(cells)<9000: out+=['IP',ip(*N,p,60)[0]]
    return out
def grp20():
    G=[(a,b) for a in range(5) for b in range(4)]; ix={g:i for i,g in enumerate(G)}
    return G,ix,lambda g,h:((g[0]+h[0])%5,g[1]^h[1]),lambda g:((-g[0])%5,g[1])
def orth(G,ix,add,seed):
    from ortools.sat.python import cp_model
    m=cp_model.CpModel();n=len(G);v=[[m.NewBoolVar('') for _ in G] for _ in G]
    # x+y, x+theta y orthogonal: theta and y-theta(y) permutations
    neg=lambda g:((-g[0])%5,g[1])
    for i in range(n): m.AddExactlyOne(v[i]); m.AddExactlyOne(v[j][i] for j in range(n))
    for k in range(n): m.AddExactlyOne(v[i][j] for i in range(n) for j in range(n) if ix[add(G[i],neg(G[j]))]==k)
    m.Add(v[0][0]==1); s=cp_model.CpSolver(); s.parameters.random_seed=seed; s.parameters.num_workers=1
    r=random.Random(seed); m.Maximize(sum(r.randint(0,5)*v[i][j] for i in range(n) for j in range(n))); s.parameters.max_time_in_seconds=2
    assert s.Solve(m) in (2,4)
    return [next(j for j in range(n) if s.Value(v[i][j])) for i in range(n)]
if __name__=='__main__':
    G,ix,add,neg=grp20(); n=20;p=5
    ths=[orth(G,ix,add,s) for s in range(4)]
    w=[0,2,3,1]; ths.append([ix[(2*a%5,w[b])] for a,b in G])
    for th in ths:
        net=[(iy,ix_,ix[add(G[ix_],G[iy])],ix[add(G[ix_],G[th[iy]])]) for iy in range(n) for ix_ in range(n)]
        assert all(len({(P[i],P[j]) for P in net})==n*n for i,j in itertools.combinations(range(4),2))
        sp_=[reldim(net,c,n,p) for c in itertools.combinations(range(4),3)]
        pi=[g[0] for g in G]; pt=[G[t][0] for t in th]
        lab={}
        # t4: x+y-(x+y); t3: x+th y-(x+th y); t2: (x+y)-(x+th y)-(y-th y)
        lab[1,4]=pi; lab[2,4]=pi; lab[3,4]=[-v%5 for v in pi]
        lab[1,3]=[2*v%5 for v in pt]; lab[2,3]=[2*v%5 for v in pi]; lab[4,3]=[-2*v%5 for v in pi]
        lab[1,2]=[(b-a)%5 for a,b in zip(pi,pt)]; lab[3,2]=pi; lab[4,2]=[-v%5 for v in pi]
        print('order 20 group net: dim N of {1,2,3},{1,2,4},{1,3,4},{2,3,4} =',sp_,check(net,lab,p,n),flush=True)
    # order 25: E=F_5^2, x, y, x+y, x+Ay
    n=25; V=[(a,b) for a in range(5) for b in range(5)]; iv={g:i for i,g in enumerate(V)}
    ad=lambda g,h:((g[0]+h[0])%5,(g[1]+h[1])%5); ap=lambda A,g:((A[0]*g[0]+A[1]*g[1])%5,(A[2]*g[0]+A[3]*g[1])%5)
    r=random.Random(1)
    for A in ((2,0,0,3),(0,2,1,1),(1,1,1,0),(2,1,0,2)):
      net=[(iy,jx,iv[ad(V[jx],V[iy])],iv[ad(V[jx],ap(A,V[iy]))]) for iy in range(n) for jx in range(n)]
      if not all(len({(P[i],P[j]) for P in net})==n*n for i,j in itertools.combinations(range(4),2)): print('A',A,'not a net'); continue
      for tr_ in range(6):
        f,g,h=[r.choice([(1,0),(0,1),(1,1),(1,2),(2,1),(3,1)]) for _ in range(3)]
        dot=lambda f,v:(f[0]*v[0]+f[1]*v[1])%5
        F=[dot(f,v) for v in V];Gg=[dot(g,v) for v in V];H=[dot(h,v) for v in V]
        lab={(1,4):F,(2,4):F,(3,4):[-v%5 for v in F],
             (1,3):[dot(g,ap(A,v)) for v in V],(2,3):Gg,(4,3):[-v%5 for v in Gg],
             (1,2):[(dot(h,ap(A,v))-dot(h,v))%5 for v in V],(3,2):H,(4,2):[-v%5 for v in H]}
        print('order 25 A',A,f,g,h,check(net,lab,p,n,solve=(tr_<3)),flush=True)
    # prime order: every orthomorphism theta of Z_p, theta(0)=0; classes y, x, x+y, x+theta(y)
    for p in (5,7):
        cnt=Counter()
        for th in itertools.permutations(range(1,p)):
            th=(0,)+th
            if len({(y-th[y])%p for y in range(p)})<p: continue
            net=[(y,x,(x+y)%p,(x+th[y])%p) for y in range(p) for x in range(p)]
            sp_=tuple(reldim(net,c,p,p) for c in itertools.combinations(range(4),3))
            lab={(1,4):list(range(p)),(2,4):list(range(p)),(3,4):[-v%p for v in range(p)],
                 (1,3):list(th),(2,3):list(range(p)),(4,3):[-v%p for v in range(p)],
                 (1,2):[(y-th[y])*(-1)%p for y in range(p)],(3,2):list(range(p)),(4,2):[-v%p for v in range(p)]}
            r=check(net,lab,p,p,solve=False)
            cnt[sp_,'dimV',r[2],'dim N/const',reldim(net,(0,1,2,3),p,p)-3]+=1
        print('prime order',p,dict(cnt),flush=True)
