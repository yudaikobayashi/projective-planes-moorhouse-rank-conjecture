# Control: group 4-net of order 12 over G = Z3 x Z2^2: classes x, y, x+y, x+theta(y).
# Expect: all four 3-subnets special (F_3), coherent type (span of t_j mod constants = 2),
# rules F1/F2/R hold, supports are lines (linear type), and on Lambda every psi is constant.
import itertools, cmath, math, json
p=3
G=[(a,b,c) for a in range(3) for b in range(2) for c in range(2)]
gi={g:k for k,g in enumerate(G)}
add=lambda u,v:((u[0]+v[0])%3,(u[1]+v[1])%2,(u[2]+v[2])%2)
theta=lambda u:((-u[0])%3, u[2], (u[1]+u[2])%2)   # omega=[[0,1],[1,1]] order 3
n=12
pts=[(x,y) for x in G for y in G]
lines=[lambda P:gi[P[0]], lambda P:gi[P[1]], lambda P:gi[add(P[0],P[1])], lambda P:gi[add(P[0],theta(P[1]))]]
# check net
for i,j in itertools.combinations(range(4),2):
    assert len(set((lines[i](P),lines[j](P)) for P in pts))==n*n
def nullspace_mod(rows,ncols,p):
    M=[r[:] for r in rows]; piv=[]; r=0
    for c in range(ncols):
        k=next((i for i in range(r,len(M)) if M[i][c]%p),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; inv=pow(M[r][c],p-2,p); M[r]=[(v*inv)%p for v in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]%p:
                f=M[i][c]; M[i]=[(a-f*b)%p for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
    free=[c for c in range(ncols) if c not in piv]; basis=[]
    for f in free:
        v=[0]*ncols; v[f]=1
        for i,c in enumerate(piv): v[c]=(-M[i][f])%p
        basis.append(v)
    return basis
def words(classes):
    cols=len(classes)*n
    rows=[]
    for P in pts:
        r=[0]*cols
        for k,i in enumerate(classes): r[k*n+lines[i](P)]=1
        rows.append(r)
    return nullspace_mod(rows,cols,p)
def rank_mod(vecs,p):
    return len(vecs[0])-len(nullspace_mod(vecs,len(vecs[0]),p)) if vecs else 0
print("dim N (4-net):",len(words([0,1,2,3])))
t={}
for j in range(4):
    cl=[i for i in range(4) if i!=j]
    B=words(cl)
    print("3-net without class",j+1,"dim N =",len(B))
    # pick a basis vector that is not constant on classes
    for v in B:
        comp=[v[k*n:(k+1)*n] for k in range(3)]
        if any(len(set(c))>1 for c in comp): break
    full={cl[k]:comp[k] for k in range(3)}; full[j]=[0]*n
    # normalise: subtract constants so sum is exactly 0 (shift class components to have value at line 0 = 0 except last)
    t[j]=[full[i] for i in range(4)]
# check balanced
for j in range(4):
    for i in range(4):
        if i!=j:
            c=t[j][i]; assert sorted(c.count(v) for v in range(p))==[4,4,4]
# span of t_j mod constants: append constant vectors (class indicator) and compute rank
const=[[1 if k//n==i else 0 for k in range(4*n)] for i in range(4)]
tv=[sum(t[j],[]) for j in range(4)]
print("rank(constants)=",rank_mod(const,p)," rank(constants+t)=",rank_mod(const+tv,p),"-> span of t mod const =",rank_mod(const+tv,p)-rank_mod(const,p))
# check exact sum zero for each t_j at each point (up to a constant)
for j in range(4):
    s=set(sum(t[j][i][lines[i](P)] for i in range(4))%p for P in pts); assert len(s)==1
    # absorb constant into a class component
    cst=s.pop(); k=[i for i in range(4) if i!=j][0]; t[j][k]=[(v-cst)%p for v in t[j][k]]
z=cmath.exp(2j*math.pi/p)
def norm(v):
    for a in v:
        if a%p:
            inv=pow(a,p-2,p); return tuple((x*inv)%p for x in v)
P2=sorted(set(norm(v) for v in itertools.product(range(p),repeat=3) if any(v)))
S=[]
for i in range(4):
    js=[j for j in range(4) if j!=i]
    Si=set()
    for u in P2:
        val=sum(z**(sum(u[k]*t[js[k]][i][x] for k in range(3))%p) for x in range(n))
        if abs(val)>1e-9: Si.add(u)
    S.append(Si)
print("|S_i|:",[len(s) for s in S])
coord=[u for u in P2 if sum(1 for a in u if a)==1]
print("F1 ok:",all(not(set(coord)&s) for s in S))
L2=[[u for u in P2 if sum(a*b for a,b in zip(l,u))%p==0] for l in P2]
print("F2 ok:",all(any(u in s for u in L) for s in S for L in L2))
print("supports are lines:",[any(set(L)==s for L in L2) for s in S])
# R and |S| equality, and Lambda
P3=sorted(set(norm(v) for v in itertools.product(range(p),repeat=4) if any(v)))
okR=True; Tset=[]
for d in P3:
    vals=[]
    for i in range(4):
        js=[j for j in range(4) if j!=i]
        vals.append(sum(z**(sum(d[j]*t[j][i][x] for j in js)%p) for x in range(n)))
    nz=[abs(v)>1e-9 for v in vals]
    c=sum(nz)
    if c not in (0,1,4): okR=False
    if c==4:
        Tset.append(d)
        if max(abs(v) for v in vals)-min(abs(v) for v in vals)>1e-9: okR=False
        prod=vals[0]*vals[1]*vals[2]*vals[3]
        if abs(prod.imag)>1e-6 or prod.real<=0: okR=False
print("R ok:",okR,"T (projective) =",Tset)
for d in Tset:
    comps=[[sum(d[j]*t[j][i][x] for j in range(4) if j!=i)%p for x in range(n)] for i in range(4)]
    print("  delta",d,"components constant on every class:",all(len(set(c))==1 for c in comps))
