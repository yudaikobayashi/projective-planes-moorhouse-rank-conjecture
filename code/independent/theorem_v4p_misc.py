"""Theorem V for all 4p: small checks. (1) case table (k, nu); (2) p = 7, k = 3; (3) group nets; (4) AG(2,p); (5) counts."""
import itertools,random,math
from fractions import Fraction as Fr
import numpy as np
# (1) m_s in 1..4 with p | m_s^2-m_t^2, p | 4-sum m_s, k | p-1, k < p-1; kE <= 16p(p-1) is used only for p >= 11
print('(1) k, multisets (m_s) with kN-integrality:')
for p in (3,5,7,11,13,17,19,29,37):
    out=[]
    for k in range(1,p-1):
        if (p-1)%k: continue
        for ms in itertools.combinations_with_replacement(range(1,5),k):
            if len({x*x%p for x in ms})==1 and (4-sum(ms))%p==0: out.append((k,ms if k<5 else (k,ms[0],ms[-1])))
        if k>8: break
    print('  p',p,out)
# (2) p=7,k=3: flat F with sums 3,4,4, all directions, all translates: min of -1+sum F_s(l_s) must be >= 0
p=7
def dists(m): return [tuple(c.count(x) for x in range(p)) for c in itertools.combinations_with_replacement(range(p),m)]
def flat(F): return len({sum(F[c]*F[(c+d)%p] for c in range(p)) for d in range(1,p)})==1
F3=[F for F in dists(3) if flat(F)]; F4=[F for F in dists(4) if flat(F)]
lam=lambda F: sum(x*x for x in F)-sum(F[c]*F[(c+1)%p] for c in range(p))
n=bad=0
for a in range(1,7):
    S=[a*h%7 for h in (1,2,4)]
    for perm in itertools.permutations(S):
        for A in F3:
            for B in F4:
                for C in F4:
                    if not lam(A)==lam(B)==lam(C): continue
                    n+=1; bad+=min(A[(x+perm[0]*y)%7]+B[(x+perm[1]*y)%7]+C[(x+perm[2]*y)%7] for x in range(7) for y in range(7))>=1
print('(2) flat F sums 3,4:',len(F3),len(F4),'configurations',n,'with N>=0:',bad)
# (3),(4) nets from functions on a group; relations over F_p by rank
def rank(M,p):
    M=np.array(M,dtype=np.int64)%p; r=0
    for c in range(M.shape[1]):
        w=np.nonzero(M[r:,c])[0]
        if len(w)==0: continue
        w=w[0]+r; M[[r,w]]=M[[w,r]]; M[r]=M[r]*pow(int(M[r,c]),-1,p)%p
        o=np.nonzero(M[:,c])[0]; o=o[o!=r]; M[o]=(M[o]-np.outer(M[o,c],M[r]))%p; r+=1
        if r==M.shape[0]: break
    return r
def nullsp(M,p):
    M=np.array(M,dtype=np.int64)%p; r=0; piv=[]
    for c in range(M.shape[1]):
        w=np.nonzero(M[r:,c])[0]
        if len(w)==0: continue
        w=w[0]+r; M[[r,w]]=M[[w,r]]; M[r]=M[r]*pow(int(M[r,c]),-1,p)%p
        o=np.nonzero(M[:,c])[0]; o=o[o!=r]; M[o]=(M[o]-np.outer(M[o,c],M[r]))%p; piv.append(c); r+=1
        if r==M.shape[0]: break
    B=[]
    for f in [c for c in range(M.shape[1]) if c not in piv]:
        v=[0]*M.shape[1]; v[f]=1
        for i,c in enumerate(piv): v[c]=int(-M[i,f])%p
        B.append(v)
    return B
def inc(cls,n,use): return [[1 if (i in use and cls[i][P]==l) else 0 for i in range(len(cls)) for l in range(n)] for P in range(n*n)]
def analyse(cls,n,p):
    for i,j in itertools.combinations(range(4),2): assert len(set(zip(cls[i],cls[j])))==n*n
    const=[[1 if i==a else (p-1 if i==b else 0) for i in range(4) for l in range(n)] for a,b in ((0,1),(0,2),(0,3))]
    rel={}
    for T in itertools.combinations(range(4),3):
        B=nullsp(inc(cls,n,T),p)                     # includes the free columns of the unused class
        u=[i for i in range(4) if i not in T][0]
        B=[v for v in B if not any(v[u*n:(u+1)*n])]
        rel[T]=B
    sp=[T for T in rel if len(rel[T])==3]
    big=[T for T in rel if len(rel[T])>3]
    V=lambda Ts: rank(const+sum((rel[T] for T in Ts),[]),p)-3
    return sp,big,V
def orth(G,add,rng):
    n=len(G); idx={g:i for i,g in enumerate(G)}; A=[[idx[add(x,y)] for y in G] for x in G]
    while True:
        th=[-1]*n; used=set(); us=set(); cnt=[0]
        def go():
            cnt[0]+=1
            if cnt[0]>20000: return None
            best=None
            for y in range(n):
                if th[y]<0:
                    c=[t for t in range(n) if t not in used and A[y][t] not in us]
                    if best is None or len(c)<len(best[1]): best=(y,c)
            if best is None: return True
            y,c=best; rng.shuffle(c)
            for t in c:
                th[y]=t; used.add(t); us.add(A[y][t]); r=go()
                if r: return True
                th[y]=-1; used.discard(t); us.discard(A[y][t])
                if r is None: return None
            return False
        if go(): return th,A
rng=random.Random(1)
for p in (3,5,7):
    G=[(a,b,c) for a in range(p) for b in range(2) for c in range(2)]; add=lambda x,y:((x[0]+y[0])%p,x[1]^y[1],x[2]^y[2]); n=4*p; st={}
    for _ in range({3:12,5:5,7:2}[p]):
        th,A=orth(G,add,rng); neg=[A[i].index(0) for i in range(n)]; pts=[(x,y) for x in range(n) for y in range(n)]
        cls=[[y for x,y in pts],[x for x,y in pts],[A[x][y] for x,y in pts],[A[x][neg[th[y]]] for x,y in pts]]
        sp,big,V=analyse(cls,n,p); key=(len(sp),len(big),V(sp)); assert sum(0 in T for T in sp)==3; st[key]=st.get(key,0)+1
    print(f'(3) order {n}: (number of special 3-subnets, larger, dim V): count',st,flush=True)
for p in (3,5):
    n=p*p; G=list(itertools.product(range(p),repeat=2)); idx={g:i for i,g in enumerate(G)}; pts=[(x,y) for x in G for y in G]
    M=(0,next(-c%p for c in range(p) if all((t*t+t+c)%p for t in range(p))),1,p-1)   # companion matrix of an irreducible polynomial
    ap=lambda y:((M[0]*y[0]+M[1]*y[1])%p,(M[2]*y[0]+M[3]*y[1])%p); ad=lambda x,y:((x[0]+y[0])%p,(x[1]+y[1])%p)
    cls=[[idx[y] for x,y in pts],[idx[x] for x,y in pts],[idx[ad(x,y)] for x,y in pts],[idx[ad(x,ap(y))] for x,y in pts]]
    for i,j in itertools.combinations(range(4),2): assert len(set(zip(cls[i],cls[j])))==n*n
    sp,big,V=analyse(cls,n,p); print(f'(4) order {n} = p^2: 3-subnets with dim N > 3:',len(big),'dim of the relations of the 3 subnets through class y, mod constants:',V([T for T in big if 0 in T]))
print('(5)',[(N-1,math.comb(N,3),math.ceil(Fr(2,5)*math.comb(N,3))) for N in (13,21,29,45,53,69)])
