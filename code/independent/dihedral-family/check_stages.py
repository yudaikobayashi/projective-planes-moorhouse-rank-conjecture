"""Checks for stages-of-the-dihedral-family-and-the-top-stage.md (numpy only).
usage: python check_stages.py            all parts (about five minutes, two threads)
       python check_stages.py 1 4        only the parts named
part 1: the 6-net of order 40, all subnets; part 2: many rows, orders 56 and 88;
part 3: random members, orders 40 and 56; part 4: Cayley 3-nets, AG(2,p), the planes of order 9."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ.setdefault(v,"2")
import sys, time, random
from collections import Counter
import numpy as np
from itertools import product, combinations

def rank_mod(A,p):
    """rank over F_p of an integer matrix (rows are eliminated; pass the shorter side as rows)"""
    A=(np.array(A,dtype=np.int32))%p; r=0; R,C=A.shape
    for i in range(R):
        # reduce lazily: rows below r are fully reduced
        while r<R:
            nz=np.flatnonzero(A[r])
            if len(nz): break
            A[[r,R-1]]=A[[R-1,r]]; R-=1
        if r>=R: break
        c=nz[0]; A[r]=A[r]*pow(int(A[r,c]),-1,p)%p
        idx=r+1+np.flatnonzero(A[r+1:R,c])
        if len(idx): A[idx]=(A[idx]-np.outer(A[idx,c],A[r]))%p
        r+=1
    return r

POLY={2:0b111,3:0b1011,4:0b10011}
def gmul(a,b,m):
    r=0
    while b:
        if b&1: r^=a
        a<<=1
        if a>>m: a^=POLY[m]
        b>>=1
    return r

class Net:
    """classes: 'inf',0..r-1 ; k[i][j] = k_i(j), mu, lam lists; group elements e tau^z"""
    def __init__(s,m,p,mu,lam,k):
        s.m,s.p,s.q=m,p,1<<m; q=s.q; s.n=n=q*p; s.r=len(mu)
        j,w,e,z=np.meshgrid(np.arange(q),np.arange(p),np.arange(q),np.arange(p),indexing='ij')
        j,w,e,z=[t.ravel() for t in (j,w,e,z)]
        s.lab={'inf':j*p+w}
        for i in range(s.r):
            mj=np.array([gmul(mu[i],t,m) for t in range(q)])[j]
            eps=1-2*(mj&1)
            s.lab[i]=(e^mj)*p+(eps*(z+lam[i]*w+np.array(k[i])[j]))%p
        s.cache={}
    def inc(s,K):
        M=np.zeros((len(K)*s.n,s.n**2),dtype=np.int32)
        for t,c in enumerate(K): M[t*s.n+s.lab[c],np.arange(s.n**2)]=1
        return M
    def check(s):
        for a,b in combinations(s.lab,2):
            if len(np.unique(s.lab[a]*s.n+s.lab[b]))!=s.n**2: return False
        return True
    def dim(s,K):
        K=tuple(sorted(K,key=str))
        if not K: return 0
        if K not in s.cache: s.cache[K]=len(K)*s.n-rank_mod(s.inc(K),s.p)
        return s.cache[K]
def eps(mu,m): return [1-2*(gmul(mu,j,m)&1) for j in range(1<<m)]

def run(m,p,mu,lam,k,name,subs=True):
    N=Net(m,p,mu,lam,k); assert N.check()
    I=list(range(N.r))+['inf']; t=time.time(); d=N.dim(I)
    print(name,'n=%d k=%d dim=%d bound for increments %d; increments:'%(N.n,len(I),d,len(I)-1),{i:d-N.dim([x for x in I if x!=i]) for i in I},'%.1fs'%(time.time()-t),flush=True)
    return N
def part_order40():
    mu=[0,1,2,4,3]; q=8
    e=lambda i,m=3:eps(mu[i],m)
    k=[[0]*8 for _ in range(5)]; k[1]=e(3)
    N=run(3,5,mu,[0,1,2,3,4],k,'6-net of order 40 (rec. eps_4 in row 2)')
    bad=[]
    I=[0,1,2,3,4,'inf']
    for s in range(2,7):
        for K in combinations(I,s):
            for i in K:
                v=N.dim(K)-N.dim([x for x in K if x!=i])
                if v>s-1: bad.append((K,i,v))
    print('violations',bad,flush=True)

def part_eight_rows():
    """two families with many rows; the stage number is the number of classes k, the bound for an increment is k-1"""
    for p,r in ((7,4),(7,5),(7,6),(7,7),(11,6),(11,7),(11,8)):
        mu=[1,0,2,4,3,5,6,7][:r]; lam=list(range(r))
        E0=eps(1,3); k=[[0]*8]+[[pow(lam[i],-1,p)*x%p for x in E0] for i in range(1,r)]
        run(3,p,mu,lam,k,'k_i = eps_0/(lam_i-lam_0), p=%d r=%d'%(p,r))
        k=[[0]*8 for _ in range(r)]; k[1]=eps(mu[3],3)
        run(3,p,mu,lam,k,'k_2 = eps_4 (M_r),        p=%d r=%d'%(p,r))

def part_random():
    random.seed(5)
    def chk(m,p,mu,lam,k):
        """all increments of the full net; and rows-only increments of all subsets of rows"""
        N=Net(m,p,mu,lam,k); R=list(range(N.r)); I=R+['inf']
        top=max(N.dim(I)-N.dim([x for x in I if x!=i]) for i in R)
        ci=N.dim(I)-N.dim(R)
        ro=max(N.dim(R)-N.dim([x for x in R if x!=i]) for i in R)
        return top,ci,ro
    cnt=Counter()
    for (p,r,reps) in ((7,6,30),(7,7,24),(5,5,30)):
      for t in range(reps):
        q=8; mu=random.sample(range(8),r); lam=random.sample(range(p),r)
        E=[eps(x,3) for x in mu]; kind=t%5
        if kind==0: k=[[sum(c*e[j] for c,e in zip(co,E))%p for j in range(8)] for co in [[random.randrange(p) for _ in E] for _ in E]]
        elif kind==1:  # one eps with random multiples
            a=random.randrange(r); k=[[random.randrange(p)]*8 for _ in E]; k=[[c[0]*x%p for x in E[a]] for c in k]
        elif kind==2:  # two poles
            a,b=random.sample(range(r),2); u,v=random.randrange(1,p),random.randrange(1,p)
            k=[[((u*pow(lam[i]-lam[a],-1,p)*E[a][j] if i!=a else 0)+(v*pow(lam[i]-lam[b],-1,p)*E[b][j] if i!=b else 0))%p for j in range(8)] for i in range(r)]
        elif kind==3:  # recorded family, moved
            a,b=random.sample(range(r),2); k=[[0]*8 for _ in E]; k[a]=[random.randrange(1,p)*x for x in E[b]]
            c=random.randrange(1,p); k[a]=[c*x%p for x in E[b]]
        else:          # trivial
            f=[random.randrange(p) for _ in range(8)]; g=[random.randrange(p) for _ in range(8)]
            k=[[(f[j]+lam[i]*g[j]+(i+1)*E[i][j])%p for j in range(8)] for i in range(r)]
        cnt[(p,r,('span','one eps','poles','one k','trivial')[kind],chk(3,p,mu,lam,k))]+=1
    for x in sorted(cnt,key=str): print('p,r,type,(max row incr with inf, incr of inf, max row incr rows only)',x,cnt[x])

def part_planes():
    # --- 3-nets of Cayley tables: dim N = 2+dim Hom(G,F_p)
    def gen(gens):
        idt=tuple(range(len(gens[0]))); S=[idt]; seen={idt}
        for a in S:
            for g in gens:
                b=tuple(a[g[i]] for i in range(len(g)))
                if b not in seen: seen.add(b); S.append(b)
        return S
    def direct(*cyc):
        out=[];off=0;tot=sum(cyc)
        for c in cyc:
            g=list(range(tot))
            for i in range(c): g[off+i]=off+(i+1)%c
            out.append(tuple(g)); off+=c
        return out
    def dih(n): return [tuple((i+1)%n for i in range(n)),tuple(-i%n for i in range(n))]
    def meta(p,r): return [tuple((i+1)%p for i in range(p)),tuple(i*r%p for i in range(p))]
    def dic(p): # Z_p x| Z_4 acting by inversion
        a=[(i+1)%p for i in range(p)]+[p+i for i in range(4)]
        b=[-i%p for i in range(p)]+[p+(i+1)%4 for i in range(4)]
        return [tuple(a),tuple(b)]
    G={'Z12':(3,direct(4,3)),'Z2^2xZ3':(3,direct(2,2,3)),'A4':(3,[(1,2,0,3),(1,0,3,2)]),'D12':(3,dih(6)),'Dic3':(3,dic(3)),
       'Z20':(5,direct(4,5)),'Z2^2xZ5':(5,direct(2,2,5)),'D20':(5,dih(10)),'Dic5':(5,dic(5)),'F20':(5,meta(5,2)),'D28':(7,dih(14)),'D24':(3,dih(12)),'S4':(3,[(1,2,3,0),(1,0,2,3)]),'Z3xD8':(3,[tuple([1,2,0]+[3,4,5,6]),tuple([0,1,2]+[4,5,6,3]),tuple([0,1,2]+[3,6,5,4])])}
    for name,(p,g) in G.items():
        E=gen(g); n=len(E); ix={e:i for i,e in enumerate(E)}
        M=np.zeros((3*n,n*n),int)
        for i,a in enumerate(E):
            for j,b in enumerate(E):
                c=ix[tuple(a[b[t]] for t in range(len(a)))]; M[i,i*n+j]=M[n+j,i*n+j]=M[2*n+c,i*n+j]=1
        print(name,'order',n,'p',p,'dim N of the Cayley 3-net =',3*n-rank_mod(M,p))
    # --- planes from spreads
    def plane(spread,vecs,add,p):
        n2=len(vecs); ix={v:i for i,v in enumerate(vecs)}; cls=[]
        for S in spread:
            lab=[-1]*n2;c=0
            for v in vecs:
                if lab[ix[v]]<0:
                    for s in S: lab[ix[add(v,s)]]=c
                    c+=1
            cls.append(lab)
        n=c; B=[]
        for lab in cls:
            M=np.zeros((n,n2),int); M[lab,range(n2)]=1; B.append(M)
        for a,b in combinations(range(n+1),2): assert len(set(zip(cls[a],cls[b])))==n2
        return n,B
    def stats(n,B,p,ks,name):
        print(name,'affine rank',rank_mod(np.vstack(B),p)); C={}
        def d(K):
            if K not in C: C[K]=len(K)*n-rank_mod(np.vstack([B[i] for i in K]),p)
            return C[K]
        I=range(n+1)
        print('  dim N of 3-subnets',Counter(d(K) for K in combinations(I,3)))
        for k in ks:
            print('  k=%d rank increments'%k,dict(Counter(n-d(K)+d(tuple(x for x in K if x!=i)) for K in combinations(I,k) for i in K)),flush=True)
    for p in (5,7):
        V=list(product(range(p),repeat=2)); ad=lambda a,b:tuple((x+y)%p for x,y in zip(a,b))
        sp=[[(t,s*t%p) for t in range(p)] for s in range(p)]+[[(0,t) for t in range(p)]]
        n,B=plane(sp,V,ad,p); stats(n,B,p,[3,p-1,p],'AG(2,%d)'%p)
    f9=list(product(range(3),repeat=2))  # a+bi, i^2=-1
    mul=lambda a,b:((a[0]*b[0]-a[1]*b[1])%3,(a[0]*b[1]+a[1]*b[0])%3)
    V=list(product(range(3),repeat=4)); ad=lambda a,b:tuple((x+y)%3 for x,y in zip(a,b))
    sl={s:[t+mul(s,t) for t in f9] for s in f9}; inf=[(0,0)+t for t in f9]
    AG=list(sl.values())+[inf]
    baer=[[mul(c,(u,0))+mul(c,(v,0)) for u in range(3) for v in range(3)] for c in ((1,0),(0,1),(1,1),(1,2))]
    Hall=[sl[s] for s in f9 if s[1]!=0]+baer
    for nm,sp in (('AG(2,9)',AG),('Hall plane',Hall)):
        n,B=plane(sp,V,ad,3); stats(n,B,3,[3,4,8,9,10],nm)

if __name__=='__main__':
    parts=[part_order40,part_eight_rows,part_random,part_planes]
    for a in (sys.argv[1:] or '1234'): print('--- part',a,flush=True); parts[int(a)-1]()
