# Toolkit: nets as lists of class maps (arrays of length N=n*n, values 0..n-1), relations mod p, forms.
import numpy as np, itertools, random
def nullspace(M,p):
    M=np.array(M,dtype=np.int64)%p; r,c=M.shape; piv=[]; rk=0
    for j in range(c):
        if rk==r: break
        nz=np.nonzero(M[rk:,j])[0]
        if len(nz)==0: continue
        i=rk+nz[0]
        if i!=rk: M[[rk,i]]=M[[i,rk]]
        M[rk]=M[rk]*pow(int(M[rk,j]),p-2,p)%p
        col=M[:,j].copy(); col[rk]=0
        M=(M-np.outer(col,M[rk]))%p
        piv.append(j); rk+=1
    free=[j for j in range(c) if j not in piv]; B=[]
    for f in free:
        v=np.zeros(c,dtype=np.int64); v[f]=1
        for t,j in enumerate(piv): v[j]=(-M[t,f])%p
        B.append(v)
    return np.array(B,dtype=np.int64).reshape(len(B),c)
def rank(M,p):
    M=np.array(M,dtype=np.int64)%p
    if M.size==0: return 0
    return M.shape[1]-len(nullspace(M,p))
def inspan(B,v,p):
    B=np.array(B,dtype=np.int64).reshape(-1,len(v))
    return rank(np.vstack([B,v]),p)==rank(B,p)
class Net:
    def __init__(s,n,classes,p):
        s.n=n; s.cl=[np.array(c,dtype=np.int64) for c in classes]; s.k=len(classes); s.p=p; s.N=n*n
        for a,b in itertools.combinations(range(s.k),2):
            assert len(set(zip(s.cl[a].tolist(),s.cl[b].tolist())))==s.N,'not a net %d %d'%(a,b)
    def relations(s,sub=None):
        """basis of relation space of subnet 'sub' as arrays shape (dim,k,n) (zero on classes outside sub)"""
        sub=list(range(s.k)) if sub is None else list(sub)
        M=np.zeros((s.N,len(sub)*s.n),dtype=np.int64)
        for t,i in enumerate(sub): M[np.arange(s.N),t*s.n+s.cl[i]]=1
        B=nullspace(M,s.p); out=np.zeros((len(B),s.k,s.n),dtype=np.int64)
        for t,i in enumerate(sub): out[:,i,:]=B[:,t*s.n:(t+1)*s.n]
        return out
    def V0(s,sub=None):
        """basis of relations modulo constant relations, normalised: representatives; returns list of (k,n) arrays"""
        R=s.relations(sub); n=s.n
        # quotient by constants: choose complement
        sub=list(range(s.k)) if sub is None else list(sub)
        consts=[]
        for i in sub[1:]:
            c=np.zeros((s.k,n),dtype=np.int64); c[sub[0]]=1; c[i]=s.p-1; consts.append(c.reshape(-1))
        cur=np.array(consts).reshape(len(consts),-1); out=[]
        for r in R:
            v=r.reshape(-1)
            if not inspan(cur,v,s.p):
                cur=np.vstack([cur,v]); out.append(r)
        return out
    def W(s,i,sub=None):
        """span of class-i components of relations (includes constants)"""
        R=s.relations(sub); return R[:,i,:]
    def E(s,i,h):
        """line sums of point function h along class i"""
        out=np.zeros(s.n,dtype=np.int64); np.add.at(out,s.cl[i],h%s.p); return out%s.p
    def pull(s,i,f): return f[s.cl[i]]
def cyc_net(p,trs):
    """4-net: x, y, x+y, partition into transversals (list of perms t: y=t[x])"""
    X=np.repeat(np.arange(p),p); Y=np.tile(np.arange(p),p); C4=np.zeros(p*p,dtype=np.int64)
    for j,t in enumerate(trs):
        for x in range(p): C4[x*p+t[x]]=j
    return [X,Y,(X+Y)%p,C4]
def des_net(p,slopes):
    X=np.repeat(np.arange(p),p); Y=np.tile(np.arange(p),p); cl=[]
    for sl in slopes:
        if sl=='inf': cl.append(X)
        else: cl.append((Y+sl*X)%p)
    return cl
def cyc_transversals(p):
    trans=[]
    def gen(x,sig,usedy,useds):
        if x==p: trans.append(tuple(sig)); return
        for y in range(p):
            if not usedy[y] and not useds[(x+y)%p]:
                usedy[y]=useds[(x+y)%p]=True; sig.append(y); gen(x+1,sig,usedy,useds); sig.pop(); usedy[y]=useds[(x+y)%p]=False
    gen(0,[],[False]*p,[False]*p); return trans
def cyc_partitions(p,limit=None,rnd=False,seed=1):
    trans=cyc_transversals(p); by0={}
    for t in trans: by0.setdefault(t[0],[]).append(t)
    used=[[False]*p for _ in range(p)]; res=[]
    rng=random.Random(seed)
    def search(j,part):
        if limit and len(res)>=limit: return
        if j==p: res.append(list(part)); return
        cand=by0[j][:]
        if rnd: rng.shuffle(cand)
        for t in cand:
            if all(not used[x][t[x]] for x in range(p)):
                for x in range(p): used[x][t[x]]=True
                part.append(t); search(j+1,part); part.pop()
                for x in range(p): used[x][t[x]]=False
    search(0,[]); return res
