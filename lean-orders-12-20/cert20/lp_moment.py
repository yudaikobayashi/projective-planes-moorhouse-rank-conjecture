# Prop. 3.3 for (p, m) = (5, 4): every quadruple in a homometry class other than that of J - x^u
# either fails the convolution identities or violates a second-moment inequality (exploration for MC/LP5.lean).
import itertools
from collections import defaultdict, Counter
p=5
def comps(n,k):
    if k==1: yield (n,); return
    for a in range(n+1):
        for r in comps(n-a,k-1): yield (a,)+r
G=[g for g in comps(4,5) if max(g)<4]
def auto(g): return tuple(sum(g[c]*g[(c+d)%p] for c in range(p)) for d in range(p))
def conv(a,b): return tuple(sum(a[u]*b[(s-u)%p] for u in range(p)) for s in range(p))
def refl(a): return tuple(a[(-s)%p] for s in range(p))
cl=defaultdict(list)
for g in G: cl[auto(g)].append(g)
def form(gs,r,a,v):
    # counts N=5g ; lam_i(c)=(r*(c-a_i))%5
    m=[sum(5*g[c]*((r*(c-ai))%5) for c in range(p)) for g,ai in zip(gs,a)]
    s=[sum(5*g[c]*((r*(c-ai))%5)**2 for c in range(p)) for g,ai in zip(gs,a)]
    return 20*sum(s)+2*sum(m[i]*m[j] for i in range(4) for j in range(i+1,4))-(2*v+5)*20*sum(m)+400*v*(v+5)
def kill_any(gs):
    for r in range(1,5):
        for a in itertools.product(range(5),repeat=4):
            v0=(-r*sum(a))%5
            for v in (v0-5,v0,v0+5,v0+10):
                if form(gs,r,a,v)<0: return (r,a,v)
    return None
def kill_formula(gs,r):
    a=[]
    for g in gs:
        ri=pow(r,-1,5)
        best=None
        for ai in range(5):
            w=max(((r*(c-ai))%5) for c in range(p) if g[c]>0)
            if best is None or w<best[0]: best=(w,ai)
        a.append(best[1])
    v0=(-r*sum(a))%5
    for v in (v0-5,v0,v0+5,v0+10):
        if form(gs,r,a,v)<0: return (r,tuple(a),v)
    return None
for A,L in cl.items():
    if A==(4,3,3,3,3): continue
    r=1 if A[1]>A[2] else 3
    nk=0; nf=0; nconv=0; bad=0
    for q in itertools.product(L,repeat=4):
        c=(conv(q[0],q[1])==refl(conv(q[2],q[3])) and conv(q[0],q[2])==refl(conv(q[1],q[3])) and conv(q[0],q[3])==refl(conv(q[1],q[2])))
        kf=kill_formula(q,r)
        if kf: nf+=1
        else:
            ka=kill_any(q)
            if ka: nk+=1
            elif c: bad+=1
        nconv+=c
    print(A,len(L)**4,'formula kills',nf,'other kills',nk,'conv-pass',nconv,'unkilled&conv',bad)
