# Generates the tables `groups` and `certs` of MC/Tab7.lean (p = 7, n = 28) and writes them to tab.txt.
# groups: up to translation, the h = mu + 7 F with mu + sum F = 4, grouped by their autocorrelation.
# certs: second-moment inequalities (r, b_0, ..., b_3), chosen greedily, that exclude every quadruple satisfying the
# convolution identities, except "all concentrated at one point" and "all equal to 3 + 7 delta".
# Lean does not trust this program: the kernel checks both tables (`shift_table`, `main_table`).
import itertools
p=7
def ac(a): return tuple(sum(a[c]*a[(c+d)%p] for c in range(p)) for d in range(p))
def conv(a,b): return [sum(a[u]*b[(s-u)%p] for u in range(p)) for s in range(p)]
def comps(n,k):
    if k==1: yield (n,);return
    for i in range(n+1):
        for r in comps(n-i,k-1): yield (i,)+r
def shift(g,a): # canonical translate
    return tuple(g[(u+a)%p] for u in range(p))
def canon(g): return max(shift(g,a) for a in range(p))
cands=[tuple(mu+7*x for x in F) for mu in range(4) for F in comps(4-mu,7)]
def key(h):
    A=ac(h); return tuple(A[d]-A[0] for d in (1,2,3))
G={}
for h in cands:
    c=canon(h); L=G.setdefault(key(h),[])
    if c not in L: L.append(c)
print(len(G),[len(x) for x in G.values()])
surv=[]
tot=0
for K,L in G.items():
    for c in itertools.product(L,repeat=4):
        C=lambda i,j:conv(c[i],c[j])
        a,b=C(0,1),C(2,3);a2,b2=C(0,2),C(1,3);a3,b3=C(0,3),C(1,2)
        for E in range(7):
            tot+=1
            if all(a[s]==b[(-s-E)%7] and a2[s]==b2[(-s-E)%7] and a3[s]==b3[(-s-E)%7] for s in range(7)):
                surv.append((c,E))
print(tot,len(surv))
bad=[x for x in surv if len(set(x[0]))==1 and x[0][0] in ((28,0,0,0,0,0,0),(10,3,3,3,3,3,3))]
print(bad)
surv=[x for x in surv if x not in bad]
# certificates
n=28
MO={}
def mo(h,r,b):
    k=(h,r,b)
    if k not in MO:
        l=[(r*(c-b))%7 for c in range(7)]
        MO[k]=(sum(h[c]*l[c] for c in range(7)),sum(h[c]*l[c]**2 for c in range(7)))
    return MO[k]
def mov(c,E,r,b):
    m=[mo(c[i],r,b[i]) for i in range(4)]
    f=sum(x[0] for x in m); q=sum(x[1] for x in m)
    v0=(-r*(sum(b)+E))%7
    v=v0+7*((f-28*v0)//196)
    return n*q+2*sum(m[i][0]*m[j][0] for i in range(4) for j in range(i))-(2*v+7)*n*f+v*(v+7)*n*n
cover={}
for idx,(c,E) in enumerate(surv):
    for r in (1,2,3):
        for b in itertools.product(range(7),repeat=4):
            if mov(c,E,r,b)<0: cover.setdefault((r,)+b,set()).add(idx)
left=set(range(len(surv))); chosen=[]
while left:
    k=max(cover,key=lambda k:len(cover[k]&left)); chosen.append(k); 
    assert cover[k]&left
    left-=cover[k]
print(len(chosen),chosen)
fmt=lambda t:"["+", ".join(map(str,t))+"]"
open("tab.txt","w",encoding="utf8").write("def groups : List ((ℤ × ℤ × ℤ) × List (List ℕ)) :=\n  ["+",\n   ".join("((%d, %d, %d), [%s])"%(*K,", ".join(map(fmt,L))) for K,L in G.items())+"]\n\ndef certs : List (List (ZMod 7)) :=\n  ["+",\n   ".join(fmt(k) for k in chosen)+"]\n")
