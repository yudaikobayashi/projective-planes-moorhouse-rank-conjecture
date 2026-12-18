# nonconstant case: enumerate (p,k,i,beta) allowed by the arithmetic of rho = -p*sum beta_j eta_j
import itertools, mpmath as mp
mp.mp.dps=60
from sieve7 import out as cases
def primroot(p):
    for g in range(2,p):
        if all(pow(g,(p-1)//q,p)!=1 for q in range(2,p) if (p-1)%q==0): return g
res=[]
for (p,k,d) in cases:
    g=primroot(p); theta=pow(g,k,p)
    eta=[sum(mp.cos(2*mp.pi*((pow(g,j,p)*pow(g,d*t,p))%p)/p) for t in range(k)) for j in range(d)]
    imax=16*(p-1)//(k*k)
    for i in range(1,imax+1):
        c2=k*k*i-4*p+16
        if c2<0 or c2>12*p: continue
        bound=16+k*i
        for b in range(1,p):
            lifts=[(b*pow(theta,j,p))%p for j in range(d)]
            opts=[[x for x in range(l,bound+1,p)] for l in lifts]
            for beta in itertools.product(*opts):
                if sum(beta)!=i*p: continue
                rho=[-p*sum(beta[j]*eta[(j+l)%d] for j in range(d)) for l in range(d)]
                if min(rho)<=0: continue
                if max(rho)>mp.mpf(16*p*p)/3+1e-20: continue
                M=mp.fprod(rho)/mp.mpf(p)**(2*d-1)
                res.append((p,k,d,i,beta,int(mp.nint(M)),float(abs(M-mp.nint(M)))))
import collections
byc=collections.defaultdict(list)
for r in res: byc[r[:3]].append(r[3:])
for c in cases:
    print(c, len(byc[c]), sorted(set((x[0],x[2]) for x in byc[c]))[:40])
import pickle; pickle.dump(res,open('cand7.pkl','wb'))
