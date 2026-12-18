# Fix m < p and scan primes p (notes/order_4p.md): can the necessary condition of (*) -- pairwise independent psi_1..psi_4 with laws g_i/m and sum 0 -- be met?
# Steps: (1) normalise g_1 under AGL(1,p) (multisets containing 0 and 1); (2) prefilter max_t |g^(t)|^2 <= m^2/3 (Lemma B; --nofilter removes it);
# (3) g_2, g_3, g_4 homometric to g_1 (representatives containing 0; g_4 with every translate u allowed by the Fourier phase), the 3 convolution conditions; (4) a small LP (variables = tuples of range elements).
# Usage: python mscan.py m p_from p_to [--nofilter]; appends one line per prime to mscan_<m>.txt (finished primes are skipped).
import sys, itertools, os, cmath, math
import numpy as np
from scipy.optimize import linprog
m=int(sys.argv[1]); p0=int(sys.argv[2]); p1=int(sys.argv[3]); filt="--nofilter" not in sys.argv
RES="mscan_%d%s.txt"%(m,"" if filt else "_nofilter")
done={int(l.split()[1]) for l in open(RES)} if os.path.exists(RES) else set()
def isprime(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def autoc(ms,p):
    c={}
    for a in ms:
        for b in ms: c[(a-b)%p]=c.get((a-b)%p,0)+1
    return tuple(sorted(c.items()))
def conv(a,b,p,sign=1):
    c={}
    for x in a:
        for y in b:
            k=(sign*(x+y))%p; c[k]=c.get(k,0)+1
    return c
def lp(Y,p):
    # Y: 4 multisets. Variables: tuples (c1,c2,c3) of range elements with c4 = -c1-c2-c3 in the range of Y4
    S=[sorted(set(y)) for y in Y]; w=[{c:y.count(c) for c in set(y)} for y in Y]
    cells=[(a,b,c,(-a-b-c)%p) for a in S[0] for b in S[1] for c in S[2] if (-a-b-c)%p in w[3]]
    if not cells: return False
    rows=[];rhs=[]
    for i,j in itertools.combinations(range(4),2):
        for u in S[i]:
            for v in S[j]:
                r=[1.0 if (ce[i]==u and ce[j]==v) else 0.0 for ce in cells]
                rows.append(r); rhs.append(w[i][u]*w[j][v])
    res=linprog(np.zeros(len(cells)),A_eq=np.array(rows),b_eq=np.array(rhs),bounds=(0,None),method="highs")
    return res.status==0
for p in range(p0,p1+1):
    if not isprime(p) or p in done or p<=m: continue
    z=[cmath.exp(2j*math.pi*k/p) for k in range(p)]
    ft=lambda ms,t: sum(z[(t*a)%p] for a in ms)
    seen=set(); n1=n2=0; feas=[]
    for rest in itertools.combinations_with_replacement(range(p),m-2):
        g1=tuple(sorted((0,1)+rest))
        # canonical form under AGL(1,p)
        best=None; el=sorted(set(g1))
        for a in el:
            for b in el:
                if a==b: continue
                inv=pow((b-a)%p,p-2,p); t=tuple(sorted(((x-a)*inv)%p for x in g1))
                if best is None or t<best: best=t
        if best in seen: continue
        seen.add(best); n1+=1
        if filt and max(abs(ft(g1,t))**2 for t in range(1,p))>m*m/3+1e-9: continue
        n2+=1
        ac=autoc(g1,p); D=sorted({d for d,_ in ac})
        H=[]
        for r3 in itertools.combinations_with_replacement(D,m-1):
            h=tuple(sorted((0,)+r3))
            if autoc(h,p)==ac: H.append(h)
        H=sorted(set(H))
        f1=ft(g1,1)
        for g2 in H:
            c12=conv(g1,g2,p)
            for g3 in H:
                c13=conv(g1,g3,p)
                for g4 in H:
                    # the translate u is determined by the first Fourier coefficients: g1^ g2^ = conj(g3^ g4^ zeta^u)
                    lhs=f1*ft(g2,1); rhs0=(ft(g3,1)*ft(g4,1)).conjugate()
                    if abs(lhs)<1e-9 or abs(rhs0)<1e-9: us=range(p)
                    else:
                        ang=cmath.phase(lhs/rhs0); u=round(-ang*p/(2*math.pi))%p; us=[u]
                    for u in us:
                        g4u=tuple(sorted((x+u)%p for x in g4))
                        if c12!=conv(g3,g4u,p,-1): continue
                        if c13!=conv(g2,g4u,p,-1): continue
                        if conv(g1,g4u,p)!=conv(g2,g3,p,-1): continue
                        if lp((g1,g2,g3,g4u),p): feas.append((g1,g2,g3,g4u))
    open(RES,"a").write("p %d orbits %d after_filter %d feasible %d %s\n"%(p,n1,n2,len(feas),feas[:3]))
print(open(RES).read()[-1500:])
