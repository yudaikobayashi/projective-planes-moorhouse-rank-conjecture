# hand-checkable Bessel test for k=2 words (cross and parallel pair), all alignments of psi_4
from fractions import Fraction as Fr
p=7
def dist(h): return [Fr(v,28) for v in h]
def sh(h,t): return tuple(h[(y-t)%p] for y in range(p))
for name,h0 in [("cross",(16,2,2,2,2,2,2)),("pair",(9,9,2,2,2,2,2))]:
    for u4 in range(p):
        pis=[dist(h0)]*3+[dist(sh(h0,u4))]
        best=None
        for c in range(p):
            P12=sum(pis[0][x]*pis[1][(c-x)%p] for x in range(p))
            P34=sum(pis[2][x]*pis[3][(-c-x)%p] for x in range(p))
            if P12!=P34:
                best=("conv mismatch",c); break
            P=P12
            S=[sum(pis[0][x]*pis[1][(c-x)%p]**2 for x in range(p)),
               sum(pis[1][x]*pis[0][(c-x)%p]**2 for x in range(p)),
               sum(pis[2][x]*pis[3][(-c-x)%p]**2 for x in range(p)),
               sum(pis[3][x]*pis[2][(-c-x)%p]**2 for x in range(p))]
            rhs=P*P+sum(s-P*P for s in S)
            if P<rhs: best=("Bessel",c,P,rhs); break
        print(name,"u4",u4,best)
