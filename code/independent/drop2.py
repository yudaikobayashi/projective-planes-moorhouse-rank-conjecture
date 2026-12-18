import itertools, sys
sys.path.insert(0, '.')
import net_sat as N
from ortools.sat.python import cp_model
# Controls: drop some of the six pair conditions, optionally also the range condition G != 0.
def build(k1,k2,l1,l2,drop,grange=True):
    p=5; V=list(range(1,p)); m=cp_model.CpModel(); items=[]
    for P in itertools.product(range(p),V,range(p),V):
        a1,c1,a2,c2=P; vs=[]
        for f in V:
            g=(-c1-c2-f)%p
            if grange and g not in V: continue
            v=m.NewBoolVar(''); vs.append(v)
            items.append((v,((a1,c1),(a2,c2),((-a1-a2)%p,f),((-(k1*a1+k2*a2+l1*c1+l2*c2))%p,g)),P,f))
        m.AddExactlyOne(vs)
    for ij in itertools.combinations(range(4),2):
        if ij in drop: continue
        grp={}
        for v,lab,P,f in items: grp.setdefault((lab[ij[0]],lab[ij[1]]),[]).append(v)
        for vs in grp.values(): m.AddAtMostOne(vs)
    return m,items
for par in [(1,2,1,1),(1,2,1,3)]:
    for drop,gr in [(((0,3),(1,3),(2,3)),False),(((0,3),(1,3),(2,3)),True),(((2,3),),False),(((0,2),(1,2)),True),(((0,2),(1,2),(2,3)),True)]:
        m,items=build(*par,drop,gr); st,wt,sol=N.solve(m,items,tl=300)
        print(par,'drop',drop,'Grange',gr,st,round(wt,3),flush=True)
