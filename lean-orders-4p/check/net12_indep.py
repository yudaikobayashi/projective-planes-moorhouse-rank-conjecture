"""Independent search for lemma_x.md Prop. 3.4 / 3.6 (n = 12), written from the statement of
Prop. 3.4 only. Control: order 9 (g = J, no bit e) should be feasible in 12 of 16 cases."""
import itertools, sys
from ortools.sat.python import cp_model
p=3
def labels(order):
    if order==12: return [(s,c,e) for s in range(p) for c in range(p) for e in ((0,1) if c==0 else (0,))]
    return [(s,c,0) for s in range(p) for c in range(p)]
def run(order,k1,k2,l1,l2):
    Ls=labels(order); m=cp_model.CpModel()
    opts={}  # point -> list of (var, lab3, lab4)
    for L1 in Ls:
        for L2 in Ls:
            a1,c1,_=L1; a2,c2,_=L2
            a3=(-a1-a2)%p; a4=(-(k1*a1+k2*a2+l1*c1+l2*c2))%p
            o=[]
            for (s3,F,e3) in Ls:
                if s3!=a3: continue
                psi4=(-c1-c2-F)%p
                for (s4,c4,e4) in Ls:
                    if s4!=a4 or c4!=psi4: continue
                    o.append((m.NewBoolVar(""),(s3,F,e3),(s4,c4,e4)))
            m.AddExactlyOne(v for v,_,_ in o)
            opts[(L1,L2)]=o
    # injectivity for pairs (1,3),(2,3),(1,4),(2,4),(3,4)
    def amo(key):
        groups={}
        for (L1,L2),o in opts.items():
            for v,l3,l4 in o:
                lab={1:L1,2:L2,3:l3,4:l4}
                groups.setdefault(key(lab),[]).append(v)
        for g in groups.values(): m.AddAtMostOne(g)
    for i,j in [(1,3),(2,3),(1,4),(2,4),(3,4)]:
        amo(lambda lab,i=i,j=j:(lab[i],lab[j]))
    sv=cp_model.CpSolver(); sv.parameters.num_workers=1; sv.parameters.max_time_in_seconds=600
    st=sv.Solve(m)
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        # verify: build the 4 labels per point, check all 6 pairs bijective
        pts=[]
        for (L1,L2),o in opts.items():
            for v,l3,l4 in o:
                if sv.Value(v): pts.append((L1,L2,l3,l4))
        N=len(Ls)
        good=all(len({(P[i],P[j]) for P in pts})==N*N for i,j in itertools.combinations(range(4),2))
        return "FEASIBLE(verified 4-net)" if good else "FEASIBLE(BAD)"
    return {cp_model.INFEASIBLE:"INFEASIBLE"}.get(st,sv.StatusName(st))
for order in map(int,sys.argv[1:] or ['9','12']):
    out=[]
    for k1,k2,l1,l2 in itertools.product((1,2),repeat=4):
        r=run(order,k1,k2,l1,l2); out.append(r)
        print(order,(k1,k2,l1,l2),r,flush=True)
    print("order",order,{x:out.count(x) for x in set(out)},flush=True)
