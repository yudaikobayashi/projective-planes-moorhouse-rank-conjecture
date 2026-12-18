# k-direction flat distributions on F_p^2 (independent case, plane analysis).
# N : F_p^2 -> Z>=0, sum pm, Fourier transform supported on the k lines spanned by (1,s), s in H (subgroup of order k),
# |N^|^2 = p^2*gamma there.  Equivalent: N(x,y) = [m + sum_s (h_s(x+s*y) - m)]/p with h_s the marginal along x+s*y,
# each h_s : F_p -> Z>=0, sum pm, autocorrelation p(m^2-gamma) at every nonzero shift.
# Enumerate all h, then all k-tuples with equal gamma, test integrality and N >= 0.
import sys, itertools
p=int(sys.argv[1]); m=int(sys.argv[2])
def comps(total,parts):
    if parts==1: yield (total,); return
    for a in range(total+1):
        for r in comps(total-a,parts-1): yield (a,)+r
flat={}
for h in comps(p*m,p):
    ac=[sum(h[v]*h[(v+u)%p] for v in range(p)) for u in range(1,p)]
    if min(ac)!=max(ac): continue
    if (m*m*p-ac[0])%p: continue
    g=(m*m*p-ac[0])//p   # gamma
    if g==0: continue
    flat.setdefault(g,[]).append(h)
print("p",p,"m",m,"flat h by gamma:",{g:len(v) for g,v in flat.items()})
gen=[x for x in range(2,p) if len({pow(x,e,p) for e in range(p-1)})==p-1][0]
for k in range(2,p-1):
    if (p-1)%k: continue
    H=sorted({pow(gen,(p-1)//k*e,p) for e in range(k)})
    tot=0; ex=[]
    for g,L in flat.items():
        if k*g>m*m: continue
        # backtracking over s in H with partial integrality impossible; do full product but prune by residues
        def rec(i,acc):
            global tot
            if i==k:
                # acc[x][y] = sum_s h_s(x+s y)
                ok=all((m+acc[x][y]-k*m)%p==0 and m+acc[x][y]-k*m>=0 for x in range(p) for y in range(p))
                if ok:
                    tot+=1
                    if len(ex)<3: ex.append([[ (m+acc[x][y]-k*m)//p for y in range(p)] for x in range(p)])
                return
            s=H[i]
            for h in L:
                na=[[acc[x][y]+h[(x+s*y)%p] for y in range(p)] for x in range(p)]
                if i==k-2 or i==k-1 or True:
                    # necessary: remaining can add at most (k-1-i)*pm; need >= (k-1)m ... weak prune only
                    pass
                rec(i+1,na)
        if len(L)**k>5e6: print("k",k,"gamma",g,"too many",len(L)**k); continue
        rec(0,[[0]*p for _ in range(p)])
    print("k",k,"H",H,"number of N:",tot)
    for e in ex:
        for r in e: print("   ",r)
        print()
