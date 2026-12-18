# notes/lemma_x.md, Prop. 3.2. Type I: support patterns A_1..A_4 (subsets of ratios F_p\{0,1}) allowed by the rule
# "for each delta in F_p^4/<1>: number of i with delta^(i) in supp Phi_i is 0,1 or 4".
import sys, itertools
p=int(sys.argv[1])
R=[r for r in range(2,p)]
inv=lambda x: pow(x,p-2,p)
def ratio(u,v,w): return (v-u)*inv((w-u)%p)%p
# all delta=(0,d2,d3,d4) up to scaling: enumerate all, collect constraint tuples
cons=set()
for d in itertools.product(range(p),repeat=3):
    dl=(0,)+d
    lits=[]
    for i in range(4):
        tr=[dl[j] for j in range(4) if j!=i]
        if len(set(tr))<3: continue
        lits.append((i,ratio(*tr)))
    if lits: cons.add(tuple(lits))
cons=sorted(cons)
print("p",p,"constraints",len(cons))
subsets=[frozenset(s) for k in range(1,len(R)+1) for s in itertools.combinations(R,k)]
cnt=0
def ok(A,full):
    for c in cons:
        if not full and any(i>=len(A) for i,_ in c): continue
        k=sum(1 for i,r in c if r in A[i])
        if k not in (0,1,4): return False
    return True
sols=[]
def rec(A):
    if len(A)==4:
        if ok(A,True): sols.append(tuple(A))
        return
    for s in subsets:
        A.append(s)
        if ok(A,False): rec(A)
        A.pop()
rec([])
print("patterns",len(sols))
for s in sols[:40]: print([sorted(x) for x in s])
