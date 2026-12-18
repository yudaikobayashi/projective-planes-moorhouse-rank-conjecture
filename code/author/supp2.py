# Type II_4 (notes/lemma_x.md, Prop. 3.2): the relation alpha t4 + beta t2 + gamma t1 has components Phi_1(alpha,beta), Phi_2(alpha,gamma), Phi_3(alpha,beta+gamma), Phi_4(beta,gamma).
# Zeros: Phi_1..3 on the axes, Phi_4 on the axes and beta+gamma=0. Supports are invariant under scalars. Rule: the number of nonzero Phi_i is 0, 1 or 4.
import sys, itertools
p=int(sys.argv[1]); inv=lambda x: pow(x%p,p-2,p)
# Candidate supports: Phi_1..3 -> ratio beta/alpha etc. in F_p^*;  Phi_4 -> beta/gamma in F_p^* \ {-1}
U=list(range(1,p)); U4=[u for u in U if u!=p-1]
cons=set()
for al,be,ga in itertools.product(range(p),repeat=3):
    lits=[]
    if al and be: lits.append((0,be*inv(al)%p))
    if al and ga: lits.append((1,ga*inv(al)%p))
    if al and (be+ga)%p: lits.append((2,(be+ga)*inv(al)%p))
    if be and ga and (be+ga)%p: lits.append((3,be*inv(ga)%p))
    if lits: cons.add(tuple(lits))
subs=lambda X:[frozenset(s) for k in range(1,len(X)+1) for s in itertools.combinations(X,k)]
SS=[subs(U),subs(U),subs(U),subs(U4)]
sols=[]
def ok(A):
    for c in cons:
        if any(i>=len(A) for i,_ in c): continue
        if sum(1 for i,r in c if r in A[i]) not in (0,1,4): return False
    return True
def rec(A):
    if len(A)==4: sols.append(tuple(A)); return
    for s in SS[len(A)]:
        A.append(s)
        if ok(A): rec(A)
        A.pop()
rec([])
print("p",p,"patterns",len(sols),"all singletons:",all(len(x)==1 for s in sols for x in s))
