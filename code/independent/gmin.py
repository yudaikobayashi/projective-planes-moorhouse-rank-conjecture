# Prop. 8.3: minimal |G| ⊂ P×Q covering all s, all t, all ratios t/s (P=aH, Q=bH, H cyclic of order k), several p,a,b
import itertools
def isprime(n): return n>1 and all(n%q for q in range(2,int(n**.5)+1))
for k in (2,4):
  res=set()
  for p in [x for x in range(11,60) if isprime(x) and (x-1)%k==0]:
    g=next(x for x in range(2,p) if all(pow(x,(p-1)//q,p)!=1 for q in range(2,p) if (p-1)%q==0 and isprime(q)))
    H=[pow(g,(p-1)//k*t,p) for t in range(k)]
    for a in range(1,p,3):
      for b in range(1,p,5):
        P=[a*h%p for h in H]; Q=[b*h%p for h in H]; Rr=set(b*pow(a,p-2,p)*h%p for h in H)
        pairs=[(s,t) for s in P for t in Q]
        for m in range(1,k*k+1):
          if any(set(s for s,_ in G)==set(P) and set(t for _,t in G)==set(Q) and set(t*pow(s,p-2,p)%p for s,t in G)==Rr for G in itertools.combinations(pairs,m)):
            res.add(m);break
  print("k",k,"min |G| over tested p,a,b:",res)
# counting inequalities: smallest p>=11 failing each
for name,lhs,rhs in [("X",lambda p:3*4*p,lambda p:4*(2*p+2)),("Pi",lambda p:3*4*p,lambda p:4*(2*(p+2)+4)),("IV",lambda p:5*4*p,lambda p:16*(p+3))]:
  print(name,"inequality LHS<=RHS holds for p in",[p for p in range(2,40) if lhs(p)<=rhs(p)])
