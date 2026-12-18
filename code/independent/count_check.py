# Independent check of notes/counts.md (written without reading the author's programs).
# Integers and Fractions only; runs in seconds.
import itertools, math
from fractions import Fraction as F
C=math.comb
# ---- Theorem 10.3: the counting bound, exact arithmetic ----
def bound_first(N,c):
    # first form (Remark 10.4): X >= P*g(dbar), g(d) = d(d-c)/2 (Jensen); X <= 3 mu (N-3)
    P,T=C(N,2),C(N,3)
    best=None
    for s in range(T+1):
        d=F(3*s,P); lhs=P*d*(d-c)/2
        rhs=3*(T-s)*(N-3)
        if lhs<=rhs: best=s
    return T,best,T-best
def bound_improved(N,c):
    # X <= 3 mu (N-3) - 2*sum_uv C(e_uv,2), e_uv = N-2-d_uv
    # per pair h(d) = d(d-c)/2 + (N-2-d)(N-3-d), convex -> sum >= P h(dbar)
    P,T=C(N,2),C(N,3); best=None
    for s in range(T+1):
        d=F(3*s,P); e=N-2-d
        if P*(d*(d-c)/2 + e*(e-1)) <= 3*(T-s)*(N-3): best=s
    return T,best,T-best
for n,c in [(12,2),(20,3),(28,3)]:
    print('Thm 10.3 n',n,'(triples, max special, min non-special): first form',bound_first(n+1,c),' improved',bound_improved(n+1,c))
# ---- Proposition 10.2: brute force over the missing triples ----
def f_min(t,c,kmax):
    pts=range(t); tr=list(itertools.combinations(pts,3)); idx={x:i for i,x in enumerate(tr)}
    def mask(S): return sum(1<<idx[x] for x in itertools.combinations(S,3))
    f5=[(mask(Fv),[mask(Q) for Q in itertools.combinations(Fv,4)]) for Fv in itertools.combinations(pts,5)]
    big=[mask(Q) for Q in itertools.combinations(pts,c+3)]
    full=(1<<len(tr))-1
    def ok(S):
        for m in big:
            if S&m==m: return False
        for m,subs in f5:
            if S&m!=m and sum(1 for q in subs if S&q==q)>=2: return False
        return True
    for k in range(kmax+1):
        for miss in itertools.combinations(range(len(tr)),k):
            S=full
            for i in miss: S&=~(1<<i)
            if ok(S): return k,[tr[i] for i in miss]
    return None
for t,c in [(5,2),(6,2),(6,3),(7,2),(7,3)]:
    print('Prop 10.2 t',t,'c',c,'(least number of non-special triples, an example)',f_min(t,c,7))
