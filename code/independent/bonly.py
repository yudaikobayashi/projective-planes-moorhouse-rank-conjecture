# notes/order_4p.md, Sec. 5.3. Usage: python bonly.py p_from p_to
# For each prime p, every non-concentrated size-4 multiset on F_p (WLOG containing 0 and 1,
# since AGL(1,p) preserves max_{t!=0}|g^(zeta^t)|) violates |g^(zeta^t)|^2 <= 16/3 for some t?
import sys, math, numpy as np
def primes(a,b): return [p for p in range(a,b+1) if p>2 and all(p%d for d in range(2,int(p**.5)+1))]
for p in primes(int(sys.argv[1]), int(sys.argv[2])):
    t = np.arange(1, p)
    z = lambda x: np.exp(2j*np.pi*t*x/p)
    base = z(0)+z(1)
    worst = 1e9; worstms = None; surv = []
    for a in range(p):
        za = z(a)
        for b in range(a, p):
            v = np.max(np.abs(base+za+z(b))**2)
            if v < worst: worst, worstms = v, (0,1,a,b)
            if v <= 16/3 + 1e-9: surv.append((0,1,a,b))
    print(p, "survivors", len(surv), "min_max|g|^2 = %.6f (bound 5.3333) at" % worst, worstms, surv[:2], flush=True)
