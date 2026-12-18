# Stage 1 of scan5.py only (Lemma B filter), for primes where nothing survives. Usage: python stage1only.py p_from p_to
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import scan5 as T
lo, hi = int(sys.argv[1]), int(sys.argv[2])
for p in range(lo, hi+1):
    if not T.isprime(p) or p == 5: continue
    n, surv = T.stage1(p)
    print("p %d normalised %d Bsurv_norm %d" % (p, n, len(surv)), surv[:3], flush=True)
