# Independent recomputation of W(m) (Hermite) and of the Minkowski version, notes/thresholds.md, Sec. 9.3. Does not read the author's thresholds.py.
import math
from fractions import Fraction
HERM_POW = {1:Fraction(1),2:Fraction(4,3),3:Fraction(2),4:Fraction(4),5:Fraction(8),6:Fraction(64,3),7:Fraction(64),8:Fraction(256)}  # gamma_r^r
def gamma(r):
    if r in HERM_POW: return float(HERM_POW[r])**(1.0/r)
    return (2/math.pi)*math.gamma(2+r/2)**(2.0/r)   # Blichfeldt upper bound
def R2(m): return m*(1-1/math.sqrt(3))/(2*math.pi**2)
def omega(r): return math.pi**(r/2)/math.gamma(r/2+1)
def partitions(m, maxp=None):
    if maxp is None: maxp = m
    if m == 0: yield (); return
    for k in range(min(m, maxp), 0, -1):
        for rest in partitions(m-k, k): yield (k,)+rest
def bounds(part, m):
    # part sorted descending; base y_0 = largest multiplicity (best choice); r = len-1
    r = len(part)-1
    prod = math.prod(part[1:])
    H = math.sqrt(prod)*(gamma(r)/R2(m))**(r/2)
    Mk = 2**r*math.sqrt(prod)/(omega(r)*R2(m)**(r/2))
    # also worst base (product over all but smallest) for reference
    prodw = math.prod(sorted(part)[1:])
    Hw = math.sqrt(prodw)*(gamma(r)/R2(m))**(r/2)
    return H, Mk, Hw
for m in range(2, 31):
    best = max(((bounds(pt, m), pt) for pt in partitions(m) if len(pt) >= 2), key=lambda z: z[0][0])
    bestM = max(((bounds(pt, m), pt) for pt in partitions(m) if len(pt) >= 2), key=lambda z: z[0][1])
    bestW = max(((bounds(pt, m), pt) for pt in partitions(m) if len(pt) >= 2), key=lambda z: z[0][2])
    sets = bounds(tuple([1]*m), m)
    print(m, "R2=%.5f" % R2(m), "set: Herm %.1f Mink %.1f" % sets[:2],
          "| worstHerm %.1f %s | worstMink %.1f %s | worstHerm(bad base) %.1f %s" % (best[0][0], best[1] if best[1] != tuple([1]*m) else "set",
          bestM[0][1], bestM[1] if bestM[1] != tuple([1]*m) else "set", bestW[0][2], bestW[1] if bestW[1] != tuple([1]*m) else "set"))
