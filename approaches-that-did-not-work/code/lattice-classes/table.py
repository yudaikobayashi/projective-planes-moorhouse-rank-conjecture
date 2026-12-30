# Orders of magnitude: number of unimodular overlattices of L_n vs mass of the genus of Z^N.
from mpmath import mp, mpf, gamma, pi, zeta, log10, factorial, loggamma, log
mp.dps = 30
def log10_std_mass(N):
    # Minkowski-Siegel "standard mass" for dimension N (odd N); 2-adic factor O(1) ignored
    s = log(2) - mpf(N*(N+1))/4*log(pi)
    for j in range(1, N+1): s += loggamma(mpf(j)/2)
    for i in range(1, (N-1)//2+1): s += log(zeta(2*i))
    return s/log(10)
def log10_lag(p, m, plus=True):
    # maximal totally isotropic subspaces of a hyperbolic quadratic space of dim 2m over F_p: prod_{i=0}^{m-1}(p^i+1)
    return sum(log10(mpf(p)**i+1) for i in range(m))
def log10_sp(m):
    return sum(log10(mpf(2)**i+1) for i in range(1, m+1))
print("check N=7: std", mp.nstr(10**log10_std_mass(7),6), " true mass 1/(2^7 7!) =", mp.nstr(1/(mpf(2)**7*factorial(7)),6))
true13 = 1/(mpf(2)**13*factorial(13)) + 1/(mpf(696729600)*32*120) + 1/(mpf(2)**11*factorial(12)*2)
print("check N=13: std", mp.nstr(10**log10_std_mass(13),6), " true mass =", mp.nstr(true13,6))
aut = {2:168, 3:5616, 5:372000, 7:5630688}
rows = []
for n, primes in [(2,[2]),(3,[3]),(5,[5]),(7,[7]),(10,[2,5]),(11,[11]),(13,[13]),(26,[2,13])]:
    N = n*n+n+1; m = (N-1)//2
    lagI = sum(log10_lag(p, m) for p in primes)            # type I (q_w-Lagrangians; = all for odd n)
    lagII = lagI if n % 2 else (log10_sp(m) + sum(log10_lag(p, m) for p in primes if p != 2))
    mass = log10_std_mass(N)
    oz = N*log10(2) + log10(factorial(N))
    share = -oz - mass
    perm = log10(factorial(N))
    planes = (perm - log10(aut[n])) if n in aut else None
    # mean of r(M, L_n) over the genus (weights 1/|O(M)|): (#Lag * |O(Z^N)| ... ) -> #Lag/|O(L)| / mass, |O(L)| ~ 2 N!
    mean_r = lagII - (perm + log10(2)) - mass
    rows.append((n, N, float(lagI), float(lagII), float(mass), float(share), float(mean_r), None if planes is None else float(planes)))
print("n  N  log10#LagI  log10#LagII  log10 mass  log10 share(Z^N)  log10 mean r(M,L)  log10 #Z^N-overlattices(typeI, known planes)")
for r in rows: print(r)
