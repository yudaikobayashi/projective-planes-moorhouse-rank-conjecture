# Independent m = 5 scan of (*), notes/thresholds.md, Prop. 9.9 (the relaxation of notes/order_4p.md, Sec. 5.3). Does not read the author's mscan.py.
# Stage 1: Lemma B filter on AGL-normalised multisets {0,1,a,b,c} (vectorised; a multiset is removed only if max|g^|^2 > 25/3 + 1e-9).
# Stage 2: for survivors, all multisets passing Lemma B, homometric classes, 3 convolution conditions, LP + exact rational Farkas certificate (cert.py).
# Usage: python scan5.py p_from p_to   (helpers from scan4p.py in this folder)
import sys, os, itertools, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import scan4p as S
import cert as CERT   # exact_farkas
M = 5
BND = M*M/3.0
def isprime(n): return n > 1 and all(n % d for d in range(2, int(n**.5)+1))
def stage1(p):
    tri = np.array([t for t in itertools.combinations_with_replacement(range(p), 3)], dtype=np.int64)
    a, b, c = tri[:,0], tri[:,1], tri[:,2]
    alive = np.ones(len(tri), bool)
    margin_min = np.full(len(tri), -1e9)  # max over t of |g|^2 so far
    for t in range(1, p):
        idx = np.nonzero(alive)[0]
        if len(idx) == 0: break
        ang = 2*np.pi*t/p
        re = 1 + math.cos(ang) + np.cos(ang*a[idx]) + np.cos(ang*b[idx]) + np.cos(ang*c[idx])
        im = math.sin(ang) + np.sin(ang*a[idx]) + np.sin(ang*b[idx]) + np.sin(ang*c[idx])
        v = re*re + im*im
        kill = v > BND + 1e-9
        alive[idx[kill]] = False
    surv = [tuple(sorted((0, 1) + tuple(int(x) for x in tri[i]))) for i in np.nonzero(alive)[0]]
    return len(tri), surv
def exactB(ms, p):  # recheck surviving ones with the direct formula (all t)
    g = S.vec(ms, p)
    return S.maxB(g, p) <= BND + 1e-9
def stage2(p, surv):
    full = set()
    for ms in surv:
        for a in range(1, p):
            for b in range(p):
                full.add(tuple(sorted((a*x+b) % p for x in ms)))
    full = [ms for ms in full if exactB(ms, p)]
    gv = {ms: S.vec(ms, p) for ms in full}
    ac = {ms: S.autocorr(gv[ms], p) for ms in full}
    classes = {}
    for ms in full: classes.setdefault(ac[ms], []).append(ms)
    reps = sorted({S.canon_agl(ms, p) for ms in full})
    nquad = nfeas = 0; unc = []; stats = {}
    for r1 in reps:
        cls = classes[ac[r1]]; g1 = gv[r1]
        c12 = {ms: S.conv(g1, gv[ms], p) for ms in cls}
        rc34 = {}
        for m3 in cls:
            for m4 in cls:
                rc34.setdefault(S.refl(S.conv(gv[m3], gv[m4], p), p), []).append((m3, m4))
        for m2 in cls:
            for (m3, m4) in rc34.get(c12[m2], []):
                if S.conv(g1, gv[m3], p) != S.refl(S.conv(gv[m2], gv[m4], p), p): continue
                if S.conv(g1, gv[m4], p) != S.refl(S.conv(gv[m2], gv[m3], p), p): continue
                nquad += 1
                okc, cert = CERT.exact_farkas((g1, gv[m2], gv[m3], gv[m4]), p)
                if cert == "FEASIBLE": nfeas += 1
                elif not okc: unc.append(((r1, m2, m3, m4), cert))
                else: stats[cert.split()[0]] = stats.get(cert.split()[0], 0) + 1
    print('  certs', stats, flush=True)
    return len(full), len(reps), nquad, nfeas, unc
if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for p in range(lo, hi+1):
        if not isprime(p) or p == 5: continue
        n, surv = stage1(p)
        orbs = sorted({S.canon_agl(ms, p) for ms in surv}) if surv else []
        line = "p %d normalised %d Bsurv_norm %d Borbits %d" % (p, n, len(surv), len(orbs))
        if surv:
            nf, nr, nq, nfe, unc = stage2(p, surv)
            line += " fullB %d reps %d quads %d feasible %d unverified %d %s" % (nf, nr, nq, nfe, len(unc), unc[:2])
        print(line, flush=True)
