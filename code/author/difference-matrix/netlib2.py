# independent brute-force checker for difference-matrix nets.  D: list of k rows, each a list of p residues.
import os, sys, ctypes, threading, time
def idle(limit_sec=1700):
    try: ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
    except Exception: pass
    def w():
        time.sleep(limit_sec); os._exit(3)
    threading.Thread(target=w, daemon=True).start()
def is_diffmat(D, p):
    k = len(D)
    for i in range(k):
        for j in range(i+1, k):
            if len({(D[i][l]-D[j][l]) % p for l in range(p)}) != p: return False
    return True
def rank_mod(rows, p):
    rows = [r[:] for r in rows]; rk = 0; n = len(rows[0])
    for c in range(n):
        pv = None
        for i in range(rk, len(rows)):
            if rows[i][c]: pv = i; break
        if pv is None: continue
        rows[rk], rows[pv] = rows[pv], rows[rk]
        iv = pow(rows[rk][c], p-2, p); rows[rk] = [v*iv % p for v in rows[rk]]
        pr = rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c]; rows[i] = [(a-f*b) % p for a, b in zip(rows[i], pr)]
        rk += 1
    return rk
def rank_net(D, p):
    # p^2 x kp incidence matrix: point (l,m) on line (j, m + D_j(l))
    k = len(D); rows = []
    for l in range(p):
        for m in range(p):
            r = [0]*(k*p)
            for j in range(k): r[j*p + (m + D[j][l]) % p] = 1
            rows.append(r)
    return rank_mod(rows, p)
def d_of(D, p):
    k = len(D); return k*p - rank_net(D, p) - (k-1)
def ds(D, p):
    d = d_of(D, p)
    s = sum(1 for o in range(4) if d_of([D[i] for i in range(4) if i != o], p) > 0)
    return d, s
