import numpy as np
def rank_mod_p_factory(p):
    def rank_mod_p(M):
        M = M.copy() % p
        r = 0
        rows, cols = M.shape
        for c in range(cols):
            piv = None
            for i in range(r, rows):
                if M[i, c]:
                    piv = i; break
            if piv is None: continue
            if piv != r: M[[r, piv]] = M[[piv, r]]
            M[r] = (M[r] * pow(int(M[r, c]), -1, p)) % p
            for i in np.nonzero(M[:, c])[0]:
                if i != r:
                    M[i] = (M[i] - M[i, c] * M[r]) % p
            r += 1
            if r == rows: break
        return r
    return rank_mod_p
