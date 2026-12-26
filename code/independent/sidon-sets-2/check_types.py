"""Types of directions (Lemmas 4.1, 4.3, 4.4) and the arithmetic tables of the note.

Everything is exact integer arithmetic on fibre distributions n = (n_j), j in F_p:
  X = p(E1 - p), Y = p E2 - p^4, T = p * sum_{i+j=2l} n_i n_j n_l - p^3  (= Tr tau).

Usage: python check_types.py
"""
import sys


def primes(lo, hi):
    return [n for n in range(lo, hi) if n > 1 and all(n % q for q in range(2, int(n ** 0.5) + 1))]


def xyt(n, p):
    e1 = sum(v * v for v in n)
    corr = [sum(n[j] * n[(j + x) % p] for j in range(p)) for x in range(p)]
    e2 = sum(c * c for c in corr)
    half = pow(2, -1, p)
    theta = sum(n[i] * n[j] * n[(i + j) * half % p] for i in range(p) for j in range(p))
    return p * (e1 - p), p * e2 - p ** 4, p * theta - p ** 3


def chi(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def subgroup(gens, p):
    H = {1}
    frontier = [1]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = x * g % p
            if y not in H:
                H.add(y)
                frontier.append(y)
    return H


def order(a, p):
    k, x = 1, a % p
    while x != 1:
        x = x * a % p
        k += 1
    return k


def main():
    ok = True

    # --- types (G) and (W): Lemma 4.1 -------------------------------------
    for p in primes(5, 100):
        Q = {x * x % p for x in range(1, p)}
        pstar = chi(-1, p) * p
        for coset in (Q, set(range(1, p)) - Q):
            nG = [1 if j == 0 else (2 if j in coset else 0) for j in range(p)]
            X, Y, T = xyt(nG, p)
            ok &= (X == p * (p - 1) and Y == p * p * (p - 1) and T == 0)
            nW = [(p + 1) // 2 if j == 0 else (1 if j in coset else 0) for j in range(p)]
            X, Y, T = xyt(nW, p)
            if chi(-2, p) == 1:
                kappa8 = (p - 1) * p * (p * p + 3 * pstar)
            else:
                kappa8 = (p - 1) * p * (p * p - pstar)
            ok &= (8 * T == kappa8 and 0 < kappa8 <= (p - 1) * p * p * (p + 3))
    print("types (G), (W): X, Y, Tr tau for 5 <= p < 100:", "ok" if ok else "FAIL")

    # --- type (O) with H = F_p^*: e_j = +-chi(j) ---------------------------
    ok2 = True
    for p in primes(5, 100):
        for sgn in (1, -1):
            n = [1 + sgn * chi(j, p) for j in range(p)]
            X, Y, T = xyt(n, p)
            ok2 &= (X == p * (p - 1) and Y == p * p * (p - 1) and T == 0)
    print("type (O), H = F_p^*:", "ok" if ok2 else "FAIL")

    # --- type (O) with H = Q, p = 1 mod 4: singles and doubles --------------
    ok3 = True
    for p in primes(5, 200):
        if p % 4 != 1:
            continue
        g = next(x for x in range(2, p) if order(x, p) == p - 1)
        K = subgroup([pow(g, 4, p)], p)
        cos = [{h * pow(g, i, p) % p for h in K} for i in range(4)]  # K, gK, g^2K, g^3K
        # xi_0 = +1 on K, -1 on g^2 K (inside Q); on the non-squares gK (+), g^3K (-)
        def dist(e1, e2):
            n = [1] * p
            for j in cos[0]:
                n[j] += e1
            for j in cos[2]:
                n[j] -= e1
            for j in cos[1]:
                n[j] += e2
            for j in cos[3]:
                n[j] -= e2
            return n
        P = None
        for e1, e2 in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
            X, Y, T = xyt(dist(e1, e2), p)
            ok3 &= (X == p * (p - 1) // 2 and T == 0)
            val = (p * X - Y)
            ok3 &= (val % (p - 1) == 0 and val > 0)
            if P is None:
                P = val // (p - 1)
            ok3 &= (val == (p - 1) * P)
        for e1, e2 in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
            X, Y, T = xyt(dist(e1, e2), p)
            ok3 &= (X == p * (p - 1) and T == 0 and Y - p * X == 4 * (p - 1) * P)
        # known closed form (not used in the note): p = a^2 + b^2, b even, P = b^2 p / 4
        b = next(b for b in range(2, p, 2) if int(round((p - b * b) ** 0.5)) ** 2 == p - b * b)
        ok3 &= (4 * P == b * b * p)
    print("type (O), H = Q, p = 1 mod 4 (singles: Y - pX = -(p-1)P, doubles: +4(p-1)P, P > 0):",
          "ok" if ok3 else "FAIL")

    # --- small primes: H is never inside Q for p = 5, 7 ---------------------
    for p in (5, 7, 11, 13):
        Q = {x * x % p for x in range(1, p)}
        bad = [(mu, (-2 - mu) % p) for mu in range(1, p)
               if (-2 - mu) % p != 0 and mu != p - 1 and (-mu) % p in Q and (2 + mu) % p in Q]
        print(f"p={p}: pairs (mu, nu), mu + nu = -2, with -mu, -nu both squares: {bad}")

    # --- pairs (mu, -2 - mu) with chi(mu nu) = 1 not covered ----------------
    exc = []
    for p in primes(5, 60):
        Q = {x * x % p for x in range(1, p)}
        for mu in range(1, p - 1):
            nu = (-2 - mu) % p
            if nu == 0 or mu > nu:
                continue
            if chi(mu * nu, p) == 1 and not Q <= subgroup([(-mu) % p, (-nu) % p], p):
                exc.append((p, mu, nu))
    print("p < 60, chi(mu nu) = 1, H not containing Q (mu <= nu):", exc)

    # --- (mu, nu) = (1, -3): Lemma 5.1 and the list of uncovered primes -----
    ok5 = True
    unc, cov4 = [], []
    for p in primes(5, 400):
        if p % 3 != 1:
            continue
        k = order(-3, p)
        H = subgroup([p - 1, 3], p)
        Q = {x * x % p for x in range(1, p)}
        contains = Q <= H
        pred = (k == (p - 1) // 2) or (4 * k == p - 1 and p % 8 == 5)
        ok5 &= (contains == pred)
        if not contains:
            unc.append((p, (p - 1) // len(H)))
        elif 4 * k == p - 1:
            cov4.append(p)
    print("Lemma 5.1 for p < 400:", "ok" if ok5 else "FAIL")
    print("(1,-3): covered with ord(-3) = (p-1)/4:", cov4)
    print("(1,-3): not covered (p, index of H):", unc)

    ok &= ok2 and ok3 and ok5
    print("ALL OK" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
