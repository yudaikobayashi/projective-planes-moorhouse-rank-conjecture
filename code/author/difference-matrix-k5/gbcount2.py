# variant of gbcount.py: zero pair-sum {1,2} with A_12 = a_1 + a_2 = 0 (Lemma T: the pole of G at the 1_{12} places drops below 2nu)
import sys
src = open('gbcount.py').read().split("z = lambda: [0]*5")[0]
exec(src)
def trial2(name, cgen, pairs, ntr=5):
    res = []
    for _ in range(ntr):
        c = cgen(); a = [R() for _ in range(5)]; a1 = [R() for _ in range(5)]
        for (i, j) in pairs: a[j] = (-a[i]) % p
        res.append(qdim(system(c, [0]*5, a, a1, R()), [x2, x3, x4, x5]))
    print(name, res); sys.stdout.flush()
trial2('one pair, A_12 = 0 (expected <= 18)', c5_onepair, [(0, 1)])
trial2('two pairs, A_12 = A_13 = 0 (expected <= 12)', c5_twopair, [(0, 1), (0, 2)])
trial2('c=(1,-1,-1,-1,2), A_12 = A_13 = A_14 = 0 (expected <= 6; -1 = positive dimensional)', lambda: [1, p-1, p-1, p-1, 2], [(0, 1), (0, 2), (0, 3)])
