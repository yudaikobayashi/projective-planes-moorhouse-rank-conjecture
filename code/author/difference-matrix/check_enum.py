# For every enumerated net: brute-force (d,s); compare with the classification theorem.
import sys, json; from collections import Counter; from netlib2 import *; from theory import *
idle(1700)
p = int(sys.argv[1]); res = Counter(); two = set(); bad = 0; done = False
for line in open(sys.argv[2]):
    w = line.split()
    if w[0] in ('DONE', 'TIMEOUT'): done = (w[0] == 'DONE'); print(line.strip()); continue
    w = list(map(int, w)); sg = w[1:p+1]; g2, g3 = w[p+1], w[p+2]
    D = [[0]*p, list(range(p)), sg, [(g2*l+g3*sg[l]) % p for l in range(p)]]
    assert is_diffmat(D, p)
    d, s = ds(D, p); res[(d, s)] += 1
    if s == 0 and d >= 3:
        bad += 1; print('COUNTEREXAMPLE', D, flush=True)
        json.dump({'p': p, 'D': D, 'd': d, 's': s}, open('counterexample.json', 'w'))
    if s == 0 and d == 2: two.add(canon(D, p))
print('p', p, 'complete', done, '(d,s) counts', sorted(res.items()), 'violations', bad)
th = theory_nets(p)
print(' (2,0) nets found by exhaustive search:', len(two), ' predicted by the classification:', len(th), ' equal:', two == th)
if two != th:
    print(' only search', len(two-th), 'only theory', len(th-two)); 
    for x in list(two-th)[:3]: print('  ', x)
