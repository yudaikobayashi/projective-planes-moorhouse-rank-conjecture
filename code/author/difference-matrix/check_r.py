# Compare brute-force (d,s) (file from rankds.exe) with the classification theorem.
import sys; from collections import Counter; from netlib2 import *; from theory import *
idle(1700)
p = int(sys.argv[1]); res = Counter(); two = set(); done = False
for line in open(sys.argv[2]):
    if line[0] == '#':
        if 'RANKDONE' in line or line.startswith('# DONE'): print(line.strip())
        done = done or 'RANKDONE' in line; continue
    h, r3, r4 = line.split('|')[:3]; d, s = map(int, h.split()); res[(d, s)] += 1
    if s == 0 and d >= 3: print('COUNTEREXAMPLE', line)
    if s == 0 and d == 2:
        D = (tuple([0]*p), tuple(range(p)), tuple(map(int, r3.split())), tuple(map(int, r4.split()))); assert is_diffmat(D, p); two.add(D)
print('p', p, 'complete', done, '(d,s) counts', sorted(res.items()))
th = theory_nets(p, scal=False)
print(' (2,0) normal forms: exhaustive', len(two), ' classification', len(th), ' equal:', two == th)
