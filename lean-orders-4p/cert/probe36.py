import itertools
from gen36 import build
from pysat.solvers import Cadical153
var,cls=build(True,1)
print('clauses by len',{k:sum(1 for c in cls if len(c)==k) for k in range(1,13)})
no4=[c for c in cls if len(c)!=4 or min(c)>0]
with Cadical153(bootstrap_with=no4) as s:
    print('without ortho:', s.solve())
    M=set(x for x in s.get_model() if x>0)
inv={v:k for k,v in var.items()}
F={};G={}
for m in M:
    T,x,y,f=inv[m]; (F if T=='P' else G)[(x,y)]=f
print(len(F),len(G))
s=Cadical153(bootstrap_with=cls, with_proof=True)
print(s.solve()); pr=s.get_proof(); print('proof lines',len(pr), 'adds', sum(1 for l in pr if not l.startswith('d')))
open('p36.drat','w').write('\n'.join(pr)+'\n')
with open('p36.cnf','w') as f:
    f.write(f"p cnf {len(var)} {len(cls)}\n")
    for c in cls: f.write(' '.join(map(str,c))+' 0\n')
