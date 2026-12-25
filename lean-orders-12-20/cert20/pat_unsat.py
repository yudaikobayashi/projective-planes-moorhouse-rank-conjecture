# Prop. 6.2 (p = 5): the instance of pat.py plus one blocking clause for each of the 192 lines
# Lambda is unsatisfiable. Run pat.py first (it writes pat_sols.pkl); then this script writes
# pat.cnf, pat.drat and pat.lrat. It needs cadical and drat-trim on the PATH.
import pickle, subprocess
from pat import *
CAD="cadical"
DT="drat-trim"
cls=build(); sols,lam=pickle.load(open('pat_sols.pkl','rb'))
allc=[c for _,c in cls]+[blk(d,e) for d,e in lam]
with open('pat.cnf','w',newline='\n') as f:
    f.write(f"p cnf 124 {len(allc)}\n")
    for c in allc: f.write(' '.join(map(str,c))+' 0\n')
r=subprocess.run([CAD,'-q','--no-binary','pat.cnf','pat.drat'],capture_output=True,text=True)
print(r.stdout.strip().splitlines()[-1])
t=subprocess.run([DT,'pat.cnf','pat.drat','-L','pat.lrat'],capture_output=True,text=True)
print([l for l in t.stdout.splitlines() if 'core' in l or 'VERIF' in l])
