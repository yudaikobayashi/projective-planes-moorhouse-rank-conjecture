# Prop 3.5 instances: parameters (rho, sigma) in F_5^* (kappa_1 = lambda_1 = 1 after normalisation).
import itertools, sys, subprocess
p=5
CAD="cadical"  # on the PATH
DT="drat-trim"  # on the PATH
NZ=[1,2,3,4]
pts=[(a1,c1,a2,c2) for a1 in range(5) for c1 in NZ for a2 in range(5) for c2 in NZ]
def var(P,f):
    a1,c1,a2,c2=P
    return (((a1*4+(c1-1))*5+a2)*4+(c2-1))*4+(f-1)+1
def build(rho,sig,drop=()):
    cls=[]
    dom={P:[f for f in NZ if (P[1]+P[3]+f)%5!=0] for P in pts}
    for P in pts:
        cls.append((('alo',P),[var(P,f) for f in dom[P]]))
    from collections import defaultdict
    def amo_groups(key,name):
        g=defaultdict(list)
        for P in pts:
            for f in dom[P]:
                g[key(P,f)].append((P,f))
        for k,L in g.items():
            for (x,y) in itertools.combinations(L,2):
                cls.append(((name,x,y),[-var(*x),-var(*y)]))
    if 'ik' not in drop: amo_groups(lambda P,f:(P[0],P[1],P[2],f),'ik')
    if 'jk' not in drop: amo_groups(lambda P,f:(P[2],P[3],P[0],f),'jk')
    if 'il' not in drop: amo_groups(lambda P,f:(P[0],P[1],(rho*P[2]+sig*P[3])%5,(P[3]+f)%5),'il')
    if 'jl' not in drop: amo_groups(lambda P,f:(P[2],P[3],(P[0]+P[1])%5,(P[1]+f)%5),'jl')
    if 'kl' not in drop: amo_groups(lambda P,f:((P[0]+P[2])%5,f,(P[0]+P[1]+rho*P[2]+sig*P[3])%5,(P[1]+P[3]+f)%5),'kl')
    return cls
def write(cls,fn):
    with open(fn,'w',newline='\n') as f:
        f.write(f"p cnf 1600 {len(cls)}\n")
        for _,c in cls: f.write(' '.join(map(str,c))+' 0\n')
if __name__=="__main__":
    for rho in NZ:
        for sig in NZ:
            cls=build(rho,sig); fn=f"s35_{rho}{sig}"
            write(cls,fn+'.cnf')
            r=subprocess.run([CAD,'-q','--no-binary',fn+'.cnf',fn+'.drat'],capture_output=True,text=True)
            res=r.stdout.strip().splitlines()[-1] if r.stdout.strip() else '?'
            if 'UNSAT' in res:
                t=subprocess.run([DT,fn+'.cnf',fn+'.drat','-L',fn+'.lrat'],capture_output=True,text=True)
                core=[l for l in t.stdout.splitlines() if 'core' in l or 'VERIF' in l]
                print(rho,sig,len(cls),res,core,flush=True)
            else: print(rho,sig,len(cls),res,flush=True)
