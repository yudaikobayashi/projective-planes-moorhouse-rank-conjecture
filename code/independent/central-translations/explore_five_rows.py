import sys, itertools
import numpy as np
from scipy.optimize import linprog
def run(p):
    h=(p-1)//2
    feas=[]
    for c in itertools.combinations_with_replacement(range(1,h+1),5):
        if sum(x*x for x in c)%p: continue
        Z=[e for e in itertools.product((1,-1),repeat=4) if (c[0]+sum(ci*ei for ci,ei in zip(c[1:],e)))%p==0]
        if not Z: continue
        full=[(1,)+e for e in Z]
        A=[[e[i]*e[j] for e in full] for i in range(5) for j in range(i+1,5)]
        A.append([1]*len(full)); b=[0]*10+[1]
        r=linprog(np.zeros(len(full)),A_eq=np.array(A),b_eq=np.array(b),bounds=(0,None),method='highs')
        if r.status==0: feas.append((c,len(full),r.x.round(4).tolist(),full))
    return feas
for p in map(int,sys.argv[1:]):
    f=run(p); print(p,len(f)); 
    for t in f[:3]: print("  ",t[0],t[1],t[2],t[3])
