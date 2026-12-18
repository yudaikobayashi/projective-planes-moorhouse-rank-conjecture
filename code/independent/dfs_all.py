import itertools, sys
sys.argv=['x']
exec(open('dfs_check.py',encoding='utf-8').read().split('for par in')[0])
from collections import Counter
c=Counter(); mx=0
for par in itertools.product(range(1,5),repeat=4):
    r,nodes,t=run(*par); c[(par[0]==par[1], r)]+=1; mx=max(mx,nodes)
print(c, 'max nodes', mx)
