import sys; from netlib2 import *
idle(600)
def build(p, K, S1, U, V):
    return [[(l*(U[j] if l in S1 else V[j])) % p for l in range(p)] for j in range(4)]
def sub(p, n):
    for g in range(2,p):
        if len({pow(g,k,p) for k in range(p-1)})==p-1: break
    h = pow(g,(p-1)//n,p); return g, sorted({pow(h,k,p) for k in range(n)})
p=19; g,K=sub(p,6); print(K)
a,b,c=1,7,8
U=[0,(b+c)%p,(a+c)%p,(a+b)%p]; V=[0,a*(b+c)%p,b*(a+c)%p,c*(a+b)%p]
for S1 in [set(K)|{0}, set(K), {0}|set(K)|{g*x%p for x in K}, set(K)|{g*x%p for x in K}]:
    D=build(p,K,S1,U,V); print(U,V,sorted(S1),is_diffmat(D,p),ds(D,p))
p=13; g,K=sub(p,6)
D=build(p,K,set(K),[0,1,3,9],[0,1,9,3]); print(is_diffmat(D,p),ds(D,p))
