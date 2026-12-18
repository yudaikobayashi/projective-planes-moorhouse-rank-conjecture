import pickle, sympy
res=pickle.load(open('cand7.pkl','rb'))
def order(a,p):
    o=1;x=a%p
    while x!=1: x=x*a%p;o+=1
    return o
import collections
summ=collections.defaultdict(set)
for (p,k,d,i,beta,M,err) in res:
    assert err<1e-20
    fac=sympy.factorint(M)
    oddprimes=[l for l in fac if order(l,p)%2==1]
    # primes of even order: self-conjugate. f_K = order of l in F_p^*/H = order(l)/gcd(order(l),k)... exponent of l in M = f_K * sum v
    bad=False
    for l,e in fac.items():
        o=order(l,p)
        if o%2==0:
            # f_K: smallest f with l^f in H  (H = k-th roots of unity: l^(f*k)==1)
            f=1
            while pow(l,f*k,p)!=1: f+=1
            if e%f: raise Exception
            if (e//f)%2==1: bad=True   # sum of valuations odd -> some v odd -> contradiction
    tag='dead' if bad else ('selfconj' if not oddprimes else 'open:'+','.join(f'{l}^{fac[l]}(ord{order(l,p)})' for l in oddprimes))
    summ[(p,k,d)].add((i,M,tag))
for c in sorted(summ):
    alive=sorted(x for x in summ[c] if x[2]!='dead')
    print(c,len(summ[c]),'alive',len(alive),alive[:30])
