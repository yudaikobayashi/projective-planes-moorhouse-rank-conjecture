# m=4. (p,k), k even, 2<=k<=(p-1)/2, possible "degree k/2" type (h_s mod p of exact degree k/2).
# conditions: k^2<=16(p-1)  [E>=p(p-1)/d and (p-1)p^(1-1/d), kE<=16p(p-1)]
#             sum_{i<p} floor(i/(k/2)) <= 4p   [each residue value taken <= k/2 times, sum of lifts <= 4p]
m=4
def primes(a,b):
    s=[True]*(b+1)
    for i in range(2,b+1):
        if s[i]:
            if i>=a: yield i
            for j in range(i*i,b+1,i): s[j]=False
out=[]
for p in primes(11,2048):
    for k in range(2,(p-1)//2+1,2):
        if (p-1)%k: continue
        d=(p-1)//k
        Emin=max((p-1)*p**(1-1/d),(p-1)*p/d)
        if k*Emin>16*p*(p-1)+1e-6: continue
        j=k//2
        if sum(i//j for i in range(p))>m*p: continue
        out.append((p,k,d))
print(len(out)); print(out)
