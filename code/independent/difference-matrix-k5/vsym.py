# symbolic identities used in the hand proof (independent re-derivation)
from sympy import symbols, expand, simplify, Rational as R, factor, Poly
x1,x2,x3,x4,x5,e,A,k = symbols('x1:6 e A k')
# section 5: (C),(G) in coordinates t,s,y3,y4 with x5=0
t,s,y3,y4,c1,c3,c4 = symbols('t s y3 y4 c1 c3 c4')
a = symbols('a1:6'); ap = symbols('ap1:6'); App = symbols('App')
c = [c1,-c1,c3,c4,-c3-c4]; xs = [(s+t)/2,(s-t)/2,y3,y4,0]
C = sum(c[j]*xs[j]**3/6 + a[j]*xs[j] + ap[j] for j in range(5))
G = sum(c[j]*xs[j]**4/24 + a[j]*xs[j]**2/2 + ap[j]*xs[j] for j in range(5)) + App
Cn = c1*t*(3*s**2+t**2)/24 + (c3*y3**3+c4*y4**3)/6 + (a[0]+a[1])*s/2 + (a[0]-a[1])*t/2 + a[2]*y3 + a[3]*y4 + sum(ap)
Gn = c1*t*s*(s**2+t**2)/48 + (c3*y3**4+c4*y4**4)/24 + (a[0]+a[1])*(s**2+t**2)/8 + (a[0]-a[1])*s*t/4 + (a[2]*y3**2+a[3]*y4**2)/2 + (ap[0]+ap[1])*s/2 + (ap[0]-ap[1])*t/2 + ap[2]*y3 + ap[3]*y4 + App
print("5 (C):", expand(C-Cn)==0, " (G):", expand(G-Gn)==0)
# 5.4: c=(1,-1,-1,-1,2), x1 = x2+x3+x4-2x5
X1 = x2+x3+x4-2*x5
q = X1**2-x2**2-x3**2-x4**2+2*x5**2
s2,s3,s4 = 2*(x5-x2),2*(x5-x3),2*(x5-x4); t2,t3,t4 = X1-x2,X1-x3,X1-x4
print("5.4 4 t3 t4 = s2^2 + 2q:", expand(4*t3*t4 - s2**2 - 2*q)==0, " s2s3+s2s4+s3s4 = 2q:", expand(s2*s3+s2*s4+s3*s4-2*q)==0, " s2 = t2-t3-t4:", expand(s2-(t2-t3-t4))==0)
# 5.4 N=1
T,b,bp,d,r = symbols('T b bp d r')
pol = Poly(expand(d - b*(T-r)**3 - bp*(T+r)**3 - T*(T**2-r**2)), T)
print("5.4 N=1 coefficients (T^3..T^0):", pol.all_coeffs())
# 3.2 (I-c)
D1,P,Rr = symbols('D1 P R')
D2,D3,D4 = D1-P, D1-Rr, D1-P-Rr-e
D5 = -((D1**2-D2**2-D3**2+D4**2)/2 + A)/e
kk = -e/2 - A/e
print("3.2(I-c):", simplify(D5-D2-(-Rr*(P+e)/e+kk))==0, simplify(D5-D3-(-P*(Rr+e)/e+kk))==0, simplify(D5-D4-(-P*Rr/e+kk+e))==0)
# section 4: alpha^2 beta coefficient
di,dj,dk,al,be = symbols('di dj dk al be')
lhs = di**2*al**3+dj**2*be**3-dk**2*(al+be)**3
rhs = ((di-dk)*al+(dj-dk)*be)*(di*al**2+dj*be**2+dk*(al+be)**2)
print("4: lhs-rhs =", factor(expand(lhs-rhs)))
# tangent of conic and cubic at infinity at 1_B: gradients of sum c y^2 and sum c y^3 at y=1_{12}+s*1 restricted to H are proportional
