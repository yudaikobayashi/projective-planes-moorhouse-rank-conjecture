# symbolic check (sympy, over Q) of the formulas used in NOTES §3.2 (I-c), §5 and §5.4
from sympy import symbols, Rational as Rt, expand, simplify
c1,c3,c4,t,s,y3,y4,a1,a2,a3,a4,a5,p1,p2,p3,p4,p5 = symbols('c1 c3 c4 t s y3 y4 a1 a2 a3 a4 a5 p1 p2 p3 p4 p5')
c=[c1,-c1,c3,c4,-c3-c4]; x=[(s+t)/2,(s-t)/2,y3,y4,0]; a=[a1,a2,a3,a4,a5]; ap=[p1,p2,p3,p4,p5]
L=sum(ci*xi for ci,xi in zip(c,x)); assert expand(L-(c1*t+c3*y3+c4*y4))==0
Q=sum(ci*xi**2 for ci,xi in zip(c,x)); assert expand(Q-(c1*t*s+c3*y3**2+c4*y4**2))==0
C=sum(ci*xi**3/6+ai*xi for ci,xi,ai in zip(c,x,a))
C2=c1*t*(3*s**2+t**2)/24+(c3*y3**3+c4*y4**3)/6+(a1+a2)*s/2+(a1-a2)*t/2+a3*y3+a4*y4
assert expand(C-C2)==0
G=sum(ci*xi**4/24+ai*xi**2/2+pi*xi for ci,xi,ai,pi in zip(c,x,a,ap))
G2=c1*t*s*(s**2+t**2)/48+(c3*y3**4+c4*y4**4)/24+(a1+a2)*(s**2+t**2)/8+(a1-a2)*s*t/4+(a3*y3**2+a4*y4**2)/2+(p1+p2)*s/2+(p1-p2)*t/2+p3*y3+p4*y4
assert expand(G-G2)==0
# (I-c): c=(1,-1,-1,1,0), b5=e
D1,P,R,e,A=symbols('D1 P R e A')
D2=D1-P; D3=D1-R; D4=D1-P-R-e
assert expand(D1-D2-D3+D4+e)==0
D5=-((D1**2-D2**2-D3**2+D4**2)/2+A)/e
k=-e/2-A/e
assert simplify(D5-D2-(-R*(P+e)/e+k))==0 and simplify(D5-D3-(-P*(R+e)/e+k))==0 and simplify(D5-D4-(-P*R/e+k+e))==0
# §5.4: c=(1,-1,-1,-1,2)
t2,t3,t4,kap=symbols('t2 t3 t4 kappa')
xx=[0,-t2,-t3,-t4,-(t2+t3+t4)/2]; cc=[1,-1,-1,-1,2]
assert expand(sum(ci*xi for ci,xi in zip(cc,xx)))==0
q=sum(ci*xi**2 for ci,xi in zip(cc,xx)); sig=t2-t3-t4
assert expand(2*q-(4*t3*t4-sig**2))==0
print('all identities OK')
