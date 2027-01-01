# Taylor coefficients of h = lim L^n o exp^n at x0 = ln ln ln 100 (numerical check of nowhere-analytic.pdf)
from mpmath import *
mp.dps = 1400; K = 400
def mul(a,b): return [fsum(a[i]*b[k-i] for i in range(k+1)) for k in range(K+1)]
def Exp(a):
    r=[exp(a[0])]
    for k in range(1,K+1): r.append(fsum(j*a[j]*r[k-j] for j in range(1,k+1))/k)
    return r
def Log(a):
    r=[log(a[0])]
    for k in range(1,K+1): r.append((a[k]-fsum(j*r[j]*a[k-j] for j in range(1,k))/k)/a[0])
    return r
def Sqrt(a):
    r=[sqrt(a[0])]
    for k in range(1,K+1): r.append((a[k]-fsum(r[j]*r[k-j] for j in range(1,k)))/(2*r[0]))
    return r
def L_basechange(a): b=a[:]; b[0]+=1; return Log(b)      # inverse of e^y-1
def L_2sinh(a):                                          # inverse of 2 sinh
    s=mul(a,a); s[0]+=4; s=Sqrt(s); return Log([(x+y)/2 for x,y in zip(a,s)])
X=[[log(log(log(mpf(100)))),mpf(1)]+[mpf(0)]*(K-1)]
for _ in range(4): X.append(Exp(X[-1]))
for name,L in (('change of base eta->e',L_basechange),('2sinh',L_2sinh)):
    for n in (3,4):
        a=X[n]
        for _ in range(n): a=L(a)
        print(name,'n=%d'%n,[(k,nstr(abs(a[k])**(mpf(1)/k),4)) for k in (5,20,40,60,100,200,300,400)])
