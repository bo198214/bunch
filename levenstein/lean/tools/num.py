import cmath,math
p=0.318131505204764+1.337235701430689j
for _ in range(9): p=p-(p-cmath.exp(p))/(1-cmath.exp(p))
c=p.real;d=p.imag;r=.8*d
def orb(z,n=60):
    o=[z]
    for _ in range(n): o.append(cmath.log(o[-1]))
    return o
def AA(z,n=60):
    L=cmath.log(z-p);o=orb(z,n)
    for a,b in zip(o,o[1:]): L+=cmath.log(p*(b-p)/(a-p)) if abs(a-p)>1e-9 else 0
    return L
al=lambda z:AA(z)/p
cis=lambda f:cmath.exp(1j*math.pi*f)
# w0
def f(t): return abs(cmath.exp(c+.7*r*cis(t))-c)-.7*r
g=[i/2000 for i in range(1,2000)]
roots=[ (a,b) for a,b in zip(g,g[1:]) if f(a)*f(b)<0]
print(roots)
lo,hi=roots[-1]
for _ in range(60):
    m=(lo+hi)/2
    if f(m)*f(lo)>0: lo=m
    else: hi=m
w0=c+.7*r*cis(lo);a0=al(w0);print('w0',w0,'a0',a0,'e^w0',cmath.exp(w0))
for f1,f2 in [(.3015,.6375),(.3,.64),(.29,.65),(.28,.66),(.27,.67)]:
    A=max(abs(cmath.log(c+r*cis(f1*i/200))-c)/r for i in range(201))
    B=max(abs(cmath.exp(c+r*cis(f2+(1-f2)*i/200))-c)/r for i in range(201))
    s=max(math.exp(-2*math.pi*(al(c+r*cis(f1+(f2-f1)*i/200)).imag-a0.imag)) for i in range(201))
    print(f1,f2,A,B,s)
# curve
w=w0;pts=[w0]
N=400
for i in range(1,N+1):
    t=a0+i/N
    for _ in range(8):
        h=1e-6;w-= (al(w)-t)/((al(w+h)-al(w-h))/(2*h))
    pts.append(w)
X=[abs(z-c)/r for z in pts]
print('X',[round(X[i],3) for i in range(0,N+1,20)]);print('w',[complex(round(pts[i].real,3),round(pts[i].imag,3)) for i in range(0,N+1,20)])
k=[x*x/(1-x*x) for x in X]; print('k2',[round(k[i],3) for i in range(0,N+1,20)])
print('orbit mods',[ (round(abs(z-p),4)) for z in orb(c+r*cis(.47),25)])
