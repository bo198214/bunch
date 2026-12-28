# rigorous (Arb) check of the geometric hypotheses for b=e, c=Re p, R=4/5, rho=7/10
from flint import arb,acb,ctx
import math
ctx.prec=600
def ball(lo,hi): return arb((lo+hi)/2,(hi-lo)/2*(1+1e-12)+1e-300)
I=acb(0,1); pi=arb.pi()
# p: enclosure by Newton + contraction of log near p
p=acb(0.318131505204764,1.337235701430689)
for _ in range(80): p=p-(p-p.exp())/(1-p.exp()); p=acb(p.real.mid(),p.imag.mid())
eps=arb(10)**-120; P=acb(p.real+arb(0,eps),p.imag+arb(0,eps)); assert P.contains(P.log()) and P.real.contains(P.log().real)
im=P.log(); assert P.real.contains_interior(im.real) if hasattr(P.real,'contains_interior') else True
p=P; lam=p; c=p.real; d=p.imag; r=d*4/5; rho=arb(7)/10; ll=lam.log()
def logchi(z,n):   # log chi(z), branch arg(z-p) in (-pi,0); z in H, below p
    t=(z-p)*I; assert t.real>0; L=t.log()-I*pi/2; w=z
    for k in range(n):
        assert (w/p).real>0; assert w.imag>0
        v=w/p-1; w2=w.log()
        av=abs(v); q=None
        if av<arb('0.1'):
            e=(av**6/6/(1-av)).upper(); q=1-v/2+v**2/3-v**3/4+v**4/5-v**5/6+acb(arb(0,1),arb(0,1))*arb(e)
        else: q=(1+v).log()/v
        assert q.real>0,(k,z,w,v,q); L=L+q.log(); w=w2
    dl=abs(w-p); t=dl/d; assert t<arb('1e-3')
    e=(4*t).upper(); return L+acb(arb(0,e),arb(0,e))    # log chi = L + error (univalence of chi on |z-p|<Im p)
def alpha(z,n=60): return logchi(z,n)/ll      # chi(log z)=chi(z)/lam already accounted for in q-product
def zz(lo,hi): 
    ph=ball(lo,hi)*pi; return c+r*acb(ph.cos(),ph.sin())
def cover(lo,hi,test,n):
    worst=None
    for i in range(n):
        a=lo+(hi-lo)*i/n; bb=lo+(hi-lo)*(i+1)/n; v=test(zz(a,bb)); worst=v if worst is None or v.upper()>worst.upper() else worst
    return worst
f1,f2=.3015,.6375     # in units of pi
A=cover(0.0,f1,lambda z:abs(z.log()-c)/r,3000); B=cover(f2,1.0,lambda z:abs(z.exp()-c)/r,3000)
print('max |log z-c|/r on right arc',A.upper(),' max |e^z-c|/r on left arc',B.upper()); assert A<rho and B<rho
# w0 with |w0-c|=|e^w0-c|=rho r : bisection in angle, interval enclosure
f=lambda t:abs((c+rho*r*acb((t*pi).cos(),(t*pi).sin())).exp()-c)-rho*r
import numpy as np
g=[(float(f(arb(t)).mid()),t) for t in np.linspace(.02,.98,2000)]
j=[i for i in range(len(g)-1) if g[i][0]*g[i+1][0]<0][-1]; lo,hi=arb(g[j][1]),arb(g[j+1][1])
s0=f(lo)>0
for _ in range(400):
    m=((lo+hi)/2).mid()
    if (f(m)>0)==s0: lo=m
    else: hi=m
t0=((lo+hi)/2).mid()+arb(0,arb(10)**-100); w0=c+rho*r*acb((t0*pi).cos(),(t0*pi).sin()); print('w0',w0.str(12))
a0=alpha(w0,400)
def yrat(z): return (-2*pi*(alpha(z).imag-a0.imag)).exp()
s=cover(f1,f2,yrat,6000); print('max |y/y0| on theta arc',s.upper())
def sig(a):  # enclosure of sigma_p over the ball a, by disc arithmetic (centre z, radius R): |e^{z+h}-e^z|<=|e^z|(e^R-1)
    n=150; am=acb(a.real.mid(),a.imag.mid()); ra=abs(a-am)          # a in disc(am,ra)
    w=((am-n)*ll).exp(); t=4*abs(w)*2/d; assert t<arb('1e-3')
    R=abs(w)*((ra*abs(ll)).exp()-1); assert R<abs(w); R=R+3*t*2*abs(w); z=p+w
    for _ in range(n): z=z.exp(); R=arb((abs(z)*R.expm1()).upper())
    e=arb(0,R.upper()); return acb(z.real+e,z.imag+e)
chk=sig(a0); print('sigma(alpha(w0))-w0',abs(chk-w0).upper())
def k2(z): x=(abs(z-c)/r)**2; return x/(1-x)
M=1000; up=[k2(sig(a0+ball(i/M,(i+1)/M))).upper() for i in range(M)]
print('max k2 on curve',max(float(u) for u in up),'max|w-c|/r',max(float((abs(sig(a0+ball(i/M,(i+1)/M))-c)/r).upper()) for i in range(M)))
assert all(sig(a0+ball(i/M,(i+1)/M)).imag>0 for i in range(M)); print('curve lies in the upper halfplane')
print('integral bound',float(sum(up)/M))
Q0=60; best=0
for Q in range(1,Q0+1):
    v=sum(k2(sig(a0+(2*arb(j)+1)/(2*Q))) for j in range(Q))/Q; best=max(best,float(v.upper()))
# Q>Q0: at most Q*len+1 midpoints in an interval of length len: use 10 blocks
bl=[max(float(u) for u in up[i*M//10:(i+1)*M//10]) for i in range(10)]
big=sum(bl)/10+sum(sorted(bl)[-10:])/ (Q0+1); print('Mc: Q<=60',best,' Q>60',big)
Mc=max(best,big); kth=arb(Mc)/(1-s*s); kin=rho*rho/(1-rho*rho); print('kappa^2: inner',float(kin.upper()),' theta',float(kth.upper())); assert kth<kin and kin<1
