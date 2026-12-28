"""Rigorous (Arb) check of the estimates for the corrected iteration of sexpinit, for all bases b in [1.9,10], R=4/5, rho=7/10.
Notation and enclosures as in verify_interval.py.  Proved for every b in the range:
(1) at every point z of the upper half circle the program's rule (repeat E or log while the distance to c decreases) ends after
    at most one step, or it ends outside |x|<=rho, and then the theta equation is used;
(2) the squared norm F(x) of e -> (Pe)(x), P the linear part of the correction renormr, satisfies F <= KAPPA2 at all arguments used
    in (E), (L), and mean F(w(t_i))/(1-s^2) <= KAPPA2 for all Q>=1."""
import sys, math
from multiprocessing import Pool
from flint import arb,acb
from verify_interval import (Par,Fail,need,ball,up,logchi,curve,lnb,I,PI,R,RHO)
KAPPA2=arb('0.75')
def functional(x0,x1):
    """F(x)=sum_{m>=3}|x^m-A_m x-B_m x^2|^2 with A_m(x1-x0)+B_m(x1^2-x0^2)=x1^m-x0^m, A_m, B_m real."""
    u=x1-x0; v=u*(x1+x0); D=u.real*v.imag-u.imag*v.real; need(D>0 or D<0)
    al=acb(v.imag,v.real)/(2*D); be=-acb(u.imag,u.real)/(2*D)
    c0,c1=x0.conjugate(),x1.conjugate()
    def K(p,q): t=p*q.conjugate(); return t**3/(1-t)
    base=[(1,x1),(-1,x0),(1,c1),(-1,c0)]
    # x^m-A_m x-B_m x^2 = x^m - g(x1^m-x0^m) - h(c1^m-c0^m),  g=al x+be x^2, h=conj(al) x+conj(be) x^2
    G11=K(x1,x1)+K(x0,x0)-K(x1,x0)-K(x0,x1); G12=K(x1,c1)+K(x0,c0)-K(x1,c0)-K(x0,c1); G22=G11.conjugate()
    def F(x):
        g=x*(al+be*x); h=x*(al.conjugate()+be.conjugate()*x)
        s=K(x,x)+abs(g)**2*G11+abs(h)**2*G22+2*g*h.conjugate()*G12
        s-=2*g.conjugate()*(K(x,x1)-K(x,x0))+2*h.conjugate()*(K(x,c1)-K(x,c0))
        return s.real
    return F
def check(y0,y1,NT=160,NC=200):
    P=Par(y0,y1); y=P.y; pi=math.pi
    pt=lambda q,ph: (q*acb(ph.cos(),ph.sin())-I)*y
    E=lambda d: P.lbox*(d.exp()-1)
    lg=lambda d: (1+d/P.lbox).log()
    X=lambda d: (d+I*y)/(R*y)
    # w0, as in verify_interval.py
    f=lambda a,b: abs(X(E(pt(R*RHO,ball(a,b)))))-RHO
    st=pi/2000; lo=0.0
    while f(lo,lo+st)>0: lo+=st
    s=st
    while s>st/64:
        if f(lo,lo+s)>0: lo+=s
        else: s/=2
    hi=pi
    while f(hi-st,hi)<0: hi-=st
    s=st
    while s>st/64:
        if f(hi-s,hi)<0: hi-=s
        else: s/=2
    need(hi>lo and hi-lo<.02)
    ph=ball(lo,hi); w0=pt(R*RHO,ph); lc=logchi(P,w0); F=functional(X(w0),X(E(w0)))
    worst=0.0
    def used(x):
        nonlocal worst
        v=up(F(x)); need(v<KAPPA2); worst=max(worst,float(v))
    # rule and (E), (L) on the upper half circle
    t0=t1=None; N=1000
    todo=[(pi*i/N,pi*(i+1)/N+1e-12) for i in range(N)][::-1]
    while todo:
        a,b=todo.pop(); z=pt(R,ball(a,b)); theta=True
        try:
            xe=X(E(z)); re=abs(xe)
            if not re>1:                                  # E may be applied
                need(abs(X(E(E(z))))>re)                  # but not twice
                if not re>RHO: used(xe)
                if re<RHO: theta=False
            else:
                xl=X(lg(z)); rl=abs(xl)
                if not rl>1:
                    v=1+lg(z)/P.lbox                  # near v=0 use |log v| >= -log|v|
                    need(abs(X(lg(lg(z))))>rl or (abs(v)<1 and -arb(up(abs(v))).log()/(R*y)>rl))
                    if not rl>RHO: used(xl)
                    if rl<RHO: theta=False
            if not re>1 and not re<1:                     # undecided: log may be applied as well
                xl=X(lg(z)); need(abs(xl)>1)
        except (Fail,ZeroDivisionError):
            if b-a<pi/N/40: raise Fail
            m=(a+b)/2; todo+=[(m,b),(a,m)]; continue
        if theta: t0=a if t0 is None else min(t0,a); t1=b if t1 is None else max(t1,b)
    smax=arb(0)
    for i in range(NT):
        z=pt(R,ball(t0+(t1-t0)*i/NT,t0+(t1-t0)*(i+1)/NT)); d=(logchi(P,z)-lc)/P.ll
        e=up((-2*PI*d.imag).exp()); smax=e if e>smax else smax
    U=[]
    for i in range(NC):
        x=X(curve(P,lc,ball(i/NC,(i+1)/NC))); need(abs(x)<arb('0.9')); U.append(float(up(F(x)))*(1+1e-12))
    # means over the midpoints (2i-1)/(2Q): directly for Q<=60, by variation for Q>60
    var=sum(abs(U[i+1]-U[i]) for i in range(NC-1)); Mc=sum(U)/NC+var/(2*61)
    for Q in range(1,61):
        tot=0
        for i in range(1,Q+1):
            num=(2*i-1)*NC; j=num//(2*Q); u=U[min(j,NC-1)]
            if num%(2*Q)==0 and j>0: u=max(u,U[j-1])
            tot+=u
        Mc=max(Mc,tot/Q)
    need(smax<1); k2=up(arb(Mc)*(1+1e-9)/(1-smax**2)); need(k2<KAPPA2)
    return worst,float(k2)
def work(iv):
    todo=[iv]; cnt=0; w=[0,0]
    while todo:
        a,b=todo.pop()
        try: r=check(a,b); cnt+=1; w=[max(p,q) for p,q in zip(w,r)]
        except (Fail,ZeroDivisionError):
            if b-a<2e-6: return ('FAILED',a,b)
            m=(a+b)/2; todo+=[(m,b),(a,m)]
    return ('ok',iv[0],iv[1],cnt,*w)
if __name__=="__main__":
    Y0,Y1=1.0225,1.7283
    assert lnb(Y0).exp()<arb("1.9") and lnb(Y1).exp()>10
    if len(sys.argv)>1:
        import time,traceback
        for w in (1e-8,1e-4,3e-4,1e-3):
            for a in (1.0225,1.2,1.3372,1.6,1.727):
                t=time.time()
                try: print(w,a,check(a,a+w),round(time.time()-t,2),flush=True)
                except Fail as e: print(w,a,'fail',[q.lineno for q in traceback.extract_tb(e.__traceback__)],round(time.time()-t,2),flush=True)
        sys.exit()
    K=1600; g=[Y0+(Y1-Y0)*i/K for i in range(K+1)]
    with Pool() as p: res=p.map(work,list(zip(g[:-1],g[1:])),chunksize=4)
    bad=[r for r in res if r[0]!='ok']; print('failed:',bad[:5],len(bad)); assert not bad
    print('subintervals',sum(r[3] for r in res),' max F in (E),(L)',max(r[4] for r in res),' max theta term',max(r[5] for r in res))
    print('PROVED: kappa^2 <= 0.75 for the corrected iteration, all b in [1.9,10]')
