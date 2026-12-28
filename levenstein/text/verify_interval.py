"""Rigorous (Arb) check of the geometric hypotheses for all bases b in [1.9,10], centre Re p, R=4/5, rho=7/10.
Coordinate u=ln(b)*z, E(u)=beta*e^u, beta=ln b, fixed point lam=y/sin(y)*e^{iy}; the parameter is y=Im(lam), which increases with b.
Discs (m,r): m exact acb, r exact arb upper bound.  delta=u-lam:  E: delta->lam(e^delta-1),  log: delta->log(1+delta/lam)."""
import sys, math
from multiprocessing import Pool
from flint import arb,acb,ctx
ctx.prec=80
I=acb(0,1); PI=arb.pi(); R=arb(4)/5; RHO=arb(7)/10
class Fail(Exception): pass
def need(c):
    if not c: raise Fail
def ball(a,b): return arb((a+b)/2,(b-a)/2*(1+1e-9)+1e-15)
def mid(z): return acb(z.real.mid(),z.imag.mid())
def up(x): return arb(x.upper())
def disc(z):                      # box -> disc
    m=mid(z); return m,up(abs(z-m))
def box(D): e=arb(0,D[1]); return acb(D[0].real+e,D[0].imag+e)
def norm(m,r): c=mid(m); return c,up(r+abs(m-c))
def div(D,L):  a=abs(L[0])-L[1]; q=D[0]/L[0]; return norm(q,(D[1]+abs(q)*L[1])/a)
def mul(D,L):  return norm(D[0]*L[0],abs(D[0])*L[1]+abs(L[0])*D[1]+D[1]*L[1])
def log1(V):   a=abs(1+V[0]); need(V[1]<a/2); return norm(log1p(V[0]),-(1-V[1]/a).log())
def log1p(v):
    if abs(v)<arb('0.001'):
        s=acb(0); 
        for k in range(8,0,-1): s=acb(1)/k-v*s
        e=up(abs(v)**9); return v*s+acb(arb(0,e),arb(0,e))
    return (1+v).log()
def expm1D(D):
    m,r=D
    if abs(m)<arb('0.001'):
        s=acb(1)
        for k in range(8,1,-1): s=1+m*s/k
        e=up(abs(m)**9); em=m*s+acb(arb(0,e),arb(0,e))
    else: em=m.exp()-1
    return norm(em,abs(m.exp())*(r.exp()-1))
class Par:
    def __init__(s,y0,y1):
        s.y=ball(y0,y1); y=s.y; s.lbox=acb(y*y.cos()/y.sin(),y)
        # tighter enclosure by the mean value theorem: lam'(y)=d/dy(y cot y)+i
        ym=arb((y0+y1)/2); d=y.cos()/y.sin()-y/y.sin()**2; h=arb(0,(y1-y0)/2*(1+1e-9)+1e-15)
        s.lbox=acb(ym*ym.cos()/ym.sin()+d*h,ym+h); s.lam=disc(s.lbox); s.ll=s.lbox.log()
        s.al=abs(s.lbox); s.n=int(math.ceil(math.log(2e5)/math.log(float(s.al.mid()))))
def logchi(P,d0):                 # d0 box of delta, below the fixed point; returns box of log chi, branch arg(delta) in (-pi,0)
    t=d0*I; need(t.real>0); D=disc(d0); S=t.log()-I*PI/2
    for k in range(P.n):
        V=div(D,P.lam); D=log1(V); v=box(V); need((1+v).real>0)
        m=V[0]; l=log1p(m); g=l/m; need(g.real>0); g=g.log()          # value at the centre
        need(V[1]<abs(m)/2)
        if abs(m)<arb('0.01'): der=arb(1)                             # |G'|<=1 for |v|<=1/50, G=log(log(1+v)/v)
        else: der=abs(1/((1+v)*(1+v).log())-1/v); need((box(D)/v).real>0)
        e=up(der*V[1]); S=S+g+acb(arb(0,e),arb(0,e))
    t=(abs(D[0])+D[1])/P.y; need(t<arb('1e-3')); e=up(4*t); return S+acb(arb(0,e),arb(0,e))
def curve(P,lc,t):                # box of delta(w(t)); lc box of log chi(w0)
    n=P.n; X=(lc+(t-n)*P.ll).exp(); s=4*abs(X)/P.y; need(s<arb('1e-3'))
    m,r=disc(X); D=norm(m,r+3*s*abs(X))
    for _ in range(n): D=mul(expm1D(D),P.lam)
    return box(D)
def check(y0,y1,NT=160,NC=200):
    P=Par(y0,y1); y=P.y
    pt=lambda q,ph: (q*acb(ph.cos(),ph.sin())-I)*y                    # delta of c+q*y*e^{i ph}
    rl=lambda d: abs((1+d/P.lbox).log()+I*y)/(R*y)
    re=lambda d: abs(P.lbox*(d.exp()-1)+I*y)/(R*y)
    M=2000; pi=math.pi
    # arcs: (L) on [0,f1], (E) on [f2,pi]
    f1=0.0; st=pi/M
    while rl(pt(R,ball(f1,f1+st)))<RHO: f1+=st
    f2=pi+1e-9
    while re(pt(R,ball(f2-st,f2)))<RHO: f2-=st
    need(f1>.5 and f2<2.4 and f1<f2)
    # w0: the only sign change of |E(w)-c|-rho r on the upper half of |w-c|=rho r
    f=lambda a,b: re(pt(R*RHO,ball(a,b)))-RHO
    lo=0.0
    while True:
        v=f(lo,lo+st)
        if v>0: lo+=st
        else: break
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
    w0=pt(R*RHO,ball(lo,hi)); lc=logchi(P,w0)
    smax=arb(0)
    for i in range(NT):
        z=pt(R,ball(f1+(f2-f1)*i/NT,f1+(f2-f1)*(i+1)/NT)); d=(logchi(P,z)-lc)/P.ll
        e=up((-2*PI*d.imag).exp()); smax=e if e>smax else smax
    U=[]
    for i in range(NC):
        d=curve(P,lc,ball(i/NC,(i+1)/NC)); x=abs(d+I*y)/(R*y); need(x<arb('0.9')); need((d.imag+y)>0)
        U.append(float(up(x*x/(1-x*x)))*(1+1e-12))
    # midpoint means of the step function U: directly for Q<=60, by variation for Q>60
    var=sum(abs(U[i+1]-U[i]) for i in range(NC-1)); Mc=sum(U)/NC+var/(2*61)
    for Q in range(1,61):
        # midpoint (2i-1)/(2Q); on a block boundary take the bigger value
        tot=0
        for i in range(1,Q+1):
            num=(2*i-1)*NC; j=num//(2*Q); u=U[min(j,NC-1)]
            if num%(2*Q)==0 and j>0: u=max(u,U[j-1])
            tot+=u
        Mc=max(Mc,tot/Q)
    need(smax<1); k2=up(arb(Mc)*(1+1e-9)/(1-smax**2)); need(k2<RHO**2/(1-RHO**2))
    return float(k2),float(smax),Mc
def work(iv):
    todo=[iv]; cnt=0; worst=0; sm=0
    while todo:
        a,b=todo.pop()
        try:
            r=check(a,b); cnt+=1; worst=max(worst,r[0]); sm=max(sm,r[1])
        except (Fail,ZeroDivisionError):
            if b-a<2e-6: return ('FAILED',a,b)
            m=(a+b)/2; todo+=[(m,b),(a,m)]
    return ('ok',iv[0],iv[1],cnt,worst,sm)
def lnb(y): y=arb(y); return y/y.sin()*(-y*y.cos()/y.sin()).exp()
if __name__=="__main__":
    Y0,Y1=1.0225,1.7283
    print('b range covered:',lnb(Y0).exp().str(8),lnb(Y1).exp().str(8)); assert lnb(Y0).exp()<arb("1.9") and lnb(Y1).exp()>10
    if len(sys.argv)>1:
        import time
        for w in (1e-3,3e-4,1e-4):
            for a in (.943,1.0,1.3372,1.727):
                t=time.time()
                try: print(w,a,check(a,a+w),round(time.time()-t,2))
                except Fail as e:
                    import traceback; print(w,a,'fail line',traceback.extract_tb(e.__traceback__)[-2].lineno,round(time.time()-t,2))
        sys.exit()
    K=400; g=[Y0+(Y1-Y0)*i/K for i in range(K+1)]
    with Pool() as p: res=p.map(work,list(zip(g[:-1],g[1:])),chunksize=2)
    bad=[r for r in res if r[0]!='ok']; print('failed:',bad[:5],len(bad)); ok=[r for r in res if r[0]=='ok']
    print('subintervals',sum(r[3] for r in ok),' max of M/(1-s^2)',max(r[4] for r in ok),' max s',max(r[5] for r in ok)); assert not bad
    print('PROVED: kappa^2 <= 49/51 for all b in [1.9,10]')
