from mpmath import mp,mpc,mpf,exp,log,nint,ceil,floor
import math
mp.prec=160
T=2**30;N=26
PX,PY,PN,PU=341591103,1435845901,1475856900,1475920000
LX,LY=-4106082573390,-877795199815
p=mpc('0.318131505204764','1.337235701430689')
for _ in range(9): p=p-(p-exp(p))/(1-exp(p))
c,d=p.real,p.imag; r=d*4/5
R=lambda x:int(nint(x*T))
isq=lambda n:math.isqrt(n)+1
def orb(z,n=N):
    o=[z]
    for _ in range(n): o.append(log(o[-1]))
    return o
def AA(z):
    o=orb(z,120);L=log(z-p)
    for a,b in zip(o,o[1:]):
        if abs(a-p)>mpf(10)**-18: L+=log(p*(b-p)/(a-p))
    return L
def ent(x,y,rho): return (x,y,rho,isq((x-PX)**2+(y-PY)**2)+rho+64)
def ab(e):
    dx,dy=e[0]-PX,e[1]-PY
    return int(nint(mpf(LX*dx-LY*dy)/T)),int(nint(mpf(LX*dy+LY*dx)/T))
def cr(e): return 7854*e[3]*T//(10000*(PN-e[3]))+1
def br(e,S,ly,eps): return S-ly+eps<=6*T and e[1]+e[2]+64<PY and (S+ly+eps<=3*T or (PX+e[2]+64<e[0] and 10*(S+ly+eps)<=47*T))
def down(o,rho):  # radius of log image
    m=math.isqrt(o[0]**2+o[1]**2);dl=rho+16
    return dl*T//(m-16-dl-3)+2
def ev(x,y,rho):
    z=mpc(x,y)/T; o=orb(z); pts=[(x,y)]+[(R(w.real),R(w.imag)) for w in o[1:]]
    es=[];rh=rho
    for k in range(N+1):
        es.append(ent(*pts[k],rh))
        if k<N: rh=down(pts[k],rh)
    L=AA(z);a,b=ab(es[-1]); lx,ly=R(L.real),R(L.imag)
    # l must be log of the approximation, not AA itself
    q=log(mpc(a,b)/T); kk=nint((L.imag-q.imag)/(2*mp.pi)); q=q+2j*mp.pi*kk; lx,ly=R(q.real),R(q.imag)
    dl=257818+3950*es[-1][2]; eps=dl*T//(math.isqrt(a*a+b*b)-16-dl-3)+2
    S=sum(cr(e) for e in es[:-1]); assert br(es[0],S,ly,eps),('br',x/T,y/T,S/T,ly/T); assert 1000*es[-1][3]<=T
    assert all(3*e[3]<2*PN for e in es)
    return es,lx,ly,a,b,eps
def inv(z,lx,ly,epsA):
    eps=epsA+858994; o=orb(z)
    # last centre: p + e^l/p^26
    pts=[(R(w.real),R(w.imag)) for w in o]
    a,b=ab(ent(*pts[-1],1)); q=log(mpc(a,b)/T)
    kk=nint((mpf(ly)/T-q.imag)/(2*mp.pi)); q+=2j*mp.pi*kk; lx2,ly2=R(q.real),R(q.imag)
    m=isq(a*a+b*b); assert 100*(a*a+b*b)<=(13*T)**2
    rh=((m+20)*eps//(T-eps)+257818)//3900+2
    rs=[rh]
    for k in range(N-1,-1,-1):
        rp=rs[0]; m=isq(pts[k][0]**2+pts[k][1]**2); rs.insert(0,(m+20)*rp//(T-rp)+19)
    es=[ent(*pts[k],rs[k]) for k in range(N+1)]
    S=sum(cr(e) for e in es[:-1]); assert br(es[0],S,ly2,eps),('brinv',S/T,ly2/T); assert 1000*es[-1][3]<=T
    assert all(3*e[3]<2*PN for e in es)
    return es,lx2,ly2,a,b
def uR(t): return (1+1j*t)/(1-1j*t)
def uL(t): return -((1-1j*t)/(1+1j*t))
E2=lambda e:"⟨%d,%d,%d,%d⟩"%e
Ls=lambda l:"["+",".join(E2(e) for e in l)+"]"
if __name__=="__main__":
    out=[]
    # w0
    g=lambda t:abs(exp(c+mpf(56)/100*d*uL(mpf(t)))-c)-mpf(56)/100*d
    lo,hi=mpf('0.6'),mpf('0.615'); s=g(lo)>0; assert (g(hi)>0)!=s
    for _ in range(90):
        m=(lo+hi)/2
        if (g(m)>0)==s: lo=m
        else: hi=m
    K=2**16;k1=int(floor(lo*K)); print('tau',float(lo),k1,'g',float(g(mpf(k1)/K)),float(g(mpf(k1+1)/K)))
    P=lambda t:c+mpf(56)/100*d*uL(t)
    w0=P(lo);q1,q2=P(mpf(k1)/K),P(mpf(k1+1)/K)
    ex=[]
    for q in(q1,q2):
        x,y=R(q.real),R(q.imag);e=exp(mpc(x,y)/T);ex.append((x,y,R(e.real),R(e.imag)))
    x,y=ex[0][0],ex[0][1]
    W=ev(x,y,int(ceil(mpf(56)/100*d*2/K*T))+400)
    e0tot=W[5]+2*W[0][-1][3]; print('w0 eps',e0tot/T, 'l0',W[1]/T,W[2]/T)
    out.append("def w0k : ℤ := %d"%k1)
    out.append("def w0q1 : ℤ × ℤ × ℤ × ℤ := (%d,%d,%d,%d)\ndef w0q2 : ℤ × ℤ × ℤ × ℤ := (%d,%d,%d,%d)"%(ex[0]+ex[1]))
    out.append("def w0e : Ent := %s\ndef w0l : List Ent := %s"%(E2(W[0][0]),Ls(W[0][1:])))
    out.append("def l0x : ℤ := %d\ndef l0y : ℤ := %d\ndef w0a : ℤ := %d\ndef w0b : ℤ := %d\ndef w0ε : ℤ := %d\ndef ε0 : ℤ := %d"%(W[1],W[2],W[3],W[4],W[5],e0tot))
    # arcs
    n=80;Rin=56*PY//100-200;rho0=int(ceil(r/n*T))+200
    print('rho0',rho0)
    for side,u in(('R',uR),('L',uL)):
        pcs=[];kinds=[]
        for j in range(n):
            z=c+r*u(mpf(2*j+1)/(2*n));x,y=R(z.real),R(z.imag)
            if side=='R':
                rp=down((x,y),rho0);w=log(z);X,Y=R(w.real),R(w.imag)
                if rp<Rin and (X-PX)**2+Y**2<=(Rin-rp)**2: pcs.append("⟨0,⟨%d,%d,%d,0⟩,[⟨%d,%d,%d,0⟩],0,0,0,0,0⟩"%(x,y,rho0,X,Y,rp));kinds.append('L');continue
            else:
                w=exp(mpc(x,y)/T);X,Y=R(w.real),R(w.imag);m=isq(X*X+Y*Y);rp=(m+20)*rho0//(T-rho0)+19
                if rp<Rin and (X-PX)**2+Y**2<=(Rin-rp)**2: pcs.append("⟨1,⟨%d,%d,%d,0⟩,[⟨%d,%d,%d,0⟩],0,0,0,0,0⟩"%(x,y,rho0,X,Y,rp));kinds.append('E');continue
            es,lx,ly,a,b,eps=ev(x,y,rho0);tot=eps+2*es[-1][3]
            cxx,cyy=lx-W[1],ly-W[2]
            v=cyy*PX-cxx*PY-64*(abs(cxx)+abs(cyy))-(tot+e0tot)*PU
            assert 100*v>=18*PU**2,(side,j,v/PU**2)
            pcs.append("⟨2,%s,%s,%d,%d,%d,%d,%d⟩"%(E2(es[0]),Ls(es[1:]),lx,ly,a,b,eps));kinds.append('M')
        print(side,''.join(kinds))
        out.append("set_option maxRecDepth 100000 in\ndef arc%s : List Pc := [\n%s]"%(side,",\n".join(pcs)))
    # curve
    L0=AA(w0);cur=[]
    from num import pts as cp
    Mc=32;hA=PU//64+e0tot+80
    f=lambda z:AA(z)
    for j in range(Mc):
        t=mpf(2*j+1)/64;A=L0+t*p;w=mpc(cp[int(round(float(t)*400))])
        for _ in range(12):
            h=mpf(10)**-15;w-=(AA(w)-A)/((AA(w+h)-AA(w-h))/(2*h))
            if abs(AA(w)-A)<mpf(10)**-13: break
        # l is chosen within 3 units of l0 + t p; then centre from it
        q=mpc(W[1],W[2])/T+t*mpc(PX,PY)/T
        slack=600000
        es,lx,ly,a,b=inv(w,R(q.real),R(q.imag),hA+slack)
        dv=max(abs(64*(lx-W[1])-(2*j+1)*PX),abs(64*(ly-W[2])-(2*j+1)*PY))/64
        assert dv*1.5<slack,('slack',dv)
        cap=(484 if 8<=j<24 else 568)*PY//1000
        e=es[0];assert (e[0]-PX)**2+e[1]**2<=(cap-e[2]-200)**2 and e[2]+200<cap,('cap',j,isq((e[0]-PX)**2+e[1]**2)/PY,e[2]/PY)
        cur.append("⟨2,%s,%s,%d,%d,%d,%d,%d⟩"%(E2(es[0]),Ls(es[1:]),lx,ly,a,b,hA+slack))
    out.append("set_option maxRecDepth 100000 in\ndef curve : List Pc := [\n%s]"%",\n".join(cur))
    open('LevensteinConvergence/Data.lean','w').write("""import LevensteinConvergence.Eval

/-! # Certificates for base `e` (generated by `gen.py`; everything here is only data, checked in `GeomE.lean`) -/

namespace Levenstein
namespace Num

/-- one certificate: kind (0: `log`, 1: `exp`, 2: value of `AA`), disk, images, value, error -/
structure Pc where
  k : ℕ
  e : Ent
  l : List Ent
  lx : ℤ
  ly : ℤ
  a : ℤ
  b : ℤ
  ε : ℤ

"""+"\n\n".join(out)+"\n\nend Num\nend Levenstein\n")
