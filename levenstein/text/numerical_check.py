import numpy as np
from numpy import exp,log,pi
def fix(b):
    lb=log(b); z=0.3+1.3j if b<5 else 0.2+1j
    # solve lambda=e.g. p=b^p ; lam=p ln b: lam e^{-lam}=ln b, lam = y/sin y e^{iy}, find y
    from math import sin,tan,exp as ex,log as lg
    f=lambda y: lg(y/sin(y))-y/tan(y)   # log|lam| - Re lam = log ln b
    lo,hi=1e-9,pi-1e-9
    for _ in range(200):
        m=(lo+hi)/2
        if f(m)<lg(lb): lo=m
        else: hi=m
    y=(lo+hi)/2; lam=y/sin(y)*exp(1j*y); return lam/lb,lam,lb
class Op:
    def __init__(s,b,R=.8,rho=.7,c=None,order=24):
        s.p,s.lam,s.lb=fix(b); s.c=s.p.real if c is None else c
        s.r=R*abs(s.p-s.c); s.rho=rho
        lam=s.lam; N=order
        # inverse schroeder sig: sig(lam w)=E(sig(w)), sig=p+u, u(lam w)=p(e^{lb u}-1); p*lb=lam
        u=np.zeros(N+1,complex);u[1]=1
        # e^{lb u}: coefficients g; n g_n = sum k lb u_k g_{n-k}
        g=np.zeros(N+1,complex);g[0]=1;g[1]=s.lb
        for n in range(2,N+1):
            rest=sum(k*s.lb*u[k]*g[n-k] for k in range(1,n))/n
            # p*(rest + lb u_n)=lam^n u_n
            u[n]=s.p*rest/(lam**n-lam); g[n]=rest+s.lb*u[n]
        s.u=u
    def E(s,z): return exp(s.lb*z)
    def Lg(s,z): return log(z)/s.lb
    def sup(s,a):  # sigma_p(a)
        a=np.asarray(a,complex); l=log(s.lam); k=np.maximum(0,np.ceil((log(abs(exp(a*l)))-log(.05))/log(abs(s.lam)))).astype(int)
        w=exp((a-k)*l); z=s.p+np.polyval(s.u[::-1],w)
        for j in range(k.max() if k.size else 0): z=np.where(j<k,s.E(z),z)
        return z
    def alp(s,z): # alpha_p with branch tracked along backward orbit, arg(z-p) in (-3pi/2,pi/2)
        z=np.asarray(z,complex); w=z.copy(); n=0; L=log(s.lam)
        A=np.angle((w-s.p)/(-1j))-pi/2
        while np.max(abs(w-s.p))>.02*min(1,abs(s.lam-1)*2):
            w2=s.Lg(w); pred=A-L.imag; a=np.angle(w2-s.p); A=a+2*pi*np.round((pred-a)/(2*pi)); w=w2; n+=1
            if n>5000: raise RuntimeError('alp')
        x=w-s.p; t=x.copy(); P=s.u[::-1]; dP=np.polyder(P)
        for _ in range(30): t=t-(np.polyval(P,t)-x)/np.polyval(dP,t)
        a=np.angle(t); A=a+2*pi*np.round((A-a)/(2*pi))
        return (log(abs(t))+1j*A)/L+n
    def geom(s,M):
        phi=(np.arange(M)+.5)*2*pi/M; up=phi<pi; z=s.c+s.r*exp(1j*phi[up])
        a=s.E(z); l=s.Lg(z); ra=abs(a-s.c)/s.r; rl=abs(l-s.c)/s.r
        kind=np.where((ra<=s.rho)&(ra<=rl),1,np.where(rl<=s.rho,-1,0))
        return phi,up,z,a,l,ra,rl,kind
    def curve(s,Q):
        # w0 on inner circle with |E w0-c|=rho r ; scan
        t=np.linspace(.02,pi-.02,20001); w=s.c+s.rho*s.r*exp(1j*t); f=abs(s.E(w)-s.c)-s.rho*s.r
        i=np.where(np.sign(f[:-1])*np.sign(f[1:])<0)[0]
        if len(i)==0: return None
        i=i[-1]; w0=w[i]; a0=s.alp(np.array([w0]))[0]
        x=(np.arange(Q)+.5)/Q; return a0,x,s.sup(a0+x)
# matrix/iteration demo with Sheldon's equations, R=.8, rho=.7 (double precision)

def solve(b,N,Q,R=.8,rho=.7,it=None):
    o=Op(b,R,rho); h=N//2; phi=(np.arange(h)+.5)*2*pi/N; x0=exp(1j*phi); z=o.c+o.r*x0
    a=o.E(z);l=o.Lg(z);ra=abs(a-o.c)/o.r;rl=abs(l-o.c)/o.r
    a0,x,w=o.curve(Q); m=np.arange(1,N+1)
    S=lambda z:2*0+ (log((z-o.p)*1j)-1j*pi/2)/log(o.lam)+(log((z-o.p.conjugate())/1j)+1j*pi/2)/log(o.lam.conjugate())
    Gm=np.zeros((h,N),complex); s=np.zeros(h,complex)
    e=ra<=rho; g=~e&(rl<=rho); t=~e&~g
    Gm[e]=((a[e,None]-o.c)/o.r)**m; s[e]=S(a[e])-1-S(z[e])
    Gm[g]=((l[g,None]-o.c)/o.r)**m; s[g]=S(l[g])+1-S(z[g])
    k=np.arange(Q); F=exp(-2j*pi*np.outer(k,x))/Q; az=o.alp(z[t]); Y=exp(2j*pi*(az-a0))[:,None]**k
    Gm[t]=Y@(F@(((w[:,None]-o.c)/o.r)**m)); s[t]=az+Y@(F@(S(w)-a0-x))-S(z[t])
    # coefficient map: d_m = Re (2/N) sum g conj(zeta)^m  (for m=N: automatically -mean)
    C=exp(-1j*np.outer(m,phi))*2/N
    T=(C@Gm).real; sv=(C@s).real
    q=np.linalg.solve(np.eye(N)-T,sv)
    al=lambda zz:S(zz)+np.polyval(np.r_[q[::-1],0],(zz-o.c)/o.r)
    rates=[]
    v=np.zeros(N); 
    for i in range(12): v2=T@v+sv; rates.append(np.linalg.norm(v2-q)/np.linalg.norm(v-q)); v=v2
    return o,al,np.linalg.norm(T,2),rates
x=0.498563287941115
for N,Q in ((16,4),(32,8),(64,12),(100,16),(140,20)):
    o,al,nT,ra=solve(np.e,N,Q); print(N,Q,'slog err',abs(al(x+0j)-al(1+0j)+.5),'|T_N|=%.4f'%nT,np.round(ra[:6],3))
for b in (1.6,2,5,10):
    r=[solve(b,N,Q) for N,Q in((64,12),(140,20))]; f=[R[1](0.5+0j)-R[1](1+0j) for R in r]; print(b,f[1].real,abs(f[0]-f[1]),r[1][2])
