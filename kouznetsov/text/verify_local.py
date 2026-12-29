#!/usr/bin/env python3
"""Interval arithmetic (Arb) for the convergence theorem, base e.

usage: verify_local.py A N order [omega]      order: centre | parallel
       verify_local.py            runs all settings of the theorem

Numbers computed with numpy are only used as guesses; everything that is
printed as a bound is computed with balls.  Notation as in the article.
"""
import subprocess, sys, time
import numpy as np
from flint import acb, acb_mat, arb, arb_mat, ctx
from common import (Curve, cauchy_kernels, dot, fit3, fixed_point, hi, lo, nodes,
                    norm_inf, setup_np, sup)


S0R = {False: ("3e-3", "1e-3"), True: ("5e-4", "3e-4")}    # s0 and the bound for |h|


def run(A, N, order, omega=1.0):
    t0 = time.time()
    tag = f"A={A} N={N} {order}" + (f" omega={omega}" if order == "parallel" else "")
    say = lambda *a: print(f"[{tag}]", *a, flush=True)
    ctx.prec = 128
    p = fixed_point()
    y, w = nodes(A, N)
    R, S, K = cauchy_kernels(A, y, w, p)          # rows of acb
    h = N // 2
    om = arb(str(omega))

    # ---------- the iteration itself, from Kouznetsov's start (5.3) ----------
    E = [None] * N
    for n in range(N):
        if not (abs(y[n]) < 3 or abs(y[n]) > 3):
            raise SystemExit("node at |y|=3")
        E[n] = fit3(acb(0, y[n])) if abs(y[n]) < 3 else (p if y[n] > 0 else p.conjugate())
    Rm, Sm = acb_mat(R), acb_mat(S)
    def step(E):
        if order == "parallel":
            G = acb_mat(N, 1, [e.exp() for e in E]); H = acb_mat(N, 1, [e.log() for e in E])
            V = Rm * G + Sm * H
            return [(1 - om) * E[n] + om * (V[n, 0] + K[n]) for n in range(N)]
        E = list(E); G = [e.exp() for e in E]; H = [e.log() for e in E]
        for n in range(h, N):                      # y>0, from the centre outwards
            v = dot(R[n], G) + dot(S[n], H) + K[n]
            E[n], G[n], H[n] = v, v.exp(), v.log()
            m = N - 1 - n
            E[m], G[m], H[m] = v.conjugate(), G[n].conjugate(), H[n].conjugate()
        return E

    # ---------- model curve c(s) ----------
    cur = Curve()
    # parameter of the curve the run settles at (guess from a numpy run)
    s_c = arb(repr(cur.settle(A, N, order, omega)))
    KT = 14                                        # Taylor terms in s
    cur.W = arb(0); c = cur.taylor([acb(s_c, y[n]) for n in range(N)], KT)     # c[n][k], k<KT
    W = cur.W
    say("base point s =", s_c.str(8), " curve bound W =", W.str(5))

    if not hi(abs(s_c)) < 0.08: raise SystemExit("base point")
    s0 = arb(S0R[A > 12][0]); s0t = s0 * arb("1.1")       # Taylor coefficients <= W*1.1^k
    # F(s) at a node for all |s-s_c|<=s0, and derivatives, as balls
    S0 = acb(arb(0, s0), 0)
    def ser(co, x): 
        r = acb(0)
        for a in reversed(co): r = r * x + a
        return r
    rem0 = W * s0t**KT / (1 - s0t)
    cs = [ser(c[n], S0) + ball(rem0) for n in range(N)]
    rem1 = W * sum(((k + 1) * s0t**k for k in range(KT - 1, KT + 30)), arb(0)) * 2       # factor 2: rest of the sum, and 1.1^2
    dcs = [ser([(k + 1) * c[n][k + 1] for k in range(KT - 1)], S0) + ball(rem1) for n in range(N)]
    rem2 = W * sum(((k + 1) * (k + 2) * s0t**k for k in range(KT - 2, KT + 30)), arb(0)) * 2
    d2 = sup(abs(ser([(k + 1) * (k + 2) * c[n][k + 2] for k in range(KT - 2)], S0) + ball(rem2)) for n in range(N))

    # ---------- residual eta(s)=Phi(c(s))-c(s), |s|<=s0 ----------
    from flint import acb_series
    ctx.cap = KT
    G = [[0] * KT for _ in range(N)]; H = [[0] * KT for _ in range(N)]
    for n in range(N):
        f = acb_series(c[n], KT); g = f.exp(); l = f.log()
        for k in range(KT): G[n][k] = g[k]; H[n][k] = l[k]
    V = Rm * acb_mat(G) + Sm * acb_mat(H)
    eps = arb(0)
    rho = arb("0.05")                              # disk for the Taylor remainder
    osc = W * arb("1.1") * rho / (1 - arb("1.1") * rho)
    ab = [abs(c[n][0]) for n in range(N)]
    Bg = sup((c[n][0].real + osc).exp() for n in range(N))
    if not lo(min(ab, key=lo)) > hi(osc): raise SystemExit("curve too close to 0")
    Bh = sup(((ab[n] + osc).log()).max(-((ab[n] - osc).log())) + arb.pi() for n in range(N))
    rs = [sum((abs(x) for x in R[n]), arb(0)) for n in range(N)]
    ss = [sum((abs(x) for x in S[n]), arb(0)) for n in range(N)]
    q = s0 / rho
    for n in range(N):
        a = [V[n, k] - c[n][k] + (K[n] if k == 0 else 0) for k in range(KT)]
        b = sum((abs(a[k]) * s0**k for k in range(KT)), arb(0))
        b += (rs[n] * Bg + ss[n] * Bh + osc + sup(ab)) * q**KT / (1 - q)
        eps = eps.max(b)
    say("residual on the curve, eps =", eps.str(4))
    eta0 = [V[n, 0] + K[n] - c[n][0] for n in range(N)]

    # ---------- linearization at s=0 ----------
    c0 = [c[n][0] for n in range(N)]
    dg = [z.exp() for z in c0]; dh = [1 / z for z in c0]
    M = [[R[n][m] * dg[m] + S[n][m] * dh[m] for m in range(N)] for n in range(N)]
    ctx.prec = 90
    I = acb_mat(N, N, [1 if i % (N + 1) == 0 else 0 for i in range(N * N)])
    rk = [max(n, N - 1 - n) for n in range(N)]    # rank in the order centre -> outside
    if order == "parallel":
        J0 = I * (1 - om) + acb_mat(M) * om
        Z = arb(om)
    else:
        L = acb_mat([[M[n][m] if rk[m] < rk[n] else acb(0) for m in range(N)] for n in range(N)])
        U = acb_mat([[M[n][m] if rk[m] >= rk[n] else acb(0) for m in range(N)] for n in range(N)])
        IL = (I - L).solve(I)
        Z = norm_inf(IL)
        J0 = IL * U
    v = [c[n][1] for n in range(N)]
    Jn = np.array([[complex(J0[n, m]) for m in range(N)] for n in range(N)])
    ev, X = np.linalg.eig(Jn.T); i = int(np.argmin(abs(ev - 1))); l = X[:, i]
    j1 = np.sort(abs(np.delete(ev, i)))[-1]
    l = l / (l @ np.array([complex(z) for z in v]))
    l = (l + l[::-1].conj()) / 2
    lam = [acb(float(z.real), float(z.imag)) for z in l]
    nrm = sum((lam[n] * v[n] for n in range(N)), acb(0)).real
    lam = [z / nrm for z in lam]
    l1 = sum((abs(z) for z in lam), arb(0))
    vv = sup(abs(z) for z in v)
    lrow = acb_mat([lam]); vcol = acb_mat([[z] for z in v])
    P = I - vcol * lrow
    beta = norm_inf(lrow * J0 - lrow)
    T = P * J0 * P
    say(f"second eigenvalue (numerical) {j1:.4f}; Z={Z.str(4)} |l|={l1.str(4)} beta={beta.str(3)}")

    # adapted norm
    kap = arb(str(round(min(0.97, max(0.5, 0.5 * (1 + j1) if j1 > .6 else j1 + .15)), 3)))
    Tj = P; C = norm_inf(P); m = 0
    while True:
        m += 1
        Tj = Tj * T
        r = norm_inf(Tj) / kap**m
        if hi(r) <= 1: break
        C = C.max(r)
        if m > 120: raise SystemExit("no contraction")
    say(f"|T^{m}| <= kappa^{m}, kappa={kap.str(4)}, C={C.str(4)}")

    # ---------- nonlinear estimate ----------
    absR = lambda n, m: abs(R[n][m])
    e1 = [z.real.exp() for z in cs]; a1 = [abs(z) for z in cs]
    jn = norm_inf(J0)
    mu = arb(0); qs = arb(0)
    rh = arb(S0R[A > 12][1])                      # bound for |h|, |h'|
    f1 = [e1[m] * abs(dcs[m]) for m in range(N)]; f2 = [abs(dcs[m]) / a1[m]**2 for m in range(N)]
    g1 = [e1[m] * rh.exp() for m in range(N)]; g2 = [1 / (a1[m] - rh)**2 for m in range(N)]
    for n in range(N):
        aR = [abs(x) for x in R[n]]; aS = [abs(x) for x in S[n]]
        mu = mu.max(rdot(aR, f1) + rdot(aS, f2))
        qs = qs.max(rdot(aR, g1) + rdot(aS, g2))
    rho1 = s0 * mu + qs * rh / 2
    gg = ((jn + Z * rho1) / (1 - Z * rho1)).max(arb(1)); e2 = Z * eps / (1 - Z * rho1)
    r0 = (rh - e2) / gg                            # allowed |h|
    alpha = Z * rho1 * gg; epsp = Z * eps + Z * rho1 * e2
    th = l1 * s0 * d2; thp = (1 + l1 * vv) * s0 * d2
    nP = norm_inf(P)
    # |ds| <= s1*|d| + s2 ;  n(d') <= k1 n(d) + e3
    s1 = (beta + l1 * alpha) / (1 - th); s2 = l1 * epsp / (1 - th)
    k1 = kap + C * alpha + C * thp * s1            # n >= |.|, and n(P x)<=C|x|
    e3 = C * epsp + C * thp * s2
    say(f"allowed |d| <= r0={r0.str(4)}, kappa'={k1.str(5)}, e3={e3.str(3)}, drift per step s2={s2.str(3)}")
    if not hi(k1) < 1: raise SystemExit("FAILED kappa'")
    dinf = e3 / (1 - k1)                           # limiting distance
    drift = s1 * dinf + s2

    # ---------- run until inside the region ----------
    ctx.prec = 256
    n0 = 0; ok = False
    while n0 < 200:
        E = step(E); n0 += 1
        x = [E[n] - c0[n] for n in range(N)]
        t = float(sum((lam[n] * x[n] for n in range(N)), acb(0)).real.mid())
        for _ in range(4):
            ct = [ser(c[n], acb(repr(t))) for n in range(N)]
            t += float(sum((lam[n] * (E[n] - ct[n]) for n in range(N)), acb(0)).real.mid())
        if abs(t) > float(s0) * .45: continue
        ct = [ser(c[n], acb(repr(t))) + ball(rem0) for n in range(N)]
        d = [E[n] - ct[n] for n in range(N)]
        tau = abs(sum((lam[n] * d[n] for n in range(N)), acb(0)).real)
        ds = tau / (1 - th)
        D = sup(abs(z) for z in d) + ds * sup(abs(z) for z in dcs)
        nD = C * D                                 # n(d) <= C |d| as d=Pd
        move = s1 * nD / (1 - k1)
        if hi(nD + dinf) < lo(r0) and hi(abs(arb(repr(t))) + ds + move) < lo(s0) / 2:
            ok = True; break
    if not ok: raise SystemExit("start does not reach the region")
    acc = max(float(z.rad()) for z in E)
    left = s0 - abs(arb(repr(t))) - ds - move
    say(f"after n0={n0} steps (ball radius {acc:.1e}): s-s_c={t:.3e}, |d|<={D.str(3)}, n(d)<={nD.str(3)}")
    say(f"limiting distance to the curve <= {dinf.str(3)}; drift per step <= {drift.str(3)}")
    say(f"valid for at least {int(lo(left / drift)):.3g} further steps")
    dr = sum((lam[n] * eta0[n] for n in range(N)), acb(0)).real
    say(f"l(eta(0)) = {dr.str(5)}   [{time.time()-t0:.0f}s]  VERIFIED")


def rdot(a, b):
    r = arb(0)
    for x, y in zip(a, b): r += x * y
    return r


def ball(r):
    r = r.abs_upper() if hasattr(r, "abs_upper") else r
    return acb(arb(0, r), arb(0, r))


SETTINGS = [("24", "480", "centre"), ("24", "480", "parallel", "0.5"),
            ("10", "100", "centre"), ("10", "100", "parallel")]
if __name__ == "__main__":
    if len(sys.argv) > 1:
        a = sys.argv[1:]
        run(int(a[0]), int(a[1]), a[2], float(a[3]) if len(a) > 3 else 1.0)
    else:
        from common import Curve
        Curve()                                    # fill the cache first
        ps = [subprocess.Popen([sys.executable, __file__, *s]) for s in SETTINGS]
        sys.exit(max(q.wait() for q in ps))
