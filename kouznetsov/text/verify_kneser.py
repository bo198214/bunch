#!/usr/bin/env python3
"""Interval arithmetic (Arb): the function F of common.Curve is Kneser's
superfunction up to a real shift and a small error.

Checked is what the proof of the comparison theorem uses, on the boundary of
the rectangles |Re z-x|<=1/2, 0<=Im z<=T for all x in [0,0.07].
Notation as in the article.  Runs about a minute on 4 cores."""
import math, sys
from multiprocessing import Pool
from flint import acb, acb_series, arb, ctx
from common import Curve, fixed_point, hi, lo, sup

ctx.prec = 160
XC, XR = arb("0.035"), arb("0.035")
DT = 0.05                       # length of a cell
YSTAR, Y1, T = 14, 22, 320      # in cells: 0.7, 1.1, 16
KT = 26
RHO2 = arb("0.3")
P0 = fixed_point(); d = P0.imag; LOGL = P0          # log(lambda)=lambda=p for base e


def cells(job):
    """Taylor data on a disk around each centre z: F on the disk, sup|D| on the
    disk for D(z)=F(z+1)-exp(F(z)) if wanted, and F(z+1) on the disk."""
    global CUR
    zs, rad, both = job
    ctx.prec = 160
    if "CUR" not in globals(): CUR = Curve()
    cur = CUR; res = []
    for (zr, zi) in zs:
        z = acb(XC + arb(zr), arb(zi)); r = arb(rad)
        def enc(z):
            cur.W = arb(0); a = cur.taylor([z], KT)[0]
            # all denominators are >= dist; k-th coefficient <= W dist^(1-k), and
            # W (sum of |weight|/|den|^2) is computed for this z
            dist = 1 - abs(z.real)
            f = lambda q: sum((abs(a[k]) * q**k for k in range(1, KT)), arb(0)) \
                + cur.W * dist * (q / dist)**KT / (1 - q / dist)
            return a, f(r), f(RHO2)
        a, oa, Oa = enc(z)
        F = a[0] + bl(oa); out = [F]
        if both:
            b, ob, Ob = enc(z + 1)
            ctx.cap = KT
            e = acb_series(a, KT).exp()
            D = sum((abs(b[k] - e[k]) * r**k for k in range(KT)), arb(0))
            B = abs(b[0]) + Ob + (a[0].real + Oa).exp()
            D += B * (r / RHO2)**KT / (1 - r / RHO2)
            out += [b[0] + bl(ob), D]
        res.append([(pack(x)) for x in out])
    return res


def bl(r): r = arb(hi(r)); return acb(arb(0, r), arb(0, r))
def pack(x):
    if isinstance(x, acb): return [t.str(45, more=True) for t in (x.real, x.imag)]
    return x.str(45, more=True)
def unpack(x): return acb(arb(x[0]), arb(x[1])) if isinstance(x, list) else arb(x)


def need(c, msg):
    if not c: raise SystemExit("FAILED: " + msg)


def univ(t):
    """bound for |log(f(h)/h)|, f univalent on |h|<1, f'(0)=1, |h|<=t (Grunsky)"""
    t = arb(hi(t))
    return ((1 + t) / (1 - t)).log() - (1 - t * t).log()


def argbound(t):
    t = arb(hi(t)); return ((1 + t) / (1 - t)).log()


def logchi(w, argh):
    """log chi(w); argh: enclosure of the continuous argument of w-p."""
    # u = m + (disk of radius r); disks avoid the wrapping of rectangular balls
    m = acb(w.mid()); r = abs(w - m); r = arb(hi(r)); n = 0
    while not hi((abs(m - P0) + r) / d) < 1e-3:
        need(hi(r / abs(m)) < 1, "logarithm iteration")
        r = arb(hi(-(1 - r / abs(m)).log())); m = m.log(); r += arb(hi(abs(m - acb(m.mid())))); m = acb(m.mid())
        n += 1; need(n < 80, "logarithm iteration")
    h = m - P0; need(hi(r / abs(h)) < 1, "w=p")
    q = (-h).log() + acb(0, arb.pi()) if hi(h.real) < 0 else h.log()
    need(q.is_finite(), "argument")
    v = q + bl(-(1 - r / abs(h)).log()) + bl(univ((abs(h) + r) / d)) + n * LOGL
    # the branch: |arg chi(w)-arg(w-p)| <= log((1+t)/(1-t))
    b = argbound(abs(w - P0) / d); tw = 2 * arb.pi()
    dif = (argh - v.imag) / tw; k = round(float(dif.mid()))
    slack = hi(abs(dif - k)) + hi(b / tw)
    need(slack < 1, "branch")                      # then k is the only candidate
    return v + acb(0, k * tw)


def arg_near(h, ref):
    """argument of the ball h (not containing 0), branch near the number ref"""
    tw = 2 * arb.pi(); rot = acb(0, -arb(ref)).exp(); g = h * rot
    need(lo(g.real) > 0, "argument step")
    return g.log().imag + arb(ref)


def phi_real(w0):
    """bound for Phi'(w0), w0 real: typically real functions"""
    r = ((w0.exp() - w0) / d)
    if not hi(r) < 1: r = (w0 - w0.log()) / d
    if not (hi(r) < 1 and lo(r) > 0): return None
    return (1 + r)**2 / (r * d)


def dphi_strip(w):
    best = None
    for k in range(-5, 19):
        w0 = arb(k) / 10; b = phi_real(w0)
        if b is None: continue
        r = abs(w - w0) / d
        if not hi(r) < 1: continue
        r = arb(hi(r)); v = b * (1 + r) / (1 - r)**3
        if best is None or hi(v) < hi(best): best = v
    need(best is not None, "strip bound"); return best


if __name__ == "__main__":
    Curve()
    r_side = (XR**2 + arb(DT / 2)**2).sqrt()
    side = [(-0.5, (j + .5) * DT) for j in range(T)]
    HX = [(-0.55 + (i + .5) * DT - 0.0, 0) for i in range(22)]      # Re z-XC from -0.55 to 0.55
    rows = {k: [(x, k * DT) for x, _ in HX] for k in (YSTAR, Y1, T)}
    jobs = [(side[i::16], hi(r_side), True) for i in range(16)] + [(rows[k], DT / 2 * 1.0001, False) for k in rows]
    with Pool(4) as pool: R = pool.map(cells, jobs, chunksize=1)
    S = [None] * T
    for i in range(16):
        for j, x in zip(range(i, T, 16), R[i]): S[j] = [unpack(t) for t in x]
    row = {k: [unpack(x[0]) for x in R[16 + i]] for i, k in enumerate(rows)}
    left = [x[0] for x in S]; right = [x[1] for x in S]; D = [x[2] for x in S]
    need(all(z is not None for z in left), "cells")

    # (a) lower rectangle: |Im F|<d on its boundary; the rows YSTAR, Y1 in Sigma
    for z in left[:Y1] + right[:Y1] + row[Y1] + row[YSTAR]: need(hi(abs(z.imag)) < lo(d), "strip")
    for z in row[Y1] + row[YSTAR]: need(lo(z.imag) > 0, "Sigma")
    # (b) upper rectangle: Im F>0 on the boundary
    for z in left[Y1:] + right[Y1:] + row[T]: need(lo(z.imag) > 0, "upper half plane")
    # (c) the row YSTAR gives a disk of radius rho0 in W
    def track(zs, ref=None):
        """continuous arguments of F-p along a chain of overlapping cells"""
        out = []
        for z in zs:
            h = z - P0
            if ref is None: ref = float((h * acb(0, 1)).log().imag.mid()) - math.pi / 2   # in (-pi,0)
            a = arg_near(h, ref); out.append(a); ref = float(a.mid())
        return out
    a0 = track(row[YSTAR])
    for a in a0: need(lo(a) > -math.pi and hi(a) < 0, "argument in Sigma")
    need(all(hi(abs(z - P0)) > 0 and hi(abs(z - P0) / d) < 0.9 for z in row[YSTAR]), "closing segment")
    im = sup((logchi(z, a) / LOGL).imag for z, a in zip(row[YSTAR], a0))
    im = im + arb("1e-6")                          # for the closing segment, see the article
    print("Im alpha_p on the row Im z=0.7: <=", im.str(6), flush=True)       # rho0>=exp(-2 pi im)
    # (d) boundary of the upper rectangle: winding number of F-p is 0, |Y|<rho0
    a1 = track(row[Y1])
    for a in a1: need(lo(a) > -math.pi and hi(a) < 0, "argument in Sigma")
    aL = track(left[Y1:], float(a1[0].mid())); aR = track(right[Y1:], float(a1[-1].mid()))
    aT = track(row[T], float(aL[-1].mid()))
    # corners: consecutive cells overlap, so arguments agree up to multiples of 2 pi
    need(hi(abs(aT[-1] - aR[-1])) < 3, "winding number")
    for z, a in list(zip(left[Y1:], aL)) + list(zip(right[Y1:], aR)) + list(zip(row[T], aT)) + list(zip(row[Y1], a1)):
        al = (logchi(z, a) / LOGL).imag
        need(lo(al - im) > 0, "|Y|<rho0")
    rq = sup((-2 * arb.pi() * ((logchi(z, a) / LOGL).imag - im)).exp()
             for z, a in list(zip(left[Y1:], aL)) + list(zip(right[Y1:], aR)))
    print("|Y|/rho0 on the sides <=", rq.str(4), flush=True)
    # (e) eta on the sides
    eta = []
    for j in range(T):
        w = right[j] + bl(D[j])
        if j < Y1:
            need(hi(abs(w.imag)) < lo(d), "segment"); b = dphi_strip(w)
        else:
            h = abs(w - P0); t = h / d
            need(lo(h) > 0 and hi(t) < 1 and hi(rq) < 1 and lo(w.imag) > 0, "Koebe")
            t, h, g = arb(hi(t)), arb(lo(h)), arb(hi(rq))
            b = (1 + t) / (1 - t) / (h * abs(LOGL)) * (1 + g) / (1 - g)
        eta.append(b * D[j])
    print("sup|D|:", sup(D).str(3), " eta: t<1.1:", sup(eta[:Y1]).str(3), " all:", sup(eta).str(3), flush=True)
    # (f) oscillation of P on the top side
    vals = []
    for i, (z, a) in enumerate(zip(row[T], aT)):
        l = logchi(z, a) / LOGL - acb(XC + arb(HX[i][0]), T * DT); vals.append(l + bl(DT / 2 * 1.001))
    osc = sup(abs(v - vals[0]) for v in vals) + arb("1e-6")      # |u(Y)-u(0)| is far below 1e-6
    print("oscillation on the top side <=", osc.str(4))
    # (g) bound for |P'| on Im z in cell j, and for |P(x+iy)-P(XC)|
    pi = arb.pi(); tot = None
    for j in range(int(T * 0.8)):
        s = arb(0)
        for k in range(T):
            for g in (max(0, abs(k - j) - 1), k + j):         # cells of t and of -t
                s += eta[k] * DT / (pi * g * DT).cosh()**2
        top = 2 * osc / (pi * (T - j - 1) * DT).sinh()**2
        dP = pi / 2 * (s + top)
        if tot is None: tot = dP * XR                          # along the real axis
        tot += dP * DT
        if (j + 1) * DT in (1, 2, 3, 4, 5, 6, 8, 10, 12): print(f"|Im z|<={(j+1)*DT:g}: |Phi(F(z))-z-C0| <= {hi(tot):.2e}")
    need(tot.is_finite(), "undefined value")
    print("VERIFIED")
