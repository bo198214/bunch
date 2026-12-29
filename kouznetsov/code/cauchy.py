#!/usr/bin/env python3
"""Kouznetsov's Cauchy integral method for tetration, real bases b > exp(1/e).

D. Kouznetsov, Solution of F(z+1)=exp(F(z)) in complex z-plane,
Math. Comp. 78 (2009), 1647-1670.

The values E_n = F(i y_n) at N Gauss-Legendre nodes of [-A,A] satisfy

    E_n = sum_m W_m/(2 pi) [ b^E_m/(1+i(y_m-y_n)) + log_b(E_m)/(1-i(y_m-y_n)) ] + K_n

where K_n comes from the horizontal sides, on which F is replaced by the fixed
points.  The equation is iterated.  What happens depends on the ORDER in which
the values are renewed:

    centre     one after the other, from y=0 outwards (always with E(-y)=conj E(y))
    outside    one after the other, from |y|=A inwards
    alternate  one sweep inwards, then one outwards (= running through all nodes
               from -A to A and renewing the mirror image each time)
    parallel   all at once, damped: E <- (1-omega) E + omega * (right side)

    python3 cauchy.py e                         # tetration to base e, prints a table
    python3 cauchy.py 2 --order parallel --omega 0.5
    python3 cauchy.py e --spectrum              # convergence factors for several A
    python3 cauchy.py e --compare               # against Levenstein's algorithm (needs mpmath)

Double precision, needs numpy.
"""
import argparse
import os
import sys

import numpy as np

ORDERS = ("centre", "outside", "alternate", "parallel")


def fixed_point(b):
    """fixed point of b^z in the upper half plane with 0 < Im(p) ln b < pi"""
    if b <= np.exp(np.exp(-1)):
        raise ValueError("b > exp(1/e) is required")
    lnb = np.log(b)                 # lambda = p ln b = (y/sin y) e^{iy}, |lambda| e^{-Re lambda} = ln b
    f = lambda y: np.log(y / np.sin(y)) - y / np.tan(y) - np.log(lnb)
    lo, hi = 1e-9, np.pi - 1e-12
    for _ in range(200):
        y = (lo + hi) / 2
        lo, hi = (y, hi) if f(y) < 0 else (lo, y)
    return y / np.sin(y) * np.exp(1j * y) / lnb


class Cauchy:
    def __init__(self, b=np.e, A=24.0, N=800):
        if N % 2:
            raise ValueError("N must be even")
        self.b, self.lnb, self.A, self.N = b, np.log(b), A, N
        self.p = fixed_point(b)
        self.lam = self.p * self.lnb
        x, w = np.polynomial.legendre.leggauss(N)
        self.y, self.w = A * x, A * w / (2 * np.pi)
        D = 1j * (self.y[None] - self.y[:, None])
        self.R, self.S = self.w / (1 + D), self.w / (1 - D)
        self.K = self._sides(1j * self.y)
        # start: a rough guess with F(0)=1 and F(+-i oo)=p, conj p; the width is empirical
        t = self.lnb**.9 * self.y
        self.E = self.p.real + (1 - self.p.real) / np.cosh(t) + 1j * self.p.imag * np.tanh(t)
        self.shift = 0.0

    def _sides(self, z):
        A, f = self.A, 1j / (2 * np.pi)
        up = .5 - f * np.log((1 - 1j * A + z) / (1 + 1j * A - z))
        dn = .5 - f * np.log((1 - 1j * A - z) / (1 + 1j * A + z))
        return self.p * up + np.conj(self.p) * dn

    def rhs(self, E):
        return self.R @ np.exp(self.lnb * E) + self.S @ (np.log(E) / self.lnb) + self.K

    def residual(self):
        return abs(self.rhs(self.E) - self.E).max()

    def sweep(self, order="centre", omega=1.0):
        """one step; returns the largest change"""
        old = self.E.copy()
        if order == "parallel":
            self.E = (1 - omega) * self.E + omega * self.rhs(self.E)
            self.E = (self.E + self.E[::-1].conj()) / 2
        else:
            h, N, E = self.N // 2, self.N, self.E
            up = {"centre": range(h, N), "outside": range(N - 1, h - 1, -1),
                  "alternate": [*range(N - 1, h - 1, -1), *range(h, N)]}[order]
            G, H = np.exp(self.lnb * E), np.log(E) / self.lnb
            for n in up:
                v = self.R[n] @ G + self.S[n] @ H + self.K[n]
                g, l, m = np.exp(self.lnb * v), np.log(v) / self.lnb, N - 1 - n
                E[n], G[n], H[n] = v, g, l
                E[m], G[m], H[m] = v.conjugate(), g.conjugate(), l.conjugate()
        return abs(self.E - old).max()

    def solve(self, order="centre", omega=1.0, steps=200, tol=1e-13, verbose=False):
        hist = []
        for k in range(steps):
            hist.append(self.sweep(order, omega))
            if verbose:
                print(f"{k + 1:4d}  change {hist[-1]:.2e}")
            if not np.isfinite(hist[-1]) or hist[-1] > 1e3:
                raise ArithmeticError(f"diverged after {k + 1} steps")
            if hist[-1] < tol:
                break
        self.normalize()
        return hist

    def raw(self, z):
        """Cauchy formula, |Re z| < 1; accurate for |Re z| <= 1/2"""
        z = np.asarray(z, complex); s = z.reshape(-1, 1)
        G, H = np.exp(self.lnb * self.E), np.log(self.E) / self.lnb
        v = (self.w * (G / (1 + 1j * self.y - s) + H / (1 - 1j * self.y + s))).sum(1)
        return v.reshape(z.shape) + self._sides(z)

    def _at(self, z):
        """raw, continued by the functional equation"""
        n = int(np.floor(z.real + .5))
        v = complex(self.raw(z - n))
        for _ in range(abs(n)):
            v = np.exp(self.lnb * v) if n > 0 else np.log(v) / self.lnb
        return v

    def normalize(self):
        """real shift s with F(s)=1 for the computed function F"""
        lo = hi = 0.0
        while self._at(complex(hi)).real < 1 and hi < 5:
            hi += .25
        while self._at(complex(lo)).real > 1 and lo > -5:
            lo -= .25
        for _ in range(60):
            m = (lo + hi) / 2
            lo, hi = (m, hi) if self._at(complex(m)).real < 1 else (lo, m)
        self.shift = (lo + hi) / 2

    def tet(self, z):
        """F(z), F(0)=1, F(z+1)=b^F(z); z a number"""
        return self._at(complex(z) + self.shift)

    # ---- linearization ----
    def matrix(self, order="centre", omega=1.0):
        """derivative of one step at the present values, as a complex-linear map
        on vectors (delta_n); the vectors that occur are conjugation symmetric"""
        M = self.R * (self.lnb * np.exp(self.lnb * self.E)) + self.S / (self.E * self.lnb)
        I = np.eye(self.N)
        if order == "parallel":
            return (1 - omega) * I + omega * M
        rk = np.maximum(np.arange(self.N), self.N - 1 - np.arange(self.N))
        if order == "alternate":
            return self.matrix("centre") @ self.matrix("outside")
        L = np.where(rk[None] < rk[:, None] if order == "centre" else rk[None] > rk[:, None], M, 0)
        return np.linalg.solve(I - L, M - L)

    def factor(self, order="centre", omega=1.0):
        """spectral radius without the eigenvalue near 1 of the shift F(z) -> F(z+s)"""
        ev = np.linalg.eigvals(self.matrix(order, omega))
        i = np.argmin(abs(ev - 1))
        return abs(np.delete(ev, i)).max(), ev[i].real - 1


def spectrum(b, heights):
    base = Cauchy(b); base.solve("centre", steps=60)
    lam, wmax = base.lam, 2 * (1 - base.lam.real) / abs(1 - base.lam)**2
    print(f"b={b:.6g}  p={base.p:.6f}  lambda={lam:.6f}  |lambda|={abs(lam):.4f}")
    print(f"parallel with large A: factor -> |1-omega+omega*lambda| at least; < 1 only for omega < {wmax:.4f}")
    w = wmax / 2
    print("largest factor besides the shift (> 1: the iteration moves away):")
    print(f"{'A':>5} {'N':>5} {'parallel':>9} {'om=%.3f' % w:>9} {'centre':>9} {'outside':>9} {'alternate':>9}")
    for A in heights:
        N = 2 * int(round(5 * A)) if A > 12 else 2 * int(round(7 * A))
        c = Cauchy(b, A, N)
        inside = abs(c.y) < 20
        c.E = np.where(c.y > 0, c.p, np.conj(c.p)); c.E[inside] = base.raw(1j * c.y[inside])
        f = [c.factor(*a)[0] for a in (("parallel", 1), ("parallel", w), ("centre",), ("outside",), ("alternate",))]
        print(f"{A:5g} {N:5d} " + " ".join(f"{x:9.4f}" for x in f), flush=True)


def main():
    ap = argparse.ArgumentParser(description="Kouznetsov's Cauchy integral method")
    ap.add_argument("base"); ap.add_argument("-A", type=float, default=24); ap.add_argument("-N", type=int, default=800)
    ap.add_argument("--order", choices=ORDERS, default="centre"); ap.add_argument("--omega", type=float, default=1.0)
    ap.add_argument("--steps", type=int, default=200); ap.add_argument("-v", "--verbose", action="store_true")
    ap.add_argument("--spectrum", action="store_true"); ap.add_argument("--compare", action="store_true")
    a = ap.parse_args()
    b = np.e if a.base == "e" else float(a.base)
    if a.spectrum:
        return spectrum(b, (5, 10, 15, 20, 24, 30, 40, 60, 100))
    c = Cauchy(b, a.A, a.N)
    try:
        h = c.solve(a.order, a.omega, a.steps, verbose=a.verbose)
    except ArithmeticError as e:
        sys.exit(str(e))
    print(f"b={b:.10g} A={a.A:g} N={a.N} {a.order}: {len(h)} steps, last change {h[-1]:.1e}, residual {c.residual():.1e}, shift {c.shift:.6f}")
    ref = None
    if a.compare:
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../levenstein/code"))
        from fatou import Fatou
        ref = Fatou(a.base); ref.iterate()
    for x in np.linspace(-1, 1, 9):
        v = c.tet(x).real
        print(f"tet({x:5.2f}) = {v:.14f}" + (f"   difference {v - float(ref.ctx.re(ref.sexp(ref.ctx.mpf(float(x))))):.1e}" if ref else ""))


if __name__ == "__main__":
    np.seterr(all="ignore")
    main()
