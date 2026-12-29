#!/usr/bin/env python3
"""Tetration from Ansus' formula with the continuum sum, real bases b > exp(1/e).

If F(z+1) = b^F(z), F(0) = 1, then F(-1) = 0 and

    F(z) = G(z)/G(0),   G(z) = integral from -1 to z of log(b)^w b^S(w) dw,

where S is a continuum sum of F: S(z+1) - S(z) = F(z), S(0) = 0.  The formula is due
to Ansus (Tetration Forum).  It is solved by iteration, with the algorithm of mike3
(2010), https://tetrationforum.org/showthread.php?tid=516 :  F is replaced by a
function with the big imaginary period iT, given by N Fourier coefficients,

    F(z) = sum_n a_n exp(2 pi n z/T),

and the terms are summed by  sum_{k=0}^{z-1} exp(uk) = (exp(uz)-1)/(exp(u)-1).  The new
G is made periodic again by inserting a periodic function that is close to z near 0.
The start is F = 1.  This is a new implementation, not a copy of his program; the damping
(new F = mean of old and new F) is not in his description.

What to expect (double precision; numerical observations, there is no proof of convergence):

    b <= 4    about 8 digits with the default settings
    b = 10    about 6 digits, and only with damping
    b >= 15   no convergence was found

The program tries damping factors by itself and says which one it needed.  If none works,
or if the limit does not satisfy F(1/2) = b^F(-1/2) at all, it stops with an error.  N/T is a compromise: a small ratio resolves F badly, which matters
for large b, a big one amplifies rounding errors like exp(pi N/T).

    python3 continuum_sum.py 2 --sexp 0.5
    python3 continuum_sum.py 10 --compare        # against Levenstein's algorithm (needs mpmath)
    python3 continuum_sum.py e --table           # the same for several T

Needs numpy.
"""
import argparse
import os
import sys

import numpy as np


class ContinuumSum:
    """Tetration to base b; call sexp(x).

    T: period, ratio: N/T, omega: factor of the new F in each step (1 = no damping),
    None = choose automatically."""

    def __init__(self, base="e", T=64, ratio=None, omega=None, steps=400):
        self.b = b = np.e if base == "e" else float(base)
        if not np.isfinite(b) or b <= np.exp(np.exp(-1)):
            raise ValueError("only real bases b > exp(1/e) are supported")
        if omega is not None and not 0 < omega <= 1:
            raise ValueError("omega must be in (0, 1]")
        self.L = np.log(b)
        self.T = T
        self.ratio = ratio or (5 if b <= 5 else 7)
        H = int(round(T * self.ratio / 2))
        if H < 1:
            raise ValueError("T and N/T must be positive and not too small")
        self.n = n = np.arange(-H, H + 1)
        self.N = N = 2 * H + 1
        self.E = np.exp(2j * np.pi * np.outer(n, n) / N)     # values at i n T/N from coefficients
        s = np.sin(2 * np.pi * n / N)
        self.points = 1j * T / (2 * np.pi) * (s + s**3 / 6 + 3 * s**5 / 40)
        noise = 1e-15 * np.exp(np.pi * self.ratio)            # reachable size of the changes
        for self.omega in [omega] if omega else [1, 0.5, 0.25, 0.1]:
            if self._iterate(steps, noise):
                break
        else:
            raise ArithmeticError(f"the iteration does not converge for b = {b:g}, T = {T}, N = {N}, omega = {self.omega}")

    def _iterate(self, steps, noise):
        a = (self.n == 0).astype(complex)                     # F = 1
        with np.errstate(all="ignore"):
            for self.steps in range(1, steps + 1):
                new = self._step(a)
                self.change = np.abs(new - a).max()
                a = a + self.omega * (new - a)
                if not np.isfinite(self.change):
                    return False
                if self.change < noise / 100:
                    break
        self.a = a
        # for big b there are also false limits, which are not tetration at all
        return self.change < noise and self.defect() < 0.01

    def _step(self, a):
        n, H, E = self.n, self.N // 2, self.E
        w = 2 * np.pi * n / self.T
        w[H] = 1
        s = a / np.expm1(w)                                   # S(z) = a_0 z + sum s_n exp(..)
        s[H] = w[H] = 0
        s[H] = -s.sum()
        c = E.conj().T @ np.exp(self.L * (E @ s)) / self.N    # b^(S(z) - a_0 z)
        k = w + np.log(self.L) + self.L * a[H]
        G = (np.exp(np.outer(self.points, k)) - np.exp(-k)) @ (c / k)
        new = E.conj().T @ G / self.N
        return (new / new.sum()).real + 0j                    # F(0) = 1, F real on the real axis

    def series(self, z):
        """The Fourier series; good for |Re z| <= 1/2 and |Im z| much smaller than T."""
        return np.exp(2 * np.pi * z * self.n / self.T) @ self.a

    def sexp(self, x):
        """Tetration of a real x > -2."""
        x = float(x)
        if not -2 < x < np.inf:
            raise ValueError("sexp(x) needs a real x > -2")
        m = int(np.ceil(x - 0.5))                         # x - m in (-1/2, 1/2]
        y = self.series(x - m).real
        for _ in range(abs(m)):
            if m > 0 and y * self.L > 700:
                raise OverflowError("the result is too large for double precision")
            y = np.exp(y * self.L) if m > 0 else np.log(y) / self.L
        return y

    def defect(self):
        """|F(1/2) - b^F(-1/2)|, an indication of the error, not a bound."""
        return abs(self.series(0.5) - np.exp(self.L * self.series(-0.5)))

    def distance(self, ref, count=11):
        """Largest difference to the function ref on [-1/2, 1/2]."""
        return max(abs(self.sexp(x) - float(ref(x))) for x in np.linspace(-0.5, 0.5, count))


def kneser(base):
    """Kneser's superexponential, computed by ../../levenstein/code/fatou.py."""
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "..", "levenstein", "code"))
    from fatou import Fatou
    F = Fatou(base, digits=19)
    F.iterate()
    return lambda x: F.sexp(F.ctx.mpf(float(x))).real


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("base", nargs="?", default="e", help="a number > 1.4447, or e (default)")
    ap.add_argument("-T", type=float, default=64, help="length of the imaginary period (default 64)")
    ap.add_argument("--ratio", type=float, help="N/T (default 5 for b <= 5, otherwise 7)")
    ap.add_argument("--omega", type=float, help="damping factor, 1 = none (default: tries 1, 0.5, 0.25, 0.1)")
    ap.add_argument("--sexp", action="append", default=[], metavar="X", help="evaluate sexp here")
    ap.add_argument("--compare", action="store_true", help="distance to Kneser's function on [-1/2, 1/2]")
    ap.add_argument("--table", action="store_true", help="distance to Kneser's function for T = 16, 32, 64")
    a = ap.parse_args()
    try:
        if a.table:
            ref = kneser(a.base)
            print(f"largest distance to Kneser's sexp on [-1/2,1/2], base {a.base}")
            print(f"{'T':>4} {'N':>5} {'omega':>6} {'steps':>6} {'distance':>9} {'defect':>8}")
            for T in (16, 32, 64):
                try:
                    S = ContinuumSum(a.base, T, a.ratio, a.omega)
                except ArithmeticError:
                    print(f"{T:4d}   does not converge")
                    continue
                print(f"{T:4d} {S.N:5d} {S.omega:6g} {S.steps:6d} {S.distance(ref):9.1e} {S.defect():8.1e}")
            return
        S = ContinuumSum(a.base, a.T, a.ratio, a.omega)
        d = S.defect()
        print(f"T = {S.T:g}, N = {S.N}, {S.steps} steps, " + ("no damping needed" if S.omega == 1 else f"damped with omega = {S.omega:g}"))
        print(f"|F(1/2) - b^F(-1/2)| = {d:.1e}" + ("   WARNING: low accuracy, see the docstring" if d > 1e-6 else ""))
        digits = int(np.clip(-np.log10(d), 1, 9)) + 2
        for x in a.sexp or ["-0.5", "0.5"]:
            print(f"sexp({x}) = {S.sexp(x):.{digits}g}")
        if a.compare:
            print(f"largest distance to Kneser's sexp on [-1/2,1/2]: {S.distance(kneser(a.base)):.1e}")
    except (ValueError, ArithmeticError) as err:
        sys.exit(f"error: {err}")


if __name__ == "__main__":
    main()
