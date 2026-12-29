"""Gottfried Helms' matrix power method ("polynomial method") for b^x, bases b > 1.

The Carleman matrix B of f(x) = b^x at 0 has the Taylor coefficients of f(x)^c
in column c = 0, 1, 2, ...:  B[r,c] = (c*log(b))^r / r!.  Composition of functions
becomes the matrix product, so column 1 of the matrix power B^t should contain
the Taylor coefficients of the t-th iterate of b^x, also for fractional t.
The method cuts B to N rows and columns and computes B^t = M D^t M^(-1) with the
matrix M of eigenvectors and the diagonal matrix D of eigenvalues.

The method is due to Gottfried Helms.  PARI/GP code of his is in post 10 of
https://tetrationforum.org/showthread.php?tid=823 .  This file is a new
implementation, not a copy.
"""
import argparse
import os
import sys

import mpmath


class MatrixPower:
    """Iterates of b^x from the N x N Carleman matrix at 0.

    iterate(t, x) is the t-th iterate at x, tet(t) = iterate(t + 1, 0) is
    tetration, coefficients(t) and series(t, x) are the bare polynomial."""

    def __init__(self, base="e", N=40, digits=None):
        if N < 2:
            raise ValueError("N must be at least 2")
        self.ctx = ctx = mpmath.MPContext()
        self.N = N
        # For small bases the eigenvalues go down to about log(b)^N; otherwise
        # 2 N extra digits were enough (tested in check.py).
        ctx.dps = 30
        lnb = self._log_base(base)
        small = max(0, -ctx.log10(lnb))
        ctx.dps = digits or int(30 + 2 * N * (1 + small))
        self.lnb = self._log_base(base)
        self._diagonalize()

    def _log_base(self, base):
        ctx = self.ctx
        lnb = {"e": ctx.mpf(1), "eta": ctx.exp(-1)}.get(base)
        if lnb is None:
            b = ctx.mpf(base)
            if not ctx.isfinite(b) or b <= 1:
                raise ValueError("only real bases b > 1 are supported")
            lnb = ctx.log(b)
        return lnb

    def _diagonalize(self):
        """Eigenvalues and the parts of B^t that belong to them.

        Column 0 of B is (1, 0, 0, ...).  Hence B consists of the eigenvalue 1, the
        row (1, 1, ..., 1) and the block A of the rows and columns 1..N-1.  It
        suffices to diagonalize A.  Its eigenvalues are positive and distinct."""
        ctx, n = self.ctx, self.N - 1
        A = ctx.matrix(n, n)
        for c in range(1, n + 1):
            a = ctx.mpf(1)
            for r in range(1, n + 1):
                a = a * c * self.lnb / r
                A[r - 1, c - 1] = a
        values, M = ctx.eig(A, left=False, right=True)
        unit = ctx.matrix(n, 1)
        unit[0] = 1
        w = ctx.lu_solve(M, unit)                   # column 1 of M^(-1)
        tiny = ctx.mpf(10) ** -15
        if any(abs(ctx.im(v)) > tiny * abs(v) or ctx.re(v) <= 0 for v in values):
            raise ArithmeticError("rounding errors too large, increase digits")
        self.eigenvalues = d = [ctx.re(v) for v in values]
        # column 1 of A^t has the entries  sum_j part[r][j] * d[j]^t
        self.part = [[ctx.re(M[r, j] * w[j]) for j in range(n)] for r in range(n)]
        # and the entry above it in B^t is  sum_j top[j] * (d[j]^t - 1)
        self.top = [ctx.fsum(row[j] for row in self.part) / (d[j] - 1) for j in range(n)]

    # -- the polynomial --------------------------------------------------------
    def coefficients(self, t):
        """Column 1 of B^t: coefficients of x^0, ..., x^(N-1) of the t-th iterate."""
        ctx = self.ctx
        t = ctx.convert(t)
        power = [v ** t for v in self.eigenvalues]
        first = ctx.fsum(a * (p - 1) for a, p in zip(self.top, power))
        return [first] + [ctx.fdot(row, power) for row in self.part]

    def series(self, t, x=0):
        """The t-th iterate at x as the method gives it, without any shift."""
        x = self.ctx.convert(x)
        y = self.ctx.mpf(0)
        for a in reversed(self.coefficients(t)):
            y = y * x + a
        return y

    # -- iterates for all heights ------------------------------------------------
    def _steps(self, y, n):
        """b^y applied n times, for n < 0 the logarithm to base b."""
        ctx = self.ctx
        for _ in range(abs(n)):
            if n > 0:
                if ctx.re(y) * self.lnb > 10**8:
                    raise OverflowError("the result has more than 40 million digits")
                y = ctx.exp(y * self.lnb)
            elif y == 0 or (ctx.im(y) == 0 and ctx.re(y) < 0):
                raise ValueError("logarithm of a number <= 0: height too small")
            else:
                y = ctx.log(y) / self.lnb
        return y

    def iterate(self, t, x=0):
        """The t-th iterate of b^z at x, for real t.

        The polynomial is used only for a height in [0, 1) and, if x is real,
        for a point in [0, 1]; b^z and the logarithm do the rest."""
        ctx = self.ctx
        t, x = ctx.convert(t), ctx.convert(x)
        if ctx.im(t) != 0 or not ctx.isfinite(t) or not ctx.isfinite(x):
            raise ValueError("t must be real and finite, x finite")
        t, m = ctx.re(t), 0
        if ctx.im(x) == 0:
            x = ctx.re(x)
            while x < 0:
                x, m = self._steps(x, 1), m - 1
            while x > 1:
                y = self._steps(x, -1)
                if y >= x or m > 10000:
                    raise ValueError("x must be below the lower real fixed point of b^x")
                x, m = y, m + 1
        elif abs(x) > 1:
            raise ValueError("a complex x must have absolute value <= 1")
        n = int(ctx.floor(t))
        y = self.series(t - n, x) if t != n else x
        return self._steps(y, n + m)

    def tet(self, t):
        """Tetration b[4]t for real t > -2: tet(0) = 1, tet(t+1) = b^tet(t)."""
        t = self.ctx.convert(t)
        if self.ctx.im(t) != 0 or not self.ctx.re(t) > -2:
            raise ValueError("tet(t) needs a real t > -2")
        return self.iterate(t + 1, 0)

    # -- quality -----------------------------------------------------------------
    def distance(self, other, count=16):
        """Largest difference of tet(t) to other(t) for t = -1, ..., 0."""
        points = [self.ctx.mpf(j) / count - 1 for j in range(1, count)]
        return max(abs(self.tet(t) - self.ctx.convert(other(t))) for t in points)

    def defect(self, x):
        """Helms' test: apply the half iterate twice and compare with b^x."""
        x = self.ctx.convert(x)
        return abs(self.series(0.5, self.series(0.5, x)) - self.ctx.exp(x * self.lnb))


def kneser(base):
    """Kneser's tetration for b > e^(1/e), by ../../levenstein/code/fatou.py."""
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "..", "levenstein", "code"))
    from fatou import Fatou
    F = Fatou(base)
    F.iterate()
    return F.sexp


def regular(base, digits=40):
    """Tetration for 1 < b < e^(1/e) by regular iteration at the lower fixed
    point p, multiplier lam:  lim f^(-n)(p + lam^t (f^n(1) - p))."""
    ctx = mpmath.MPContext()
    ctx.dps = 3 * digits
    lnb = ctx.log(ctx.mpf(base))
    p = -ctx.re(ctx.lambertw(-lnb)) / lnb
    lam = p * lnb
    n = int(digits / -ctx.log10(lam)) + 1
    start = ctx.mpf(1)
    for _ in range(n):
        start = ctx.exp(start * lnb)

    def tet(t):
        y = p + lam ** ctx.convert(t) * (start - p)
        for _ in range(n):
            y = ctx.log(y) / lnb
        return y
    return tet


def reference(base):
    """Name and function of the known tetration to compare with."""
    if base != "e":
        if base == "eta" or abs(mpmath.mpf(base) - mpmath.exp(mpmath.exp(-1))) < 1e-4:
            raise ValueError("no comparison function for bases this close to e^(1/e)")
        if mpmath.mpf(base) < mpmath.exp(mpmath.exp(-1)):
            return "regular iteration at the lower fixed point", regular(base)
    return "Kneser's tetration", kneser(base)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("base", nargs="?", default="e", help="a number > 1, e (default), or eta for e^(1/e)")
    ap.add_argument("-N", type=int, default=40, help="size of the matrix (default 40)")
    ap.add_argument("--tet", action="append", default=[], metavar="T", help="tetration to this height")
    ap.add_argument("--iterate", action="append", default=[], nargs=2, metavar=("T", "X"),
                    help="T-th iterate of b^x at X; X can be complex, such as 0.1j")
    ap.add_argument("--eigenvalues", action="store_true", help="print the eigenvalues")
    ap.add_argument("--table", action="store_true",
                    help="distance to the known tetration for N = 10, 20, 40, ...")
    a = ap.parse_args()
    try:
        if a.table:
            name, tet = reference(a.base)
            print(f"base {a.base}, largest distance on [-1,0] to {name}")
            N = 10
            while N <= a.N:
                print(f"{N:5d} {float(MatrixPower(a.base, N).distance(tet)):10.1e}", flush=True)
                N *= 2
            return
        P = MatrixPower(a.base, a.N)
        half = MatrixPower(a.base, max(2, a.N // 2))
        ctx = P.ctx
        print(f"N = {P.N}, computed with {ctx.dps} digits")
        if a.eigenvalues:
            for v in sorted(P.eigenvalues + [ctx.mpf(1)], reverse=True):
                print("  " + ctx.nstr(v, 10))
        jobs = [(f"tet({t})", "tet", (t,)) for t in a.tet]
        jobs += [(f"iterate({t}, {x})", "iterate", (t, x)) for t, x in a.iterate]
        if not jobs and not a.eigenvalues:
            jobs = [("tet(-0.5)", "tet", ("-0.5",)), ("tet(0.5)", "tet", ("0.5",))]
        for name, method, args in jobs:
            args = [ctx.mpmathify(v) for v in args]
            y, z = getattr(P, method)(*args), getattr(half, method)(*args)
            change = abs(y - ctx.convert(z))
            digits = ctx.dps - 10 if not change else int(ctx.log10(abs(y) / change)) if y else 1
            print(f"{name} = {ctx.nstr(y, max(1, min(digits, ctx.dps - 10)) + 3)}"
                  f"   (change from N = {half.N}: {ctx.nstr(change, 2)})")
    except (ValueError, ArithmeticError) as err:
        sys.exit(f"error: {err}")


if __name__ == "__main__":
    main()
