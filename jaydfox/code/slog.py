"""Jay D. Fox's accelerated linear system for the superlogarithm, bases b > exp(1/e).

slog(b^z) = slog(z) + 1, slog(1) = 0.  The Taylor coefficients of slog at a real
point x0 satisfy a linear system with infinitely many equations and unknowns.
The intuitive method (P. Walker 1991, A. Robbins 2005) cuts it to N equations and
N unknowns, that is, it replaces all later coefficients by 0.  Fox replaces them by the coefficients of

    s(z) = log(p - z)/log(lam) + its complex conjugate,

p the fixed point of b^z in the upper half plane, lam = p*log(b) the derivative
there: slog is expected to have these two logarithmic singularities.  With
slog = s + q + const the unknown is a polynomial q of degree N with

    q(b^z) - q(z) = 1 + s(z) - s(b^z)   up to order (z-x0)^(N-1).

The method is due to Jay D. Fox (jaydfox), who published it for b = e and x0 = 0:
https://tetrationforum.org/showthread.php?tid=63 .  This file is a new
implementation; the form with q, other bases and other x0 are not in his posts.
"""
import argparse
import os
import sys

import mpmath


class Slog:
    """Superlogarithm to base b from N equations; call slog(x) and sexp(x).

    accelerated=False gives the plain intuitive method (s = 0).
    x0 is the development point, "mid" stands for the real part of p."""

    def __init__(self, base="e", N=60, x0=0, accelerated=True, digits=None):
        self.ctx = ctx = mpmath.MPContext()
        self.N = N
        # Rounding errors grow with N; N extra digits were enough for b <= 10^6
        # (tested with N = 40 and 100, see check.py).
        ctx.dps = digits or 40 + N
        self.b = b = ctx.e + 0 if base == "e" else ctx.mpf(base)
        if not ctx.isfinite(b) or b <= ctx.exp(ctx.exp(-1)):
            raise ValueError("only real bases b > exp(1/e) are supported")
        if N < 1:
            raise ValueError("N must be at least 1")
        self.lnb = ctx.log(b)
        p = -ctx.lambertw(-self.lnb) / self.lnb
        self.p = ctx.mpc(p.real, abs(p.imag))
        self.lam = self.p * self.lnb
        self.accelerated = accelerated
        self.x0 = self.p.real if x0 == "mid" else ctx.mpf(x0)
        self.radius = abs(self.p - self.x0)         # distance to the singularities
        self.q = [ctx.mpf(0)] + self._solve(*self._system())
        self.const = ctx.mpf(0)
        self.const = -self.slog(1)

    # -- the linear system ---------------------------------------------------
    def _system(self):
        """Matrix and right side, in the variable u = (z - x0)/radius.

        Row n: coefficient of u^n in q(f) - q, where q = sum_{m=1..N} q_m u^m
        and f(u) = (b^(x0 + radius u) - x0)/radius."""
        ctx, N, r = self.ctx, self.N, self.radius
        # f(u) = A exp(c u) - B, coefficients of f^m by repeated multiplication
        c = r * self.lnb
        A, B = self.b ** self.x0 / r, self.x0 / r
        f = [A]
        for n in range(1, N):
            f.append(f[-1] * c / n)
        f[0] -= B
        rows = [[] for _ in range(N)]
        power = [ctx.mpf(1)] + [ctx.mpf(0)] * (N - 1)
        if B == 0:                                  # f^m = A^m exp(m c u)
            for m in range(1, N + 1):
                a = A ** m
                for n in range(N):
                    rows[n].append(a)
                    a = a * m * c / (n + 1)
        else:
            rev = f[::-1]
            for m in range(1, N + 1):
                power = [ctx.fdot(power[:n + 1], rev[N - 1 - n:]) for n in range(N)]
                for n in range(N):
                    rows[n].append(power[n])
        for n in range(1, N):
            rows[n][n - 1] -= 1
        rhs = [ctx.mpf(1)] + [ctx.mpf(0)] * (N - 1)
        if self.accelerated:
            w = (self.p - self.x0) / r
            before = self._log_series([w, ctx.mpc(-1)] + [ctx.mpc(0)] * N)
            after = self._log_series([w - f[0]] + [-a for a in f[1:]])
            k = 2 / ctx.log(self.lam)
            rhs = [v + ctx.re(k * (s - t)) for v, s, t in zip(rhs, before, after)]
        return rows, rhs

    def _log_series(self, h):
        """Coefficients 0..N-1 of log(h(u)); Im h(0) > 0, principal branch.

        On the real line p - z and p - b^z stay in the upper half plane, so this
        is the branch for which s(b^z) really is s at the point b^z."""
        ctx = self.ctx
        out = [ctx.log(h[0])]
        for n in range(1, self.N):                  # h * (log h)' = h'
            t = sum((j * out[j] * h[n - j] for j in range(1, n)), ctx.mpc(0))
            out.append((h[n] - t / n) / h[0])
        return out

    def _solve(self, a, rhs):
        """Gaussian elimination with partial pivoting."""
        ctx, N = self.ctx, self.N
        a = [row + [v] for row, v in zip(a, rhs)]
        for i in range(N):
            k = max(range(i, N), key=lambda j: abs(a[j][i]))
            a[i], a[k] = a[k], a[i]
            top = a[i][i + 1:]
            for j in range(i + 1, N):
                m = a[j][i] / a[i][i]
                a[j] = a[j][:i + 1] + [x - m * y for x, y in zip(a[j][i + 1:], top)]
        x = [ctx.mpf(0)] * N
        for i in reversed(range(N)):
            x[i] = (a[i][N] - ctx.fdot(a[i][i + 1:N], x[i + 1:])) / a[i][i]
        return x

    # -- evaluation ------------------------------------------------------------
    def series(self, z):
        """Value and derivative of the approximation at z, |z - x0| < radius."""
        ctx = self.ctx
        u = (z - self.x0) / self.radius
        y = d = ctx.mpf(0)
        for a in reversed(self.q):
            d = d * u + y
            y = y * u + a
        y, d = y + self.const, d / self.radius
        if self.accelerated:
            k, p = 1 / ctx.log(self.lam), self.p
            if ctx.im(z) == 0:
                y += 2 * ctx.re(k * ctx.log(p - z))
                d += 2 * ctx.re(k / (z - p))
            else:
                k2, p2 = ctx.conj(k), ctx.conj(p)
                # log(p-z) with the cut upwards from p, and mirrored
                i = ctx.mpc(0, 1)
                y += (k * (ctx.log((p - z) / i) + i * ctx.pi / 2)
                      + k2 * (ctx.log((p2 - z) * i) - i * ctx.pi / 2))
                d += k / (z - p) + k2 / (z - p2)
        return y, d

    def _slog(self, z):
        """slog and derivative: go along z, b^z, ... or z, log z, ... to the
        point nearest to x0, and use the series there."""
        ctx = self.ctx
        dist = lambda w: abs(w - self.x0)
        n, slope = 0, ctx.mpf(1)
        while ctx.re(z) < self.x0 + self.radius:    # forwards
            w = ctx.exp(z * self.lnb)
            if dist(w) >= dist(z):
                break
            slope *= w * self.lnb
            z, n = w, n - 1
        while n >= 0 and (ctx.im(z) != 0 or ctx.re(z) > 0):    # backwards
            w = ctx.log(z) / self.lnb
            if dist(w) >= dist(z):
                break
            slope /= z * self.lnb
            z, n = w, n + 1
        if dist(z) >= self.radius:
            raise ValueError("outside the disc of convergence, also after applying b^z or log")
        y, d = self.series(z)
        return y + n, d * slope

    def slog(self, z):
        """Superlogarithm of a real number, or of a complex one that b^z or log
        moves into the disc |z - x0| < |p - x0|."""
        z = self.ctx.convert(z)
        return self._slog(z if self.ctx.im(z) else self.ctx.re(z))[0]

    def sexp(self, x):
        """Superexponential (tetration) of a real x > -2, by Newton's method."""
        ctx = self.ctx
        x = ctx.convert(x)
        if not ctx.isfinite(x):
            raise ValueError("sexp(x) needs a finite x")
        if ctx.im(x) != 0 or not x > -2:
            raise ValueError("sexp(x) needs a real x > -2")
        n = int(ctx.ceil(x))
        t = x - n                                   # in (-1, 0], value in (0, 1]
        lo, hi, y = ctx.mpf(0), ctx.mpf(1), 1 + t
        for _ in range(4 * ctx.dps if t else 0):
            v, d = self._slog(y)
            if v < t:
                lo = y
            else:
                hi = y
            new = y - (v - t) / d if d > 0 else lo
            if not lo < new < hi:
                new = (lo + hi) / 2
            if abs(new - y) < ctx.mpf(10) ** (10 - ctx.dps):
                y = new
                break
            y = new
        for _ in range(abs(n)):
            if y * self.lnb > 10**8:
                raise OverflowError("the result has more than 40 million digits")
            y = ctx.exp(y * self.lnb) if n > 0 else ctx.log(y) / self.lnb
        return y

    # -- quality -------------------------------------------------------------
    def distance(self, other, count=16):
        """Largest difference to the function other on [0, 1), which is one
        period of slog: it goes from -1 to 0 there."""
        points = [self.ctx.mpf(j) / count for j in range(count)]
        return max(abs(self.slog(x) - self.ctx.convert(other(x))) for x in points)

    def defect(self, z):
        """Violation of slog(b^z) = slog(z) + 1 by the series; z and b^z must
        lie in the disc of convergence.  This is not the error of slog."""
        z = self.ctx.convert(z)
        w = self.ctx.exp(z * self.lnb)
        if max(abs(z - self.x0), abs(w - self.x0)) >= self.radius:
            raise ValueError("z or b^z is outside the disc of convergence")
        return abs(self.series(w)[0] - self.series(z)[0] - 1)


def kneser(base):
    """Kneser's superlogarithm, computed by ../../levenstein/code/fatou.py."""
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "..", "levenstein", "code"))
    from fatou import Fatou
    F = Fatou(base)
    F.iterate()
    return F


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("base", nargs="?", default="e", help="a number > 1.4447, or e (default)")
    ap.add_argument("-N", type=int, default=80, help="number of equations (default 80)")
    ap.add_argument("--x0", default="0", help="development point, a real number or mid = Re p (default 0)")
    ap.add_argument("--plain", action="store_true", help="intuitive method without acceleration")
    ap.add_argument("--sexp", action="append", default=[], metavar="X", help="evaluate sexp here")
    ap.add_argument("--slog", action="append", default=[], metavar="X", help="evaluate slog here")
    ap.add_argument("--table", action="store_true",
                    help="distance to Kneser's slog for N = 10, 20, 40, ..., with and without acceleration")
    a = ap.parse_args()
    try:
        if a.table:
            K = kneser(a.base)
            print(f"largest distance to Kneser's slog on [0,1], base {a.base}, x0 = {a.x0}")
            print(f"{'N':>5} {'plain':>10} {'accelerated':>12}")
            N = 10
            while N <= a.N:
                d = [float(Slog(a.base, N, a.x0, acc).distance(K.slog)) for acc in (False, True)]
                print(f"{N:5d} {d[0]:10.1e} {d[1]:12.1e}", flush=True)
                N *= 2
            return
        S = Slog(a.base, a.N, a.x0, not a.plain)
        half = Slog(a.base, max(1, a.N // 2), a.x0, not a.plain)
        change = S.distance(half.slog)
        digits = max(1, min(S.ctx.dps, int(-S.ctx.log10(change))) if change else S.ctx.dps)
        ctx = S.ctx
        print(f"fixed point p = {ctx.nstr(S.p, 8)}, x0 = {ctx.nstr(S.x0, 8)}, N = {a.N}")
        print(f"slog changes by {ctx.nstr(change, 2)} from N = {half.N} to N = {a.N}")
        for x in a.sexp or ([] if a.slog else ["-0.5", "0.5"]):
            print(f"sexp({x}) = {ctx.nstr(S.sexp(x), digits + 3)}")
        for x in a.slog:
            print(f"slog({x}) = {ctx.nstr(S.slog(x), digits + 3)}")
    except (ValueError, ArithmeticError) as err:
        sys.exit(f"error: {err}")


if __name__ == "__main__":
    main()
