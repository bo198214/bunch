"""The superlogarithm from the truncated Julia equation, bases b > exp(1/e).

If slog(b^z) = slog(z) + 1, then j = const/slog' satisfies Julia's equation

    j(b^z) = log(b) b^z j(z).

With j(x0) = 1 this gives infinitely many linear equations for the Taylor
coefficients of j at the development point x0.  The method takes the first N
equations and sets all coefficients after the N-th to 0.  Then

    slog(z) = 1/c * integral from 1 to z of dt/j(t),
    c       = integral from w to b^w of dt/j(t)      (the same for every w).

The method is due to William Paulsen, Finding the natural solution to
f(f(x)) = exp(x), Korean J. Math. 24 (2016), 81-106, pp. 86-87, for b = e, x0 = 0
and w = 0.  This is a new implementation; other bases and other x0 are not in his
article.  For b = e Enes Unal proved that the results converge to Kneser's
function (doi 10.5281/zenodo.25332789).  For other bases there is no proof.
Numerically they converge fast, and to Kneser's function; see --table.

minnorm_julia.py contains a modification for which convergence is proved.
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "jaydfox", "code"))
from slog import Slog, kneser  # noqa: E402


class Julia(Slog):
    """Superlogarithm to base b from N equations; call slog(z) and sexp(x).

    x0 is the development point, "mid" stands for the real part of the fixed
    point p.  Slog provides the linear algebra and the continuation from the
    disc |z - x0| < |p - x0| to other z."""

    DIGITS = 50                                     # precision of the integrals

    def __init__(self, base="e", N=40, x0=0, digits=None):
        self.period = None
        self.rules = {}
        super().__init__(base, N, x0, False, digits)

    def _system(self):
        """Matrix and right side, in the variable u = (z - x0)/radius.

        Row n: coefficient of u^n in j(f) - f' j, where j = 1 + sum_{m=1..N} j_m u^m
        and f(u) = (b^(x0 + radius u) - x0)/radius."""
        ctx, N = self.ctx, self.N
        rows, _ = super()._system()                 # q(f) - q for the Abel equation
        c = self.radius * self.lnb
        df = [self.b ** self.x0 * self.lnb]         # f'
        for n in range(1, N):
            df.append(df[-1] * c / n)
        for n in range(N):
            for m in range(1, n + 1):
                rows[n][m - 1] -= df[n - m] - (n == m)
        return rows, [d - (n == 0) for n, d in enumerate(df)]

    def j(self, z):
        """The polynomial j, for z in the disc."""
        u = (z - self.x0) / self.radius
        y = self.ctx.mpf(0)
        for a in reversed(self.q[1:]):
            y = (y + a) * u
        return y + 1

    def _gauss(self, n):
        """Nodes and weights of the Gauss-Legendre rule on [0, 1]."""
        if n not in self.rules:
            ctx, rule = self.ctx, []
            for k in range(n):
                x = ctx.cos(ctx.pi * (4 * k + 3) / (4 * n + 2))
                for _ in range(100):
                    p, q = ctx.mpf(1), x
                    for i in range(2, n + 1):
                        p, q = q, ((2 * i - 1) * x * q - (i - 1) * p) / i
                    d = n * (x * q - p) / (x * x - 1)
                    x -= q / d
                    if abs(q / d) < ctx.mpf(10) ** (-self.DIGITS // 2 - 5):
                        break
                rule.append(((1 + x) / 2, 1 / ((1 - x * x) * d * d)))
            self.rules[n] = rule
        return self.rules[n]

    def _integral(self, z):
        """Integral of 1/j from x0 to z.  The number of nodes is chosen for a
        function whose nearest singularities are p and its conjugate."""
        ctx, h = self.ctx, z - self.x0
        if h == 0:
            return ctx.mpf(0)
        a = min(abs(p - z) for p in (self.p, ctx.conj(self.p))) + self.radius
        a = max(a / abs(h), ctx.mpf("1.01"))
        n = int(self.DIGITS * ctx.ln10 / (2 * ctx.acosh(a))) + 2
        n = 10 * (n // 10 + 1)
        return h * ctx.fsum(w / self.j(self.x0 + t * h) for t, w in self._gauss(n))

    def series(self, z):
        """slog up to transport, and its derivative at z, |z - x0| < radius."""
        ctx = self.ctx
        if self.period is None:                     # w and b^w equally far from x0
            lo, hi = self.x0 - self.radius, self.x0
            for _ in range(ctx.prec):
                w = (lo + hi) / 2
                if w + ctx.exp(w * self.lnb) < 2 * self.x0:
                    lo = w
                else:
                    hi = w
            self.period = self._integral(ctx.exp(w * self.lnb)) - self._integral(w)
        return self._integral(z) / self.period + self.const, 1 / (self.j(z) * self.period)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("base", nargs="?", default="e", help="a number > 1.4447, or e (default)")
    ap.add_argument("-N", type=int, default=40, help="number of equations (default 40)")
    ap.add_argument("--x0", default="0", help="development point, a real number or mid = Re p (default 0)")
    ap.add_argument("--sexp", action="append", default=[], metavar="X", help="evaluate sexp here")
    ap.add_argument("--slog", action="append", default=[], metavar="X", help="evaluate slog here")
    ap.add_argument("--table", action="store_true",
                    help="distance to Kneser's slog for N = 10, 20, 40, ..., also for the Abel equation")
    a = ap.parse_args()
    try:
        if a.table:
            K = kneser(a.base)
            print(f"largest distance to Kneser's slog on [0,1], base {a.base}, x0 = {a.x0}")
            print(f"{'N':>5} {'Julia':>10} {'Abel':>10} {'Abel, accelerated':>18}")
            N = 10
            while N <= a.N:
                S = (Julia(a.base, N, a.x0), Slog(a.base, N, a.x0, False), Slog(a.base, N, a.x0))
                d = [float(s.distance(K.slog)) for s in S]
                print(f"{N:5d} {d[0]:10.1e} {d[1]:10.1e} {d[2]:18.1e}", flush=True)
                N *= 2
            return
        S, half = Julia(a.base, a.N, a.x0), Julia(a.base, max(1, a.N // 2), a.x0)
        ctx = S.ctx
        change = S.distance(half.slog)
        digits = max(1, min(S.DIGITS, int(-ctx.log10(change)))) if change else S.DIGITS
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
