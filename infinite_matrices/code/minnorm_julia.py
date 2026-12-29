"""The superlogarithm from the truncated Julia equation, with a solution of smallest norm.

If slog(b^z) = slog(z) + 1, then j = const/slog' satisfies Julia's equation

    j(b^z) = log(b) b^z j(z).

With j(0) = 1 this gives infinitely many linear equations for the Taylor coefficients
j_1, j_2, ... of j at 0.  W. Paulsen (2016, for b = e) takes the first N equations for
N unknowns.  Here only K equations are used for M > K unknowns, and among the solutions
the one with the smallest  sum_m |j_m|^2 |p|^(2m) m^(2s)  is taken; p is the fixed point
of b^z.  This modification is not due to Paulsen.

With lam = p*log(b) and sigma = Re(2 pi i / log(lam)) let
3/2 - sigma < s < 3/2 + sigma.  For every base b > exp(1/e) and M >= C*K with a constant
C = C(b,s,w0) the results converge to Kneser's superlogarithm for K -> infinity, see
../text/minimal-norm-julia.pdf (s is called beta there).  C is not known, M = 2K is a
guess that works in the examples.

The equations are the Taylor coefficients at a point w0 with -|p| < w0 < Re p; for
b < exp(pi/2) one can take w0 = 0.
"""
import argparse
import os
import sys

import mpmath

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "jaydfox", "code"))
from slog import Slog, kneser  # noqa: E402


class MinNormJulia:
    """K equations, M unknowns; square=True: M = K, Paulsen's method for b = e."""

    def __init__(self, base="e", K=20, M=None, s=1.5, w0=None, square=False, digits=None):
        geo = Slog(base, 2, 0, True, digits or 60 + 5 * K)      # only for p, lam, log(b)
        ctx = self.ctx = geo.ctx
        self.K, self.M = K, K if square else M or 2 * K
        if self.M < K:
            raise ValueError("M must be at least K")
        c, rho, a = geo.lnb, abs(geo.p), geo.p.real
        self.lnb, self.rho = c, rho
        self.sigma = ctx.re(2j * ctx.pi / ctx.log(geo.lam))
        s = self.s = ctx.mpf(s)
        if not abs(s - 1.5) < self.sigma:
            raise ValueError("s must be between 3/2 - sigma and 3/2 + sigma")
        if w0 is None:
            w0 = 0 if a > 0 else (a - rho) / 2
        w0 = self.w0 = ctx.mpf(w0)
        if not -rho < w0 < a:
            raise ValueError("w0 must be between -|p| and Re p")
        w1 = self.w1 = ctx.exp(c * w0)
        K, M = self.K, self.M
        df = [c * w1]                                          # f' at w0
        for n in range(1, K):
            df.append(df[-1] * c / n)
        scale = [1 / (rho ** m * ctx.mpf(m) ** s) for m in range(1, M + 1)]
        cols = []                                              # (b^z)^m - f'(z) z^m at w0
        for m in range(1, M + 1):
            t, col = w1 ** m, []
            for n in range(K):
                prod = ctx.fsum(ctx.binomial(m, i) * w0 ** (m - i) * df[n - i] for i in range(min(m, n) + 1))
                col.append((t - prod) * scale[m - 1])
                t = t * m * c / (n + 1)
            cols.append(col)
        rows = list(zip(*cols))
        rhs = ctx.matrix([d - (n == 0) for n, d in enumerate(df)])
        if M == K:
            y = list(ctx.lu_solve(ctx.matrix([list(r) for r in rows]), rhs))
        else:
            gram = ctx.matrix(K, K)
            for n in range(K):
                for k in range(n + 1):
                    gram[n, k] = gram[k, n] = ctx.fdot(rows[n], rows[k])
            mu = ctx.lu_solve(gram, rhs)
            y = [ctx.fdot(mu, col) for col in cols]
        self.norm = ctx.sqrt(ctx.fdot(y, y))
        self.coeffs = [ctx.mpf(1)] + [v * t for v, t in zip(y, scale)]
        self.period = self._integral(w0, w1)

    def j(self, z):
        return self.ctx.polyval(self.coeffs[::-1], z)

    def _integral(self, u, v):
        with self.ctx.workdps(45):
            return self.ctx.quad(lambda t: 1 / self.j(t), self.ctx.linspace(u, v, 3))

    def slog(self, z):
        """slog(z) for |z| < |p|."""
        z = self.ctx.convert(z)
        if not abs(z) < self.rho:
            raise ValueError("|z| must be less than |p|")
        return self._integral(0, z) / self.period - 1

    def distance(self, ref, n=16):
        """Largest distance of slog to ref on n points of [w0, b^w0), one period."""
        ctx = self.ctx
        pts = [self.w0 + (self.w1 - self.w0) * k / n for k in range(n)]
        return max(abs(self.slog(x) - ctx.convert(ref(x))) for x in pts)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("base", nargs="?", default="e")
    ap.add_argument("-K", type=int, default=40, help="largest number of equations (default 40)")
    ap.add_argument("--ratio", type=int, default=2, help="M/K (default 2)")
    ap.add_argument("-s", action="append", type=float, default=[], help="exponent in the norm, beta in the article; can be repeated")
    ap.add_argument("--w0", help="point at which the equations are taken")
    a = ap.parse_args()
    ref = kneser(a.base)
    print(f"largest distance to Kneser's slog on [w0,b^w0], base {a.base}, M = {a.ratio} K")
    K = 5
    while K <= a.K:
        out = []
        for s in a.s or [1.5]:
            S = MinNormJulia(a.base, K, a.ratio * K, s, a.w0)
            out.append(f"s={s:g}: {float(S.distance(ref.slog)):.1e} (norm {float(S.norm):.6f})")
        Q = MinNormJulia(a.base, K, None, (a.s or [1.5])[0], a.w0, square=True)
        print(f"K={K:3d}  " + "  ".join(out) + f"  N=M=K: {float(Q.distance(ref.slog)):.1e} (norm {float(Q.norm):.6f})", flush=True)
        K *= 2
    print(f"sigma = {float(S.sigma):.3f}, w0 = {mpmath.nstr(S.w0, 5)}")


if __name__ == "__main__":
    try:
        main()
    except ValueError as err:
        sys.exit(f"error: {err}")
