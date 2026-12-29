"""The rectangular variant of Fox's system, for which convergence is proved.

Fox takes N equations for the N unknown coefficients of q (see slog.py).  Here
only K equations are used for M > K unknowns, and among the solutions the one
with the smallest norm  sum_m |q_m|^2 |p|^(2m) m^(2s)  is taken.  This variant
comes from the attempt at a convergence proof and is not due to Fox.  For

    1/2 - sigma < s < 1/2 + sigma,    sigma = Re(2 pi i / log(lam)),

every base b > exp(1/e) and M >= C*K with a constant C = C(b,s,w0) the solutions
converge to Kneser's superlogarithm for K -> infinity, see
../text/jaydfox-convergence.pdf (s is called beta there).  The value of C is not
known, M = 2K is a guess that works in the examples.

The coefficients belong to the development point 0.  The equations are the Taylor
coefficients at a point w0 with |w0| < |p| and b^w0 < |p|; for b < exp(pi/2) one
can take w0 = 0 as Fox does.
"""
import argparse

import mpmath

from slog import Slog, kneser


class MinNorm(Slog):
    def __init__(self, base="e", K=20, M=None, s=0.5, w0=None, digits=None):
        self.K, self.M, self.s = K, M or 2 * K, s
        if self.M < K:
            raise ValueError("M must be at least K")
        self.w0 = w0
        super().__init__(base, K, 0, True, digits or 60 + 5 * K)

    def _system(self):
        """Matrix G = A A^T and right side, A for y_m = q_m |p|^m m^s."""
        ctx, K, M, lnb = self.ctx, self.K, self.M, self.lnb
        logl = ctx.log(self.lam)
        self.sigma = ctx.re(2j * ctx.pi / logl)
        if not abs(self.s - 0.5) < self.sigma:
            raise ValueError("s must be between 1/2 - sigma and 1/2 + sigma")
        rho, a = self.radius, self.p.real
        if self.w0 is None:                         # any point of (-|p|, Re p)
            self.w0 = ctx.mpf(0) if a > 0 else (a - rho) / 2
        w0 = self.w0 = ctx.mpf(self.w0)
        if not -rho < w0 < a:
            raise ValueError("w0 must be between -|p| and Re p")
        w1 = ctx.exp(w0 * lnb)
        scale = [1 / (rho ** m * ctx.mpf(m) ** self.s) for m in range(1, M + 1)]
        # (b^z)^m = w1^m exp(m log(b) (z-w0)), and z^m, at w0
        first = [w1 ** m for m in range(1, M + 1)]
        rows = []
        for n in range(K):
            rows.append([(t - (ctx.binomial(m, n) * w0 ** (m - n) if m >= n else 0)) * c
                         for m, (t, c) in enumerate(zip(first, scale), 1)])
            first = [t * m * lnb / (n + 1) for m, t in enumerate(first, 1)]
        k = 2 / logl
        f = [w1]
        for n in range(1, K):
            f.append(f[-1] * lnb / n)
        before = self._log_series([self.p - w0, ctx.mpc(-1)] + [ctx.mpc(0)] * K)
        after = self._log_series([self.p - w1] + [-t for t in f[1:]])
        rhs = [(n == 0) + ctx.re(k * (u - v)) for n, (u, v) in enumerate(zip(before, after))]
        self._rows, self._scale = rows, scale
        return [[ctx.fdot(x, y) for y in rows] for x in rows], rhs

    def _solve(self, gram, rhs):
        ctx = self.ctx
        mult = super()._solve(gram, rhs)
        y = [ctx.fdot(mult, col) for col in zip(*self._rows)]
        self.norm = ctx.sqrt(ctx.fdot(y, y))
        return [v / ctx.mpf(m) ** self.s for m, v in enumerate(y, 1)]   # in u = z/|p|


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("base", nargs="?", default="e")
    ap.add_argument("-K", type=int, default=40, help="largest number of equations (default 40)")
    ap.add_argument("--ratio", type=int, default=2, help="M/K (default 2)")
    ap.add_argument("-s", action="append", type=float, default=[], help="exponent in the norm, beta in the article; can be repeated")
    ap.add_argument("--w0", help="point at which the equations are taken")
    a = ap.parse_args()
    ss = a.s or [0, 0.5, 2]
    ref = kneser(a.base)
    print(f"largest distance to Kneser's slog on [0,1], base {a.base}, M = {a.ratio} K")
    K = 5
    while K <= a.K:
        out = []
        for s in ss:
            S = MinNorm(a.base, K, a.ratio * K, s, a.w0)
            out.append(f"s={s:g}: {float(S.distance(ref.slog)):.1e} (norm {float(S.norm):.6f})")
        square = f"{float(Slog(a.base, K).distance(ref.slog)):.1e}"
        print(f"K={K:3d}  " + "  ".join(out) + f"  Fox, N=K: {square}", flush=True)
        K *= 2
    print(f"sigma = {float(S.sigma):.3f}, w0 = {mpmath.nstr(S.w0, 5)}")


if __name__ == "__main__":
    main()
