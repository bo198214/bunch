"""Truncated Abel systems of f(z) = b^z for 1 < b < e^(1/e), developed at x0, and the periodic term of the article.

    python3 divergence_slog.py            table for some b, x0
Needs mpmath and python-flint."""
import sys
from flint import arb, arb_mat, arb_series, ctx
from mpmath import mp, mpf, mpc, mpmathify, log, exp, pi, gamma, polyval, findroot, nstr

mp.dps = 50
ctx.prec = 1500


def columns(b, x0, N):
    """Coefficients of (f(x + x0) - x0)^n, n = 1..N, up to x^(N-1)."""
    ctx.cap = N
    l, x0 = arb(b).log(), arb(x0)
    t, c = (l * x0).exp(), []
    for m in range(N):
        c.append(t)
        t = t * l / (m + 1)
    c[0] -= x0
    g, p, cols = arb_series(c), arb_series([1]), []
    for _ in range(N):
        p = p * g
        cols.append([p[m] for m in range(N)])
    return cols


def solution(cols, N):
    """The coefficients of x, ..., x^N; ball arithmetic, so all printed digits are correct."""
    M = arb_mat(N, N, [cols[n][m] - (1 if m == n + 1 else 0) for m in range(N) for n in range(N)])
    x = M.solve(arb_mat(N, 1, [1] + [0] * (N - 1)))
    assert all(x[i, 0].rad() < arb(10) ** -40 for i in range(N))
    return [mpf(x[i, 0].str(45, radius=False)) for i in range(N)]


class Base:
    def __init__(self, b, x0="0"):
        self.b, self.x0 = mpf(b), mpf(x0)
        x = self.b
        for _ in range(200):
            x = self.b**x
        self.p = findroot(lambda t: self.b**t - t, x)
        self.lam = self.p * log(self.b)
        self.L = log(self.lam)

    def chi(self, z):
        """Schroeder function at p, normalized by chi(z) ~ (p - z)/(p - x0)."""
        with mp.workdps(100):
            b = mpf(self.b)
            p = findroot(lambda t: b**t - t, self.p)
            lam, w, k = p * log(b), mpmathify(z), 0
            while abs(w - p) > mpf(10) ** -45:
                w, k = b**w, k + 1
            return (p - w) / (p - self.x0) / lam**k

    def regular(self, z):
        return (log(self.chi(z)) - log(self.chi(self.x0))) / self.L

    def periodic(self, z, N, K=8):
        c, c0, s = log(self.chi(z)), log(self.chi(self.x0)), 0
        for k in range(-K, K + 1):
            if k:
                q = 2j * pi * k / self.L
                s -= gamma(q) * (exp(-q * c) - exp(-q * c0)) * exp(-q * log(N))
        return s / self.L


if __name__ == "__main__":
    Ns = (27, 40, 60, 90, 120)
    for b, x0, z in (("1.05", "0", "0.5"), ("1.1", "0", "0.5"), ("1.2", "0", "0.5"), ("1.1", "-1", "-0.2"), ("1.1", "0.5", "0.8")):
        B, cols = Base(b, x0), columns(b, x0, max(Ns))
        print(f"b={b} x0={x0} z={z} lambda={nstr(B.lam, 5)}: N, alpha_N - regular, formula, N*(difference)")
        for N in Ns:
            d = polyval(solution(cols, N)[::-1] + [0], mpf(z) - B.x0) - B.regular(mpf(z))
            q = mpc(B.periodic(mpf(z), N)).real
            print(f"  {N:4d} {nstr(d, 5):>12} {nstr(q, 5):>12} {nstr(N * (d - q), 3):>8}", flush=True)
