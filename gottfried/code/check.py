"""Checks of matrixpower.py; about two minutes.

1. The same coefficients as from the full matrix, B^t = M D^t M^(-1), written
   down directly.
2. The eigenvalues are positive; for base sqrt(2) the largest are close to the
   powers of log(2).
3. B^0 and B^1 give x and the Taylor polynomial of b^x.
4. Distance to the known tetration: regular iteration for b < e^(1/e), Kneser's
   function (../../levenstein/code/fatou.py) for b > e^(1/e).
5. Helms' example, base 4 and x = 0.1i: the half iterate applied twice, and the
   distance to Kneser's iterates.
6. The working precision is sufficient.
7. Shifts of height and point.
"""
import sys

from matrixpower import MatrixPower, kneser, reference

failed = 0


def check(name, value, bound):
    global failed
    ok = value <= bound
    failed += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {float(value):.1e} (allowed {bound:.0e})", flush=True)


def full(P, t):
    """Column 1 of B^t from the eigenvectors of the whole N x N matrix."""
    ctx, N = P.ctx, P.N
    B = ctx.matrix(N, N)
    for r in range(N):
        for c in range(N):
            B[r, c] = (c * P.lnb) ** r / ctx.factorial(r)
    d, M = ctx.eig(B)
    W = M ** -1
    return [ctx.re(ctx.fsum(M[r, j] * d[j] ** t * W[j, 1] for j in range(N))) for r in range(N)]


for b in ("1.2", "e", "4"):
    P = MatrixPower(b, 16)
    for t in ("0.5", "-0.3"):
        t = P.ctx.mpf(t)
        check(f"base {b}, N = 16, t = {P.ctx.nstr(t, 2)}, whole matrix and matrixpower.py",
              max(abs(u - v) for u, v in zip(P.coefficients(t), full(P, t))), 1e-40)

P = MatrixPower(MatrixPower("2").ctx.sqrt(2), 40)
values = sorted(P.eigenvalues, reverse=True)
check("base sqrt(2), N = 40, eigenvalues 1 to 4 and powers of log(2)",
      max(abs(v - P.ctx.log(2) ** k) for k, v in enumerate(values[:4], 1)), 1e-3)

for b in ("1.01", "e", "1000"):
    P = MatrixPower(b, 30)
    ctx = P.ctx
    check(f"base {b}, zeroth power", max(abs(a - (r == 1)) for r, a in enumerate(P.coefficients(0))), 1e-40)
    check(f"base {b}, first power",
          max(abs(a - P.lnb ** r / ctx.factorial(r)) for r, a in enumerate(P.coefficients(1))), 1e-40)

for b, N, bound in (("1.1", 40, 1e-29), ("1.3", 40, 1e-13), ("1.44", 40, 1e-9), ("1.5", 40, 1e-8),
                    ("2", 40, 1e-7), ("e", 40, 1e-6), ("4", 40, 1e-5), ("10", 40, 1e-4), ("100", 40, 1e-3)):
    name, tet = reference(b)
    check(f"base {b}, N = {N}, distance to {name}", MatrixPower(b, N).distance(tet), bound)

K = kneser("4")
F = K.__self__
for N, bound in ((24, 2e-5), (32, 1e-5), (48, 3e-6)):
    P = MatrixPower("4", N)
    ctx = P.ctx
    z = ctx.mpc(0, "0.1")
    check(f"base 4, N = {N}, x = 0.1i, half iterate twice and b^x", P.defect(z), bound)
    start = F.slog(F.ctx.mpc(0, "0.1"))
    check(f"base 4, N = {N}, x = 0.1i, heights 0 to 1, distance to Kneser's iterates",
          max(abs(P.series(ctx.mpf(j) / 8, z) - ctx.convert(K(start + F.ctx.mpf(j) / 8))) for j in range(9)), bound)

for b in ("1.0001", "1.45", "e", "1000", "1000000"):
    P = MatrixPower(b, 36)
    R = MatrixPower(b, 36, digits=2 * P.ctx.dps)
    check(f"base {b}, N = 36, rounding error of the coefficients",
          max(abs(R.ctx.convert(u) - v) for u, v in zip(P.coefficients(0.5), R.coefficients(0.5))), 1e-30)

for b in ("1.4", "e"):
    P = MatrixPower(b, 30)
    ctx = P.ctx
    check(f"base {b}, tet(0), tet(1), tet(2)",
          max(abs(P.tet(0) - 1), abs(P.tet(1) - P.ctx.exp(P.lnb)),
              abs(P.tet(2) - ctx.exp(P.lnb * ctx.exp(P.lnb)))), 1e-40)
    check(f"base {b}, tet(t+1) and b^tet(t)",
          max(abs(P.tet(t + 1) - ctx.exp(P.lnb * P.tet(t))) for t in map(ctx.mpf, ("-1.7", "-0.6", "0.3"))), 1e-40)
    check(f"base {b}, iterate(1/3) applied three times to -2, b^(-2)",
          abs(P.iterate(ctx.mpf(1) / 3, P.iterate(ctx.mpf(1) / 3, P.iterate(ctx.mpf(1) / 3, -2)))
              - ctx.exp(-2 * P.lnb)), 1e-5)

print("all checks passed" if not failed else f"{failed} checks failed")
sys.exit(bool(failed))
