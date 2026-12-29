"""Checks of slog.py; about a minute.

1. The form with the polynomial q gives the same coefficients as Fox's system,
   in which the coefficients after the N-th are inserted and summed.
2. Coefficients of slog_e published by Fox (N = 700, base e) in 2007 at
   https://tetrationforum.org/showthread.php?tid=63 .
3. Distance to Kneser's function, computed by ../../levenstein/code/fatou.py.
4. The working precision is sufficient.
5. sexp and slog are inverse to each other, and the functional equation.
"""
import sys

from slog import Slog, kneser

FOX = ("0.9159460564995333939479691812942268437",
       "0.2493545986721730438836546471260900921",
       "-0.1104647597964313574537187937346440024")
failed = 0


def check(name, value, bound):
    global failed
    ok = value <= bound
    failed += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {float(value):.1e} (allowed {bound:.0e})", flush=True)


def log_coefficient(S, m):
    """Taylor coefficient s_m of s at 0."""
    return -2 * S.ctx.re(1 / (m * S.p ** m * S.ctx.log(S.lam)))


def coefficient(S, m):
    """Taylor coefficient of slog at 0."""
    return S.q[m] / S.radius ** m + log_coefficient(S, m)


for b in ("e", "2", "4"):
    N = 12
    S = Slog(b, N)
    ctx = S.ctx
    last = int(70 / ctx.log10(abs(S.p)))
    entry = lambda m, n: (m * S.lnb) ** n / ctx.factorial(n) - (m == n)
    A = ctx.matrix(N, N)
    B = ctx.matrix(N, 1)
    for n in range(N):
        for m in range(1, N + 1):
            A[n, m - 1] = entry(m, n)
        B[n] = (n == 0) - ctx.fsum(entry(m, n) * log_coefficient(S, m) for m in range(N + 1, last))
    X = ctx.lu_solve(A, B)
    check(f"base {b}, N = {N}, Fox's system and slog.py",
          max(abs(X[m - 1] - coefficient(S, m)) for m in range(1, N + 1)), 1e-30)

S = Slog("e", 160)
for m, v in enumerate(FOX, 1):
    check(f"base e, N = 160, coefficient {m} published by Fox", abs(coefficient(S, m) - S.ctx.mpf(v)), 1e-15)

for b, x0, bound in (("1.45", "mid", 1e-30), ("1.5", 0, 1e-29), ("2", 0, 1e-17), ("e", 0, 1e-14),
                     ("e", "mid", 1e-14), ("10", 0, 1e-10), ("100", "mid", 1e-8), ("1000", "mid", 1e-7)):
    K = kneser(b)
    S = Slog(b, 80, x0)
    ctx = S.ctx
    check(f"base {b}, x0 = {x0}, N = 80, distance to Kneser's slog", S.distance(K.slog), bound)
    xs = [ctx.mpf(j) / 7 for j in range(-13, 15)]
    check(f"base {b}, x0 = {x0}, slog(sexp(x)) - x", max(abs(S.slog(S.sexp(x)) - x) for x in xs), 1e-60)
    ys = [ctx.mpf(j) / 4 for j in range(-40, 80)]
    check(f"base {b}, x0 = {x0}, slog(b^x) - slog(x) - 1",
          max(abs(S.slog(S.b ** y) - S.slog(y) - 1) for y in ys), 10 * bound)
    if b in ("2", "e"):
        z = ctx.mpc("0.3", "0.6")
        check(f"base {b}, x0 = {x0}, slog(0.3+0.6i), distance to Kneser's",
              abs(S.slog(z) - ctx.convert(K.slog(K.ctx.convert(z)))), 1e-13)

for b, x0 in (("e", 0), ("1.45", "mid"), ("1000", 0), ("1000000", 0)):
    for N in (40, 100):
        S, R = Slog(b, N, x0), Slog(b, N, x0, digits=300)
        check(f"base {b}, N = {N}, rounding error of the coefficients",
              max(abs(r - R.ctx.convert(s)) for r, s in zip(R.q, S.q)), 1e-38)

print("all checks passed" if not failed else f"{failed} checks failed")
sys.exit(bool(failed))
