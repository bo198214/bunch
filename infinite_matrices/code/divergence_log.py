"""Truncated Abel systems of f(x) = b x: exact checks of the formulas of the article and a table of amplitudes.

    python3 divergence_log.py

Needs mpmath. All checks raise an AssertionError if they fail."""
from fractions import Fraction as F
from math import comb
from mpmath import mp, mpf, mpc, mpmathify, matrix, lu_solve, log, exp, pi, gamma, factorial, nstr


def A_exact(n, z, b):
    """A_n(z) from the finite sum, for rational z and b."""
    return sum(comb(n, k) * (-1) ** (k + 1) * (1 - z**k) / (1 - b**k) for k in range(1, n + 1))


def A(n, z, b):
    """A_n(z) from the series without cancellation, b > 0, b != 1."""
    if b > 1:
        return 1 - A(n, mpmathify(z) / b, 1 / mpf(b))
    s, w = mpf(0), mpf(1)
    while n * w > mpf(10) ** -mp.dps:
        s += (1 - z * w) ** n - (1 - w) ** n
        w *= b
    return s


def A_limit(n, z, b, K=15):
    """log_b z plus the periodic term."""
    L = log(mpf(b))
    s = log(mpmathify(z))
    for k in range(1, K + 1):
        for c in (2j * pi * k / L, -2j * pi * k / L):
            s -= gamma(c) * (exp(-c * log(mpmathify(z))) - 1) * exp(-c * log(n))
    return s / L


def coefficient(n, m, b):
    """s^m times the coefficient of x^m in alpha_n, 1 <= m <= n."""
    q, i, sg = (mpf(b), 0, 1) if b < 1 else (1 / mpf(b), 1, -1)
    s = mpf(0)
    while i == 0 or n * q**i > mpf(10) ** (-mp.dps / mpf(m)):
        s += comb(n, m) * q ** (i * m) * (1 - q**i) ** (n - m)
        i += 1
    return sg * (-1) ** m * s


def coefficient_limit(n, m, b, K=15):
    L = log(mpf(b))
    s = sum(gamma(m + 2j * pi * k / L) * exp(-2j * pi * k / L * log(n)) for k in range(-K, K + 1))
    return (-1) ** (m - 1) * s.real / (factorial(m) * L)


def solve_truncated(n, b, s):
    """The coefficients of x, ..., x^n from the truncated linear system itself."""
    d = s * (b - 1)
    M, r = matrix(n, n), matrix(n, 1)
    r[0] = 1
    for m in range(n):
        for k in range(1, n + 1):
            M[m, k - 1] = (comb(k, m) * d ** (k - m) * b**m if k >= m else 0) - (1 if k == m else 0)
    return lu_solve(M, r)


if __name__ == "__main__":
    mp.dps = 50
    for b in (F(1, 10), F(1, 2), F(3)):
        for z in (F(3, 10), F(7, 5)):
            for n in (1, 2, 9, 40):
                a = A_exact(n, z, b)
                assert A_exact(n, b * z, b) - a == 1 - (1 - z) ** n
                assert a == 1 - A_exact(n, z / b, 1 / b)
                assert abs(A(n, mpf(z.numerator) / z.denominator, mpf(b.numerator) / b.denominator)
                           - mpf(a.numerator) / a.denominator) < 1e-30
    for b, s in ((mpf(1) / 10, mpf(2)), (mpf(3), mpf(-1) / 2), (mpf(1) / 2, mpf(1))):
        x = solve_truncated(15, b, s)
        assert all(abs(x[m - 1] * s**m - coefficient(15, m, b)) < 1e-30 for m in range(1, 16))
    print("formulas: ok\n\nn * |A_n(z) - limit formula| (has to stay bounded)")
    for b, z in ((mpf(1) / 10, mpf(3) / 10), (mpf(1) / 10, mpc(1, 0.8)), (mpf(1) / 2, mpc(0.6, 0.5)),
                 (mpf(10), mpf(3)), (mpf(3), mpc(5, 1))):
        print(nstr(b, 3), nstr(z, 3), *(nstr(n * abs(A(n, z, b) - A_limit(n, z, b)), 4) for n in (100, 1000, 10000)))
    print("\ncoefficient of x for b = 1/10, s = 1, and the value 1/ln b")
    print(*(nstr(coefficient(n, 1, mpf(1) / 10), 6) for n in (500, 1000, 2000)), nstr(1 / log(mpf(1) / 10), 6))
    print("\nrelative amplitude 2|Gamma(m + 2 pi i/ln b)|/Gamma(m)")
    for b in ("0.9", "0.5", "1/e", "0.1"):
        L = mpf(-1) if b == "1/e" else log(mpf(b))
        print(b, *(f"m={m}: {nstr(2 * abs(gamma(m + 2j * pi / L)) / gamma(m), 2)}" for m in (1, 2, 5, 10, 20, 50, 100)))
