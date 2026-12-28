"""A posteriori error estimate for a result of fatou.py (article, Theorem 9).

For ANY polynomial q, however it was computed, let Pq be q after the
correction of its first two coefficients.  Insert Pq into the equations (E),
(L), (Theta) at every point of the sampling circle; rho is the difference of
the two sides.  (Theta) is used with theta_points coefficients instead of all.  Then the error of Pq in the l^2 norm of the coefficients is at
most sup|rho| / (1 - kappa), kappa <= 0.867 for 1.9 <= b <= 10 and the radii
4/5, 7/10.  Rounding errors and the choice of N and Q play no role.

Here the supremum is estimated on a grid, not enclosed rigorously.
"""
import sys
from fractions import Fraction

from fatou import Fatou


def defect(F, points=400, theta_points=80):
    """max |rho| on a grid of the upper half circle."""
    ctx = F.ctx
    if (F.ctr, F.ir) != (Fraction(4, 5), Fraction(7, 10)):
        raise ValueError("the estimate is proved for the radii 4/5, 7/10 only")
    F.ct = F._add(F.ct, F._correction(F.ct))
    F.tht = F._theta_taylor(theta_points)
    r = F._num(F.ctr) * F.r0
    worst = ctx.mpf(0)
    for s in range(1, points + 1):
        z = F.c + r * ctx.expjpi((ctx.mpf(s) - 0.5) / points)
        worst = max(worst, abs(F.abelest(z, []) + F._sample(z) - F.abelest(z, F.ct)))
    return worst


if __name__ == "__main__":
    for base in sys.argv[1:] or ["e", "2", "5", "9"]:
        F = Fatou(base)
        F.iterate()
        d = defect(F)
        print(f"base {base}: defect {float(d):.1e}, error of the coefficients at most {float(d / (1 - 0.867)):.1e}")
        reference = Fatou(base, 57)
        reference.iterate()
        diff = [a - F.ctx.mpf(b) for a, b in zip(F.ct[1:], reference._add(reference.ct, reference._correction(reference.ct))[1:])]
        r = F._num(F.ctr) * F.r0
        print("   actual error, from a run with more digits:",
              f"{float(F.ctx.sqrt(sum((x * r ** (m + 1)) ** 2 for m, x in enumerate(diff)))):.1e}")
