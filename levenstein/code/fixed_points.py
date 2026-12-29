"""Real fixed points of tetration, sexp_b(x) = x, for real bases b.

Used for the article "Pentation" of the Hyperoperations Wiki.  Pentation iterates
sexp_b, so it needs the fixed points of sexp_b, as tetration needs those of b^x.

    python3 fixed_points.py                     table of the fixed points
    python3 fixed_points.py --plot fig.png      figure for b = 1.6, 1.63532..., 1.8
    python3 fixed_points.py --plot-exp fig.png  the same for b^x, b = 1.4, e^(1/e), 1.55

For b > exp(1/e) sexp_b is Kneser's function from fatou.py, for smaller b the
regular iteration at the lower fixed point of b^x, which is bounded by that point.

Numerical observation, not a proof: there are two real fixed points for
1 < b <= exp(1/e), three for exp(1/e) < b < 1.63532449..., one for larger b.  The two that vanish continue as a pair of
complex conjugate fixed points, which is followed here by Newton's method.

Needs mpmath; --plot also needs matplotlib.
"""
import argparse

import mpmath

from fatou import Fatou

STEP = 0.05


def solve(b):
    F = Fatou(b, digits=20)
    F.iterate()
    return F


def deriv(F, z):
    h = F.ctx.mpf(10) ** -6
    return (F.sexp(z + h) - F.sexp(z - h)) / (2 * h)


def real_fixed_points(F, xmax):
    """Sign changes of sexp(x) - x on (-2, xmax], refined by bisection."""
    c = F.ctx

    def g(x):
        return F.sexp(c.mpc(x)).real - x

    out, x = [], c.mpf(-2) + c.mpf(STEP) / 4
    y = g(x)
    while x < xmax and y < 1e3:
        x1 = x + STEP
        y1 = g(x1)
        if y * y1 < 0:
            lo, hi = x, x1
            for _ in range(45):
                m = (lo + hi) / 2
                if (g(m) < 0) == (y < 0):
                    lo = m
                else:
                    hi = m
            out.append((lo, deriv(F, lo).real))
        x, y = x1, y1
    return out


def complex_fixed_point(F, z):
    """Newton's method with bounded steps from z."""
    z = F.ctx.mpc(complex(z))
    for _ in range(60):
        dz = (F.sexp(z) - z) / (deriv(F, z) - 1)
        if abs(dz) > .3:
            dz *= .3 / abs(dz)
        z -= dz
        if abs(dz) < 1e-13:
            return z, deriv(F, z)
    raise ArithmeticError("no convergence")


def regular_fixed_points(b):
    """The fixed points for 1 < b < exp(1/e); all are below the bound p."""
    c = mpmath.MPContext()
    c.dps = 60
    b = c.mpf(b)
    lnb = c.log(b)
    p = (-c.lambertw(-lnb) / lnb).real
    lam = p * lnb
    n = int(45 / -c.log10(lam)) + 5
    y0 = c.mpf(1)
    for _ in range(n):
        y0 = b ** y0

    def g(x):
        y = p + lam ** x * (y0 - p)
        for _ in range(n):
            y = c.log(y) / lnb
        return y.real - x

    out, x = [], c.mpf(-2) + c.mpf(STEP) / 4
    while x < p:
        lo, hi, neg = x, x + STEP, g(x) < 0
        if (g(hi) < 0) != neg:
            for _ in range(45):
                m = (lo + hi) / 2
                if (g(m) < 0) == neg:
                    lo = m
                else:
                    hi = m
            h = c.mpf(10) ** -10
            out.append((lo, (g(lo + h) - g(lo - h)) / (2 * h) + 1))
        x += STEP
    return out


def table():
    print("real fixed points x (derivative of sexp_b at x)")
    for b in ("1.2", "1.3", "1.4", "1.44"):
        print(f"b = {b:5}", "   ".join(f"{float(x):.6f} ({float(d):.4f})" for x, d in regular_fixed_points(b)))
    for b in ("1.5", "1.55", "1.6", "1.63", "1.64", "1.7", "1.8", "2", "e"):
        F = solve(b)
        print(f"b = {b:5}", "   ".join(f"{float(x):.6f} ({float(d):.4f})"
                                       for x, d in real_fixed_points(F, 20)))
    print("complex fixed point in the upper half plane, derivative, its absolute value")
    z = 3.0885 + .2j
    for b in ("1.636", "1.64", "1.65", "1.7", "1.8", "2", "2.3", "2.7", "e"):
        z, d = complex_fixed_point(solve(b), z)
        print(f"b = {b:5}", f"{complex(z):.6f}   {complex(d):.5f}   {float(abs(d)):.5f}")


def panels(path, name, data):
    """Three panels in the style of pentation.py; data: title, curve, fixed points."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    ink, muted, grey = "#0b0b0b", "#898781", "#52514e"
    kinds = {"repelling": ("#257de0", "o"), "attracting": ("#f47230", "s"), "parabolic": ("#6a4ce2", "D")}
    box = dict(facecolor="white", edgecolor="none", pad=1)
    fig, axes = plt.subplots(1, 3, figsize=(12, 5.1), sharey=True)
    for ax, (title, pts, fps) in zip(axes, data):
        ax.plot([-4, 9], [-4, 9], color=muted, lw=1.3, ls=(0, (5, 3)))
        ax.plot(*zip(*pts), color=ink, lw=2)
        for x, d in fps:
            x, kind = float(x), "parabolic" if d is None else "attracting" if abs(d) < 1 else "repelling"
            color, marker = kinds[kind]
            up = x > 4
            ax.plot(x, x, marker, color=color, ms=9, mec="white", mew=1.5, zorder=5)
            ax.annotate(f"${x:.3f}$\n{kind}", (x, x), xytext=(-8, 8) if up else (12, -8),
                        textcoords="offset points", va="bottom" if up else "top",
                        ha="right" if up else "left", fontsize=10, color=ink, bbox=box)
        ax.text(.75, .1 if name == "tet_b(x)" else .55, "$y=x$", color=grey, fontsize=11, va="top", bbox=box)
        if name == "tet_b(x)":
            ax.axvline(-2, color=muted, lw=1, ls=":")
            ax.text(-2.08, 6.6, "asymptote $x=-2$", color=grey, fontsize=10, rotation=90,
                    ha="right", va="top", bbox=box)
            ax.text(-.3, 2, r"$y=\mathrm{tet}_b(x)$", color=ink, fontsize=11, ha="right", bbox=box)
        else:
            ax.text(6.4, -.15, "asymptote $y=0$", color=grey, fontsize=10, ha="right", va="top", bbox=box)
            ax.text(-.3, 1.4, "$y=b^x$", color=ink, fontsize=11, ha="right", bbox=box)
        ax.set(xlim=(-3, 6.5), ylim=(-3, 7), xlabel="$x$")
        ax.set_aspect("equal")
        ax.set_title(title, fontsize=12, color=ink)
        ax.grid(color="#e1e0d9", lw=.6)
        ax.set_axisbelow(True)
        ax.axhline(0, color="#c3c2b7", lw=1)
        ax.axvline(0, color="#c3c2b7", lw=1)
        for s in ax.spines.values():
            s.set_visible(False)
        ax.tick_params(length=0, colors=grey)
    fig.tight_layout()
    fig.savefig(path, dpi=180, facecolor="white")


def plot(path):
    data = []
    for b, title in (("1.6", "$b=1.6$: three real fixed points"),
                     ("1.63532449672", r"$b\approx 1.63532$: the upper two merge"),
                     ("1.8", "$b=1.8$: one real fixed point")):
        F = solve(b)
        xs = [-2 + 10 ** -(4 - k / 10) for k in range(30)]
        xs += [-1.9 + k * .02 for k in range(1, 380)]
        pts = [(x, float(F.sexp(F.ctx.mpc(x)).real)) for x in xs]
        if b.startswith("1.635"):
            fps = real_fixed_points(F, 0) + [(3.0885322718, None)]
        else:
            fps = real_fixed_points(F, 5.5)
        data.append((title, [p for p in pts if -4 < p[1] < 9], fps))
    panels(path, "tet_b(x)", data)


def plot_exp(path):
    from math import e, exp, log
    data = []
    for b, title in ((1.4, "$b=1.4$: two real fixed points"),
                     (exp(1 / e), r"$b=\eta\approx 1.44467$: the two merge"),
                     (1.55, "$b=1.55$: no real fixed point")):
        pts = [(k * .05, b ** (k * .05)) for k in range(-80, 141)]
        if b < 1.44:
            fps = [(-mpmath.lambertw(-log(b), k) / log(b)).real for k in (0, -1)]
            fps = [(x, x * log(b)) for x in fps]
        else:
            fps = [(e, None)] if b < 1.5 else []
        data.append((title, [p for p in pts if p[1] < 9], fps))
    panels(path, "b^x", data)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--plot", metavar="FILE")
    ap.add_argument("--plot-exp", metavar="FILE")
    a = ap.parse_args()
    if a.plot:
        plot(a.plot)
    if a.plot_exp:
        plot_exp(a.plot_exp)
    if not (a.plot or a.plot_exp):
        table()
