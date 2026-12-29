"""Pentation for real bases b > exp(1/e) and its fixed points.

pen_b is the regular iteration of sexp_b (from fatou.py) at the real fixed point L
between -2 and -1:  pen_b(z+1) = sexp_b(pen_b(z)),  pen_b(0) = 1.  This choice of
the fixed point is the one of Levenstein's pentation.gp.

Hexation iterates pen_b, so it needs the fixed points of pen_b.  Used for the article
"Hexation" of the Hyperoperations Wiki.

    python3 pentation.py --real         real fixed points
    python3 pentation.py --critical     base at which the two real ones merge
    python3 pentation.py --complex      the complex pair that comes from them
    python3 pentation.py --left         the pair used by Levenstein for hexation
    python3 pentation.py --plot f.png   figure

Numerical observations, not proofs.  Needs mpmath; --plot also needs matplotlib.
"""
import argparse
import math

from fixed_points import deriv, solve


class Pentation:
    def __init__(self, b, n=12):
        self.F = F = solve(b)
        self.ctx = c = F.ctx
        self.n = n
        x = c.mpf("-1.7")
        for _ in range(60):
            d = (F.sexp(c.mpc(x)).real - x) / (deriv(F, c.mpc(x)).real - 1)
            x -= d
            if abs(d) < 1e-19:
                break
        self.L = x
        h = c.mpf(10) ** -5

        def f(t):
            return F.sexp(c.mpc(x + t)).real
        self.lam = (8 * (f(h) - f(-h)) - f(2 * h) + f(-2 * h)) / (12 * h)
        # inverse Schroeder function: L + w + c2 w^2 + O(w^3)
        self.c2 = (f(h) + f(-h) - 2 * x) / h ** 2 / 2 / (self.lam ** 2 - self.lam)
        y = c.mpf(1)
        for _ in range(n):
            y = F.slog(c.mpc(y)).real
        u = y - x
        self.w0 = (u - self.c2 * u ** 2 + 2 * self.c2 ** 2 * u ** 3) * self.lam ** n

    def __call__(self, z):
        c = self.ctx
        z = c.mpmathify(z)
        n = self.n + max(0, math.ceil(z.real))
        w = self.w0 * self.lam ** (z - n)
        y = c.mpc(self.L + w + self.c2 * w * w)
        for _ in range(n):
            y = self.F.sexp(y)
            if abs(y) > 1e4:
                break
        return y

    def deriv(self, z):
        h = self.ctx.mpf(10) ** -4
        return (self(z + h) - self(z - h)) / (2 * h)


def real_fixed_points(P, step=.1):
    """Sign changes of pen(x) - x for x > 1, refined by bisection."""
    def g(x):
        return P(x).real - x
    out, x, y = [], P.ctx.mpf(1), g(1)
    while y < 50 and x < 30:
        x1 = x + step
        y1 = g(x1)
        if y * y1 < 0:
            lo, hi = x, x1
            for _ in range(36):
                m = (lo + hi) / 2
                if (g(m) < 0) == (y < 0):
                    lo = m
                else:
                    hi = m
            out.append((lo, P.deriv(lo).real))
        x, y = x1, y1
    return out


def complex_fixed_point(P, z):
    z = P.ctx.mpc(complex(z))
    for _ in range(60):
        dz = (P(z) - z) / (P.deriv(z) - 1)
        if abs(dz) > .2:
            dz *= .2 / abs(dz)
        z -= dz
        if abs(dz) < 1e-11:
            return z, P.deriv(z)
    raise ArithmeticError("no convergence")


def gap(b):
    """Minimum of pen_b(x) - x near x = 3.3, and its place."""
    P = Pentation(b)
    x, h = P.ctx.mpf("3.3"), P.ctx.mpf(10) ** -3
    for _ in range(12):
        l, m, r = (P(x + t).real for t in (-h, 0, h))
        d = ((r - l) / (2 * h) - 1) / ((r - 2 * m + l) / h ** 2)
        x -= d
        if abs(d) < 1e-10:
            break
    return P(x).real - x, x


def critical():
    import mpmath
    a, b = mpmath.mpf("1.737"), mpmath.mpf("1.738")
    ga, gb = gap(str(a))[0], gap(str(b))[0]
    while abs(gb) > 1e-12:
        a, ga, b = b, gb, b - gb * (b - a) / (gb - ga)
        gb, x = gap(mpmath.nstr(b, 18))
    return b, x


def show(b, z, d):
    print(f"b = {b:5} {complex(z):.6f}   derivative {complex(d):.5f}, absolute value {float(abs(d)):.4f}",
          flush=True)


def plot(path):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    ink = "#0b0b0b"
    kinds = {"repelling": ("#257de0", "o"), "attracting": ("#f47230", "s"), "parabolic": ("#6a4ce2", "D")}
    box = dict(facecolor="white", edgecolor="none", pad=1)
    fig, axes = plt.subplots(1, 3, figsize=(12, 5.1), sharey=True)
    for ax, b, title in zip(axes, ("1.7", "1.73735592526", "1.85"),
                            ("$b=1.7$: two real fixed points", r"$b\approx 1.73736$: the two merge",
                             "$b=1.85$: no real fixed point")):
        P = Pentation(b)
        pts = []
        for k in range(-60, 121):
            y = float(P(k * .05).real)
            if y > 8:
                break
            pts.append((k * .05, y))
        ax.plot([-4, 9], [-4, 9], color="#898781", lw=1.3, ls=(0, (5, 3)))
        ax.axhline(float(P.L), color="#898781", lw=1, ls=":")
        ax.plot(*zip(*pts), color=ink, lw=2)
        fp = [(3.301407, None)] if b.startswith("1.73") else real_fixed_points(P)
        for x, d in fp:
            x, kind = float(x), "parabolic" if d is None else "attracting" if abs(d) < 1 else "repelling"
            color, marker = kinds[kind]
            ax.plot(x, x, marker, color=color, ms=9, mec="white", mew=1.5, zorder=5)
            ax.annotate(f"${x:.3f}$\n{kind}", (x, x), xytext=(12, -8) if x < 5 else (-8, 8), textcoords="offset points",
                        va="top" if x < 5 else "bottom", ha="left" if x < 5 else "right", fontsize=10,
                        color=ink, bbox=box)
        ax.text(.75, .1, "$y=x$", color="#52514e", fontsize=11, va="top", bbox=box)
        ax.text(-.3, 2, r"$y=\mathrm{pen}_b(x)$", color=ink, fontsize=11, ha="right", bbox=box)
        ax.text(6.4, float(P.L) - .15, f"asymptote $y={float(P.L):.3f}$", color="#52514e",
                fontsize=10, ha="right", va="top", bbox=box)
        ax.set(xlim=(-3, 6.5), ylim=(-3, 7), xlabel="$x$")
        ax.set_aspect("equal")
        ax.set_title(title, fontsize=12, color=ink)
        ax.grid(color="#e1e0d9", lw=.6)
        ax.set_axisbelow(True)
        ax.axhline(0, color="#c3c2b7", lw=1)
        ax.axvline(0, color="#c3c2b7", lw=1)
        for s in ax.spines.values():
            s.set_visible(False)
        ax.tick_params(length=0, colors="#52514e")
    fig.tight_layout()
    fig.savefig(path, dpi=180, facecolor="white")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    for name in ("real", "critical", "complex", "left"):
        ap.add_argument("--" + name, action="store_true")
    ap.add_argument("--plot", metavar="FILE")
    a = ap.parse_args()
    if a.real:
        for b in ("1.5", "1.6", "1.65", "1.7", "1.73", "1.74", "1.8", "2", "e"):
            print(f"b = {b:5}", "   ".join(f"{float(x):.6f} ({float(d):.4f})"
                                           for x, d in real_fixed_points(Pentation(b))) or "none", flush=True)
    if a.critical:
        print("critical base %.10f, fixed point %.8f" % critical())
    if a.complex:
        z = 3.3 + .15j
        for b in ("1.74", "1.75", "1.77", "1.8", "1.9", "2", "2.2", "2.5", "e"):
            z, d = complex_fixed_point(Pentation(b), z)
            show(b, z, d)
    if a.left:
        z = -2.26 + 1.384j
        for b in ("e", "2.4", "2", "1.8", "1.74", "1.7", "1.6"):
            z, d = complex_fixed_point(Pentation(b), z)
            show(b, z, d)
    if a.plot:
        plot(a.plot)
