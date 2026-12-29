"""Python version of Sheldon Levenstein's fatou.gp (real bases b > exp(1/e)).

The algorithm is due to Sheldon Levenstein (sheldonison).  His PARI/GP program
fatou.gp is published at https://tetrationforum.org/showthread.php?tid=1017 ;
this file is a re-implementation of its two solvers, not a copy.  Names of the
original functions are given in the docstrings.

The iterated function is conjugated to

    f(z) = exp(z) - 1 + k,      k = log(log(b)) + 1,

which has the pair of repelling fixed points L, conj(L).  Its Abel function,
abel(f(z)) = abel(z) + 1, is represented on the disc |z - c| < |L - c|,
c = Re L, as

    abel(z) = log(z-L)/L + log(z-conj(L))/conj(L) + const + ct(z - c),

ct a power series with real coefficients.  Near the fixed points the series
is replaced by  psi(z) + theta(exp(2 pi i (psi(z) - zth))),  psi the Schroeder
(Koenigs) Abel function at L.

Two ways to determine ct are provided:

    Fatou(b).iterate()   the iteration of sexpinit(b) / loop(k)
    Fatou(b).matrix()    the linear system of matrix_ir(b)

Afterwards sexp(z), slog(z) and abel(z) can be evaluated.

Not ported: complex bases, bases b <= exp(1/e), z^2+z+k, pentation, plots.
"""
import argparse
import math
from fractions import Fraction

import mpmath


class Fatou:
    def __init__(self, base, digits=38, verbose=False):
        """fixedk: fixed point, and constants depending only on the base.

        digits is PARI's \\p; as in PARI it is rounded up to 64-bit words."""
        self.ctx = ctx = mpmath.MPContext()
        ctx.prec = 64 * math.ceil(digits * math.log2(10) / 64)
        self.precis = int(ctx.prec * math.log10(2))
        self.verbose = verbose
        self.b = b = ctx.e if base == "e" else ctx.mpf(base)
        if b <= ctx.exp(ctx.exp(-1)):
            raise ValueError("only real bases b > exp(1/e) are supported")
        self.lnb = ctx.log(b)
        self.k = ctx.log(self.lnb) + 1
        # The fixed point is the same as in fatou.gp, which finds it by Newton.
        w = -ctx.lambertw(-self.lnb) / self.lnb
        w = ctx.mpc(w.real, abs(w.imag))
        self.L = w * self.lnb + self.k - 1
        self.L2 = ctx.conj(self.L)
        self.c = self.L.real                       # circc
        self.r0 = self.L.imag                      # circr
        self.lam = self.L - self.k + 1             # multiplier, exp(L)
        self.rln, self.rln2 = 1 / self.L, 1 / self.L2
        self.period = 2j * ctx.pi / self.L
        self.ct = []
        self.dct = []
        self.tht = [ctx.mpc(0)]
        self.theta = 0                             # thetamode
        self.const = ctx.mpf(0)                    # sfunczero
        self.rslog = None

    # -- elementary maps ---------------------------------------------------
    def f(self, z):
        return self.ctx.exp(z) - 1 + self.k

    def finv(self, z):
        w = z - self.k + 1
        return self.ctx.log(w) if abs(w) > 1e-6 else self.ctx.mpf(10) ** 10

    def poly(self, coeffs, x):
        """Evaluate sum coeffs[n] x^n."""
        s = self.ctx.mpf(0)
        for a in reversed(coeffs):
            s = s * x + a
        return s

    def _num(self, x):
        x = Fraction(str(x)) if isinstance(x, (str, float)) else Fraction(x)
        return self.ctx.mpf(x.numerator) / x.denominator

    # -- radii, initsch ----------------------------------------------------
    def _setup(self, ctr=None, ir=None, no_theta=False):
        """initsch: choose the radii ctr (sampling circle) and ir (theta
        boundary, relative to ctr) and prepare the series at the fixed point."""
        ctx = self.ctx
        arp = abs(ctx.arg(self.period))
        self.theta = 0 if (no_theta or arp < 0.0002 or self.period.real > 47) else 1
        self.ir = Fraction(15, 16) if (abs(self.k) > 1.8 or arp < 0.12) else Fraction(7, 10)
        self.ctr = Fraction(8, 9) if self.k > 2.82 else Fraction(4, 5)
        if ctr is not None:
            self.ctr, self.ir = Fraction(str(ctr)), Fraction(24, 25)
        if ir is not None:
            self.ir = Fraction(str(ir))
        self.inner = self._num(self.ir * self.ctr) * self.r0        # ircircr
        self.ct = []
        self.const = ctx.mpf(0)
        self.const = -self.abelest(self.c, [])
        self.z0h = self._equidistant_point()
        if self.theta:
            self._schroeder_series(21)
            self.zth = self.isuperf(self.z0h) + 0.5

    def _equidistant_point(self):
        """invz0rfunc: point z of the circle |z-c| = inner (upper half) with
        |f(z)-c| = |z-c|."""
        ctx = self.ctx

        def point(t):
            return self.c + self.inner * ctx.expjpi(2 * t)

        def g(t):
            return self.inner / abs(self.f(point(t)) - self.c) - 1

        lo = ctx.mpf(0)
        while lo < 1 and g(lo) > 0:
            lo += ctx.mpf(1) / 10
        hi = lo + ctx.mpf(1) / 10
        while hi < lo + 1 and g(hi) < 0:
            hi += ctx.mpf(1) / 10
        if g(lo) * g(hi) > 0:
            raise ArithmeticError("theta initialisation failed, try ctr=19/20")
        for _ in range(43):
            mid = (lo + hi) / 2
            if g(mid) < 0:
                lo = mid
            else:
                hi = mid
        z = point((lo + hi) / 2)
        return z if z.imag > 0 else ctx.conj(z)

    def _schroeder_series(self, n):
        """formalschroder, formalischroder: S(lam x) = F(S(x)) and
        sigma(F(x)) = lam sigma(x) for F(x) = f(L+x)-L = lam (exp(x)-1)."""
        ctx, lam = self.ctx, self.lam
        s = [ctx.mpc(0), ctx.mpc(1)]
        e = [ctx.mpc(1), ctx.mpc(1)]                 # exp(S)
        for m in range(2, n + 1):
            rest = sum(j * s[j] * e[m - j] for j in range(1, m)) / m
            s.append(rest / (lam ** (m - 1) - 1))
            e.append(s[m] + rest)
        fx = [ctx.mpc(0)] + [lam / ctx.factorial(j) for j in range(1, n + 1)]
        sigma = [ctx.mpc(0), ctx.mpc(1)]
        power = [None, fx]                           # power[j] = F^j
        for m in range(2, n + 1):
            sigma.append(sum(sigma[j] * power[j][m] for j in range(1, m))
                         / (lam - lam ** m))
            prev = power[m - 1]
            power.append([sum((prev[i] * fx[q - i] for i in range(q + 1)), ctx.mpc(0))
                          for q in range(n + 1)])
        self.ischroeder, self.schroeder = s, sigma
        tiny = ctx.mpf(10) ** -self.precis
        self.superfr = (tiny / abs(s[n])) ** (ctx.mpf(1) / n)
        self.isuperfr = (tiny / abs(sigma[n])) ** (ctx.mpf(1) / n)

    def _nearest(self, y, target=None):
        """Shift y by multiples of the period until nearest to target
        (imaginary part only when target is None)."""
        p = self.period
        dist = (lambda u: abs(u.imag)) if target is None else (lambda u: abs(u - target))
        while dist(y) > dist(y + p):
            y += p
        while dist(y) > dist(y - p):
            y -= p
        return y

    def isuperf(self, z):
        """Schroeder based Abel function psi at the fixed point L."""
        ctx = self.ctx
        n = 0
        while abs(z - self.L) > self.isuperfr:
            z = self.finv(z)
            if abs(z + 2j * ctx.pi - self.L) < abs(z - self.L):
                z += 2j * ctx.pi
            n += 1
        return self._nearest(ctx.log(self.poly(self.schroeder, z - self.L)) * self.rln + n)

    def superf(self, z):
        """Inverse of isuperf, an entire superfunction."""
        n = 8
        y = self.ctx.exp(self.L * (z - n))
        while abs(y) > self.superfr:
            y /= self.lam
            n += 1
        y = self.L + self.poly(self.ischroeder, y)
        for _ in range(n):
            y = self.f(y)
        return y

    # -- the approximation of the Abel function ------------------------------
    def abelest(self, z, ct):
        ctx = self.ctx
        q = 1j * ctx.pi / 2
        y = (self.rln * (ctx.log(1j * (z - self.L)) - q)
             + self.rln2 * (ctx.log(-1j * (z - self.L2)) + q)
             + self.const + self.poly(ct, z - self.c))
        return y.real if ctx.im(z) == 0 else y

    def _expi(self, w):
        return self.ctx.exp(2j * self.ctx.pi * (w - self.zth))

    def _theta_abel(self, y):
        return y + self.poly(self.tht, self._expi(y))

    def _psi_near(self, z, target):
        """isuperf(z), on the sheet for which psi + theta is nearest target."""
        a = self.tht[0]
        return self._nearest(self.isuperf(z) + a, target) - a

    def thest(self, z):
        ctx = self.ctx
        if ctx.im(z) < 0:
            return ctx.conj(self.thest(ctx.conj(z)))
        if abs(z - self.c) < self.r0:
            y = self.abelest(z, self.ct)
            if ctx.im(y) <= 0:
                return ctx.conj(self.thest(ctx.conj(z))) if ctx.im(z) else y
            return self._theta_abel(self._psi_near(z, y))
        y = self.isuperf(z)
        if (y - self.zth).imag < 0:
            y += self.period if self.period.imag > 0 else -self.period
        return self._theta_abel(y)

    def _source(self, z):
        """sfunc: where the value at a sample point z (Im z >= 0) is taken from.

        Returns (n, w): abel(z) = abelest(w) + n, or (None, psi) if the
        theta representation at psi = psi(z) is used."""
        start = z
        n = 0
        y = self.f(z)
        while abs(y - self.c) < abs(z - self.c):
            z, y = y, self.f(y)
            n -= 1
        if n == 0:
            y = self.finv(z)
            while abs(y - self.c) < abs(z - self.c):
                z, y = y, self.finv(y)
                n += 1
        if abs(z - self.c) < self.inner or self.theta == 0:
            return n, z
        return None, self._psi_near(start, self.abelest(start, self.ct))

    def _sample(self, z):
        n, w = self._source(z)
        y = self._theta_abel(w) if n is None else self.abelest(w, self.ct) + n
        return y - self.abelest(z, [])

    def _theta_taylor(self, samples):
        """thtaylor: coefficients of theta from the samples on a segment of
        length one through zth."""
        ctx = self.ctx
        ys = [(-1 - ctx.mpf(1) / samples + ctx.mpf(2 * s) / samples) / 2
              for s in range(1, samples + 1)]
        vals = [self.abelest(self.superf(self.zth + y), self.ct) - y - self.zth for y in ys]
        rot = [ctx.expjpi(-2 * y) for y in ys]
        out = []
        for _ in range(samples):
            out.append(sum(vals) / samples)
            vals = [v * r for v, r in zip(vals, rot)]
        return out

    def _circle_taylor(self, r, terms):
        """staylor: resample on |z-c| = r and return the new ct."""
        ctx = self.ctx
        half = terms // 2
        pts = [ctx.expjpi((ctx.mpf(s) - ctx.mpf(1) / 2) / half) for s in range(1, half + 1)]
        vals = [self._sample(self.c + r * p) for p in pts]
        rot = [ctx.conj(p) for p in pts]
        out, sizes, stop = [ctx.mpf(0)], [ctx.mpf(0), ctx.mpf(0)], 0
        for s in range(1, terms + 1):
            vals = [v * q for v, q in zip(vals, rot)]
            a = sum(v.real for v in vals) / half / r ** s
            out.append(a)
            size = abs(a) * self.r0 ** s
            if s > 40 and stop == 0 and size * 0.99 > max(sizes[-2:]):
                stop = s
            sizes.append(size)
        return out, stop or terms

    def _correction(self, ct):
        """renormr: polynomial a0 + a1 x + a2 x^2 to be added to ct such that
        abel(f(z0h)) = abel(z0h) + 1 and abel(c) = 0 hold exactly."""
        z0 = self.z0h
        z1 = self.f(z0)
        rhs = 1 - (self.abelest(z1, ct) - self.abelest(z0, ct))
        u = z1 - z0
        v = (z1 - self.c) ** 2 - (z0 - self.c) ** 2
        det = u.real * v.imag - u.imag * v.real
        a1 = (rhs.real * v.imag - rhs.imag * v.real) / det
        a2 = (u.real * rhs.imag - u.imag * rhs.real) / det
        return [-self.abelest(self.c, ct), a1, a2]

    @staticmethod
    def _add(p, q):
        n = max(len(p), len(q))
        return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]

    def _finish(self):
        """ctd and renormslog: derivative of ct, normalisation slog(1) = 0."""
        self.dct = [n * a for n, a in enumerate(self.ct)][1:]
        y0, n = -1 + self.k, -1
        y1 = self.f(y0)
        while abs(y1 - self.c) < abs(y0 - self.c) and abs(y1 - self.L) > 0.1:
            y0, y1 = y1, self.f(y1)
            n += 1
        self.rslog = self.ctx.re(-self.abelest(y0, self.ct) + n)

    def _digits(self, x):
        x = abs(x)
        return float(-self.ctx.log10(x)) if x else float(self.precis)

    # -- solver 1: iteration -------------------------------------------------
    def iterate(self, nlim=70, nskip=6, digits=None):
        """sexpinit / loop.  Every pass corrects the two lowest coefficients
        (_correction), computes theta from ct and then ct from ct and theta,
        with a number of samples that grows with the precision reached."""
        ctx = self.ctx
        self._setup()
        goal = self.precis - 4.5 if digits is None else digits
        skipdec = self.precis - 9.5
        r = self.r0 * (self._num(self.ctr) if self.theta else 1)
        re, last, stop, n = -3.0, -4.0, 0, 0
        mult = math.log(10) / math.log(7 / 2000)
        corr = self._correction([])
        while re < goal and n < nlim and nskip >= 0 and (re > last or nskip > 0):
            n += 1
            self.ct = self._add(self.ct, corr)
            nth = 0
            if self.theta:
                self.theta += 1
                nth = math.floor(re * mult + 6)
                self.tht = self._theta_taylor(nth)
                m = 1 if n <= 2 else nth // 2
                size = abs(self.tht[m])
                if size:
                    mult = -m * 1.05 * math.log(10) / (float(ctx.log(size)) + 0.69)
            nct = 4 * (math.floor((stop + 20) * 1.03) // 4)
            if re < last or re >= skipdec:
                nskip -= 1
                if re < skipdec and nct < len(self.ct):
                    nct = len(self.ct) + 3
            nct = max(nct, len(self.ct) - 1)
            self.ct, stop = self._circle_taylor(r, nct)
            corr = self._correction(self.ct)
            last = re
            re = min(self._digits(corr[1]), self._digits(self.ct[-1] * r ** (len(self.ct) - 1)))
            if self.verbose:
                print(f"{n:3d}: {re:6.2f} digits, {nct} ct samples, {nth} theta samples")
        self._finish()
        return re, n, len(self.ct) - 1

    # -- solver 2: linear system ---------------------------------------------
    def matrix(self, terms=None, theta_terms=18, ctr=None, ir=None, shrink=True):
        """matrix_ir(B, lctr, ltht, myctr, myir).

        Without ir the program keeps the product ir*ctr but uses ir = 24/25
        and a correspondingly smaller circle ctr; shrink=False corresponds to
        its switch matrixradius=1 and keeps the radii of iterate()."""
        ctx = self.ctx
        self._setup(ctr, ir)
        if shrink and ir is None:
            self.ctr = self.ir * self.ctr / Fraction(24, 25)
            self.ir = Fraction(24, 25)
        if terms is None:
            terms = math.floor(-(self.precis - 4.5 - 7.5) * math.log(10) / math.log(self.ctr))
        terms = 4 * math.ceil(terms / 4)
        self.ct = self._correction([])
        rows, rhs = [], []
        if self.theta:
            self.tht = self._theta_taylor(6)
            # theta as an affine function of ct_1, ..., ct_terms (last entry: constant)
            nodes = [(s - ctx.mpf(1) / 2) / theta_terms - ctx.mpf(1) / 2
                     for s in range(1, theta_terms + 1)]
            table = []
            for y in nodes:
                z = self.superf(self.zth + y)
                table.append(self._powers(z, terms) + [self.abelest(z, []) - y - self.zth])
            theta_rows = []
            for m in range(theta_terms):
                w = [ctx.expjpi(-2 * m * y) / theta_terms for y in nodes]
                theta_rows.append([ctx.fdot(w, col) for col in zip(*table)])
        r = self._num(self.ctr) * self.r0
        for s in range(1, terms // 2 + 1):
            z = self.c + r * ctx.expjpi(ctx.mpf(2 * s - 1) / terms)
            n, w = self._source(z)
            pz = self._powers(z, terms)
            if n is None:
                x = self._expi(w)
                px = [x ** m for m in range(theta_terms)]
                tot = [ctx.fdot(px, col) for col in zip(*theta_rows)]
                row = [a - b for a, b in zip(tot, pz)]
                val = self.abelest(z, []) - w - tot[-1]
            else:
                row = [a - b for a, b in zip(self._powers(w, terms), pz)]
                val = self.abelest(z, []) - self.abelest(w, []) - n
            rows.append(row)
            rhs.append(val)
        sol = self._solve_real(rows, rhs)
        self.ct = [ctx.mpf(0)] + sol
        if self.theta:
            self.tht = [ctx.fdot(sol, row) + row[-1] for row in theta_rows]
            self.theta = 2
        self._finish()
        return (min(self._digits(self._correction(self.ct)[1]),
                    self._digits(sol[-1] * r ** terms)),
                terms, theta_terms)

    def matrix_without_theta(self, terms=128):
        """matrix_r(B, lctr): sampling on the full circle, no theta mapping.
        Converges only slowly because of the singularities at L, conj(L)."""
        ctx = self.ctx
        self._setup(no_theta=True)
        terms = 4 * math.ceil(terms / 4)
        rows, rhs = [], []
        for s in range(1, terms // 2 + 1):
            t = ctx.mpf(2 * s - 1) / terms
            z = self.c + self.r0 * ctx.expjpi(t)
            zi, zs = self.finv(z), self.f(z)
            di, ds = abs(zi - self.c), abs(zs - self.c)
            if (t < 0.5 and di < self.r0) or (di < ds and ds > self.r0):
                w, n = zi, 1
            else:
                w, n = zs, -1
            rows.append([a - b for a, b in zip(self._powers(w, terms), self._powers(z, terms))])
            rhs.append(self.abelest(z, []) - self.abelest(w, []) - n)
        sol = self._solve_real(rows, rhs)
        self.ct = [-self.abelest(self.c, [])] + sol
        self._finish()
        return (min(self._digits(self._correction(self.ct)[1]),
                    self._digits(sol[-1] * self.r0 ** terms)), terms, 0)

    def _powers(self, z, n):
        x = z - self.c
        out = [x]
        for _ in range(n - 1):
            out.append(out[-1] * x)
        return out

    def _solve_real(self, rows, rhs):
        """Split complex equations into real and imaginary part and solve
        (Gaussian elimination with partial pivoting)."""
        ctx = self.ctx
        a = [[ctx.re(x) for x in row] + [ctx.re(v)] for row, v in zip(rows, rhs)]
        a += [[ctx.im(x) for x in row] + [ctx.im(v)] for row, v in zip(rows, rhs)]
        # The columns scale like r^n; equilibrate them before pivoting.
        n = len(a)
        scale = [max(abs(row[j]) for row in a) for j in range(n)]
        a = [[x / s for x, s in zip(row, scale)] + [row[-1]] for row in a]
        for i in range(n):
            p = max(range(i, n), key=lambda q: abs(a[q][i]))
            a[i], a[p] = a[p], a[i]
            top = a[i]
            for q in range(i + 1, n):
                m = a[q][i] / top[i]
                if m:
                    a[q] = a[q][:i + 1] + [x - m * y for x, y in zip(a[q][i + 1:], top[i + 1:])]
        x = [ctx.mpf(0)] * n
        for i in reversed(range(n)):
            x[i] = (a[i][-1] - ctx.fdot(a[i][i + 1:n], x[i + 1:])) / a[i][i]
        return [v / s for v, s in zip(x, scale)]

    # -- evaluation ------------------------------------------------------------
    def abel(self, z):
        """abel: move z towards c with f or its inverse, then evaluate."""
        ctx = self.ctx
        z = ctx.convert(z)
        c, L = self.c, self.L
        n = 0
        zr = abs(z - c)
        left = ctx.re(z) < c

        def forward(always):
            nonlocal z, zr, n
            while zr < 1e5 and ctx.re(z) < 1e4:
                w = self.f(z)
                wr = abs(w - c)
                if not (wr < zr and (always or abs(w - L) > 0.1)):
                    break
                z, zr, n = w, wr, n + 1

        def backward(always):
            nonlocal z, zr, n
            while True:
                w = self.finv(z)
                wr = abs(w - c)
                if not (wr < zr and (always or zr > self.r0 or abs(w - L) > 0.1)):
                    break
                z, zr, n = w, wr, n - 1

        if left:
            forward(True)
            if n == 0:
                backward(True)
        else:
            backward(False)
            if n == 0:
                forward(True)
        if self.theta > 1 and zr > self._num(self.ctr) * self.r0:
            return self.thest(z) - n
        return self.abelest(z, self.ct) - n

    def slog(self, z):
        self._ready()
        return self.abel(self.ctx.convert(z) * self.lnb + self.k - 1) + self.rslog

    def sexp(self, z):
        self._ready()
        ctx = self.ctx
        z = ctx.convert(z)
        if ctx.im(z) == 0 and ctx.re(z) <= -2:
            raise ValueError("sexp(x) is not defined for real x <= -2")
        return (self.invabel(z - self.rslog) - self.k + 1) / self.lnb

    def _ready(self):
        if self.rslog is None:
            raise RuntimeError("call iterate() or matrix() first")

    def invabel(self, z):
        """invabel: inverse of abel, by Newton's method after an integer shift."""
        ctx = self.ctx
        if ctx.im(z) < 0:
            return ctx.conj(self.invabel(ctx.conj(z)))
        p = self.period
        t = int(ctx.floor(ctx.re(z) + ctx.im(z) * p.imag / p.real + ctx.mpf(1) / 2))
        w = z - t
        y = None
        if ctx.im(z) > 0.25:
            a = (-ctx.log(self.L - self.L2) * self.rln2
                 - self.poly(self.ct, self.L - self.c) - self.const)
            for d in (0, 1, -1):
                y = self._newton(w + d, ctx.exp((w + d + a) * self.L) + self.L)
                if y is not None:
                    t -= d
                    break
        else:
            y = self._newton(w, ctx.mpc(self.c) if ctx.im(z) else self.c)
        if y is None:
            raise ArithmeticError(f"invabel: no initial estimate for {z}")
        for _ in range(abs(t)):
            y = self.f(y) if t > 0 else self.finv(y)
        return y

    def _newton(self, w, est):
        """betterest: Newton steps with abelest, then secant steps with abel."""
        ctx = self.ctx
        for _ in range(3):
            if abs(est - self.c) > self.r0:
                est = self.c + self.r0 * (est - self.c) / abs(est - self.c)
            slope = (self.poly(self.dct, est - self.c) + self.rln / (est - self.L)
                     + self.rln2 / (est - self.L2))
            if ctx.im(est) == 0:
                slope = ctx.re(slope)
            y, prev = self.abelest(est, self.ct), est
            est = est + (w - y) / slope
        goal = ctx.mpf(10) ** (-self.precis / 1.2)
        best = None
        for _ in range(40):
            new = self.abel(est)
            err = abs(new - w)
            if best is None or err < best[0]:
                best = (err, est)
            elif _ > 2:
                break
            if err < goal or abs(est - prev) < goal:
                break
            slope, prev, y = (new - y) / (est - prev), est, new
            est = est + (w - new) / slope
        return best[1] if best[0] < 0.1 else None


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("base", nargs="?", default="e")
    p.add_argument("--solver", choices=["iterate", "matrix", "matrix-r"], default="iterate")
    p.add_argument("--digits", type=int, default=38, help="PARI precision \\p (default 38)")
    p.add_argument("--sexp", action="append", default=[], help="evaluate sexp here")
    p.add_argument("--slog", action="append", default=[], help="evaluate slog here")
    a = p.parse_args()
    for z in a.sexp:
        x = mpmath.mpmathify(z)
        if x.imag == 0 and x.real <= -2:
            p.error(f"sexp({z}) is not defined: real arguments must be greater than -2")
    F = Fatou(a.base, a.digits, verbose=True)
    solve = {"iterate": F.iterate, "matrix": F.matrix, "matrix-r": F.matrix_without_theta}
    digits = solve[a.solver]()[0]
    print(f"ctr={F.ctr}, ir={F.ir}, about {digits:.1f} digits")
    show = max(5, int(min(digits, F.precis - 4)))
    for z in a.sexp or ["-0.5", "0.5"]:
        print(f"sexp({z}) = {F.ctx.nstr(F.sexp(F.ctx.mpmathify(z)), show)}")
    for z in a.slog:
        print(f"slog({z}) = {F.ctx.nstr(F.slog(F.ctx.mpmathify(z)), show)}")


if __name__ == "__main__":
    main()
