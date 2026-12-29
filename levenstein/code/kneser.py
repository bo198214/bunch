"""Python version of Sheldon Levenstein's kneser.gp (real bases b > exp(1/e)).

The algorithm is due to Sheldon Levenstein (sheldonison).  His PARI/GP program
kneser.gp is published at https://tetrationforum.org/showthread.php?tid=486 ;
this file is a re-implementation of init(b), not a copy.  Names of the original
functions are given in the docstrings.

Two approximations of the same function are improved alternately:

  * sexp(z): a real power series on the unit disc, extended by exp_b and log_b;
  * superf(z + theta(z)): superf the Schroeder (Koenigs) superfunction at the
    complex fixed point L, theta a 1-periodic function given by a power series
    in exp(2 pi i z), used for Im z >= 0.12.

One pass (loop) computes theta from sexp on the line Im z = 0.12 (thetaup),
then the power series from both on the unit circle (sexpup), and finally
corrects two coefficients and the centre (recenterup).

Not ported: bases b <= exp(1/e), cheta, Taylor series output, plots.
"""
import argparse
import math

import mpmath


class Kneser:
    def __init__(self, base="e", digits=67, verbose=False):
        """rawinit.  digits is PARI's \\p, rounded up to 64-bit words; about
        half of them are correct in the result."""
        self.ctx = ctx = mpmath.MPContext()
        ctx.prec = 64 * math.ceil(digits * math.log2(10) / 64)
        self.precis = int(ctx.prec * math.log10(2))
        self.goalbits = ctx.prec / 2 - math.log2(50) - 10
        self.verbose = verbose
        self.b = b = ctx.e if base == "e" else ctx.mpf(base)
        if b <= ctx.exp(ctx.exp(-1)):
            raise ValueError("only real bases b > exp(1/e) are supported")
        self.lnb = lnb = ctx.log(b)
        self.rlnb = 1 / lnb
        # The fixed point is the same as in kneser.gp, which iterates log_b.
        L = -ctx.lambertw(-lnb) / lnb
        self.L = ctx.mpc(L.real, abs(L.imag))
        self.lam = self.L * lnb                     # multiplier logL
        self.loglam = ctx.log(self.lam)
        self.period = 2j * ctx.pi / self.loglam
        self.tol = ctx.mpf(10) ** -(ctx.mpf(self.precis) / 2 - 1.5)   # sfuncprec
        self.idelta = ctx.mpc(0, ctx.mpf(12) / 100)
        self.centre = ctx.mpf(-65) / 100 if b > 5000 else ctx.mpf(-1) / 2 if b > 20 else ctx.mpf(0)
        self.shift = ctx.mpf(-2) if b < 1.7 else ctx.mpf(0)           # xterminc
        self.recenter = ctx.mpf(0)
        self.theta = []
        self.passes = 0
        # sieinit: starting polynomial
        if b < 3:
            self.series = [ctx.mpf(1), ctx.mpf(1)]
        else:
            q = ctx.log(self.rlnb) * self.rlnb
            self.series = [(self.rlnb + q) / 2, self.rlnb - q]
        self._recentre()

    def poly(self, coeffs, x):
        s = self.ctx.mpf(0)
        for a in reversed(coeffs):
            s = s * x + a
        return s

    # -- superfunction at the fixed point ---------------------------------------
    def _init_superf(self, samples):
        """initsuperf: Taylor series of the inverse Schroeder and the Schroeder
        function at L, from samples on the circle of radius rsuper."""
        ctx = self.ctx
        y, n = ctx.mpc(0.5), 0
        while abs(y - self.L) > self.tol:
            y = ctx.log(y) * self.rlnb
            n += 1
        x, radius = ctx.mpf(0), ctx.mpf(100)
        for _ in range(50):
            if x >= 8:
                break
            radius = min(radius, abs(x - self.L))
            x = ctx.exp(x * self.lnb)
        self.rsuper = r = radius * 47 / 100
        pts = [ctx.expjpi(ctx.mpf(2 * s - 1) / samples) for s in range(1, samples + 1)]
        scale = ctx.exp(n * self.loglam)
        up, down = [], []
        for p in pts:
            y = self.L + r * p / scale
            for _ in range(n):
                y = ctx.exp(y * self.lnb)
            up.append(y)
            y = self.L + r * p
            for _ in range(n):
                y = ctx.log(y) * self.rlnb
            down.append((y - self.L) * scale)
        terms = samples * 200 // 240
        self.ischroeder = self._fourier(up, pts, terms, r)
        self.schroeder = self._fourier(down, pts, terms, r)

    def _fourier(self, vals, pts, terms, r):
        rot = [self.ctx.conj(p) for p in pts]
        out = []
        for s in range(terms):
            out.append(sum(vals) / len(vals) / r ** s)
            vals = [v * q for v, q in zip(vals, rot)]
        return out

    def superf(self, z):
        x = self.ctx.exp(z * self.loglam)
        n = 0
        while abs(x) > self.rsuper:
            x /= self.lam
            n += 1
        y = self.poly(self.ischroeder, x)
        for _ in range(n):
            y = self.ctx.exp(y * self.lnb)
        return y

    def isuperf(self, z):
        n = 0
        while abs(z - self.L) > self.rsuper:
            z = self.ctx.log(z) * self.rlnb
            n += 1
        y = self.poly(self.schroeder, z - self.L) * self.ctx.exp(self.loglam * n)
        return self.ctx.log(y) / self.loglam

    # -- the two representations of sexp ------------------------------------------
    def thetaaprx(self, z):
        ctx = self.ctx
        return self.superf(z + self.poly(self.theta, ctx.exp(2j * ctx.pi * z)))

    def sexp(self, z):
        ctx = self.ctx
        z = ctx.convert(z)
        if ctx.im(z) == 0 and ctx.re(z) <= -2:
            raise ValueError("sexp(x) is not defined for real x <= -2")
        return self._sexp(z)

    def _sexp(self, z):
        """sexp without the check, for the iterations."""
        ctx = self.ctx
        z = ctx.convert(z)
        if ctx.im(z) > 0.87:
            return self.thetaaprx(z)
        if ctx.im(z) < -0.87:
            return ctx.conj(self.thetaaprx(ctx.conj(z)))
        z = z + self.recenter - self.centre
        t = int(ctx.floor(ctx.re(z) + 0.5))
        s = self.poly(self.series, z - t)
        for _ in range(abs(t)):
            s = ctx.exp(s * self.lnb) if t > 0 else ctx.log(s) * self.rlnb
        return s

    # -- one pass --------------------------------------------------------------------
    def _theta_up(self, terms):
        """thetaup: coefficients of theta from sexp on Im z = 0.12."""
        ctx = self.ctx
        n = 2 * terms
        xs = [-1 - ctx.mpf(1) / (2 * n) + ctx.mpf(s) / n + self.shift for s in range(1, n + 1)]
        vals = [self.isuperf(ctx.mpc(self._sexp(x + self.idelta))) - x for x in xs]
        rot = [ctx.expjpi(-2 * x) for x in xs]
        grow = ctx.exp(2 * ctx.pi * self.idelta.imag)
        out = []
        for t in range(terms):
            a = sum(vals) / n * grow ** t
            if t >= 8 and abs(a) > abs(out[-1]):
                break                               # growing terms are noise
            out.append(a)
            vals = [v * r for v, r in zip(vals, rot)]
        out[0] -= self.idelta
        self.theta = out

    def _sexp_up(self, n):
        """sexpup: resample the power series at n points of the upper half of
        the unit circle; theta representation where Im >= 0.12."""
        ctx = self.ctx
        pts = [ctx.expjpi(ctx.mpf(2 * s - 1) / (2 * n)) for s in range(1, n + 1)]
        vals = [self.thetaaprx(p + self.centre) if p.imag >= self.idelta.imag
                else self._sexp(p + self.centre) for p in pts]
        rot = [ctx.conj(p) for p in pts]
        out = []
        for s in range(n * 3 // 2):
            a = sum(ctx.re(v) for v in vals) / n
            # Known sign pattern of the coefficients: stop at the first violation.
            if (s % 2 and a < 0) or (s % 2 == 0 and s > 0 and a > 0 and out[s - 2] < 0):
                out.pop()
                break
            out.append(a)
            vals = [v * r for v, r in zip(vals, rot)]
        self.series = out

    def _defect(self, extra=None):
        """testidelta: exp_b(S(-1/2+0.12i)) - S(1/2+0.12i) for the series S."""
        ctx = self.ctx
        s = list(self.series)
        if extra:
            n, a = extra
            s += [ctx.mpf(0)] * (n + 1 - len(s))
            s[n] += a
        half = ctx.mpf(1) / 2
        return (ctx.exp(self.lnb * self.poly(s, -half + self.idelta))
                - self.poly(s, half + self.idelta))

    def _match(self, i, j):
        """One secant step in the coefficients i and j that removes the defect."""
        d = self._defect()
        h = abs(d)
        if h == 0:
            return h
        u = (d - self._defect((i, h))) / h
        v = (d - self._defect((j, h))) / h
        det = v.real * u.imag - v.imag * u.real
        if det:
            self.series += [self.ctx.mpf(0)] * (max(i, j) + 1 - len(self.series))
            self.series[i] += (d.imag * v.real - d.real * v.imag) / det
            self.series[j] += (d.real * u.imag - d.imag * u.real) / det
        return h

    def _recentre(self):
        """recenterup: remove the defect (renorminit before the first pass,
        renormsub afterwards) and shift such that sexp(0) = 1."""
        if self.passes:
            if abs(self.recenter) > 0.5:
                self.recenter = self.ctx.mpf(0)
            for _ in range(2):
                self._match(0, 1)
        else:
            goal = self.ctx.mpf(10) ** (5 - self.precis)
            for _ in range(99):
                if self._match(2, 1) <= goal:
                    break
        start = 0.25 if self.b > 20 and not self.passes else 0
        self.recenter += self.ctx.re(self.slog(1, start))

    def _error_bits(self):
        """erroravg: agreement of the two representations on Im z = 0.12."""
        ctx = self.ctx
        zs = [ctx.mpf(-1) / 2 - ctx.mpf(1) / 74 + ctx.mpf(s) / 37 + self.idelta
              for s in range(1, 38)]
        return float(-ctx.log(sum(abs(self._sexp(z) - self.thetaaprx(z)) for z in zs) / 37, 2))

    def iterate(self):
        """loop: repeat until the precision goal is reached, then once more.
        Returns (passes, bits of agreement of the two representations)."""
        ctx = self.ctx
        self._init_superf(2 * int(self.precis * 0.9))
        self.passes = 1
        self._theta_up(12)
        self._sexp_up(12)
        self._recentre()
        last, bits = 0.0, self._error_bits()
        finished = False
        self._report(bits)
        while not finished:
            if bits - 0.01 < last and bits < self.goalbits:
                raise ArithmeticError(f"loss of precision after pass {self.passes}: {bits:.1f} bits")
            self.passes += 1
            finished = bits > self.goalbits
            goal = bits + 16
            n = len(self.series) + math.floor(
                goal * (0.65 if finished else 0.5) + 1.5
                + float(ctx.log(abs(self.series[-1]), 2)))
            m = math.floor(math.log(2) / float(2 * ctx.pi * self.idelta.imag)
                           * (goal - 2.5 + float(ctx.log(abs(self.theta[-1]), 2))))
            self._theta_up(m)
            self._sexp_up(max(n, 12))
            self._recentre()
            last, bits = bits, self._error_bits()
            self._report(bits)
        return self.passes, bits

    def _report(self, bits):
        if self.verbose:
            print(f"{self.passes:3d}: {bits:7.2f} bits, {len(self.series)} sexp terms, "
                  f"{len(self.theta)} theta terms, "
                  f"sexp(-0.5) = {self.ctx.nstr(self._sexp(-0.5), 34)}")

    def slog(self, z, est=0):
        """Inverse of sexp by the secant method, est an initial estimate."""
        ctx = self.ctx
        z, est = ctx.convert(z), ctx.convert(est)
        shift = 0
        if ctx.im(z) == 0 and est == 0:
            z = ctx.re(z)
            while z > self.b or z > ctx.e:
                z = ctx.log(z) * self.rlnb
                shift += 1
            if z < 0:
                z = ctx.exp(z * self.lnb)
                shift = -1
        y = self._sexp(est)
        err, last = abs(y - z), ctx.mpf(100)
        prev = est + err / 20
        yprev = self._sexp(prev)
        steps = 1
        while err > self.tol and (err < last or steps < 3):
            slope = (y - yprev) / (est - prev)
            prev, yprev = est, y
            est = est + (z - y) / slope
            y = self._sexp(est)
            last, err = err, abs(y - z)
            steps += 1
        if err > 0.1:
            raise ArithmeticError(f"slog({z}) needs a better initial estimate")
        return est + shift


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("base", nargs="?", default="e")
    p.add_argument("--digits", type=int, default=67,
                   help="PARI precision \\p (default 67); about half of it is reached")
    p.add_argument("--sexp", action="append", default=[], help="evaluate sexp here")
    p.add_argument("--slog", action="append", default=[], help="evaluate slog here")
    a = p.parse_args()
    for z in a.sexp:
        x = mpmath.mpmathify(z)
        if x.imag == 0 and x.real <= -2:
            p.error(f"sexp({z}) is not defined: real arguments must be greater than -2")
    K = Kneser(a.base, a.digits, verbose=True)
    _, bits = K.iterate()
    show = max(5, int(bits * math.log10(2)) - 2)
    for z in a.sexp or ["-0.5", "0.5"]:
        print(f"sexp({z}) = {K.ctx.nstr(K.sexp(K.ctx.mpmathify(z)), show)}")
    for z in a.slog:
        print(f"slog({z}) = {K.ctx.nstr(K.slog(K.ctx.mpmathify(z)), show)}")


if __name__ == "__main__":
    main()
