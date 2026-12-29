"""Common parts of the verification scripts (base e)."""
import os
import numpy as np
from flint import acb, acb_mat, arb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))


def hi(x):
    u = float(arb(x).upper()); return u + abs(u) * 1e-15 + 1e-300
def lo(x):
    u = float(arb(x).lower()); return u - abs(u) * 1e-15 - 1e-300


def dot(a, b):
    r = acb(0)
    for x, y in zip(a, b): r += x * y
    return r


def sup(it):
    """maximum; refuses undefined values"""
    r = None
    for x in it:
        x = arb(x)
        if not x.is_finite(): raise SystemExit("FAILED: undefined value")
        r = x if r is None else r.max(x)
    return r


def norm_inf(M):
    return sup(sum((abs(M[i, j]) for j in range(M.ncols())), arb(0)) for i in range(M.nrows()))


def fixed_point():
    """p = e^p, Im p>0: Newton, then a ball verified by Rouche/Brouwer.
    log maps the ball |z-p0|<=r into itself if |log p0-p0|+r/(|p0|-r)<=r."""
    p = acb(0.3181315052047641, 1.3372357014306895)
    for _ in range(8):
        p = acb(p.mid()); p = p - (p.exp() - p) / (p.exp() - 1)
    p = acb(p.mid()); r = arb(2)**(-ctx.prec + 12)
    if not abs(p.log() - p) + r / (abs(p) - r) <= r: raise SystemExit("fixed point")
    return acb(arb(p.real.mid(), r), arb(p.imag.mid(), r))


def nodes(A, N):
    """Gauss-Legendre nodes on [-A,A], increasing, exactly symmetric."""
    x, w = [], []
    for k in range(N // 2):
        a, b = arb.legendre_p_root(N, k, weight=True); x.append(a * A); w.append(b * A)
    return [-t for t in x] + x[::-1], w + w[::-1]


def kap_series(z, A, p, K):
    """Taylor coefficients at z of the contribution of the horizontal sides."""
    i = acb(0, 1); t = 1 / (2 * acb.pi() * i); a = i * A
    # K = p(1/2 - t' [log(1-a+z)-log(1+a-z)]) + conj, t' = i/(2 pi) = -t
    f = i / (2 * acb.pi())
    cu = [acb(0.5) - f * ((1 - a + z) / (1 + a - z)).log()]
    cd = [acb(0.5) - f * ((1 - a - z) / (1 + a + z)).log()]
    u1, u2, u3, u4 = 1 / (1 - a + z), 1 / (1 + a - z), 1 / (1 - a - z), 1 / (1 + a + z)
    q1, q2, q3, q4 = u1, u2, u3, u4
    for k in range(1, K):
        sg = 1 if k % 2 else -1                    # d/dz log(1-a+z): (-1)^(k-1) u^k/k
        cu.append(-f * (sg * q1 + q2) / k)         # -log(1+a-z): + u^k/k
        cd.append(-f * (-q3 - sg * q4) / k)
        q1 *= u1; q2 *= u2; q3 *= u3; q4 *= u4
    return [p * a_ + p.conjugate() * b_ for a_, b_ in zip(cu, cd)]


def cauchy_kernels(A, y, w, p):
    N = len(y); tp = 2 * arb.pi()
    R = [None] * N; S = [None] * N
    ww = [t / tp for t in w]
    for n in range(N // 2):
        R[n] = [ww[m] / acb(1, y[m] - y[n]) for m in range(N)]
        S[n] = [ww[m] / acb(1, y[n] - y[m]) for m in range(N)]
        R[N - 1 - n] = [z.conjugate() for z in reversed(R[n])]
        S[N - 1 - n] = [z.conjugate() for z in reversed(S[n])]
    K = [kap_series(acb(0, y[n]), A, p, 1)[0] for n in range(N)]
    return R, S, K


def fit2(z):
    e = arb(1).exp()
    s2 = ((z - arb("2.51")).exp() - arb("0.6") + arb("0.08") * (z + 1)).exp()
    return (2 + z).log() + (1 + z) * (1 + z / 2 * ((z - 1) * s2).exp() * (e - 2 + (arb(4) / 3).log()) - arb(2).log())


def fit3(z):
    return arb("0.6") * fit2(z) + arb("0.4") * fit2(z + 1).log()


# ------------------------------------------------------------------ numpy
def setup_np(A, N):
    x, w = np.polynomial.legendre.leggauss(N); y = A * x; w = A * w
    p = 0.3181315052047641 + 1.3372357014306895j
    D = 1j * (y[None] - y[:, None]); z = 1j * y
    R = w / (2 * np.pi) / (1 + D); S = w / (2 * np.pi) / (1 - D)
    f = 1j / (2 * np.pi)
    K = p * (.5 - f * np.log((1 - 1j * A + z) / (1 + 1j * A - z))) \
        + p.conjugate() * (.5 - f * np.log((1 - 1j * A - z) / (1 + 1j * A + z)))
    return y, w, p, R, S, K


def fit3_np(z):
    def f2(z):
        s2 = np.exp(np.exp(z - 2.51) - .6 + .08 * (z + 1))
        return np.log(2 + z) + (1 + z) * (1 + z / 2 * np.exp((z - 1) * s2) * (np.e - 2 + np.log(4 / 3)) - np.log(2))
    return .6 * f2(z) + .4 * np.log(f2(z + 1))


def start_np(y, p):
    return np.where(abs(y) < 3, fit3_np(1j * np.where(abs(y) < 3, y, 0)), np.where(y > 0, p, p.conjugate()))


def iterate_np(A, N, order, omega, steps):
    y, w, p, R, S, K = setup_np(A, N); E = start_np(y, p)
    for _ in range(steps):
        if order == "parallel":
            E = (1 - omega) * E + omega * (R @ np.exp(E) + S @ np.log(E) + K)
        else:
            G, H = np.exp(E), np.log(E)
            for n in range(N // 2, N):
                v = R[n] @ G + S[n] @ H + K[n]; m = N - 1 - n
                E[n], G[n], H[n] = v, np.exp(v), np.log(v)
                E[m], G[m], H[m] = v.conjugate(), G[n].conjugate(), H[n].conjugate()
    return y, w, p, R, S, K, E


# ------------------------------------------------------------------ curve
class Curve:
    """The explicit function F(z), |Re z|<1, given by the Cauchy sum with height
    A1=30 and N1=1200 nodes and the stored values E1.  Its values E1 are found
    numerically and rounded; nothing is assumed about their accuracy."""
    A1, N1 = 30, 1200

    def __init__(self):
        self.file = os.path.join(HERE, "curve.txt")
        if not os.path.exists(self.file): self._compute()
        old = ctx.prec; ctx.prec = 160
        L = [l.split() for l in open(self.file)]
        up = [acb(arb(a), arb(b)) for a, b in L]; self.E1 = [z.conjugate() for z in reversed(up)] + up
        self.p = fixed_point(); self.y, w = nodes(self.A1, self.N1)
        tp = 2 * arb.pi(); self.w = [t / tp for t in w]
        self.g = [self.w[m] * self.E1[m].exp() for m in range(self.N1)]
        self.h = [self.w[m] * self.E1[m].log() for m in range(self.N1)]
        self.W = arb(0)                            # see taylor
        ctx.prec = old

    def taylor(self, zs, K):
        """Taylor coefficients 0..K-1 of F at the points zs.

        self.W is set to a bound for all zs: if |Re z|<=0.09 and |Im z|<=A1-1,
        all denominators have absolute value >=0.91, so for every k>=1 the k-th
        coefficient is at most W*1.1^k, W being the sum of |weight|/|denominator|^2."""
        out = []
        iy = [acb(0, t) for t in self.y]
        for z in zs:
            u = [1 / (1 + a - z) for a in iy]; v = [1 / (1 - a + z) for a in iy]
            self.W = self.W.max(sum((abs(a) * abs(b)**2 for a, b in zip(self.g, u)), arb(0))
                                + sum((abs(a) * abs(b)**2 for a, b in zip(self.h, v)), arb(0))
                                + 2 * abs(self.p) / arb.pi())
            pu = [a * b for a, b in zip(self.g, u)]; pv = [a * b for a, b in zip(self.h, v)]
            ks = kap_series(z, self.A1, self.p, K); r = []
            for k in range(K):
                if k: pu = [a * b for a, b in zip(pu, u)]; pv = [-a * b for a, b in zip(pv, v)]
                r.append(sum(pu, acb(0)) + sum(pv, acb(0)) + ks[k])
            out.append(r)
        return out

    def _compute(self):
        """E1: numpy iteration (centre->outside, A=30), then refinement."""
        A, N = self.A1, self.N1
        y, w, p, R, S, K, E = iterate_np(A, N, "centre", 1, 45)
        M = R * np.exp(E) + S / E
        U, sv, Vh = np.linalg.svd(np.eye(N) - M)
        inv = (Vh[:-1].conj().T / sv[:-1]) @ U[:, :-1].conj().T    # leaves out the shift direction
        old = ctx.prec; ctx.prec = 160
        P = fixed_point(); yy, ww = nodes(A, N); Ra, Sa, Ka = cauchy_kernels(A, yy, ww, P)
        E = [acb(z.real, z.imag) for z in E]
        for it in range(4):
            G = [z.exp() for z in E]; H = [z.log() for z in E]
            r = [dot(Ra[n], G) + dot(Sa[n], H) + Ka[n] - E[n] for n in range(N)]
            m = max(float(abs(z).mid()) for z in r)
            print("curve: residual", m, flush=True)
            sc = m if m > 0 else 1
            d = sc * (inv @ np.array([complex(z / sc) for z in r]))
            E = [acb((E[n] + acb(d[n].real, d[n].imag)).mid()) for n in range(N)]
        with open(self.file, "w") as f:
            for n in range(N // 2, N):
                z = (E[n] + E[N - 1 - n].conjugate()) / 2
                f.write(f"{z.real.mid().str(34, radius=False)} {z.imag.mid().str(34, radius=False)}\n")
        ctx.prec = old

    def settle(self, A, N, order, omega):
        """s such that the numpy iteration settles at F(s+i y_n) (a guess)."""
        y, w, p, R, S, K, E = iterate_np(A, N, order, omega, 14 if order == "centre" else (60 if A > 12 else 30))
        val = float((sum(w / (2 * np.pi) * (np.exp(E) / (1 + 1j * y) + np.log(E) / (1 - 1j * y)))
                     + 2 * (p * (.5 - 1j / (2 * np.pi) * np.log((1 - 1j * A) / (1 + 1j * A)))).real).real)
        s = 0.0
        for _ in range(8):
            a = self.taylor([acb(repr(s))], 2)[0]
            s -= (float(a[0].real) - val) / float(a[1].real)
        return s
