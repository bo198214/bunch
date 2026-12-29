"""The figures of the article ../text/intuitive-method-divergence.pdf. Needs mpmath, python-flint and matplotlib."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mpmath import mp, mpf, mpc, log, polyval
from divergence_log import coefficient, coefficient_limit
from divergence_slog import Base, columns, solution

plt.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm", "font.size": 9, "axes.edgecolor": "#666666",
                     "xtick.color": "#666666", "ytick.color": "#666666", "axes.labelcolor": "#191919", "pdf.fonttype": 42,
                     "axes.spines.top": False, "axes.spines.right": False, "axes.grid": True, "axes.axisbelow": True,
                     "grid.color": "#e7e7e7", "grid.linewidth": .6})
C = ["#257de0", "#d9622b", "#1a9a78"]


def grid(lo, hi, per):
    return sorted({round(lo * (hi / lo) ** (i / per)) for i in range(per + 1)})


def oscillation(path):
    mp.dps = 30
    fig, ax = plt.subplots(1, 2, figsize=(6.3, 2.7), sharey=True)

    def norm(n, m, b):
        return float((-1) ** (m - 1) * m * log(b) * coefficient(n, m, b))
    b = mpf(1) / 10
    ns = grid(3, 10**5, 260)
    ax[0].plot(ns, [norm(n, 1, b) for n in ns], color=C[0], lw=1.6)
    ax[0].set_title("$b=1/10$, coefficient of $x$", fontsize=9)
    b = mpf(1) / 2
    for i, (m, ls) in enumerate(((1, "-"), (10, "--"), (40, "-"))):
        ns = grid(max(3, 2 * m), 10**5, 320)
        ax[1].plot(ns, [norm(n, m, b) for n in ns], color=C[i], lw=1.6 if i != 1 else 1.4, ls=ls, label=f"$x^{{{m}}}$")
    ax[1].set_title("$b=1/2$, coefficients of $x$, $x^{10}$, $x^{40}$", fontsize=9)
    for a in ax:
        a.set_xscale("log"); a.set_xlabel("$n$"); a.set_xlim(2.5, 10**5); a.set_ylim(0, 2)
        a.axhline(1, color="#666666", lw=.8, zorder=1)
    ax[0].set_ylabel("coefficient / that of $\\log_b$")
    h, l = ax[1].get_legend_handles_labels()
    fig.legend(h, l, frameon=False, loc="lower right", bbox_to_anchor=(.95, 0), ncol=3, handlelength=2.4)
    fig.tight_layout(rect=(0, .08, 1, 1)); fig.savefig(path); plt.close(fig)


def exponential(path):
    mp.dps = 50
    fig, ax = plt.subplots(1, 2, figsize=(6.3, 2.5))
    z, Ns = mpf(1) / 2, grid(10, 180, 26)
    for a, b in zip(ax, ("1.05", "1.1")):
        B, cols = Base(b), columns(b, "0", Ns[-1])
        reg = B.regular(z)
        d = [float(polyval(solution(cols, N)[::-1] + [0], z) - reg) for N in Ns]
        xs = [10 * 18.0 ** (i / 200) for i in range(201)]
        a.plot(xs, [float(mpc(B.periodic(z, x)).real) for x in xs], color=C[0], lw=1.6, label="formula (no fit)")
        a.plot(Ns, d, "o", color=C[1], ms=4, mec="white", mew=.5, label="truncated system")
        a.axhline(0, color="#666666", lw=.8, zorder=1)
        a.set_xscale("log"); a.set_xticks([10, 20, 50, 100, 200], ["10", "20", "50", "100", "200"]); a.minorticks_off()
        a.set_xlabel("$n$"); a.set_title(f"$f(z)={b}^z$", fontsize=9)
    ax[0].set_ylabel("deviation at $z=1/2$")
    h, l = ax[0].get_legend_handles_labels()
    fig.legend(h, l, frameon=False, loc="lower center", ncol=2)
    fig.tight_layout(rect=(0, .08, 1, 1)); fig.savefig(path); plt.close(fig)


if __name__ == "__main__":
    oscillation("../text/divergence-log.pdf")
    exponential("../text/divergence-slog.pdf")
