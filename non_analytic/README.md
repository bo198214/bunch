# The change of base and the 2sinh method are nowhere analytic

Two methods reduce the superlogarithm of b^x to a function whose iteration is known:

* **Change of base** (Lévy, Walker, Fox): μ(x) = lim log_a^[n](exp_b^[n](x)) for 1 < a < b, and slog_b = slog_a ∘ μ.
* **The 2sinh method** (tommy1729, Paulsen): slog(x) = lim α(exp^[n](x)) − n with the regular Abel function α of 2 sinh at 0.

Both are described in the section "Reduction to known iteration" of the [overview paper](../overview/main.pdf). The results are infinitely differentiable. Here it is proved that they are
**real analytic at no point**. So they also differ from Kneser's superlogarithm by more than a constant.

| Path | Content |
|---|---|
| `text/nowhere-analytic.pdf` | the proof, with remarks on the literature |
| [`lean`](lean/README.md) | the proof in Lean 4; its README says what is checked there and what is not |
| `code/taylor_growth.py` | numerical check: growth of the Taylor coefficients. Needs Python 3 and `mpmath`, runs about 15 seconds |

The proof also covers Paulsen's version of the 2sinh method for all bases b > e^(1/e), the variants e^x − e^(−qx) with q > 0, and the inverse functions (superexponentials).
It does not cover Nixon's β method.

It is not clear whether the result is new for Walker's function: a post in the [Tetration Forum](https://tetrationforum.org/showthread.php?tid=1286) mentions a paper with a proof, which we did not find.
