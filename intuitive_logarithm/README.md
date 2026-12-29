# The intuitive method does not converge for f(x) = bx

The intuitive method of Walker and Robbins computes an Abel function α(f(x)) = α(x) + 1 from the first n of infinitely many linear equations with n unknowns, for n → ∞.
In 2010 the article "The Intuitive Logarithm" ([arXiv:1008.1409](https://arxiv.org/abs/1008.1409), versions 1 and 2) claimed that for f(x) = bx the result is the logarithm to base b. This is false. This directory contains the draft of version 3, which proves the opposite.

| Path | Content |
|---|---|
| `text` | `intuitive-logarithm.pdf`: the article (draft, not refereed, not yet on arXiv) |
| `code/linear.py` | exact checks of the formulas for bx, and the size of the oscillation |
| `code/exponential.py` | the truncated systems of b^z for 1 < b < e^(1/e), compared with the formula of the article |
| `code/figures.py` | the figures of the article |

## What is proved

For b > 0, b ≠ 1, and every development point s ≠ 0:

1. The solutions of the truncated systems oscillate around log_b forever, with period 1 in log_b n. The oscillation is given explicitly by the values Γ(2πik/ln b).
2. They converge at a point only if the logarithm there is an integer. Every coefficient diverges.
3. A logarithmic mean of the solutions converges to log_b.

For functions with an attracting real fixed point of positive multiplier, under a condition on the domain, there is the same kind of oscillation around the regular Abel function.
This includes b^z with 1 < b < e^(1/e), developed at any real point below the smaller fixed point.

The divergence itself is also proved in Lean, for attracting fixed points with any multiplier: see [`infinite_matrices/lean`](../infinite_matrices/lean/README.md#divergence-of-the-intuitive-method).
Not checked in Lean are the formulas for the oscillation, the divergence of the single coefficients and the logarithmic mean. The proofs have not been checked by another person.

For b near 1 the oscillation is hard to see: for b = 1/2 the first coefficient varies only by a factor 1 ± 10⁻⁵.

## What is not proved

For b^z with b > e^(1/e), for example e^z, the convergence of the intuitive method remains open. The reason for the divergence, a real fixed point, is missing there. See [`infinite_matrices`](../infinite_matrices/README.md).

## Programs

`python3 linear.py` needs `mpmath`, `exponential.py` also `python-flint`, `figures.py` also `matplotlib`.
