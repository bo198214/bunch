# The intuitive method: where it diverges, and a modification that converges

A superlogarithm to base b is a function with slog(b^z) = slog(z) + 1 and slog(1) = 0. Inserting a power series into this equation gives infinitely
many linear equations for its infinitely many coefficients. In matrix form this is a system with an infinite matrix, essentially the Carleman matrix of b^z minus
the identity. The intuitive method of Walker and Robbins takes the first N equations with the first N unknowns and lets N → ∞. The same can be done for f(z) = bz in place of b^z; then the result should be the logarithm to base b.
This directory is about when this converges, and how to cut the system such that the solutions provably converge.

| Function | Intuitive method (N equations, N unknowns) |
|---|---|
| **log**: f(z) = bz, b > 0, b ≠ 1 | **diverges**, for every development point ≠ 0 |
| **slog**: f(z) = b^z, 1 < b < e^(1/e) ≈ 1.4447 | **diverges**, for every real development point below the lower fixed point |
| **slog**: f(z) = e^z, development point 0 | **converges** to Kneser's superlogarithm near [0, 1], and gives Kneser's tetration on (−2, ∞); the polynomials do not converge on the whole disc up to the fixed points (proved, also in Lean) |
| **slog**: f(z) = b^z, other b > e^(1/e) | **open**; a modified method converges to Kneser's superlogarithm |

- [Divergence for log and slog](#divergence-for-log-and-slog)
- [Convergence for base e](#convergence-for-base-e)
- [A modified method that converges, for b > e^(1/e)](#a-modified-method-that-converges)
- [The same for the Julia equation, for b > e^(1/e)](#the-same-for-the-julia-equation)

## Files

| Path | Content |
|---|---|
| `text/intuitive-method-divergence.pdf` | article on the divergence for log and slog (draft) |
| `text/intuitive-method-convergence.pdf` | article on the convergence of the intuitive method for base e (draft; also in Lean, except for Fox's acceleration) |
| `text/minimal-norm-convergence.pdf` | article on the modified method (draft) |
| `text/minimal-norm-julia.pdf` | supplement: the modified method for the Julia equation (draft) |
| [`lean`](lean/README.md) | Lean 4 proofs of the divergence and of the theorems on the modified method, also for the Julia equation |
| [`lean-base-e`](lean-base-e/README.md) | Lean 4 proof that the intuitive method for base e converges near [0, 1], but not on the disc |
| `code/divergence_log.py` | log: exact checks of the formulas, size of the oscillation |
| `code/divergence_slog.py` | slog, 1 < b < e^(1/e): truncated systems compared with the formula |
| `code/divergence_figures.py` | the figures of the article on the divergence |
| `code/julia.py` | Paulsen's method: the truncated Julia equation without modification, for computing slog and sexp |
| `code/minnorm.py` | the modified method, and a comparison with Kneser's function and with the original methods |
| `code/minnorm_julia.py` | the modified method for the Julia equation, and the same comparison |

## Divergence for log and slog

Let p be the attracting fixed point and λ its multiplier: p = 0, λ = b for bz with b < 1, and p = b^p, λ = p·ln b for b^z.

1. **The solutions oscillate forever** around the regular Abel function at p, that is around the logarithm and the regular superlogarithm. The period is 1 in log_λ N, and the oscillation is given explicitly by
   the values Γ(2πik/ln λ). At a point they converge only if the regular Abel function, normalized to 0 at the development point, is an integer there.
2. **It is easy to overlook.** For log with b = 1/2 the first coefficient varies only by a factor 1 ± 10⁻⁵, for slog with b = √2 the values by about 10⁻¹¹.
3. **A logarithmic mean converges** to the logarithm and to the regular superlogarithm.
4. **Other fixed points.** The method diverges for every nonconstant f that maps a closed disc around the development point analytically into its interior, if the fixed point there is not the development point. The multiplier can be positive, negative, complex or 0.
   For repelling fixed points the same holds if the inverse function has this property. This covers bz with b > 1.

The divergence, including point 4, is [proved in Lean](lean/README.md#divergence-of-the-intuitive-method). Not checked in Lean are the formulas for the oscillation, the divergence of the single coefficients and the logarithmic mean.

The case of the logarithm is also published as [The Intuitive Logarithm Does Not Converge](https://arxiv.org/abs/1008.1409v3) (arXiv:1008.1409, version 3). Versions 1 and 2, "The Intuitive Logarithm", claimed convergence for bz. This is wrong; both articles explain the error.

For b > e^(1/e) this reason for divergence is missing, since b^z has no real fixed point.

The programs need `mpmath`, for slog also `python-flint`, and for the figures `matplotlib`.

## Convergence for base e

For b = e and development point 0 the following is proved in [`text/intuitive-method-convergence.pdf`](text/intuitive-method-convergence.pdf):

1. For large N the N equations have exactly one solution. For N → ∞ the solutions converge to Kneser's superlogarithm, uniformly in a neighborhood of [0, 1], with and without Fox's acceleration.
2. So the method gives Kneser's tetration at all real heights > −2: continued from [0, 1] with slog(e^x) = slog(x) + 1, the solutions converge uniformly on the whole real axis to Kneser's superlogarithm, and the inverse functions converge to Kneser's tetration, uniformly on each compact subset of (−2, ∞).
3. With and without the acceleration the polynomials themselves do not converge on the whole disc |z| < |p|, p the fixed point of e^z. Their maximum on |z| = |p| grows exponentially. In computations this is not yet visible: with acceleration and N up to 1280 the error still decreases on the whole closed disc.

The method of proof is due to [Enes Unal](https://doi.org/10.5281/zenodo.25332789), who proved the same in December 2026 for Paulsen's truncated Julia equation, with a [Lean formalization](https://github.com/enesunal/finite-julia-tetration). The two systems are of the same kind: with g(z) = ∑ g_j z^j
the coefficients of e^(kz) g(e^z) − g(z) are ∑_j ((j+k)^i/i! − δ_ij) g_j, with k = 0 for the intuitive method and k = −1 for the Julia equation. The proof for k = 0 uses his construction of two conformal charts, which exists only for base e. So for other bases the convergence is open.

Without acceleration all three statements are also proved in Lean 4, see [`lean-base-e`](lean-base-e/README.md). That project uses Enes Unal's Lean project as a dependency. The statements with Fox's acceleration are proved only in the article, which is a draft that nobody has checked independently.

## A modified method that converges

This part is about bases b > e^(1/e).

| | Original methods | Modified method |
|---|---|---|
| Finite system | the first N equations for the first N unknowns | the first K equations for M ≥ C·K unknowns, C a constant |
| Solution | the solution of the square system | among the many solutions the one with the smallest norm |
| Due to | Peter Walker (1991, for b = e) and Andrew Robbins (2005); accelerated by Jay D. Fox (2007) | introduced here, for the sake of the proof |
| Convergence to Kneser's superlogarithm | near [0, 1] for b = e (see above), otherwise **open** | proved for all b > e^(1/e) ≈ 1.4447 |

The original methods and Fox's acceleration are explained in [`jaydfox`](../jaydfox/README.md).

### The method

Let p be the fixed point of b^z in the upper half plane, λ = p·ln b and σ = Re(2πi/log λ) > 0. The unknowns are the Taylor coefficients q₁, q₂, … at 0 of

* q = slog up to a constant (without acceleration), or
* q = slog − s up to a constant, with s(z) = log(p−z)/log λ + log(p̄−z)/log λ̄, the logarithmic singularities of slog (with Fox's acceleration).

Take the first K equations for q₁, …, q_M, and of all solutions the one for which

> |q₁|²·|p|²·1^(2β) + |q₂|²·|p|⁴·2^(2β) + … + |q_M|²·|p|^(2M)·M^(2β)

is smallest. This is computed from a linear system of size K. The number β is chosen in advance: between ½ − σ and ½ + σ, and without acceleration also less than ½. For b ≥ e^(π/2) ≈ 4.81 the
equations are obtained by comparing coefficients at another point w₀ instead of 0.

### What is proved

For exact arithmetic:

1. **The infinite system determines Kneser's function**, all b > e^(1/e). The infinite system has many solutions, but only one for which the infinite sum of the above form is finite. It
   belongs to Kneser's superlogarithm.
2. **The modified method converges to Kneser's superlogarithm** for K → ∞, all b > e^(1/e), with and without acceleration, if M ≥ C·K. The constant C depends on b, β and w₀ and is not known explicitly.
   The proof gives no speed of convergence.
3. **Original methods**, e^(1/e) < b < e^(π/2): *if* the above sums stay bounded for N → ∞, then the solutions converge to Kneser's superlogarithm.

Numerically the sums stay bounded for b = 2, e, 4 and N up to 160. But for b = e they do not stay bounded, with or without acceleration, for N → ∞ (see [above](#convergence-for-base-e)), so statement 3 says nothing there. For the other cases it is open.

The additional unknowns are what makes the proof work: with them the first K equations have a solution that is not much larger than Kneser's function itself. With as many unknowns as equations there is no such choice.

Statements 1 to 3 are proved in Lean 4, see [`lean`](lean/README.md). The numerical observations are not. The articles are drafts and have not been refereed or checked by another person.

### Program

Needs Python 3.9 or later and `mpmath` (`gmpy2` is optional and makes it faster). It uses `jaydfox/code/slog.py` and `levenstein/code/fatou.py`, so keep the directories of the repository together.

```
$ python3 code/minnorm.py e -s 0.5
largest distance to Kneser's slog on [0,1], base e, M = 2 K
K=  5  s=0.5: 1.4e-05 (norm 0.040244)  N=M=K: 9.9e-07
K= 10  s=0.5: 1.1e-07 (norm 0.040325)  N=M=K: 3.4e-09
K= 20  s=0.5: 2.8e-09 (norm 0.040326)  N=M=K: 2.9e-11
K= 40  s=0.5: 7.6e-11 (norm 0.040326)  N=M=K: 3.1e-13
sigma = 4.447, w0 = 0.0
```

`-s` is β. The columns give the largest distance to Kneser's superlogarithm on [0, 1], the square root of the minimal sum, and the distance for the original method with K equations and K unknowns.
Without acceleration:

```
$ python3 code/minnorm.py e --plain -s 0
largest distance to Kneser's slog on [0,1], base e, M = 2 K
K=  5  s=0: 1.5e-03 (norm 1.380821)  N=M=K: 6.3e-04
K= 10  s=0: 4.3e-04 (norm 1.409981)  N=M=K: 9.2e-05
K= 20  s=0: 6.5e-05 (norm 1.438367)  N=M=K: 8.5e-06
K= 40  s=0: 9.6e-06 (norm 1.454604)  N=M=K: 7.9e-07
sigma = 4.447, w0 = 0.0
```

| Option | Meaning |
|---|---|
| `-K 40` | largest number of equations |
| `--ratio 2` | M/K. The default 2 is a guess, since C is not known |
| `-s 0.5` | β; can be repeated |
| `--plain` | without acceleration |
| `--w0 -0.4` | the point w₀, between −\|p\| and Re p |

The modified method is of theoretical interest. For computing, the original with acceleration is usually more accurate at the same size, and `levenstein/code/fatou.py` is better than both.

In Python:

```python
from minnorm import MinNorm

S = MinNorm(2, K=40)      # also M=..., s=..., w0=..., accelerated=False
S.sexp(0.5)               # 1.458781816036…
S.slog(3)                 # 1.627140789128…
```

## The same for the Julia equation

If slog(b^z) = slog(z) + 1, then j = 1/slog' satisfies Julia's equation j(b^z) = ln(b)·b^z·j(z). William Paulsen ([2016](https://doi.org/10.11568/kjm.2016.24.1.81), pp. 86–87, for b = e) sets j(0) = 1, solves the first N equations for N Taylor coefficients of j
and gets slog by integrating 1/j. He observed numerically that this seems to converge.

The modified method works here, too: the first K equations for M ≥ C·K unknowns, and the solution with the smallest sum |j₁|²·|p|²·1^(2β) + |j₂|²·|p|⁴·2^(2β) + …, now with β between 3/2 − σ and 3/2 + σ. β = 3/2 is possible for every base.
Proved in [`text/minimal-norm-julia.pdf`](text/minimal-norm-julia.pdf), for exact arithmetic:

1. **The infinite system determines Kneser's function**, all b > e^(1/e): only one solution with j(0) = 1 has a finite infinite sum of this form, and it belongs to Kneser's superlogarithm.
2. **The modified method converges to Kneser's superlogarithm** for K → ∞, all b > e^(1/e), if M ≥ C·K. C is not known explicitly, and there is no speed of convergence.
3. **Paulsen's square systems**, e^(1/e) < b < e^(π/2): *if* these sums stay bounded for N → ∞, then the solutions converge to Kneser's superlogarithm. Numerically they seem to, for b = 2, e, 4 and N up to 160. For b = e they do not in the long run, by the following result, so statement 3 says nothing there. For b ≠ e it is open.

**Paulsen's method for b = e.** [Enes Unal](https://doi.org/10.5281/zenodo.25332789) proved, also [in Lean](https://github.com/enesunal/finite-julia-tetration), that Paulsen's solutions converge to the one of Kneser's superlogarithm in a neighborhood of [0, 1], and that no subsequence converges on the whole disc |z| < |p|, where their maximum grows exponentially.
We have read his text except for the details of the charts, and have not rebuilt the Lean proof. For other bases the convergence of Paulsen's method is open.

Statements 1 to 3 are [proved in Lean](lean/README.md#the-same-for-the-julia-equation). The numerical observations are not. The article has not been checked by another person.

```
$ python3 code/minnorm_julia.py e
largest distance to Kneser's slog on [w0,b^w0], base e, M = 2 K
K=  5  s=1.5: 1.2e-04 (norm 4.098836)  N=M=K: 5.3e-06 (norm 4.240118)
K= 10  s=1.5: 3.7e-07 (norm 4.279161)  N=M=K: 1.4e-08 (norm 4.279213)
K= 20  s=1.5: 5.9e-09 (norm 4.279216)  N=M=K: 4.6e-11 (norm 4.279218)
K= 40  s=1.5: 2.0e-10 (norm 4.279218)  N=M=K: 5.0e-13 (norm 4.279218)
sigma = 4.447, w0 = 0.0
```

The options `-K`, `--ratio`, `-s` and `--w0` are those of `minnorm.py`. In Python: `MinNormJulia(2, K=40).slog(0.5)`.

### Paulsen's method as a program

For computing use `code/julia.py`, the method without the modification: N equations, N unknowns.

```
$ python3 code/julia.py 2 --sexp 0.5 --slog 3
fixed point p = (0.82467855 + 1.5674321j), x0 = 0.0, N = 40
slog changes by 5.9e-13 from N = 20 to N = 40
sexp(0.5) = 1.45878181603642
slog(3) = 1.62714078912815
```

The options are `-N` (number of equations, default 40), `--x0` (development point, a real number or `mid` for Re p, default 0), `--sexp`, `--slog` and `--table`. The change from N/2 to N is an indication of the error, not a bound. In Python: `from julia import Julia`,
then `Julia(2, N=40).sexp(0.5)`.

**How fast it converges** is a numerical observation, not a theorem. `--table` gives the largest distance to Kneser's superlogarithm on [0, 1]:

| Base | N = 10 | N = 20 | N = 40 | N = 80 | N = 160 | Abel equation, N = 80 | with Fox's acceleration, N = 80 |
|---|---|---|---|---|---|---|---|
| 1.5 | 4e-12 | 2e-17 | 1e-23 | 4e-31 | | 1e-15 | 3e-31 |
| 2 | 7e-10 | 6e-13 | 1e-15 | 2e-18 | 4e-21 | 2e-9 | 1e-18 |
| e | 2e-8 | 5e-11 | 5e-13 | 3e-15 | 3e-17 | 5e-8 | 2e-15 |
| 4 | 6e-8 | 9e-10 | 2e-11 | 3e-13 | | 5e-7 | 2e-13 |
| 10 | 1e-6 | 2e-8 | 1e-9 | 5e-11 | | 7e-6 | 3e-11 |
| 100 | 5e-5 | 1e-6 | 8e-8 | 7e-9 | | 7e-5 | 4e-9 |

So it is much better than the Abel equation without acceleration, and about as good as with Fox's, though nothing about the singularities is put in. The error decreases like a power of N, not geometrically: for b = e doubling N
divides it by about 100, for b = 100 by about 10. `levenstein/code/fatou.py` is better for many digits.
