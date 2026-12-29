# A modified intuitive method that converges

A superlogarithm to base b is a function with slog(b^z) = slog(z) + 1 and slog(1) = 0. Inserting a power series into this equation gives infinitely
many linear equations for its infinitely many coefficients. In matrix form this is a system with an infinite matrix, essentially the Carleman matrix of b^z minus
the identity. This directory is about how to cut this system to a finite one such that the solutions provably converge, and to which superlogarithm.

| | Original methods | Modified method |
|---|---|---|
| Finite system | the first N equations for the first N unknowns | the first K equations for M ≥ C·K unknowns, C a constant |
| Solution | the solution of the square system | among the many solutions the one with the smallest norm |
| Due to | Peter Walker (1991, for b = e) and Andrew Robbins (2005); accelerated by Jay D. Fox (2007) | introduced here, for the sake of the proof |
| Convergence to Kneser's superlogarithm | **open** | proved for all b > e^(1/e) ≈ 1.4447 |

The original methods and Fox's acceleration are explained in [`jaydfox`](../jaydfox/README.md).

| Path | Content |
|---|---|
| `text` | `minimal-norm-convergence.pdf`: article with the proofs (draft) |
| [`lean`](lean/README.md) | Lean 4 proofs of the theorems of the article, and of the divergence of the original method at real fixed points |
| `code/minnorm.py` | the modified method, and a comparison with Kneser's function and with the original methods |

## The method

Let p be the fixed point of b^z in the upper half plane, λ = p·ln b and σ = Re(2πi/log λ) > 0. The unknowns are the Taylor coefficients q₁, q₂, … at 0 of

* q = slog up to a constant (without acceleration), or
* q = slog − s up to a constant, with s(z) = log(p−z)/log λ + log(p̄−z)/log λ̄, the logarithmic singularities of slog (with Fox's acceleration).

Take the first K equations for q₁, …, q_M, and of all solutions the one for which

> |q₁|²·|p|²·1^(2β) + |q₂|²·|p|⁴·2^(2β) + … + |q_M|²·|p|^(2M)·M^(2β)

is smallest. This is computed from a linear system of size K. The number β is chosen in advance: between ½ − σ and ½ + σ, and without acceleration also less than ½. For b ≥ e^(π/2) ≈ 4.81 the
equations are obtained by comparing coefficients at another point w₀ instead of 0.

## What is proved

For exact arithmetic:

1. **The infinite system determines Kneser's function**, all b > e^(1/e). The infinite system has many solutions, but only one for which the infinite sum of the above form is finite. It
   belongs to Kneser's superlogarithm.
2. **The modified method converges to Kneser's superlogarithm** for K → ∞, all b > e^(1/e), with and without acceleration, if M ≥ C·K. The constant C depends on b, β and w₀ and is not known explicitly.
   The proof gives no speed of convergence.
3. **Original methods**, e^(1/e) < b < e^(π/2): *if* the above sums stay bounded for N → ∞, then the solutions converge to Kneser's superlogarithm.

Not proved is that the sums stay bounded for the original methods. Numerically they do, for b = 2, e, 4 and N up to 160.

The additional unknowns are what makes the proof work: with them the first K equations have a solution that is not much larger than Kneser's function itself. With as many unknowns as equations there is no such choice.

Statements 1 to 3 are proved in Lean 4, see [`lean`](lean/README.md). The numerical observations are not. The article is a draft and has not been refereed or checked by another person.

## Program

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
