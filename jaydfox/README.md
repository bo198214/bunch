# Fox's accelerated system for the superlogarithm

This directory computes tetration to real heights for a real base b > e^(1/e) ≈ 1.4447:

* **slog_b(z)**, the superlogarithm: slog_b(b^z) = slog_b(z) + 1 and slog_b(1) = 0. It is an Abel function of z ↦ b^z.
* **sexp_b(x)**, its inverse, the superexponential or tetration: sexp_b(0) = 1 and sexp_b(x+1) = b^sexp_b(x).

The method solves one system of linear equations for the Taylor coefficients of slog_b. It is due to Jay D. Fox (jaydfox on
the Tetration Forum), who published it for b = e in [2007](https://tetrationforum.org/showthread.php?tid=63) and returned to it in
[2019](https://tetrationforum.org/showthread.php?tid=1203). The program here is a new implementation, and the extension to other bases
is not his. In the [overview paper](../overview/main.pdf) the method is in the section "Acceleration by the logarithmic singularities".

| File | Content |
|---|---|
| `code/slog.py` | the method, with and without the acceleration, and a comparison with Kneser's function |
| `code/minnorm.py` | a variant for which convergence is proved, see [below](#what-is-proved) |
| `code/check.py` | checks of `slog.py`, about a minute |
| `text` | `jaydfox-convergence.pdf`: article on the convergence (draft) |

## Using the program

You need Python 3.9 or later and `mpmath`; `gmpy2` is optional and makes the program faster.

```
pip install mpmath gmpy2
```

On the command line, in the directory `jaydfox`:

```
$ python3 code/slog.py 2 --sexp 0.5 --slog 3
fixed point p = (0.82467855 + 1.5674321j), x0 = 0.0, N = 80
slog changes by 8.6e-16 from N = 40 to N = 80
sexp(0.5) = 1.4587818160364217
slog(3) = 1.62714078912815097
```

The first argument is the base, a number or `e`. `--sexp` and `--slog` can be repeated. The second line of the output compares the result with that
of half the size. This is an indication of the error, not a bound. The number of printed digits is chosen from it, and the last ones can be wrong.

| Option | Meaning |
|---|---|
| `-N 160` | number of equations, default 80 |
| `--x0 mid` | development point: a real number, or `mid` for the real part of the fixed point p; default 0 |
| `--plain` | without the acceleration |
| `--table` | distance to Kneser's function for N = 10, 20, 40, … up to `-N` |

In Python:

```python
from slog import Slog

S = Slog(2, N=80)     # solves the system; a number, a string such as "1.5", or "e"
S.sexp(0.5)           # 1.45878181603642169…
S.slog(16)            # 3.0
S.slog(0.3 + 0.6j)    # complex arguments, for slog only
```

`sexp` takes real x > −2. `slog` takes all real numbers. It takes a complex number if repeated application of b^z or of log_b moves it
into the disc around x0 that reaches to p.

## The method

**The plain system.** Write slog(z) = a₀ + a₁(z−x0) + a₂(z−x0)² + … and insert this into slog(b^z) − slog(z) = 1. Comparing the
coefficients of (z−x0)^n on both sides gives, for every n = 0, 1, 2, …, one linear equation in a₁, a₂, …. (a₀ cancels; it is fixed at the end by slog(1) = 0.) To solve
the infinite system one takes the first N equations and sets all a_m with m > N to 0. This is called the intuitive method.
For b = e it is due to Peter Walker ([1991](https://doi.org/10.1016/0022-247X(91)90029-Y), section 4, pp. 108–109), who already noted that the values seem to converge but that no proof is known. It was found again independently by Andrew Robbins
([2005](https://andydude.github.io/tetration/archives/tetration2/paper.html), [discussion in the Tetration Forum](https://tetrationforum.org/showthread.php?tid=3)). It converges slowly, because the
a_m that are set to 0 are not small enough.

**The acceleration.** How a_m behaves for large m is determined by the singularities of slog nearest to x0. These are expected at the complex fixed point p of b^z in the upper half plane
and at its conjugate p̄. With λ = p·ln b, the derivative of b^z at p, the function

> s(z) = log(p−z)/log λ + log(p̄−z)/log λ̄

has just the right singularities: b^z − p ≈ λ(z − p) near p, so log(p−z)/log λ increases by 1 when z is replaced by b^z. Fox therefore sets a_m for m > N not to 0 but to the
coefficients of s, which are known. These terms move to the right side of the equations, and N equations for N unknowns remain.

**What the program solves.** The right side of Fox's equations contains infinite sums. They disappear if one writes slog = s + q + constant. Then q is a polynomial of degree N, and the N equations
say that

> q(b^z) − q(z) = 1 + s(z) − s(b^z)

holds for the coefficients of (z−x0)^0, …, (z−x0)^(N−1). The matrix is that of the plain system. For x0 = 0 Fox's sums converge for b < e^(π/2) ≈ 4.81 only, and there both forms have
the same solution (`check.py` compares them). The form with q also makes sense for larger bases.

**Evaluation.** To compute slog(z), the program applies b^z or log_b to z until the point is as near to x0 as possible, evaluates s + q there and
corrects by the number of steps. sexp is computed from slog by Newton's method.

## How good is it?

Largest distance to Kneser's superlogarithm on [0, 1], which is one full period, for b = e and x0 = 0
(`python3 code/slog.py e --table`):

| N | plain | accelerated |
|---|---|---|
| 10 | 9·10⁻⁵ | 3·10⁻⁹ |
| 20 | 9·10⁻⁶ | 3·10⁻¹¹ |
| 40 | 8·10⁻⁷ | 3·10⁻¹³ |
| 80 | 5·10⁻⁸ | 2·10⁻¹⁵ |

Kneser's function is taken from [`levenstein/code/fatou.py`](../levenstein/README.md), which is accurate to about 33 digits.

The smaller the base, the better the method works. With N = 80, which takes about half a second:

| Base | x0 | plain | accelerated |
|---|---|---|---|
| 1.5 | 0 | 1·10⁻¹⁵ | 2·10⁻³¹ |
| 2 | 0 | 2·10⁻⁹ | 1·10⁻¹⁸ |
| e | 0 | 5·10⁻⁸ | 2·10⁻¹⁵ |
| 10 | 0 | 7·10⁻⁶ | 3·10⁻¹¹ |
| 100 | `mid` | 3·10⁻⁵ | 2·10⁻⁹ |

* **Bases near e^(1/e):** use `--x0 mid`. For b = 1.45 and N = 20 all digits of the comparison value are reached.
* **Large bases:** b = 1000 gives about 8 digits and b = 1000000 about 7 with N = 80 and `--x0 mid`.
* **More digits:** the time grows roughly like N³ (N = 200 takes less than ten seconds), while each doubling of N gains only about two digits for b = e. For
  many digits `fatou.py` is much better.
* **Not supported:** bases b ≤ e^(1/e), where the fixed points are real, and complex bases.

A small error in the functional equation does not mean an accurate value. For b = e and N = 80 the series satisfies slog(b^z) = slog(z) + 1 at z = 0.1 up to 10⁻⁹³, but
differs from Kneser's function by up to 2·10⁻¹⁵. The difference is nearly a periodic function of slog(z), which the functional equation cannot detect. Fox described this in 2019.

## What is proved

Let σ = Re(2πi/log λ), which is positive for all bases. The article in `text` proves, for exact arithmetic:

1. **The infinite system determines Kneser's function**, all b > e^(1/e). It has many solutions, but only one whose coefficients satisfy Σ |q_m|² |p|^(2m) m^(2β) < ∞, if
   β is between ½ − σ and ½ + σ. This solution belongs to Kneser's superlogarithm.
2. **Convergence with more unknowns than equations**, all b > e^(1/e). Take the first K equations for M ≥ C·K unknowns, and among the solutions the one for which the sum in item 1 is smallest.
   For K → ∞ this converges to Kneser's superlogarithm, with and (for β < ½) without the acceleration.
   This variant comes from the attempt at a proof. It is not due to Walker, Robbins or Fox, who all take as many equations as unknowns. The constant C is not known explicitly, and the proof gives no speed of convergence.
3. **The original square systems** of Fox, and without acceleration of Walker and Robbins, N equations for N unknowns, e^(1/e) < b < e^(π/2): if the sums in item 1 stay bounded for N → ∞, then the solutions converge to Kneser's superlogarithm.

**Not proved** is that the solutions of the square systems, that is the results of `slog.py`, stay bounded. So the convergence of the methods of Walker, Robbins and Fox themselves is open. Numerically the sums are not only bounded, but nearly
constant (b = 2, e, 4 and N up to 160).

`code/minnorm.py` computes the variant of item 2 with M = 2K, which is a guess for C, and compares it with Kneser's function and with Fox's system:

```
$ python3 code/minnorm.py e -s 0.5
largest distance to Kneser's slog on [0,1], base e, M = 2 K
K=  5  s=0.5: 1.4e-05 (norm 0.040244)  Fox, N=K: 9.9e-07
K= 10  s=0.5: 1.1e-07 (norm 0.040325)  Fox, N=K: 3.4e-09
K= 20  s=0.5: 2.8e-09 (norm 0.040326)  Fox, N=K: 2.9e-11
K= 40  s=0.5: 7.6e-11 (norm 0.040326)  Fox, N=K: 3.1e-13
```

(`-s` is β.) So the variant is useful for the theory; for computing, `slog.py` is better. The article is a draft that has not been refereed.

One more numerical observation. If slog is Kneser's function, slog − s still has a singularity of type
(z−p)^(2πi/log λ) at p. The error, fitted by a power N^(−r) for N from 32 to 152 and x0 = 0, has

| Base | σ | r plain | σ − 1 | r accelerated | 2σ − 2 |
|---|---|---|---|---|---|
| 1.8 | 6.49 | 5.7 | 5.5 | 11.2 | 11.0 |
| 2 | 5.58 | 4.3 | 4.6 | 9.4 | 9.2 |
| e | 4.45 | 3.8 | 3.4 | 7.0 | 6.9 |
| 4 | 3.86 | 2.5 | 2.9 | 6.0 | 5.7 |
| 10 | 3.29 | 2.1 | 2.3 | 4.7 | 4.6 |
| 30 | 2.99 | 2.0 | 2.0 | 4.2 | 4.0 |

The error oscillates, so the fits are rough. They suggest that the acceleration doubles the order, from about σ − 1 to about 2σ − 2. For b = e this agrees with
Fox's estimate N^(−7) for the first coefficient.
