# Helms' matrix power method for tetration

This directory computes iterates of b^x to fractional heights for a real base b > 1:

* **f^t(x)**, the t-th iterate of f(x) = b^x: f^1(x) = b^x, and f^(1/2) applied twice should give b^x.
* **tet_b(t)** = f^t(1) = f^(t+1)(0), tetration: tet_b(0) = 1 and tet_b(t+1) = b^tet_b(t).

The method writes f as an infinite matrix, cuts this matrix to finite size and takes the t-th power of it. Gottfried Helms described it on the
Tetration Forum in [2007](https://tetrationforum.org/showthread.php?tid=17). In [2013](https://tetrationforum.org/showthread.php?tid=823) he
[compared](http://go.helms-net.de/math/tetdocs/ComparisionOfInterpolations.pdf) it with other methods for base 4, among them Kneser's. He calls it polynomial
interpolation or the polynomial method. His program is written in PARI/GP; the one here is a new implementation in Python. In the
[overview paper](../overview/main.pdf) the method is in the section "Matrix Power Iteration as Extension of Regular Iteration".

| File | Content |
|---|---|
| `code/matrixpower.py` | the method, and a comparison with known tetrations |
| `code/check.py` | checks, about two minutes |

## Using the program

You need Python 3.9 or later and `mpmath`; `gmpy2` is optional and makes the program faster.

```
pip install mpmath gmpy2
```

On the command line, in the directory `gottfried`:

```
$ python3 code/matrixpower.py e --tet 0.5 --iterate 0.5 0
N = 40, computed with 110 digits
tet(0.5) = 1.6463544   (change from N = 20: 7.0e-6)
iterate(0.5, 0) = 0.49856337   (change from N = 20: 4.2e-6)
```

The first argument is the base: a number, `e`, or `eta` for e^(1/e). `--tet T` and `--iterate T X` can be repeated. Every result is compared with that of half the matrix size.
This is an indication of the error, not a bound. The number of printed digits is chosen from it, and the last ones can be wrong.

| Option | Meaning |
|---|---|
| `-N 60` | size of the matrix, default 40 |
| `--eigenvalues` | print the eigenvalues of the matrix |
| `--table` | distance to the known tetration for N = 10, 20, 40, … up to `-N` |

In Python:

```python
from matrixpower import MatrixPower

P = MatrixPower("e", N=40)    # a number, a string such as "1.5", "e" or "eta"
P.tet(0.5)                    # 1.64635…
P.iterate(0.5, 0.3)           # half iterate of e^x at 0.3
P.series(0.5, 0.1j)           # the bare polynomial, without shifts of height or point
P.coefficients(0.5)           # its N coefficients
```

`tet` takes real t > −2. `iterate` takes real heights t, and real x or complex x with |x| ≤ 1. For b ≤ e^(1/e) a real x must be below the lower real fixed point
of b^x.

## The method

**Functions as matrices.** The Carleman matrix of a function f has in column c = 0, 1, 2, … the Taylor coefficients at 0 of f(x)^c. In
Helms' notation V(x) = (1, x, x², x³, …), and the matrix B satisfies

> V(x)·B = V(f(x)).

Applying it twice gives V(x)·B² = V(f(f(x))), so the n-th iterate of f belongs to the matrix power Bⁿ. Its Taylor coefficients are in column 1.
For f(x) = b^x the powers are f(x)^c = b^(cx), and the entries are

> B[r, c] = (c·ln b)^r / r!,  r, c = 0, 1, 2, ….

**Fractional powers.** Cut B to its first N rows and columns, and diagonalize the result: B = M·D·M⁻¹, where D contains the eigenvalues d_j. Then B^t = M·D^t·M⁻¹ makes sense for every real t:
one only has to replace each d_j by d_j^t. Column 1 of B^t contains the coefficients of a polynomial of degree N − 1 in x, which is taken as the approximation of f^t(x).

**The result is real.** For b > 1 all eigenvalues are positive, so there is no choice of branch in d_j^t. The reason: column 0 of B is (1, 0, 0, …), which gives the eigenvalue 1. The remaining
rows and columns form a matrix with entries (c·ln b)^r / r!, r, c ≥ 1, all of whose minors are positive (generalized Vandermonde determinants). By a theorem of Gantmacher and Krein
the eigenvalues of such a matrix are positive and distinct.

**Development at 0, not at a fixed point.** If one first moves a fixed point of f to 0, the matrix becomes triangular, its fractional powers are
exact at every size, and the result is regular iteration at that fixed point. Helms used this variant too. For b > e^(1/e) all fixed points are complex, and regular iteration gives
complex values on the real axis. Without the shift the matrix is real and full, and the values are real. The price is that every entry of B^t depends on the size N.
This directory contains only the variant without the shift.

**What the program does.** It diagonalizes the block of rows and columns 1, …, N − 1 and adds row 0 by a formula. The eigenvalues extend over many orders of magnitude, so one needs many more digits than one gets:
the program computes with 30 + 2N digits, and more for bases near 1. (Helms used 200 to 4000 digits for N = 24 to 64.) `check.py` tests that this is enough. The polynomial is good near x = 0 only.
Therefore the program uses it for heights 0 ≤ t < 1 and, for real x, for 0 ≤ x ≤ 1, and reaches everything else by applying b^x or the logarithm. As a result tet(t+1) = b^tet(t)
holds exactly, but f^s(f^t(x)) = f^(s+t)(x) only approximately for fractional s and t.

## How good is it?

Largest distance to the known tetration for heights from −1 to 0 (the program's `--table`). For b > e^(1/e) ≈ 1.4447 this is Kneser's function, taken from
[`levenstein/code/fatou.py`](../levenstein/README.md); for b < e^(1/e) it is regular iteration at the lower fixed point. Empty cells were not computed.

| Base | N = 10 | N = 20 | N = 40 | N = 80 | N = 120 |
|---|---|---|---|---|---|
| 1.1 | 5·10⁻¹¹ | 5·10⁻¹⁸ | 4·10⁻³¹ |  |  |
| 1.3 | 8·10⁻⁸ | 1·10⁻¹⁰ | 6·10⁻¹⁵ |  |  |
| √2 | 6·10⁻⁷ | 5·10⁻⁹ | 8·10⁻¹² |  |  |
| 1.44 | 9·10⁻⁷ | 9·10⁻⁹ | 2·10⁻¹¹ |  |  |
| 1.5 | 2·10⁻⁶ | 3·10⁻⁸ | 1·10⁻¹⁰ |  |  |
| 2 | 2·10⁻⁵ | 1·10⁻⁶ | 4·10⁻⁸ |  |  |
| e | 7·10⁻⁵ | 6·10⁻⁶ | 2·10⁻⁷ | 3·10⁻⁸ | 1·10⁻⁸ |
| 4 | 2·10⁻⁴ | 2·10⁻⁵ | 7·10⁻⁷ | 3·10⁻⁷ | 1·10⁻⁷ |
| 10 | 4·10⁻⁴ | 5·10⁻⁵ | 7·10⁻⁶ | 3·10⁻⁶ | 1·10⁻⁶ |
| 100 | 1·10⁻³ | 2·10⁻⁴ | 7·10⁻⁵ | 3·10⁻⁵ | 2·10⁻⁵ |

* **Small bases** work well. Nothing special happens at e^(1/e): on both sides of it the error is about the same.
* **Large bases:** each doubling of N gains about one digit for b = e, and less for larger bases. With b = 100 one gets four to five digits.
* **Point:** the values in the table belong to x = 0. For b = e and N = 40 the error of the polynomial is 2·10⁻⁷ at x = 0, 4·10⁻⁷ at x = 1 and 4·10⁻⁶ at x = −1.
* **Time:** N = 40 takes about two seconds, N = 64 about 15 seconds and N = 120 a few minutes.
* **Other programs** are better if you only want the numbers: `fatou.py` gives about 33 digits for b > e^(1/e).
* **Not supported:** bases b ≤ 1 and complex bases, for which the eigenvalues need not be positive.

Helms' own example is b = 4 with the starting point x = 0.1i. For heights from 0 to 1 the distance to Kneser's iterates is

| N | distance to Kneser | half iterate applied twice, distance to b^x |
|---|---|---|
| 24 | 9·10⁻⁶ | 9·10⁻⁶ |
| 32 | 3·10⁻⁶ | 5·10⁻⁶ |
| 48 | 8·10⁻⁷ | 2·10⁻⁶ |
| 64 | 5·10⁻⁷ | 9·10⁻⁷ |

He reports differences of the order 10⁻⁷ and that they become smaller from 32 to 48 and 64. His program was not run for this comparison.

## What is proved

Of the method: only that the finite matrices have positive distinct eigenvalues apart from the 1 in the corner, so that the approximation is well-defined and real for every b > 1 and every N.

**The convergence for N → ∞ is not proved**, for any base. Neither is it proved that the limit, if it exists, is Kneser's function for b > e^(1/e), which Helms asked in 2013, or regular iteration at the lower
fixed point for b < e^(1/e). The tables support both, but they are no proof.

The eigenvalues behave differently in the two cases (`--eigenvalues`):

* For 1 < b < e^(1/e) the largest ones settle down with growing N at the powers 1, λ, λ², … of the derivative λ of b^x at the lower fixed point. These are the
  eigenvalues that regular iteration has. For b = √2, λ = ln 2 = 0.693147…, the second one is 0.693131 at N = 20 and 0.693147 at N = 40.
* For b > e^(1/e) they do not seem to settle down. For b = e and N = 20, 40, 60, the eigenvalue next above 1 is 1.72, 1.15 and 1.84, although the iterates computed from them change
  only in the 6th digit. Helms noted that he found no pattern in them.
