# Levenstein's tetration algorithms

This directory computes tetration to real heights: what is 2^2^…^2 with one half, or 0.3, or 1+2i copies of 2?

For a real base b > e^(1/e) ≈ 1.4447 two functions are computed:

* **sexp_b(z)**, the superexponential or tetration: sexp_b(0) = 1 and sexp_b(z+1) = b^sexp_b(z). So sexp_b(1) = b,
  sexp_b(2) = b^b. It is a superfunction of x ↦ b^x.
* **slog_b(z)**, the superlogarithm, its inverse: slog_b(1) = 0 and slog_b(b^z) = slog_b(z) + 1. It is an Abel function
  of x ↦ b^x.

Many functions satisfy these equations. The one computed here is Kneser's: it is real analytic, and in the
upper half plane it approaches the complex fixed point L of b^z.

The algorithms are due to Sheldon Levenstein (sheldonison on [tetrationforum.org](https://tetrationforum.org)), who
published them as programs for PARI/GP. The Python versions here can be used without knowing those programs.

| Directory | Content |
|---|---|
| `code` | Python programs: `fatou.py` and `kneser.py`, two independent methods for the same functions |
| `text` | `levenstein-convergence.pdf`: article on the convergence of the method of `fatou.py` (draft); check scripts |
| `lean` | Lean 4 formalization of that proof, see [its README](lean/README.md) |

The Python versions, the proof and the formalization are not Levenstein's.

## Using the Python programs

You need Python 3.9 or later and the package `mpmath` for numbers with many digits. `gmpy2` is optional and makes the
programs faster.

```
pip install mpmath gmpy2
```

### First example: on the command line

Run this in the directory `levenstein`. The first argument is the base (a number, or `e`); `--sexp` and `--slog` say where to
evaluate, and can be repeated:

```
$ python3 code/fatou.py 2 --sexp 0.5 --sexp 0.25+1.5j --slog 3
  1:   4.35 digits, 20 ct samples, 7 theta samples
  2:   5.67 digits, 40 ct samples, 7 theta samples
  ...
 24:  33.60 digits, 232 ct samples, 16 theta samples
ctr=4/5, ir=7/10, about 33.6 digits
sexp(0.5) = 1.45878181603642170068397166103859
sexp(0.25+1.5j) = (1.08455366226770105450518876667081 + 1.11028220668952894840059461845361j)
slog(3) = 1.62714078912815096796293806262803
```

So "2 to itself, one half times" is 1.4587…, and 3 is a tower of 1.627… twos. The numbered lines show how the
approximation improves; what they mean is explained [below](#what-fatoupy-does).

### Second example: in Python

Start Python in `code`, or add that directory to `sys.path`.

```python
from fatou import Fatou

F = Fatou(2)          # 1. choose the base: a number, a string such as "1.5", or "e"
F.iterate()           # 2. do the computation once (about 2 seconds)

F.sexp(0)             # 1.0                       3. evaluate as often as you like
F.sexp(3)             # 16.0
F.sexp(0.5)           # 1.4587818160364217…
F.slog(16)            # 3.0
F.slog(3)             # 1.6271407891281509…

# a half iterate of 2^x: applying h twice gives 2^x
h = lambda x: F.sexp(F.slog(x) + 0.5)
h(3)                  # 4.4802011606323859…
h(h(3))               # 8.0 = 2^3
```

The order is always the same: create the object, call `iterate()` once, then evaluate. Without `iterate()`, `Fatou` raises an
error, but `Kneser` returns a rough starting value. `Kneser` from `kneser.py` is used in the same way:

```python
from kneser import Kneser

K = Kneser(2)
K.iterate()           # about 7 seconds
K.sexp(0.5)           # the same value by a different method
```

**Results** are `mpmath` numbers. `print` shows all their digits, of which the last ones are not correct; `F.ctx.nstr(x, 30)` shows 30
digits, and `float(x)` or `complex(x)` converts to an ordinary number.

**Arguments** can be real or complex numbers. Give decimal fractions as strings if you want full precision:
in Python `0.1` is only correct to 17 digits, so `F.sexp(0.1)` is too; `F.sexp("0.1")` is correct to all digits.

**Where the functions are defined.** On the real line sexp_b(x) exists for x > −2 only, because sexp_b(−1) = 0 and
sexp_b(−2) = log_b(0). For real x ≤ −2 the programs raise a
`ValueError`; complex arguments such as −3 + 0.5i are allowed. slog_b(x) exists for all real x and
lies above −2. For complex z, slog_b(z) is one of several possible values.

### Which program should I use?

| | `fatou.py` | `kneser.py` |
|---|---|---|
| computes directly | slog, as a power series; sexp by Newton's method | sexp, as a power series; slog by the secant method |
| correct digits by default | about 33 | about 35 |
| time for b = 2 | 2 s | 7 s |
| bases | tried from 1.45 to 1000; stops with an error for 100000 and larger | also works for 1000000 |
| convergence | proved for `iterate()` and 1.9 ≤ b ≤ 9.26, with conditions, see [below](#what-is-proved) | not proved |

`fatou.py` is the normal choice. `kneser.py` is useful for large bases and as an independent check: for b = 2 both give
the same sexp(0.5) to more than 30 digits. Both get slower as b approaches e^(1/e). Bases b ≤ e^(1/e) and
complex bases are not supported.

### What `fatou.py` does

It computes an Abel function α, α(b^z) = α(z) + 1, and gets slog_b(z) = α(z) − α(1).

b^z has a pair of complex conjugate fixed points L and L̄. There α has logarithmic singularities of a known form. The
program subtracts them, and what remains is a power series around the midpoint c of L and L̄:

> α(z) = log(z−L)/log λ + log(z−L̄)/log λ̄ + a₀ + a₁(z−c) + a₂(z−c)² + …,  λ = L·ln b the derivative of b^z at L

The unknowns are the real coefficients a₁, a₂, …. They are determined at sample points on a circle around c that does not quite
reach L:

* For most points, b^z or log_b(z) is closer to c. There the equation α(z) = α(b^z) − 1 or α(z) = α(log_b z) + 1 is used.
* Near L neither helps. There α(z) = ψ(z) + θ(ψ(z)) is used, with ψ the regular Abel function at the fixed point L and θ a function
  with period 1. Requiring that θ(w) = c₀ + c₁e^(2πiw) + c₂e^(4πiw) + … has no terms with negative exponents selects Kneser's solution.

There are two ways to solve these equations; `iterate()` and `matrix()` give the same function.

| Method | What it does | Returns |
|---|---|---|
| `iterate(nlim=70, nskip=6, digits=None)` | Starts with zero coefficients and inserts the current approximation into the right sides again and again. Each pass adds one to two digits, and the numbers of coefficients and of θ terms grow with the precision. Stops when the working precision is nearly used up, after `nlim` passes, when further passes no longer help (`nskip`), or when `digits` digits are reached. | (estimated correct digits, passes, number of coefficients) |
| `matrix(terms=None, theta_terms=18, ctr=None, ir=None)` | The equations are linear in the unknowns, so it solves them at once as a linear system with `terms` coefficients. | (estimated correct digits, coefficients, θ terms) |
| `matrix_without_theta(terms=128)` | The same without θ, using only the first kind of equation. Simple but inaccurate: about 13 digits for b = 2. | the same |

For example, `F.iterate()` returns `(33.6, 24, 232)` for b = 2. The numbered lines on the command line show the same quantities after each pass:
estimated digits, number of sample points on the circle ("ct samples") and number of sample points for θ. The
digits are the program's own estimate, not a proved bound.

`ctr` and `ir` are the two radii. `ctr` is the radius of the sampling circle divided by the distance from c to L, by default 4/5. `ir` says how
much closer to c a point must be moved by b^z or log_b, relative to the circle, for the first kind of equation to be used, by default 7/10.
For b > 9.26 or close to e^(1/e) `iterate()` chooses other radii, and `matrix()` always uses a smaller circle unless you set `ir`. You need not set them.

All functions of an object `F = Fatou(base, digits=38, verbose=False)`:

| Call | Meaning |
|---|---|
| `digits` | working precision in decimal digits, rounded up to a multiple of 64 bits. The result has some digits less. `Fatou(2, digits=76)` gives about 73 digits in half a minute. |
| `verbose=True` | print a line for each pass |
| `F.sexp(z)`, `F.slog(z)` | the two functions |
| `F.ct`, `F.tht` | the computed coefficients a_n and c_n. The program works in the coordinate z·ln b + ln ln b, in which b^z becomes e^z + ln ln b; the coefficients belong to it. |

On the command line the options are `--solver iterate|matrix|matrix-r` (the three methods), `--digits`, `--sexp` and `--slog`.

### What `kneser.py` does

It keeps two representations of the same function sexp_b and improves them alternately:

* a power series on the unit disk, continued to other z with sexp_b(z±1) = b^sexp_b(z) or log_b(sexp_b(z));
* for Im z ≥ 0.12: S(z + θ(z)), with S the regular superfunction at the fixed point L and θ a function with period 1 without negative
  exponents, as above.

One pass computes θ from the power series on the line Im z = 0.12, then new coefficients of the power series from
both representations on the unit circle, and finally shifts the function such that sexp_b(0) = 1. The remaining
difference between the two representations on that line measures the error. It is given in bits: 10 bits are 3 decimal digits.
Each pass gains about 7 to 9 bits.

`K = Kneser(base="e", digits=67, verbose=False)` sets the working precision; about half of the digits are correct in the result. `K.iterate()` returns
(passes, bits of agreement), for b = 2 `(14, 123.2)`, that is about 37 digits. `K.sexp(z)` and `K.slog(z)` evaluate. For complex z,
`K.slog(z, est)` can be given a starting value `est` near the result if it reports that it needs one.

```
$ python3 code/kneser.py 10 --sexp 0.5 --slog 3
  1:    7.14 bits, 18 sexp terms, 9 theta terms, sexp(-0.5) = 0.3938951780287630898220212878933538
  ...
 17:  121.73 bits, 162 sexp terms, 107 theta terms, sexp(-0.5) = 0.3939269895498767225558989069004226
sexp(0.5) = 2.477005606344964775087781705854656
slog(3) = 0.5883379729097581999668600501108809
```

### Other programs in `code`

* `check.py` compares both programs with the output of Levenstein's originals, about a minute. The numbers of passes and terms and the
  radii agree, and the values agree to more than 30 digits.
* `fixed_points.py` computes the real fixed points of sexp_b, three for e^(1/e) < b < 1.63532… and one for larger b, and the complex pair
  into which two of them turn; `--plot fig.png` draws them (needs `matplotlib`). They matter for pentation, the iteration of sexp_b.
* `pentation.py` computes pentation, the regular iteration of sexp_b at its lower real fixed point, and the fixed points of pentation:
  two real ones for 1.63532… < b < 1.73735…, none for larger b. They matter for hexation.
* `defect.py` inserts a result of `fatou.py` into the equations and estimates its error from the violation:
  `python3 code/defect.py 2`. For the theorem behind it see item 3 below.

### For readers who know the original programs

The programs use the default precision, radii, numbers of samples and stopping rules of the originals. The PARI files are linked,
not included, because they carry no licence.
For the same reason `fatou.py` and `kneser.py`, which follow them closely, are not covered by the [licenses of this repository](../README.md#licenses).

| PARI/GP | Python |
|---|---|
| [fatou.gp](https://tetrationforum.org/showthread.php?tid=1017): `sexpinit(b)` | `Fatou(b).iterate()` |
| `matrix_ir(b)`; `matrix_ir(b,N,Q,ctr,ir)` | `Fatou(b).matrix()`; `Fatou(b).matrix(N, Q, ctr, ir)` |
| `matrix_r(b)` | `Fatou(b).matrix_without_theta()` |
| [kneser.gp](https://tetrationforum.org/showthread.php?tid=486): `init(b)` | `Kneser(b).iterate()` |

Not included are complex bases, bases b ≤ e^(1/e), iteration of other functions, and plots.

## What is proved

This concerns the method of `fatou.py`. N is the number of coefficients a_n and Q the number of θ terms. The radii are written as
(`ctr`, `ir`). Statements 1, 2 and 4 are for exact arithmetic.

1. **Linear system, `matrix(N, Q, 0.8, 0.7)`.** For 1.9 ≤ b ≤ 10 and every even N ≥ 2 and every Q ≥ 1 it has exactly one solution, and for N, Q → ∞
   the solutions converge geometrically, up to an additive constant, to the slog of Kneser's construction.
2. **Iteration, `iterate()`.** For 1.9 ≤ b ≤ 9.26 the iteration with its correction of two coefficients before every step converges to the
   slog of Kneser's construction from every start, if the numbers N and Q used in the steps tend to
   infinity. In every step the error is multiplied by at most 0.87, plus a term that is geometrically
   small in N and Q.
3. **Error of a computed result.** For 1.9 ≤ b ≤ 10 and the radii 0.8, 0.7 the error of any approximation is at
   most 7.6 times the largest violation of the equations on the sampling circle, however it was computed.
   `code/defect.py` estimates that violation on a grid, not rigorously. This statement is not in Lean.
4. **All bases.** For every b > e^(1/e) the linear system converges in the same way in a suitable polynomial
   coordinate. This says only that such a coordinate exists and does not concern the program. Not in Lean.

| Setting | Radii (base e) | Status |
|---|---|---|
| `F.iterate()` | 0.8, 0.7 | proved for 1.9 ≤ b ≤ 9.26 with interval arithmetic; for b = e also in Lean |
| `F.matrix(N, Q, 0.8, 0.7)` | 0.8, 0.7 | proved for 1.9 ≤ b ≤ 10 with interval arithmetic; for b = e also in Lean |
| `F.matrix()` without radii | 0.5833, 0.96 | not proved: the estimates do not cover these radii |
| `kneser.py` | | not proved |

Not proved for `iterate()`: that the program's own rule for choosing N and Q would make them tend to
infinity if it ran forever, and the bases b > 9.26, for which it selects the inner radius 15/16.
For b = e Lean proves the same statements with slightly larger contraction factors; the [Lean README](lean/README.md) lists the
differences. The proofs are in `text/levenstein-convergence.tex`, a draft that has not been refereed.
