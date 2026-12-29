# Ansus' formula: tetration with the continuum sum

Tetration F to base b satisfies F(z+1) = b^F(z) and F(0) = 1. Differentiating this gives for integers z

> F′(z) = F′(0) · ln(b)^z · b^S(z),   S(z) = F(0) + F(1) + … + F(z−1).

If the sum S is extended to non-integer z (*continuum sum*), this becomes an equation for F, which one can try to solve by iteration. The formula is due to
Ansus on the Tetration Forum, the algorithm to mike3 ([2010](https://tetrationforum.org/showthread.php?tid=516)). The program here is a new implementation. The method is
described in the section "The Continuum Sum Approach" of the [overview paper](../overview/main.pdf).

| Path | Content |
|---|---|
| `code/continuum_sum.py` | the method, and a comparison with Kneser's function |
| `text/continuum-sum.pdf` | proof that Kneser's function satisfies the formula with the continuum sum of least growth |
| [`lean`](lean/README.md) | this proof in Lean 4 |

It is **not proved** that the iteration converges.

## Program

Needs Python 3 and `numpy`; `--compare` and `--table` also need `mpmath`. It works in double precision.

```
$ python3 code/continuum_sum.py 2 --sexp 0.5 --compare
T = 64, N = 321, 23 steps, no damping needed
|F(1/2) - b^F(-1/2)| = 8.5e-09
sexp(0.5) = 1.45878182
largest distance to Kneser's sexp on [-1/2,1/2]: 3.9e-09
```

The second line of the output is an indication of the error, not a bound. The number of steps and the last digits of the errors can differ between computers, because the iteration ends when only rounding errors are left. In Python: `from continuum_sum import ContinuumSum`, then `ContinuumSum(2).sexp(0.5)`.

| Option | Meaning |
|---|---|
| `-T 64` | F is approximated by functions with the period iT |
| `--ratio 5` | N/T, N the number of Fourier coefficients. The default is 5 for b ≤ 5 and 7 for bigger b. Small values resolve F badly, big ones amplify rounding errors |
| `--omega 0.5` | damping: the part of the new F in each step. By default 1 (no damping), 0.5, 0.25 and 0.1 are tried in turn |
| `--sexp X` | evaluate at a real X > −2; can be repeated |
| `--compare` | distance to Kneser's function |
| `--table` | the same for T = 16, 32, 64 |

## How good it is

Numerical observations with the default settings, largest distance to Kneser's function on [−1/2, 1/2]:

| Base | T = 16 | T = 32 | T = 64 | Damping |
|---|---|---|---|---|
| 1.45 | 7e-6 | 1e-7 | 7e-9 | no |
| 2 | 6e-6 | 9e-8 | 4e-9 | no |
| e | 8e-6 | 1e-7 | 4e-9 | no |
| 4 | 9e-6 | 2e-7 | 3e-8 | needed for T = 16, 32 |
| 6 | 9e-6 | 3e-8 | 1e-7 | needed for T = 16, 64 |
| 10 | fails | 7e-7 | 1e-6 | needed |
| 12 | fails | fails | 4e-6 | needed |
| 15, 20, 100 | fails | fails | fails | does not help |

* **Big bases are the weak point.** The program prints a warning if the accuracy is low, and stops with an error if no damping factor works.
* For b = 20 the iteration also has a false limit, which does not satisfy F(1/2) = b^F(−1/2). The program checks this and rejects it.
* About 8 digits are the limit in double precision. [`levenstein/code/fatou.py`](../levenstein/README.md) is more accurate and works for more bases.
