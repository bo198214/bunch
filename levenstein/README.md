# Levenstein's tetration algorithms

Sheldon Levenstein (sheldonison on [tetrationforum.org](https://tetrationforum.org)) wrote two
PARI/GP programs that compute Kneser's real analytic tetration sexp_b, sexp_b(z+1) = b^sexp_b(z),
sexp_b(0) = 1, and its inverse slog_b for real b > e^(1/e).

| Program | Method |
|---|---|
| [kneser.gp](https://tetrationforum.org/showthread.php?tid=486) | Taylor series of sexp on the unit disc and the 1-periodic map θ with sexp(z) = superf(z+θ(z)), improved alternately |
| [fatou.gp](https://tetrationforum.org/showthread.php?tid=1017) | power series for slog minus its two logarithmic singularities; near the fixed points the values come from the regular Abel function plus a 1-periodic θ. Solved by iteration (`sexpinit`) or as a linear system (`matrix_ir`) |

| Directory | Content |
|---|---|
| `code` | Python versions of both programs |
| `text` | draft of a convergence proof for the method of fatou.gp, with check scripts |
| `lean` | Lean 4 formalization of that proof, see [its README](lean/README.md) |

The algorithms are Levenstein's. The Python versions, the proof and the formalization are not his.
The PARI files are linked, not included, because they carry no licence.

## Python versions

They need Python 3.9 and `mpmath`; `gmpy2` makes them faster.

```
python3 code/fatou.py e                      # sexpinit(exp(1))
python3 code/fatou.py 2 --solver matrix      # matrix_ir(2)
python3 code/kneser.py 10 --sexp 0.5 --slog 3   # init(10)
python3 code/check.py                        # comparison with the originals, about a minute
```

```python
from fatou import Fatou
F = Fatou(2)          # or Fatou("e"), Fatou("1.5")
F.iterate()           # or F.matrix()
F.sexp(0.5), F.slog(3)
```

They use the default settings of the originals: precision, radii, numbers of samples and stopping
rules. `check.py` compares them with the output of the originals. The number of passes, the number of
terms and the radii agree; the values agree to more than 30 digits, for kneser.gp in base e also with
the values Levenstein published for each pass. Supported are real bases b > e^(1/e) only. For very
large bases (10^6) `sexpinit` stops with an error, in the original as well; `kneser.py` works there.

## What is proved

The statement is about the linear system of fatou.gp with N coefficients and Q theta terms. For every
even N ≥ 2 and every Q ≥ 1 it has exactly one solution, and the iteration for fixed N and Q converges
to it from every start. For N, Q → ∞ the solutions converge geometrically, up to an additive constant,
to the slog of Kneser's construction.

| Setting | Radii (base e) | Status |
|---|---|---|
| system with `ctr=8/10`, `ir=7/10`: `matrix_ir(b,N,Q,8/10,7/10)`, `F.matrix(N, Q, 0.8, 0.7)` | 0.8, 0.7 | proved for base e, also in Lean |
| `sexpinit`, `F.iterate()` | 0.8, 0.7 | not proved: it corrects two coefficients before every pass and increases N and Q |
| `matrix_ir(b)` without radii, `F.matrix()` | 0.5833, 0.96 | not proved: the estimates do not cover these radii |
| kneser.gp | | not proved |

The proof assumes exact arithmetic. For bases other than e the Lean theorem has the geometric
estimates as a hypothesis.
