# Kouznetsov's Cauchy integral method

Dmitrii Kouznetsov computes tetration F, F(z+1) = b^F(z), F(0) = 1, for b > e^(1/e) from a Cauchy
integral equation for the values of F on a vertical segment, which is solved by iteration
([Math. Comp. 78 (2009), 1647–1670](https://doi.org/10.1090/S0025-5718-09-02188-7)).

| Directory | Content |
|---|---|
| `code` | `cauchy.py`: the method for real bases, with several orders of renewing the values, the convergence factors, and a comparison with Levenstein's algorithm |
| `text` | `kouznetsov-convergence.pdf`: article on the convergence (draft); scripts for the interval arithmetic |

The method is Kouznetsov's. The program is a new implementation, not a copy of his. The proofs are not his.

## Program

Needs Python 3 and `numpy`; `--compare` also needs `mpmath`.

```
python3 code/cauchy.py e                       # values of tetration to base e
python3 code/cauchy.py 2 --compare             # difference from Levenstein's algorithm
python3 code/cauchy.py e --order parallel --omega 0.3
python3 code/cauchy.py e --order outside       # diverges
python3 code/cauchy.py e --spectrum            # convergence factors for heights A = 5 ... 100
```

The default is A = 24, N = 800, renewal from the centre outwards. For b = 2, e, 5, 10 the values on [-1, 1]
agree with Levenstein's algorithm up to 1e-12. For b near e^(1/e) a larger A is needed (`-A`, `-N`); for b >= 20 the
simple initial values fail.

## What is proved

1. **Simultaneous renewal of all values**, all b > e^(1/e): for large heights A the iteration is locally unstable. Damping by ω can
   help only if ω < 2(1-Re λ)/|1-λ|², λ the multiplier of the fixed point (0.605 for base e).
2. **Base e, four settings** (A = 24, N = 480 from the centre outwards or simultaneous with ω = 1/2; A = 10, N = 100 from the centre
   outwards or simultaneous without damping), by interval arithmetic and for exact arithmetic in the iteration: from Kouznetsov's start the iterates approach the curve
   of the shifts F(z+s) of one function and stay near it, for A = 24 up to 1.1e-12 and for more than 10^9 steps.
3. **This function is Kneser's superfunction**, up to a shift and an error of 1.3e-11 in the argument for |Im z| <= 5 (interval arithmetic).

Not proved: convergence for other bases, for all large A, and the influence of the order. Numerically the order is decisive: from the
centre outwards it converges for all heights tested, from the ends inwards it diverges for A >= 15 (base e).
For fixed A there is a tiny drift along the shifts in each step, so the iteration does not converge to F with F(0) = 1 in the strict sense; the shift is
corrected at the end.

The interval arithmetic needs `python-flint` and `numpy` and takes about a minute on four cores:

```
python3 text/verify_local.py       # statement 2
python3 text/verify_kneser.py      # statement 3
```

The article is a draft that has not been refereed.
