# A bunch of methods for real analytic tetration

[![Lean](https://github.com/bo198214/bunch/actions/workflows/lean.yml/badge.svg?branch=master)](https://github.com/bo198214/bunch/actions/workflows/lean.yml)

Tetration is repeated exponentiation: b[4]n = b^(b^(…^b)) with n copies of b. This repository collects texts, programs
and formal proofs about extending it to real and complex n, that is, about solving f(x+1) = b^f(x), or equivalently
Abel's equation A(b^x) = A(x) + 1.

It is meant for people who are interested in the subject or want to develop it further. The texts are not journal
articles. Corrections and comments are welcome, for example as an issue.

## The overview paper

[`overview/main.pdf`](overview/main.pdf), "A bunch of methods for real analytic tetration" by Henryk Trappmann and Dmitrii Kouznetsov, describes different
methods, how they are related, and what they give for exponentials. It is the best place to start. The paper is a
draft from 2010 that is now being revised.

| Path | Content |
|---|---|
| `overview/main.tex`, `overview/main.bib` | the source; it also reads `decl.tex`, `tabfac.tex`, `logfp.tex` and `dima.tex` (the section on the Cauchy integral method) |
| `overview/figures` | the figures, most of them with the C++ or Sage programs that draw them |

To build the paper, run `pdflatex main`, `bibtex main` and twice `pdflatex main` in `overview`.

Older links: the unfinished article "5+ methods for real analytic tetration" of 2010 is available as
[release v2010](https://github.com/bo198214/bunch/releases/tag/v2010); all releases are listed
[here](https://github.com/bo198214/bunch/releases). Until December 2026 the paper was `main.pdf` in the top directory of
this repository. Before 2022 the project was at `bitbucket.org/bo198214/bunch`, which no longer exists; Software
Heritage keeps an [archive](https://bitbucket-archive.softwareheritage.org/projects/bo/bo198214/bunch.html) of it.

## Single methods

These directories treat one method each in more detail. They contain all proofs that belong to the method; the overview paper only cites them. `text` contains the written proof, `lean` its formalization in
Lean 4, and `code` programs.

| Directory | Content |
|---|---|
| [`ansus`](ansus/README.md) | Ansus' formula with the continuum sum: proof (also in Lean) that Kneser's super-exponential satisfies it, for all bases b > e^(1/e), and that the continuum sum of least growth is unique. Python version with a numerical comparison; the convergence of the iteration is open |
| [`gottfried`](gottfried/README.md) | Gottfried Helms' matrix power method: fractional powers of the truncated Carleman matrix of b^x. Python version and numerical comparison with Kneser's function and regular iteration; proof that it is regular iteration if developed at a fixed point; elsewhere its convergence is open |
| [`infinite_matrices`](infinite_matrices/README.md) | The intuitive method of Walker and Robbins: proof (also in Lean) that it diverges for the logarithm (f(x) = bx) and for the superlogarithm (b^x) with 1 < b < e^(1/e). For b > e^(1/e) a modified method, with more unknowns than equations and the solution of smallest norm: proof (also in Lean) that it converges to Kneser's function, Python version, and a conditional statement on the original method. For b = e the original method converges near [0, 1] and gives Kneser's tetration on (−2, ∞) (proof, also in Lean, after Enes Unal's proof for the Julia equation), but the polynomials do not converge on the whole disc up to the fixed points; for other b > e^(1/e) this is open. The same modification and conditional statement for Paulsen's truncated Julia equation, also in Lean, and a Python version of Paulsen's method itself |
| [`jaydfox`](jaydfox/README.md) | Jay D. Fox's accelerated linear system for the superlogarithm (intuitive Abel function): Python version and numerical comparison with Kneser's function; its convergence is open except for b = e, see `infinite_matrices` |
| [`kneser`](kneser/lean/README.md) | Kneser's construction of a real analytic Abel function, for all bases b > e^(1/e) |
| [`kouznetsov`](kouznetsov/README.md) | The Cauchy integral method: Python version, and what can be proved about the convergence of its iteration |
| [`levenstein`](levenstein/README.md) | Sheldon Levenstein's algorithms, which compute Kneser's function: Python versions and a convergence proof for one of them |
| [`non_analytic`](non_analytic/README.md) | The change of base (Lévy, Walker, Fox) and the 2sinh method (tommy1729, Paulsen): proof (also in Lean) that the superlogarithms they give are real analytic at no point |
| [`shishikura`](shishikura/lean/README.md) | Shishikura's existence theorem for Abel functions (perturbed Fatou coordinates), and existence and uniqueness between two fixed points |

The linked READMEs say exactly what is proved, what is checked in Lean and what is not. To check a Lean proof
yourself, follow the [instructions in the Kneser README](kneser/lean/README.md#checking-the-proof-yourself); no knowledge
of Lean is needed. GitHub also checks all Lean proofs whenever one of them changes ([results](https://github.com/bo198214/bunch/actions/workflows/lean.yml), and [for base e](https://github.com/bo198214/bunch/actions/workflows/lean-base-e.yml)):
the check fails if a proof does not compile, contains `sorry` or uses an axiom other than the three standard ones.

## Licenses

Copyright Henryk Trappmann. The parts of this repository have different licenses:

| Part | License |
|---|---|
| Lean proofs: everything in the `lean` directories and in `.github` | [Apache 2.0](LICENSES/Apache-2.0.txt) (`Apache-2.0`) |
| Texts: this README, the READMEs of the methods, and everything in the `text` directories, including the pictures, except the scripts named below | [CC BY-NC-SA 4.0](LICENSES/CC-BY-NC-SA-4.0.txt) (`CC-BY-NC-SA-4.0`) |
| Other code: the programs in the `code` directories, and the Python scripts (`.py`) in the `text` directories with their data file `kouznetsov/text/curve.txt` | [GPL 3](LICENSES/GPL-3.0-or-later.txt) or any later version (`GPL-3.0-or-later`) |

Not covered, so no license is granted here for:

* **`overview`**, text and figures. Dmitrii Kouznetsov is a coauthor and has not yet agreed to a license.
* **`levenstein/code/fatou.py` and `levenstein/code/kneser.py`.** They follow Sheldon Levenstein's PARI/GP programs closely, and those carry no license.
  Some of the other programs load `fatou.py` or `kneser.py`, most of them only to compare results.
