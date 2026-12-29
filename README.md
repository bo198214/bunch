# A bunch of methods for real analytic tetration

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

Older links: until 2022 this project was hosted at `bitbucket.org/bo198214/bunch`, which no longer exists (there is an
[archive](https://bitbucket-archive.softwareheritage.org/projects/bo/bo198214/bunch.html) at Software Heritage). Until
December 2026 the paper was `main.pdf` in the top directory of this repository. The version of 2010, with the title
"5+ methods for real analytic tetration", is still available
[here](https://github.com/bo198214/bunch/blob/4b9ee52be2937563f2f6d06233f24b9713bf4720/main.pdf).

## Single methods

These directories treat one method each in more detail. `text` contains the written proof, `lean` its formalization in
Lean 4, and `code` programs.

| Directory | Content |
|---|---|
| [`gottfried`](gottfried/README.md) | Gottfried Helms' matrix power method: fractional powers of the truncated Carleman matrix of b^x. Python version and numerical comparison with Kneser's function and regular iteration; its convergence is open |
| [`infinite_matrices`](infinite_matrices/README.md) | The intuitive method of Walker and Robbins: proof (also in Lean) that it diverges for the logarithm (f(x) = bx) and for the superlogarithm (b^x) with 1 < b < e^(1/e). For b > e^(1/e) a modified method, with more unknowns than equations and the solution of smallest norm: proof (also in Lean) that it converges to Kneser's function, Python version, and a conditional statement on the original method, whose convergence is open there |
| [`jaydfox`](jaydfox/README.md) | Jay D. Fox's accelerated linear system for the superlogarithm (intuitive Abel function): Python version and numerical comparison with Kneser's function; its convergence is open |
| [`kneser`](kneser/lean/README.md) | Kneser's construction of a real analytic Abel function, for all bases b > e^(1/e) |
| [`kouznetsov`](kouznetsov/README.md) | The Cauchy integral method: Python version, and what can be proved about the convergence of its iteration |
| [`levenstein`](levenstein/README.md) | Sheldon Levenstein's algorithms, which compute Kneser's function: Python versions and a convergence proof for one of them |
| [`shishikura`](shishikura/lean/README.md) | Shishikura's existence theorem for Abel functions (perturbed Fatou coordinates), and existence and uniqueness between two fixed points |

The linked READMEs say exactly what is proved, what is checked in Lean and what is not. To check a Lean proof
yourself, follow the [instructions in the Kneser README](kneser/lean/README.md#checking-the-proof-yourself); no knowledge
of Lean is needed.
