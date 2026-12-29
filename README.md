# A bunch of methods for real analytic tetration

Tetration is repeated exponentiation: b[4]n = b^(b^(…^b)) with n copies of b. This repository collects texts, programs
and formal proofs about extending it to real and complex n, that is, about solving f(x+1) = b^f(x), or equivalently
Abel's equation A(b^x) = A(x) + 1.

It is meant for people who are interested in the subject or want to develop it further. The texts are not journal
articles. Corrections and comments are welcome, for example as an issue.

## The overview paper

[`main.pdf`](main.pdf), "A bunch of methods for real analytic tetration" by Henryk Trappmann and Dmitrii Kouznetsov, describes different
methods, how they are related, and what they give for exponentials. It is the best place to start. The paper is a
draft from 2010 that is now being revised.

| Path | Content |
|---|---|
| `main.tex`, `main.bib` | the source; it also reads `decl.tex`, `tabfac.tex`, `logfp.tex` and `cauchi/dima.tex` |
| `cauchi` | the section on the Cauchy integral method, and figures with their C++ programs |
| `realfp` | figures on the real fixed points of exponentials, with the Sage script |
| `e1e`, `e1e.tex` | figures for the base e^(1/e) with their C++ programs, and an unfinished separate text with these figures |
| `sage.py`, `newton_basechange.py` | Sage experiments on the change of base |

## Single methods

These directories treat one method each in more detail. `text` contains the written proof, `lean` its formalization in
Lean 4, and `code` programs.

| Directory | Content |
|---|---|
| [`jaydfox`](jaydfox/README.md) | Jay D. Fox's accelerated linear system for the superlogarithm (intuitive Abel function): Python version and numerical comparison with Kneser's function; its convergence is open |
| [`kneser`](kneser/lean/README.md) | Kneser's construction of a real analytic Abel function, for all bases b > e^(1/e) |
| [`kouznetsov`](kouznetsov/README.md) | The Cauchy integral method: Python version, and what can be proved about the convergence of its iteration |
| [`levenstein`](levenstein/README.md) | Sheldon Levenstein's algorithms, which compute Kneser's function: Python versions and a convergence proof for one of them |
| [`shishikura`](shishikura/lean/README.md) | Shishikura's existence theorem for Abel functions (perturbed Fatou coordinates), and existence and uniqueness between two fixed points |

The linked READMEs say exactly what is proved, what is checked in Lean and what is not. To check a Lean proof
yourself, follow the [instructions in the Kneser README](kneser/lean/README.md#checking-the-proof-yourself); no knowledge
of Lean is needed.
