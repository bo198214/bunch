# Kneser's real analytic Abel function in Lean 4

Lean and Mathlib v4.37.1. Build in this directory with `lake exe cache get && lake build`; step-by-step
instructions are under [Checking the proof yourself](#checking-the-proof-yourself).
The proof and its differences from Kneser's paper are in [`../text/kneser.tex`](../text/kneser.tex) ([PDF](../text/kneser.pdf)).

| Theorem (`KneserLean/Main.lean`) | Content |
|---|---|
| `kneser_half_iterate_exp` | φ : ℝ → ℝ real analytic, φ' > 0, φ(φ(x)) = e^x |
| `exists_half_iterate` | the same for b^x, b > e^(1/e) |
| `exists_real_abel_range` | A real analytic, A' > 0, A(b^x) = A(x) + 1, range (0, ∞) |
| `Base.exists_kneser` | the complex function Φ on \|Im z\| < Im p, with Φ = α_p + u(e^(2πi α_p)) |
| `Base.exists_kneser_of_riemann` | the same with the Riemann mapping theorem as an explicit hypothesis |

No `sorry`, no additional axioms: `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.

| Module | Content |
|---|---|
| `Koenigs`, `RegularAbel`, `Sheet` | log_b-iteration, regular Abel function α_p, injectivity on the strip |
| `Defs` | the set `WW` and the structure `Kneser b p Φ` |
| `FixedPoint` | existence of the fixed point p for b > e^(1/e) |
| `RiemannMapping` | statement and proof of the Riemann mapping theorem |
| `Orbits`, `Dynamics`, `Domain` | α_p modulo ℤ, behaviour at the real axis, the domain W |
| `Reflection` | continuation across the real axis |
| `Main` | the theorems |

Another Lake project in this repository can use it with

```toml
[[require]]
name = "KneserLean"
path = "../../kneser/lean"
```

## Checking the proof yourself

No knowledge of Lean is needed. Lean checks every step of the proof; what remains for a human is to read the
statements and to make sure that nothing was assumed. The commands are for Windows (Command Prompt, `cmd`).
On Linux and macOS steps 2–4 are the same, except for `findstr`.

### 1. Install

Install [Git](https://git-scm.com/download). Then install elan, the version manager of Lean, with the commands
from the [elan README](https://github.com/leanprover/elan#installation), and accept the defaults:

```bat
curl -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1
```

On Linux and macOS: `curl https://elan.lean-lang.org/elan-init.sh -sSf | sh`

Open a **new** Command Prompt afterwards, so that the command `lake` is found.
You do not choose a Lean version; the right one is downloaded automatically from the file `lean-toolchain`.

### 2. Download and build

You need about 12 GB of free disk space.

```bat
git clone https://github.com/bo198214/bunch
cd bunch\kneser\lean
lake exe cache get
lake build
```

`lake exe cache get` downloads the compiled library Mathlib. Do not skip it: otherwise `lake build` compiles all
of Mathlib, which takes hours. Compiling this project itself takes a few minutes at most.

The proof is accepted if the last line is

```
Build completed successfully (18471 jobs).
```

Lines with `warning` are harmless; they concern style. If a proof were wrong, there would be a line with
`error` and the build would fail.

### 3. Check that nothing was assumed

```bat
lake env lean KneserLean/Main.lean
```

The output must be exactly this:

```
'Levenstein.Base.exists_kneser_of_riemann' depends on axioms: [propext, Classical.choice, Quot.sound]
'Levenstein.Base.exists_kneser' depends on axioms: [propext, Classical.choice, Quot.sound]
'Levenstein.exists_real_abel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Levenstein.exists_real_abel_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'Levenstein.kneser_half_iterate_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The three names in brackets are the standard axioms of Lean, on which Mathlib is built. If any step had been left out with
`sorry`, Lean's placeholder for a missing proof, the list would contain `sorryAx`. An additional assumption
declared as an axiom would appear by name. You can also search the source files for `sorry`, which should find
nothing:

```bat
findstr /s /n "sorry" KneserLean\*.lean
```

To check another theorem, add a line such as `#print axioms Levenstein.exists_half_iterate` at the end of
`KneserLean/Main.lean`.

### 4. Read what is proved

Read the statements of `exists_real_abel_range`, `exists_half_iterate` and `kneser_half_iterate_exp` in
[`KneserLean/Main.lean`](KneserLean/Main.lean). They use only notions of Mathlib and no definition of this project,
so nothing can be hidden in a definition. How to read them:

| Lean | Meaning |
|---|---|
| `∃ φ : ℝ → ℝ, …` | there is a function φ from ℝ to ℝ such that … |
| `∀ x, AnalyticAt ℝ φ x` | φ is real analytic at every point |
| `0 < deriv φ x` | φ'(x) > 0 |
| `{b : ℝ} (hb : Real.exp (Real.exp (-1)) < b)` | for every real b with e^(1/e) < b |
| `range A = Ioi 0` | the range of A is (0, ∞) |

The part after `:= by` is the proof, which Lean has checked. The complex function
Φ (`Base.exists_kneser`) does use definitions of this project; for that one, also read `KneserLean/Defs.lean`.

### Optional: check again with the kernel

`lake env leanchecker KneserLean.Main` sends the compiled proofs of that module through Lean's kernel once more.
No output means that no error was found. Run it for one module at a time, because it needs much memory.
