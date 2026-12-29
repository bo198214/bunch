# Infinite matrices: Lean 4 formalization

Lean and Mathlib v4.37.1. In this directory: `lake exe cache get && lake build`.
The projects `kneser/lean` and `shishikura/lean` are used through their relative paths.

| Directory | Content |
|---|---|
| `InfiniteMatrices/MinimalNorm` | the modified method with minimal norm ([article](../text/minimal-norm-convergence.tex)) – **work in progress, the theorems of the article are not proved here yet** |

All files under `InfiniteMatrices` are built by default (`globs` in `lakefile.toml`); there is no root file to edit.
