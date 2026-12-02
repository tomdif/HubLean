# HubLean

Lean 4 formalization of the hub bound behind "Result 3" (every n×n×n tensor has asymptotic
rank at most n^(ω/√3)), plus the Bruhat–Tits lemma and the Euclidean core of the answer to
open problem 4. Pinned to the same toolchain and Mathlib commit as OpenAI's `openai/math`
library (Lean v4.34.1, Mathlib `d13f23b`). Depends on Mathlib only.

## Files

| File | Content |
|---|---|
| `HubLean/Algebra.lean` | Cauchy–Schwarz bound for the Euclidean incenter; Ravi inequality `x(y²+z²) ≤ yz(y+z)`; curvature (derivative) condition |
| `HubLean/Core.lean` | Tangent-line bound; the core inequality: CN data ⇒ `3(Σ)² ≤ per²` |
| `HubLean/Metric.lean` | `BruhatTits` class; `hub_of_longest`, `exists_twoStepHub`, `exists_twoStepHub_sqrt`; inner-product instance |
| `HubLean/BruhatTitsLemma.lean` | Apollonius identity; comparison triangles in ℂ; **triangle-comparison CAT(0) ⇒ CN** (`bruhatTits_of_comparison`); ℂ satisfies the comparison definition; bridge from OpenAI's `CATZero` |
| `HubLean/Spectral.lean` | Result 3 in log form, with the paper's theorems as explicit hypotheses |
| `Result3/Result3.lean` | **Result 3, unconditional**: `result3 : asymptoticRank T ≤ n^((9/4)/√3)` for every n×n×n tensor over any field, built on OpenAI's `openai/math` library (duality, metric realization, CAT(0) extension, triangle wire price, ω = 9/4). Not a `lake` target; compile with `Result3/check.sh Result3.lean` against locally built OAI oleans |
| `HubLean/Problem4.lean` | On an equilateral triangle in any real inner product space, every point has star ≥ √3·s; `9/8 < 2/√3` |

## Main theorem

`exists_twoStepHub_sqrt`: in any space satisfying the Bruhat–Tits CN inequality (CAT(0)),
for any three points A, B, C there are points m, h with m on a geodesic between two of them
and h on the geodesic from the third to m, such that

    √3 · (|hA| + |hB| + |hC|) ≤ |AB| + |BC| + |CA|.

The hub is the image of the incenter under two geodesic insertions: the bisector foot on the
longest side, then the point at fraction (b+c)/(a+b+c) from the apex. The proof uses no
completeness, no Reshetnyak majorization and no Fermat point. The two insertions are exactly
the paper's Exact Extension theorem, part 1, applied twice.

## What is a hypothesis

`Spectral.lean` takes the paper's results as hypotheses: Extension (star bound to an inserted
hub), the wire formula with F(⟨n,n,n⟩) ≤ n^ω, Strassen duality, and the curvature theorem
(in either the textbook comparison form or OpenAI's CN form). Everything else is proved.

`Result3/Result3.lean` removes these hypotheses. It proves the statement from OpenAI's actual
theorems plus new glue: a three-wire star restricting to every tensor, the price bound
`price(T) ≤ log₂ n · star`, and the bridge from `SiteTensor.asymptoticRank` to the
matrix-world `asymptoticRank`. `#print axioms HubLean.Result3.result3` prints
`[propext, Classical.choice, Quot.sound]`.

## Prior work

The bound is not new. It is Theorem 1.1 of Yilin Liu, *A uniform exponent bound for asymptotic
tensor rank*, hexagon:2611.00972 (24 Nov 2026), which proves R̃(T) ≤ d^(ω_F/√3) for three-tensors
with local ranks at most d over any field, answering a question of Alman and Li. Alman, Michałek
and Vassilevska Williams (hexagon:2611.01211) have since improved the exponent to below 1.195.
Both build on OpenAI's *Euclidean geometry in the asymptotic spectrum of tensors* and its Lean
library (`openai/math`), which this repository uses.

What this repository adds is a machine-checked proof of the cubic case at ω = 9/4. Its geometric
step differs from Liu's. Liu passes to a Euclidean comparison triangle and uses the Lang–Schroeder
extension theorem, a weighted Fermat-point duality and Kirszbraun's theorem. Here the hub is the
incenter, reached by two geodesic insertions inside the CAT(0) space and bounded directly from the
CN inequality. Liu's weighted (unequal local rank) results and corollaries are not formalized.

## Build

    lake exe cache get && lake build
    lake env lean Audit.lean   # prints axioms
