# Provenance

## Pinned revisions

| Dependency | Revision |
| --- | --- |
| Lean | `leanprover/lean4:v4.34.0` |
| Mathlib | `v4.34.0` = `5ed2965256430c3649e86755f9576b54eca72435` |
| LeanEconomics/DynamicProgramming | `570b1e542742a8b8162739da76979e89336e0d64` (main after PR #8) |

Projects reuse these DynamicProgramming projects as git requires with `subDir`:

- `StochasticStability/LimitTheorems` (Meyn–Tweedie): Birkhoff's ergodic theorem, the martingale
  CLT, martingale functional CLTs, Wiener measure.
- `EconomicDynamics/StructuralEstimation` (Miao, Ch 12): GMM consistency and asymptotic
  normality, the uniform LLN for stationary ergodic data, the efficient-weight inequality, the
  long-run variance.
- `EconomicDynamics/ErgodicTheory`, `EconomicDynamics/DifferenceEquations`,
  `LjungqvistSargent/LinearProjections`, `LjungqvistSargent/TimeSeries`, `AKMM/SovereignDefault`,
  and others as each project's `lakefile.toml` declares.

## Sources

- Fumio Hayashi, *Econometrics*, Princeton University Press, 2000. Cited by printed page and
  result number.
- Bruce E. Hansen, *Econometrics*, Princeton University Press, 2022. Cited as "Hansen (2022)" by
  the printed pages of the manuscript version (1043 pages), which may differ from the published
  book's pagination.

No text, figures or tables from either book are reproduced.

## Development

Proofs are developed with AI assistance (Claude) under the direction of the repository owner and
checked by `scripts/verify.py` (build, fresh re-elaboration, axiom audit) in every project.
