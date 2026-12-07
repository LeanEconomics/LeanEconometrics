/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANSeriesRegression.Jackson

/-!
# The Stone–Weierstrass theorem in series form (20.7)

Hansen, *Econometrics* (2022), §20.8, (20.7), p. 715.

If `m` is continuous on a compact interval `[a, b]`, then for every `ε > 0`,
`inf_β sup_{x ∈ [a, b]} |m(x) − X_K(x)′β| ≤ ε` for all sufficiently large `K`, with the power
basis `X_K` (`eq_20_7`), and `δ*_K → 0` (`eq_20_7_tendsto`). Both are the case `α = 0` of
Theorem 20.1 (`theorem_20_1_poly`). Departure: the compact set `S` is a compact interval.
-/

open Filter Topology

namespace Hansen.SeriesRegression

/-- Hansen, (20.7), p. 715: for `m` continuous on `[a, b]`, `δ*_K → 0` for the polynomial
basis. -/
theorem eq_20_7_tendsto {a b : ℝ} (hab : a < b) {m : ℝ → ℝ}
    (hm : ContinuousOn m (Set.Icc a b)) :
    Tendsto (fun K : ℕ => deltaStar (powerBasis K) m (Set.Icc a b)) atTop (𝓝 0) := by
  have h := theorem_20_1_poly hab (α := 0) (contDiffOn_zero.mpr hm)
  simpa using h

/-- Hansen, (20.7), p. 715 (Stone–Weierstrass): if `m` is continuous on `[a, b]`, then for any
`ε > 0` there is `K₀` such that `inf_β sup_{x ∈ [a, b]} |m(x) − X_K(x)′β| ≤ ε` for `K ≥ K₀`. -/
theorem eq_20_7 {a b : ℝ} (hab : a < b) {m : ℝ → ℝ} (hm : ContinuousOn m (Set.Icc a b))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ K : ℕ in atTop, deltaStar (powerBasis K) m (Set.Icc a b) ≤ ε :=
  (eq_20_7_tendsto hab hm).eventually (ge_mem_nhds hε)

end Hansen.SeriesRegression
