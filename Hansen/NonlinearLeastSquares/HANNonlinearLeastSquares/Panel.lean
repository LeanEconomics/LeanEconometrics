/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Nonlinear panel models (Hansen §23.6)

Hansen, *Econometrics* (2022), §23.6, p. 779: the nonlinear regression with an additive individual
effect, `Yᵢₜ = m(Xᵢₜ, θ) + uᵢ + εᵢₜ`, observed for one individual at `T` periods (Hansen's `Sᵢ`
with `Tᵢ` elements; the transformations act individual by individual).

* `withinTr`: the within transformation `ḟₜ = fₜ − (1/T) Σₛ fₛ`; (23.7)
  `Ẏᵢₜ = ṁ(Xᵢₜ, θ) + ε̇ᵢₜ`: the individual effect is eliminated (`eq_23_7`).
* p. 779, "`ṁ(Xᵢₜ, θ)` … is not `m(Ẋᵢₜ, θ)`": `eq_23_7_not_within_regressor`
  (`m(x, θ) = x²`, `X = (0, 2)`).
* (23.8): `ΔYᵢₜ = Δm(Xᵢₜ, θ) + Δεᵢₜ` (`eq_23_8`).
* The remarks on strict exogeneity and on GMM for dynamic panels are not formalised (discussion).
-/

namespace Hansen.NonlinearLeastSquares

/-- Hansen, §23.6, p. 779: the within transformation `ḟₜ = fₜ − (1/T) Σₛ fₛ` of a series observed
at `T` periods. -/
noncomputable def withinTr {T : ℕ} (f : Fin T → ℝ) (t : Fin T) : ℝ :=
  f t - (T : ℝ)⁻¹ * ∑ s, f s

/-- Hansen, (23.7), p. 779: applying the within transformation to
`Yᵢₜ = m(Xᵢₜ, θ) + uᵢ + εᵢₜ` gives `Ẏᵢₜ = ṁ(Xᵢₜ, θ) + ε̇ᵢₜ`: the individual effect `uᵢ`
drops out. -/
theorem eq_23_7 {T : ℕ} (hT : 0 < T) {Y mθ ε : Fin T → ℝ} {u : ℝ}
    (hY : ∀ t, Y t = mθ t + u + ε t) (t : Fin T) :
    withinTr Y t = withinTr mθ t + withinTr ε t := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hs : ∑ s, Y s = ∑ s, mθ s + T * u + ∑ s, ε s := by
    simp only [hY, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp only [withinTr, hs, hY t]
  field_simp
  ring

/-- Hansen, p. 779: "`ṁ(Xᵢₜ, θ)` is the within transformation applied to `m(Xᵢₜ, θ)`. It is not
`m(Ẋᵢₜ, θ)`": for `m(x, θ) = x²` and `X = (0, 2)`, the within transform of `m(Xₜ)` at `t = 1` is
`−2`, while `m(Ẋ₁) = (−1)² = 1`. -/
theorem eq_23_7_not_within_regressor :
    withinTr (fun t => (![0, 2] t : ℝ) ^ 2) 0 ≠ (withinTr ![(0 : ℝ), 2] 0) ^ 2 := by
  simp only [withinTr, Fin.sum_univ_two]
  norm_num

/-- Hansen, (23.8), p. 779: first differencing `Yᵢₜ = m(Xᵢₜ, θ) + uᵢ + εᵢₜ` gives
`ΔYᵢₜ = Δm(Xᵢₜ, θ) + Δεᵢₜ`, `Δm(Xᵢₜ, θ) = m(Xᵢₜ, θ) − m(Xᵢ,ₜ₋₁, θ)`. -/
theorem eq_23_8 {Y mθ ε : ℕ → ℝ} {u : ℝ} (hY : ∀ t, Y t = mθ t + u + ε t) (t : ℕ) :
    Y (t + 1) - Y t = (mθ (t + 1) - mθ t) + (ε (t + 1) - ε t) := by
  rw [hY, hY]
  ring

end Hansen.NonlinearLeastSquares
