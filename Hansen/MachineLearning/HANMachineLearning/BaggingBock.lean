/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANModelSelection.Bock

/-!
# The bagging example via Bock's identity (Hansen, §29.16)

Hansen, *Econometrics* (2022), §29.16, pp. 940–941 (the example of Bühlmann and Yu, 2002).

For `θ̂ ~ N(θ, 1)` the selection estimator is `θ̂_pms = h(θ̂)` with `h(t) = t·1{t² ≥ c}`
(`bagSel`). Bock's identity (28.40) of the Hansen Ch 28 project (`eq_28_40`) gives
`E[θ̂_pms] = g(θ)` with `g(t) = t(1 − F₃(c, t²))` (`bagSmooth`), `F₃(·, λ)` the `χ²₃(λ)`
distribution function (`bag_mean_pms`); applied to the parametric bootstrap `θ̂* ~ N(θ̂, 1)` this
is the bagging estimator `θ̂_bag = E*[h(θ̂*)] = g(θ̂)` (`bag_bagging`). The step
`P(Q₃ ≥ c) = 1 − F₃(c, λ)` uses that `χ²₃(λ)` has no atoms (it has a density, Foundations F3
`ncm_density`; `bag_nc_singleton`).
-/

namespace Hansen.MachineLearning

open MeasureTheory ProbabilityTheory Econometrics.SamplingDistributions Hansen.ModelSelection

/-- Hansen, p. 940: the selection function `h(t) = t·1{t² ≥ c}` (a 5% test sets `c = 3.84`). -/
noncomputable def bagSel (c t : ℝ) : ℝ := if c ≤ t ^ 2 then t else 0

/-- Hansen, p. 941: the smoothed function `g(t) = t(1 − F₃(c, t²))`, `F₃(x, λ) = P(χ²₃(λ) ≤ x)`. -/
noncomputable def bagSmooth (c t : ℝ) : ℝ := t * (1 - (ncChiSq 3 (t ^ 2)).real (Set.Iic c))

/-- The noncentral `χ²ₖ(λ)` law has no atoms (`k ≥ 1`, `λ ≥ 0`). -/
theorem bag_nc_singleton {k : ℕ} (hk : 0 < k) {lam : ℝ} (hl : 0 ≤ lam) (c : ℝ) :
    ncChiSq k lam {c} = 0 := by
  have hac : ncChiSq k lam ≪ volume := by
    rw [ncm_density hk hl]; exact withDensity_absolutelyContinuous _ _
  exact hac (Real.volume_singleton)

/-- **Hansen, p. 941** (via (28.38)/(28.40)): if `θ̂ ~ N(θ, 1)` then the selection estimator
`θ̂_pms = θ̂1{θ̂² ≥ c}` has mean `E[θ̂_pms] = θ(1 − F₃(c, θ²))`. -/
theorem bag_mean_pms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℝ} {θh : Ω → ℝ}
    (hθ : HasLaw θh (gaussianReal θ 1) P) (c : ℝ) :
    ∫ ω, bagSel c (θh ω) ∂P = bagSmooth c θ := by
  set g : ℝ → ℝ := (Set.Ici c).indicator 1
  have hg : Measurable g := measurable_one.indicator measurableSet_Ici
  have hg1 : ∀ y, |g y| ≤ 1 := fun y ↦ by
    simp only [g, Set.indicator_apply]; split_ifs <;> simp
  have hpt : ∀ ω, bagSel c (θh ω) = θh ω * g (θh ω ^ 2) := fun ω ↦ by
    by_cases h : c ≤ θh ω ^ 2
    · simp [bagSel, g, h]
    · simp [bagSel, g, h]
  simp_rw [hpt]
  rw [eq_28_40 hθ hg hg1, integral_indicator_one measurableSet_Ici, bagSmooth]
  have := nc_isProbabilityMeasure 3 (θ ^ 2)
  congr 1
  rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,
    measureReal_congr (Iio_ae_eq_Iic' (bag_nc_singleton (by norm_num) (sq_nonneg θ) c))]

/-- **The bagging estimator** (Hansen, p. 941): with the parametric bootstrap `θ̂* ~ N(θ̂, 1)`,
`θ̂_bag = E*[h(θ̂*)] = g(θ̂) = θ̂(1 − F₃(c, θ̂²))`, the smoothed transformation of `θ̂`. -/
theorem bag_bagging (c t : ℝ) : ∫ x, bagSel c x ∂(gaussianReal t 1) = bagSmooth c t :=
  bag_mean_pms HasLaw.id c

end Hansen.MachineLearning
