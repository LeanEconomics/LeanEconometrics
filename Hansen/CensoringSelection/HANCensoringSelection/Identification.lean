/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANCensoringSelection.Censoring
import HANQuantileRegression.Conditional
import Mathlib.Probability.CDF

/-!
# Identification in Tobit regression; CLAD and CQR (Hansen, §§27.6–27.7, pp. 858–861)

**Nonparametric censored regression.** `Y* = m(X) + e`, `E e = 0`, `e ~ F` independent of `X`,
`Y = max(Y*, 0)`. Given `X = x` the observed variable has law `map (e ↦ max(m(x) + e, 0)) F`.

* `ident_obs_cdf`: `P[Y ≤ y | X = x] = F(y − m(x))` for `y ≥ 0`, in particular the censoring
  probability `P[Y = 0 | X = x] = F(−m(x))`.
* `ident_np`: if `m` is unbounded above ("`m(X)` has full support") and `F` is strictly increasing,
  then `(m, F)` is identified from the conditional laws of `Y` given `X`.
* `ident_np_needs_strictMono` (corrections): without a strictly increasing `F`, `m` is not
  identified even when `m(x) = x` has full support: with `e = ±1` (probability ½ each),
  `m₁(x) = x` and `m₂(x) = x − 1{x < −2}` give the same conditional laws. Hansen's step "as the
  censoring probability `F(−m(x))` is globally identified the function `m(x)` is globally
  identified" needs `F` invertible.
* `ident_intercept_not_identified`: if `m(x) ≤ m̄` and `F(−m̄) > 0` (a positive mass below `−m̄`,
  Hansen's condition `P[e < −m̄] > 0`), then for any such model there is another, with mean-zero
  error and regression function `m + δ`, `δ ≠ 0`, giving the same conditional law of `Y` for
  every `x`: the intercept of `m` is not identified.

**Censored quantiles** (Powell 1984, 1986).
* `censored_quantile`: `Q_τ[max(Y*, 0) | X = x] = max(q_τ(x), 0)` (Hansen Ch 24 equivariance
  `condQuantile_comp`); `censored_quantile_identified`: `q_τ(x)` is recovered where it is positive,
  and `censored_quantile_not_identified`: all values `q_τ(x) ≤ 0` give the same observed quantile.
* `clad_median`: `med[Y | X] = max(X'β, 0)` in the censored median regression model.
* `cladCrit`, `cqrCrit`: the CLAD and CQR criteria; `cqr_isMinOn`: Powell's identification, the
  true `β` minimises `b ↦ E ρ_τ(Y − max(X'b, 0))` when `Q_τ[Y | X] = max(X'β, 0)`.
* `cqr_not_convex`, `cqr_not_concave`: the CQR criterion (CLAD at `τ = 1/2`) is neither convex nor
  concave. The text (p. 861) says "not globally concave"; the property relevant to minimisation is
  convexity (as stated for CLAD on p. 860) (corrections).

The asymptotic distribution theory of CLAD and CQR (Powell) is deferred (proposal decision 6).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal
open Hansen.QuantileRegression
open Hansen.MEstimators (checkFn)
open scoped ENNReal

/-! ### Nonparametric identification -/

/-- The observed (censored) law of `Y` given `X = x` when `Y* = a + e`, `a = m(x)`, `e ~ F`. -/
noncomputable def obsLaw (μ : Measure ℝ) (a : ℝ) : Measure ℝ := μ.map fun t ↦ max (a + t) 0

/-- **Hansen, §27.6**, p. 859: the conditional distribution function of the censored variable,
`P[Y ≤ y | X = x] = F(y − m(x))` for `y ≥ 0`; at `y = 0` this is the censoring probability
`P[Y = 0 | X = x] = F(−m(x))`. -/
theorem ident_obs_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    cdf (obsLaw μ a) y = cdf μ (y - a) := by
  have hm : Measurable fun t : ℝ ↦ max (a + t) 0 := (measurable_const_add a).max measurable_const
  have : IsProbabilityMeasure (obsLaw μ a) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [cdf_eq_real, cdf_eq_real, obsLaw, map_measureReal_apply hm measurableSet_Iic]
  congr 1
  ext t
  simp only [Set.mem_preimage, Set.mem_Iic, max_le_iff, hy, and_true]
  constructor <;> intro h <;> linarith

/-- **Hansen, §27.6**, p. 859: nonparametric identification of the censored regression model.
If the regression function `m` is unbounded above (`m(X)` with full support) and the error
distribution function `F` is strictly increasing, then two models `(m₁, F₁)`, `(m₂, F₂)` with
mean-zero errors that give the same conditional law of `Y` for every `x` coincide. (The strict
monotonicity of `F` is needed: `ident_np_needs_strictMono`.) -/
theorem ident_np {E : Type*} (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (hi₂ : Integrable id μ₂)
    (h0₁ : ∫ t, t ∂μ₁ = 0) (h0₂ : ∫ t, t ∂μ₂ = 0) (hF : StrictMono (cdf μ₂))
    (m₁ m₂ : E → ℝ) (hunb : ∀ c, ∃ x, c < m₁ x)
    (hobs : ∀ x, obsLaw μ₁ (m₁ x) = obsLaw μ₂ (m₂ x)) : m₁ = m₂ ∧ μ₁ = μ₂ := by
  -- `F₁(t) = F₂(t + m₁(x) − m₂(x))` for `t ≥ −m₁(x)`
  have key : ∀ x t, -m₁ x ≤ t → cdf μ₁ t = cdf μ₂ (t + (m₁ x - m₂ x)) := by
    intro x t ht
    have h1 := ident_obs_cdf μ₁ (m₁ x) (y := t + m₁ x) (by linarith)
    have h2 := ident_obs_cdf μ₂ (m₂ x) (y := t + m₁ x) (by linarith)
    rw [hobs x] at h1
    rw [h1] at h2
    rw [show t + m₁ x - m₁ x = t by ring] at h2
    rw [h2, add_sub_assoc]
  -- the shift `d(x) = m₁(x) − m₂(x)` is constant
  have hconst : ∀ x x', m₁ x - m₂ x = m₁ x' - m₂ x' := by
    intro x x'
    set t := max (-m₁ x) (-m₁ x')
    have h1 := key x t (le_max_left _ _)
    have h2 := key x' t (le_max_right _ _)
    rw [h1] at h2
    have := hF.injective h2
    linarith
  obtain ⟨x₀, -⟩ := hunb 0
  set d := m₁ x₀ - m₂ x₀
  have hall : ∀ t, cdf μ₁ t = cdf μ₂ (t + d) := by
    intro t
    obtain ⟨x, hx⟩ := hunb (-t)
    rw [key x t (by linarith), hconst x x₀]
  -- `μ₁` is `μ₂` shifted by `−d`
  have hshift : μ₁ = μ₂.map (fun t ↦ t - d) := by
    have hm : Measurable fun t : ℝ ↦ t - d := measurable_sub_const d
    have : IsProbabilityMeasure (μ₂.map fun t ↦ t - d) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    refine Measure.eq_of_cdf μ₁ _ ?_
    ext t
    rw [hall t, cdf_eq_real, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
    congr 1
    ext s
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  have hd : d = 0 := by
    have h := h0₁
    rw [hshift, integral_map (f := fun t : ℝ ↦ t) (measurable_sub_const d).aemeasurable
      measurable_id.aestronglyMeasurable, integral_sub (f := fun t : ℝ ↦ t) hi₂
      (integrable_const d), h0₂,
      integral_const, probReal_univ, one_smul] at h
    linarith
  refine ⟨funext fun x ↦ ?_, ?_⟩
  · have := hconst x x₀
    linarith
  · rw [hshift, hd]
    simp only [sub_zero, Measure.map_id']

/-- The two-point law `e = ±1` with probability `½` each. -/
noncomputable def identPM : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- `obsLaw` of a two-point law. -/
theorem ident_obsLaw_pm (a : ℝ) :
    obsLaw identPM a = (1 / 2 : ℝ≥0∞) • Measure.dirac (max (a + -1) 0) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (max (a + 1) 0) := by
  have hm : Measurable fun t : ℝ ↦ max (a + t) 0 := (measurable_const_add a).max measurable_const
  rw [obsLaw, identPM, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hm, Measure.map_dirac' hm]
  all_goals exact hm.aemeasurable

/-- **Hansen, §27.6**, p. 859, the identification claim needs `F` strictly increasing: with the
mean-zero error `e = ±1` (probability `½` each), `m₁(x) = x` (unbounded, full support) and
`m₂(x) = x − 1{x < −2}` give the same conditional law of `Y` for every `x` (for `x < −2` both
censor every observation), yet `m₁ ≠ m₂`. -/
theorem ident_np_needs_strictMono :
    ∫ t, t ∂identPM = 0 ∧ (∀ c, ∃ x : ℝ, c < x) ∧
      (∀ x : ℝ, obsLaw identPM x = obsLaw identPM (if x < -2 then x - 1 else x)) ∧
      (fun x : ℝ ↦ x) ≠ fun x ↦ if x < -2 then x - 1 else x := by
  refine ⟨?_, fun c ↦ ⟨c + 1, by linarith⟩, fun x ↦ ?_, fun h ↦ ?_⟩
  · rw [identPM, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · norm_num
    · exact (integrable_dirac enorm_lt_top).smul_measure (by norm_num)
    · exact (integrable_dirac enorm_lt_top).smul_measure (by norm_num)
  · split_ifs with hx
    · rw [ident_obsLaw_pm, ident_obsLaw_pm]
      rw [max_eq_right (by linarith : x + -1 ≤ 0), max_eq_right (by linarith : x + 1 ≤ 0),
        max_eq_right (by linarith : x - 1 + -1 ≤ 0), max_eq_right (by linarith : x - 1 + 1 ≤ 0)]
    · rfl
  · have := congrFun h (-3)
    norm_num at this

/-- **Hansen, §27.6**, p. 859: if the regression function is bounded, `m(x) ≤ m̄`, and the error
puts positive probability below `−m̄`, the intercept is not identified: for any such model there is
a mean-zero error law `F'` and a shift `δ ≠ 0` such that `(m + δ, F')` gives the same conditional
law of `Y` as `(m, F)` at every `x`. -/
theorem ident_intercept_not_identified {E : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable id μ) (m : E → ℝ) {mb : ℝ} (hm : ∀ x, m x ≤ mb)
    (hpos : μ (Set.Iio (-mb)) ≠ 0) :
    ∃ (μ' : Measure ℝ) (δ : ℝ), IsProbabilityMeasure μ' ∧ Integrable id μ' ∧
      ∫ t, t ∂μ' = 0 ∧ δ ≠ 0 ∧ ∀ x, obsLaw μ' (m x + δ) = obsLaw μ (m x) := by
  set s : Set ℝ := Set.Iio (-mb) with hs
  have hsm : MeasurableSet s := measurableSet_Iio
  set A : ℝ := ∫ t in sᶜ, t ∂μ
  set p : ℝ := μ.real s
  have hp : 0 < p := by
    change 0 < μ.real s
    rw [measureReal_def]
    exact ENNReal.toReal_pos hpos (measure_ne_top μ s)
  -- the replacement mass point `c < −m̄`, chosen so that the new mean `A + pc` is nonzero
  set c : ℝ := if A + p * (-mb - 1) ≠ 0 then -mb - 1 else -mb - 2 with hc
  have hcm : c ≤ -mb - 1 := by rw [hc]; split_ifs <;> linarith
  have hM : A + p * c ≠ 0 := by
    rw [hc]
    split_ifs with h
    · exact h
    · push Not at h
      intro h'
      have : p * 1 = 0 := by linarith
      linarith
  set ν : Measure ℝ := μ.restrict sᶜ + μ s • Measure.dirac c with hν
  set δ : ℝ := A + p * c
  have hνi : Integrable id ν := by
    refine (hi.restrict).add_measure ((integrable_dirac enorm_lt_top).smul_measure
      (measure_ne_top μ s))
  have hνuniv : ν Set.univ = 1 := by
    rw [hν, Measure.add_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, add_comm,
      measure_add_measure_compl hsm, measure_univ]
  have hνP : IsProbabilityMeasure ν := ⟨hνuniv⟩
  have hνmean : ∫ t, t ∂ν = δ := by
    rw [hν, integral_add_measure (f := fun t : ℝ ↦ t) hi.restrict
      ((integrable_dirac enorm_lt_top).smul_measure
      (measure_ne_top μ s)), integral_smul_measure, integral_dirac]
    rfl
  have hsh : Measurable fun t : ℝ ↦ t - δ := measurable_sub_const δ
  refine ⟨ν.map fun t ↦ t - δ, δ, (Measure.isProbabilityMeasure_map_iff
    hsh.aemeasurable).2 hνP, ?_, ?_, hM, fun x ↦ ?_⟩
  · exact (integrable_map_measure aestronglyMeasurable_id hsh.aemeasurable).2
      (hνi.sub (integrable_const δ))
  · rw [integral_map (f := fun t : ℝ ↦ t) hsh.aemeasurable measurable_id.aestronglyMeasurable,
      integral_sub (f := fun t : ℝ ↦ t) hνi (integrable_const δ), hνmean, integral_const,
      probReal_univ, one_smul, sub_self]
  · set g : ℝ → ℝ := fun t ↦ max (m x + t) 0 with hg
    have hgm : Measurable g := (measurable_const_add _).max measurable_const
    have hgs : ∀ t ∈ s, g t = 0 := fun t ht ↦ by
      have : t < -mb := ht
      simp only [hg]
      exact max_eq_right (by linarith [hm x])
    have hl : obsLaw (ν.map fun t ↦ t - δ) (m x + δ) = ν.map g := by
      rw [obsLaw, Measure.map_map ((measurable_const_add _).max measurable_const) hsh]
      congr 1
      funext t
      simp only [Function.comp_apply, hg]
      ring_nf
    rw [hl, obsLaw, hν, Measure.map_add _ _ hgm, Measure.map_smul, Measure.map_dirac' hgm,
      hgs c (show c < -mb by linarith)]
    · conv_rhs => rw [← Measure.restrict_add_restrict_compl (μ := μ) hsm]
      rw [Measure.map_add _ _ hgm, add_comm]
      congr 1
      have hc0 : (μ.restrict s).map g = (μ.restrict s).map fun _ ↦ (0 : ℝ) :=
        Measure.map_congr ((ae_restrict_iff' hsm).2 (Filter.Eventually.of_forall hgs))
      rw [hc0, Measure.map_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    · exact hgm.aemeasurable

/-! ### Censored quantiles -/

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **Hansen, §27.6**, p. 859 (Powell): quantiles are equivariant to the monotone censoring map,
`Q_τ[max(Y*, 0) | X = x] = max(q_τ(x), 0)` for `P_X`-almost every `x`, where
`q_τ(x) = Q_τ[Y* | X = x]` (Hansen Ch 24 `condQuantile_comp`). No independence of the error and
no distributional assumption is used. -/
theorem censored_quantile {X : Ω → E} {Ys : Ω → ℝ} (hX : Measurable X) (hYs : Measurable Ys)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∀ᵐ x ∂(P.map X), condQuantile (fun ω ↦ max (Ys ω) 0) X P τ x =
      max (condQuantile Ys X P τ x) 0 :=
  condQuantile_comp hX hYs (φ := fun t ↦ max t 0) (measurable_id.max measurable_const)
    (fun _ _ h ↦ max_le_max h le_rfl)
    (fun _ ↦ (continuous_id.max continuous_const).continuousWithinAt)
    hτ0 hτ1

/-- **Hansen, §27.6**, p. 859: "the function `q_τ(x)` is identified for any `x` such that
`q_τ(x) > 0`": the observed quantile `max(q_τ(x), 0)` determines `q_τ(x)` when it is positive. -/
theorem censored_quantile_identified {q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h : max q₁ 0 = max q₂ 0) :
    q₁ = q₂ := by
  rw [max_eq_left h₁.le] at h
  rcases le_total q₂ 0 with h₂ | h₂
  · rw [max_eq_right h₂] at h
    linarith
  · rw [max_eq_left h₂] at h
    exact h

/-- **Hansen, §27.6**, p. 859: "there is no nonparametric information about the distribution of
`Y*` below the censoring point": all latent quantiles `q_τ(x) ≤ 0` give the observed quantile
`0`. -/
theorem censored_quantile_not_identified {q₁ q₂ : ℝ} (h₁ : q₁ ≤ 0) (h₂ : q₂ ≤ 0) :
    max q₁ 0 = max q₂ 0 := by
  rw [max_eq_right h₁, max_eq_right h₂]

/-- **Hansen, §27.7**, p. 860: in the censored median regression model `med[Y* | X] = X'β`,
`Y = max(Y*, 0)`, the conditional median of `Y` is `med[Y | X] = max(X'β, 0)`. -/
theorem clad_median {k : ℕ} {X : Ω → Fin k → ℝ} {Ys : Ω → ℝ} (hX : Measurable X)
    (hYs : Measurable Ys) {β : Fin k → ℝ}
    (hmed : ∀ᵐ x ∂(P.map X), condQuantile Ys X P (1 / 2) x = x ⬝ᵥ β) :
    ∀ᵐ x ∂(P.map X), condQuantile (fun ω ↦ max (Ys ω) 0) X P (1 / 2) x = max (x ⬝ᵥ β) 0 := by
  filter_upwards [censored_quantile hX hYs (P := P) (τ := 1 / 2) (by norm_num) (by norm_num),
    hmed] with x h1 h2
  rw [h1, h2]

/-- **Hansen, §27.7**, p. 860: the CLAD criterion `Mₙ(β) = n⁻¹ Σ |Yᵢ − max(Xᵢ'β, 0)|`. -/
noncomputable def cladCrit {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (β : Fin k → ℝ) :
    ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |Y i - max (X i ⬝ᵥ β) 0|

/-- **Hansen, §27.7**, p. 861: the CQR criterion `Mₙ(β; τ) = n⁻¹ Σ ρ_τ(Yᵢ − max(Xᵢ'β, 0))`. -/
noncomputable def cqrCrit {k : ℕ} (τ : ℝ) (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ)
    (β : Fin k → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, checkFn τ (Y i - max (X i ⬝ᵥ β) 0)

/-- Hansen, p. 861: CLAD is CQR at `τ = 1/2` up to the factor `2` (`|u| = 2ρ_{1/2}(u)`, Hansen
Ch 22 `example_lad`). -/
theorem clad_eq_cqr {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (β : Fin k → ℝ) :
    cladCrit Y X n β = 2 * cqrCrit (1 / 2) Y X n β := by
  unfold cladCrit cqrCrit
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Hansen.MEstimators.example_lad]
  ring

/-- The one-observation design used for the shape of the criterion: `Y₀ = 1`, `X₀ = 1`. -/
theorem cqr_one_obs (τ b : ℝ) :
    cqrCrit τ (fun _ ↦ 1) (fun _ _ ↦ (1 : ℝ)) 1 (fun _ : Fin 1 ↦ b) =
      checkFn τ (1 - max b 0) := by
  simp [cqrCrit, dotProduct]

/-- **Hansen, §27.7**, pp. 860–861: the CQR criterion is not globally convex (for every
`τ ∈ (0, 1)`; at `τ = 1/2` this is CLAD), so minimisation algorithms may stop at a local minimum.
The text (p. 861) says "not globally concave"; the relevant property is convexity, as stated for
CLAD on p. 860 (corrections). -/
theorem cqr_not_convex {τ : ℝ} (hτ0 : 0 < τ) :
    ¬ ConvexOn ℝ Set.univ (cqrCrit (k := 1) τ (fun _ ↦ 1) (fun _ _ ↦ (1 : ℝ)) 1) := by
  intro h
  have := h.2 (Set.mem_univ (fun _ : Fin 1 ↦ (-1 : ℝ))) (Set.mem_univ (fun _ : Fin 1 ↦ (1 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (-1 : ℝ)) + (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (1 : ℝ)) =
      fun _ ↦ 0 := by
    funext; simp
  rw [e, cqr_one_obs, cqr_one_obs, cqr_one_obs] at this
  simp only [Hansen.MEstimators.checkFn, smul_eq_mul] at this
  norm_num at this
  linarith

/-- **Hansen, §27.7**, p. 861: the CQR criterion is not concave either (the literal printed
statement is true, but it is not the property that matters for minimisation). -/
theorem cqr_not_concave {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ¬ ConcaveOn ℝ Set.univ (cqrCrit (k := 1) τ (fun _ ↦ 1) (fun _ _ ↦ (1 : ℝ)) 1) := by
  intro h
  have := h.2 (Set.mem_univ (fun _ : Fin 1 ↦ (-1 : ℝ))) (Set.mem_univ (fun _ : Fin 1 ↦ (3 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (-1 : ℝ)) + (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (3 : ℝ)) =
      fun _ ↦ 1 := by
    funext; simp; norm_num
  rw [e, cqr_one_obs, cqr_one_obs, cqr_one_obs] at this
  simp only [Hansen.MEstimators.checkFn, smul_eq_mul] at this
  norm_num at this
  linarith

omit [IsProbabilityMeasure P] in
/-- `ρ_τ(Y − max(X'b, 0))` is integrable when `E|Y| < ∞` and `E‖X‖ < ∞`. -/
theorem cqr_integrable {k : ℕ} {X : Ω → Fin k → ℝ} {Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hint : Integrable Y P) (hXi : ∀ j, Integrable (fun ω ↦ X ω j) P)
    (τ : ℝ) (b : Fin k → ℝ) :
    Integrable (fun ω ↦ checkFn τ (Y ω - max (X ω ⬝ᵥ b) 0)) P := by
  have hlin : Integrable (fun ω ↦ X ω ⬝ᵥ b) P := by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun j _ ↦ (hXi j).mul_const (b j)
  have hdm : Measurable fun ω ↦ X ω ⬝ᵥ b :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j |>.comp hX).mul_const _
  have hm : Measurable fun ω ↦ Y ω - max (X ω ⬝ᵥ b) 0 := hY.sub (hdm.max measurable_const)
  refine Integrable.mono' ((hint.norm.add hlin.norm).const_mul (|τ| + 1))
    ((continuous_checkFn τ).measurable.comp hm).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have h1 := abs_checkFn_le τ (Y ω - max (X ω ⬝ᵥ b) 0)
  have h2 : |Y ω - max (X ω ⬝ᵥ b) 0| ≤ |Y ω| + |X ω ⬝ᵥ b| :=
    (abs_sub _ _).trans (add_le_add le_rfl (cens_abs_le _))
  simp only [Real.norm_eq_abs]
  calc |checkFn τ (Y ω - max (X ω ⬝ᵥ b) 0)| ≤ (|τ| + 1) * |Y ω - max (X ω ⬝ᵥ b) 0| := h1
    _ ≤ (|τ| + 1) * (|Y ω| + |X ω ⬝ᵥ b|) := by gcongr

/-- **Hansen, §27.7**, pp. 860–861 (Powell's identification of CQR): if
`Q_τ[Y | X] = max(X'β, 0)` (for `P_X`-almost every `x`), `E|Y| < ∞` and `E‖X‖ < ∞`, then `β`
minimises the population CQR criterion `b ↦ E ρ_τ(Y − max(X'b, 0))` (CLAD at `τ = 1/2`). -/
theorem cqr_isMinOn {k : ℕ} {X : Ω → Fin k → ℝ} {Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hint : Integrable Y P) (hXi : ∀ j, Integrable (fun ω ↦ X ω j) P)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {β : Fin k → ℝ}
    (hq : ∀ᵐ x ∂(P.map X), condQuantile Y X P τ x = max (x ⬝ᵥ β) 0) :
    IsMinOn (fun b ↦ ∫ ω, checkFn τ (Y ω - max (X ω ⬝ᵥ b) 0) ∂P) Set.univ β := by
  have hfm : ∀ b : Fin k → ℝ, Measurable fun p : (Fin k → ℝ) × ℝ ↦
      checkFn τ (p.2 - max (p.1 ⬝ᵥ b) 0) := fun b ↦
    (continuous_checkFn τ).measurable.comp (measurable_snd.sub ((Finset.measurable_sum _
      fun j _ ↦ ((measurable_pi_apply j).comp measurable_fst).mul_const _).max measurable_const))
  have hi : ∀ b : Fin k → ℝ, Integrable (fun p : (Fin k → ℝ) × ℝ ↦
      checkFn τ (p.2 - max (p.1 ⬝ᵥ b) 0)) (P.map fun ω ↦ (X ω, Y ω)) := fun b ↦
    (integrable_map_measure (hfm b).aestronglyMeasurable (hX.prodMk hY).aemeasurable).2
      (cqr_integrable hX hY hint hXi τ b)
  have hiter : ∀ b : Fin k → ℝ, ∫ ω, checkFn τ (Y ω - max (X ω ⬝ᵥ b) 0) ∂P =
      ∫ x, ∫ y, checkFn τ (y - max (x ⬝ᵥ b) 0) ∂(condDistrib Y X P x) ∂(P.map X) := by
    intro b
    have h := hi b
    rw [← integral_map (hX.prodMk hY).aemeasurable (hfm b).aestronglyMeasurable,
      ← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]
    rw [← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable] at h
    exact Measure.integral_compProd h
  have hint' : ∀ b : Fin k → ℝ, Integrable
      (fun x ↦ ∫ y, checkFn τ (y - max (x ⬝ᵥ b) 0) ∂(condDistrib Y X P x)) (P.map X) := fun b ↦
    (hi b).integral_condDistrib_map hX.aemeasurable hY.aemeasurable
  intro b _
  simp only [Set.mem_ofPred_eq]
  rw [hiter, hiter]
  refine integral_mono_ae (hint' β) (hint' b) ?_
  filter_upwards [hq, theorem_24_2_eq_24_14 hX hY hint hτ0 hτ1] with x hx hmin
  rw [hx] at hmin
  exact hmin (Set.mem_univ (max (x ⬝ᵥ b) 0))

end Hansen.CensoringSelection
