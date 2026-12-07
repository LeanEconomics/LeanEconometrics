/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANRegressionDiscontinuity.Sharp
import HANRegressionDiscontinuity.Estimation

/-!
# Exercises 21.1–21.4

Hansen, *Econometrics* (2022), §21.12, p. 758.

* Exercise 21.1: with `D = 1{X ≤ c}` the conditional ATE is `θ(c) = m(c−) − m(c+)`
  (`exercise_21_1`), and the estimator is `[β̂_≤(c)]₁ − [β̂_>(c)]₁`, the negative of (21.2) when
  no observation sits exactly at `c` (`exercise_21_1_est`); the only other difference is that an
  observation at `X = c` is now treated and joins the left fit.
* Exercise 21.2: with `D = 1{c₁ ≤ X ≤ c₂}`, `c₁ < c₂`, both `θ(c₁) = m(c₁+) − m(c₁−)` and
  `θ(c₂) = m(c₂−) − m(c₂+)` are identified (`exercise_21_2`).
* Exercise 21.3: (21.1) by taking conditional expectations, `E[Y | X] = 1{X < c}E[Y₀ | X] +
  1{X ≥ c}E[Y₁ | X]` almost surely (`exercise_21_3`, from Hansen Ch 2's conditioning theorem
  `theorem_2_3_cond`); its kernel form is `eq_21_1`.
* Exercise 21.4 is `exercise_21_4` in `SimpleEstimator`.
* Exercises 21.5–21.9 are empirical (the bandwidth conversions of Exercise 21.6 are
  `rd_est_tri` and `rd_bandwidth_numbers`).
-/

namespace Hansen.RegressionDiscontinuity

open MeasureTheory ProbabilityTheory Filter Topology Matrix

open Hansen.NonparametricRegression

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exercise 21.1: the CEF of the observed outcome when treatment is `D = 1{X ≤ c}`. -/
noncomputable def rdSharpCEFle (κ : ℝ → Measure Ω) (c : ℝ) (Y₀ Y₁ : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, (if x ≤ c then Y₁ ω else Y₀ ω) ∂κ x

/-- **Exercise 21.1** (Hansen, p. 758), identification: with `D = 1{X ≤ c}` and `m₀`, `m₁`
continuous at `c`, `m(c−) = m₁(c)`, `m(c+) = m₀(c)` and `θ(c) = m(c−) − m(c+)`. -/
theorem exercise_21_1 {κ : ℝ → Measure Ω} {c : ℝ} {Y₀ Y₁ : Ω → ℝ}
    (h₀ : ContinuousAt (rdCondMean κ Y₀) c) (h₁ : ContinuousAt (rdCondMean κ Y₁) c)
    (hi₀ : Integrable Y₀ (κ c)) (hi₁ : Integrable Y₁ (κ c)) :
    Tendsto (rdSharpCEFle κ c Y₀ Y₁) (𝓝[<] c) (𝓝 (rdCondMean κ Y₁ c)) ∧
      Tendsto (rdSharpCEFle κ c Y₀ Y₁) (𝓝[>] c) (𝓝 (rdCondMean κ Y₀ c)) ∧
      rdCATE κ Y₀ Y₁ c = Function.leftLim (rdSharpCEFle κ c Y₀ Y₁) c -
        Function.rightLim (rdSharpCEFle κ c Y₀ Y₁) c := by
  have hl : Tendsto (rdSharpCEFle κ c Y₀ Y₁) (𝓝[<] c) (𝓝 (rdCondMean κ Y₁ c)) := by
    refine (h₁.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [rdSharpCEFle, rdCondMean, le_of_lt (Set.mem_Iio.1 hx)]
  have hr : Tendsto (rdSharpCEFle κ c Y₀ Y₁) (𝓝[>] c) (𝓝 (rdCondMean κ Y₀ c)) := by
    refine (h₀.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [rdSharpCEFle, rdCondMean, not_le.2 (Set.mem_Ioi.1 hx)]
  exact ⟨hl, hr, by rw [leftLim_eq_of_tendsto hl, rightLim_eq_of_tendsto hr, rd_cate_eq hi₀ hi₁]⟩

/-- Exercise 21.1, estimation: the RD estimator for `D = 1{X ≤ c}`, the left (treated) fit
with weights `K((Xᵢ − c)/h)1{Xᵢ ≤ c}` minus the right (untreated) fit with
`K((Xᵢ − c)/h)1{Xᵢ > c}`, at `c`. -/
noncomputable def rdEstLe {n : ℕ} (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h : ℝ) : ℝ :=
  wlsCoef (lpDesign 1 X c) (fun i => K ((X i - c) / h) * (if X i ≤ c then 1 else 0)) Y 0 -
    wlsCoef (lpDesign 1 X c) (fun i => K ((X i - c) / h) * (if c < X i then 1 else 0)) Y 0

/-- **Exercise 21.1** (Hansen, p. 758), estimation: if no observation equals `c`, the
estimator for `D = 1{X ≤ c}` is the negative of (21.2): the same two one-sided local linear
fits, with the sign reversed. -/
theorem exercise_21_1_est {n : ℕ} (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h : ℝ)
    (hX : ∀ i, X i ≠ c) : rdEstLe K X Y c h = -rdEst K X Y c h := by
  have e0 : (fun i => K ((X i - c) / h) * (if X i ≤ c then 1 else 0)) = rdW0 K X c c h := by
    funext i
    have : X i ≤ c ↔ X i < c := ⟨fun h => lt_of_le_of_ne h (hX i), le_of_lt⟩
    simp only [rdW0, this]
  have e1 : (fun i => K ((X i - c) / h) * (if c < X i then 1 else 0)) = rdW1 K X c c h := by
    funext i
    have : c < X i ↔ c ≤ X i := ⟨le_of_lt, fun h => lt_of_le_of_ne h (hX i).symm⟩
    simp only [rdW1, this]
  rw [rdEstLe, e0, e1, rdEst, rdCoef0, rdCoef1]
  ring

/-- Exercise 21.2: the CEF of the observed outcome when treatment is
`D = 1{c₁ ≤ X ≤ c₂}`. -/
noncomputable def rdTwoCEF (κ : ℝ → Measure Ω) (c₁ c₂ : ℝ) (Y₀ Y₁ : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, (if c₁ ≤ x ∧ x ≤ c₂ then Y₁ ω else Y₀ ω) ∂κ x

/-- **Exercise 21.2** (Hansen, p. 758): with `D = 1{c₁ ≤ X ≤ c₂}`, `c₁ < c₂`, and `m₀, m₁`
continuous at `c₁` and at `c₂` (outcomes integrable there), the conditional ATEs at both
cut-offs are identified: `θ(c₁) = m(c₁+) − m(c₁−)` and `θ(c₂) = m(c₂−) − m(c₂+)`. -/
theorem exercise_21_2 {κ : ℝ → Measure Ω} {c₁ c₂ : ℝ} (hc : c₁ < c₂) {Y₀ Y₁ : Ω → ℝ}
    (h₀₁ : ContinuousAt (rdCondMean κ Y₀) c₁) (h₁₁ : ContinuousAt (rdCondMean κ Y₁) c₁)
    (h₀₂ : ContinuousAt (rdCondMean κ Y₀) c₂) (h₁₂ : ContinuousAt (rdCondMean κ Y₁) c₂)
    (hi₀₁ : Integrable Y₀ (κ c₁)) (hi₁₁ : Integrable Y₁ (κ c₁))
    (hi₀₂ : Integrable Y₀ (κ c₂)) (hi₁₂ : Integrable Y₁ (κ c₂)) :
    rdCATE κ Y₀ Y₁ c₁ = Function.rightLim (rdTwoCEF κ c₁ c₂ Y₀ Y₁) c₁ -
        Function.leftLim (rdTwoCEF κ c₁ c₂ Y₀ Y₁) c₁ ∧
      rdCATE κ Y₀ Y₁ c₂ = Function.leftLim (rdTwoCEF κ c₁ c₂ Y₀ Y₁) c₂ -
        Function.rightLim (rdTwoCEF κ c₁ c₂ Y₀ Y₁) c₂ := by
  have r1 : Tendsto (rdTwoCEF κ c₁ c₂ Y₀ Y₁) (𝓝[>] c₁) (𝓝 (rdCondMean κ Y₁ c₁)) := by
    refine (h₁₁.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hc] with x hx
    simp [rdTwoCEF, rdCondMean, le_of_lt hx.1, le_of_lt hx.2]
  have l1 : Tendsto (rdTwoCEF κ c₁ c₂ Y₀ Y₁) (𝓝[<] c₁) (𝓝 (rdCondMean κ Y₀ c₁)) := by
    refine (h₀₁.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [rdTwoCEF, rdCondMean, not_le.2 (Set.mem_Iio.1 hx)]
  have l2 : Tendsto (rdTwoCEF κ c₁ c₂ Y₀ Y₁) (𝓝[<] c₂) (𝓝 (rdCondMean κ Y₁ c₂)) := by
    refine (h₁₂.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hc] with x hx
    simp [rdTwoCEF, rdCondMean, le_of_lt hx.1, le_of_lt hx.2]
  have r2 : Tendsto (rdTwoCEF κ c₁ c₂ Y₀ Y₁) (𝓝[>] c₂) (𝓝 (rdCondMean κ Y₀ c₂)) := by
    refine (h₀₂.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : ¬ x ≤ c₂ := not_le.2 (Set.mem_Ioi.1 hx)
    simp [rdTwoCEF, rdCondMean, this]
  refine ⟨?_, ?_⟩
  · rw [rightLim_eq_of_tendsto r1, leftLim_eq_of_tendsto l1, rd_cate_eq hi₀₁ hi₁₁]
  · rw [rightLim_eq_of_tendsto r2, leftLim_eq_of_tendsto l2, rd_cate_eq hi₀₂ hi₁₂]

/-- **Exercise 21.3** (Hansen, p. 758): (21.1) by taking conditional expectations. For an
observed outcome `Y = 1{X < c}Y₀ + 1{X ≥ c}Y₁` with integrable `Y₀, Y₁`,
`E[Y | X] = 1{X < c}E[Y₀ | X] + 1{X ≥ c}E[Y₁ | X]` almost surely (Hansen Ch 2's
`theorem_2_3_cond`, `E[g(X)Y | X] = g(X)E[Y | X]`). -/
theorem exercise_21_3 {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {X Y₀ Y₁ : Ω₀ → ℝ}
    (hX : Measurable X) (c : ℝ) (h₀ : Integrable Y₀ P) (h₁ : Integrable Y₁ P) :
    Hansen.ConditionalExpectation.cef P X
        (fun a => (if X a < c then 1 else 0) * Y₀ a + (if c ≤ X a then 1 else 0) * Y₁ a) =ᵐ[P]
      fun a => (if X a < c then 1 else 0) * Hansen.ConditionalExpectation.cef P X Y₀ a +
        (if c ≤ X a then 1 else 0) * Hansen.ConditionalExpectation.cef P X Y₁ a := by
  set g₀ : ℝ → ℝ := fun x => if x < c then 1 else 0 with hg₀
  set g₁ : ℝ → ℝ := fun x => if c ≤ x then 1 else 0 with hg₁
  have hm₀ : Measurable g₀ :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const
  have hm₁ : Measurable g₁ :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const
  have hb₀ : ∀ᵐ a ∂P, ‖g₀ (X a)‖ ≤ 1 := Eventually.of_forall fun a => by
    simp only [hg₀]; split_ifs <;> norm_num
  have hb₁ : ∀ᵐ a ∂P, ‖g₁ (X a)‖ ≤ 1 := Eventually.of_forall fun a => by
    simp only [hg₁]; split_ifs <;> norm_num
  have hI₀ : Integrable (fun a => g₀ (X a) * Y₀ a) P :=
    h₀.bdd_mul (hm₀.comp hX).aestronglyMeasurable hb₀
  have hI₁ : Integrable (fun a => g₁ (X a) * Y₁ a) P :=
    h₁.bdd_mul (hm₁.comp hX).aestronglyMeasurable hb₁
  have hadd := condExp_add hI₀ hI₁ (MeasurableSpace.comap X inferInstance)
  have c₀ := Hansen.ConditionalExpectation.theorem_2_3_cond hm₀.stronglyMeasurable hI₀ h₀
  have c₁ := Hansen.ConditionalExpectation.theorem_2_3_cond hm₁.stronglyMeasurable hI₁ h₁
  filter_upwards [hadd, c₀, c₁] with a ha hc₀ hc₁
  simp only [Hansen.ConditionalExpectation.cef] at hc₀ hc₁ ⊢
  rw [show (fun a => g₀ (X a) * Y₀ a + g₁ (X a) * Y₁ a) =
      (fun a => g₀ (X a) * Y₀ a) + fun a => g₁ (X a) * Y₁ a from rfl, ha, Pi.add_apply, hc₀, hc₁]

end Hansen.RegressionDiscontinuity
