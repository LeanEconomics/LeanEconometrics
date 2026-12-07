/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANCensoringSelection.Tobit
import HANCensoringSelection.Heckman
import Mathlib.Probability.Independence.Integration

/-!
# Exercises (Hansen, §27.13, pp. 867–869)

* Exercise 27.1: `exercise_27_1` ((27.2) and (27.3)).
* Exercise 27.2 (truncation from above at `τ`; the text says "capped" and "mis-measured", but
  observations with `Y* > τ` are missing, which is truncation; corrections):
  `exercise_27_2_a` (`E[Y | X = x] = x'β − σλ((τ − x'β)/σ)`, F3 `tn_mean_Iic`),
  `exercise_27_2_b` (slope factor `1 − λ(a)(a + λ(a)) ∈ (0, 1)`: attenuation),
  `exercise_27_2_c` (the CEF lies strictly below `x'β`, so least squares is inconsistent).
* Exercise 27.3: (a) `exercise_27_3_a` (selection on `X₁ > 0` is exogenous: the selected-sample
  least squares coefficient is `β`); (b) `exercise_27_3_b_moments` (`E[S | x] = Φ(x'β/σ)`,
  `E[SY | x] = Φ(x'β/σ)m#(x)`, so the probability limit is
  `E[XX'Φ(X'β/σ)]⁻¹E[XΦ(X'β/σ)(X'β + σλ(X'β/σ))]`) and `exercise_27_3_b` (with only an intercept
  the limit is `β + σλ(β/σ) > β`: inconsistent). (The text asks "consistent for `β̂`?";
  it means `β`.)
* Exercises 27.4–27.5: `exercise_27_4`, `exercise_27_5` (the NLLS criteria; at each `x` the true
  parameter minimises `E[(Y − m(x; θ))² | X = x]`, since `m(x; θ₀)` is the conditional mean).
* Exercise 27.6: `exercise_27_6` (the heteroskedastic Tobit log likelihood with
  `σ²(X) = γ₀ + X²γ₁`).
* Exercises 27.7–27.8: `exercise_27_7` (`Selection`), `exercise_27_8` (`Heckman`).
* Exercises 27.9–27.11 are empirical (not formalised).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal Matrix
open Econometrics.SamplingDistributions Hayashi.MaximumLikelihoodExamples

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hansen, Exercise 27.1**, p. 867: derive (27.2) and (27.3). -/
theorem exercise_27_1 {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β : Fin k → ℝ) :
    ∫ ω, censY (x ⬝ᵥ β + e ω) ∂P = censMean √(v : ℝ) (x ⬝ᵥ β) ∧
      ∫ ω, x ⬝ᵥ β + e ω ∂(P[|(fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Ioi 0]) =
        truncMean √(v : ℝ) (x ⬝ᵥ β) :=
  ⟨eq_27_2 hv he hem x β, eq_27_3 hv he hem x β⟩

/-- The mean of the normal regression truncated from above at `τ`:
`μ ↦ μ − σλ((τ − μ)/σ)`. -/
noncomputable def truncAboveMean (σ τ μ : ℝ) : ℝ := μ - σ * millsLower ((τ - μ) / σ)

/-- **Hansen, Exercise 27.2**, p. 867: with `Y = Y*` observed only when `Y* ≤ τ` (truncation from
above), `E[Y | X = x] = E[Y* | Y* ≤ τ, X = x] = x'β − σλ((τ − x'β)/σ)` (F3 `tn_mean_Iic`). -/
theorem exercise_27_2_a {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β : Fin k → ℝ) (τ : ℝ) :
    ∫ ω, x ⬝ᵥ β + e ω ∂(P[|(fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Iic τ]) =
      truncAboveMean √(v : ℝ) τ (x ⬝ᵥ β) := by
  have hYm : Measurable fun ω ↦ x ⬝ᵥ β + e ω := measurable_const.add hem
  have h := tn_hasLaw_cond (cens_hasLaw_latent he x β) hYm (measurableSet_Iic (a := τ))
  rw [h.integral_eq, tn_mean_Iic _ hv]
  rfl

/-- **Hansen, Exercise 27.2**, p. 867: the truncated regression function has slope
`1 − λ(a)(a + λ(a)) ∈ (0, 1)`, `a = (τ − x'β)/σ`: truncation attenuates the regression. -/
theorem exercise_27_2_b {σ : ℝ} (hσ : 0 < σ) (τ μ : ℝ) :
    HasDerivAt (truncAboveMean σ τ)
        (1 - millsLower ((τ - μ) / σ) * ((τ - μ) / σ + millsLower ((τ - μ) / σ))) μ ∧
      0 < 1 - millsLower ((τ - μ) / σ) * ((τ - μ) / σ + millsLower ((τ - μ) / σ)) ∧
      1 - millsLower ((τ - μ) / σ) * ((τ - μ) / σ + millsLower ((τ - μ) / σ)) < 1 := by
  refine ⟨?_, (cens_factor_bounds _).2⟩
  have hd : HasDerivAt (fun t ↦ (τ - t) / σ) (-1 / σ) μ :=
    ((hasDerivAt_id μ).const_sub τ).div_const σ |>.congr_deriv (by ring)
  have h := (hasDerivAt_id μ).sub (((mills_hasDerivAt_lower ((τ - μ) / σ)).comp μ hd).const_mul σ)
  have ef : truncAboveMean σ τ = fun t ↦ id t - σ * (millsLower ∘ fun t ↦ (τ - t) / σ) t := rfl
  rw [ef]
  convert h using 1
  field_simp

/-- **Hansen, Exercise 27.2**, p. 867: the truncated CEF lies strictly below `x'β` at every `x`
(`λ > 0`), so least squares on the observed sample does not estimate `β` consistently. -/
theorem exercise_27_2_c {σ : ℝ} (hσ : 0 < σ) (τ μ : ℝ) : truncAboveMean σ τ μ < μ := by
  unfold truncAboveMean
  have := mul_pos hσ (ncdf_millsLower_pos ((τ - μ) / σ))
  linarith

/-- **Hansen, Exercise 27.3(a)**, p. 867: if the sample is selected on `X₁ > 0` (a function of the
regressors) and `e` is independent of `X` with mean zero, then `E[S X (Y − X'β)] = 0`,
`S = 1{X₁ > 0}`; hence the selected-sample least squares coefficient
`E[SXX']⁻¹E[SXY]` equals `β` and OLS is consistent. -/
theorem exercise_27_3_a {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {X : Ω → Fin k → ℝ}
    {e : Ω → ℝ} (hXm : Measurable X) (hind : IndepFun X e P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (he2 : MemLp e 2 P) (he0 : ∫ ω, e ω ∂P = 0)
    (β : Fin k → ℝ) (j₁ : Fin k)
    (hQ : (Matrix.of fun i l ↦ ∫ ω, (if 0 < X ω j₁ then 1 else 0) * (X ω i * X ω l) ∂P).det ≠ 0) :
    (∀ i, ∫ ω, (if 0 < X ω j₁ then 1 else 0) * (X ω i * e ω) ∂P = 0) ∧
      (Matrix.of fun i l ↦ ∫ ω, (if 0 < X ω j₁ then 1 else 0) * (X ω i * X ω l) ∂P)⁻¹ *ᵥ
        (fun i ↦ ∫ ω, (if 0 < X ω j₁ then 1 else 0) * (X ω i * (X ω ⬝ᵥ β + e ω)) ∂P) = β := by
  set S : Ω → ℝ := fun ω ↦ if 0 < X ω j₁ then 1 else 0 with hS
  have hSm : ∀ i, Measurable fun ω ↦ S ω * X ω i := fun i ↦
    (Measurable.ite (measurableSet_lt measurable_const ((measurable_pi_apply j₁).comp hXm))
      measurable_const measurable_const).mul ((measurable_pi_apply i).comp hXm)
  have hSb : ∀ ω, |S ω| ≤ 1 := fun ω ↦ by simp only [hS]; split_ifs <;> norm_num
  have hSX2 : ∀ i, MemLp (fun ω ↦ S ω * X ω i) 2 P := fun i ↦
    (hX2 i).of_le (hSm i).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hSb ω))
  have h0 : ∀ i, ∫ ω, S ω * (X ω i * e ω) ∂P = 0 := by
    intro i
    have hi : IndepFun (fun ω ↦ S ω * X ω i) e P :=
      hind.comp (φ := fun x : Fin k → ℝ ↦ (if 0 < x j₁ then (1 : ℝ) else 0) * x i) (ψ := id)
        ((Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j₁))
          measurable_const measurable_const).mul (measurable_pi_apply i)) measurable_id
    have e1 : (fun ω ↦ S ω * (X ω i * e ω)) = fun ω ↦ (S ω * X ω i) * e ω := by
      funext ω; ring
    rw [e1, hi.integral_fun_mul_eq_mul_integral (hSX2 i).aestronglyMeasurable
      he2.aestronglyMeasurable, he0, mul_zero]
  refine ⟨h0, ?_⟩
  set Q := Matrix.of fun i l ↦ ∫ ω, S ω * (X ω i * X ω l) ∂P
  have hv : (fun i ↦ ∫ ω, S ω * (X ω i * (X ω ⬝ᵥ β + e ω)) ∂P) = Q *ᵥ β := by
    funext i
    have hint : ∀ l, Integrable (fun ω ↦ S ω * (X ω i * X ω l) * β l) P := fun l ↦ by
      have h := ((hSX2 i).integrable_mul (hX2 l)).mul_const (β l)
      have e : (fun ω ↦ S ω * (X ω i * X ω l) * β l) = fun ω ↦ S ω * X ω i * X ω l * β l := by
        funext ω; ring
      rw [e]
      exact h
    have e1 : (fun ω ↦ S ω * (X ω i * (X ω ⬝ᵥ β + e ω))) =
        fun ω ↦ ∑ l, S ω * (X ω i * X ω l) * β l + S ω * (X ω i * e ω) := by
      funext ω
      simp only [dotProduct]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hie : Integrable (fun ω ↦ S ω * (X ω i * e ω)) P := by
      have h := (hSX2 i).integrable_mul he2
      have e : (fun ω ↦ S ω * (X ω i * e ω)) = fun ω ↦ S ω * X ω i * e ω := by
        funext ω; ring
      rw [e]
      exact h
    rw [e1, integral_add (integrable_finsetSum _ fun l _ ↦ hint l) hie, h0 i, add_zero,
      integral_finsetSum _ fun l _ ↦ hint l]
    simp only [mulVec, dotProduct, Q, Matrix.of_apply, integral_mul_const]
  rw [hv, mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hQ), one_mulVec]

/-- **Hansen, Exercise 27.3(b)**, p. 867, the conditional moments behind the probability limit:
with selection on `Y > 0`, `S = 1{x'β + e > 0}`, `e ~ N(0, σ²)`, at each `x`:
`E[S | X = x] = Φ(x'β/σ)` and `E[SY | X = x] = Φ(x'β/σ)m#(x) = x'βΦ(x'β/σ) + σφ(x'β/σ)`. So
`plim β̂ = E[XX'Φ(X'β/σ)]⁻¹E[XΦ(X'β/σ)(X'β + σλ(X'β/σ))]`. -/
theorem exercise_27_3_b_moments {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β : Fin k → ℝ) :
    P.real {ω | 0 < x ⬝ᵥ β + e ω} = normCDF (x ⬝ᵥ β / √(v : ℝ)) ∧
      ∫ ω, censY (x ⬝ᵥ β + e ω) ∂P =
        normCDF (x ⬝ᵥ β / √(v : ℝ)) * truncMean √(v : ℝ) (x ⬝ᵥ β) := by
  have hP := he.isProbabilityMeasure
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  refine ⟨?_, ?_⟩
  · have h := (cens_prob hv he hem x β).2
    have hc : {ω | 0 < x ⬝ᵥ β + e ω} = {ω | censY (x ⬝ᵥ β + e ω) = 0}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, cens_eq_zero_iff, not_le]
    have hm : MeasurableSet {ω | censY (x ⬝ᵥ β + e ω) = 0} :=
      measurableSet_eq_fun ((measurable_const.add hem).max measurable_const) measurable_const
    rw [hc, probReal_compl_eq_one_sub hm, h, neg_div, ncdf_neg, sub_sub_cancel]
  · rw [eq_27_2 hv he hem x β, censMean, truncMean, millsLower]
    have := (ncdf_pos (x ⬝ᵥ β / √(v : ℝ))).ne'
    field_simp

/-- **Hansen, Exercise 27.3(b)**, p. 867: OLS on the sample with `Y > 0` is inconsistent. With an
intercept only (`X = 1`, `Y = β + e`) the selected-sample least squares coefficient is
`E[SY]/E[S] = β + σλ(β/σ) > β`. -/
theorem exercise_27_3_b {P : Measure Ω} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (β : ℝ) :
    (∫ ω, censY (β + e ω) ∂P) / P.real {ω | 0 < β + e ω} = β + √(v : ℝ) * millsLower (β / √(v : ℝ))
      ∧ β < β + √(v : ℝ) * millsLower (β / √(v : ℝ)) := by
  have h := exercise_27_3_b_moments (k := 1) hv he hem (fun _ ↦ 1) (fun _ ↦ β)
  simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    one_mul] at h
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  refine ⟨?_, by linarith [mul_pos hσ (ncdf_millsLower_pos (β / √(v : ℝ)))]⟩
  rw [h.1, h.2, truncMean]
  have := (ncdf_pos (β / √(v : ℝ))).ne'
  field_simp

/-- Hansen, Exercise 27.4, p. 867: the NLLS criterion for the censored mean (27.2),
`n⁻¹ Σ (Yᵢ − m(Xᵢ; β, σ))²`, `m(x; β, σ) = x'βΦ(x'β/σ) + σφ(x'β/σ)`. -/
noncomputable def nllsCens {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (β : Fin k → ℝ)
    (σ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Y i - censMean σ (X i ⬝ᵥ β)) ^ 2

/-- Hansen, Exercise 27.5, p. 867: the NLLS criterion for the truncated mean (27.3),
`n⁻¹ Σ_{Yᵢ>0} (Yᵢ − m#(Xᵢ; β, σ))²`, `m#(x; β, σ) = x'β + σλ(x'β/σ)`. -/
noncomputable def nllsTrunc {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (β : Fin k → ℝ)
    (σ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ (Finset.range n).filter (fun i ↦ 0 < Y i),
    (Y i - truncMean σ (X i ⬝ᵥ β)) ^ 2

/-- If `E[W] = m₀` (and `E W² < ∞`) then `E(W − c)² = E(W − m₀)² + (m₀ − c)²`. -/
theorem ex_sq_decomp {Q : Measure Ω} [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : MemLp W 2 Q)
    {m₀ : ℝ} (hm : ∫ ω, W ω ∂Q = m₀) (c : ℝ) :
    ∫ ω, (W ω - c) ^ 2 ∂Q = ∫ ω, (W ω - m₀) ^ 2 ∂Q + (m₀ - c) ^ 2 := by
  have hWi : Integrable W Q := hW.integrable one_le_two
  have hW2 : Integrable (fun ω ↦ W ω ^ 2) Q := hW.integrable_sq
  have e1 : ∀ d : ℝ, (fun ω ↦ (W ω - d) ^ 2) = fun ω ↦ W ω ^ 2 - 2 * d * W ω + d ^ 2 :=
    fun d ↦ funext fun ω ↦ by ring
  have key : ∀ d : ℝ, ∫ ω, (W ω - d) ^ 2 ∂Q = ∫ ω, W ω ^ 2 ∂Q - 2 * d * m₀ + d ^ 2 := by
    intro d
    rw [e1 d, integral_add (f := fun ω ↦ W ω ^ 2 - 2 * d * W ω) (g := fun _ ↦ d ^ 2)
      (hW2.sub (hWi.const_mul _)) (integrable_const _),
      integral_sub (f := fun ω ↦ W ω ^ 2) (g := fun ω ↦ 2 * d * W ω) hW2 (hWi.const_mul _),
      integral_const_mul, integral_const, hm, probReal_univ, one_smul]
  rw [key c, key m₀]
  ring

/-- **Hansen, Exercise 27.4**, p. 867: the NLLS estimator based on (27.2) is identified pointwise:
at each `x`, the true `(β, σ)` minimises `E[(Y − m(x; b, s))² | X = x]` over all `(b, s)`,
because `m(x; β, σ) = E[Y | X = x]` (`eq_27_2`). -/
theorem exercise_27_4 {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β b : Fin k → ℝ) (s : ℝ) :
    ∫ ω, (censY (x ⬝ᵥ β + e ω) - censMean √(v : ℝ) (x ⬝ᵥ β)) ^ 2 ∂P ≤
      ∫ ω, (censY (x ⬝ᵥ β + e ω) - censMean s (x ⬝ᵥ b)) ^ 2 ∂P := by
  have hP := he.isProbabilityMeasure
  have hY2 : MemLp (fun ω ↦ censY (x ⬝ᵥ β + e ω)) 2 P := by
    have h2 : MemLp (fun ω ↦ x ⬝ᵥ β + e ω) 2 P :=
      (cens_hasLaw_latent he x β).hasGaussianLaw.memLp_two
    have hm : Measurable fun ω ↦ censY (x ⬝ᵥ β + e ω) :=
      (measurable_const.add hem).max measurable_const
    refine h2.of_le hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact cens_abs_le _
  rw [ex_sq_decomp hY2 (eq_27_2 hv he hem x β) (censMean s (x ⬝ᵥ b))]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Hansen, Exercise 27.5**, p. 867: the NLLS estimator based on (27.3) is identified pointwise:
at each `x`, the true `(β, σ)` minimises `E[(Y − m#(x; b, s))² | X = x, Y > 0]`, because
`m#(x; β, σ) = E[Y | X = x, Y > 0]` (`eq_27_3`). -/
theorem exercise_27_5 {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β b : Fin k → ℝ) (s : ℝ) :
    ∫ ω, (x ⬝ᵥ β + e ω - truncMean √(v : ℝ) (x ⬝ᵥ β)) ^ 2
        ∂(P[|(fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Ioi 0]) ≤
      ∫ ω, (x ⬝ᵥ β + e ω - truncMean s (x ⬝ᵥ b)) ^ 2
        ∂(P[|(fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Ioi 0]) := by
  have hP := he.isProbabilityMeasure
  have hYm : Measurable fun ω ↦ x ⬝ᵥ β + e ω := measurable_const.add hem
  have hlaw := cens_hasLaw_latent he x β
  have hne : P ((fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Ioi 0) ≠ 0 := by
    rw [← Measure.map_apply hYm measurableSet_Ioi, hlaw.map_eq]
    exact tn_measure_Ioi_ne_zero _ hv 0
  have := cond_isProbabilityMeasure hne
  have hc := tn_hasLaw_cond hlaw hYm (measurableSet_Ioi (a := (0 : ℝ)))
  have hY2 : MemLp (fun ω ↦ x ⬝ᵥ β + e ω) 2 (P[|(fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Ioi 0]) := by
    have h := tn_memLp_cond (x ⬝ᵥ β) v (s := Set.Ioi 0) (by
      exact tn_measure_Ioi_ne_zero _ hv 0)
    have h' : MemLp id 2 ((P[|(fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Ioi 0]).map
        fun ω ↦ x ⬝ᵥ β + e ω) := by
      rw [hc.map_eq]
      exact h
    exact (memLp_map_measure_iff aestronglyMeasurable_id hc.aemeasurable).1 h'
  rw [ex_sq_decomp hY2 (eq_27_3 hv he hem x β) (truncMean s (x ⬝ᵥ b))]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Hansen, Exercise 27.6**, p. 868: the heteroskedastic Tobit model
`Y* = β₀ + Xβ₁ + e`, `e | X ~ N(0, σ²(X))`, `σ²(X) = γ₀ + X²γ₁`, `γ₀, γ₁ > 0`, `Y = max(Y*, 0)`.
The conditional density of `Y` given `X` is the Tobit density at `(β₀ + Xβ₁, σ²(X))`, and the
log likelihood is
`Σ_{Yᵢ=0} log Φ(−(β₀ + Xᵢβ₁)/σ(Xᵢ)) − ½ Σ_{Yᵢ>0}(log(2πσ²(Xᵢ)) + (Yᵢ − β₀ − Xᵢβ₁)²/σ²(Xᵢ))`. -/
theorem exercise_27_6 (Y X : ℕ → ℝ) (n : ℕ) (hY : ∀ i, 0 ≤ Y i) (β₀ β₁ : ℝ) {γ₀ γ₁ : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) :
    ∑ i ∈ Finset.range n,
        Real.log (hansenTobitDens √(γ₀ + X i ^ 2 * γ₁) (β₀ + X i * β₁) (Y i)) =
      ∑ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0),
          Real.log (normCDF (-(β₀ + X i * β₁) / √(γ₀ + X i ^ 2 * γ₁))) -
        (1 / 2) * ∑ i ∈ (Finset.range n).filter (fun i ↦ 0 < Y i),
          (Real.log (2 * Real.pi * (γ₀ + X i ^ 2 * γ₁)) +
            (Y i - (β₀ + X i * β₁)) ^ 2 / (γ₀ + X i ^ 2 * γ₁)) := by
  have hpos : ∀ i, 0 < γ₀ + X i ^ 2 * γ₁ := fun i ↦ by positivity
  -- each term is the homoskedastic Tobit log density at `σ²(Xᵢ)`
  have h1 : ∀ i, Real.log (hansenTobitDens √(γ₀ + X i ^ 2 * γ₁) (β₀ + X i * β₁) (Y i)) =
      tobitLik (fun _ ↦ Y i) (fun _ ↦ ![1, X i]) 1 ![β₀, β₁] (γ₀ + X i ^ 2 * γ₁) := by
    intro i
    have h := tobit_loglik (fun _ ↦ Y i) (fun _ ↦ ![1, X i]) 1 (fun _ ↦ hY i) ![β₀, β₁]
      (hpos i)
    simp only [Finset.sum_range_one] at h
    rw [← h]
    simp [dotProduct, Fin.sum_univ_two]
  simp_rw [h1]
  unfold tobitLik
  simp only [Finset.sum_filter, Finset.sum_range_one, Finset.mul_sum, ← Finset.sum_sub_distrib,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]

end Hansen.CensoringSelection
