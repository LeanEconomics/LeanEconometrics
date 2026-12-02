/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMaximumLikelihoodExamples.Exercises
import HAYMaximumLikelihoodExamples.Tobit
import HAYExtremumEstimators.RegressionNormality
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Review Questions of Chapter 8 (Hayashi, pp. 510–551)

* `review_8_1_1_a`, `review_8_1_1_b`: score, Hessian and the conditional information matrix
  equality for a general binary model `f(y = 1 | x) = F(x'θ)` (in the index `v = x'θ`).
* `review_8_2_1`: `E(y² | x, in sample) = γ⁻²[1 + λ(v)γc + (x'δ)² + λ(v)x'δ]`;
  `review_8_2_2_b`: the likelihood equations hold iff the `K + 1` GMM moment conditions do.
* `review_8_3_1`: `E(y | x) = [1 − Φ(v)][x'β₀ + σ₀λ(v)] + Φ(v)c` for the Tobit model;
  `review_8_3_2`: the Tobit Hessian (8.3.12) is negative semidefinite.
* `review_8_5_2`: with an excluded instrument the reduced-form projections on `x` and `x̃` agree.
* `review_8_5_1`: the change-of-variables formula for `y = Γ⁻¹(ε − Bx)`, and the resulting log
  likelihood is (8.5.16)/(8.5.19); `review_8_5_3`: in a SUR model no two dependent variables
  coincide.
* `review_8_1_3`: with serial correlation `Avar = Ψ⁻¹ΣΨ⁻¹ ≠ −Ψ⁻¹`; `review_8_6_1_a`: the SUR
  sampling error of Review Question 8.6.1.
* `review_8_6_1_b`: `σ¹¹σ₁₂ + σ¹²σ₂₂ = 0`, so the bias term of Review Question 8.6.1 vanishes.
* `review_8_7_1_a`, `review_8_7_1_b`: the AR(1) score, `E[s(w_t; θ₀) | y_{t−1}, …] = 0`, hence a
  martingale difference sequence (for AR(p) too: the regressors `x_t` are arbitrary
  past-measurable vectors).

Answered elsewhere: Review Question 8.1.2 is `eq_8_1_7`, `eq_8_1_8`; 8.1.3 is `logit_consistent`
(no random sample needed); 8.2.2(a) is `trunc_score_mean`; 8.4.1 is `eq_8_4_9`. Not
formalised: 8.3.3 (Tobit consistency for ergodic stationary data; concavity is
`tobit_concave`).
-/

namespace Hayashi.MaximumLikelihoodExamples

open MeasureTheory Matrix Filter Topology ProbabilityTheory
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators
open Hayashi.ExtremumEstimators
open scoped ENNReal NNReal

/-! ### §8.1 -/

/-- **Hayashi, Review Question 8.1.1(a)**, pp. 510–511: for `f(y = 1 | x) = F(v)`, `v = x'θ`, with
density `f = F'`, the index derivatives of `log f(y | x)` are the score factor
`(y − F)/(F(1 − F)) · f` and the Hessian factor
`−[(y − F)/(F(1 − F))]²f² + [(y − F)/(F(1 − F))]f'` (the score and Hessian are these times `x`
and `xx'`). -/
theorem review_8_1_1_a {F f : ℝ → ℝ} {f' v : ℝ} (hF : ∀ u, HasDerivAt F (f u) u)
    (hf : HasDerivAt f f' v) (h0 : ∀ u, 0 < F u) (h1 : ∀ u, F u < 1) (y : Bool) :
    HasDerivAt (fun u => if y then Real.log (F u) else Real.log (1 - F u))
        (((y.toNat : ℝ) - F v) / (F v * (1 - F v)) * f v) v ∧
      HasDerivAt (fun u => ((y.toNat : ℝ) - F u) / (F u * (1 - F u)) * f u)
        (-(((y.toNat : ℝ) - F v) / (F v * (1 - F v))) ^ 2 * f v ^ 2 +
          ((y.toNat : ℝ) - F v) / (F v * (1 - F v)) * f') v := by
  have hF0 := (h0 v).ne'
  have hF1 : 1 - F v ≠ 0 := by linarith [h1 v]
  have hFF : F v * (1 - F v) ≠ 0 := mul_ne_zero hF0 hF1
  have hden : HasDerivAt (fun u => F u * (1 - F u)) (f v * (1 - F v) + F v * -f v) v :=
    (hF v).mul ((hF v).const_sub 1)
  constructor
  · cases y
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.cast_zero]
      convert ((hF v).const_sub 1).log hF1 using 1
      field_simp
      ring
    · simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one]
      convert (hF v).log hF0 using 1
      field_simp
  · cases y
    · simp only [Bool.toNat_false, Nat.cast_zero]
      have h := (((hF v).const_sub (0 : ℝ)).div hden hFF).mul hf
      convert h using 1
      simp only [Pi.div_apply]
      field_simp
      ring
    · simp only [Bool.toNat_true, Nat.cast_one]
      have h := (((hF v).const_sub (1 : ℝ)).div hden hFF).mul hf
      convert h using 1
      simp only [Pi.div_apply]
      field_simp
      ring

/-- **Hayashi, Review Question 8.1.1(b)**, p. 511, conditional on `x`: with probabilities
`F(v)`, `1 − F(v)`, the expected second term of the Hessian vanishes and
`E[s² | x] = −E[H | x] = f²/[F(1 − F)]` (times `xx'`): the conditional information matrix
equality (8.1.12) for a general c.d.f. `F`. -/
theorem review_8_1_1_b (F f f' : ℝ) (h0 : 0 < F) (h1 : F < 1) :
    F * ((1 - F) / (F * (1 - F)) * f) ^ 2 + (1 - F) * ((0 - F) / (F * (1 - F)) * f) ^ 2 =
      -(F * (-((1 - F) / (F * (1 - F))) ^ 2 * f ^ 2 + (1 - F) / (F * (1 - F)) * f') +
        (1 - F) * (-((0 - F) / (F * (1 - F))) ^ 2 * f ^ 2 + (0 - F) / (F * (1 - F)) * f')) ∧
      F * ((1 - F) / (F * (1 - F)) * f') + (1 - F) * ((0 - F) / (F * (1 - F)) * f') = 0 ∧
      F * ((1 - F) / (F * (1 - F)) * f) ^ 2 + (1 - F) * ((0 - F) / (F * (1 - F)) * f) ^ 2 =
        f ^ 2 / (F * (1 - F)) := by
  have hF0 := h0.ne'
  have hF1 : 1 - F ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Hayashi, Review Question 8.1.3** (second half), p. 511: with serially correlated
observations the long-run variance of the score is `Σ = Γ₀ + Γ₁ + Γ₁' + ⋯` while the information
matrix equality only gives `Γ₀ = E[ss'] = −Ψ`, `Ψ = E[H]`; then the asymptotic variance
`Ψ⁻¹ΣΨ⁻¹` (Proposition 7.8) is not the "negative of the inverse Hessian" `−Ψ⁻¹` as soon as the
autocovariance terms do not cancel (here one lag, `Γ₁ + Γ₁' ≠ 0`). -/
theorem review_8_1_3 {p : ℕ} {Ψ G1 : Matrix (Fin p) (Fin p) ℝ} (hΨ : Ψ.det ≠ 0)
    (hG : G1 + G1ᵀ ≠ 0) : Ψ⁻¹ * (-Ψ + G1 + G1ᵀ) * Ψ⁻¹ ≠ -Ψ⁻¹ := by
  intro h
  have hu : IsUnit Ψ.det := isUnit_iff_ne_zero.2 hΨ
  set X := -Ψ + G1 + G1ᵀ
  have e1 : Ψ * (Ψ⁻¹ * X * Ψ⁻¹) * Ψ = X := by
    simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have e2 : Ψ * (-Ψ⁻¹) * Ψ = -Ψ := by
    rw [Matrix.mul_neg, mul_nonsing_inv _ hu, Matrix.neg_mul, Matrix.one_mul]
  have hX : X = -Ψ := by rw [← e1, h, e2]
  apply hG
  have e3 : G1 + G1ᵀ = X - -Ψ := by simp only [X]; abel
  rw [e3, hX, sub_self]

/-! ### §8.2 -/

/-- **Hayashi, Review Question 8.2.1**, p. 517: from (8.2.6)–(8.2.7), with `δ = β/σ`, `γ = 1/σ`,
`v = γc − x'δ`: `E(y² | x, in sample) = γ⁻²[1 + λ(v)γc + (x'δ)² + λ(v)x'δ]` (F3's
`tn_second_moment_Ioi` in the original parameters). -/
theorem review_8_2_1 {K : ℕ} (c : ℝ) (x : Fin K → ℝ) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) :
    ∫ y, y ^ 2 ∂((gaussianReal (x ⬝ᵥ Fin.init l / l (Fin.last K))
      ((l (Fin.last K) ^ 2)⁻¹).toNNReal)[|Set.Ioi c]) =
      (l (Fin.last K))⁻¹ ^ 2 * (1 + millsUpper (l (Fin.last K) * c - x ⬝ᵥ Fin.init l) *
        l (Fin.last K) * c + (x ⬝ᵥ Fin.init l) ^ 2 +
          millsUpper (l (Fin.last K) * c - x ⬝ᵥ Fin.init l) * (x ⬝ᵥ Fin.init l)) := by
  set g := l (Fin.last K)
  set a := x ⬝ᵥ Fin.init l
  set v : ℝ≥0 := ((g ^ 2)⁻¹).toNNReal
  have hv : v ≠ 0 := by simp only [v]; positivity
  have hvv : (v : ℝ) = (g ^ 2)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hsv : √(v : ℝ) = g⁻¹ := by rw [hvv, Real.sqrt_inv, Real.sqrt_sq hl.le]
  have harg : (c - a / g) / √(v : ℝ) = g * c - a := by rw [hsv]; field_simp
  rw [tn_second_moment_Ioi (a / g) hv c, harg, hsv, hvv]
  have hg := hl.ne'
  field_simp
  ring

/-- **Hayashi, Review Question 8.2.2(b)**, pp. 517–518: for `γ > 0`, `(δ, γ)` satisfies the
likelihood equations `Σₜ s(w_t; δ, γ) = 0` iff it satisfies the `K + 1` orthogonality conditions
`Σₜ g₁(w_t; δ, γ) = 0`, `Σₜ g₂(w_t; δ, γ) = 0` ((8.2.19)–(8.2.20)), because `s₁ = γg₁` and
`s₂ = −γg₂ + δ'g₁` (`trunc_score_eq_g`). -/
theorem review_8_2_2_b {K n : ℕ} (c : ℝ) (w : Fin n → ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) :
    ∑ t, truncS c (w t) l = 0 ↔ ∑ t, truncG1 c (w t) l = 0 ∧ ∑ t, truncG2 c (w t) l = 0 := by
  have hg := hl.ne'
  have h1 : ∀ i, (∑ t, truncS c (w t) l) (Fin.castSucc i) =
      l (Fin.last K) * (∑ t, truncG1 c (w t) l) i := fun i => by
    simp only [Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => (trunc_score_eq_g c (w t) hl).1 i
  have h2 : (∑ t, truncS c (w t) l) (Fin.last K) =
      -(l (Fin.last K) * ∑ t, truncG2 c (w t) l) + Fin.init l ⬝ᵥ ∑ t, truncG1 c (w t) l := by
    simp only [Finset.sum_apply, Finset.mul_sum, dotProduct_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    obtain ⟨-, f2, f3⟩ := trunc_score_eq_g c (w t) hl
    rw [← f3]
    linarith
  constructor
  · intro hs
    have hG1 : ∑ t, truncG1 c (w t) l = 0 := by
      funext i
      have := h1 i
      rw [hs, Pi.zero_apply] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · exact absurd h hg
      · simpa using h
    refine ⟨hG1, ?_⟩
    have := h2
    rw [hs, hG1, dotProduct_zero, add_zero, Pi.zero_apply] at this
    have h0 : l (Fin.last K) * ∑ t, truncG2 c (w t) l = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hg
    · exact h
  · rintro ⟨hG1, hG2⟩
    funext i
    induction i using Fin.lastCases with
    | last => rw [h2, hG1, hG2]; simp
    | cast j => rw [h1, hG1]; simp

/-! ### §8.3 -/

/-- **Hayashi, Review Question 8.3.1**, p. 521: for the Tobit model, `y = max{y*, c}` with
`y* | x ~ N(x'β₀, σ₀²)`, `E(y | x) = [1 − Φ(v)][x'β₀ + σ₀λ(v)] + Φ(v)c`, `v = (c − x'β₀)/σ₀`. -/
theorem review_8_3_1 (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ t, max t c ∂(gaussianReal μ v) =
      (1 - normCDF ((c - μ) / √(v : ℝ))) * (μ + √(v : ℝ) * millsUpper ((c - μ) / √(v : ℝ))) +
        normCDF ((c - μ) / √(v : ℝ)) * c := by
  have e : (fun t : ℝ => max t c) =
      fun t => (Set.Ioi c).indicator id t + (Set.Iic c).indicator (fun _ => c) t := by
    funext t
    by_cases ht : c < t
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioi c from ht),
        Set.indicator_of_notMem (show t ∉ Set.Iic c from not_le.2 ht), max_eq_left ht.le]
      simp
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi c from ht),
        Set.indicator_of_mem (show t ∈ Set.Iic c from not_lt.1 ht), max_eq_right (not_lt.1 ht),
        zero_add]
  have hid : Integrable id (gaussianReal μ v) := (memLp_id_gaussianReal 1).integrable le_rfl
  rw [e, integral_add (hid.indicator measurableSet_Ioi)
      ((integrable_const c).indicator measurableSet_Iic),
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iic]
  simp only [id, integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
  rw [tn_partial_mean_Ioi μ hv c, tn_prob_Iic μ hv c, millsUpper]
  have hQ : 0 < 1 - normCDF ((c - μ) / √(v : ℝ)) := by
    linarith [ncdf_lt_one ((c - μ) / √(v : ℝ))]
  field_simp

/-- **Hayashi, Review Question 8.3.2**, p. 521: the Tobit Hessian (8.3.12) is negative
semidefinite, `h'H(w; δ, γ)h ≤ 0` (using `λ(−v) + v ≥ 0`, i.e. `λ(t) ≥ t`). -/
theorem review_8_3_2 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l h : Fin (K + 1) → ℝ) :
    h ⬝ᵥ (tobitH c w l *ᵥ h) ≤ 0 := by
  rw [tobit_quad]
  split_ifs
  · nlinarith [sq_nonneg (truncU w ⬝ᵥ h), sq_nonneg ((l (Fin.last K))⁻¹),
      sq_nonneg (truncE K ⬝ᵥ h), mul_nonneg (sq_nonneg ((l (Fin.last K))⁻¹))
        (sq_nonneg (truncE K ⬝ᵥ h))]
  · have h1 := ncdf_millsUpper_pos (truncK c w.2 ⬝ᵥ l)
    have h2 := tn_millsUpper_gt (truncK c w.2 ⬝ᵥ l)
    have h3 : 0 ≤ millsUpper (truncK c w.2 ⬝ᵥ l) *
        (millsUpper (truncK c w.2 ⬝ᵥ l) - truncK c w.2 ⬝ᵥ l) :=
      mul_nonneg h1.le (by linarith)
    nlinarith [sq_nonneg (truncK c w.2 ⬝ᵥ h), mul_nonneg h3 (sq_nonneg (truncK c w.2 ⬝ᵥ h))]

/-! ### §8.5 -/

/-- **Hayashi, Review Question 8.5.1**, p. 537 (the change-of-variable formula): if `ε` has density
`f_ε` and `y = g(ε) = Γ⁻¹(ε − Bx)` with `Γ` nonsingular, then `y` has density
`|det Γ| f_ε(Γy + Bx)`: for every nonnegative measurable `q`,
`∫ q(Γ⁻¹(ε − Bx)) f_ε(ε) dε = ∫ q(y) |det Γ| f_ε(Γy + Bx) dy`. -/
theorem review_8_5_1 {M : Type*} [Fintype M] [DecidableEq M] {G : Matrix M M ℝ}
    (hG : G.det ≠ 0) (b : M → ℝ) {fε q : (M → ℝ) → ℝ≥0∞} (hf : Measurable fε)
    (hq : Measurable q) :
    ∫⁻ e, q (G⁻¹ *ᵥ (e - b)) * fε e =
      ∫⁻ y, ENNReal.ofReal |G.det| * fε (G *ᵥ y + b) * q y := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  set hfun : (M → ℝ) → ℝ≥0∞ := fun e => q (G⁻¹ *ᵥ (e - b)) * fε e
  have hcont : Continuous fun e : M → ℝ => G⁻¹ *ᵥ (e - b) :=
    Continuous.matrix_mulVec continuous_const (continuous_id.sub continuous_const)
  have hhm : Measurable hfun := (hq.comp hcont.measurable).mul hf
  have hsub : ∀ y, hfun (G *ᵥ y + b) = q y * fε (G *ᵥ y + b) := fun y => by
    simp only [hfun, add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul _ hGu, one_mulVec]
  have hLm : Measurable (Matrix.toLin' G) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi
    (f := Matrix.toLin' G) (by rw [LinearMap.det_toLin']; exact hG)
  have key : ∫⁻ y, hfun (G *ᵥ y + b) = ENNReal.ofReal |(G.det)⁻¹| * ∫⁻ e, hfun e := by
    have h1 : ∫⁻ y, hfun (G *ᵥ y + b) =
        ∫⁻ e, hfun (e + b) ∂(Measure.map (Matrix.toLin' G) volume) := by
      rw [lintegral_map (f := fun e => hfun (e + b))
        (hhm.comp (measurable_id.add measurable_const)) hLm]
      rfl
    rw [h1, hmap, lintegral_smul_measure, LinearMap.det_toLin', lintegral_add_right_eq_self,
      smul_eq_mul]
  have hprod : ENNReal.ofReal |G.det| * ENNReal.ofReal |(G.det)⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hG, abs_one,
      ENNReal.ofReal_one]
  calc ∫⁻ e, q (G⁻¹ *ᵥ (e - b)) * fε e = ∫⁻ e, hfun e := rfl
    _ = ENNReal.ofReal |G.det| * ∫⁻ y, hfun (G *ᵥ y + b) := by
        rw [key, ← mul_assoc, hprod, one_mul]
    _ = ∫⁻ y, ENNReal.ofReal |G.det| * fε (G *ᵥ y + b) * q y := by
        rw [← lintegral_const_mul (f := fun y => hfun (G *ᵥ y + b)) _
          (hhm.comp ((Continuous.matrix_mulVec continuous_const continuous_id).add
            continuous_const).measurable)]
        refine lintegral_congr fun y => ?_
        rw [hsub, mul_assoc, mul_comm (q y)]

/-- **Hayashi, Review Question 8.5.1**, p. 537 (the log likelihood): with `f_ε` the `N(0, Σ)`
density (8.4.6), the log of the density `|det Γ| f_ε(Γy + Bx)` of `y | x` is (8.5.19), i.e.
(8.5.16), using `log(abs|Γ|) = ½log(|Γ|²)`. -/
theorem review_8_5_1_loglik {M K : Type*} [Fintype M] [DecidableEq M] [Fintype K]
    {G S : Matrix M M ℝ} (hG : G.det ≠ 0) (hS : S.PosDef) (B : Matrix M K ℝ) (y : M → ℝ)
    (x : K → ℝ) :
    Real.log (|G.det| * mvrDens (G *ᵥ y + B *ᵥ x) x 0 S) = fimlLogF y x G B S := by
  have hd : 0 < mvrDens (G *ᵥ y + B *ᵥ x) x 0 S := by
    unfold mvrDens
    have := hS.det_pos
    positivity
  rw [Real.log_mul (abs_ne_zero.2 hG) hd.ne', (eq_8_4_6_7 _ x 0 hS).1, mvrLogF, fimlLogF,
    det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, Real.log_pow, Real.log_abs]
  simp only [transpose_zero, zero_mulVec, sub_zero]
  push_cast
  ring

/-- **Hayashi, Review Question 8.5.2**, p. 537 (instruments outside the system): if `x_K`
(`none`) appears in no equation, the reduced-form coefficients on it vanish (`Π₀ = [Π̃₀; 0']`), so
`Π₀'x = Π̃₀'x̃`. Since `y = Π₀'x + v` with `E(xv') = 0` (hence also `E(x̃v') = 0`), the least
squares projections agree: `Ê*(y_m | x) = Π₀'x = Π̃₀'x̃ = Ê*(y_m | x̃)`. -/
theorem review_8_5_2 {M K : Type*} [Fintype K] (P0 : Matrix (Option K) M ℝ)
    (h0 : ∀ m, P0 none m = 0) (x : Option K → ℝ) :
    P0ᵀ *ᵥ x = (P0.submatrix some id)ᵀ *ᵥ fun k => x (some k) := by
  ext m
  simp [mulVec, dotProduct, Fintype.sum_option, h0]

/-- **Hayashi, Review Question 8.5.3**, pp. 537–538: in the SUR model (`z_t1`, `z_t2` subvectors of
`x_t`) two dependent variables cannot coincide. If `y_t1 = y_t2` then `ε_t1 − ε_t2 = x_t'α`; the
orthogonality conditions `E(x_tε_t') = 0` and nonsingular `E(x_tx_t')` force `α = 0`, so
`E[(ε_t1 − ε_t2)²] = 0` and `Σ₀ = E(ε_tε_t')` is not positive definite. -/
theorem review_8_5_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {x : Ω → Fin p → ℝ} (hx : ∀ i, MemLp (fun ω => x ω i) 2 P)
    (hdet : (ebasMxx P x).det ≠ 0) {e1 e2 : Ω → ℝ} (he1 : MemLp e1 2 P) (he2 : MemLp e2 2 P)
    (h1 : ∀ k, ∫ ω, x ω k * e1 ω ∂P = 0) (h2 : ∀ k, ∫ ω, x ω k * e2 ω ∂P = 0) (α : Fin p → ℝ)
    (hα : ∀ ω, e1 ω - e2 ω = x ω ⬝ᵥ α) :
    α = 0 ∧ ¬ (Matrix.of ![![∫ ω, e1 ω * e1 ω ∂P, ∫ ω, e1 ω * e2 ω ∂P],
      ![∫ ω, e2 ω * e1 ω ∂P, ∫ ω, e2 ω * e2 ω ∂P]]).PosDef := by
  have hα0 : α = 0 := by
    have hzero : ebasMxx P x *ᵥ α = 0 := by
      funext k
      rw [ebas_mulVec hx α k, Pi.zero_apply]
      have e : (fun ω => x ω k * (x ω ⬝ᵥ α)) = fun ω => x ω k * e1 ω - x ω k * e2 ω := by
        funext ω
        rw [← hα, mul_sub]
      have i1 : Integrable (fun ω => x ω k * e1 ω) P := (hx k).integrable_mul he1
      have i2 : Integrable (fun ω => x ω k * e2 ω) P := (hx k).integrable_mul he2
      rw [e, integral_sub i1 i2, h1, h2, sub_zero]
    have hu : IsUnit (ebasMxx P x).det := isUnit_iff_ne_zero.2 hdet
    rw [← one_mulVec α, ← nonsing_inv_mul _ hu, ← mulVec_mulVec, hzero, mulVec_zero]
  refine ⟨hα0, fun hpd => ?_⟩
  have hv : (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  have hpos := hpd.dotProduct_mulVec_pos hv
  have hdiff : ∀ ω, e1 ω - e2 ω = 0 := fun ω => by rw [hα, hα0, dotProduct_zero]
  have he : ∀ ω, e2 ω = e1 ω := fun ω => by linarith [hdiff ω]
  simp only [he, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val_zero,
    cons_val_one] at hpos
  linarith

/-! ### §8.6 -/

/-- **Hayashi, Review Question 8.6.1(b)**, p. 543: with `σ^{mh}` the elements of `Σ₀⁻¹`,
`σ¹¹σ₁₂ + σ¹²σ₂₂ = 0`; hence if `(1/n)Σy_{t2}ε_{t1} → σ₁₂` and `(1/n)Σy_{t2}v_t → σ₂₂`, then
`σ¹¹(1/n)Σy_{t2}ε_{t1} + σ¹²(1/n)Σy_{t2}v_t → 0`. The limits are the population moments:
`E(y_{t2}ε_{t1}) = E(ε_{t1}v_t) = σ₁₂` when `y_{t2} = β₀x_t + v_t` and `E(x_tε_{t1}) = 0`. -/
theorem review_8_6_1_b {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.det ≠ 0) {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 (S 0 1))) (hb : Tendsto b atTop (𝓝 (S 1 1))) :
    S⁻¹ 0 0 * S 0 1 + S⁻¹ 0 1 * S 1 1 = 0 ∧
      Tendsto (fun n => S⁻¹ 0 0 * a n + S⁻¹ 0 1 * b n) atTop (𝓝 0) := by
  have h : S⁻¹ 0 0 * S 0 1 + S⁻¹ 0 1 * S 1 1 = 0 := by
    have := congrFun (congrFun (nonsing_inv_mul S (isUnit_iff_ne_zero.2 hS)) 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  refine ⟨h, ?_⟩
  have := (ha.const_mul (S⁻¹ 0 0)).add (hb.const_mul (S⁻¹ 0 1))
  rwa [h] at this

/-- **Hayashi, Review Question 8.6.1(a)**, p. 543: in the system `y₁ = γ₀y₂ + ε₁`,
`y₂ = β₀x + v` with the common instrument `x` and known `Σ₀` (`σ^{mh}` the elements of `Σ₀⁻¹`),
the SUR estimator `(γ̂, β̂)' = Â⁻¹ĉ` ((4.5.12) with (4.5.13′)–(4.5.14′)) has sampling error
`Â⁻¹[σ¹¹(1/n)Σy₂ε₁ + σ¹²(1/n)Σy₂v ; σ²¹(1/n)Σxε₁ + σ²²(1/n)Σxv]`. -/
theorem review_8_6_1_a {n : ℕ} (x e1 v : Fin n → ℝ) (g0 b0 s11 s12 s21 s22 : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (hAdef : A = !![s11 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * (b0 * x t + v t)),
      s12 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * x t);
      s21 * ((n : ℝ)⁻¹ * ∑ t, x t * (b0 * x t + v t)), s22 * ((n : ℝ)⁻¹ * ∑ t, x t * x t)]) :
    A⁻¹ *ᵥ ![s11 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * (g0 * (b0 * x t + v t) + e1 t)) +
        s12 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * (b0 * x t + v t)),
      s21 * ((n : ℝ)⁻¹ * ∑ t, x t * (g0 * (b0 * x t + v t) + e1 t)) +
        s22 * ((n : ℝ)⁻¹ * ∑ t, x t * (b0 * x t + v t))] - ![g0, b0] =
    A⁻¹ *ᵥ ![s11 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * e1 t) +
        s12 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * v t),
      s21 * ((n : ℝ)⁻¹ * ∑ t, x t * e1 t) + s22 * ((n : ℝ)⁻¹ * ∑ t, x t * v t)] := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  set d := ![s11 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * e1 t) +
        s12 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * v t),
      s21 * ((n : ℝ)⁻¹ * ∑ t, x t * e1 t) + s22 * ((n : ℝ)⁻¹ * ∑ t, x t * v t)]
  have hc : ![s11 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * (g0 * (b0 * x t + v t) + e1 t)) +
        s12 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * (b0 * x t + v t)),
      s21 * ((n : ℝ)⁻¹ * ∑ t, x t * (g0 * (b0 * x t + v t) + e1 t)) +
        s22 * ((n : ℝ)⁻¹ * ∑ t, x t * (b0 * x t + v t))] = A *ᵥ ![g0, b0] + d := by
    rw [hAdef]
    ext i
    fin_cases i <;>
    · simp only [d, mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
  rw [hc, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, add_sub_cancel_left]

/-- Hayashi, Review Question 8.6.1(b), hint (p. 543): if `y₂ = β₀x + v` with `E(xε₁) = 0`, then
`E(y₂ε₁) = E(ε₁v)` (`= σ₁₂`) and `E(y₂v) = β₀E(xv) + E(v²)` (`= σ₂₂` when also `E(xv) = 0`). -/
theorem review_8_6_1_hint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x e1 v : Ω → ℝ}
    (hx : MemLp x 2 P) (he : MemLp e1 2 P) (hv : MemLp v 2 P) (β : ℝ)
    (h0 : ∫ ω, x ω * e1 ω ∂P = 0) (h0' : ∫ ω, x ω * v ω ∂P = 0) :
    ∫ ω, (β * x ω + v ω) * e1 ω ∂P = ∫ ω, e1 ω * v ω ∂P ∧
      ∫ ω, (β * x ω + v ω) * v ω ∂P = ∫ ω, v ω * v ω ∂P := by
  have e1' : (fun ω => (β * x ω + v ω) * e1 ω) = fun ω => β * (x ω * e1 ω) + e1 ω * v ω := by
    funext ω; ring
  have e2' : (fun ω => (β * x ω + v ω) * v ω) = fun ω => β * (x ω * v ω) + v ω * v ω := by
    funext ω; ring
  have i1 : Integrable (fun ω => β * (x ω * e1 ω)) P := (hx.integrable_mul he).const_mul β
  have i2 : Integrable (fun ω => e1 ω * v ω) P := he.integrable_mul hv
  have i3 : Integrable (fun ω => β * (x ω * v ω)) P := (hx.integrable_mul hv).const_mul β
  have i4 : Integrable (fun ω => v ω * v ω) P := hv.integrable_mul hv
  rw [e1', e2', integral_add i1 i2, integral_add i3 i4, integral_const_mul, integral_const_mul,
    h0, h0']
  simp

/-! ### §8.7 -/

/-- **Hayashi, Review Question 8.7.1(a)**, p. 550: the score of the conditional AR(1) log
likelihood (8.7.17) at observation `t` is that of the normal regression with `x_t = (1, y_{t−1})'`
(Ch 7's (7.3.17)): `s = [x_t(y_t − x_t'β)/σ²; −1/(2σ²) + (y_t − x_t'β)²/(2σ⁴)]`, as a derivative
along every direction `d`. -/
theorem review_8_7_1_a (y : ℕ → ℝ) (t : ℕ) {θ : (Fin 2 → ℝ) × ℝ} (hσ : 0 < θ.2)
    (d : (Fin 2 → ℝ) × ℝ) :
    HasDerivAt (fun s : ℝ => nrLogF (ar1W y t ()) (θ + s • d)) (rnScore (ar1W y t ()) θ d) 0 :=
  eq_7_3_17_score (ar1W y t ()) hσ d

/-- **Hayashi, Review Question 8.7.1(b)–(d)**, pp. 550–551: if `ε_t = y_t − x_t'β₀ ~ N(0, σ₀²)` is
independent of the past `F = σ(y_{t−1}, y_{t−2}, …)` and the regressors `x_t` (here
`(1, y_{t−1})'`, or `(1, y_{t−1}, …, y_{t−p})'` for AR(p)) are functions `φ` of the past, then
`E[s(w_t; θ₀) | F] = 0`: `E[x_tε_t/σ₀² | F] = 0` and `E[−1/(2σ₀²) + ε_t²/(2σ₀⁴) | F] = 0`. As
`s(w_t; θ₀)` is a function of `(y_t, y_{t−1}, …)`, `{s(w_t; θ₀)}` is a martingale difference
sequence. -/
theorem review_8_7_1_b {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {past : Ω → Z} (hpast : Measurable past)
    {ε : Ω → ℝ} (hεm : Measurable ε) {s2 : ℝ} (hs : 0 < s2)
    (hlaw : HasLaw ε (gaussianReal 0 (Real.toNNReal s2)) P)
    (hind : Indep (MeasurableSpace.comap ε inferInstance)
      (MeasurableSpace.comap past inferInstance) P)
    {p : ℕ} {φ : Z → Fin p → ℝ} (hφ : Measurable φ)
    (hxi : ∀ i, Integrable (fun ω => φ (past ω) i * (ε ω / s2)) P) :
    (∀ i, P[fun ω => φ (past ω) i * (ε ω / s2) | MeasurableSpace.comap past inferInstance]
        =ᵐ[P] 0) ∧
      P[fun ω => -1 / (2 * s2) + ε ω ^ 2 / (2 * s2 ^ 2) | MeasurableSpace.comap past inferInstance]
        =ᵐ[P] 0 := by
  have hle : MeasurableSpace.comap ε inferInstance ≤ mΩ := hεm.comap_le
  have hF : MeasurableSpace.comap past inferInstance ≤ mΩ := hpast.comap_le
  have hmom : ∀ a b c' : ℝ, ∫ ω, (a + b * ε ω + c' * ε ω ^ 2) ∂P = a + c' * s2 := fun a b c' => by
    have h := rn_gauss_moments hs a b c' 0 0
    simp only [zero_mul, add_zero, mul_zero] at h
    rw [← h]
    exact (hlaw.integral_comp (f := fun e => a + b * e + c' * e ^ 2)
      (by fun_prop : Continuous fun e : ℝ => a + b * e + c' * e ^ 2).aestronglyMeasurable)
  have hfun : ∀ ψ : ℝ → ℝ, Measurable ψ →
      StronglyMeasurable[MeasurableSpace.comap ε inferInstance] fun ω => ψ (ε ω) :=
    fun ψ hψ => (hψ.comp (comap_measurable ε)).stronglyMeasurable
  have hε : P[fun ω => ε ω / s2 | MeasurableSpace.comap past inferInstance] =ᵐ[P] 0 := by
    refine (condExp_indep_eq hle hF (hfun (fun e => e / s2) (by fun_prop)) hind).trans ?_
    refine ae_of_all _ fun ω => ?_
    have := hmom 0 (1 / s2) 0
    simp only [zero_add, zero_mul, add_zero, Pi.zero_apply] at this ⊢
    rw [← this]
    congr 1
    funext ω
    ring
  refine ⟨fun i => ?_, ?_⟩
  · have hεi : Integrable (fun ω => ε ω / s2) P := by
      have hid : Integrable id (P.map ε) := by
        rw [hlaw.map_eq]
        exact (memLp_id_gaussianReal 1).integrable le_rfl
      exact ((integrable_map_measure aestronglyMeasurable_id hεm.aemeasurable).1 hid).div_const s2
    have hxm : StronglyMeasurable[MeasurableSpace.comap past inferInstance]
        fun ω => φ (past ω) i :=
      (((measurable_pi_apply i).comp hφ).comp (comap_measurable past)).stronglyMeasurable
    refine (condExp_mul_of_stronglyMeasurable_left hxm (hxi i) hεi).trans ?_
    filter_upwards [hε] with ω hω
    simp only [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]
  · refine (condExp_indep_eq hle hF
      (hfun (fun e => -1 / (2 * s2) + e ^ 2 / (2 * s2 ^ 2)) (by fun_prop)) hind).trans ?_
    refine ae_of_all _ fun ω => ?_
    have := hmom (-1 / (2 * s2)) 0 (1 / (2 * s2 ^ 2))
    simp only [zero_mul, add_zero, Pi.zero_apply] at this ⊢
    have e : (fun ω => -1 / (2 * s2) + ε ω ^ 2 / (2 * s2 ^ 2)) =
        fun ω => -1 / (2 * s2) + 1 / (2 * s2 ^ 2) * ε ω ^ 2 := by
      funext ω; ring
    rw [e, this]
    field_simp
    ring

end Hayashi.MaximumLikelihoodExamples
