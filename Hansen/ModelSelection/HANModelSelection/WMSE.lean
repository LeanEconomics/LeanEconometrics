/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.Moments

/-!
# Weighted mean squared error, the selection rule `W > 2K` and linear shrinkage

Hansen, *Econometrics* (2022), §28.2, p. 871 ((28.1)–(28.2), the rule "use `θ̂` if `W > 2K`"),
§28.19, pp. 895–896 ((28.21)–(28.25), Theorem 28.11) and Exercises 28.1, 28.6 and 28.7 (p. 920).

**Setting.** "`θ̂ ~ (θ, V)`" (an estimator with expectation `θ` and covariance matrix `V`) is
`θ̂ = θ + u` with `u` an error vector satisfying Hayashi's `ErrorMoments k P u 1 V` (finite
second moments, mean zero, `var u = V`, `V` positive definite); no distributional assumption is
made. The weighted mean squared error is `wmse θ̃ = E[(θ̃ − θ)'W(θ̃ − θ)]` (`wmse`).

Proved:
* the moment identity `E[(a + cu)'A(a + cu)] = a'Aa + c²tr(AV)` (`wmse_affine_mean`), from
  Hayashi's `moments_quadForm`;
* (28.1) `wmse θ̂ = K` and, for any weight, `tr(WV)` (`eq_28_1`, `wmse_unbiased`); (28.2)
  `wmse 0 = θ'V⁻¹θ = λ` (`eq_28_2`); `E[λ̂] = λ + K` for `λ̂ = θ̂'V⁻¹θ̂` and the unbiased
  `λ̃ = λ̂ − K` (`wmse_lamHat_mean`, Exercise 28.7); the rule `λ̃ > K ↔ W > 2K`
  (`wmse_rule`);
* for `θ̃ = (1 − w)θ̂`: the bias (28.21), variance (28.22) and WMSE (28.23)
  `K(1 − w)² + w²λ` (`eq_28_21`, `eq_28_22`, `eq_28_23`);
* **Theorem 28.11**: `wmse θ̃ < wmse θ̂` iff `0 < w < 2K/(K + λ)`, the minimiser
  `w₀ = K/(K + λ)` and the minimum `Kλ/(K + λ)` (`theorem_28_11`, from the real-variable
  facts `wmse_shrink_lt_iff`, `wmse_shrink_min`); for `λ = K` the minimum is `K/2`;
* the Stein-rule weight (28.24) and estimator (28.25) (`steinWeight`, `steinRule`).
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Hayashi.FiniteSampleOLS

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The weighted mean squared error `wmse θ̃ = E[(θ̃ − θ)'W(θ̃ − θ)]` (Hansen, p. 871). -/
noncomputable def wmse (P : Measure Ω) (θt : Ω → k → ℝ) (θ : k → ℝ) (W : Matrix k k ℝ) : ℝ :=
  ∫ ω, (θt ω - θ) ⬝ᵥ (W *ᵥ (θt ω - θ)) ∂P

/-- The noncentrality `λ = θ'V⁻¹θ` (Hansen, (28.2), p. 871). -/
noncomputable def wmseLam (V : Matrix k k ℝ) (θ : k → ℝ) : ℝ := θ ⬝ᵥ (V⁻¹ *ᵥ θ)

/-- `λ = θ'V⁻¹θ ≥ 0` for `V > 0`. -/
theorem wmse_lam_nonneg {V : Matrix k k ℝ} (hV : V.PosDef) (θ : k → ℝ) : 0 ≤ wmseLam V θ := by
  have := hV.inv.posSemidef.dotProduct_mulVec_nonneg θ
  simpa [wmseLam] using this

omit [DecidableEq k] in
/-- A mean-zero error is centred along every direction: `E[b'u] = 0`. -/
theorem wmse_lin_mean {u : Ω → k → ℝ} {σ2 : ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u σ2 V) (b : k → ℝ) : ∫ ω, b ⬝ᵥ u ω ∂P = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ => ((hu.memLp i).integrable one_le_two).const_mul (b i)]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hu.mean_zero i, mul_zero]

omit [IsProbabilityMeasure P] [DecidableEq k] in
/-- `u'Au` is integrable when `u` has finite second moments. -/
theorem wmse_integrable_quad {u : Ω → k → ℝ} {σ2 : ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u σ2 V) (A : Matrix k k ℝ) :
    Integrable (fun ω => u ω ⬝ᵥ (A *ᵥ u ω)) P := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  simpa [mul_left_comm] using ((hu.memLp i).integrable_mul (hu.memLp j)).const_mul (A i j)

omit [DecidableEq k] in
/-- `b'u` is integrable. -/
theorem wmse_integrable_lin {u : Ω → k → ℝ} {σ2 : ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u σ2 V) (b : k → ℝ) : Integrable (fun ω => b ⬝ᵥ u ω) P := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun i _ => ((hu.memLp i).integrable one_le_two).const_mul (b i)

omit [DecidableEq k] in
/-- The moment identity behind (28.1), (28.2) and (28.23):
`E[(a + cu)'A(a + cu)] = a'Aa + c²σ²tr(AV)` for a mean-zero `u` with `var u = σ²V`. -/
theorem wmse_affine_mean {u : Ω → k → ℝ} {σ2 : ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u σ2 V) (a : k → ℝ) (c : ℝ) (A : Matrix k k ℝ) :
    ∫ ω, (a + c • u ω) ⬝ᵥ (A *ᵥ (a + c • u ω)) ∂P =
      a ⬝ᵥ (A *ᵥ a) + c ^ 2 * (σ2 * (A * V).trace) := by
  have hpt : ∀ ω, (a + c • u ω) ⬝ᵥ (A *ᵥ (a + c • u ω)) =
      a ⬝ᵥ (A *ᵥ a) + c * ((a ᵥ* A + A *ᵥ a) ⬝ᵥ u ω) + c ^ 2 * (u ω ⬝ᵥ (A *ᵥ u ω)) := by
    intro ω
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [dotProduct_mulVec a A (u ω), dotProduct_comm (u ω) (A *ᵥ a)]
    ring
  simp_rw [hpt]
  have i1 : Integrable (fun ω => c * ((a ᵥ* A + A *ᵥ a) ⬝ᵥ u ω)) P :=
    (wmse_integrable_lin hu (a ᵥ* A + A *ᵥ a)).const_mul c
  have i2 : Integrable (fun ω => c ^ 2 * (u ω ⬝ᵥ (A *ᵥ u ω))) P :=
    (wmse_integrable_quad hu A).const_mul (c ^ 2)
  have i0 : Integrable (fun ω => a ⬝ᵥ (A *ᵥ a) + c * ((a ᵥ* A + A *ᵥ a) ⬝ᵥ u ω)) P :=
    (integrable_const _).add i1
  rw [integral_add i0 i2, integral_add (integrable_const _) i1,
    integral_const, integral_const_mul, integral_const_mul, wmse_lin_mean hu,
    moments_quadForm hu A]
  simp

omit [DecidableEq k] in
/-- `(a + cu)'A(a + cu)` is integrable. -/
theorem wmse_affine_integrable {u : Ω → k → ℝ} {σ2 : ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u σ2 V) (a : k → ℝ) (c : ℝ) (A : Matrix k k ℝ) :
    Integrable (fun ω => (a + c • u ω) ⬝ᵥ (A *ᵥ (a + c • u ω))) P := by
  have hpt : (fun ω => (a + c • u ω) ⬝ᵥ (A *ᵥ (a + c • u ω))) = fun ω =>
      a ⬝ᵥ (A *ᵥ a) + c * ((a ᵥ* A + A *ᵥ a) ⬝ᵥ u ω) + c ^ 2 * (u ω ⬝ᵥ (A *ᵥ u ω)) := by
    funext ω
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [dotProduct_mulVec a A (u ω), dotProduct_comm (u ω) (A *ᵥ a)]
    ring
  rw [hpt]
  exact ((integrable_const _).add ((wmse_integrable_lin hu _).const_mul c)).add
    ((wmse_integrable_quad hu A).const_mul (c ^ 2))

omit [DecidableEq k] in
/-- `wmse θ̂ = tr(WV)` for the unbiased `θ̂ = θ + u` (Hansen, p. 871). -/
theorem wmse_unbiased {u : Ω → k → ℝ} {V : Matrix k k ℝ} (hu : ErrorMoments k P u 1 V)
    (θ : k → ℝ) (W : Matrix k k ℝ) : wmse P (fun ω => θ + u ω) θ W = (W * V).trace := by
  have h := wmse_affine_mean hu 0 1 W
  simp only [zero_add, one_smul, zero_dotProduct, one_pow, one_mul] at h
  simp only [wmse, add_sub_cancel_left, h]

/-- **(28.1)** (Hansen, p. 871): with `W = V⁻¹`, `wmse θ̂ = K`. -/
theorem eq_28_1 {u : Ω → k → ℝ} {V : Matrix k k ℝ} (hu : ErrorMoments k P u 1 V)
    (θ : k → ℝ) : wmse P (fun ω => θ + u ω) θ V⁻¹ = Fintype.card k := by
  rw [wmse_unbiased hu, nonsing_inv_mul _ (hu.posDef.isUnit.map detMonoidHom), trace_one]

/-- **(28.2)** (Hansen, p. 871): `wmse` of the estimator `θ̃ = 0` is `θ'V⁻¹θ = λ`. -/
theorem eq_28_2 (θ : k → ℝ) (V : Matrix k k ℝ) :
    wmse P (fun _ => (0 : k → ℝ)) θ V⁻¹ = wmseLam V θ := by
  simp [wmse, wmseLam, integral_const, mulVec_neg]

/-- Hansen, p. 871, and **Exercise 28.7** (p. 920): `E[λ̂] = E[θ̂'V⁻¹θ̂] = λ + K`, so
`λ̃ = λ̂ − K` is unbiased for `λ`. -/
theorem wmse_lamHat_mean {u : Ω → k → ℝ} {V : Matrix k k ℝ} (hu : ErrorMoments k P u 1 V)
    (θ : k → ℝ) :
    ∫ ω, (θ + u ω) ⬝ᵥ (V⁻¹ *ᵥ (θ + u ω)) ∂P = wmseLam V θ + Fintype.card k ∧
      ∫ ω, ((θ + u ω) ⬝ᵥ (V⁻¹ *ᵥ (θ + u ω)) - Fintype.card k) ∂P = wmseLam V θ := by
  have h := wmse_affine_mean hu θ 1 V⁻¹
  simp only [one_smul, one_pow, one_mul] at h
  rw [nonsing_inv_mul _ (hu.posDef.isUnit.map detMonoidHom), trace_one] at h
  refine ⟨h, ?_⟩
  have hi : Integrable (fun ω => (θ + u ω) ⬝ᵥ (V⁻¹ *ᵥ (θ + u ω))) P := by
    simpa using wmse_affine_integrable hu θ 1 V⁻¹
  rw [integral_sub hi (integrable_const _), h, integral_const]
  simp [wmseLam]

/-- Hansen, p. 871: the feasible rule. With `W = θ̂'V⁻¹θ̂` (the Wald statistic) and the unbiased
`λ̃ = W − K`, "select `θ̂` when `λ̃ > K`" is "select `θ̂` when `W > 2K`". -/
theorem wmse_rule (W K : ℝ) : K < W - K ↔ 2 * K < W := by
  constructor <;> intro h <;> linarith

omit [Fintype k] [DecidableEq k] in
/-- **(28.21)** (Hansen, p. 895): `θ̃ = (1 − w)θ̂` has bias `E θ̃ − θ = −wθ`. -/
theorem eq_28_21 {u : Ω → k → ℝ} {V : Matrix k k ℝ} (hu : ErrorMoments k P u 1 V)
    (θ : k → ℝ) (w : ℝ) :
    meanVec P (fun ω => (1 - w) • (θ + u ω)) - θ = -(w • θ) := by
  ext i
  simp only [meanVec, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.neg_apply]
  rw [integral_const_mul, integral_add (integrable_const _)
    ((hu.memLp i).integrable one_le_two), integral_const, hu.mean_zero i]
  simp; ring

/-- **(28.22)** (Hansen, p. 895): `var θ̃ = (1 − w)²V`. -/
theorem eq_28_22 {u : Ω → k → ℝ} {V : Matrix k k ℝ} (hu : ErrorMoments k P u 1 V)
    (θ : k → ℝ) (w : ℝ) :
    varMat P (fun ω => (1 - w) • (θ + u ω)) =
        ((1 - w) • (1 : Matrix k k ℝ)) * V * ((1 - w) • (1 : Matrix k k ℝ))ᵀ ∧
      varMat P (fun ω => (1 - w) • (θ + u ω)) = (1 - w) ^ 2 • V := by
  have h := moments_varMat_affine hu.memLp ((1 - w) • θ) ((1 - w) • (1 : Matrix k k ℝ))
  have e : (fun ω => (1 - w) • (θ + u ω)) =
      fun ω => (1 - w) • θ + ((1 - w) • (1 : Matrix k k ℝ)) *ᵥ u ω := by
    funext ω; rw [smul_mulVec, one_mulVec, smul_add]
  rw [e, h, hu.var_eq, one_smul]
  refine ⟨rfl, ?_⟩
  simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  congr 1; ring

/-- **(28.23)** (Hansen, p. 895): `wmse θ̃ = K(1 − w)² + w²λ` for `θ̃ = (1 − w)θ̂`, `W = V⁻¹`. -/
theorem eq_28_23 {u : Ω → k → ℝ} {V : Matrix k k ℝ} (hu : ErrorMoments k P u 1 V)
    (θ : k → ℝ) (w : ℝ) :
    wmse P (fun ω => (1 - w) • (θ + u ω)) θ V⁻¹ =
      Fintype.card k * (1 - w) ^ 2 + w ^ 2 * wmseLam V θ := by
  have h := wmse_affine_mean hu (-(w • θ)) (1 - w) V⁻¹
  rw [nonsing_inv_mul _ (hu.posDef.isUnit.map detMonoidHom), trace_one] at h
  have e : ∀ ω, (1 - w) • (θ + u ω) - θ = -(w • θ) + (1 - w) • u ω := by
    intro ω; rw [smul_add, sub_smul, one_smul]; abel
  simp only [wmse, e, h, wmseLam, neg_dotProduct, mulVec_neg, dotProduct_neg,
    mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- The real-variable content of Theorem 28.11.1: for `K > 0`, `λ ≥ 0`,
`K(1 − w)² + w²λ < K` iff `0 < w < 2K/(K + λ)`. -/
theorem wmse_shrink_lt_iff {K lam : ℝ} (hK : 0 < K) (hl : 0 ≤ lam) (w : ℝ) :
    K * (1 - w) ^ 2 + w ^ 2 * lam < K ↔ 0 < w ∧ w < 2 * K / (K + lam) := by
  have hKl : 0 < K + lam := by linarith
  have e : K * (1 - w) ^ 2 + w ^ 2 * lam - K = w * (w * (K + lam) - 2 * K) := by ring
  rw [lt_div_iff₀ hKl, ← sub_neg, e]
  constructor
  · intro h
    rcases lt_trichotomy w 0 with hw | hw | hw
    · have : w * (K + lam) - 2 * K < 0 := by nlinarith
      nlinarith
    · rw [hw] at h; simp at h
    · refine ⟨hw, ?_⟩
      by_contra hc
      push Not at hc
      nlinarith
  · rintro ⟨h0, h1⟩
    exact mul_neg_of_pos_of_neg h0 (by linarith)

/-- The real-variable content of Theorem 28.11.2–3: `w₀ = K/(K + λ)` minimises
`K(1 − w)² + w²λ`, with minimum `Kλ/(K + λ)`. -/
theorem wmse_shrink_min {K lam : ℝ} (hK : 0 < K) (hl : 0 ≤ lam) :
    (∀ w, K * (1 - K / (K + lam)) ^ 2 + (K / (K + lam)) ^ 2 * lam ≤
      K * (1 - w) ^ 2 + w ^ 2 * lam) ∧
      K * (1 - K / (K + lam)) ^ 2 + (K / (K + lam)) ^ 2 * lam = K * lam / (K + lam) := by
  have hKl : 0 < K + lam := by linarith
  have hval : K * (1 - K / (K + lam)) ^ 2 + (K / (K + lam)) ^ 2 * lam = K * lam / (K + lam) := by
    field_simp; ring
  refine ⟨fun w => ?_, hval⟩
  rw [hval]
  have e : K * (1 - w) ^ 2 + w ^ 2 * lam - K * lam / (K + lam) =
      (K + lam) * (w - K / (K + lam)) ^ 2 := by field_simp; ring
  nlinarith [sq_nonneg (w - K / (K + lam))]

/-- **Theorem 28.11** (Hansen, p. 896; Exercise 28.6): if `θ̂ ~ (θ, V)` and `θ̃ = (1 − w)θ̂`
(with `K ≥ 1`), then
1. `wmse θ̃ < wmse θ̂` iff `0 < w < 2K/(K + λ)` (Hansen states the "if");
2. `wmse θ̃` is minimised by `w₀ = K/(K + λ)`;
3. the minimised WMSE is `Kλ/(K + λ)`. -/
theorem theorem_28_11 [Nonempty k] {u : Ω → k → ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u 1 V) (θ : k → ℝ) :
    (∀ w : ℝ, wmse P (fun ω => (1 - w) • (θ + u ω)) θ V⁻¹ < wmse P (fun ω => θ + u ω) θ V⁻¹ ↔
      0 < w ∧ w < 2 * Fintype.card k / (Fintype.card k + wmseLam V θ)) ∧
    (∀ w : ℝ, wmse P (fun ω => (1 - Fintype.card k / (Fintype.card k + wmseLam V θ)) • (θ + u ω))
        θ V⁻¹ ≤ wmse P (fun ω => (1 - w) • (θ + u ω)) θ V⁻¹) ∧
    wmse P (fun ω => (1 - Fintype.card k / (Fintype.card k + wmseLam V θ)) • (θ + u ω)) θ V⁻¹ =
      Fintype.card k * wmseLam V θ / (Fintype.card k + wmseLam V θ) := by
  have hK : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hl := wmse_lam_nonneg hu.posDef θ
  obtain ⟨hmin, hval⟩ := wmse_shrink_min hK hl
  refine ⟨fun w => ?_, fun w => ?_, ?_⟩
  · rw [eq_28_23 hu, eq_28_1 hu]; exact wmse_shrink_lt_iff hK hl w
  · rw [eq_28_23 hu θ, eq_28_23 hu θ w]; exact hmin w
  · rw [eq_28_23 hu]; exact hval

/-- Hansen, p. 896: "if `λ = K` then `wmse θ̃ = K/2`" at the optimal weight. -/
theorem wmse_shrink_lam_eq_K {K : ℝ} (hK : 0 < K) : K * K / (K + K) = K / 2 := by
  field_simp; ring

/-- Hansen, (28.24), p. 896: the estimated shrinkage weight `ŵ = K/(θ̂'V⁻¹θ̂)`, the optimal
weight `K/(K + λ)` with `K + λ` replaced by its unbiased estimator `θ̂'V⁻¹θ̂` (Exercise 28.7). -/
noncomputable def steinWeight (c : ℝ) (V : Matrix k k ℝ) (θh : k → ℝ) : ℝ :=
  c / (θh ⬝ᵥ (V⁻¹ *ᵥ θh))

/-- Hansen, (28.25), p. 896: the Stein-rule estimator `θ̃ = (1 − c/(θ̂'V⁻¹θ̂))θ̂`. -/
noncomputable def steinRule (c : ℝ) (V : Matrix k k ℝ) (θh : k → ℝ) : k → ℝ :=
  (1 - steinWeight c V θh) • θh

end Hansen.ModelSelection
