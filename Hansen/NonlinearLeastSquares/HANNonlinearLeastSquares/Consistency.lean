/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonlinearLeastSquares.Models
import HANMEstimators.Consistency
import HANConditionalExpectation.CEF

/-!
# Identification, estimation and consistency of NLLS (Hansen §§23.2–23.4, 23.10)

Hansen, *Econometrics* (2022), §§23.2–23.4, pp. 773–777, and the proof of Theorem 23.1 in §23.10,
pp. 786–787. An observation `W` (in any measurable space `E`) carries the dependent variable
`Y = yF W` and the regressors `X = xF W`; the regression function is `m(x, θ)`,
`θ ∈ ℝᵖ`. The general m-estimator theory is Hansen's Chapter 22 (`Hansen.MEstimators`, proved in
F6); following decision 1 of the programme, Chapter 23 verifies its conditions for NLLS.

* `nllsRho`, `nlls_Sn` (§23.3): NLLS is the m-estimator with `ρ = (Y − m(X, θ))²`; with a
  linear `m` it is OLS (`nlls_ols`).
* (23.5), §23.2: under correct specification `m(X, θ₀) = E[Y | X]` and `E Y² < ∞`, `θ₀`
  minimises `S(θ) = E(Y − m(X, θ))²` (`eq_23_5`, from Theorem 2.7, the CEF is the best
  predictor; `eq_23_5_decomp`: `S(θ) = S(θ₀) + E(m(X, θ₀) − m(X, θ))²`), and it is the unique
  minimiser on `Θ` iff `m(X, θ) ≠ m(X, θ₀)` with positive probability for every `θ ≠ θ₀`
  (`eq_23_5_identified`, F6 `review_7_2_2`).
* Proof of Theorem 23.1, the `c_r` step: `(Y − m(X, θ))² ≤ 2Y² + 2 m̄(X)²` (`theorem_23_1_cr`).
* **Theorem 23.1** (`theorem_23_1`): under Assumption 23.1 the NLLS estimator is consistent, a
  corollary of Theorem 22.3 (`Hansen.MEstimators.theorem_22_3`). Assumption 23.1 is stated as
  hypotheses (no bundle); measurability of `m(·, θ)`, `Y` and `X`, implicit in Hansen, is
  explicit. Non-vacuity: `theorem_23_1_instance` (i.i.d. fair coin tosses, `m(x, θ) = θ`,
  `Θ = [0, 1]`).
-/

namespace Hansen.NonlinearLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics (RandomSample)
open Econometrics.ExtremumEstimators (mObjective IsMEstimatorMin)
open Hansen.MEstimators (IsIdentifiedBy)

/-! ### The NLLS criterion -/

/-- Hansen, §23.3, p. 774: the NLLS loss `ρ(W, θ) = (Y − m(X, θ))²` of an observation `W` with
`Y = yF W` and `X = xF W`. -/
def nllsRho {E Xs T : Type*} (yF : E → ℝ) (xF : E → Xs) (m : Xs → T → ℝ) (w : E) (θ : T) : ℝ :=
  (yF w - m (xF w) θ) ^ 2

/-- Hansen, §23.3, p. 774: the sample criterion `Sₙ(θ) = (1/n) Σ (Yᵢ − m(Xᵢ, θ))²`; NLLS is the
m-estimator (F6 `mObjective`, `IsMEstimatorMin`) with `ρ = (Y − m(X, θ))²`. -/
theorem nlls_Sn {Ω E Xs T : Type*} (yF : E → ℝ) (xF : E → Xs) (m : Xs → T → ℝ)
    (W : ℕ → Ω → E) (n : ℕ) (ω : Ω) (θ : T) :
    mObjective (nllsRho yF xF m) W n ω θ =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (yF (W t ω) - m (xF (W t ω)) θ) ^ 2 := rfl

/-- Hansen, §23.3, p. 774: "It includes OLS as the special case when `m(Xᵢ, θ)` is linear in
`θ`": with `m(x, θ) = x'θ` the NLLS criterion is the OLS criterion `(1/n) Σ (Yᵢ − Xᵢ'θ)²`. -/
theorem nlls_ols {Ω E : Type*} {p : ℕ} (yF : E → ℝ) (xF : E → Fin p → ℝ) (W : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) (θ : Fin p → ℝ) :
    mObjective (nllsRho yF xF fun x θ => x ⬝ᵥ θ) W n ω θ =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (yF (W t ω) - xF (W t ω) ⬝ᵥ θ) ^ 2 := rfl

/-! ### Identification (23.5) -/

/-- Hansen, §23.2, p. 773–774: the decomposition behind (23.5): under correct specification
`E[Y | X] = m(X, θ₀)`, `S(θ) = E(Y − m(X, θ))² = S(θ₀) + E(m(X, θ₀) − m(X, θ))²`
(F6 `eq_7_2_8`). -/
theorem eq_23_5_decomp {Ω Xs T : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace Xs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → Xs} (hX : Measurable X)
    {m : Xs → T → ℝ} {θ₀ θ : T} (hm₀ : Measurable fun x => m x θ₀) (hm : Measurable fun x => m x θ)
    (hcm : P[Y | MeasurableSpace.comap X mX] =ᵐ[P] fun ω => m (X ω) θ₀) (hY : MemLp Y 2 P)
    (hL₀ : MemLp (fun ω => m (X ω) θ₀) 2 P) (hL : MemLp (fun ω => m (X ω) θ) 2 P) :
    ∫ ω, (Y ω - m (X ω) θ) ^ 2 ∂P =
      ∫ ω, (Y ω - m (X ω) θ₀) ^ 2 ∂P + ∫ ω, (m (X ω) θ₀ - m (X ω) θ) ^ 2 ∂P :=
  Econometrics.ExtremumEstimators.eq_7_2_8 hX hm₀ hm hcm hY hL₀ hL

/-- Hansen, (23.5), p. 773: "Since the conditional expectation is the best mean-squared
predictor it follows that the true parameter `θ₀` satisfies `θ₀ = argmin_Θ S(θ)`": under correct
specification and `E Y² < ∞`, `θ₀` minimises `S(θ) = E(Y − m(X, θ))²` over every `Θ ∋ θ₀`
(Hansen's Theorem 2.7, `Hansen.ConditionalExpectation.theorem_2_7_sigma`). -/
theorem eq_23_5 {Ω Xs T : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace Xs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → Xs} (hX : Measurable X)
    {m : Xs → T → ℝ} {Θ : Set T} {θ₀ : T} (hm : ∀ θ ∈ Θ, Measurable fun x => m x θ)
    (hcm : P[Y | MeasurableSpace.comap X mX] =ᵐ[P] fun ω => m (X ω) θ₀) (hY : MemLp Y 2 P)
    (hL : ∀ θ ∈ Θ, MemLp (fun ω => m (X ω) θ) 2 P) :
    IsMinOn (fun θ => ∫ ω, (Y ω - m (X ω) θ) ^ 2 ∂P) Θ θ₀ := by
  rw [isMinOn_iff]
  intro θ hθ
  have h := Hansen.ConditionalExpectation.theorem_2_7_sigma hX.comap_le hY
    (((hm θ hθ).comp (comap_measurable X)).stronglyMeasurable) (hL θ hθ)
  have e : ∫ ω, (Y ω - P[Y | MeasurableSpace.comap X mX] ω) ^ 2 ∂P =
      ∫ ω, (Y ω - m (X ω) θ₀) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hcm] with ω hω
    rw [hω]
  rwa [e] at h

/-- Hansen, §23.2, pp. 773–774: "the parameter is point identified if `θ₀` is unique": under
correct specification `θ₀ ∈ Θ` is the unique minimiser of `S` on `Θ` iff `m(X, θ) ≠ m(X, θ₀)`
with positive probability for every `θ ≠ θ₀` in `Θ` (F6 `review_7_2_2`). -/
theorem eq_23_5_identified {Ω Xs T : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace Xs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → Xs} (hX : Measurable X)
    {m : Xs → T → ℝ} {Θ : Set T} {θ₀ : T} (hθ₀ : θ₀ ∈ Θ) (hm : ∀ θ, Measurable fun x => m x θ)
    (hcm : P[Y | MeasurableSpace.comap X mX] =ᵐ[P] fun ω => m (X ω) θ₀) (hY : MemLp Y 2 P)
    (hL : ∀ θ, MemLp (fun ω => m (X ω) θ) 2 P) :
    IsIdentifiedBy (fun θ => ∫ ω, (Y ω - m (X ω) θ) ^ 2 ∂P) Θ θ₀ ↔
      ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | m (X ω) θ ≠ m (X ω) θ₀} ≠ 0 := by
  rw [← Econometrics.ExtremumEstimators.review_7_2_2 hX hm hcm hY hL]
  exact ⟨fun h => h.2, fun h => ⟨hθ₀, h⟩⟩

/-! ### Theorem 23.1 -/

/-- Hansen, proof of Theorem 23.1, p. 786: by the `c_r` inequality (B.5) and `|m(X, θ)| ≤ m̄(X)`,
`(Y − m(X, θ))² ≤ 2Y² + 2m̄(X)²`. -/
theorem theorem_23_1_cr {y μ mb : ℝ} (h : |μ| ≤ mb) : (y - μ) ^ 2 ≤ 2 * y ^ 2 + 2 * mb ^ 2 := by
  have h1 : μ ^ 2 ≤ mb ^ 2 := by
    rw [← sq_abs μ]
    exact pow_le_pow_left₀ (abs_nonneg μ) h 2
  nlinarith [sq_nonneg (y + μ)]

/-- **Theorem 23.1** (Hansen, p. 777), consistency of NLLS. Under Assumption 23.1: (1) the
observations `Wᵢ` (with `Yᵢ = yF Wᵢ`, `Xᵢ = xF Wᵢ`) are i.i.d.; (2) `m(X, θ)` is continuous in
`θ ∈ Θ` with probability one; (3) `E Y² < ∞`; (4) `|m(X, θ)| ≤ m̄(X)` on `Θ` with `E m̄(X)² < ∞`;
(5) `Θ` is compact; (6) `S(θ) > S(θ₀)` for all `θ ≠ θ₀` (with `θ₀ ∈ Θ`); and measurability of
`Y`, `X` and each `m(·, θ)`: every NLLS estimator `θ̂ = argmin_Θ Sₙ(θ)` satisfies `θ̂ →p θ₀`.
The proof verifies the conditions of Theorem 22.3 (`Hansen.MEstimators.theorem_22_3`), the
envelope being `2Y² + 2m̄(X)²` (`theorem_23_1_cr`). -/
theorem theorem_23_1 {Ω E Xs : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace Xs] {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E}
    (hW : RandomSample P W) {yF : E → ℝ} {xF : E → Xs} (hyF : Measurable yF)
    (hxF : Measurable xF) {p : ℕ} {Θ : Set (Fin p → ℝ)} {m : Xs → (Fin p → ℝ) → ℝ}
    (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (m (xF w)) Θ)
    (hY : Integrable (fun ω => yF (W 0 ω) ^ 2) P) {mb : Xs → ℝ}
    (hmb : ∀ x, ∀ θ ∈ Θ, |m x θ| ≤ mb x) (hmbi : Integrable (fun ω => mb (xF (W 0 ω)) ^ 2) P)
    (hΘ : IsCompact Θ) (hmθ : ∀ θ ∈ Θ, Measurable fun x => m x θ) {θ₀ : Fin p → ℝ}
    (hid : IsIdentifiedBy (fun θ => ∫ ω, nllsRho yF xF m (W 0 ω) θ ∂P) Θ θ₀)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsMEstimatorMin (mObjective (nllsRho yF xF m) W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  refine Hansen.MEstimators.theorem_22_3 hW (G := fun w => 2 * yF w ^ 2 + 2 * mb (xF w) ^ 2)
    ?_ ?_ ?_ hΘ ?_ hid hθh
  · filter_upwards [hc] with w hw
    exact (continuousOn_const.sub hw).pow 2
  · exact (hY.const_mul 2).add (hmbi.const_mul 2)
  · intro w θ hθ
    rw [nllsRho, abs_of_nonneg (sq_nonneg _)]
    exact theorem_23_1_cr (hmb (xF w) θ hθ)
  · intro θ hθ
    exact (hyF.sub ((hmθ θ hθ).comp hxF)).pow_const 2

/-! ### Non-vacuity: i.i.d. fair coin tosses -/

open Econometrics.ExtremumEstimators (instP instW instY instΘ) in
/-- The coin model (F6 `instP`, `instW`): a measurable NLLS estimator of the constant regression
`m(x, θ) = θ` on `Θ = [0, 1]` exists (from F6 `inst_mest`, since `−2(Y − θ)²` is F6's
criterion `instM`). -/
theorem nlls_inst_estimator : ∃ θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ),
    (∀ n, Measurable (θh n)) ∧
      IsMEstimatorMin (mObjective (nllsRho instY Prod.snd fun _ θ => θ 0) instW) instΘ θh := by
  obtain ⟨⟨θh, hm, hθh⟩, -⟩ := Econometrics.ExtremumEstimators.inst_mest
  have hobj : ∀ n ω θ, mObjective Econometrics.ExtremumEstimators.instM instW n ω θ =
      -2 * mObjective (nllsRho instY Prod.snd fun _ θ => θ 0) instW n ω θ := by
    intro n ω θ
    simp only [mObjective, nllsRho, Econometrics.ExtremumEstimators.instM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  refine ⟨θh, hm, fun n ω => ?_⟩
  obtain ⟨hmem, hmax⟩ := hθh n ω
  refine ⟨hmem, isMinOn_iff.2 fun θ hθ => ?_⟩
  have := isMaxOn_iff.1 hmax θ hθ
  rw [hobj, hobj] at this
  linarith

open Econometrics.ExtremumEstimators (instP instW instY instΘ mlbθ₀) in
/-- The coin model: `S(θ) = E(Y − θ)² = ((1 − θ)² + θ²)/2` is uniquely minimised on `[0, 1]` at
`θ₀ = 1/2` (Assumption 23.1.6). -/
theorem nlls_inst_identified : IsIdentifiedBy
    (fun θ => ∫ ω, nllsRho instY Prod.snd (fun _ θ => θ 0) (instW 0 ω) θ ∂instP) instΘ mlbθ₀ := by
  have hS : ∀ θ : Fin 1 → ℝ, ∫ ω, nllsRho instY Prod.snd (fun _ θ => θ 0) (instW 0 ω) θ ∂instP =
      ((1 - θ 0) ^ 2 + θ 0 ^ 2) / 2 := by
    intro θ
    rw [Econometrics.ExtremumEstimators.inst_integral
      (fun w => nllsRho instY Prod.snd (fun _ θ => θ 0) w θ)]
    simp [nllsRho, instY]
  refine ⟨Econometrics.ExtremumEstimators.inst_θ₀_mem, fun θ _ hne => ?_⟩
  simp only
  rw [hS, hS]
  have h : θ 0 - 1 / 2 ≠ 0 := fun h =>
    hne (Econometrics.ExtremumEstimators.inst_θ_eq (by linarith))
  have := sq_pos_of_ne_zero h
  simp only [mlbθ₀]
  nlinarith

open Econometrics.ExtremumEstimators (instP instW instY instΘ) in
/-- The coin model: `|m(x, θ)| = |θ| ≤ 1` on `Θ = [0, 1]` (Assumption 23.1.4 with `m̄ = 1`). -/
theorem nlls_inst_bound : ∀ (x : Unit), ∀ θ ∈ instΘ,
    |(fun (_ : Unit) (θ : Fin 1 → ℝ) => θ 0) x θ| ≤ (fun _ => (1 : ℝ)) x := by
  intro x θ hθ
  obtain ⟨h0, h1⟩ := Econometrics.ExtremumEstimators.inst_mem hθ
  simp only
  rw [abs_le]
  constructor <;> linarith

open Econometrics.ExtremumEstimators (instP instW instY instΘ mlbθ₀) in
/-- Non-vacuity of **Theorem 23.1** (`theorem_23_1`): i.i.d. fair coin tosses `Y ∈ {0, 1}` with
no regressor (`X` is the unit) and the constant regression `m(x, θ) = θ` on `Θ = [0, 1]`
(`S(θ) = ((1 − θ)² + θ²)/2`, uniquely minimised at `θ₀ = 1/2`); a measurable NLLS estimator
exists and Theorem 23.1 applies to it. -/
theorem theorem_23_1_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)), (∀ n, Measurable (θh n)) ∧
      IsMEstimatorMin (mObjective (nllsRho instY Prod.snd fun _ θ => θ 0) instW) instΘ θh ∧
      TendstoInMeasure instP θh atTop (fun _ => mlbθ₀) := by
  have hP := Econometrics.ExtremumEstimators.inst_isProbabilityMeasure
  obtain ⟨θh, hm, hmin⟩ := nlls_inst_estimator
  have hy : Measurable instY := measurable_of_countable _
  have hW := Econometrics.ExtremumEstimators.inst_randomSample
  have hY : Integrable (fun ω => instY (instW 0 ω) ^ 2) instP := by
    refine Integrable.of_bound ((hy.comp (hW.measurable 0)).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    obtain ⟨h0, h1⟩ := Econometrics.ExtremumEstimators.inst_y (instW 0 ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hc : ∀ᵐ w ∂(instP.map (instW 0)),
      ContinuousOn ((fun (_ : Unit) (θ : Fin 1 → ℝ) => θ 0) (Prod.snd w)) instΘ :=
    ae_of_all _ fun _ => (continuous_apply 0).continuousOn
  have hcons := theorem_23_1 (yF := instY) (xF := Prod.snd) (m := fun _ θ => θ 0)
    (mb := fun _ => 1) hW hy measurable_snd hc hY nlls_inst_bound (integrable_const _)
    (isCompact_univ_pi fun _ => isCompact_Icc) (fun _ _ => measurable_const)
    nlls_inst_identified hmin
  exact ⟨hP, θh, hm, hmin, hcons⟩

end Hansen.NonlinearLeastSquares
