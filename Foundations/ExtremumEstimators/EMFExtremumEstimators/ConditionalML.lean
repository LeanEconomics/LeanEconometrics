/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.AsymptoticNormality
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import StructuralEstimation.GMLemma1211

/-!
# Asymptotic normality of (conditional) ML and Hansen's Theorem 22.4 (Hayashi §7.3, pp. 474–476;
Analytical Exercise 2, pp. 502–503; Hansen §§22.6, 22.8)

* `eq_7_3_12`: for i.i.d. data and a square-integrable score with mean zero,
  `√n (1/n) Σ s(w_t; θ₀) →d N(0, E[ss'])` (Lindeberg–Lévy; Miao's `lemma_12_1_1_iid`).
* `exercise_7_2_a`, `exercise_7_2_b`, `exercise_7_2_hessian` (Analytical Exercise 2): if
  `∫ f(y | x; θ) dy = 1` near `θ₀` and differentiation under the integral is justified by
  integrable bounds on the first and second derivatives of `f` (Newey–McFadden Lemma 3.6, the
  "technical condition" of p. 475), then `∫ s(w; θ) f(y | x; θ) dy = 0` and
  `−∫ H(w; θ₀) f dy = ∫ s s' f dy` (the conditional score has mean zero and the conditional
  information matrix equality holds), where `s = ∂ log f/∂θ` and `H = ∂² log f/∂θ∂θ'`.
* `prop_7_9`: **Proposition 7.9** for i.i.d. data: `√n(θ̂ − θ₀) →d N(0, −E[H]⁻¹)`, and
  `−E[H]⁻¹ = E[ss']⁻¹` ((7.3.13), `eq_7_3_13`).
* `eq_7_3_14`, `eq_7_3_15`: the two estimators of `Avar(θ̂)`; the second under a uniform
  convergence condition on the outer product of the scores (the "additional assumption" the text
  cites from Newey–McFadden Theorem 4.4).
* `eq_22_3`: the population first-order condition `E ψ(θ₀) = 0` at an interior minimiser of
  `S(θ) = E ρ(θ)` (Hansen (22.3)), with the interchange justified by an integrable bound.
* `theorem_22_4`: **Hansen Theorem 22.4** for i.i.d. data with a continuously differentiable
  score (Hansen's Lipschitz Assumption 4 is replaced by differentiability of `ψ` with a dominated,
  continuous derivative: the Lipschitz route needs the stochastic equicontinuity of PSE
  Theorem 18.5, an empirical-process result deferred by proposal decision 6). `V = Q⁻¹ΩQ⁻¹`.
* `eq_22_5`: the sandwich estimator `V̂ = Q̂⁻¹Ω̂Q̂⁻¹` of Hansen (22.5) is consistent.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Miao.StructuralEstimation Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω]

/-! ### The central limit theorem for the score -/

/-- `(−M)⁻¹ = −M⁻¹`. -/
theorem cml_inv_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.det ≠ 0) : (-M)⁻¹ = -M⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM)])

/-- Miao's `gm_covMat` (the matrix `E[uu']`) is symmetric. -/
theorem cml_covMat_transpose {p : ℕ} (P : Measure Ω) (X : ℕ → Ω → E) (u : E → Fin p → ℝ) :
    (gm_covMat P X u).transpose = gm_covMat P X u := by
  ext i j
  simp [gm_covMat, mul_comm]

/-- Hayashi, (7.3.12), p. 474 (the Lindeberg–Lévy CLT for the score): for i.i.d. `w_t` and a
measurable `s(·; θ₀)` with `E s(w_t; θ₀)ᵢ² < ∞` and `E s(w_t; θ₀) = 0`,
`√n (1/n) Σ s(w_t; θ₀) →d N(0, Σ)`, `Σ = E[s(w_t; θ₀) s(w_t; θ₀)']`. A corollary of Miao's
`lemma_12_1_1_iid`. -/
theorem eq_7_3_12 [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → E} (hW : RandomSample P W) {p q : ℕ} {s : E → (Fin p → ℝ) → Fin q → ℝ}
    {θ₀ : Fin p → ℝ} (hsm : Measurable fun x => s x θ₀)
    (hL2 : ∀ i, MemLp (fun ω => s (W 0 ω) θ₀ i) 2 P)
    (hmean : ∀ i, ∫ ω, s (W 0 ω) θ₀ i ∂P = 0) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment W s n ω θ₀)) atTop id (fun _ => P)
      (multivariateGaussian 0 (gm_covMat P W fun x => s x θ₀)) :=
  lemma_12_1_1_iid hW.measurable hW.indep hW.identDistrib hsm hL2 hmean

/-! ### Analytical Exercise 2: score identities -/

/-- Differentiating `∫ f(y; θ) dν(y) = c` under the integral sign (Hayashi, Analytical Exercise
2(a), p. 502, with `c = 1`; also used with `c = 0` for 2(b)): if `f(y; θ)` is integrable,
`f(y; ·)` has derivative `Df(y; θ)` on a ball, dominated by an integrable `b`, and the integral is
constant on the ball, then `∫ Df(y; θ) dν(y) = 0` at every `θ` of the ball. -/
theorem exercise_7_2_deriv {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {p : ℕ}
    {f : Y → (Fin p → ℝ) → ℝ} {Df : Y → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {θ₀ : Fin p → ℝ} {r : ℝ} {c : ℝ} (hconst : ∀ θ ∈ ball θ₀ r, ∫ y, f y θ ∂ν = c)
    (hfi : ∀ θ ∈ ball θ₀ r, Integrable (fun y => f y θ) ν)
    (hDfm : ∀ θ ∈ ball θ₀ r, AEStronglyMeasurable (fun y => Df y θ) ν)
    {b : Y → ℝ} (hbi : Integrable b ν) (hb : ∀ y, ∀ θ ∈ ball θ₀ r, ‖Df y θ‖ ≤ b y)
    (hd : ∀ y, ∀ θ ∈ ball θ₀ r, HasFDerivAt (f y) (Df y θ) θ) {θ : Fin p → ℝ}
    (hθ : θ ∈ ball θ₀ r) : ∫ y, Df y θ ∂ν = 0 := by
  have hs : ball θ₀ r ∈ 𝓝 θ := isOpen_ball.mem_nhds hθ
  have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun θ y => f y θ)
    (F' := fun θ y => Df y θ) hs
    (Filter.eventually_of_mem hs fun θ' hθ' => (hfi θ' hθ').aestronglyMeasurable) (hfi θ hθ)
    (hDfm θ hθ) (ae_of_all _ fun y θ' hθ' => hb y θ' hθ') hbi
    (ae_of_all _ fun y θ' hθ' => hd y θ' hθ')
  have h2 : HasFDerivAt (fun θ' => ∫ y, f y θ' ∂ν) (0 : (Fin p → ℝ) →L[ℝ] ℝ) θ :=
    (hasFDerivAt_const c θ).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs fun θ' hθ' => hconst θ' hθ')
  exact h1.unique h2

/-- A density integrates to one, so it is integrable. -/
theorem cml_integrable_of_density {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {g : Y → ℝ} (h : ∫ y, g y ∂ν = 1) : Integrable g ν :=
  Integrable.of_integral_ne_zero (by rw [h]; exact one_ne_zero)

/-- Hayashi, Analytical Exercise 2(a), p. 502: for a positive density `f(y | x; θ)` (any fixed
`x`), `∫ f dy = 1` near `θ₀` and an integrable bound on `∂f/∂θ`, the score
`s(w; θ) = ∂ log f/∂θ = (∂f/∂θ)/f` satisfies `∫ s(w; θ) f(y | x; θ) dy = 0`; at `θ = θ₀` this is
`E[s(w; θ₀) | x] = 0`. -/
theorem exercise_7_2_a {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {p : ℕ}
    {f : Y → (Fin p → ℝ) → ℝ} {Df : Y → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {θ₀ : Fin p → ℝ} {r : ℝ} (hpos : ∀ y θ, 0 < f y θ)
    (hdens : ∀ θ ∈ ball θ₀ r, ∫ y, f y θ ∂ν = 1)
    (hDfm : ∀ θ ∈ ball θ₀ r, AEStronglyMeasurable (fun y => Df y θ) ν)
    {b : Y → ℝ} (hbi : Integrable b ν) (hb : ∀ y, ∀ θ ∈ ball θ₀ r, ‖Df y θ‖ ≤ b y)
    (hd : ∀ y, ∀ θ ∈ ball θ₀ r, HasFDerivAt (f y) (Df y θ) θ) {θ : Fin p → ℝ}
    (hθ : θ ∈ ball θ₀ r) (i : Fin p) :
    ∫ y, Df y θ (Pi.single i 1) / f y θ * f y θ ∂ν = 0 := by
  have h0 := exercise_7_2_deriv hdens (fun θ hθ => cml_integrable_of_density (hdens θ hθ)) hDfm
    hbi hb hd hθ
  have hDi : Integrable (fun y => Df y θ) ν :=
    Integrable.mono' hbi (hDfm θ hθ) (ae_of_all _ fun y => hb y θ hθ)
  have e : (fun y => Df y θ (Pi.single i 1) / f y θ * f y θ) = fun y => Df y θ (Pi.single i 1) :=
    funext fun y => div_mul_cancel₀ _ (hpos y θ).ne'
  rw [e, ← ContinuousLinearMap.integral_apply hDi, h0]
  rfl

/-- Hayashi, Analytical Exercise 2, p. 502: the Hessian of `log f`. If `f(y; ·) > 0` has derivative
`Df` near `θ` and `θ ↦ Df(y; θ)eᵢ` has derivative `D2f(y; θ)ᵢ`, then the score
`sᵢ = (Df eᵢ)/f` has derivative `D2fᵢ/f − sᵢ (Df/f)`, whose `j`-th entry is
`H(w; θ)ᵢⱼ = (D2fᵢ eⱼ)/f − sᵢ sⱼ`; equivalently (p. 503)
`∂[s(w; θ) f]/∂θ' = H f + s s' f`. -/
theorem exercise_7_2_hessian {Y : Type*} {p : ℕ} {f : Y → (Fin p → ℝ) → ℝ}
    {Df : Y → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2f : Y → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ} {y : Y} {θ : Fin p → ℝ}
    (hpos : 0 < f y θ) (hd : HasFDerivAt (f y) (Df y θ) θ)
    (hd2 : ∀ i, HasFDerivAt (fun θ' => Df y θ' (Pi.single i 1)) (D2f y θ i) θ) (i j : Fin p) :
    HasFDerivAt (fun θ' => Df y θ' (Pi.single i 1) / f y θ')
      ((f y θ)⁻¹ • D2f y θ i - (Df y θ (Pi.single i 1) / f y θ * (f y θ)⁻¹) • Df y θ) θ ∧
    ((f y θ)⁻¹ • D2f y θ i - (Df y θ (Pi.single i 1) / f y θ * (f y θ)⁻¹) • Df y θ)
        (Pi.single j 1) * f y θ + Df y θ (Pi.single i 1) / f y θ *
          (Df y θ (Pi.single j 1) / f y θ) * f y θ = D2f y θ i (Pi.single j 1) := by
  have hne := hpos.ne'
  refine ⟨?_, ?_⟩
  · have h := (hd2 i).mul ((hasDerivAt_inv hne).comp_hasFDerivAt θ hd)
    convert h using 1
    · funext θ'
      simp [div_eq_mul_inv]
    · ext v
      simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add, Pi.sub_apply,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply]
      field_simp
      ring
  · simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- Hayashi, Analytical Exercise 2(b), p. 502–503, the (conditional) **information matrix
equality** `−E[H(w; θ₀) | x] = E[s(w; θ₀)s(w; θ₀)' | x]`: with `∫ f dy = 1` near `θ₀`,
integrable bounds on the first and second derivatives of `f` (so both interchanges of
differentiation and integration are legal) and `E[sᵢsⱼ | x] < ∞`,
`−∫ Hᵢⱼ f dy = ∫ sᵢ sⱼ f dy` with `H` as in `exercise_7_2_hessian`. -/
theorem exercise_7_2_b {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {p : ℕ}
    {f : Y → (Fin p → ℝ) → ℝ} {Df : Y → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2f : Y → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    {θ₀ : Fin p → ℝ} {r : ℝ} (hr : 0 < r) (hpos : ∀ y θ, 0 < f y θ)
    (hdens : ∀ θ ∈ ball θ₀ r, ∫ y, f y θ ∂ν = 1)
    (hDfm : ∀ θ ∈ ball θ₀ r, AEStronglyMeasurable (fun y => Df y θ) ν)
    (hD2m : ∀ i, ∀ θ ∈ ball θ₀ r, AEStronglyMeasurable (fun y => D2f y θ i) ν)
    {b b2 : Y → ℝ} (hbi : Integrable b ν) (hb : ∀ y, ∀ θ ∈ ball θ₀ r, ‖Df y θ‖ ≤ b y)
    (hb2i : Integrable b2 ν) (hb2 : ∀ y, ∀ θ ∈ ball θ₀ r, ∀ i, ‖D2f y θ i‖ ≤ b2 y)
    (hd : ∀ y, ∀ θ ∈ ball θ₀ r, HasFDerivAt (f y) (Df y θ) θ)
    (hd2 : ∀ y, ∀ θ ∈ ball θ₀ r, ∀ i,
      HasFDerivAt (fun θ' => Df y θ' (Pi.single i 1)) (D2f y θ i) θ) (i j : Fin p)
    (hss : Integrable (fun y => Df y θ₀ (Pi.single i 1) / f y θ₀ *
      (Df y θ₀ (Pi.single j 1) / f y θ₀) * f y θ₀) ν) :
    -∫ y, ((f y θ₀)⁻¹ • D2f y θ₀ i - (Df y θ₀ (Pi.single i 1) / f y θ₀ * (f y θ₀)⁻¹) •
        Df y θ₀) (Pi.single j 1) * f y θ₀ ∂ν =
      ∫ y, Df y θ₀ (Pi.single i 1) / f y θ₀ * (Df y θ₀ (Pi.single j 1) / f y θ₀) *
        f y θ₀ ∂ν := by
  have hθ₀ : θ₀ ∈ ball θ₀ r := mem_ball_self hr
  have hDi : ∀ θ ∈ ball θ₀ r, Integrable (fun y => Df y θ) ν := fun θ hθ =>
    Integrable.mono' hbi (hDfm θ hθ) (ae_of_all _ fun y => hb y θ hθ)
  have hDie : ∀ θ ∈ ball θ₀ r, Integrable (fun y => Df y θ (Pi.single i 1)) ν := fun θ hθ =>
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).integrable_comp (hDi θ hθ)
  -- `θ ↦ ∫ Df(y; θ)eᵢ dν` vanishes on the ball, so its derivative `∫ D2f(y; θ₀)ᵢ dν` is zero
  have hz : ∀ θ ∈ ball θ₀ r, ∫ y, Df y θ (Pi.single i 1) ∂ν = 0 := fun θ hθ => by
    rw [← ContinuousLinearMap.integral_apply (hDi θ hθ),
      exercise_7_2_deriv hdens (fun θ hθ => cml_integrable_of_density (hdens θ hθ)) hDfm hbi hb
        hd hθ]
    rfl
  have h2 : ∫ y, D2f y θ₀ i ∂ν = 0 :=
    exercise_7_2_deriv (f := fun y θ => Df y θ (Pi.single i 1)) (Df := fun y θ => D2f y θ i)
      hz hDie (fun θ hθ => hD2m i θ hθ) hb2i (fun y θ hθ => hb2 y θ hθ i)
      (fun y θ hθ => hd2 y θ hθ i) hθ₀
  have hD2i : Integrable (fun y => D2f y θ₀ i) ν :=
    Integrable.mono' hb2i (hD2m i θ₀ hθ₀) (ae_of_all _ fun y => hb2 y θ₀ hθ₀ i)
  have h3 : ∫ y, D2f y θ₀ i (Pi.single j 1) ∂ν = 0 := by
    rw [← ContinuousLinearMap.integral_apply hD2i, h2]
    rfl
  have hD2ie : Integrable (fun y => D2f y θ₀ i (Pi.single j 1)) ν :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).integrable_comp hD2i
  have e : (fun y => ((f y θ₀)⁻¹ • D2f y θ₀ i - (Df y θ₀ (Pi.single i 1) / f y θ₀ *
      (f y θ₀)⁻¹) • Df y θ₀) (Pi.single j 1) * f y θ₀) = fun y =>
      D2f y θ₀ i (Pi.single j 1) - Df y θ₀ (Pi.single i 1) / f y θ₀ *
        (Df y θ₀ (Pi.single j 1) / f y θ₀) * f y θ₀ := by
    funext y
    rw [← (exercise_7_2_hessian (hpos y θ₀) (hd y θ₀ hθ₀) (fun i' => hd2 y θ₀ hθ₀ i') i j).2]
    ring
  rw [e, integral_sub hD2ie hss, h3, zero_sub, neg_neg]

/-! ### Proposition 7.9 -/

/-- Hayashi, (7.3.13), p. 474: with the information matrix equality `−Ψ = Σ` (`Σ = E[ss']`
symmetric, `Ψ = E[H]` nonsingular) the sandwich of Proposition 7.8 simplifies in two ways:
`Ψ⁻¹ΣΨ⁻¹' = −Ψ⁻¹ = Σ⁻¹`. -/
theorem eq_7_3_13 {p : ℕ} {Ψ S : Matrix (Fin p) (Fin p) ℝ} (hΨ : Ψ.det ≠ 0)
    (hS : S.transpose = S) (hime : -Ψ = S) :
    Ψ⁻¹ * S * (Ψ⁻¹).transpose = -Ψ⁻¹ ∧ -Ψ⁻¹ = S⁻¹ := by
  have hΨs : Ψ.transpose = Ψ := by
    have h : (-Ψ).transpose = -Ψ := by rw [hime, hS]
    rw [Matrix.transpose_neg] at h
    exact neg_inj.1 h
  have hu : IsUnit Ψ.det := isUnit_iff_ne_zero.2 hΨ
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_nonsing_inv, hΨs, ← hime, Matrix.mul_neg, Matrix.nonsing_inv_mul _ hu,
      Matrix.neg_mul, Matrix.one_mul]
  · rw [← hime, cml_inv_neg hΨ]

/-- **Proposition 7.9** (asymptotic normality of conditional ML; Hayashi, p. 475). Let `{w_t}` be
i.i.d. and `θ̂` a measurable (conditional) ML estimator, maximising
`Qₙ(θ) = (1/n) Σ m(w_t; θ)` (`m = log f(y_t | x_t; θ)`), consistent for `θ₀` (Proposition 7.5
or 7.6). Suppose (1) `B(θ₀, r) ⊆ Θ`; (2) `m(w; ·)` twice differentiable on the ball, with Hessian
entries continuous on `B̄(θ₀, ρ)`, `ρ < r`; (3) `E s(w_t; θ₀) = 0` and `−E H(w_t; θ₀) =
E[s s']` (with `E sᵢ² < ∞`); (4) local dominance of the Hessian on `B̄(θ₀, ρ)`; (5) `E H(w_t; θ₀)`
nonsingular. Then `√n(θ̂ − θ₀) →d N(0, −E[H]⁻¹)` and `−E[H]⁻¹ = E[ss']⁻¹` ((7.3.13)). -/
theorem prop_7_9 {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace E]
    {W : ℕ → Ω → E} (hW : RandomSample P W) {p : ℕ} {Θ : Set (Fin p → ℝ)}
    {m : E → (Fin p → ℝ) → ℝ} {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (mObjective m W) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    {r : ℝ} (hball : ball θ₀ r ⊆ Θ)
    {Dm : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i,
      HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2 x θ i) θ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hHc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (D2 x θ) i j) (closedBall θ₀ ρ))
    (hHm : ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, Measurable fun x => gm_jacobian (D2 x θ) i j)
    (hsm : Measurable fun x => fun i => Dm x θ₀ (Pi.single i 1))
    (hL2 : ∀ i, MemLp (fun ω => Dm (W 0 ω) θ₀ (Pi.single i 1)) 2 P)
    (hmean : ∀ i, ∫ ω, Dm (W 0 ω) θ₀ (Pi.single i 1) ∂P = 0)
    (hime : -gm_popJac P W D2 θ₀ = gm_covMat P W fun x i => Dm x θ₀ (Pi.single i 1))
    {d : E → ℝ} (hdi : Integrable (fun ω => d (W 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, |gm_jacobian (D2 x θ) i j| ≤ d x)
    (hΨ : (gm_popJac P W D2 θ₀).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      id (fun _ => P) (multivariateGaussian 0 (-(gm_popJac P W D2 θ₀)⁻¹)) ∧
    -(gm_popJac P W D2 θ₀)⁻¹ = (gm_covMat P W fun x i => Dm x θ₀ (Pi.single i 1))⁻¹ := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  set S := gm_covMat P W fun x i => Dm x θ₀ (Pi.single i 1) with hSdef
  have hS : S.PosSemidef := gm_covMat_posSemidef hL2
  have hclt := eq_7_3_12 hW (s := fun x θ i => Dm x θ (Pi.single i 1)) hsm hL2 hmean
  obtain ⟨-, h2, h3⟩ := prop_7_8 (P' := multivariateGaussian 0 S) hW.measurable hst herg hθh hθm
    hcons hball hd1 hd2 hρ hρr hHc hHm hS HasLaw.id hclt hdi hdom hΨ
  obtain ⟨e1, e2⟩ := eq_7_3_13 hΨ (cml_covMat_transpose P W _) hime
  rw [e1] at h3
  exact ⟨slutsky_tendstoInDistribution_id_of_hasLaw h2 h3, e2⟩

/-- Hayashi, (7.3.14), p. 475: the first estimator of `Avar(θ̂)`, `−{(1/n) Σ H(w_t; θ̂)}⁻¹`, is
consistent for `−Ψ⁻¹` (by condition (4), here in its uniform form). -/
theorem eq_7_3_14 {P : Measure Ω} {X : ℕ → Ω → E} {p : ℕ} {θh : ℕ → Ω → (Fin p → ℝ)}
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hr : 0 < r)
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    {Ψ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => Ψ θ i j) (ball θ₀ r))
    (hΨc : ∀ i j, ContinuousAt (fun θ => Ψ θ i j) θ₀) (hΨ : (Ψ θ₀).det ≠ 0) :
    PlimMat P (fun n ω => -(gm_sampleJac X D2 n ω (θh n ω))⁻¹) (-(Ψ θ₀)⁻¹) := by
  have hH := footnote_11_mat (ball_mem_nhds θ₀ hr) hu hΨc hcons
  exact cmt_plimMat_comp (cmt_plimMat_inv hH hΨ) (g := fun M => -M) continuous_neg.continuousAt

/-- Hayashi, (7.3.15), p. 476: the second estimator of `Avar(θ̂)`,
`{(1/n) Σ s(w_t; θ̂)s(w_t; θ̂)'}⁻¹`, is consistent for `E[ss']⁻¹` under the "additional assumption"
the text cites (Newey–McFadden, Theorem 4.4), here: the sample outer product of the scores
converges uniformly in probability near `θ₀` to a limit continuous at `θ₀` and nonsingular
there. -/
theorem eq_7_3_15 {P : Measure Ω} {X : ℕ → Ω → E} {p : ℕ} {θh : ℕ → Ω → (Fin p → ℝ)}
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hr : 0 < r)
    {s : E → (Fin p → ℝ) → Fin p → ℝ} {Vf : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (mObjective (fun x θ => s x θ i * s x θ j) X)
      (fun θ => Vf θ i j) (ball θ₀ r))
    (hc : ∀ i j, ContinuousAt (fun θ => Vf θ i j) θ₀) (hVf : (Vf θ₀).det ≠ 0) :
    PlimMat P (fun n ω => (Matrix.of fun i j =>
      mObjective (fun x θ => s x θ i * s x θ j) X n ω (θh n ω))⁻¹) (Vf θ₀)⁻¹ := by
  have h := footnote_11_mat (H := fun n ω θ => Matrix.of fun i j =>
    mObjective (fun x θ => s x θ i * s x θ j) X n ω θ) (ball_mem_nhds θ₀ hr) hu hc hcons
  exact cmt_plimMat_inv h hVf

/-! ### Hansen §22.6 -/

/-- Hansen, (22.3), p. 766: if `θ₀` minimises `S(θ) = E ρ(Y, X, θ)` over a ball around it and
`ρ(·; θ)` is differentiable with derivative bounded by an integrable function on the ball (so that
`∂S/∂θ = E ψ`), then `E ψ(Y, X, θ₀) = 0`: the summands of (22.2) have mean zero. -/
theorem eq_22_3 {P : Measure Ω} {W₀ : Ω → E} {p : ℕ} {ρf : E → (Fin p → ℝ) → ℝ}
    {Dρ : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ} {θ₀ : Fin p → ℝ} {r : ℝ} (hr : 0 < r)
    (hρi : ∀ θ ∈ ball θ₀ r, Integrable (fun ω => ρf (W₀ ω) θ) P)
    (hDm : AEStronglyMeasurable (fun ω => Dρ (W₀ ω) θ₀) P)
    {b : Ω → ℝ} (hbi : Integrable b P) (hb : ∀ ω, ∀ θ ∈ ball θ₀ r, ‖Dρ (W₀ ω) θ‖ ≤ b ω)
    (hd : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (ρf x) (Dρ x θ) θ)
    (hmin : ∀ θ ∈ ball θ₀ r, ∫ ω, ρf (W₀ ω) θ₀ ∂P ≤ ∫ ω, ρf (W₀ ω) θ ∂P) (i : Fin p) :
    ∫ ω, Dρ (W₀ ω) θ₀ (Pi.single i 1) ∂P = 0 := by
  have hs : ball θ₀ r ∈ 𝓝 θ₀ := ball_mem_nhds θ₀ hr
  have hθ₀ : θ₀ ∈ ball θ₀ r := mem_ball_self hr
  have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun θ ω => ρf (W₀ ω) θ)
    (F' := fun θ ω => Dρ (W₀ ω) θ) hs
    (Filter.eventually_of_mem hs fun θ hθ => (hρi θ hθ).aestronglyMeasurable) (hρi θ₀ hθ₀) hDm
    (ae_of_all _ fun ω θ hθ => hb ω θ hθ) hbi (ae_of_all _ fun ω θ hθ => hd (W₀ ω) θ hθ)
  have hmin' : IsLocalMin (fun θ => ∫ ω, ρf (W₀ ω) θ ∂P) θ₀ :=
    Filter.eventually_of_mem hs fun θ hθ => hmin θ hθ
  have h0 := hmin'.hasFDerivAt_eq_zero h1
  have hDi : Integrable (fun ω => Dρ (W₀ ω) θ₀) P :=
    Integrable.mono' hbi hDm (ae_of_all _ fun ω => hb ω θ₀ hθ₀)
  rw [← ContinuousLinearMap.integral_apply hDi, h0]
  rfl

/-- **Theorem 22.4** (Hansen, p. 766), for i.i.d. data with a continuously differentiable score.
Let `θ̂` be a measurable m-estimator minimising `Sₙ(θ) = (1/n) Σ ρ(Yᵢ, Xᵢ, θ)` over `Θ`,
consistent for `θ₀` (Theorem 22.1), where `θ₀` minimises `S(θ) = E ρ` over `Θ`. Assume
(1) `E ψᵢ(θ₀)² < ∞`; (2) `Q = E ∂²ρ(θ₀)/∂θ∂θ' > 0`; (3)–(4) `ψ = ∂ρ/∂θ` is differentiable on a
ball with Hessian entries continuous and dominated on `B̄(θ₀, ρ₀)` (in place of the Lipschitz
condition, see the module docstring) and `‖ψ‖` dominated on the ball (so `∂S/∂θ = E ψ`);
(5) `B(θ₀, r) ⊆ Θ`. Then `√n(θ̂ − θ₀) →d N(0, V)`, `V = Q⁻¹ΩQ⁻¹`, `Ω = E[ψψ']`. -/
theorem theorem_22_4 {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace E]
    {W : ℕ → Ω → E} (hW : RandomSample P W) {p : ℕ} {Θ : Set (Fin p → ℝ)}
    {ρf : E → (Fin p → ℝ) → ℝ} {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsMEstimatorMin (mObjective ρf W) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    (hmin : ∀ θ ∈ Θ, ∫ ω, ρf (W 0 ω) θ₀ ∂P ≤ ∫ ω, ρf (W 0 ω) θ ∂P)
    {r : ℝ} (hr : 0 < r) (hball : ball θ₀ r ⊆ Θ)
    {Dρ : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2ρ : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (ρf x) (Dρ x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i,
      HasFDerivAt (fun θ' => Dρ x θ' (Pi.single i 1)) (D2ρ x θ i) θ)
    (hρi : ∀ θ ∈ ball θ₀ r, Integrable (fun ω => ρf (W 0 ω) θ) P)
    (hDm : AEStronglyMeasurable (fun ω => Dρ (W 0 ω) θ₀) P)
    {b : Ω → ℝ} (hbi : Integrable b P) (hb : ∀ ω, ∀ θ ∈ ball θ₀ r, ‖Dρ (W 0 ω) θ‖ ≤ b ω)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρr : ρ₀ < r)
    (hHc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (D2ρ x θ) i j) (closedBall θ₀ ρ₀))
    (hHm : ∀ θ ∈ closedBall θ₀ ρ₀, ∀ i j, Measurable fun x => gm_jacobian (D2ρ x θ) i j)
    {d : E → ℝ} (hdi : Integrable (fun ω => d (W 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ₀, ∀ i j, |gm_jacobian (D2ρ x θ) i j| ≤ d x)
    (hsm : Measurable fun x => fun i => Dρ x θ₀ (Pi.single i 1))
    (hL2 : ∀ i, MemLp (fun ω => Dρ (W 0 ω) θ₀ (Pi.single i 1)) 2 P)
    (hQ : (gm_popJac P W D2ρ θ₀).PosDef) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      id (fun _ => P) (multivariateGaussian 0 ((gm_popJac P W D2ρ θ₀)⁻¹ *
        (gm_covMat P W fun x i => Dρ x θ₀ (Pi.single i 1)) * (gm_popJac P W D2ρ θ₀)⁻¹)) := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  set Q := gm_popJac P W D2ρ θ₀ with hQdef
  set Om := gm_covMat P W fun x i => Dρ x θ₀ (Pi.single i 1) with hOmdef
  -- the maximisation form: `m = −ρ`
  have hθh' : IsExtremumEstimator (mObjective (fun x θ => -ρf x θ) W) Θ θh := by
    have h := (isMEstimatorMin_iff _ _ _).1 hθh
    have e : (fun n ω θ => -mObjective ρf W n ω θ) = mObjective (fun x θ => -ρf x θ) W := by
      funext n ω θ
      rw [mObjective_neg]
    rwa [e] at h
  have hmean : ∀ i, ∫ ω, Dρ (W 0 ω) θ₀ (Pi.single i 1) ∂P = 0 :=
    eq_22_3 hr hρi hDm hbi hb hd1 fun θ hθ => hmin θ (hball hθ)
  have hsm' : Measurable fun x => fun i => (-Dρ x θ₀) (Pi.single i 1) := hsm.neg
  have hL2' : ∀ i, MemLp (fun ω => (-Dρ (W 0 ω) θ₀) (Pi.single i 1)) 2 P := fun i =>
    (hL2 i).neg
  have hmean' : ∀ i, ∫ ω, (-Dρ (W 0 ω) θ₀) (Pi.single i 1) ∂P = 0 := fun i => by
    simp [integral_neg, hmean i]
  have hcov : (gm_covMat P W fun x i => (-Dρ x θ₀) (Pi.single i 1)) = Om := by
    ext i j
    simp [hOmdef, gm_covMat]
  have hclt := eq_7_3_12 hW (s := fun x θ i => (-Dρ x θ) (Pi.single i 1)) hsm' hL2' hmean'
  rw [hcov] at hclt
  have hS : Om.PosSemidef := gm_covMat_posSemidef hL2
  have hpop : gm_popJac P W (fun x θ i => -D2ρ x θ i) θ₀ = -Q := by
    ext i j
    simp [hQdef, gm_popJac, gm_jacobian, integral_neg]
  have hdetQ : Q.det ≠ 0 := hQ.det_pos.ne'
  have hΨ : (gm_popJac P W (fun x θ i => -D2ρ x θ i) θ₀).det ≠ 0 := by
    rw [hpop, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdetQ
  obtain ⟨-, h2, h3⟩ := prop_7_8 (P' := multivariateGaussian 0 Om) (m := fun x θ => -ρf x θ)
    (Dm := fun x θ => -Dρ x θ) (D2 := fun x θ i => -D2ρ x θ i) hW.measurable hst herg hθh' hθm
    hcons hball (fun x θ hθ => (hd1 x θ hθ).neg)
    (fun x θ hθ i => (hd2 x θ hθ i).neg) hρ₀ hρr
    (fun x i j => (hHc x i j).neg)
    (fun θ hθ i j => (hHm θ hθ i j).neg) hS HasLaw.id hclt hdi
    (fun x θ hθ i j => by simpa [gm_jacobian] using hdom x θ hθ i j) hΨ
  have hQs : Q.transpose = Q := hQ.isHermitian.eq
  have hV : (gm_popJac P W (fun x θ i => -D2ρ x θ i) θ₀)⁻¹ * Om *
      ((gm_popJac P W (fun x θ i => -D2ρ x θ i) θ₀)⁻¹).transpose = Q⁻¹ * Om * Q⁻¹ := by
    rw [hpop, cml_inv_neg hdetQ, Matrix.transpose_neg, Matrix.transpose_nonsing_inv, hQs]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [hV] at h3
  exact slutsky_tendstoInDistribution_id_of_hasLaw h2 h3

/-- Hansen, (22.5), p. 767: the sandwich covariance estimator `V̂ = Q̂⁻¹Ω̂Q̂⁻¹`, with
`Q̂ = (1/n) Σ ∂²ρ(θ̂)/∂θ∂θ'` and `Ω̂ = (1/n) Σ ψᵢ(θ̂)ψᵢ(θ̂)'`, is consistent for `V = Q⁻¹ΩQ⁻¹`
when both sample averages converge uniformly in probability near `θ₀` to limits continuous at
`θ₀` (Hansen states no conditions; these are those of Hayashi (7.3.11) and (7.3.15)). -/
theorem eq_22_5 {P : Measure Ω} {X : ℕ → Ω → E} {p : ℕ} {θh : ℕ → Ω → (Fin p → ℝ)}
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hr : 0 < r)
    {D2ρ : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    {Qf : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hQu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2ρ n ω θ i j)
      (fun θ => Qf θ i j) (ball θ₀ r))
    (hQc : ∀ i j, ContinuousAt (fun θ => Qf θ i j) θ₀) (hQ : (Qf θ₀).det ≠ 0)
    {ψ : E → (Fin p → ℝ) → Fin p → ℝ} {Of : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hOu : ∀ i j, UnifTendstoInProb P (mObjective (fun x θ => ψ x θ i * ψ x θ j) X)
      (fun θ => Of θ i j) (ball θ₀ r))
    (hOc : ∀ i j, ContinuousAt (fun θ => Of θ i j) θ₀) :
    PlimMat P (fun n ω => (gm_sampleJac X D2ρ n ω (θh n ω))⁻¹ *
      (Matrix.of fun i j => mObjective (fun x θ => ψ x θ i * ψ x θ j) X n ω (θh n ω)) *
      (gm_sampleJac X D2ρ n ω (θh n ω))⁻¹) ((Qf θ₀)⁻¹ * Of θ₀ * (Qf θ₀)⁻¹) :=
  eq_7_3_11 hcons hr hQu hQc hQ (footnote_11_mat (H := fun n ω θ => Matrix.of fun i j =>
    mObjective (fun x θ => ψ x θ i * ψ x θ j) X n ω θ) (ball_mem_nhds θ₀ hr) hOu hOc hcons)

end Econometrics.ExtremumEstimators
