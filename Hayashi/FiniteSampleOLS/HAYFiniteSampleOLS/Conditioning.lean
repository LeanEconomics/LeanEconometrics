/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.Moments
import Mathlib.Probability.CondVar
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditioning on the regressors: the unconditional versions

Hayashi, *Econometrics* (2000), §1.1, pp. 7–14 ((1.1.8)–(1.1.11), Review Questions 1.1.3 and
1.1.6) and §1.3, pp. 28–32 ((1.3.2), (1.3.3), Review Question 1.3.4).

The rest of the project works conditionally on a fixed realisation of `X` (see `Moments`). Here
the regressors are random and "conditional on `X`" is conditional expectation `μ[· | m]` with
respect to a sub-σ-algebra `m` (Hayashi's case is `m = σ(X)`; the results hold for any `m`, and
the regressors are the `m`-measurable variables). These are the lifting lemmas from the
conditional statements to the unconditional ones by the law of total expectation.

Proved:
* strict exogeneity implies `E(εᵢ) = 0` (1.1.8), orthogonality `E(x_jk εᵢ) = 0` (1.1.9) and zero
  correlation (p. 9) (`eq_1_1_8`, `eq_1_1_9`, `cond_cov_zero`); the AR(1) computation (1.1.11)
  (`cond_ar1`);
* Review Question 1.1.3 (linearity plus strict exogeneity is `E(yᵢ | X) = xᵢ'β`, and conversely);
  Review Question 1.1.6 (conditional homoskedasticity and no conditional correlation imply the
  unconditional versions);
* the conditional form of Proposition 1.1(a) for an estimator whose sampling error is
  `Σ_l a_l(X)ε_l`, and its unconditional consequence (1.3.2) `E(b) = β`
  (`cond_unbiased`, `eq_1_3_2`);
* Review Question 1.3.4: the law of total variance and (1.3.3), for every linear combination
  `a'β̂` (`review_1_3_4_a`, `review_1_3_4_b`).
-/

namespace Hayashi.FiniteSampleOLS

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Hayashi, (1.1.8), p. 8: strict exogeneity `E(εᵢ | X) = 0` implies `E(εᵢ) = 0` (law of total
expectations). -/
theorem eq_1_1_8 (hm : m ≤ mΩ) {ε : Ω → ℝ} (hε : μ[ε | m] =ᵐ[μ] 0) : ∫ ω, ε ω ∂μ = 0 := by
  rw [← integral_condExp hm, integral_congr_ae hε]
  simp

/-- Hayashi, (1.1.9), p. 8 (with the proof on p. 9): under strict exogeneity every regressor
`x_jk` (an `X`-measurable variable) is orthogonal to every error, `E(x_jk εᵢ) = 0`. -/
theorem eq_1_1_9 (hm : m ≤ mΩ) {x ε : Ω → ℝ} (hx : StronglyMeasurable[m] x)
    (hxε : Integrable (x * ε) μ) (hεi : Integrable ε μ) (hε : μ[ε | m] =ᵐ[μ] 0) :
    ∫ ω, x ω * ε ω ∂μ = 0 := by
  rw [show (fun ω => x ω * ε ω) = x * ε from rfl, ← integral_condExp hm,
    integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hx hxε hεi)]
  have : x * μ[ε | m] =ᵐ[μ] 0 := hε.mono fun ω h => by simp [Pi.mul_apply, h]
  rw [integral_congr_ae this]
  simp

/-- Hayashi, p. 9: under strict exogeneity the regressors are uncorrelated with the errors,
`Cov(εᵢ, x_jk) = 0`. -/
theorem cond_cov_zero (hm : m ≤ mΩ) {x ε : Ω → ℝ} (hx : StronglyMeasurable[m] x)
    (hx2 : MemLp x 2 μ) (hε2 : MemLp ε 2 μ) (hε : μ[ε | m] =ᵐ[μ] 0) :
    cov[ε, x; μ] = 0 := by
  have hxε : Integrable (x * ε) μ := hx2.integrable_mul hε2
  rw [covariance_eq_sub hε2 hx2, eq_1_1_8 hm hε, zero_mul, sub_zero, mul_comm]
  exact eq_1_1_9 hm hx hxε (hε2.integrable one_le_two) hε

omit [IsProbabilityMeasure μ] in
/-- Hayashi, (1.1.11), p. 10 (the AR(1) model): if `yᵢ = βyᵢ₋₁ + εᵢ` and `E(yᵢ₋₁εᵢ) = 0`, then
`E(yᵢεᵢ) = E(εᵢ²)`, so the regressor `yᵢ` of observation `i + 1` is not orthogonal to `εᵢ` unless
`εᵢ = 0` a.s. (strict exogeneity fails). -/
theorem cond_ar1 {yprev ε : Ω → ℝ} (β : ℝ) (h1 : Integrable (fun ω => yprev ω * ε ω) μ)
    (h2 : Integrable (fun ω => ε ω ^ 2) μ) (h0 : ∫ ω, yprev ω * ε ω ∂μ = 0) :
    ∫ ω, (β * yprev ω + ε ω) * ε ω ∂μ = ∫ ω, ε ω ^ 2 ∂μ := by
  have : (fun ω => (β * yprev ω + ε ω) * ε ω) = fun ω => β * (yprev ω * ε ω) + ε ω ^ 2 := by
    funext ω; ring
  rw [this, integral_add (h1.const_mul β) h2, integral_const_mul, h0, mul_zero, zero_add]

/-- Hayashi, Review Question 1.1.3, p. 14: Assumptions 1.1 (`yᵢ = xᵢ'β + εᵢ`) and 1.2
(`E(εᵢ | X) = 0`) imply `E(yᵢ | X) = xᵢ'β` (1.1.20); conversely, if `E(yᵢ | X) = xᵢ'β`, then
`εᵢ = yᵢ − xᵢ'β` satisfies both assumptions. -/
theorem review_1_1_3 {k : Type*} [Fintype k] (hm : m ≤ mΩ) {x : k → Ω → ℝ} {y : Ω → ℝ}
    (hx : ∀ j, StronglyMeasurable[m] (x j)) (hxi : ∀ j, Integrable (x j) μ) (hy : Integrable y μ)
    (β : k → ℝ) :
    (μ[(fun ω => y ω - ∑ j, x j ω * β j) | m] =ᵐ[μ] 0 →
        μ[y | m] =ᵐ[μ] fun ω => ∑ j, x j ω * β j) ∧
      (μ[y | m] =ᵐ[μ] (fun ω => ∑ j, x j ω * β j) →
        (∀ ω, y ω = ∑ j, x j ω * β j + (y ω - ∑ j, x j ω * β j)) ∧
          μ[(fun ω => y ω - ∑ j, x j ω * β j) | m] =ᵐ[μ] 0) := by
  have hlin : StronglyMeasurable[m] (fun ω => ∑ j, x j ω * β j) :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ => (hx j).mul_const _
  have hlini : Integrable (fun ω => ∑ j, x j ω * β j) μ :=
    integrable_finsetSum _ fun j _ => (hxi j).mul_const _
  have hce : μ[(fun ω => ∑ j, x j ω * β j) | m] = fun ω => ∑ j, x j ω * β j :=
    condExp_of_stronglyMeasurable hm hlin hlini
  have hsub : μ[(fun ω => y ω - ∑ j, x j ω * β j) | m] =ᵐ[μ]
      μ[y | m] - fun ω => ∑ j, x j ω * β j := by
    have := condExp_sub hy hlini m
    rw [hce] at this
    exact this
  refine ⟨fun h => ?_, fun h => ⟨fun ω => by ring, ?_⟩⟩
  · filter_upwards [hsub, h] with ω h1 h2
    rw [h2] at h1
    simp only [Pi.zero_apply, Pi.sub_apply] at h1
    linarith
  · filter_upwards [hsub, h] with ω h1 h2
    rw [h1]
    simp [h2]

/-- Hayashi, Review Question 1.1.6, p. 14: Assumptions 1.2 and 1.4
(`E(εᵢ | X) = 0`, `E(εᵢ² | X) = σ²`, `E(εᵢεⱼ | X) = 0`) imply `Var(εᵢ) = σ²` and
`Cov(εᵢ, εⱼ) = 0`. -/
theorem review_1_1_6 (hm : m ≤ mΩ) {εi εj : Ω → ℝ} {σ2 : ℝ} (hi : MemLp εi 2 μ)
    (hj : MemLp εj 2 μ) (hmi : μ[εi | m] =ᵐ[μ] 0) (hmj : μ[εj | m] =ᵐ[μ] 0)
    (hsq : μ[εi ^ 2 | m] =ᵐ[μ] fun _ => σ2) (hij : μ[εi * εj | m] =ᵐ[μ] 0) :
    Var[εi; μ] = σ2 ∧ cov[εi, εj; μ] = 0 := by
  have e1 := eq_1_1_8 hm hmi
  have e2 := eq_1_1_8 hm hmj
  have esq : ∫ ω, (εi ^ 2) ω ∂μ = σ2 := by
    rw [← integral_condExp hm, integral_congr_ae hsq]; simp
  have eij : ∫ ω, (εi * εj) ω ∂μ = 0 := by
    rw [← integral_condExp hm, integral_congr_ae hij]; simp
  refine ⟨?_, ?_⟩
  · rw [variance_eq_sub hi, esq]
    simp only [show (μ[εi] : ℝ) = 0 from e1]
    ring
  · rw [covariance_eq_sub hi hj, eij, show (μ[εi] : ℝ) = 0 from e1]
    ring

omit [IsProbabilityMeasure μ] in
/-- Hayashi, Proposition 1.1(a) in its conditional form (p. 27): if the sampling error of an
estimator is linear in the errors with `X`-measurable coefficients,
`b_k − β_k = Σ_l a_l(X)ε_l` (as for OLS, (1.2.14), with `a = (X'X)⁻¹X'`), and
`E(ε_l | X) = 0`, then `E(b_k − β_k | X) = 0`. -/
theorem cond_unbiased {n : Type*} [Fintype n] {a ε : n → Ω → ℝ}
    (ha : ∀ l, StronglyMeasurable[m] (a l)) (haε : ∀ l, Integrable (a l * ε l) μ)
    (hεi : ∀ l, Integrable (ε l) μ) (hε : ∀ l, μ[ε l | m] =ᵐ[μ] 0) :
    μ[(fun ω => ∑ l, a l ω * ε l ω) | m] =ᵐ[μ] 0 := by
  have hsum := condExp_finsetSum (μ := μ) (m := m) (s := Finset.univ) (f := fun l => a l * ε l)
    fun l _ => haε l
  have hpull : ∀ l, μ[a l * ε l | m] =ᵐ[μ] 0 := fun l =>
    (condExp_mul_of_stronglyMeasurable_left (ha l) (haε l) (hεi l)).trans
      ((hε l).mono fun ω h => by simp [Pi.mul_apply, h])
  have hall : ∀ᵐ ω ∂μ, ∀ l, μ[a l * ε l | m] ω = 0 := by
    rw [ae_all_iff]; exact fun l => hpull l
  have hfun : (fun ω => ∑ l, a l ω * ε l ω) = ∑ l, a l * ε l := by
    funext ω; simp [Finset.sum_apply]
  rw [hfun]
  filter_upwards [hsum, hall] with ω h1 h2
  rw [h1, Finset.sum_apply]
  simp [h2]

/-- Hayashi, (1.3.2), p. 28: conditional unbiasedness implies unconditional unbiasedness,
`E(b) = β` (law of total expectations). -/
theorem eq_1_3_2 {n : Type*} [Fintype n] (hm : m ≤ mΩ) {a ε : n → Ω → ℝ} {b : Ω → ℝ} (β : ℝ)
    (hb : ∀ ω, b ω - β = ∑ l, a l ω * ε l ω) (ha : ∀ l, StronglyMeasurable[m] (a l))
    (haε : ∀ l, Integrable (a l * ε l) μ) (hεi : ∀ l, Integrable (ε l) μ)
    (hε : ∀ l, μ[ε l | m] =ᵐ[μ] 0) (hbi : Integrable b μ) : ∫ ω, b ω ∂μ = β := by
  have h0 := eq_1_1_8 hm (cond_unbiased ha haε hεi hε)
  have : (fun ω => ∑ l, a l ω * ε l ω) = fun ω => b ω - β := funext fun ω => (hb ω).symm
  rw [this, integral_sub hbi (integrable_const β)] at h0
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
  linarith

/-- Non-vacuity of `cond_unbiased` and `eq_1_3_2`: with `X`-measurable weights and errors whose
conditional mean is zero (here constant weights `1` and errors `0`), all hypotheses hold. -/
theorem cond_instance :
    μ[(fun ω => ∑ _l : Unit, (fun (_ : Unit) (_ : Ω) => (1 : ℝ)) () ω *
      (fun (_ : Unit) (_ : Ω) => (0 : ℝ)) () ω) | m] =ᵐ[μ] 0 :=
  cond_unbiased (fun _ => stronglyMeasurable_const)
    (fun _ => (integrable_const (0 : ℝ)).congr (ae_of_all _ fun _ => by simp))
    (fun _ => integrable_const _)
    (fun _ => by rw [show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, condExp_zero])

/-- Hayashi, Review Question 1.3.4(a), p. 32 (the law of total variance), for every linear
combination `a'β̂ = Y`: `Var(Y) = E[Var(Y | X)] + Var[E(Y | X)]` (Mathlib's
`integral_condVar_add_variance_condExp`). -/
theorem review_1_3_4_a (hm : m ≤ mΩ) {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Var[Y; μ] = μ[Var[Y; μ | m]] + Var[μ[Y | m]; μ] :=
  (integral_condVar_add_variance_condExp hm hY).symm

/-- Hayashi, Review Question 1.3.4(b), p. 32, i.e. (1.3.3): if `β̂` and `b` are both conditionally
unbiased (`E(a'β̂ | X) = E(a'b | X) = a'β`) and `Var(a'β̂ | X) ≥ Var(a'b | X)`, then
`Var(a'β̂) ≥ Var(a'b)`. Applied to every `a` this is `Var(β̂) ≥ Var(b)` in the matrix sense. -/
theorem review_1_3_4_b (hm : m ≤ mΩ) {Y Z : Ω → ℝ} {c : ℝ} (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ)
    (hYc : μ[Y | m] =ᵐ[μ] fun _ => c) (hZc : μ[Z | m] =ᵐ[μ] fun _ => c)
    (hle : Var[Z; μ | m] ≤ᵐ[μ] Var[Y; μ | m]) : Var[Z; μ] ≤ Var[Y; μ] := by
  rw [review_1_3_4_a hm hY, review_1_3_4_a hm hZ, variance_congr hYc, variance_congr hZc]
  have := integral_mono_ae integrable_condVar integrable_condVar hle
  linarith

end Hayashi.FiniteSampleOLS
