/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.Restricted
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Maximum likelihood for the normal linear regression

Hayashi, *Econometrics* (2000), §1.5, pp. 47–54: the log likelihood (1.5.5), the concentrated log
likelihood (1.5.6), Proposition 1.5, the maximised likelihood (1.5.8), the score and Hessian
(1.5.13)–(1.5.14), the `F` test as a likelihood ratio test (1.5.17)–(1.5.19), and Review Questions
1.5.2 (separability), 1.5.3 and 1.5.5. The probabilistic parts (information matrix, Cramér–Rao,
Proposition 1.6) are in `CramerRao`.

Proved:
* `log L(β̃, γ̃) = −(n/2)log(2π) − (n/2)log γ̃ − SSR(β̃)/(2γ̃)` (`logLik`); for every `γ̃ > 0` it
  is maximised over `β̃` by `b` (the concentrated log likelihood (1.5.6), `eq_1_5_6`);
* **Proposition 1.5**: the unique maximiser is `(b, SSR/n)`, and `SSR/n = (n − K)s²/n` (1.5.7)
  (`prop_1_5`, `eq_1_5_7`); the maximised log likelihood and likelihood (1.5.8) (`eq_1_5_8`);
* concentrating `σ̃²` first (Review Question 1.5.3, `review_1_5_3`);
* the score (1.5.13) and the second derivatives (1.5.14) as directional derivatives, and the
  likelihood equations solved by the ML estimator (Review Question 1.5.5, `review_1_5_5`);
* the maximised restricted likelihood (1.5.17), the likelihood ratio (1.5.18) and
  `F = ((n − K)/#r)(λ^{2/n} − 1)` (1.5.19), a strictly increasing function of `λ`
  (`eq_1_5_17`, `eq_1_5_19`, `ml_F_strictMono`);
* separability of the joint likelihood (Review Question 1.5.2, `review_1_5_2_sep`).
-/

namespace Hayashi.FiniteSampleOLS

open Matrix Real

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hayashi, (1.5.5), p. 48: the normal log likelihood
`log L(β̃, γ̃) = −(n/2)log(2π) − (n/2)log γ̃ − (y − Xβ̃)'(y − Xβ̃)/(2γ̃)`, `γ̃ = σ̃²`. -/
noncomputable def logLik (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) (γ : ℝ) : ℝ :=
  -(Fintype.card n / 2) * Real.log (2 * Real.pi) - (Fintype.card n / 2) * Real.log γ -
    ssr X y β / (2 * γ)

/-- The concentrated log likelihood in `γ̃` with `SSR = S`:
`−(n/2)log(2π) − (n/2)log γ̃ − S/(2γ̃)`. -/
noncomputable def concLogLik (m : ℝ) (S γ : ℝ) : ℝ :=
  -(m / 2) * Real.log (2 * Real.pi) - (m / 2) * Real.log γ - S / (2 * γ)

/-- The concentrated function is maximised at `γ̃ = S/m`: for `S > 0`, `m > 0` and `γ̃ > 0`,
`concLogLik m S γ̃ ≤ concLogLik m S (S/m)`, with equality only at `γ̃ = S/m`. -/
theorem ml_conc_max {m S γ : ℝ} (hm : 0 < m) (hS : 0 < S) (hγ : 0 < γ) :
    concLogLik m S γ ≤ concLogLik m S (S / m) ∧
      (concLogLik m S γ = concLogLik m S (S / m) → γ = S / m) := by
  set t := S / (m * γ) with ht
  have htpos : 0 < t := div_pos hS (mul_pos hm hγ)
  have hdiff : concLogLik m S (S / m) - concLogLik m S γ = (m / 2) * (t - 1 - Real.log t) := by
    simp only [concLogLik, ht]
    rw [Real.log_div hS.ne' (mul_pos hm hγ).ne', Real.log_mul hm.ne' hγ.ne',
      Real.log_div hS.ne' hm.ne']
    field_simp
    ring
  have hlog := Real.log_le_sub_one_of_pos htpos
  refine ⟨by nlinarith, fun heq => ?_⟩
  have h0 : t - 1 - Real.log t = 0 := by
    have : (m / 2) * (t - 1 - Real.log t) = 0 := by rw [← hdiff, heq, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · exact h
  have ht1 : t = 1 := by
    by_contra hne
    have := Real.log_lt_sub_one_of_pos htpos hne
    linarith
  rw [ht, div_eq_one_iff_eq (mul_pos hm hγ).ne'] at ht1
  field_simp
  linarith

omit [DecidableEq k] in
/-- `log L(β̃, γ̃) = concLogLik n SSR(β̃) γ̃`. -/
theorem ml_logLik_eq (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) (γ : ℝ) :
    logLik X y β γ = concLogLik (Fintype.card n) (ssr X y β) γ := rfl

/-- Hayashi, (1.5.6), p. 49: for every `γ̃ > 0` the log likelihood is maximised over `β̃` by the OLS
estimator, and the concentrated log likelihood is
`−(n/2)log(2π) − (n/2)log γ̃ − e'e/(2γ̃)`. -/
theorem eq_1_5_6 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (β : k → ℝ) {γ : ℝ}
    (hγ : 0 < γ) :
    logLik X y β γ ≤ logLik X y (olsCoef X y) γ ∧
      logLik X y (olsCoef X y) γ = -(Fintype.card n / 2) * Real.log (2 * Real.pi) -
        (Fintype.card n / 2) * Real.log γ - olsResid X y ⬝ᵥ olsResid X y / (2 * γ) := by
  refine ⟨?_, rfl⟩
  have h := (eq_1_2_1 X hX y β).2
  simp only [logLik]
  have : ssr X y (olsCoef X y) / (2 * γ) ≤ ssr X y β / (2 * γ) :=
    div_le_div_of_nonneg_right h (by positivity)
  linarith

/-- **Proposition 1.5** (Hayashi, p. 49): if `SSR = e'e > 0`, the ML estimator of `(β, σ²)` is
`(b, SSR/n)`: it maximises `log L` over `β̃` and `γ̃ > 0`, and it is the unique maximiser. -/
theorem prop_1_5 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    (∀ β γ, 0 < γ →
      logLik X y β γ ≤ logLik X y (olsCoef X y) (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n)) ∧
    (∀ β γ, 0 < γ →
      logLik X y β γ = logLik X y (olsCoef X y) (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n) →
      β = olsCoef X y ∧ γ = olsResid X y ⬝ᵥ olsResid X y / Fintype.card n) := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hSb : ssr X y (olsCoef X y) = olsResid X y ⬝ᵥ olsResid X y := rfl
  refine ⟨fun β γ hγ => ?_, fun β γ hγ heq => ?_⟩
  · have h1 := (eq_1_5_6 X hX y β hγ).1
    have h2 := (ml_conc_max hm hS hγ).1
    exact h1.trans (by rw [ml_logLik_eq, ml_logLik_eq, hSb]; exact h2)
  · set S := olsResid X y ⬝ᵥ olsResid X y with hSdef
    have hc1 := (eq_1_5_6 X hX y β hγ).1
    have hc2 : logLik X y (olsCoef X y) γ ≤ logLik X y (olsCoef X y) (S / Fintype.card n) := by
      rw [ml_logLik_eq, ml_logLik_eq, hSb]; exact (ml_conc_max hm hS hγ).1
    have he2 : logLik X y (olsCoef X y) γ = logLik X y (olsCoef X y) (S / Fintype.card n) :=
      le_antisymm hc2 (by rw [← heq]; exact hc1)
    have hγeq : γ = S / Fintype.card n := by
      refine (ml_conc_max hm hS hγ).2 ?_
      rw [ml_logLik_eq, ml_logLik_eq, hSb] at he2
      exact he2
    have he1 : logLik X y β γ = logLik X y (olsCoef X y) γ := heq.trans he2.symm
    have hssr : ssr X y β = ssr X y (olsCoef X y) := by
      simp only [logLik] at he1
      have h2γ : (2 * γ) ≠ 0 := by positivity
      field_simp at he1
      linarith
    exact ⟨alg_ols_unique_min X hX y β hssr.le, hγeq⟩

/-- Hayashi, (1.5.7), p. 49: the ML estimator of `σ²` is `e'e/n = SSR/n = ((n − K)/n)s²`. -/
theorem eq_1_5_7 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ)
    (hnk : (Fintype.card k : ℝ) ≠ Fintype.card n) :
    olsResid X y ⬝ᵥ olsResid X y / Fintype.card n =
      ((Fintype.card n : ℝ) - Fintype.card k) / Fintype.card n * olsS2 X y := by
  have hd : (Fintype.card n : ℝ) - Fintype.card k ≠ 0 := sub_ne_zero.mpr (Ne.symm hnk)
  rw [olsS2]
  field_simp

/-- Hayashi, (1.5.8), p. 49: the maximised log likelihood is
`−(n/2)log(2π/n) − n/2 − (n/2)log(SSR)`, and the maximised likelihood is
`(2π/n)^{−n/2}·exp(−n/2)·SSR^{−n/2}`. -/
theorem eq_1_5_8 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ)
    (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    logLik X y (olsCoef X y) (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n) =
        -(Fintype.card n / 2) * Real.log (2 * Real.pi / Fintype.card n) - Fintype.card n / 2 -
          (Fintype.card n / 2) * Real.log (olsResid X y ⬝ᵥ olsResid X y) ∧
      Real.exp (logLik X y (olsCoef X y) (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n)) =
        (2 * Real.pi / Fintype.card n) ^ (-(Fintype.card n : ℝ) / 2) *
          Real.exp (-(Fintype.card n : ℝ) / 2) *
          (olsResid X y ⬝ᵥ olsResid X y) ^ (-(Fintype.card n : ℝ) / 2) := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set S := olsResid X y ⬝ᵥ olsResid X y with hSdef
  have h1 : logLik X y (olsCoef X y) (S / Fintype.card n) =
      -(Fintype.card n / 2) * Real.log (2 * Real.pi / Fintype.card n) - Fintype.card n / 2 -
        (Fintype.card n / 2) * Real.log S := by
    rw [logLik, show ssr X y (olsCoef X y) = S from rfl,
      Real.log_div hS.ne' hm.ne', Real.log_div (by positivity) hm.ne']
    field_simp
    ring
  refine ⟨h1, ?_⟩
  rw [h1, Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hS, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

omit [DecidableEq k] in
/-- Hayashi, Review Question 1.5.3, p. 54: concentrating `γ̃ = σ̃²` first, for `SSR(β̃) > 0` the
log likelihood is maximised over `γ̃ > 0` at `γ̃ = SSR(β̃)/n`, and the concentrated log likelihood
is `−(n/2)[1 + log(2π)] − (n/2)log(SSR(β̃)/n)`. -/
theorem review_1_5_3 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ)
    (hS : 0 < ssr X y β) :
    (∀ γ, 0 < γ → logLik X y β γ ≤ logLik X y β (ssr X y β / Fintype.card n)) ∧
      logLik X y β (ssr X y β / Fintype.card n) =
        -(Fintype.card n / 2) * (1 + Real.log (2 * Real.pi)) -
          (Fintype.card n / 2) * Real.log (ssr X y β / Fintype.card n) := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  refine ⟨fun γ hγ => (ml_conc_max hm hS hγ).1, ?_⟩
  rw [logLik]
  field_simp
  ring

omit [DecidableEq k] in
/-- Hayashi, (1.5.13a), p. 51: the score with respect to `β̃` is `X'(y − Xβ̃)/γ̃` (as the derivative
of `log L` in any direction `d`). -/
theorem eq_1_5_13a (X : Matrix n k ℝ) (y : n → ℝ) (β d : k → ℝ) (γ : ℝ) :
    HasDerivAt (fun t : ℝ => logLik X y (β + t • d) γ)
      (γ⁻¹ * ((Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ d)) 0 := by
  have h := (eq_1_2_3_grad X y β d).div_const (2 * γ) |>.const_sub
    (-(Fintype.card n / 2) * Real.log (2 * Real.pi) - (Fintype.card n / 2) * Real.log γ)
  refine h.congr_deriv ?_
  rw [mulVec_sub, mulVec_mulVec, sub_dotProduct, add_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul]
  rcases eq_or_ne γ 0 with h0 | h0
  · simp [h0]
  · field_simp
    ring

omit [DecidableEq k] in
/-- Hayashi, (1.5.13b), p. 51: the score with respect to `γ̃` is
`−n/(2γ̃) + (y − Xβ̃)'(y − Xβ̃)/(2γ̃²)`. -/
theorem eq_1_5_13b (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (fun g : ℝ => logLik X y β g)
      (-(Fintype.card n / (2 * γ)) + ssr X y β / (2 * γ ^ 2)) γ := by
  have hfun : (fun g : ℝ => logLik X y β g) = fun g => -(Fintype.card n / 2) *
      Real.log (2 * Real.pi) - (Fintype.card n / 2) * Real.log g - ssr X y β / 2 * g⁻¹ := by
    funext g; simp only [logLik]; ring
  rw [hfun]
  have h := (((Real.hasDerivAt_log hγ.ne').const_mul (Fintype.card n / 2 : ℝ)).const_sub
    (-(Fintype.card n / 2) * Real.log (2 * Real.pi))).sub
    ((hasDerivAt_inv hγ.ne').const_mul (ssr X y β / 2))
  refine h.congr_deriv ?_
  field_simp
  ring

omit [DecidableEq k] in
/-- Hayashi, (1.5.14a), p. 51: the `β̃β̃'` block of the Hessian is `−X'X/γ̃` (the derivative of the
`β`-score in direction `d'`). -/
theorem eq_1_5_14a (X : Matrix n k ℝ) (y : n → ℝ) (β d d' : k → ℝ) (γ : ℝ) :
    HasDerivAt (fun t : ℝ => γ⁻¹ * ((Xᵀ *ᵥ (y - X *ᵥ (β + t • d'))) ⬝ᵥ d))
      (-(γ⁻¹ * (d ⬝ᵥ ((Xᵀ * X) *ᵥ d')))) 0 := by
  have hform : ∀ t : ℝ, γ⁻¹ * ((Xᵀ *ᵥ (y - X *ᵥ (β + t • d'))) ⬝ᵥ d) =
      γ⁻¹ * ((Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ d) - t * (γ⁻¹ * (d ⬝ᵥ ((Xᵀ * X) *ᵥ d'))) := by
    intro t
    simp only [mulVec_add, mulVec_smul, mulVec_sub, mulVec_mulVec, sub_dotProduct,
      add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm d]
    ring
  simp_rw [hform]
  have := ((hasDerivAt_id (0 : ℝ)).mul_const (γ⁻¹ * (d ⬝ᵥ ((Xᵀ * X) *ᵥ d')))).const_sub
    (γ⁻¹ * ((Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ d))
  simpa using this

omit [DecidableEq k] in
/-- Hayashi, (1.5.14b), p. 51: `∂²log L/∂γ̃² = n/(2γ̃²) − (y − Xβ̃)'(y − Xβ̃)/γ̃³`. -/
theorem eq_1_5_14b (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (fun g : ℝ => -(Fintype.card n / (2 * g)) + ssr X y β / (2 * g ^ 2))
      (Fintype.card n / (2 * γ ^ 2) - ssr X y β / γ ^ 3) γ := by
  have hfun : (fun g : ℝ => -(Fintype.card n / (2 * g)) + ssr X y β / (2 * g ^ 2)) =
      fun g => -(Fintype.card n / 2 : ℝ) * g⁻¹ + ssr X y β / 2 * (g ^ 2)⁻¹ := by
    funext g; ring
  rw [hfun]
  have h := ((hasDerivAt_inv hγ.ne').const_mul (-(Fintype.card n / 2 : ℝ))).add
    (((hasDerivAt_pow 2 γ).inv (pow_ne_zero 2 hγ.ne')).const_mul (ssr X y β / 2))
  refine h.congr_deriv ?_
  field_simp
  ring

omit [DecidableEq k] in
/-- Hayashi, (1.5.14c), p. 51: `∂²log L/∂β̃∂γ̃ = −X'(y − Xβ̃)/γ̃²` (in direction `d`). -/
theorem eq_1_5_14c (X : Matrix n k ℝ) (y : n → ℝ) (β d : k → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (fun g : ℝ => g⁻¹ * ((Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ d))
      (-((γ ^ 2)⁻¹ * ((Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ d))) γ := by
  have := (hasDerivAt_inv hγ.ne').mul_const ((Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ d)
  convert this using 1
  ring

/-- Hayashi, Review Question 1.5.5, p. 54: the ML estimator `(b, SSR/n)` solves the likelihood
equations (1.5.13) = 0. -/
theorem review_1_5_5 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n)⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ olsCoef X y)) = 0 ∧
      -(Fintype.card n / (2 * (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n))) +
        ssr X y (olsCoef X y) / (2 * (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n) ^ 2) = 0 := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, ?_⟩
  · rw [show y - X *ᵥ olsCoef X y = olsResid X y from rfl, (eq_1_2_3 X hX y).2, smul_zero]
  · rw [show ssr X y (olsCoef X y) = olsResid X y ⬝ᵥ olsResid X y from rfl]
    field_simp
    ring

/-- Hayashi, (1.5.17), p. 52: the likelihood maximised subject to `Rβ̃ = r` is attained at the
restricted least squares estimator and `γ̃ = SSR_R/n`, with maximised log likelihood
`−(n/2)log(2π/n) − n/2 − (n/2)log(SSR_R)`. -/
theorem eq_1_5_17 [Nonempty n] {q : Type*} [Fintype q] [DecidableEq q] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ) (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0) (y : n → ℝ)
    (r : q → ℝ) (hS : 0 < ssr X y (rlsCoef X y R r)) :
    (∀ β γ, R *ᵥ β = r → 0 < γ → logLik X y β γ ≤
      logLik X y (rlsCoef X y R r) (ssr X y (rlsCoef X y R r) / Fintype.card n)) ∧
    logLik X y (rlsCoef X y R r) (ssr X y (rlsCoef X y R r) / Fintype.card n) =
      -(Fintype.card n / 2) * Real.log (2 * Real.pi / Fintype.card n) - Fintype.card n / 2 -
        (Fintype.card n / 2) * Real.log (ssr X y (rlsCoef X y R r)) := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set SR := ssr X y (rlsCoef X y R r) with hSR
  refine ⟨fun β γ hβ hγ => ?_, ?_⟩
  · have h1 : logLik X y β γ ≤ logLik X y (rlsCoef X y R r) γ := by
      simp only [logLik]
      have := (rls_min X hX R hW y r).2 β hβ
      have : SR / (2 * γ) ≤ ssr X y β / (2 * γ) := div_le_div_of_nonneg_right this (by positivity)
      linarith
    exact h1.trans (by rw [ml_logLik_eq, ml_logLik_eq]; exact (ml_conc_max hm hS hγ).1)
  · rw [logLik, ← hSR, Real.log_div hS.ne' hm.ne', Real.log_div (by positivity) hm.ne']
    field_simp
    ring

/-- Hayashi, (1.5.18)–(1.5.19), pp. 52–53: with `L_U`, `L_R` the maximised unrestricted and
restricted likelihoods, the likelihood ratio is `λ = L_U/L_R = (SSR_U/SSR_R)^{−n/2}`, and the
`F`-ratio (1.4.11) is `F = ((n − K)/#r)(λ^{2/n} − 1)`. -/
theorem eq_1_5_19 [Nonempty n] {q : Type*} [Fintype q] [DecidableEq q] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ) (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0) (y : n → ℝ)
    (r : q → ℝ) (hSU : 0 < olsResid X y ⬝ᵥ olsResid X y)
    (hSR : 0 < ssr X y (rlsCoef X y R r)) :
    Real.exp (logLik X y (olsCoef X y) (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n)) /
        Real.exp (logLik X y (rlsCoef X y R r) (ssr X y (rlsCoef X y R r) / Fintype.card n)) =
      (olsResid X y ⬝ᵥ olsResid X y / ssr X y (rlsCoef X y R r)) ^ (-(Fintype.card n : ℝ) / 2) ∧
    fSSR X y R r = ((Fintype.card n : ℝ) - Fintype.card k) / Fintype.card q *
      (((olsResid X y ⬝ᵥ olsResid X y / ssr X y (rlsCoef X y R r)) ^
        (-(Fintype.card n : ℝ) / 2)) ^ (2 / (Fintype.card n : ℝ)) - 1) := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set SU := olsResid X y ⬝ᵥ olsResid X y with hSUdef
  set SR := ssr X y (rlsCoef X y R r) with hSRdef
  have hU := (eq_1_5_8 X y hSU).1
  have hR := (eq_1_5_17 X hX R hW y r hSR).2
  constructor
  · rw [hU, hR, ← Real.exp_sub, Real.rpow_def_of_pos (div_pos hSU hSR),
      Real.log_div hSU.ne' hSR.ne']
    congr 1
    ring
  · rw [← Real.rpow_mul (div_pos hSU hSR).le,
      show -(Fintype.card n : ℝ) / 2 * (2 / Fintype.card n) = -1 by field_simp,
      Real.rpow_neg_one, inv_div, fSSR]
    rw [show ssr X y (olsCoef X y) = SU from rfl, ← hSRdef]
    rcases eq_or_ne ((Fintype.card n : ℝ) - Fintype.card k) 0 with h0 | h0
    · simp [h0]
    · field_simp

/-- Hayashi, p. 53: the `F`-ratio is a strictly increasing transformation of the likelihood ratio
`λ` (for `n > K`, `#r > 0`), so the `F`-test is the likelihood ratio test. -/
theorem ml_F_strictMono {m₁ m₂ N : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hN : 0 < N) :
    StrictMonoOn (fun lam : ℝ => m₂ / m₁ * (lam ^ (2 / N) - 1)) (Set.Ioi 0) := by
  intro a ha b hb hab
  have := Real.rpow_lt_rpow (le_of_lt ha) hab (by positivity : (0 : ℝ) < 2 / N)
  have hc : 0 < m₂ / m₁ := div_pos h₂ h₁
  simp only
  nlinarith

/-- Hayashi, Review Question 1.5.2, p. 53 (maximising the joint likelihood): when the joint log
likelihood separates as `ℓ(θ, ψ) = ℓ₁(θ) + ℓ₂(ψ)` with no functional relation between `θ` and `ψ`,
maximising it jointly is maximising `ℓ₁` and `ℓ₂` separately; in particular the ML estimator of
`θ = (β', σ²)'` is the one of Proposition 1.5. -/
theorem review_1_5_2_sep {Θ Ψ : Type*} (ℓ₁ : Θ → ℝ) (ℓ₂ : Ψ → ℝ) (θ : Θ) (ψ : Ψ) :
    (∀ θ' ψ', ℓ₁ θ' + ℓ₂ ψ' ≤ ℓ₁ θ + ℓ₂ ψ) ↔ (∀ θ', ℓ₁ θ' ≤ ℓ₁ θ) ∧ (∀ ψ', ℓ₂ ψ' ≤ ℓ₂ ψ) := by
  constructor
  · intro h
    exact ⟨fun θ' => by linarith [h θ' ψ], fun ψ' => by linarith [h θ ψ']⟩
  · rintro ⟨h1, h2⟩ θ' ψ'
    linarith [h1 θ', h2 ψ']

end Hayashi.FiniteSampleOLS
