/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANBinaryChoice.Likelihood

/-!
# Binary panel data: Chamberlain's conditional logit (Hansen, §25.13, pp. 824–825)

The fixed-effects logit model `P[Yᵢₜ = 1] = Λ(Xᵢₜ'β + uᵢ)` with `T = 2` and the two periods
independent given `(Xᵢ, uᵢ)`. `chamP t y` is `P[Yᵢₜ = y]` with index `aₜ = Xᵢₜ'β + uᵢ`;
`chamJoint` is the joint probability of `(Yᵢ₁, Yᵢ₂)` and `chamCond` the conditional probability
given `Nᵢ = Yᵢ₁ + Yᵢ₂`.

* `panel_choice`: `P[Y = 0] = exp(−a)/(1 + exp(−a))`, `P[Y = 1] = 1/(1 + exp(−a))`,
  `P[Y = 0]/P[Y = 1] = exp(−a)`.
* `panel_odds_ratio`: `P[Y₁ = 0]P[Y₂ = 1]/(P[Y₁ = 1]P[Y₂ = 0]) = exp((X₂ − X₁)'β)`, free of
  `uᵢ`.
* `panel_cond_one`: `P[Y₁ = 1 | N = 1] = 1/(1 + exp(ΔX'β)) = 1 − Λ(ΔX'β)` and
  `P[Y₁ = 0 | N = 1] = Λ(ΔX'β)`.
* `panel_cond_zero`, `panel_cond_two`: `P[Yₜ = 0 | N = 0] = 1` and `P[Yₜ = 1 | N = 2] = 1`;
  `panel_cond_zero_printed_false`: the printed "`P[Yᵢₜ = 0 | Nᵢ = 0] = 0`" is false.
* `panel_loglik_term`, `panel_loglik`: the conditional log likelihood
  `ℓₙ(β) = Σ 1{Nᵢ = 1}[(1 − Yᵢ₁)Yᵢ₂ log Λ(ΔXᵢ'β) + Yᵢ₁(1 − Yᵢ₂) log(1 − Λ(ΔXᵢ'β))]` is the sum of
  the log conditional probabilities of the switchers, for every value of the fixed effects.
* `panel_time_invariant`: coefficients of time-invariant regressors are not identified;
  `panel_diff_not_free`: the probability of `ΔYᵢₜ = 1` depends on `uᵢ`.
-/

namespace Hansen.BinaryChoice

open Real Hayashi.MaximumLikelihoodExamples

/-- `P[Yₜ = y]` in the logit model with index `a = Xₜ'β + u`. -/
noncomputable def chamP (a : ℝ) (y : Bool) : ℝ := if y then sigmoid a else 1 - sigmoid a

/-- The joint probability of `(Y₁, Y₂)` for independent periods with indices `a₁`, `a₂`. -/
noncomputable def chamJoint (a₁ a₂ : ℝ) (y₁ y₂ : Bool) : ℝ := chamP a₁ y₁ * chamP a₂ y₂

/-- The conditional probability of `(Y₁, Y₂)` given `N = Y₁ + Y₂ = y₁ + y₂`. -/
noncomputable def chamCond (a₁ a₂ : ℝ) (y₁ y₂ : Bool) : ℝ :=
  chamJoint a₁ a₂ y₁ y₂ / ∑ p ∈ (Finset.univ : Finset (Bool × Bool)).filter
    (fun p => p.1.toNat + p.2.toNat = y₁.toNat + y₂.toNat), chamJoint a₁ a₂ p.1 p.2

/-- `P[Y = y] > 0`. -/
theorem panel_chamP_pos (a : ℝ) (y : Bool) : 0 < chamP a y := by
  unfold chamP
  split_ifs
  · exact sigmoid_pos a
  · linarith [sigmoid_lt_one a]

/-- **Hansen, §25.13**, p. 824: the logit choice probabilities
`P[Yᵢₜ = 0] = exp(−X'β − u)/(1 + exp(−X'β − u))`, `P[Yᵢₜ = 1] = 1/(1 + exp(−X'β − u))`, and
their ratio `P[Yᵢₜ = 0]/P[Yᵢₜ = 1] = exp(−X'β − u)`. -/
theorem panel_choice (a : ℝ) :
    chamP a false = exp (-a) / (1 + exp (-a)) ∧ chamP a true = 1 / (1 + exp (-a)) ∧
      chamP a false / chamP a true = exp (-a) := by
  have h := exp_pos (-a)
  have h1 : chamP a false = exp (-a) / (1 + exp (-a)) := by
    simp only [chamP, Bool.false_eq_true, ↓reduceIte, sigmoid_def]
    field_simp
    ring
  have h2 : chamP a true = 1 / (1 + exp (-a)) := by
    simp only [chamP, ↓reduceIte, sigmoid_def, one_div]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  field_simp

/-- **Hansen, §25.13**, p. 824: the odds ratio
`P[Y₁ = 0]P[Y₂ = 1]/(P[Y₁ = 1]P[Y₂ = 0]) = exp(−X₁'β − u)/exp(−X₂'β − u) = exp((X₂ − X₁)'β)`
does not depend on the fixed effect `u`. -/
theorem panel_odds_ratio {k : ℕ} (x₁ x₂ β : Fin k → ℝ) (u : ℝ) :
    chamP (x₁ ⬝ᵥ β + u) false * chamP (x₂ ⬝ᵥ β + u) true /
        (chamP (x₁ ⬝ᵥ β + u) true * chamP (x₂ ⬝ᵥ β + u) false) =
      exp ((x₂ - x₁) ⬝ᵥ β) := by
  have r1 := (panel_choice (x₁ ⬝ᵥ β + u)).2.2
  have r2 := (panel_choice (x₂ ⬝ᵥ β + u)).2.2
  have p1 := panel_chamP_pos (x₁ ⬝ᵥ β + u) true
  have p2 := panel_chamP_pos (x₂ ⬝ᵥ β + u) false
  have q2 := panel_chamP_pos (x₂ ⬝ᵥ β + u) true
  have e : chamP (x₁ ⬝ᵥ β + u) false * chamP (x₂ ⬝ᵥ β + u) true /
      (chamP (x₁ ⬝ᵥ β + u) true * chamP (x₂ ⬝ᵥ β + u) false) =
      (chamP (x₁ ⬝ᵥ β + u) false / chamP (x₁ ⬝ᵥ β + u) true) /
        (chamP (x₂ ⬝ᵥ β + u) false / chamP (x₂ ⬝ᵥ β + u) true) := by
    field_simp
  rw [e, r1, r2, ← exp_sub, sub_dotProduct]
  congr 1
  ring

/-- The pairs with `N = 1`. -/
theorem panel_filter_one :
    (Finset.univ : Finset (Bool × Bool)).filter (fun p => p.1.toNat + p.2.toNat = 1) =
      {(true, false), (false, true)} := by decide

/-- **Hansen, §25.13**, p. 825: `P[Y₁ = 1 | N = 1] = P[Y₁ = 1]P[Y₂ = 0]/(P[Y₁ = 1]P[Y₂ = 0] +
P[Y₁ = 0]P[Y₂ = 1]) = 1/(1 + exp(ΔX'β)) = 1 − Λ(ΔX'β)`, and similarly
`P[Y₁ = 0 | N = 1] = Λ(ΔX'β)`, `ΔX = X₂ − X₁`; neither depends on `u`. -/
theorem panel_cond_one {k : ℕ} (x₁ x₂ β : Fin k → ℝ) (u : ℝ) :
    chamCond (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) true false =
        1 / (1 + exp ((x₂ - x₁) ⬝ᵥ β)) ∧
      1 / (1 + exp ((x₂ - x₁) ⬝ᵥ β)) = 1 - sigmoid ((x₂ - x₁) ⬝ᵥ β) ∧
      chamCond (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) false true = sigmoid ((x₂ - x₁) ⬝ᵥ β) := by
  have hodds := panel_odds_ratio x₁ x₂ β u
  have p1 := panel_chamP_pos (x₁ ⬝ᵥ β + u) true
  have p2 := panel_chamP_pos (x₂ ⬝ᵥ β + u) false
  have q1 := panel_chamP_pos (x₁ ⬝ᵥ β + u) false
  have q2 := panel_chamP_pos (x₂ ⬝ᵥ β + u) true
  have hden : ∀ y₁ y₂ : Bool, y₁.toNat + y₂.toNat = 1 →
      ∑ p ∈ (Finset.univ : Finset (Bool × Bool)).filter
        (fun p => p.1.toNat + p.2.toNat = y₁.toNat + y₂.toNat),
          chamJoint (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) p.1 p.2 =
        chamP (x₁ ⬝ᵥ β + u) true * chamP (x₂ ⬝ᵥ β + u) false +
          chamP (x₁ ⬝ᵥ β + u) false * chamP (x₂ ⬝ᵥ β + u) true := by
    intro y₁ y₂ h
    rw [h, panel_filter_one, Finset.sum_pair (by decide)]
    rfl
  have hc1 : chamCond (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) true false =
      1 / (1 + exp ((x₂ - x₁) ⬝ᵥ β)) := by
    rw [chamCond, hden true false (by decide), ← hodds]
    simp only [chamJoint]
    field_simp
  have hc0 : chamCond (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) false true = sigmoid ((x₂ - x₁) ⬝ᵥ β) := by
    rw [chamCond, hden false true (by decide), eq_8_1_2, ← hodds]
    simp only [chamJoint]
    field_simp
  have hl : 1 / (1 + exp ((x₂ - x₁) ⬝ᵥ β)) = 1 - sigmoid ((x₂ - x₁) ⬝ᵥ β) := by
    rw [← sigmoid_neg, sigmoid_def, neg_neg, one_div]
  exact ⟨hc1, hl, hc0⟩

/-- **Hansen, §25.13**, p. 824, corrected: when `Nᵢ = 0` both choices are `0`, so
`P[Yᵢ₁ = 0, Yᵢ₂ = 0 | Nᵢ = 0] = 1` (hence `P[Yᵢₜ = 0 | Nᵢ = 0] = 1`), for all `β` and `u`. -/
theorem panel_cond_zero (a₁ a₂ : ℝ) : chamCond a₁ a₂ false false = 1 := by
  have hf : (Finset.univ : Finset (Bool × Bool)).filter
      (fun p => p.1.toNat + p.2.toNat = (false.toNat + false.toNat)) = {(false, false)} := by
    decide
  rw [chamCond, hf, Finset.sum_singleton]
  exact div_self (mul_pos (panel_chamP_pos _ _) (panel_chamP_pos _ _)).ne'

/-- **Printed error**, Hansen, §25.13, p. 824: "`P[Yᵢₜ = 0 | Nᵢ = 0] = 0`" is false; the
conditional probability is `1` (`panel_cond_zero`). -/
theorem panel_cond_zero_printed_false (a₁ a₂ : ℝ) : chamCond a₁ a₂ false false ≠ 0 := by
  rw [panel_cond_zero]
  exact one_ne_zero

/-- **Hansen, §25.13**, p. 824: when `Nᵢ = 2`, `P[Yᵢ₁ = 1, Yᵢ₂ = 1 | Nᵢ = 2] = 1`. -/
theorem panel_cond_two (a₁ a₂ : ℝ) : chamCond a₁ a₂ true true = 1 := by
  have hf : (Finset.univ : Finset (Bool × Bool)).filter
      (fun p => p.1.toNat + p.2.toNat = (true.toNat + true.toNat)) = {(true, true)} := by
    decide
  rw [chamCond, hf, Finset.sum_singleton]
  exact div_self (mul_pos (panel_chamP_pos _ _) (panel_chamP_pos _ _)).ne'

/-- **Hansen, §25.13**, p. 825: for a switcher (`N = 1`) the log conditional probability of the
observed `(Y₁, Y₂)` is `(1 − Y₁)Y₂ log Λ(ΔX'β) + Y₁(1 − Y₂) log(1 − Λ(ΔX'β))`, whatever the
fixed effect `u`. -/
theorem panel_loglik_term {k : ℕ} (x₁ x₂ β : Fin k → ℝ) (u : ℝ) (y₁ y₂ : Bool)
    (hN : y₁.toNat + y₂.toNat = 1) :
    Real.log (chamCond (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) y₁ y₂) =
      (1 - (y₁.toNat : ℝ)) * y₂.toNat * Real.log (sigmoid ((x₂ - x₁) ⬝ᵥ β)) +
        y₁.toNat * (1 - (y₂.toNat : ℝ)) * Real.log (1 - sigmoid ((x₂ - x₁) ⬝ᵥ β)) := by
  obtain ⟨h1, h2, h3⟩ := panel_cond_one x₁ x₂ β u
  cases y₁ <;> cases y₂
  · simp at hN
  · simp [h3]
  · rw [h1, h2]
    simp
  · simp at hN

/-- **Hansen, §25.13**, p. 825: Chamberlain's conditional log likelihood. Summing the log
conditional probabilities over the switchers (`Nᵢ = 1`; non-switchers have conditional
probability one and are dropped),
`Σᵢ 1{Nᵢ = 1} log P[Yᵢ₁, Yᵢ₂ | Nᵢ] = Σᵢ 1{Nᵢ = 1}[(1 − Yᵢ₁)Yᵢ₂ log Λ(ΔXᵢ'β) +
Yᵢ₁(1 − Yᵢ₂) log(1 − Λ(ΔXᵢ'β))]`, which is free of the fixed effects `uᵢ`. -/
theorem panel_loglik {n k : ℕ} (x₁ x₂ : Fin n → Fin k → ℝ) (y₁ y₂ : Fin n → Bool)
    (u : Fin n → ℝ) (β : Fin k → ℝ) :
    ∑ i, (if (y₁ i).toNat + (y₂ i).toNat = 1 then
        Real.log (chamCond (x₁ i ⬝ᵥ β + u i) (x₂ i ⬝ᵥ β + u i) (y₁ i) (y₂ i)) else 0) =
      ∑ i, (if (y₁ i).toNat + (y₂ i).toNat = 1 then
        (1 - ((y₁ i).toNat : ℝ)) * (y₂ i).toNat * Real.log (sigmoid ((x₂ i - x₁ i) ⬝ᵥ β)) +
          (y₁ i).toNat * (1 - ((y₂ i).toNat : ℝ)) *
            Real.log (1 - sigmoid ((x₂ i - x₁ i) ⬝ᵥ β)) else 0) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact panel_loglik_term _ _ β (u i) _ _ h
  · rfl

/-- **Hansen, §25.13**, p. 825: "coefficients for time-invariant regressors are not
identified": if regressor `j` does not change over time (`ΔXᵢⱼ = 0`), the conditional
likelihood is the same at `β` and at `β + c eⱼ` for every `c`. -/
theorem panel_time_invariant {k : ℕ} (x₁ x₂ β : Fin k → ℝ) (j : Fin k) (hj : x₂ j = x₁ j)
    (c : ℝ) : (x₂ - x₁) ⬝ᵥ (β + c • Pi.single j 1) = (x₂ - x₁) ⬝ᵥ β := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_single, Pi.sub_apply, hj, sub_self,
    zero_mul, smul_zero, add_zero]

/-- **Hansen, §25.13**, p. 824: the transformation `ΔYᵢₜ` "does not eliminate `uᵢ`": with
`X₁'β = X₂'β = 0`, `P[ΔY = 1] = P[Y₂ = 1]P[Y₁ = 0] = Λ(u)(1 − Λ(u))` takes the value `1/4` at
`u = 0` and a different value at `u = 1`. -/
theorem panel_diff_not_free :
    chamP 0 true * chamP 0 false = 1 / 4 ∧ chamP 1 true * chamP 1 false ≠ 1 / 4 := by
  refine ⟨by simp only [chamP, ↓reduceIte, Bool.false_eq_true, sigmoid_zero]; norm_num, ?_⟩
  simp only [chamP, ↓reduceIte, Bool.false_eq_true]
  intro h
  have h1 : sigmoid 1 ≠ 1 / 2 := by
    rw [← inv_eq_one_div, ← sigmoid_zero]
    exact fun he => one_ne_zero (sigmoid_injective he)
  have : (sigmoid 1 - 1 / 2) ^ 2 = 0 := by nlinarith
  exact h1 (by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this])

end Hansen.BinaryChoice
