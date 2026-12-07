/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultipleChoice.NestedLogit
import HANMultipleChoice.ConditionalLogit

/-!
# Exercises 26.1–26.11 (Hansen, §26.14, pp. 851–852)

The analytic exercises of Chapter 26. Exercises 26.12–26.18 are empirical (cps09mar and
Koppelman data) and are not formalised.

* 26.1 `exercise_26_1`; 26.2 `exercise_26_2`; 26.3 `exercise_26_3` (`eq_26_4`);
  26.4 `exercise_26_4` (`eq_26_8`); 26.5 `exercise_26_5` (`eq_26_9`, `eq_26_10`);
  26.6 `exercise_26_6`; 26.7 `exercise_26_7` (the estimator `n⁻¹ Σ_i γ̂ P̂_j(1 − P̂_j)` and the
  sign of its scalar factor); 26.8 `exercise_26_8` (`eq_26_11`); 26.9 `exercise_26_9`;
  26.10 `exercise_26_10_a`, `exercise_26_10_b` (within-group odds in nested logit depend only on
  the two alternatives: IIA holds within a nest); 26.11 `exercise_26_11_a`, `exercise_26_11_b`
  (between-group odds depend only on the two groups: IIA holds across nests).
-/

namespace Hansen.MultipleChoice

open MeasureTheory Finset AKMM.SovereignDefault
open scoped Matrix

/-- **Hansen, Exercise 26.1**, p. 851: in the multinomial logit (26.2), `0 ≤ P_j(x) ≤ 1` and
`Σ_j P_j(x) = 1`. -/
theorem exercise_26_1 {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ} (β : ι → Fin k → ℝ)
    (x : Fin k → ℝ) (j : ι) :
    0 ≤ mlogitP β x j ∧ mlogitP β x j ≤ 1 ∧ ∑ ℓ, mlogitP β x ℓ = 1 :=
  ⟨(logit_pos _ _).le, logit_le_one _ _, logit_sum _⟩

/-- **Hansen, Exercise 26.2**, p. 851: `P_j(x)` depends only on the coefficient differences
`β_ℓ − β_J`. -/
theorem exercise_26_2 {ι : Type*} [Fintype ι] {k : ℕ} (β : ι → Fin k → ℝ) (x : Fin k → ℝ)
    (J j : ι) : mlogitP β x j = mlogitP (fun ℓ => β ℓ - β J) x j := by
  unfold mlogitP
  rw [logit_sub_base _ J j]
  congr 1
  funext ℓ
  rw [dotProduct_sub]

/-- **Hansen, Exercise 26.3**, p. 851: the marginal effects of the multinomial logit are (26.4).
Proved as `eq_26_4`. -/
theorem exercise_26_3 {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ} (β : ι → Fin k → ℝ)
    (x h : Fin k → ℝ) (j : ι) :
    HasDerivAt (fun t : ℝ => mlogitP β (x + t • h) j) (logitME β x j ⬝ᵥ h) 0 :=
  eq_26_4 β x h j

/-- **Hansen, Exercise 26.4**, p. 851: (26.8) holds for the conditional logit model (i.i.d. Type I
extreme value errors). Proved as `eq_26_8`. -/
theorem exercise_26_4 {n p q : ℕ} (β : Fin (n + 1) → Fin p → ℝ) (γ : Fin q → ℝ)
    (w : Fin p → ℝ) (x : Fin (n + 1) → Fin q → ℝ) (j : Fin (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) => ev_gumbel)
        (choiceSet (fun ℓ => w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ) j) =
      ENNReal.ofReal (condLogitP β γ w x j) :=
  eq_26_8 β γ w x j

/-- **Hansen, Exercise 26.5**, p. 851: the conditional logit marginal effects are (26.9) and
(26.10). -/
theorem exercise_26_5 {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) {j ℓ : ι} (hjl : j ≠ ℓ)
    (h : Fin q → ℝ) :
    HasDerivAt (fun t : ℝ => condLogitP β γ w (Function.update x j (x j + t • h)) j)
        ((condLogitP β γ w x j * (1 - condLogitP β γ w x j)) • γ ⬝ᵥ h) 0 ∧
      HasDerivAt (fun t : ℝ => condLogitP β γ w (Function.update x ℓ (x ℓ + t • h)) j)
        ((-(condLogitP β γ w x j * condLogitP β γ w x ℓ)) • γ ⬝ᵥ h) 0 :=
  ⟨eq_26_9 β γ w x j h, eq_26_10 β γ w x hjl h⟩

/-- **Hansen, Exercise 26.6**, p. 851: the conditional logit `P_j(w, x)` depends only on
`β_ℓ − β_J` and `x_ℓ − x_J`. Proved as `cl_depends_on_differences`. -/
theorem exercise_26_6 {ι : Type*} [Fintype ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (J j : ι) :
    condLogitP β γ w x j = condLogitP (fun ℓ => β ℓ - β J) γ w (fun ℓ => x ℓ - x J) j :=
  cl_depends_on_differences β γ w x J j

/-- **Hansen, Exercise 26.7**, p. 851: an estimator of `AME_jj` is the sample average
`n⁻¹ Σ_i δ̂_jj(W_i, X_i) = (n⁻¹ Σ_i P̂_j(1 − P̂_j)) γ̂` of the plug-in marginal effect (26.9); with
`n ≥ 1` and at least two alternatives its scalar factor is positive, so its components have
the signs of `γ̂`. -/
theorem exercise_26_7 {ι : Type*} [Fintype ι] [DecidableEq ι] {n p q : ℕ}
    (βh : ι → Fin p → ℝ) (γh : Fin q → ℝ) (W : Fin n → Fin p → ℝ)
    (X : Fin n → ι → Fin q → ℝ) {j ℓ : ι} (hjl : ℓ ≠ j) (hn : 0 < n) :
    (n : ℝ)⁻¹ • ∑ i, clME βh γh (W i) (X i) j j =
        ((n : ℝ)⁻¹ * ∑ i, condLogitP βh γh (W i) (X i) j *
          (1 - condLogitP βh γh (W i) (X i) j)) • γh ∧
      0 < (n : ℝ)⁻¹ * ∑ i, condLogitP βh γh (W i) (X i) j *
          (1 - condLogitP βh γh (W i) (X i) j) := by
  have hne : Nonempty ι := ⟨j⟩
  refine ⟨?_, ?_⟩
  · unfold clME
    simp only [↓reduceIte, ← sum_smul, smul_smul]
  · have hn' : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine mul_pos (inv_pos.2 (Nat.cast_pos.2 hn)) (sum_pos (fun i _ => ?_) univ_nonempty)
    exact mul_pos (logit_pos _ _) (sub_pos.2 (logit_lt_one _ hjl))

/-- **Hansen, Exercise 26.8**, p. 851: (26.11). Proved as `eq_26_11`. -/
theorem exercise_26_8 {ι : Type*} [Fintype ι] {p q : ℕ} (β : ι → Fin p → ℝ) (γ : Fin q → ℝ)
    (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j ℓ : ι) :
    condLogitP β γ w x j / condLogitP β γ w x ℓ =
      Real.exp (w ⬝ᵥ β j + x j ⬝ᵥ γ) / Real.exp (w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ) :=
  eq_26_11 β γ w x j ℓ

/-- **Hansen, Exercise 26.9**, p. 851: without alternative-invariant regressors,
`P_j(x)/P_ℓ(x) = exp((x_j − x_ℓ)'γ)`. Proved as `cl_odds_exp`. -/
theorem exercise_26_9 {ι : Type*} [Fintype ι] {q : ℕ} (γ : Fin q → ℝ) (x : ι → Fin q → ℝ)
    (j ℓ : ι) :
    logitProb (fun m => x m ⬝ᵥ γ) j / logitProb (fun m => x m ⬝ᵥ γ) ℓ =
      Real.exp ((x j - x ℓ) ⬝ᵥ γ) :=
  cl_odds_exp γ x j ℓ

/-- **Hansen, Exercise 26.10**, p. 851: in the nested logit, for alternatives `k, ℓ` in the same
group `j`, `P_{jk}/P_{jℓ} = exp((μ_{jk} − μ_{jℓ})/τ_j)`. -/
theorem exercise_26_10_a {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ : α → ℝ) {a b : α} (hab : grp a = grp b) :
    nestCond grp τ μ a * nestGroup grp τ μ (grp a) /
        (nestCond grp τ μ b * nestGroup grp τ μ (grp b)) =
      Real.exp ((μ a - μ b) / τ (grp a)) := by
  have hG : 0 < nestGroup grp τ μ (grp a) :=
    div_pos (Real.rpow_pos_of_pos (nestIt_pos grp τ μ a) _) (nest_den_pos grp τ μ a)
  unfold nestCond
  rw [← hab, mul_div_mul_right _ _ hG.ne', div_div_div_cancel_right₀ (nestIt_pos grp τ μ a).ne',
    ← Real.exp_sub, sub_div]

/-- **Hansen, Exercise 26.10**, p. 851: the within-group ratio `P_{jk}/P_{jℓ}` is independent of
the variables of the other groups (indeed of all other alternatives): two utility vectors that
agree at `k` and `ℓ` give the same ratio. IIA holds within a nest. -/
theorem exercise_26_10_b {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ μ' : α → ℝ) {a b : α} (hab : grp a = grp b) (ha : μ a = μ' a)
    (hb : μ b = μ' b) :
    nestCond grp τ μ a * nestGroup grp τ μ (grp a) /
        (nestCond grp τ μ b * nestGroup grp τ μ (grp b)) =
      nestCond grp τ μ' a * nestGroup grp τ μ' (grp a) /
        (nestCond grp τ μ' b * nestGroup grp τ μ' (grp b)) := by
  rw [exercise_26_10_a grp τ μ hab, exercise_26_10_a grp τ μ' hab, ha, hb]

/-- **Hansen, Exercise 26.11**, p. 851: for groups `j`, `ℓ`, the ratio of group probabilities is
`P_j/P_ℓ = I_j^{τ_j}/I_ℓ^{τ_ℓ}`, `I_j = Σ_m exp(μ_{jm}/τ_j)`. -/
theorem exercise_26_11_a {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ : α → ℝ) (a : α) (g h : ι) :
    nestGroup grp τ μ g / nestGroup grp τ μ h =
      nestIt grp τ μ g ^ τ g / nestIt grp τ μ h ^ τ h := by
  unfold nestGroup
  rw [div_div_div_cancel_right₀ (nest_den_pos grp τ μ a).ne']

/-- **Hansen, Exercise 26.11**, p. 851: the ratio `P_j/P_ℓ` is independent of the variables of
the other groups: utility vectors agreeing on groups `j` and `ℓ` give the same ratio. IIA holds
across nests. -/
theorem exercise_26_11_b {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ μ' : α → ℝ) (a a' : α) {g h : ι}
    (hg : ∀ b, grp b = g → μ b = μ' b) (hh : ∀ b, grp b = h → μ b = μ' b) :
    nestGroup grp τ μ g / nestGroup grp τ μ h = nestGroup grp τ μ' g / nestGroup grp τ μ' h := by
  rw [exercise_26_11_a grp τ μ a, exercise_26_11_a grp τ μ' a']
  have hI : ∀ g', (∀ b, grp b = g' → μ b = μ' b) → nestIt grp τ μ g' = nestIt grp τ μ' g' :=
    fun g' hg' => sum_congr rfl fun b hb => by rw [hg' b (mem_filter.1 hb).2]
  rw [hI g hg, hI h hh]

end Hansen.MultipleChoice
