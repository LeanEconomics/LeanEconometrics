/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import HANMultipleChoice.ChoiceFromCDF

/-!
# Conditional logit and independence of irrelevant alternatives (Hansen, §§26.4–26.5, pp. 833–837)

The conditional logit model (26.7) `U_j* = W'β_j + X_j'γ + ε_j` with i.i.d. Type I extreme value
errors, its response probabilities (26.8), marginal effects (26.9)–(26.10) and the IIA property
(26.11).

* `condLogitP`, `eq_26_8` (Exercise 26.4, from AKMM's `ev_logit_of_gumbel`) and `eq_26_8_gev`
  (footnote 5: with GEV errors the model is unaltered up to the unidentified scale `τ`).
* `cl_hasDerivAt`: the derivative of `P_j` in the direction `h` of `x_ℓ` is
  `h'γ P_j(1{j = ℓ} − P_ℓ)`; `eq_26_9` and `eq_26_10`; the symmetry `δ_{jℓ} = δ_{ℓj}`
  (`cl_symm`).
* The signs of average marginal effects: `AME_jj = E[P_j(1 − P_j)]γ` with a positive factor and
  `AME_jℓ = −E[P_jP_ℓ]γ` with a negative one (`cl_ame_own`, `cl_ame_cross`).
* Exercise 26.6 (`cl_depends_on_differences`), the interaction model `γ = γ₁ + γ₂W`
  (`cl_interaction`).
* (26.11) (`eq_26_11`, Exercise 26.8), Exercise 26.9 (`cl_odds_exp`), the odds do not depend on
  other alternatives' inputs (`iia_other_inputs`) nor on the presence of further alternatives
  (`iia_add_alternative`), and the red bus/blue bus arithmetic (`red_blue_two`,
  `red_blue_three`).
-/

namespace Hansen.MultipleChoice

open MeasureTheory Finset AKMM.SovereignDefault
open scoped Matrix

/-- Hansen, (26.8), p. 834: the conditional logit response probability
`P_j(w, x) = exp(w'β_j + x_j'γ)/Σ_ℓ exp(w'β_ℓ + x_ℓ'γ)`. -/
noncomputable def condLogitP {ι : Type*} [Fintype ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j : ι) : ℝ :=
  logitProb (fun ℓ => w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ) j

/-- **Hansen, (26.8)**, p. 834 (Exercise 26.4): with i.i.d. Type I extreme value errors the
conditional logit model (26.7) has response probabilities (26.8). -/
theorem eq_26_8 {n p q : ℕ} (β : Fin (n + 1) → Fin p → ℝ) (γ : Fin q → ℝ) (w : Fin p → ℝ)
    (x : Fin (n + 1) → Fin q → ℝ) (j : Fin (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) => ev_gumbel)
        (choiceSet (fun ℓ => w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ) j) =
      ENNReal.ofReal (condLogitP β γ w x j) :=
  ev_logit_of_gumbel _ j

/-- Hansen, p. 834, footnote 5: with GEV errors (26.3) the conditional logit probabilities are
(26.8) with the coefficients divided by the unidentified `τ`. -/
theorem eq_26_8_gev {ι : Type*} [Fintype ι] {p q : ℕ} (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] {τ : ℝ} (hτ : 0 < τ)
    (hν : ∀ a, ν (Set.Iic a) = ENNReal.ofReal (gevCDF τ a)) (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j : ι) :
    ν.real (choiceSet (fun ℓ => w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ) j) =
      condLogitP (fun ℓ => τ⁻¹ • β ℓ) (τ⁻¹ • γ) w x j := by
  classical
  have h := theorem_26_1_law (k := 1) ν hτ hν (fun ℓ _ => w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ)
    (fun _ => 1) j
  have hv : ∀ ℓ, ((fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ fun _ => w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ) =
      w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ := by
    intro ℓ; simp [dotProduct]
  simp only [hv] at h
  rw [h]
  unfold condLogitP
  congr 1
  funext ℓ
  simp only [dotProduct_smul, smul_eq_mul]
  ring

/-- The derivative of the conditional logit probability `P_j` when `x_ℓ` moves in direction
`h`: `h'γ P_j(1{j = ℓ} − P_ℓ)`. -/
theorem cl_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j ℓ : ι) (h : Fin q → ℝ) :
    HasDerivAt (fun t : ℝ => condLogitP β γ w (Function.update x ℓ (x ℓ + t • h)) j)
      (h ⬝ᵥ γ * (condLogitP β γ w x j *
        ((if j = ℓ then 1 else 0) - condLogitP β γ w x ℓ))) 0 := by
  have hne : Nonempty ι := ⟨j⟩
  have hv : ∀ m, HasDerivAt
      (fun s : ℝ => w ⬝ᵥ β m + Function.update x ℓ (x ℓ + s • h) m ⬝ᵥ γ)
      (if m = ℓ then h ⬝ᵥ γ else 0) 0 := by
    intro m
    by_cases hm : m = ℓ
    · subst hm
      simp only [Function.update_self, ite_true, add_dotProduct, smul_dotProduct, smul_eq_mul]
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (h ⬝ᵥ γ)).const_add
        (x m ⬝ᵥ γ)).const_add (w ⬝ᵥ β m)
    · simp only [Function.update_of_ne hm, hm, ite_false]
      exact hasDerivAt_const _ _
  have hd := logit_hasDerivAt (fun s m => w ⬝ᵥ β m + Function.update x ℓ (x ℓ + s • h) m ⬝ᵥ γ)
    _ 0 hv j
  simp only [zero_smul, add_zero, Function.update_eq_self] at hd
  refine hd.congr_deriv ?_
  unfold condLogitP
  rw [sum_eq_single ℓ (fun m _ hm => by simp [hm]) (by simp)]
  by_cases hj : j = ℓ
  · subst hj; simp only [↓reduceIte]; ring
  · simp only [hj, ↓reduceIte]; ring

/-- Hansen, (26.9)–(26.10), p. 834: the marginal effect `δ_{jℓ}(w, x) = ∂P_j/∂x_ℓ`,
`γP_j(1{j = ℓ} − P_ℓ)`. -/
noncomputable def clME {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j ℓ : ι) : Fin q → ℝ :=
  (condLogitP β γ w x j * ((if j = ℓ then 1 else 0) - condLogitP β γ w x ℓ)) • γ

/-- **Hansen, (26.9)**, p. 834 (Exercise 26.5): `∂P_j/∂x_j = γP_j(1 − P_j)`, in every
direction `h`. -/
theorem eq_26_9 {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j : ι) (h : Fin q → ℝ) :
    HasDerivAt (fun t : ℝ => condLogitP β γ w (Function.update x j (x j + t • h)) j)
      ((condLogitP β γ w x j * (1 - condLogitP β γ w x j)) • γ ⬝ᵥ h) 0 := by
  have hd := cl_hasDerivAt β γ w x j j h
  simp only [ite_true] at hd
  refine hd.congr_deriv ?_
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
  ring

/-- **Hansen, (26.10)**, p. 834 (Exercise 26.5): for `j ≠ ℓ`, `∂P_j/∂x_ℓ = −γP_jP_ℓ`. -/
theorem eq_26_10 {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) {j ℓ : ι} (hjl : j ≠ ℓ)
    (h : Fin q → ℝ) :
    HasDerivAt (fun t : ℝ => condLogitP β γ w (Function.update x ℓ (x ℓ + t • h)) j)
      ((-(condLogitP β γ w x j * condLogitP β γ w x ℓ)) • γ ⬝ᵥ h) 0 := by
  have hd := cl_hasDerivAt β γ w x j ℓ h
  simp only [hjl, ite_false] at hd
  refine hd.congr_deriv ?_
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
  ring

/-- `clME` is the derivative of (26.9)–(26.10): `h'δ_{jℓ}` in direction `h`. -/
theorem clME_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ}
    (β : ι → Fin p → ℝ) (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j ℓ : ι)
    (h : Fin q → ℝ) :
    HasDerivAt (fun t : ℝ => condLogitP β γ w (Function.update x ℓ (x ℓ + t • h)) j)
      (clME β γ w x j ℓ ⬝ᵥ h) 0 := by
  refine (cl_hasDerivAt β γ w x j ℓ h).congr_deriv ?_
  unfold clME
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
  ring

/-- **Hansen, p. 834**: the symmetric response `δ_{jℓ}(w, x) = δ_{ℓj}(w, x)`. -/
theorem cl_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j ℓ : ι) :
    clME β γ w x j ℓ = clME β γ w x ℓ j := by
  unfold clME
  by_cases h : j = ℓ
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false]
    congr 1
    ring

/-- Hansen, p. 834: the own average marginal effect `AME_jj = E[δ_jj] = E[P_j(1 − P_j)]γ`, with
`E[P_j(1 − P_j)] > 0` when there are at least two alternatives: the components of `AME_jj` have
the signs of the components of `γ`. -/
theorem cl_ame_own {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {q : ℕ} (γ : Fin q → ℝ) (v : Ω → ι → ℝ) (hv : Measurable v)
    {j ℓ : ι} (hjl : ℓ ≠ j) :
    ∫ ω, (logitProb (v ω) j * (1 - logitProb (v ω) j)) • γ ∂P =
        (∫ ω, logitProb (v ω) j * (1 - logitProb (v ω) j) ∂P) • γ ∧
      0 < ∫ ω, logitProb (v ω) j * (1 - logitProb (v ω) j) ∂P := by
  have hne : Nonempty ι := ⟨j⟩
  refine ⟨integral_smul_const _ γ, ?_⟩
  have hc : Continuous fun u : ι → ℝ => logitProb u j * (1 - logitProb u j) :=
    (ev_logit_continuous j).mul (continuous_const.sub (ev_logit_continuous j))
  have hm : Measurable fun ω => logitProb (v ω) j * (1 - logitProb (v ω) j) :=
    hc.measurable.comp hv
  have hpos : ∀ ω, 0 < logitProb (v ω) j * (1 - logitProb (v ω) j) := fun ω =>
    mul_pos (logit_pos _ _) (sub_pos.2 (logit_lt_one _ hjl))
  have hint : Integrable (fun ω => logitProb (v ω) j * (1 - logitProb (v ω) j)) P := by
    refine Integrable.of_bound (C := 1) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hpos ω)]
    have h1 := logit_le_one (v ω) j
    have h0 := (logit_pos (v ω) j).le
    nlinarith
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hpos ω).le) hint]
  have : Function.support (fun ω => logitProb (v ω) j * (1 - logitProb (v ω) j)) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (hpos ω).ne'
  rw [this, measure_univ]
  exact one_pos

/-- Hansen, p. 834: the cross average marginal effect `AME_jℓ = −E[P_jP_ℓ]γ` (`j ≠ ℓ`), with
`E[P_jP_ℓ] > 0`: the components of `AME_jℓ` have the signs opposite to those of `γ`. -/
theorem cl_ame_cross {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {q : ℕ} (γ : Fin q → ℝ) (v : Ω → ι → ℝ) (hv : Measurable v)
    (j ℓ : ι) :
    ∫ ω, (-(logitProb (v ω) j * logitProb (v ω) ℓ)) • γ ∂P =
        -(∫ ω, logitProb (v ω) j * logitProb (v ω) ℓ ∂P) • γ ∧
      0 < ∫ ω, logitProb (v ω) j * logitProb (v ω) ℓ ∂P := by
  have hne : Nonempty ι := ⟨j⟩
  refine ⟨by rw [integral_smul_const, integral_neg], ?_⟩
  have hc : Continuous fun u : ι → ℝ => logitProb u j * logitProb u ℓ :=
    (ev_logit_continuous j).mul (ev_logit_continuous ℓ)
  have hm : Measurable fun ω => logitProb (v ω) j * logitProb (v ω) ℓ := hc.measurable.comp hv
  have hpos : ∀ ω, 0 < logitProb (v ω) j * logitProb (v ω) ℓ := fun ω =>
    mul_pos (logit_pos _ _) (logit_pos _ _)
  have hint : Integrable (fun ω => logitProb (v ω) j * logitProb (v ω) ℓ) P := by
    refine Integrable.of_bound (C := 1) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hpos ω)]
    have h1 := logit_le_one (v ω) j
    have h2 := logit_le_one (v ω) ℓ
    have h3 := (logit_pos (v ω) j).le
    nlinarith
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hpos ω).le) hint]
  have : Function.support (fun ω => logitProb (v ω) j * logitProb (v ω) ℓ) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (hpos ω).ne'
  rw [this, measure_univ]
  exact one_pos

/-- Hansen, Exercise 26.6, p. 851: the conditional logit probability depends only on the
coefficient differences `β_ℓ − β_J` and the variable differences `x_ℓ − x_J`. -/
theorem cl_depends_on_differences {ι : Type*} [Fintype ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (J j : ι) :
    condLogitP β γ w x j =
      condLogitP (fun ℓ => β ℓ - β J) γ w (fun ℓ => x ℓ - x J) j := by
  unfold condLogitP
  rw [logit_sub_base _ J j]
  congr 1
  funext ℓ
  simp only [dotProduct_sub, sub_dotProduct]
  ring

/-- Hansen, p. 836: the interaction model `γ = γ₁ + γ₂W` is conditional logit (26.7) with the
regressors `x_j` replaced by `(x_j, W x_j)`. -/
theorem cl_interaction {q : ℕ} (x γ₁ γ₂ : Fin q → ℝ) (W : ℝ) :
    x ⬝ᵥ (γ₁ + W • γ₂) = x ⬝ᵥ γ₁ + (W • x) ⬝ᵥ γ₂ := by
  rw [dotProduct_add, dotProduct_smul, smul_dotProduct]

/-- **Hansen, (26.11)**, p. 836 (Exercise 26.8): the odds ratio
`P_j/P_ℓ = exp(W'β_j + X_j'γ)/exp(W'β_ℓ + X_ℓ'γ)`. -/
theorem eq_26_11 {ι : Type*} [Fintype ι] {p q : ℕ} (β : ι → Fin p → ℝ) (γ : Fin q → ℝ)
    (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j ℓ : ι) :
    condLogitP β γ w x j / condLogitP β γ w x ℓ =
      Real.exp (w ⬝ᵥ β j + x j ⬝ᵥ γ) / Real.exp (w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ) := by
  have hne : Nonempty ι := ⟨j⟩
  unfold condLogitP logitProb
  rw [div_div_div_cancel_right₀ (logit_den_pos _).ne']

/-- Hansen, Exercise 26.9, p. 851: without alternative-invariant regressors,
`P_j(x)/P_ℓ(x) = exp((x_j − x_ℓ)'γ)`. -/
theorem cl_odds_exp {ι : Type*} [Fintype ι] {q : ℕ} (γ : Fin q → ℝ) (x : ι → Fin q → ℝ)
    (j ℓ : ι) :
    logitProb (fun m => x m ⬝ᵥ γ) j / logitProb (fun m => x m ⬝ᵥ γ) ℓ =
      Real.exp ((x j - x ℓ) ⬝ᵥ γ) := by
  have hne : Nonempty ι := ⟨j⟩
  unfold logitProb
  rw [div_div_div_cancel_right₀ (logit_den_pos _).ne', sub_dotProduct, Real.exp_sub]

/-- **Hansen, p. 836 (IIA)**: the odds ratio `P_j/P_ℓ` is a function only of the indices of
`j` and `ℓ`; it does not depend on the inputs of the other alternatives. -/
theorem iia_other_inputs {ι : Type*} [Fintype ι] (v v' : ι → ℝ) {j ℓ : ι} (hj : v j = v' j)
    (hl : v ℓ = v' ℓ) : logitProb v j / logitProb v ℓ = logitProb v' j / logitProb v' ℓ := by
  have hne : Nonempty ι := ⟨j⟩
  unfold logitProb
  rw [div_div_div_cancel_right₀ (logit_den_pos _).ne',
    div_div_div_cancel_right₀ (logit_den_pos _).ne', hj, hl]

/-- **Hansen, p. 836 (IIA)**: the odds ratio is unaltered by the presence of an additional
alternative (`none`, with index `v₀`). -/
theorem iia_add_alternative {ι : Type*} [Fintype ι] (v : ι → ℝ) (v₀ : ℝ) (j ℓ : ι) :
    logitProb (fun o : Option ι => o.elim v₀ v) (some j) /
        logitProb (fun o : Option ι => o.elim v₀ v) (some ℓ) =
      logitProb v j / logitProb v ℓ := by
  exact iia_other_inputs _ _ rfl rfl |>.trans (by
    have hne : Nonempty ι := ⟨j⟩
    unfold logitProb
    rw [div_div_div_cancel_right₀ (logit_den_pos _).ne',
      div_div_div_cancel_right₀ (logit_den_pos _).ne']
    rfl)

/-- With equal utilities the logit probabilities are `1/J`. -/
theorem logit_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) (j : ι) :
    logitProb (fun _ => c) j = 1 / Fintype.card ι := by
  unfold logitProb
  rw [sum_const, card_univ, nsmul_eq_mul]
  have := Real.exp_pos c
  field_simp

/-- Hansen, p. 837, red bus/blue bus: with two equally attractive alternatives (car, bus) the
logit probabilities are `50%-50%`. -/
theorem red_blue_two (c : ℝ) (j : Fin 2) : logitProb (fun _ : Fin 2 => c) j = 1 / 2 := by
  rw [logit_const]; norm_num

/-- Hansen, p. 837, red bus/blue bus: splitting the bus into two equivalent alternatives, IIA
forces `33%-33%-33%`, so the car probability falls from `1/2` to `1/3`. -/
theorem red_blue_three (c : ℝ) (j : Fin 3) : logitProb (fun _ : Fin 3 => c) j = 1 / 3 := by
  rw [logit_const]; norm_num

end Hansen.MultipleChoice
