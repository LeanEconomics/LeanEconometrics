/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultipleChoice.ChoiceFromCDF

/-!
# Nested logit and Theorem 26.2 (Hansen, §26.6 and §26.13, pp. 837–840, 850)

Alternatives `a ∈ α` are partitioned into groups by `grp : α → ι` (alternative `jk` of the text
is an `a` with `grp a = j`). The nested GEV distribution function (26.13) is
`F(ε) = exp(−Σ_j I_j(ε)^{τ_j})` with `I_j(ε) = Σ_{grp a = j} exp(−ε_a/τ_j)` (`nestedCDF`).

* `eq_26_13_prod`: (26.13) is the product over groups of GEV distribution functions (26.3)
  with dissimilarity parameters `τ_j`; `nested_tau_one`: with every `τ_j = 1` it is the product of
  Type I extreme value distribution functions (conditional logit), and the product Gumbel law has
  it (`nested_tau_one_law`).
* `nested_hasDerivAt`: the partial derivative `F_{jk}` printed on p. 850 (`nestedPartial`).
* **Theorem 26.2** (`theorem_26_2`): the integral (26.27) equals `P_{k|j} P_j` with
  `P_{k|j} = exp(μ_{jk}/τ_j)/Σ_m exp(μ_{jm}/τ_j)` and
  `P_j = (Σ_m exp(μ_{jm}/τ_j))^{τ_j}/Σ_ℓ (Σ_m exp(μ_{ℓm}/τ_ℓ))^{τ_ℓ}`; `theorem_26_2_law` for any
  law with distribution function (26.13), with the instance `theorem_26_2_law_instance`.
* `nested_cond_sum`, `nested_group_sum`, `nested_prob_sum` (the probabilities sum to one),
  `nested_logLik_term` (the log-likelihood term `log P_{k|j} + log P_j`), and
  `nested_tau_one_logit` (all `τ_j = 1` gives conditional logit).
* The red bus/blue bus example under nesting: `nested_red_blue` (`P_car = 1/(1 + 2^τ)`) and
  `nested_red_blue_limit` (`→ 1/2` as `τ → 0`).
-/

namespace Hansen.MultipleChoice

open MeasureTheory Filter Topology Finset AKMM.SovereignDefault

/-- Hansen, (26.13), p. 837: the group sum `I_j(ε) = Σ_{grp a = j} exp(−ε_a/τ_j)`. -/
noncomputable def nestI {α ι : Type*} [Fintype α] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (ε : α → ℝ) (g : ι) : ℝ :=
  ∑ b ∈ univ.filter (fun b => grp b = g), Real.exp (-ε b / τ g)

/-- **Hansen, (26.13)**, p. 837: McFadden's nested logit GEV distribution function
`F(ε) = exp(−Σ_j [Σ_k exp(−ε_{jk}/τ_j)]^{τ_j})`. -/
noncomputable def nestedCDF {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) (τ : ι → ℝ) (ε : α → ℝ) : ℝ :=
  Real.exp (-∑ g, nestI grp τ ε g ^ τ g)

/-- Hansen, p. 850: the partial derivative
`F_{jk}(ε) = F(ε) [Σ_m exp(−ε_{jm}/τ_j)]^{τ_j − 1} exp(−ε_{jk}/τ_j)`. -/
noncomputable def nestedPartial {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) (τ : ι → ℝ) (ε : α → ℝ) (a : α) : ℝ :=
  nestedCDF grp τ ε * nestI grp τ ε (grp a) ^ (τ (grp a) - 1) * Real.exp (-ε a / τ (grp a))

/-- The group sum of the group containing `a` is positive. -/
theorem nestI_pos {α ι : Type*} [Fintype α] [DecidableEq ι] (grp : α → ι) (τ : ι → ℝ)
    (ε : α → ℝ) (a : α) : 0 < nestI grp τ ε (grp a) :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨a, by simp⟩

/-- The group sums are nonnegative. -/
theorem nestI_nonneg {α ι : Type*} [Fintype α] [DecidableEq ι] (grp : α → ι) (τ : ι → ℝ)
    (ε : α → ℝ) (g : ι) : 0 ≤ nestI grp τ ε g :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- **Hansen, p. 837**: (26.13) is the product of `J` GEV distribution functions (26.3), one per
group with dissimilarity parameter `τ_j`; the errors are independent across groups. -/
theorem eq_26_13_prod {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (ε : α → ℝ) :
    nestedCDF grp τ ε = ∏ g, gevCDF (τ g) (fun b : {b // grp b = g} => ε b) := by
  unfold nestedCDF gevCDF
  rw [← sum_neg_distrib, Real.exp_sum]
  refine prod_congr rfl fun g _ => ?_
  unfold nestI
  rw [sum_subtype (univ.filter fun b => grp b = g) (p := fun b => grp b = g) (by simp)]

/-- Hansen, p. 837: when `τ_j = 1` for all `j` the errors are independent Type I extreme value:
(26.13) is the product of the marginal distribution functions. -/
theorem nested_tau_one {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (ε : α → ℝ) : nestedCDF grp (fun _ => 1) ε = ∏ a, ev_gumbelCDF (ε a) := by
  unfold nestedCDF nestI ev_gumbelCDF
  simp only [Real.rpow_one, div_one]
  rw [sum_fiberwise (univ : Finset α) grp, ← sum_neg_distrib, Real.exp_sum]

/-- Hansen, p. 837: the law of i.i.d. Type I extreme value errors has the distribution function
(26.13) with all `τ_j = 1`. -/
theorem nested_tau_one_law {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) (a : α → ℝ) :
    (Measure.pi fun _ : α => ev_gumbel) (Set.Iic a) =
      ENNReal.ofReal (nestedCDF grp (fun _ => 1) a) := by
  rw [nested_tau_one, ← gev_tau_one, gev_tau_one_law]

/-- Updating `ε_a` does not move the group sums of the other groups. -/
theorem nestI_update_ne {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (grp : α → ι) (τ : ι → ℝ) (ε : α → ℝ) {a : α} {g : ι} (hg : grp a ≠ g) (t : ℝ) :
    nestI grp τ (Function.update ε a t) g = nestI grp τ ε g := by
  unfold nestI
  refine sum_congr rfl fun b hb => ?_
  have hb' : b ≠ a := fun h => hg (h ▸ (mem_filter.1 hb).2)
  rw [Function.update_of_ne hb']

/-- The group sum of the group of `a` along `ε_a = t`. -/
theorem nestI_update_self {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (grp : α → ι) (τ : ι → ℝ) (ε : α → ℝ) (a : α) (t : ℝ) :
    nestI grp τ (Function.update ε a t) (grp a) = Real.exp (-t / τ (grp a)) +
      ∑ b ∈ (univ.filter fun b => grp b = grp a).erase a, Real.exp (-ε b / τ (grp a)) := by
  unfold nestI
  rw [← add_sum_erase _ _ (by simp : a ∈ univ.filter fun b => grp b = grp a),
    Function.update_self]
  congr 1
  exact sum_congr rfl fun b hb => by rw [Function.update_of_ne (ne_of_mem_erase hb)]

/-- **Hansen, p. 850**: `F_{jk} = ∂F/∂ε_{jk}`: (26.13) has partial derivative
`nestedPartial` in its argument `a` (all `τ_j > 0`). -/
theorem nested_hasDerivAt {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] (grp : α → ι) {τ : ι → ℝ} (hτ : ∀ g, 0 < τ g) (ε : α → ℝ) (a : α) :
    HasDerivAt (fun t => nestedCDF grp τ (Function.update ε a t)) (nestedPartial grp τ ε a)
      (ε a) := by
  set j := grp a
  set C := ∑ b ∈ (univ.filter fun b => grp b = j).erase a, Real.exp (-ε b / τ j)
  set D := ∑ g ∈ univ.erase j, nestI grp τ ε g ^ τ g
  have hsplit : ∀ t, ∑ g, nestI grp τ (Function.update ε a t) g ^ τ g =
      (Real.exp (-t / τ j) + C) ^ τ j + D := by
    intro t
    rw [← add_sum_erase _ _ (mem_univ j), nestI_update_self]
    congr 1
    exact sum_congr rfl fun g hg => by rw [nestI_update_ne grp τ ε (ne_of_mem_erase hg).symm]
  have hfun : (fun t => nestedCDF grp τ (Function.update ε a t)) =
      fun t => Real.exp (-((Real.exp (-t / τ j) + C) ^ τ j + D)) := by
    funext t; unfold nestedCDF; rw [hsplit]
  have hIε : Real.exp (-ε a / τ j) + C = nestI grp τ ε j := by
    rw [← nestI_update_self, Function.update_eq_self]
  have hpos : 0 < Real.exp (-ε a / τ j) + C := hIε ▸ nestI_pos grp τ ε a
  have h1 : HasDerivAt (fun t => Real.exp (-t / τ j) + C)
      (Real.exp (-ε a / τ j) * (-1 / τ j)) (ε a) := by
    have : HasDerivAt (fun t : ℝ => -t / τ j) (-1 / τ j) (ε a) := by
      simpa using ((hasDerivAt_id (ε a)).neg).div_const (τ j)
    exact this.exp.add_const C
  have h2 := (((h1.rpow_const (p := τ j) (Or.inl hpos.ne')).add_const D).neg).exp
  rw [hfun]
  refine h2.congr_deriv ?_
  have hF : nestedCDF grp τ ε = Real.exp (-((Real.exp (-ε a / τ j) + C) ^ τ j + D)) := by
    have := congrFun hfun (ε a)
    simp only [Function.update_eq_self] at this
    exact this
  change _ = nestedCDF grp τ ε * nestI grp τ ε j ^ (τ j - 1) * Real.exp (-ε a / τ j)
  rw [hF, ← hIε]
  simp only [Pi.neg_apply]
  have := (hτ j).ne'
  field_simp

/-- The nested distribution function is continuous when all `τ_j > 0`. -/
theorem nestedCDF_continuous {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) {τ : ι → ℝ} (hτ : ∀ g, 0 < τ g) :
    Continuous fun ε : α → ℝ => nestedCDF grp τ ε := by
  unfold nestedCDF
  refine Real.continuous_exp.comp (continuous_finsetSum _ fun g _ => ?_).neg
  refine Continuous.rpow_const ?_ fun _ => Or.inr (hτ g).le
  unfold nestI
  fun_prop

/-- The partial derivative `F_{jk}` is continuous when all `τ_j > 0`. -/
theorem nested_partial_continuous {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) {τ : ι → ℝ} (hτ : ∀ g, 0 < τ g) (a : α) :
    Continuous fun ε : α → ℝ => nestedPartial grp τ ε a := by
  unfold nestedPartial
  refine ((nestedCDF_continuous grp hτ).mul ?_).mul (by fun_prop)
  refine Continuous.rpow_const ?_ fun ε => Or.inl (nestI_pos grp τ ε a).ne'
  unfold nestI
  fun_prop

/-- Hansen, Theorem 26.2, p. 839: the group sum `I_j = Σ_m exp(μ_{jm}/τ_j)`. -/
noncomputable def nestIt {α ι : Type*} [Fintype α] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ : α → ℝ) (g : ι) : ℝ :=
  ∑ b ∈ univ.filter (fun b => grp b = g), Real.exp (μ b / τ g)

/-- **Theorem 26.2** (Hansen, p. 839): the within-group probability
`P_{k|j} = exp(μ_{jk}/τ_j)/Σ_m exp(μ_{jm}/τ_j)`. -/
noncomputable def nestCond {α ι : Type*} [Fintype α] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ : α → ℝ) (a : α) : ℝ :=
  Real.exp (μ a / τ (grp a)) / nestIt grp τ μ (grp a)

/-- **Theorem 26.2** (Hansen, p. 839): the group probability
`P_j = I_j^{τ_j}/Σ_ℓ I_ℓ^{τ_ℓ}`. -/
noncomputable def nestGroup {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) (τ : ι → ℝ) (μ : α → ℝ) (g : ι) : ℝ :=
  nestIt grp τ μ g ^ τ g / ∑ ℓ, nestIt grp τ μ ℓ ^ τ ℓ

/-- The tilde group sum of a nonempty group is positive. -/
theorem nestIt_pos {α ι : Type*} [Fintype α] [DecidableEq ι] (grp : α → ι) (τ : ι → ℝ)
    (μ : α → ℝ) (a : α) : 0 < nestIt grp τ μ (grp a) :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨a, by simp⟩

/-- The denominator `Σ_ℓ I_ℓ^{τ_ℓ}` is positive. -/
theorem nest_den_pos {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ : α → ℝ) (a : α) : 0 < ∑ ℓ, nestIt grp τ μ ℓ ^ τ ℓ := by
  rw [← add_sum_erase _ _ (mem_univ (grp a))]
  exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (nestIt_pos grp τ μ a) _)
    (sum_nonneg fun g _ => Real.rpow_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) _)

/-- **Theorem 26.2** (Hansen, p. 839; proof p. 850): with `U_{jk}* = μ_{jk} + ε_{jk}` and errors
with distribution function (26.13) (all `τ_j > 0`), the integral (26.27) giving `P[Y = jk]`
equals `P_{k|j} P_j`. -/
theorem theorem_26_2 {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    {τ : ι → ℝ} (hτ : ∀ g, 0 < τ g) (μ : α → ℝ) (a : α) :
    ∫ v, nestedPartial grp τ (fun b => v + (μ a - μ b)) a =
      nestCond grp τ μ a * nestGroup grp τ μ (grp a) := by
  set j := grp a
  set I := ∑ ℓ, nestIt grp τ μ ℓ ^ τ ℓ with hIdef
  have hI : 0 < I := nest_den_pos grp τ μ a
  have hIj : 0 < nestIt grp τ μ j := nestIt_pos grp τ μ a
  have hgs : ∀ v g, nestI grp τ (fun b => v + (μ a - μ b)) g =
      Real.exp (-(v + μ a) / τ g) * nestIt grp τ μ g := by
    intro v g
    unfold nestI nestIt
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  have hgp : ∀ v g, nestI grp τ (fun b => v + (μ a - μ b)) g ^ τ g =
      Real.exp (-(v + μ a)) * nestIt grp τ μ g ^ τ g := by
    intro v g
    have hn : (0 : ℝ) ≤ nestIt grp τ μ g := by
      unfold nestIt; exact sum_nonneg fun _ _ => (Real.exp_pos _).le
    rw [hgs, Real.mul_rpow (Real.exp_pos _).le hn, ← Real.exp_mul]
    congr 2
    field_simp [(hτ g).ne']
  set c := Real.exp (-μ a) * I with hc
  have hcpos : 0 < c := mul_pos (Real.exp_pos _) hI
  have hpt : ∀ v, nestedPartial grp τ (fun b => v + (μ a - μ b)) a =
      nestIt grp τ μ j ^ (τ j - 1) * Real.exp (-μ a * (τ j - 1) / τ j) *
        (Real.exp (-v) * Real.exp (-(c * Real.exp (-v)))) := by
    intro v
    unfold nestedPartial nestedCDF
    simp only [hgp]
    rw [hgs, Real.mul_rpow (Real.exp_pos _).le hIj.le, ← Real.exp_mul, ← mul_sum,
      sub_self, add_zero]
    have e1 : Real.exp (-(v + μ a) / τ j * (τ j - 1)) * Real.exp (-v / τ j) =
        Real.exp (-μ a * (τ j - 1) / τ j) * Real.exp (-v) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [(hτ j).ne']; ring
    have e2 : Real.exp (-(v + μ a)) * I = c * Real.exp (-v) := by
      rw [hc, neg_add, Real.exp_add]; ring
    rw [e2]
    calc Real.exp (-(c * Real.exp (-v))) * (Real.exp (-(v + μ a) / τ j * (τ j - 1)) *
          nestIt grp τ μ j ^ (τ j - 1)) * Real.exp (-v / τ j)
        = nestIt grp τ μ j ^ (τ j - 1) * (Real.exp (-(v + μ a) / τ j * (τ j - 1)) *
          Real.exp (-v / τ j)) * Real.exp (-(c * Real.exp (-v))) := by ring
      _ = _ := by rw [e1]; ring
  simp only [hpt]
  rw [integral_const_mul, ev_integral hcpos]
  unfold nestCond nestGroup
  rw [← hIdef, hc, Real.rpow_sub_one hIj.ne']
  have e3 : Real.exp (-μ a * (τ j - 1) / τ j) = Real.exp (μ a / τ j) * Real.exp (-μ a) := by
    rw [← Real.exp_add]; congr 1; field_simp [(hτ j).ne']; ring
  rw [e3]
  field_simp
  exact (mul_div_cancel_left₀ _ hIj.ne').symm

/-- **Theorem 26.2** (Hansen, p. 839) for a random vector: if the errors have the nested GEV
distribution function (26.13) (all `τ_j > 0`), then `P[Y = jk] = P_{k|j} P_j`. -/
theorem theorem_26_2_law {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    {τ : ι → ℝ} (hτ : ∀ g, 0 < τ g) (ν : Measure (α → ℝ)) [IsProbabilityMeasure ν]
    (hν : ∀ e, ν (Set.Iic e) = ENNReal.ofReal (nestedCDF grp τ e)) (μ : α → ℝ) (a : α) :
    ν.real (choiceSet μ a) = nestCond grp τ μ a * nestGroup grp τ μ (grp a) := by
  classical
  have hF : ∀ e, ν.real (Set.Iic e) = nestedCDF grp τ e := fun e => by
    rw [measureReal_def, hν, ENNReal.toReal_ofReal (by unfold nestedCDF; exact (Real.exp_pos _).le)]
  have hset : choiceSet μ a = {ε | ∀ b, ε b ≤ ε a + (μ a - μ b)} := by
    ext ε
    simp only [choiceSet, Set.mem_ofPred_eq]
    exact forall_congr' fun b => by constructor <;> intro h <;> linarith
  rw [hset, cfc_choice_prob ν (nestedCDF grp τ) (fun e => nestedPartial grp τ e a) a hF
    (fun e => nested_hasDerivAt grp hτ e a) (nested_partial_continuous grp hτ a) _ (sub_self _)]
  exact theorem_26_2 grp hτ μ a

/-- Hansen, p. 837: the hypotheses of `theorem_26_2_law` hold with all `τ_j = 1` for the product
of independent Type I extreme value laws. -/
theorem theorem_26_2_law_instance {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) :
    IsProbabilityMeasure (Measure.pi fun _ : α => ev_gumbel) ∧
      ∀ e, (Measure.pi fun _ : α => ev_gumbel) (Set.Iic e) =
        ENNReal.ofReal (nestedCDF grp (fun _ => 1) e) := by
  have hP : IsProbabilityMeasure ev_gumbel := gp_isProbabilityMeasure
  exact ⟨inferInstance, nested_tau_one_law grp⟩

/-- Hansen, p. 839: the within-group probabilities `P_{k|j}` sum to one over the group. -/
theorem nested_cond_sum {α ι : Type*} [Fintype α] [DecidableEq ι] (grp : α → ι) (τ : ι → ℝ)
    (μ : α → ℝ) (a : α) :
    ∑ b ∈ univ.filter (fun b => grp b = grp a), nestCond grp τ μ b = 1 := by
  unfold nestCond
  have h : ∀ b ∈ univ.filter (fun b => grp b = grp a),
      Real.exp (μ b / τ (grp b)) / nestIt grp τ μ (grp b) =
        Real.exp (μ b / τ (grp a)) / nestIt grp τ μ (grp a) := by
    intro b hb; rw [(mem_filter.1 hb).2]
  rw [sum_congr rfl h, ← sum_div]
  exact div_self (nestIt_pos grp τ μ a).ne'

/-- Hansen, p. 839: the group probabilities `P_j` sum to one. -/
theorem nested_group_sum {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ : α → ℝ) [Nonempty α] : ∑ g, nestGroup grp τ μ g = 1 := by
  obtain ⟨a⟩ := ‹Nonempty α›
  unfold nestGroup
  rw [← sum_div]
  exact div_self (nest_den_pos grp τ μ a).ne'

/-- Hansen, Theorem 26.2, p. 839: the nested logit response probabilities `P_{k|j}P_j` sum to
one over all alternatives. -/
theorem nested_prob_sum {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    {τ : ι → ℝ} (hτ : ∀ g, 0 < τ g) (μ : α → ℝ) [Nonempty α] :
    ∑ a, nestCond grp τ μ a * nestGroup grp τ μ (grp a) = 1 := by
  rw [← sum_fiberwise univ grp]
  rw [← nested_group_sum grp τ μ]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : ∃ a, grp a = g
  · obtain ⟨a, rfl⟩ := hg
    have h : ∀ b ∈ univ.filter (fun b => grp b = grp a),
        nestCond grp τ μ b * nestGroup grp τ μ (grp b) =
          nestCond grp τ μ b * nestGroup grp τ μ (grp a) := by
      intro b hb; rw [(mem_filter.1 hb).2]
    rw [sum_congr rfl h, ← sum_mul, nested_cond_sum, one_mul]
  · push Not at hg
    have he : univ.filter (fun b => grp b = g) = ∅ := by
      ext b; simp [hg b]
    have hz : nestIt grp τ μ g = 0 := by unfold nestIt; rw [he, sum_empty]
    rw [he, sum_empty]
    unfold nestGroup
    rw [hz, Real.zero_rpow (hτ g).ne', zero_div]

/-- Hansen, p. 839: the nested logit log-likelihood term
`log P_{jk} = log P_{k|j} + log P_j`. -/
theorem nested_logLik_term {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ : α → ℝ) (a : α) :
    Real.log (nestCond grp τ μ a * nestGroup grp τ μ (grp a)) =
      Real.log (nestCond grp τ μ a) + Real.log (nestGroup grp τ μ (grp a)) := by
  refine Real.log_mul (div_pos (Real.exp_pos _) (nestIt_pos grp τ μ a)).ne' ?_
  exact (div_pos (Real.rpow_pos_of_pos (nestIt_pos grp τ μ a) _) (nest_den_pos grp τ μ a)).ne'

/-- Hansen, p. 837: when `τ_j = 1` for all groups the nested logit is the conditional logit
`exp(μ_{jk})/Σ_{ℓm} exp(μ_{ℓm})`. -/
theorem nested_tau_one_logit {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) (μ : α → ℝ) (a : α) :
    nestCond grp (fun _ => 1) μ a * nestGroup grp (fun _ => 1) μ (grp a) = logitProb μ a := by
  unfold nestCond nestGroup logitProb nestIt
  simp only [div_one, Real.rpow_one]
  rw [sum_fiberwise univ grp]
  have := (nestIt_pos grp (fun _ => 1) μ a).ne'
  unfold nestIt at this
  simp only [div_one] at this
  field_simp

/-- Hansen, §26.5–26.6, pp. 837–839: red bus/blue bus under nesting. With equal utilities, the
car alone in its group and the two buses in a group with dissimilarity `τ`, the car
probability is `1/(1 + 2^τ)`. -/
theorem nested_red_blue (τ : ℝ) :
    nestGroup (fun a : Fin 3 => if a = 0 then (0 : Fin 2) else 1)
      (fun g => if g = 0 then 1 else τ) (fun _ => 0) 0 = 1 / (1 + 2 ^ τ) := by
  unfold nestGroup nestIt
  simp only [Fin.sum_univ_two, zero_div, Real.exp_zero]
  have h0 : (univ.filter fun b : Fin 3 => (if b = 0 then (0 : Fin 2) else 1) = 0) = {0} := by
    decide
  have h1 : (univ.filter fun b : Fin 3 => (if b = 0 then (0 : Fin 2) else 1) = 1) = {1, 2} := by
    decide
  rw [h0, h1]
  norm_num

/-- Hansen, p. 837: with the nesting, the car probability tends to `1/2` as the buses become
perfect substitutes (`τ → 0`), resolving the red bus/blue bus puzzle. -/
theorem nested_red_blue_limit :
    Tendsto (fun τ : ℝ => 1 / (1 + (2 : ℝ) ^ τ)) (𝓝 0) (𝓝 (1 / 2)) := by
  have h : Continuous fun τ : ℝ => 1 / (1 + (2 : ℝ) ^ τ) := by
    refine Continuous.div continuous_const (continuous_const.add ?_) fun τ => ?_
    · exact (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0))
    · positivity
  have := h.tendsto 0
  simpa [one_add_one_eq_two] using this

end Hansen.MultipleChoice
