/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultipleChoice.Logit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Model averaging (Hansen, §§28.26–28.30)

Hansen, *Econometrics* (2022), §28.26, pp. 904–906 (Definition 28.4, (28.29)), §28.27,
pp. 906–908 (smoothed BIC and AIC weights), §28.28, pp. 909–911 (Mallows model averaging,
(28.30)), §28.29, pp. 911–912 (jackknife model averaging, (28.31)) and §28.30, p. 912
(Granger–Ramanathan).

Proved:
* **Definition 28.4** (corrected: `wᵢ ≥ 0`): the probability simplex `probSimplex M`, compact
  and containing the vertices (`avg_simplex_compact`, `avg_vertex_mem`); the printed set
  (`wᵢ ≥ 1`) is empty for `M ≥ 2` (`avg_printed_simplex_empty`);
* (28.29): the averaging estimator, equal to the `m`-th estimator at the `m`-th vertex
  (selection) (`avgEst`, `avg_vertex`), and equal weights (`avg_equal_weights_mem`);
* §28.27: the BIC/AIC weights are the logit (softmax) of `−IC/2` (Hansen Ch 26 `logitProb`):
  positive and on the simplex (`avg_icWeight_mem`), unchanged when computed from the
  differences `ΔIC = IC − IC*` (`avg_icWeight_shift`), ordered as the criteria
  (`avg_icWeight_anti`), and `ΔIC_m ≥ 10 ⇒ w_m ≤ e⁻⁵ < 0.01` (`avg_icWeight_small`);
* §28.28: the residual of the averaged fit is the average of the residuals, and the Mallows
  averaging criterion is the quadratic `C(w) = w'Ê'Êw + 2σ̃²K'w` (`avg_resid`, `avg_mma_quad`);
  a minimiser exists on the simplex (`avg_mma_exists`); for two nested models
  `ê₁'ê₂ = ê₂'ê₂` (`avg_nested_cross`), `C(w) = w²(ê₁'ê₁ − ê₂'ê₂) + ê₂'ê₂ − 2σ̃²(K₂ − K₁)w +
  2σ̃²K₂` (`avg_mma_two`, printed constant `2σ̃²` refuted: `avg_mma_two_printed_false`) and
  its minimiser on `[0, 1]` is the Stein-type weight `(σ̃²(K₂ − K₁)/(ê₁'ê₁ − ê₂'ê₂))₁`
  (`avg_mma_two_min`);
* §28.29 / Exercise 28.11: the leave-one-out errors of the averaged fit average, and
  `CV(w) = w'Ẽ'Ẽw = Σᵢ(Yᵢ − Σₘ wₘỸₘᵢ)²` (`avg_jma`);
* §28.30: Granger–Ramanathan weights (least squares on the simplex) exist (`avg_gr_exists`).
-/

namespace Hansen.ModelSelection

open Matrix Hansen.MultipleChoice

/-- **Definition 28.4** (Hansen, p. 905, corrected): the probability simplex in `ℝ^M`,
`{w : Σₘ wₘ = 1, wₘ ≥ 0}`. -/
def probSimplex (M : ℕ) : Set (Fin M → ℝ) := {w | (∀ m, 0 ≤ w m) ∧ ∑ m, w m = 1}

/-- Hansen, p. 905: Definition 28.4 as printed (`wᵢ ≥ 1`) defines the empty set for `M ≥ 2`
(the weights would sum to at least `M > 1`). -/
theorem avg_printed_simplex_empty {M : ℕ} (hM : 2 ≤ M) :
    {w : Fin M → ℝ | ∑ m, w m = 1 ∧ ∀ i, 1 ≤ w i} = ∅ := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall,
    not_le]
  intro hs
  by_contra hc
  push Not at hc
  have : (M : ℝ) ≤ ∑ m, w m := by
    calc (M : ℝ) = ∑ _m : Fin M, (1 : ℝ) := by simp
      _ ≤ ∑ m, w m := Finset.sum_le_sum fun m _ => hc m
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

/-- Hansen, p. 905: the vertices (model selection) lie in the simplex. -/
theorem avg_vertex_mem {M : ℕ} (m : Fin M) : (Pi.single m 1 : Fin M → ℝ) ∈ probSimplex M := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases h : j = m
  · subst h; simp
  · simp [h]

/-- Hansen, p. 906: equal weights `1/M` lie in the simplex. -/
theorem avg_equal_weights_mem {M : ℕ} (hM : 0 < M) :
    (fun _ => (1 / M : ℝ)) ∈ probSimplex M := by
  refine ⟨fun _ => by positivity, ?_⟩
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp [Finset.sum_const, Finset.card_univ]; field_simp

/-- The simplex is compact (so criterion minimisers exist). -/
theorem avg_simplex_compact (M : ℕ) : IsCompact (probSimplex M) := by
  have hsub : probSimplex M ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := by
    intro w hw m _
    refine ⟨hw.1 m, ?_⟩
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ m)
  have hclosed : IsClosed (probSimplex M) := by
    have : probSimplex M = (⋂ m, {w : Fin M → ℝ | 0 ≤ w m}) ∩ {w | ∑ m, w m = 1} := by
      ext w; simp [probSimplex]
    rw [this]
    exact (isClosed_iInter fun m => isClosed_le continuous_const (continuous_apply m)).inter
      (isClosed_eq (continuous_finsetSum _ fun m _ => continuous_apply m) continuous_const)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Hansen, (28.29), p. 905: the averaging estimator `θ̂(w) = Σₘ wₘθ̂ₘ`. -/
def avgEst {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (w : Fin M → ℝ)
    (θh : Fin M → E) : E := ∑ m, w m • θh m

/-- Hansen, p. 905: selection estimators are the vertices: `θ̂(eₘ) = θ̂ₘ`. -/
theorem avg_vertex {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (θh : Fin M → E)
    (m : Fin M) : avgEst (Pi.single m 1) θh = θh m := by
  classical
  unfold avgEst
  rw [Finset.sum_eq_single m (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ m) h)]
  simp

/-- Hansen, §28.27, pp. 907–908: the smoothed BIC (or AIC) weights
`wₘ = exp(−ICₘ/2)/Σⱼ exp(−ICⱼ/2)`: the logit probabilities of `−IC/2` (Hansen Ch 26). -/
noncomputable def icWeight {M : ℕ} (IC : Fin M → ℝ) (m : Fin M) : ℝ :=
  logitProb (fun j => -(IC j / 2)) m

/-- Hansen, p. 907: the BIC/AIC weights are positive and lie in the simplex. -/
theorem avg_icWeight_mem {M : ℕ} [NeZero M] (IC : Fin M → ℝ) :
    (∀ m, 0 < icWeight IC m) ∧ icWeight IC ∈ probSimplex M :=
  ⟨fun m => logit_pos _ m, fun m => (logit_pos _ m).le, logit_sum _⟩

/-- Hansen, p. 907: the weights are "algebraically identical whether computed on `BICₘ` or
`ΔBICₘ = BICₘ − BIC*`": any common shift leaves them unchanged. -/
theorem avg_icWeight_shift {M : ℕ} (IC : Fin M → ℝ) (c : ℝ) (m : Fin M) :
    icWeight (fun j => IC j - c) m = icWeight IC m := by
  unfold icWeight logitProb
  have e : ∀ j, Real.exp (-((IC j - c) / 2)) = Real.exp (c / 2) * Real.exp (-(IC j / 2)) := by
    intro j; rw [← Real.exp_add]; ring_nf
  simp_rw [e, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Hansen, p. 907: "the model which is selected by BIC receives the greatest weight": the
weights are ordered inversely to the criteria. -/
theorem avg_icWeight_anti {M : ℕ} (IC : Fin M → ℝ) {m j : Fin M} (h : IC m ≤ IC j) :
    icWeight IC j ≤ icWeight IC m := by
  unfold icWeight logitProb
  have hd : 0 < ∑ ℓ, Real.exp (-(IC ℓ / 2)) :=
    Finset.sum_pos (fun ℓ _ => Real.exp_pos _) ⟨m, Finset.mem_univ m⟩
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hd.le

/-- `e⁵ > 100`. -/
theorem avg_exp_five_gt : (100 : ℝ) < Real.exp 5 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h27 : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  have : (100 : ℝ) < 2.7 ^ 5 := by norm_num
  linarith

/-- Hansen, p. 907: "if `ΔBICₘ ≥ 10` then `wₘ ≤ 0.01`": with `IC* = IC_{m*}` (the minimum, or
indeed any model's criterion), `IC_m − IC* ≥ 10` gives `wₘ ≤ e⁻⁵ < 0.01` (the same for the AIC
weights, p. 908). -/
theorem avg_icWeight_small {M : ℕ} (IC : Fin M → ℝ) {m mstar : Fin M}
    (h10 : 10 ≤ IC m - IC mstar) :
    icWeight IC m ≤ Real.exp (-5) ∧ Real.exp (-5) < 0.01 := by
  constructor
  · rw [← avg_icWeight_shift IC (IC mstar)]
    unfold icWeight logitProb
    have hden : 1 ≤ ∑ ℓ, Real.exp (-((IC ℓ - IC mstar) / 2)) := by
      calc (1 : ℝ) = Real.exp (-((IC mstar - IC mstar) / 2)) := by simp
        _ ≤ ∑ ℓ, Real.exp (-((IC ℓ - IC mstar) / 2)) :=
          Finset.single_le_sum (f := fun ℓ => Real.exp (-((IC ℓ - IC mstar) / 2)))
            (fun ℓ _ => (Real.exp_pos _).le) (Finset.mem_univ mstar)
    calc Real.exp (-((IC m - IC mstar) / 2)) / ∑ ℓ, Real.exp (-((IC ℓ - IC mstar) / 2))
        ≤ Real.exp (-((IC m - IC mstar) / 2)) := div_le_self (Real.exp_pos _).le hden
      _ ≤ Real.exp (-5) := Real.exp_le_exp.2 (by linarith)
  · rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 5) (by norm_num)]
    have := avg_exp_five_gt
    norm_num; linarith

variable {n : Type*} [Fintype n]

omit [Fintype n] in
/-- Hansen, p. 909: with `Σwₘ = 1` the residual of the averaged fit is the average of the
residuals, `Y − Σwₘm̂ₘ = Σwₘ(Y − m̂ₘ)`. -/
theorem avg_resid {M : ℕ} (w : Fin M → ℝ) (hw : ∑ m, w m = 1) (Y : n → ℝ)
    (fit : Fin M → n → ℝ) : Y - ∑ m, w m • fit m = ∑ m, w m • (Y - fit m) := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]

/-- Hansen, p. 909: `‖Σₘwₘêₘ‖² = w'Ê'Êw` (`Ê'Ê` the Gram matrix of the residual vectors). -/
theorem avg_gram {M : ℕ} (w : Fin M → ℝ) (e : Fin M → n → ℝ) :
    (∑ m, w m • e m) ⬝ᵥ (∑ m, w m • e m) =
      w ⬝ᵥ (Matrix.of (fun j k => e j ⬝ᵥ e k) *ᵥ w) := by
  set E : Matrix n (Fin M) ℝ := Matrix.of fun i m => e m i
  have hE : (∑ m, w m • e m) = E *ᵥ w := by
    ext i; simp [E, mulVec, dotProduct, mul_comm, Finset.sum_apply]
  have hG : Eᵀ * E = Matrix.of (fun j k => e j ⬝ᵥ e k) := by
    ext j k; simp [E, Matrix.mul_apply, dotProduct]
  rw [hE, ← hG, ← mulVec_mulVec, dotProduct_mulVec w Eᵀ, vecMul_transpose]

/-- Hansen, p. 909: the Mallows averaging criterion is the quadratic
`C(w) = ê(w)'ê(w) + 2σ̃²Σwₘkₘ = w'Ê'Êw + 2σ̃²K'w`. -/
theorem avg_mma_quad {M : ℕ} (w : Fin M → ℝ) (e : Fin M → n → ℝ) (s2 : ℝ) (Kv : Fin M → ℝ) :
    (∑ m, w m • e m) ⬝ᵥ (∑ m, w m • e m) + 2 * s2 * ∑ m, w m * Kv m =
      w ⬝ᵥ (Matrix.of (fun j k => e j ⬝ᵥ e k) *ᵥ w) + 2 * s2 * (Kv ⬝ᵥ w) := by
  rw [avg_gram]; congr 2; simp [dotProduct, mul_comm]

/-- Hansen, (28.30), p. 909: a Mallows-selected weight vector exists (a continuous criterion on
the compact simplex). -/
theorem avg_mma_exists {M : ℕ} [NeZero M] (e : Fin M → n → ℝ) (s2 : ℝ) (Kv : Fin M → ℝ) :
    ∃ w ∈ probSimplex M, ∀ v ∈ probSimplex M,
      (∑ m, w m • e m) ⬝ᵥ (∑ m, w m • e m) + 2 * s2 * ∑ m, w m * Kv m ≤
        (∑ m, v m • e m) ⬝ᵥ (∑ m, v m • e m) + 2 * s2 * ∑ m, v m * Kv m := by
  have hne : (probSimplex M).Nonempty := ⟨_, avg_vertex_mem 0⟩
  have hcont : Continuous fun w : Fin M → ℝ =>
      (∑ m, w m • e m) ⬝ᵥ (∑ m, w m • e m) + 2 * s2 * ∑ m, w m * Kv m := by
    fun_prop
  obtain ⟨w, hw, hmin⟩ := (avg_simplex_compact M).exists_isMinOn hne hcont.continuousOn
  exact ⟨w, hw, fun v hv => hmin hv⟩

/-- Hansen, p. 910: for nested least-squares models with symmetric idempotent annihilators
`M₁`, `M₂` and `M₂M₁ = M₂` (the column space of the small model inside that of the large one),
`ê₁'ê₂ = ê₂'ê₂`. -/
theorem avg_nested_cross {M₁ M₂ : Matrix n n ℝ} (h2s : M₂ᵀ = M₂) (h2i : M₂ * M₂ = M₂)
    (h21 : M₂ * M₁ = M₂) (Y : n → ℝ) :
    (M₁ *ᵥ Y) ⬝ᵥ (M₂ *ᵥ Y) = (M₂ *ᵥ Y) ⬝ᵥ (M₂ *ᵥ Y) := by
  have h1 : M₁ᵀ * M₂ = M₂ := by
    have := congrArg transpose h21
    rwa [transpose_mul, h2s] at this
  have key : ∀ A : Matrix n n ℝ, (A *ᵥ Y) ⬝ᵥ (M₂ *ᵥ Y) = Y ⬝ᵥ ((Aᵀ * M₂) *ᵥ Y) := by
    intro A; rw [← mulVec_mulVec, dotProduct_mulVec Y Aᵀ, vecMul_transpose]
  rw [key, key, h1, h2s, h2i]

/-- Hansen, p. 910 (corrected): for two nested models (`a₁ = ê₁'ê₁`, `a₂ = ê₂'ê₂ = ê₁'ê₂`) the
Mallows criterion of `(w, 1 − w)` is
`w²(a₁ − a₂) + a₂ − 2σ̃²(K₂ − K₁)w + 2σ̃²K₂`. -/
theorem avg_mma_two (a₁ a₂ s2 K₁ K₂ w : ℝ) :
    w ^ 2 * a₁ + 2 * w * (1 - w) * a₂ + (1 - w) ^ 2 * a₂ + 2 * s2 * (w * K₁ + (1 - w) * K₂) =
      w ^ 2 * (a₁ - a₂) + a₂ - 2 * s2 * (K₂ - K₁) * w + 2 * s2 * K₂ := by ring

/-- Hansen, p. 910: the printed final expression ends in `+ 2σ̃²` instead of `+ 2σ̃²K₂`; it is
false, e.g. at `w = 0` with `a₂ = 0`, `σ̃² = 1`, `K₂ = 2`: the criterion is `4`, the printed
value `2`. -/
theorem avg_mma_two_printed_false :
    ¬ ∀ a₁ a₂ s2 K₁ K₂ w : ℝ,
      w ^ 2 * a₁ + 2 * w * (1 - w) * a₂ + (1 - w) ^ 2 * a₂ + 2 * s2 * (w * K₁ + (1 - w) * K₂) =
        w ^ 2 * (a₁ - a₂) + a₂ - 2 * s2 * (K₂ - K₁) * w + 2 * s2 := by
  intro h
  have := h 0 0 1 1 2 0
  norm_num at this

/-- Hansen, p. 911: with `a₁ > a₂` the minimiser of the two-model Mallows criterion over
`w ∈ [0, 1]` is `ŵ = min(σ̃²(K₂ − K₁)/(a₁ − a₂), 1)` — the Stein-rule weight with shrinkage
constant `K₂ − K₁` (`(q − 2)` in (28.27)); for `K₁ ≤ K₂`, `σ̃² ≥ 0`. -/
theorem avg_mma_two_min {a₁ a₂ s2 K₁ K₂ : ℝ} (ha : a₂ < a₁) (hs : 0 ≤ s2) (hK : K₁ ≤ K₂)
    {w : ℝ} (hw1 : w ≤ 1) :
    let wh := min (s2 * (K₂ - K₁) / (a₁ - a₂)) 1
    0 ≤ wh ∧ wh ≤ 1 ∧
    wh ^ 2 * (a₁ - a₂) + a₂ - 2 * s2 * (K₂ - K₁) * wh + 2 * s2 * K₂ ≤
      w ^ 2 * (a₁ - a₂) + a₂ - 2 * s2 * (K₂ - K₁) * w + 2 * s2 * K₂ := by
  intro wh
  have hA : 0 < a₁ - a₂ := by linarith
  set r := s2 * (K₂ - K₁) / (a₁ - a₂) with hr
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg hs (by linarith)) hA.le
  have hrA : r * (a₁ - a₂) = s2 * (K₂ - K₁) := by rw [hr]; field_simp
  refine ⟨le_min hr0 zero_le_one, min_le_right _ _, ?_⟩
  -- C(w) = A(w − r)² + const
  have key : ∀ x, x ^ 2 * (a₁ - a₂) + a₂ - 2 * s2 * (K₂ - K₁) * x + 2 * s2 * K₂ =
      (a₁ - a₂) * (x - r) ^ 2 + (a₂ + 2 * s2 * K₂ - (a₁ - a₂) * r ^ 2) := by
    intro x; linear_combination 2 * x * hrA
  rw [key, key]
  rcases le_total r 1 with h | h
  · have : wh = r := min_eq_left h
    rw [this, sub_self]; nlinarith [sq_nonneg (w - r)]
  · have : wh = 1 := min_eq_right h
    rw [this]
    have : (1 - r) ^ 2 ≤ (w - r) ^ 2 := by nlinarith
    nlinarith

/-- Hansen, §28.29, p. 911, and **Exercise 28.11** (p. 921): with `Σwₘ = 1`, the leave-one-out
errors of the averaged fit are `ẽ(w) = Σwₘẽₘ = Ẽw`, and the JMA criterion is
`CV(w) = w'Ẽ'Ẽw = Σᵢ(Yᵢ − Σₘ wₘỸₘᵢ)²`. -/
theorem avg_jma {M : ℕ} (w : Fin M → ℝ) (hw : ∑ m, w m = 1) (Y : n → ℝ)
    (Yt : Fin M → n → ℝ) :
    Y - ∑ m, w m • Yt m = ∑ m, w m • (Y - Yt m) ∧
      (Y - ∑ m, w m • Yt m) ⬝ᵥ (Y - ∑ m, w m • Yt m) =
        w ⬝ᵥ (Matrix.of (fun j k => (Y - Yt j) ⬝ᵥ (Y - Yt k)) *ᵥ w) ∧
      (Y - ∑ m, w m • Yt m) ⬝ᵥ (Y - ∑ m, w m • Yt m) = ∑ i, (Y i - ∑ m, w m * Yt m i) ^ 2 := by
  have h1 := avg_resid w hw Y Yt
  refine ⟨h1, by rw [h1, avg_gram], ?_⟩
  simp [dotProduct, sq, Finset.sum_apply]

/-- Hansen, §28.30, p. 912: Granger–Ramanathan weights — least squares of `Yᵢ` on the fitted
values `Ỹₘᵢ` (evaluation sample) constrained to the simplex — exist. -/
theorem avg_gr_exists {M : ℕ} [NeZero M] (Y : n → ℝ) (Yt : Fin M → n → ℝ) :
    ∃ w ∈ probSimplex M, ∀ v ∈ probSimplex M,
      ∑ i, (Y i - ∑ m, w m * Yt m i) ^ 2 ≤ ∑ i, (Y i - ∑ m, v m * Yt m i) ^ 2 := by
  have hne : (probSimplex M).Nonempty := ⟨_, avg_vertex_mem 0⟩
  have hcont : Continuous fun w : Fin M → ℝ => ∑ i, (Y i - ∑ m, w m * Yt m i) ^ 2 := by
    fun_prop
  obtain ⟨w, hw, hmin⟩ := (avg_simplex_compact M).exists_isMinOn hne hcont.continuousOn
  exact ⟨w, hw, fun v hv => hmin hv⟩

end Hansen.ModelSelection
