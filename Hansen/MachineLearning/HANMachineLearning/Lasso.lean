/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMachineLearning.Ridge
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Basic.Real.Sign

/-!
# The Lasso, elastic net and post-Lasso (Hansen, §§29.8, 29.13–29.14)

Hansen, *Econometrics* (2022), §29.8, pp. 930–933, §29.13, p. 938, §29.14, p. 938.

The Lasso criterion is `SSE₁(β, λ) = (Y − Xβ)'(Y − Xβ) + λ‖β‖₁` (`lassoSSE`) and a Lasso
estimator is any minimiser (`IsLasso`). Hansen states the first-order conditions
`−2X_j'(Y − Xβ) + λ sgn(β_j) = 0`; for the non-differentiable `‖β‖₁` the correct optimality
conditions are the subgradient (Karush–Kuhn–Tucker) conditions: with `g = 2X'(Y − Xβ)`,
`|g_j| ≤ λ` for every `j` and `g_j = λ sgn(β_j)` when `β_j ≠ 0` (`LassoKKT`,
`lasso_kkt_iff_sign`).

Proved:
* the perturbation identity `SSE(β + d) = SSE(β) − g'd + ‖Xd‖²` (`lasso_ssr_add`);
* existence of a Lasso estimator for `λ > 0` and any `p` (also `p > n`), convexity of `SSE₁`
  (`lasso_exists`, `lasso_convexOn`);
* the characterisation: `β` is a Lasso estimator iff the KKT conditions hold
  (`lasso_isLasso_of_kkt`, `lasso_kkt_of_isLasso`, `lasso_isLasso_iff_kkt`);
* uniqueness: all Lasso estimators have the same fitted values `Xβ̂` and the same `‖β̂‖₁`,
  and the Lasso is unique when `X'X > 0` (`lasso_fitted_unique`, `lasso_unique_of_posDef`);
* the dual problem: `β̂_Lasso` minimises `SSE` over `‖β‖₁ ≤ τ` with `τ = ‖β̂_Lasso‖₁`
  (`lasso_constrained`);
* orthonormal regressors `X'X = Iₚ`: the Lasso is the soft-threshold of `β̂_ols` at `λ/2`
  (Hansen's displayed formula, p. 932), a continuous function that moves `β̂_ols` towards zero
  by `λ/2` (`softThreshold`, `lasso_softThreshold_eq`, `lasso_orthonormal`,
  `lasso_softThreshold_continuous`); the selection estimator is the discontinuous hard
  threshold (`hardThreshold`, `lasso_hardThreshold_not_continuous`);
* §29.14: under orthonormal regressors the post-Lasso estimator is the hard threshold of
  `β̂_ols` at `λ/2` (`postLasso`, `lasso_postLasso_orthonormal`);
* the Lasso is not invariant to rescaling or to rotations of the regressors (Lasso on
  `(X₁, X₂)` differs from Lasso on `(X₁ − X₂, X₂)`) (`lasso_not_scale_invariant`,
  `lasso_not_rotation_invariant`);
* §29.13: the elastic net contains Lasso (`α = 0`) and ridge (`α = 1`), and for `α > 0` its
  minimiser is unique (`enetSSE`, `enet_alpha_zero`, `enet_alpha_one`, `enet_unique`).

Not formalised: penalty selection by `K`-fold cross-validation and the "1se" rule, the LARS
algorithm and its equality with the Lasso path (algorithms; Hansen omits the demonstration).
-/

namespace Hansen.MachineLearning

open Matrix Finset Hayashi.FiniteSampleOLS

variable {n k : Type*} [Fintype n] [Fintype k]

/-- Hansen, p. 930: the Lasso criterion `SSE₁(β, λ) = (Y − Xβ)'(Y − Xβ) + λ‖β‖₁`. -/
def lassoSSE (X : Matrix n k ℝ) (Y : n → ℝ) (lam : ℝ) (β : k → ℝ) : ℝ :=
  ssr X Y β + lam * l1Norm β

/-- Hansen, p. 930: `β` is a Lasso estimator, `β̂_Lasso = argmin_β SSE₁(β, λ)`. -/
def IsLasso (X : Matrix n k ℝ) (Y : n → ℝ) (lam : ℝ) (β : k → ℝ) : Prop :=
  ∀ b, lassoSSE X Y lam β ≤ lassoSSE X Y lam b

/-- The Lasso optimality (subgradient, Karush–Kuhn–Tucker) conditions: with
`g = 2X'(Y − Xβ)`, `|g_j| ≤ λ` and `g_jβ_j = λ|β_j|` for every `j`. -/
def LassoKKT (X : Matrix n k ℝ) (Y : n → ℝ) (lam : ℝ) (β : k → ℝ) : Prop :=
  ∀ j, |2 * (Xᵀ *ᵥ (Y - X *ᵥ β)) j| ≤ lam ∧ 2 * (Xᵀ *ᵥ (Y - X *ᵥ β)) j * β j = lam * |β j|

/-- Hansen, p. 930: the KKT conditions in Hansen's sign form: `|g_j| ≤ λ`, and
`−2X_j'(Y − Xβ) + λ sgn(β_j) = 0` whenever `β_j ≠ 0`. -/
theorem lasso_kkt_iff_sign (X : Matrix n k ℝ) (Y : n → ℝ) (lam : ℝ) (β : k → ℝ) :
    LassoKKT X Y lam β ↔ ∀ j, |2 * (Xᵀ *ᵥ (Y - X *ᵥ β)) j| ≤ lam ∧
      (β j ≠ 0 → -(2 * (Xᵀ *ᵥ (Y - X *ᵥ β)) j) + lam * Real.sign (β j) = 0) := by
  refine forall_congr' fun j => and_congr_right fun hg => ?_
  set g := 2 * (Xᵀ *ᵥ (Y - X *ᵥ β)) j
  rcases lt_trichotomy (β j) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    constructor
    · intro he _
      have : g = -lam := by
        have := mul_right_cancel₀ h.ne (show g * β j = (-lam) * β j by linarith)
        exact this
      linarith
    · intro he
      have := he h.ne
      have : g = -lam := by linarith
      rw [this]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h]
    constructor
    · intro he _
      have := mul_right_cancel₀ h.ne' he
      linarith
    · intro he
      have := he h.ne'
      have : g = lam := by linarith
      rw [this]

/-- The perturbation identity `SSE(β + d) = SSE(β) − 2(X'(Y − Xβ))'d + (Xd)'(Xd)`. -/
theorem lasso_ssr_add (X : Matrix n k ℝ) (Y : n → ℝ) (β d : k → ℝ) :
    ssr X Y (β + d) = ssr X Y β - 2 * ((Xᵀ *ᵥ (Y - X *ᵥ β)) ⬝ᵥ d) + (X *ᵥ d) ⬝ᵥ (X *ᵥ d) := by
  have h : Y - X *ᵥ (β + d) = (Y - X *ᵥ β) - X *ᵥ d := by rw [mulVec_add]; abel
  rw [ssr, ssr, h, ← alg_dot_mulVec]
  simp only [sub_dotProduct, dotProduct_sub]
  rw [dotProduct_comm (X *ᵥ d) Y, dotProduct_comm (X *ᵥ d) (X *ᵥ β)]
  ring

/-- Hansen, p. 930, sufficiency of the optimality conditions: a `β` satisfying the KKT
conditions minimises `SSE₁(β, λ)`. -/
theorem lasso_isLasso_of_kkt (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (β : k → ℝ)
    (h : LassoKKT X Y lam β) : IsLasso X Y lam β := by
  intro b
  set g := (2 : ℝ) • (Xᵀ *ᵥ (Y - X *ᵥ β))
  have hb := lasso_ssr_add X Y β (b - β)
  rw [add_sub_cancel] at hb
  have hq : 0 ≤ (X *ᵥ (b - β)) ⬝ᵥ (X *ᵥ (b - β)) := by
    simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((X *ᵥ (b - β)) i)
  have hterm : ∀ j, 0 ≤ lam * |b j| - lam * |β j| - g j * (b j - β j) := by
    intro j
    obtain ⟨h1, h2⟩ := h j
    have hg : g j = 2 * (Xᵀ *ᵥ (Y - X *ᵥ β)) j := by simp [g]
    rw [hg]
    set G := 2 * (Xᵀ *ᵥ (Y - X *ᵥ β)) j
    have e1 : G * b j ≤ |G| * |b j| := by rw [← abs_mul]; exact le_abs_self _
    have e2 : |G| * |b j| ≤ lam * |b j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have e3 : G * (b j - β j) = G * b j - G * β j := mul_sub _ _ _
    linarith
  have hsum : 0 ≤ lam * l1Norm b - lam * l1Norm β - g ⬝ᵥ (b - β) := by
    have := sum_nonneg fun j (_ : j ∈ univ) => hterm j
    simpa [l1Norm, mul_sum, dotProduct, sum_sub_distrib] using this
  have hgd : g ⬝ᵥ (b - β) = 2 * ((Xᵀ *ᵥ (Y - X *ᵥ β)) ⬝ᵥ (b - β)) := by
    simp [g, smul_dotProduct]
    ring
  simp only [lassoSSE]
  linarith

/-- A one-dimensional optimality lemma: if `0 ≤ ct² − tg + λ(|b + t| − |b|)` for all `t`
(`c ≥ 0`, `λ > 0`), then `|g| ≤ λ` and `gb = λ|b|`. -/
theorem lasso_scalar_kkt {c g lam b : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam)
    (h : ∀ t, 0 ≤ c * t ^ 2 - t * g + lam * (|b + t| - |b|)) : |g| ≤ lam ∧ g * b = lam * |b| := by
  have hc1 : 0 < c + 1 := by linarith
  -- a step of size `s ∈ (0, d/(c + 1))` in a direction with slope `−d < 0` lowers the criterion
  have key : ∀ d s, 0 < d → 0 < s → s * (c + 1) ≤ d → s * (c * s - d) < 0 := by
    intro d s hd hs hsd
    refine mul_neg_of_pos_of_neg hs ?_
    nlinarith
  have hg : |g| ≤ lam := by
    by_contra hgt
    push Not at hgt
    rcases le_or_gt 0 g with hg0 | hg0
    · rw [abs_of_nonneg hg0] at hgt
      set s := (g - lam) / (c + 1)
      have hs : 0 < s := div_pos (by linarith) hc1
      have hsd : s * (c + 1) ≤ g - lam := by rw [div_mul_cancel₀ _ hc1.ne']
      have h1 := h s
      have h2 : |b + s| - |b| ≤ s := by
        have := abs_add_le b s; rw [abs_of_pos hs] at this; linarith
      have := key (g - lam) s (by linarith) hs hsd
      nlinarith
    · rw [abs_of_neg hg0] at hgt
      set s := (-g - lam) / (c + 1)
      have hs : 0 < s := div_pos (by linarith) hc1
      have hsd : s * (c + 1) ≤ -g - lam := by rw [div_mul_cancel₀ _ hc1.ne']
      have h1 := h (-s)
      have h2 : |b + -s| - |b| ≤ s := by
        have := abs_add_le b (-s); rw [abs_neg, abs_of_pos hs] at this; linarith
      have := key (-g - lam) s (by linarith) hs hsd
      nlinarith
  refine ⟨hg, ?_⟩
  rcases lt_trichotomy b 0 with hb | hb | hb
  · -- `b < 0` forces `g = −λ`
    rw [abs_of_neg hb]
    by_contra hne
    have hgl : -lam < g := by
      rcases (abs_le.mp hg).1.lt_or_eq with h' | h'
      · exact h'
      · exact absurd (by rw [← h']; ring) hne
    set s := min (-b / 2) ((g + lam) / (c + 1))
    have hs : 0 < s := lt_min (by linarith) (div_pos (by linarith) hc1)
    have hsd : s * (c + 1) ≤ g + lam :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hc1.le).trans
        (by rw [div_mul_cancel₀ _ hc1.ne'])
    have hsb : s ≤ -b / 2 := min_le_left _ _
    have h1 := h s
    have h2 : |b + s| - |b| = -s := by
      rw [abs_of_neg (by linarith), abs_of_neg hb]; ring
    rw [h2] at h1
    have := key (g + lam) s (by linarith) hs hsd
    nlinarith
  · rw [hb]; simp
  · rw [abs_of_pos hb]
    by_contra hne
    have hgl : g < lam := by
      rcases (abs_le.mp hg).2.lt_or_eq with h' | h'
      · exact h'
      · exact absurd (by rw [h']) hne
    set s := min (b / 2) ((lam - g) / (c + 1))
    have hs : 0 < s := lt_min (by linarith) (div_pos (by linarith) hc1)
    have hsd : s * (c + 1) ≤ lam - g :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hc1.le).trans
        (by rw [div_mul_cancel₀ _ hc1.ne'])
    have hsb : s ≤ b / 2 := min_le_left _ _
    have h1 := h (-s)
    have h2 : |b + -s| - |b| = -s := by
      rw [abs_of_pos (by linarith), abs_of_pos hb]; ring
    rw [h2] at h1
    have := key (lam - g) s (by linarith) hs hsd
    nlinarith

/-- Changing one coordinate: `‖β + te_j‖₁ = ‖β‖₁ + |β_j + t| − |β_j|`. -/
theorem lasso_l1_add_single [DecidableEq k] (β : k → ℝ) (j : k) (t : ℝ) :
    l1Norm (β + t • Pi.single j 1) = l1Norm β + (|β j + t| - |β j|) := by
  have h : l1Norm (β + t • Pi.single j 1) - l1Norm β = |β j + t| - |β j| := by
    rw [l1Norm, l1Norm, ← sum_sub_distrib, sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · simp
  linarith

/-- Hansen, p. 930, necessity of the optimality conditions: every Lasso estimator (`λ > 0`)
satisfies the KKT conditions. -/
theorem lasso_kkt_of_isLasso (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (β : k → ℝ) (h : IsLasso X Y lam β) : LassoKKT X Y lam β := by
  classical
  intro j
  set ej : k → ℝ := Pi.single j 1
  have hc : 0 ≤ (X *ᵥ ej) ⬝ᵥ (X *ᵥ ej) := by
    simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((X *ᵥ ej) i)
  refine lasso_scalar_kkt (c := (X *ᵥ ej) ⬝ᵥ (X *ᵥ ej)) hc hlam fun t => ?_
  have h1 := h (β + t • ej)
  rw [lassoSSE, lassoSSE, lasso_ssr_add, lasso_l1_add_single] at h1
  have e1 : (Xᵀ *ᵥ (Y - X *ᵥ β)) ⬝ᵥ (t • ej) = t * (Xᵀ *ᵥ (Y - X *ᵥ β)) j := by
    simp [ej, dotProduct_smul, mul_comm]
  have e2 : (X *ᵥ (t • ej)) ⬝ᵥ (X *ᵥ (t • ej)) = (X *ᵥ ej) ⬝ᵥ (X *ᵥ ej) * t ^ 2 := by
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  rw [e1, e2] at h1
  simp only [ej] at h1 ⊢
  nlinarith

/-- **Characterisation of the Lasso** (Hansen, p. 930): for `λ > 0`, `β` minimises `SSE₁(β, λ)`
iff it satisfies the KKT conditions. -/
theorem lasso_isLasso_iff_kkt (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (β : k → ℝ) : IsLasso X Y lam β ↔ LassoKKT X Y lam β :=
  ⟨lasso_kkt_of_isLasso X Y hlam β, lasso_isLasso_of_kkt X Y β⟩

/-- For `a + b = 1`: `(au + bv)'(au + bv) = au'u + bv'v − ab(v − u)'(v − u)`. -/
theorem lasso_dot_comb {m : Type*} [Fintype m] (u v : m → ℝ) {a b : ℝ} (hab : a + b = 1) :
    (a • u + b • v) ⬝ᵥ (a • u + b • v) =
      a * (u ⬝ᵥ u) + b * (v ⬝ᵥ v) - a * b * ((v - u) ⬝ᵥ (v - u)) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, sub_dotProduct,
    dotProduct_sub, smul_eq_mul]
  rw [dotProduct_comm v u]
  have hb : b = 1 - a := by linarith
  subst hb
  ring

/-- `SSE` along a convex combination: for `a + b = 1`,
`SSE(ax + by) = aSSE(x) + bSSE(y) − ab‖X(x − y)‖²`. -/
theorem lasso_ssr_comb (X : Matrix n k ℝ) (Y : n → ℝ) (x y : k → ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    ssr X Y (a • x + b • y) =
      a * ssr X Y x + b * ssr X Y y - a * b * ((X *ᵥ (x - y)) ⬝ᵥ (X *ᵥ (x - y))) := by
  have hr : Y - X *ᵥ (a • x + b • y) = a • (Y - X *ᵥ x) + b • (Y - X *ᵥ y) := by
    ext i
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-Y i) * hab
  have hd : X *ᵥ (x - y) = (Y - X *ᵥ y) - (Y - X *ᵥ x) := by rw [mulVec_sub]; abel
  rw [ssr, ssr, ssr, hr, hd, lasso_dot_comb _ _ hab]

/-- `‖·‖₁` is convex: `‖ax + by‖₁ ≤ a‖x‖₁ + b‖y‖₁` for `a, b ≥ 0`. -/
theorem lasso_l1_comb (x y : k → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    l1Norm (a • x + b • y) ≤ a * l1Norm x + b * l1Norm y := by
  rw [l1Norm, l1Norm, l1Norm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
    _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Hansen, p. 930: `SSE₁(·, λ)` is convex for `λ ≥ 0`. -/
theorem lasso_convexOn (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (lassoSSE X Y lam) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [lassoSSE, smul_eq_mul]
  rw [lasso_ssr_comb X Y x y hab]
  have hq : 0 ≤ a * b * ((X *ᵥ (x - y)) ⬝ᵥ (X *ᵥ (x - y))) := by
    refine mul_nonneg (mul_nonneg ha hb) ?_
    simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((X *ᵥ (x - y)) i)
  have hl := mul_le_mul_of_nonneg_left (lasso_l1_comb x y ha hb) hlam
  nlinarith

/-- Hansen, p. 930: for `λ > 0` the Lasso estimator exists, for every `X` (also `p > n`). -/
theorem lasso_exists (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ β, IsLasso X Y lam β := by
  have hcont : Continuous (lassoSSE X Y lam) := by
    unfold lassoSSE ssr l1Norm
    fun_prop
  have hssr0 : ∀ b, 0 ≤ ssr X Y b := fun b => by
    simpa [ssr, dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((Y - X *ᵥ b) i)
  set R := lassoSSE X Y lam 0 / lam
  have hR : 0 ≤ R := div_nonneg (by simpa [lassoSSE, l1Norm] using hssr0 0) hlam.le
  obtain ⟨β, hβK, hmin⟩ := (isCompact_closedBall (0 : k → ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR⟩ hcont.continuousOn
  refine ⟨β, fun b => ?_⟩
  by_cases hb : b ∈ Metric.closedBall (0 : k → ℝ) R
  · exact hmin hb
  · have h0 : lassoSSE X Y lam β ≤ lassoSSE X Y lam 0 := hmin (Metric.mem_closedBall_self hR)
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hb
    have hl : ‖b‖ ≤ l1Norm b := (norms_monotone b).1.trans (norms_monotone b).2
    have h1 : lam * R < lam * l1Norm b := mul_lt_mul_of_pos_left (hb.trans_le hl) hlam
    rw [show lam * R = lassoSSE X Y lam 0 from mul_div_cancel₀ _ hlam.ne'] at h1
    have h2 := hssr0 b
    have h3 : lassoSSE X Y lam b = ssr X Y b + lam * l1Norm b := rfl
    linarith

/-- Hansen, p. 930: all Lasso estimators have the same fitted values `Xβ̂` and, for `λ > 0`,
the same `‖β̂‖₁`. -/
theorem lasso_fitted_unique (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {β β' : k → ℝ} (h1 : IsLasso X Y lam β) (h2 : IsLasso X Y lam β') :
    X *ᵥ β = X *ᵥ β' ∧ (0 < lam → l1Norm β = l1Norm β') := by
  have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hm := h1 ((1 / 2 : ℝ) • β + (1 / 2 : ℝ) • β')
  have heq := h1 β'
  have heq' := h2 β
  simp only [lassoSSE] at hm heq heq'
  rw [lasso_ssr_comb X Y β β' hab] at hm
  have hl := mul_le_mul_of_nonneg_left (lasso_l1_comb β β' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)) hlam
  have hq0 : (X *ᵥ (β - β')) ⬝ᵥ (X *ᵥ (β - β')) = 0 := by
    have : 0 ≤ (X *ᵥ (β - β')) ⬝ᵥ (X *ᵥ (β - β')) := by
      simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((X *ᵥ (β - β')) i)
    nlinarith
  have hfit : X *ᵥ β = X *ᵥ β' := by
    rw [dotProduct_self_eq_zero, mulVec_sub, sub_eq_zero] at hq0
    exact hq0
  refine ⟨hfit, fun hpos => ?_⟩
  have hs : ssr X Y β = ssr X Y β' := by rw [ssr, ssr, hfit]
  have : lam * l1Norm β = lam * l1Norm β' := by linarith
  exact mul_left_cancel₀ hpos.ne' this

/-- Hansen, p. 930: if `X'X > 0` (full column rank) the Lasso estimator is unique. -/
theorem lasso_unique_of_posDef (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hX : (Xᵀ * X).PosDef) {β β' : k → ℝ} (h1 : IsLasso X Y lam β) (h2 : IsLasso X Y lam β') :
    β = β' := by
  have hfit := (lasso_fitted_unique X Y hlam h1 h2).1
  by_contra hne
  have hpos := hX.dotProduct_mulVec_pos (x := β - β') (sub_ne_zero.mpr hne)
  rw [star_trivial, ← alg_quad_gram, mulVec_sub, hfit, sub_self] at hpos
  simp at hpos

/-- Hansen, pp. 930–931, the dual problem: a Lasso estimator `β̂` minimises `SSE(β)` over the
cross-polytope `‖β‖₁ ≤ τ` with `τ = ‖β̂‖₁` (`λ ≥ 0`). -/
theorem lasso_constrained (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {β : k → ℝ} (h : IsLasso X Y lam β) (b : k → ℝ) (hb : l1Norm b ≤ l1Norm β) :
    ssr X Y β ≤ ssr X Y b := by
  have h1 := h b
  have := mul_le_mul_of_nonneg_left hb hlam
  simp only [lassoSSE] at h1
  linarith

/-- Hansen, p. 932: the soft-threshold function, written `z − max(−c, min(z, c))`. -/
def softThreshold (z c : ℝ) : ℝ := z - max (-c) (min z c)

/-- Hansen, p. 932: the soft threshold is `z − c` for `z > c`, `0` for `|z| ≤ c`, and `z + c`
for `z < −c`. -/
theorem lasso_softThreshold_eq (z : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    softThreshold z c = if c < z then z - c else if z < -c then z + c else 0 := by
  unfold softThreshold
  split_ifs with h1 h2
  · rw [min_eq_right h1.le, max_eq_right (by linarith)]
  · rw [min_eq_left (by linarith), max_eq_left h2.le]; ring
  · push Not at h1 h2
    rw [min_eq_left h1, max_eq_right h2]; ring

/-- Hansen, p. 932: the soft threshold (the Lasso transformation) is continuous. -/
theorem lasso_softThreshold_continuous (c : ℝ) : Continuous fun z => softThreshold z c := by
  unfold softThreshold
  fun_prop

/-- The soft threshold is non-zero exactly when `|z| > c`. -/
theorem lasso_softThreshold_ne_zero (z : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    softThreshold z c ≠ 0 ↔ c < |z| := by
  rw [lasso_softThreshold_eq z hc]
  split_ifs with h1 h2
  · rw [abs_of_pos (by linarith)]; constructor <;> intro <;> [exact h1; linarith]
  · rw [abs_of_neg (by linarith)]; constructor <;> intro <;> [linarith; linarith]
  · push Not at h1 h2
    simp only [ne_eq, not_true_eq_false, false_iff, not_lt]
    exact abs_le.mpr ⟨h2, h1⟩

/-- Hansen, p. 932: the hard-threshold (selection) function `z 1{|z| > c}`. -/
noncomputable def hardThreshold (z c : ℝ) : ℝ := if c < |z| then z else 0

/-- Hansen, p. 932: the selection estimator is a discontinuous transformation (at `z = c > 0`). -/
theorem lasso_hardThreshold_not_continuous {c : ℝ} (hc : 0 < c) :
    ¬ ContinuousAt (fun z => hardThreshold z c) c := by
  intro h
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp h (c / 2) (by linarith)
  have hz : dist (c + δ / 2) c < δ := by
    rw [Real.dist_eq, show c + δ / 2 - c = δ / 2 by ring, abs_of_pos (by linarith)]; linarith
  have := hball hz
  have hzc : c < |c + δ / 2| := by rw [abs_of_pos (by linarith)]; linarith
  have hcc : ¬ c < |c| := by rw [abs_of_pos hc]; exact lt_irrefl c
  simp only [hardThreshold, hzc, hcc, ite_true, ite_false, Real.dist_eq, sub_zero] at this
  rw [abs_of_pos (by linarith)] at this
  linarith

/-- Hansen, p. 932: with orthonormal regressors `X'X = Iₚ` the Lasso estimator is unique and
equals the soft threshold of `β̂_ols` at `λ/2`, coordinate by coordinate. -/
theorem lasso_orthonormal (X : Matrix n k ℝ) [DecidableEq k] (hX : Xᵀ * X = 1) (Y : n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsLasso X Y lam (fun j => softThreshold (olsCoef X Y j) (lam / 2)) ∧
      ∀ β, IsLasso X Y lam β → β = fun j => softThreshold (olsCoef X Y j) (lam / 2) := by
  have hols : olsCoef X Y = Xᵀ *ᵥ Y := by rw [olsCoef, hX, inv_one, one_mulVec]
  set b : k → ℝ := fun j => softThreshold (olsCoef X Y j) (lam / 2)
  have hg : ∀ j, 2 * (Xᵀ *ᵥ (Y - X *ᵥ b)) j = 2 * (olsCoef X Y j - b j) := by
    intro j
    rw [mulVec_sub, mulVec_mulVec, hX, one_mulVec, hols]; rfl
  have hkkt : LassoKKT X Y lam b := by
    intro j
    rw [hg j]
    have hb := lasso_softThreshold_eq (olsCoef X Y j) (show 0 ≤ lam / 2 by linarith)
    simp only [b] at hb ⊢
    rw [hb]
    set z := olsCoef X Y j
    split_ifs with h1 h2
    · rw [abs_of_pos (by linarith : 0 < z - lam / 2)]
      constructor <;> [rw [show 2 * (z - (z - lam / 2)) = lam by ring]; ring]
      rw [abs_of_pos hlam]
    · rw [abs_of_neg (by linarith : z + lam / 2 < 0)]
      constructor
      · rw [show 2 * (z - (z + lam / 2)) = -lam by ring, abs_neg, abs_of_pos hlam]
      · ring
    · push Not at h1 h2
      simp only [sub_zero, mul_zero, abs_zero, and_true]
      rw [abs_mul, abs_two]
      have := abs_le.mpr ⟨h2, h1⟩
      linarith
  have hL := lasso_isLasso_of_kkt X Y b hkkt
  refine ⟨hL, fun β hβ => ?_⟩
  have hpd : (Xᵀ * X).PosDef := by rw [hX]; exact PosDef.one
  exact lasso_unique_of_posDef X Y hlam.le hpd hβ hL

/-- Hansen, §29.14, p. 938: the post-Lasso estimator, least squares `(X_S'X_S)⁻¹X_S'Y` on the
regressors in `S` (the variables with non-zero Lasso coefficients), set to zero off `S`. -/
noncomputable def postLasso [DecidableEq k] (X : Matrix n k ℝ) (Y : n → ℝ) (S : Finset k) :
    k → ℝ :=
  fun j => if h : j ∈ S then olsCoef (X.submatrix id (fun i : S => i.1)) Y ⟨j, h⟩ else 0

/-- Hansen, §29.14, p. 938: with orthonormal regressors the post-Lasso estimator "precisely
equals a selection estimator": it is the hard threshold of `β̂_ols` at `λ/2`. -/
theorem lasso_postLasso_orthonormal [DecidableEq k] (X : Matrix n k ℝ) (hX : Xᵀ * X = 1)
    (Y : n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    postLasso X Y (univ.filter fun j => softThreshold (olsCoef X Y j) (lam / 2) ≠ 0) =
      fun j => hardThreshold (olsCoef X Y j) (lam / 2) := by
  have hols : olsCoef X Y = Xᵀ *ᵥ Y := by rw [olsCoef, hX, inv_one, one_mulVec]
  set S := univ.filter fun j => softThreshold (olsCoef X Y j) (lam / 2) ≠ 0
  have hS : (X.submatrix id (fun i : S => i.1))ᵀ * X.submatrix id (fun i : S => i.1) = 1 := by
    ext a b
    have h := congrFun (congrFun hX a.1) b.1
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id] at h ⊢
    rw [h, one_apply, one_apply]
    simp only [Subtype.ext_iff]
  funext j
  simp only [postLasso, hardThreshold]
  have hmem : j ∈ S ↔ lam / 2 < |olsCoef X Y j| := by
    simp only [S, mem_filter, mem_univ, true_and]
    exact lasso_softThreshold_ne_zero _ (by linarith)
  by_cases h : j ∈ S
  · simp only [h, ↓reduceDIte, hmem.mp h, ↓reduceIte]
    rw [olsCoef, hS, inv_one, one_mulVec, hols]
    simp [mulVec, dotProduct]
  · have h' : ¬ lam / 2 < |olsCoef X Y j| := fun h' => h (hmem.mpr h')
    simp only [h, h', ↓reduceDIte, ↓reduceIte]

/-- Hansen, p. 933: the Lasso is not invariant to rescaling the regressors. With `X = I₂`,
`Y = (1, 0)'`, `λ = 1` the Lasso is `(1/2, 0)'`; on the rescaled regressors `Z = X diag(2, 1)`
the rescaled coefficients `(1/4, 0)'` (same fit) are not the Lasso, since `(3/8, 0)'` does
better. -/
theorem lasso_not_scale_invariant :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
    let Y : Fin 2 → ℝ := ![1, 0]
    IsLasso X Y 1 ![1 / 2, 0] ∧ Z *ᵥ ![1 / 4, 0] = X *ᵥ ![1 / 2, 0] ∧
      ¬ IsLasso Z Y 1 ![1 / 4, 0] := by
  intro X Z Y
  refine ⟨?_, ?_, fun h => ?_⟩
  · have h := (lasso_orthonormal X (by simp [X]) Y one_pos).1
    convert h using 1
    funext j; fin_cases j <;> simp [X, Y, olsCoef, softThreshold]; norm_num
  · funext i; fin_cases i <;> simp [X, Z, mulVec, dotProduct]; norm_num
  · have := h ![3 / 8, 0]
    simp [lassoSSE, ssr, l1Norm, Z, Y, dotProduct, Fin.sum_univ_two] at this
    norm_num at this

/-- Hansen, p. 933: the Lasso is not invariant to rotations of the regressors: Lasso on
`(X₁, X₂)` is not the same as Lasso on `(X₁ − X₂, X₂)`, although least squares is. With
`X = I₂`, `Y = (1, 0)'`, `λ = 1` the Lasso is `(1/2, 0)'`; the coefficients `(1/2, 1/2)'` give
the same fit on `Z = (X₁ − X₂, X₂)` but are not its Lasso (`(1/2, 0)'` does better). -/
theorem lasso_not_rotation_invariant :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1, 1]
    let Y : Fin 2 → ℝ := ![1, 0]
    IsLasso X Y 1 ![1 / 2, 0] ∧ Z *ᵥ ![1 / 2, 1 / 2] = X *ᵥ ![1 / 2, 0] ∧
      ¬ IsLasso Z Y 1 ![1 / 2, 1 / 2] := by
  intro X Z Y
  refine ⟨?_, ?_, fun h => ?_⟩
  · have h := (lasso_orthonormal X (by simp [X]) Y one_pos).1
    convert h using 1
    funext j; fin_cases j <;> simp [X, Y, olsCoef, softThreshold]; norm_num
  · funext i; fin_cases i <;> simp [X, Z, mulVec, dotProduct]
  · have := h ![1 / 2, 0]
    simp [lassoSSE, ssr, l1Norm, Z, Y, dotProduct, Fin.sum_univ_two] at this
    norm_num at this

/-- Hansen, §29.13, p. 938: the elastic net criterion
`SSE(β, λ, α) = (Y − Xβ)'(Y − Xβ) + λ(α‖β‖₂² + (1 − α)‖β‖₁)`, `0 ≤ α ≤ 1`. -/
def enetSSE (X : Matrix n k ℝ) (Y : n → ℝ) (lam α : ℝ) (β : k → ℝ) : ℝ :=
  ssr X Y β + lam * (α * (β ⬝ᵥ β) + (1 - α) * l1Norm β)

/-- Hansen, p. 938: the elastic net with `α = 0` is the Lasso. -/
theorem enet_alpha_zero (X : Matrix n k ℝ) (Y : n → ℝ) (lam : ℝ) :
    enetSSE X Y lam 0 = lassoSSE X Y lam := by
  funext β; simp [enetSSE, lassoSSE]

/-- Hansen, p. 938: the elastic net with `α = 1` is ridge regression. -/
theorem enet_alpha_one [DecidableEq k] (X : Matrix n k ℝ) (Y : n → ℝ) (lam : ℝ) (β : k → ℝ) :
    enetSSE X Y lam 1 β = ridgeSSE X (lam • 1) Y β := by
  simp [enetSSE, ridgeSSE, smul_mulVec, dotProduct_smul]

/-- Hansen, p. 938: for `λ > 0` and `0 < α ≤ 1` the elastic net criterion is strictly convex,
so its minimiser is unique. -/
theorem enet_unique (X : Matrix n k ℝ) (Y : n → ℝ) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (hα1 : α ≤ 1) {β β' : k → ℝ} (h1 : ∀ b, enetSSE X Y lam α β ≤ enetSSE X Y lam α b)
    (h2 : ∀ b, enetSSE X Y lam α β' ≤ enetSSE X Y lam α b) : β = β' := by
  have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hm := h1 ((1 / 2 : ℝ) • β + (1 / 2 : ℝ) • β')
  have e1 := h1 β'
  have e2 := h2 β
  simp only [enetSSE] at hm e1 e2
  rw [lasso_ssr_comb X Y β β' hab, lasso_dot_comb β β' hab] at hm
  have hl := lasso_l1_comb β β' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hq1 : 0 ≤ (X *ᵥ (β - β')) ⬝ᵥ (X *ᵥ (β - β')) := by
    simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((X *ᵥ (β - β')) i)
  have hq2 : 0 ≤ (β' - β) ⬝ᵥ (β' - β) := by
    simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((β' - β) i)
  have h1a : 0 ≤ 1 - α := by linarith
  have hl' := mul_le_mul_of_nonneg_left hl h1a
  have hz : (β' - β) ⬝ᵥ (β' - β) = 0 := by
    by_contra hne
    have hpos : 0 < (β' - β) ⬝ᵥ (β' - β) := lt_of_le_of_ne hq2 (Ne.symm hne)
    have : 0 < lam * α * ((β' - β) ⬝ᵥ (β' - β)) := by positivity
    nlinarith
  rw [dotProduct_self_eq_zero, sub_eq_zero] at hz
  exact hz.symm

end Hansen.MachineLearning
