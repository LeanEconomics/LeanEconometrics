/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.EMetricSpace.Lipschitz
import HANMultipleChoice.Logit

/-!
# The BLP demand model: share inversion and the contraction (26.26) (Hansen, §26.12, pp. 847–849)

Each individual buys one of `J` goods or the outside good, whose utility is normalised to `0`.
With simulation draws `g ∈ κ` (`a_{gℓ} = X_ℓ'V_g`) the simulated shares (26.24) are, with the
outside good in the denominator,
`s_j(δ) = G⁻¹ Σ_g exp(δ_j + a_{gj})/(1 + Σ_ℓ exp(δ_ℓ + a_{gℓ}))` (`blpShare`).

* **The printed (26.24) omits the outside good** (its denominators are `Σ_ℓ exp(δ_ℓ + X_ℓ'V)`).
  Then `P_j(δ + c1) = P_j(δ)` (`blp_printed_shift`) and `δ ↦ P(δ)` is not one-to-one
  (`blp_printed_not_injective`), so the inversion and (26.26) fail as printed.
* Plain logit with the outside good (one draw, `a = 0`): explicit inversion
  `δ_j = log S_j − log S_0` (`blp_logit_inverse`) and injectivity (`blp_logit_injective`).
* `s_j` is increasing in `δ_j` and decreasing in `δ_ℓ`, `ℓ ≠ j` (`blp_share_mono`), not
  "monotonically increasing in each element of `δ`" as printed (`blp_share_not_mono`).
* The BLP map (26.26) `T(δ)_j = δ_j + log S_j − log s_j(δ)` (`blpT`): its fixed points are
  exactly the solutions of (26.25) (`blp_fixed_iff`); it is monotone (`blpT_mono`) and satisfies
  `T(δ + c1) < T(δ) + c1` for `c > 0` (`blpT_shift_lt`), hence is a strict sup-norm
  non-expansion (`blpT_nonexpansive`, `blpT_strict`). Consequently the solution of (26.25) is
  unique (`blp_unique`: the map `δ ↦ s(δ)` is one-to-one on solutions), and when it exists the
  iteration (26.26) converges to it from every starting value (`blp_iterate_tendsto`, by
  compactness, `blp_edelstein`).
-/

namespace Hansen.MultipleChoice

open Filter Topology Finset

/-- Hansen, (26.24), p. 848, with the outside good: the simulated share
`s_j(δ) = G⁻¹ Σ_g exp(δ_j + a_{gj})/(1 + Σ_ℓ exp(δ_ℓ + a_{gℓ}))`. -/
noncomputable def blpShare {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℝ)
    (δ : ι → ℝ) (j : ι) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ g, Real.exp (δ j + a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + a g ℓ))

/-- Hansen, (26.24) as printed, p. 848: the denominators omit the outside good. -/
noncomputable def blpPrinted {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℝ)
    (δ : ι → ℝ) (j : ι) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ g, logitProb (fun ℓ => δ ℓ + a g ℓ) j

/-- **Hansen, p. 848**: as printed, `P̃_j(δ + c1) = P̃_j(δ)`. -/
theorem blp_printed_shift {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℝ) (δ : ι → ℝ)
    (c : ℝ) (j : ι) : blpPrinted a (fun ℓ => δ ℓ + c) j = blpPrinted a δ j := by
  unfold blpPrinted
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [← logit_add_const (fun ℓ => δ ℓ + a g ℓ) c j]
  congr 1
  funext ℓ
  ring

/-- **Hansen, p. 848**: as printed, the map `δ ↦ (P̃_1(δ), …, P̃_J(δ))` is not one-to-one (so
(26.25) cannot be inverted): `δ` and `δ + 1` give the same shares. -/
theorem blp_printed_not_injective {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (a : κ → ι → ℝ) : ¬ Function.Injective (blpPrinted a) := by
  intro hinj
  obtain ⟨j⟩ := ‹Nonempty ι›
  have h := hinj (a₁ := fun _ => (1 : ℝ)) (a₂ := fun _ => 0) (funext fun j =>
    by simpa using blp_printed_shift a (fun _ => 0) 1 j)
  have := congrFun h j
  norm_num at this

/-- The denominator `1 + Σ_ℓ exp(δ_ℓ + a_{gℓ})` is positive. -/
theorem blp_den_pos {ι : Type*} [Fintype ι] (b : ι → ℝ) : 0 < 1 + ∑ ℓ, Real.exp (b ℓ) :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => (Real.exp_pos _).le)

/-- The shares are positive. -/
theorem blpShare_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (δ : ι → ℝ) (j : ι) : 0 < blpShare a δ j := by
  unfold blpShare
  refine mul_pos (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)) (sum_pos (fun g _ => ?_)
    univ_nonempty)
  exact div_pos (Real.exp_pos _) (blp_den_pos _)

/-- The outside good has positive share: `Σ_j s_j(δ) < 1`. -/
theorem blpShare_sum_lt {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (δ : ι → ℝ) : ∑ j, blpShare a δ j < 1 := by
  unfold blpShare
  rw [← mul_sum, sum_comm]
  have hG : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hg : ∀ g, ∑ j, Real.exp (δ j + a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + a g ℓ)) < 1 := by
    intro g
    rw [← sum_div, div_lt_one (blp_den_pos _)]
    linarith
  calc (Fintype.card κ : ℝ)⁻¹ *
        ∑ g, ∑ j, Real.exp (δ j + a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + a g ℓ))
      < (Fintype.card κ : ℝ)⁻¹ * ∑ _g : κ, (1 : ℝ) :=
        mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty univ_nonempty fun g _ => hg g)
          (inv_pos.2 hG)
    _ = 1 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hG.ne']

/-- Plain logit with the outside good (one draw, `a = 0`):
`s_j(δ) = exp(δ_j)/(1 + Σ_ℓ exp(δ_ℓ))`. -/
theorem blp_logit_share {ι : Type*} [Fintype ι] (δ : ι → ℝ) (j : ι) :
    blpShare (fun (_ : Unit) _ => (0 : ℝ)) δ j = Real.exp (δ j) / (1 + ∑ ℓ, Real.exp (δ ℓ)) := by
  unfold blpShare
  simp

/-- **Hansen, §26.12** (Berry's inversion, logit case): with the outside good, for shares
`S_j > 0` with `S_0 = 1 − Σ_j S_j > 0`, `δ_j = log S_j − log S_0` solves `s(δ) = S`. -/
theorem blp_logit_inverse {ι : Type*} [Fintype ι] (S : ι → ℝ) (hS : ∀ j, 0 < S j)
    (h0 : ∑ j, S j < 1) (j : ι) :
    blpShare (fun (_ : Unit) _ => (0 : ℝ)) (fun ℓ => Real.log (S ℓ) - Real.log (1 - ∑ m, S m))
      j = S j := by
  rw [blp_logit_share]
  have hS0 : 0 < 1 - ∑ m, S m := by linarith
  have he : ∀ ℓ, Real.exp (Real.log (S ℓ) - Real.log (1 - ∑ m, S m)) = S ℓ / (1 - ∑ m, S m) :=
    fun ℓ => by rw [Real.exp_sub, Real.exp_log (hS ℓ), Real.exp_log hS0]
  simp only [he]
  rw [← sum_div]
  field_simp
  ring

/-- **Hansen, §26.12** (logit case): with the outside good the share map is one-to-one,
`δ_j = log s_j(δ) − log(1 − Σ_ℓ s_ℓ(δ))`. -/
theorem blp_logit_injective {ι : Type*} [Fintype ι] :
    Function.Injective (blpShare (fun (_ : Unit) (_ : ι) => (0 : ℝ))) := by
  have key : ∀ δ : ι → ℝ, ∀ j, δ j = Real.log (blpShare (fun (_ : Unit) _ => (0 : ℝ)) δ j) -
      Real.log (1 - ∑ ℓ, blpShare (fun (_ : Unit) _ => (0 : ℝ)) δ ℓ) := by
    intro δ j
    simp only [blp_logit_share]
    have hD := blp_den_pos δ
    have h1 : 1 - ∑ ℓ, Real.exp (δ ℓ) / (1 + ∑ ℓ, Real.exp (δ ℓ)) =
        1 / (1 + ∑ ℓ, Real.exp (δ ℓ)) := by
      rw [← sum_div]; field_simp; ring
    rw [h1, Real.log_div (Real.exp_pos _).ne' hD.ne', Real.log_div one_ne_zero hD.ne',
      Real.log_exp, Real.log_one]
    ring
  intro δ δ' h
  funext j
  rw [key δ j, key δ' j, h]

/-- **Hansen, p. 848**, corrected: `s_j` is nondecreasing in `δ_j` and nonincreasing in the
other `δ_ℓ`: if `δ_j ≤ δ'_j` and `δ'_ℓ ≤ δ_ℓ` for `ℓ ≠ j` then `s_j(δ) ≤ s_j(δ')`. -/
theorem blp_share_mono {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℝ) {δ δ' : ι → ℝ}
    {j : ι} (hj : δ j ≤ δ' j) (hl : ∀ ℓ, ℓ ≠ j → δ' ℓ ≤ δ ℓ) :
    blpShare a δ j ≤ blpShare a δ' j := by
  classical
  unfold blpShare
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => ?_) (by positivity)
  -- write each term as `1/(1 + e^{-δ_j − a_j} (1 + Σ_{ℓ≠j} e^{δ_ℓ + a_ℓ}))`
  have hrw : ∀ d : ι → ℝ, Real.exp (d j + a g j) / (1 + ∑ ℓ, Real.exp (d ℓ + a g ℓ)) =
      1 / (1 + (1 + ∑ ℓ ∈ univ.erase j, Real.exp (d ℓ + a g ℓ)) / Real.exp (d j + a g j)) := by
    intro d
    rw [← add_sum_erase _ _ (mem_univ j)]
    have := Real.exp_pos (d j + a g j)
    field_simp
    ring
  rw [hrw, hrw]
  have hN : 1 + ∑ ℓ ∈ univ.erase j, Real.exp (δ' ℓ + a g ℓ) ≤
      1 + ∑ ℓ ∈ univ.erase j, Real.exp (δ ℓ + a g ℓ) := by
    have := sum_le_sum fun ℓ (hℓ : ℓ ∈ univ.erase j) =>
      Real.exp_le_exp.2 (by linarith [hl ℓ (ne_of_mem_erase hℓ)] :
        δ' ℓ + a g ℓ ≤ δ ℓ + a g ℓ)
    linarith
  have hdiv := div_le_div₀ (by positivity) hN (Real.exp_pos (δ j + a g j))
    (Real.exp_le_exp.2 (by linarith : δ j + a g j ≤ δ' j + a g j))
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **Hansen, p. 848**: the printed "`P̃_j(δ, α)` is monotonically increasing in each element of
`δ`" is false: raising `δ_2` lowers `s_1` (two goods, plain logit). -/
theorem blp_share_not_mono :
    blpShare (fun (_ : Unit) (_ : Fin 2) => (0 : ℝ)) ![0, 1] 0 <
      blpShare (fun (_ : Unit) (_ : Fin 2) => (0 : ℝ)) ![0, 0] 0 := by
  rw [blp_logit_share, blp_logit_share]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
  have h := Real.add_one_lt_exp (one_ne_zero)
  rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
  linarith

/-- The log-share net of `δ_j`:
`φ_j(δ) = log(G⁻¹ Σ_g exp(a_{gj})/(1 + Σ_ℓ exp(δ_ℓ + a_{gℓ})))`. -/
noncomputable def blpPhi {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℝ) (δ : ι → ℝ)
    (j : ι) : ℝ :=
  Real.log ((Fintype.card κ : ℝ)⁻¹ * ∑ g, Real.exp (a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + a g ℓ)))

/-- `log s_j(δ) = δ_j + φ_j(δ)`. -/
theorem blp_log_share {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (δ : ι → ℝ) (j : ι) : Real.log (blpShare a δ j) = δ j + blpPhi a δ j := by
  have hpos : 0 < (Fintype.card κ : ℝ)⁻¹ *
      ∑ g, Real.exp (a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + a g ℓ)) :=
    mul_pos (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
      (sum_pos (fun g _ => div_pos (Real.exp_pos _) (blp_den_pos _)) univ_nonempty)
  have h : blpShare a δ j = Real.exp (δ j) * ((Fintype.card κ : ℝ)⁻¹ *
      ∑ g, Real.exp (a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + a g ℓ))) := by
    unfold blpShare
    simp only [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [Real.exp_add]
    ring
  rw [h, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  rfl

/-- `φ_j` is antitone in `δ`. -/
theorem blpPhi_anti {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    {δ δ' : ι → ℝ} (h : δ ≤ δ') (j : ι) : blpPhi a δ' j ≤ blpPhi a δ j := by
  unfold blpPhi
  have hG : (0 : ℝ) < (Fintype.card κ : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  refine Real.log_le_log (mul_pos hG (sum_pos (fun g _ => div_pos (Real.exp_pos _)
    (blp_den_pos _)) univ_nonempty)) (mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => ?_)
    hG.le)
  refine div_le_div_of_nonneg_left (Real.exp_pos _).le (blp_den_pos _) ?_
  exact add_le_add_right (sum_le_sum fun ℓ _ => Real.exp_le_exp.2 (by linarith [h ℓ])) 1

/-- `φ_j(δ + c1) > φ_j(δ) − c` for `c > 0` (since `1 + e^c A < e^c(1 + A)`). -/
theorem blpPhi_shift {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (δ : ι → ℝ) {c : ℝ} (hc : 0 < c) (j : ι) :
    blpPhi a δ j - c < blpPhi a (fun ℓ => δ ℓ + c) j := by
  unfold blpPhi
  have hG : (0 : ℝ) < (Fintype.card κ : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  set A := (Fintype.card κ : ℝ)⁻¹ * ∑ g, Real.exp (a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + a g ℓ))
  have hA : 0 < A := mul_pos hG (sum_pos (fun g _ => div_pos (Real.exp_pos _) (blp_den_pos _))
    univ_nonempty)
  have hlt : Real.exp (-c) * A < (Fintype.card κ : ℝ)⁻¹ *
      ∑ g, Real.exp (a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + c + a g ℓ)) := by
    rw [← mul_assoc, mul_comm (Real.exp (-c)), mul_assoc, mul_sum]
    refine mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty univ_nonempty fun g _ => ?_) hG
    set B := ∑ ℓ, Real.exp (δ ℓ + a g ℓ)
    have hB : 0 ≤ B := sum_nonneg fun _ _ => (Real.exp_pos _).le
    have hBc : ∑ ℓ, Real.exp (δ ℓ + c + a g ℓ) = Real.exp c * B := by
      rw [mul_sum]; exact sum_congr rfl fun ℓ _ => by rw [← Real.exp_add]; ring_nf
    rw [hBc]
    have hec : 1 < Real.exp c := Real.one_lt_exp_iff.2 hc
    have hem : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
    have hea := Real.exp_pos (a g j)
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have e1 : Real.exp (-c) * Real.exp (a g j) * (1 + Real.exp c * B) =
        Real.exp (a g j) * (Real.exp (-c) + (Real.exp (-c) * Real.exp c) * B) := by ring
    rw [e1, hem, one_mul]
    have hlt1 : Real.exp (-c) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    exact mul_lt_mul_of_pos_left (by linarith) hea
  have := Real.log_lt_log (mul_pos (Real.exp_pos _) hA) hlt
  rw [Real.log_mul (Real.exp_pos _).ne' hA.ne', Real.log_exp] at this
  linarith

/-- **Hansen, (26.26)**, p. 848: the BLP map `T(δ)_j = δ_j + log S_j − log s_j(δ)`. -/
noncomputable def blpT {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℝ) (S : ι → ℝ)
    (δ : ι → ℝ) : ι → ℝ :=
  fun j => δ j + Real.log (S j) - Real.log (blpShare a δ j)

/-- `T(δ)_j = log S_j − φ_j(δ)`. -/
theorem blpT_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (S δ : ι → ℝ) (j : ι) : blpT a S δ j = Real.log (S j) - blpPhi a δ j := by
  unfold blpT
  rw [blp_log_share]
  ring

/-- **Hansen, p. 848**: the fixed points of (26.26) are exactly the solutions of (26.25),
`s(δ) = S` (positive shares). -/
theorem blp_fixed_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    {S : ι → ℝ} (hS : ∀ j, 0 < S j) (δ : ι → ℝ) : blpT a S δ = δ ↔ blpShare a δ = S := by
  constructor
  · intro h
    funext j
    have := congrFun h j
    unfold blpT at this
    exact Real.log_injOn_pos (blpShare_pos a δ j) (hS j) (by linarith)
  · intro h
    funext j
    unfold blpT
    rw [h]
    ring

/-- (26.26) is monotone: `δ ≤ δ'` implies `T(δ) ≤ T(δ')`. -/
theorem blpT_mono {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (S : ι → ℝ) {δ δ' : ι → ℝ} (h : δ ≤ δ') : blpT a S δ ≤ blpT a S δ' := by
  intro j
  rw [blpT_eq, blpT_eq]
  linarith [blpPhi_anti a h j]

/-- (26.26) "discounts": `T(δ + c1) < T(δ) + c1` for `c > 0`. -/
theorem blpT_shift_lt {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (S δ : ι → ℝ) {c : ℝ} (hc : 0 < c) (j : ι) :
    blpT a S (fun ℓ => δ ℓ + c) j < blpT a S δ j + c := by
  rw [blpT_eq, blpT_eq]
  linarith [blpPhi_shift a δ hc j]

/-- Coordinatewise bound: `|T(δ)_j − T(δ')_j| < ‖δ − δ'‖` when `δ ≠ δ'`. -/
theorem blpT_coord_lt {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (S : ι → ℝ) {δ δ' : ι → ℝ} (hne : δ ≠ δ') (j : ι) :
    |blpT a S δ j - blpT a S δ' j| < ‖δ - δ'‖ := by
  set m := ‖δ - δ'‖
  have hm : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hle1 : δ' ≤ fun ℓ => δ ℓ + m := fun ℓ => by
    have := norm_le_pi_norm (δ - δ') ℓ
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    linarith [neg_abs_le (δ ℓ - δ' ℓ)]
  have hle2 : δ ≤ fun ℓ => δ' ℓ + m := fun ℓ => by
    have := norm_le_pi_norm (δ - δ') ℓ
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    linarith [le_abs_self (δ ℓ - δ' ℓ)]
  have h1 := (blpT_mono a S hle1 j).trans_lt (blpT_shift_lt a S δ hm j)
  have h2 := (blpT_mono a S hle2 j).trans_lt (blpT_shift_lt a S δ' hm j)
  rw [abs_lt]
  constructor <;> linarith

/-- **Hansen, p. 848** (Berry–Levinsohn–Pakes): (26.26) is a strict sup-norm non-expansion,
`‖T(δ) − T(δ')‖ < ‖δ − δ'‖` for `δ ≠ δ'`. -/
theorem blpT_strict {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (a : κ → ι → ℝ) (S : ι → ℝ) {δ δ' : ι → ℝ} (hne : δ ≠ δ') :
    ‖blpT a S δ - blpT a S δ'‖ < ‖δ - δ'‖ := by
  rw [pi_norm_lt_iff (norm_pos_iff.2 (sub_ne_zero.2 hne))]
  intro j
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact blpT_coord_lt a S hne j

/-- (26.26) is a sup-norm non-expansion: `‖T(δ) − T(δ')‖ ≤ ‖δ − δ'‖`. -/
theorem blpT_nonexpansive {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (a : κ → ι → ℝ) (S : ι → ℝ) (δ δ' : ι → ℝ) :
    ‖blpT a S δ - blpT a S δ'‖ ≤ ‖δ - δ'‖ := by
  by_cases h : δ = δ'
  · subst h; simp
  · exact (blpT_strict a S h).le

/-- **Hansen, p. 848**: given the market shares the solution `δ` of (26.25) is unique. -/
theorem blp_unique {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (a : κ → ι → ℝ) {S : ι → ℝ} (hS : ∀ j, 0 < S j) {δ δ' : ι → ℝ} (h : blpShare a δ = S)
    (h' : blpShare a δ' = S) : δ = δ' := by
  by_contra hne
  have := blpT_strict a S hne
  rw [(blp_fixed_iff a hS δ).2 h, (blp_fixed_iff a hS δ').2 h'] at this
  exact lt_irrefl _ this

/-- Iterates of a continuous map on a proper normed group that strictly decreases the distance
to a fixed point converge to it (an Edelstein-type argument). -/
theorem blp_edelstein {E : Type*} [NormedAddCommGroup E] [ProperSpace E] (f : E → E)
    (hf : Continuous f) (x₀ xs : E) (hfix : f xs = xs)
    (hlt : ∀ x, x ≠ xs → ‖f x - xs‖ < ‖x - xs‖) :
    Tendsto (fun n => f^[n] x₀) atTop (𝓝 xs) := by
  set d : ℕ → ℝ := fun n => ‖f^[n] x₀ - xs‖ with hd_def
  have hle : ∀ x, ‖f x - xs‖ ≤ ‖x - xs‖ := fun x => by
    by_cases h : x = xs
    · rw [h, hfix]
    · exact (hlt x h).le
  have hanti : Antitone d := antitone_nat_of_succ_le fun n => by
    simp only [hd_def, Function.iterate_succ_apply']
    exact hle _
  have hbdd : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
  have hd : Tendsto d atTop (𝓝 (⨅ n, d n)) := tendsto_atTop_ciInf hanti hbdd
  have hD : (⨅ n, d n) = 0 := by
    by_contra hne
    have hD0 : 0 ≤ ⨅ n, d n := le_ciInf fun n => norm_nonneg _
    have hmem : ∀ n, f^[n] x₀ ∈ Metric.closedBall xs (d 0) := fun n => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hanti (Nat.zero_le n)
    obtain ⟨y, -, φ, hφ, hlim⟩ := (isCompact_closedBall xs (d 0)).tendsto_subseq hmem
    have h1 : Tendsto (fun k => d (φ k)) atTop (𝓝 ‖y - xs‖) := (hlim.sub_const xs).norm
    have hyD : ‖y - xs‖ = ⨅ n, d n := tendsto_nhds_unique h1 (hd.comp hφ.tendsto_atTop)
    have h2 : Tendsto (fun k => d (φ k + 1)) atTop (𝓝 ‖f y - xs‖) := by
      have := (((hf.tendsto y).comp hlim).sub_const xs).norm
      refine this.congr fun k => ?_
      simp only [hd_def, Function.comp_apply, Function.iterate_succ_apply']
    have hφ1 : Tendsto (fun k => φ k + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
    have hfyD : ‖f y - xs‖ = ⨅ n, d n := tendsto_nhds_unique h2 (hd.comp hφ1)
    have hyne : y ≠ xs := by
      intro h
      rw [h, sub_self, norm_zero] at hyD
      exact hne hyD.symm
    have := hlt y hyne
    rw [hfyD, hyD] at this
    exact lt_irrefl _ this
  rw [hD] at hd
  rw [tendsto_iff_dist_tendsto_zero]
  refine hd.congr fun n => ?_
  rw [dist_eq_norm]

/-- **Hansen, p. 848** (Berry, Levinsohn and Pakes): if (26.25) has a solution `δ*` (for given
positive shares), the iteration (26.26) `δ^i = T(δ^{i−1})` converges to it from every starting
value. -/
theorem blp_iterate_tendsto {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (a : κ → ι → ℝ) {S : ι → ℝ} (hS : ∀ j, 0 < S j) {δs : ι → ℝ} (hsol : blpShare a δs = S)
    (δ₀ : ι → ℝ) : Tendsto (fun n => (blpT a S)^[n] δ₀) atTop (𝓝 δs) := by
  have hfix := (blp_fixed_iff a hS δs).2 hsol
  have hcont : Continuous (blpT a S) := by
    refine (LipschitzWith.of_dist_le_mul fun δ δ' => ?_).continuous (K := 1)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact blpT_nonexpansive a S δ δ'
  refine blp_edelstein (blpT a S) hcont δ₀ δs hfix fun δ hδ => ?_
  have := blpT_strict a S hδ
  rwa [hfix] at this

end Hansen.MultipleChoice
