/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.AlmostSure
import EMFErgodicStationary.Ergodic

/-!
# Linear I(0) processes and the Beveridge–Nelson decomposition

Hayashi, *Econometrics*, §9.2, pp. 563–566: Definition 9.2 (linear I(0) processes,
(9.2.1)–(9.2.3)), the Beveridge–Nelson identity (9.2.5)–(9.2.6), Proposition 9.1 and (9.2.7),
Analytical Exercise 7 and Review Questions 9.2.1 and 9.2.3.

The MA(∞) process `u_t = Σ_j ψ_j ε_{t−j}` is F5's pointwise series `asFilt ψ ε t` (almost
surely absolutely convergent, strictly stationary and ergodic for i.i.d. `ε`: F5's
`prop_6_1_d`, `theorem_14_6`).

* `IsOneSummable ψ`: `Σ_j j|ψ_j| < ∞`, (9.2.3a); `psiOne ψ = ψ(1) = Σ_j ψ_j`.
* `bnAlpha ψ j = α_j = −(ψ_{j+1} + ψ_{j+2} + ⋯)`, (9.2.5).
* `exercise_9_7`: one-summability gives `Σ_j |α_j| ≤ Σ_j j|ψ_j| < ∞` (Analytical Exercise 7).
* `eq_9_2_5`: the coefficients of `ψ(L) = ψ(1) + (1 − L)α(L)`: `ψ_0 = ψ(1) + α_0`,
  `ψ_j = α_j − α_{j−1}` (`j ≥ 1`).
* `bn_series_eq`, `eq_9_2_6`: `u_t = ψ(1) ε_t + η_t − η_{t−1}` with `η_t = α(L) ε_t`, wherever
  the three series converge absolutely, hence almost surely (`eq_9_2_6_ae`).
* `prop_9_1`: `u_1 + ⋯ + u_t = ψ(1)(ε_1 + ⋯ + ε_t) + η_t − η_0` almost surely, with `η`
  strictly stationary and ergodic (`prop_9_1_eta`); (9.2.7) adds `δ t + ξ_0` (`eq_9_2_7`).
* Review Questions 9.2.1 (`review_9_2_1_ma1`, `review_9_2_1_ar1`) and 9.2.3 (`review_9_2_3`:
  the stationary component of `u_t = ψ_0 ε_t − 2ε_{t−1} + ε_{t−2}` has `α(1) = 0`, so its
  long-run variance `σ² α(1)²` is zero).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.ErgodicStationary

/-- Hayashi, (9.2.3a), p. 564: the one-summability condition `Σ_j j|ψ_j| < ∞`. -/
def IsOneSummable (ψ : ℕ → ℝ) : Prop := Summable fun j : ℕ => (j : ℝ) * |ψ j|

/-- `ψ(1) = Σ_j ψ_j`. -/
noncomputable def psiOne (ψ : ℕ → ℝ) : ℝ := ∑' j, ψ j

/-- Hayashi, (9.2.5), p. 564: the Beveridge–Nelson coefficients
`α_j = −(ψ_{j+1} + ψ_{j+2} + ⋯)`. -/
noncomputable def bnAlpha (ψ : ℕ → ℝ) (j : ℕ) : ℝ := -∑' i, ψ (i + (j + 1))

/-- One-summability implies absolute summability. -/
theorem bn_abs_summable {ψ : ℕ → ℝ} (h : IsOneSummable ψ) : Summable fun j => |ψ j| := by
  have h1 : Summable fun j => ((j + 1 : ℕ) : ℝ) * |ψ (j + 1)| :=
    (summable_nat_add_iff 1).2 h
  refine (summable_nat_add_iff 1).1 (h1.of_nonneg_of_le (fun _ => abs_nonneg _) fun j => ?_)
  have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  exact le_mul_of_one_le_left (abs_nonneg _) this

/-- The tail `Σ_{n>j} |ψ_n|` written as a sum over all `n` with an indicator. -/
theorem bn_tail_eq {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (j : ℕ) :
    ∑' i, |ψ (i + (j + 1))| = ∑' n, if j < n then |ψ n| else 0 := by
  have hs : Summable fun n => if j < n then |ψ n| else 0 :=
    hψ.of_nonneg_of_le (fun n => by split_ifs <;> simp) fun n => by
      split_ifs <;> simp
  rw [← hs.sum_add_tsum_nat_add (j + 1)]
  have h0 : ∑ n ∈ range (j + 1), (if j < n then |ψ n| else 0) = 0 :=
    sum_eq_zero fun n hn => by
      have : ¬ j < n := by have := mem_range.1 hn; omega
      simp [this]
  rw [h0, zero_add]
  exact tsum_congr fun i => by simp [show j < i + (j + 1) by omega]

/-- Hayashi, **Analytical Exercise 7** (p. 611): under one-summability `α(L)` is absolutely
summable, `Σ_j |α_j| ≤ Σ_j Σ_{i>j} |ψ_i| = Σ_i i|ψ_i|`. -/
theorem exercise_9_7 {ψ : ℕ → ℝ} (h : IsOneSummable ψ) :
    Summable (fun j => |bnAlpha ψ j|) ∧ ∑' j, |bnAlpha ψ j| ≤ ∑' j : ℕ, (j : ℝ) * |ψ j| := by
  have hψ := bn_abs_summable h
  set τ : ℕ → ℝ := fun j => ∑' i, |ψ (i + (j + 1))| with hτ
  have hα : ∀ j, |bnAlpha ψ j| ≤ τ j := fun j => by
    unfold bnAlpha
    rw [abs_neg, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
    · simpa only [Real.norm_eq_abs] using (summable_nat_add_iff (j + 1)).2 hψ
    · simp only [Real.norm_eq_abs, hτ]
  have hτ0 : ∀ j, 0 ≤ τ j := fun j => tsum_nonneg fun _ => abs_nonneg _
  have hpart : ∀ J, ∑ j ∈ range J, τ j ≤ ∑' n : ℕ, (n : ℝ) * |ψ n| := by
    intro J
    have e : ∑ j ∈ range J, τ j = ∑' n, ∑ j ∈ range J, (if j < n then |ψ n| else 0) := by
      simp only [hτ, bn_tail_eq hψ]
      rw [Summable.tsum_finsetSum]
      intro j _
      exact hψ.of_nonneg_of_le (fun n => by split_ifs <;> simp) fun n => by split_ifs <;> simp
    rw [e]
    refine Summable.tsum_le_tsum (fun n => ?_) ?_ h
    · rw [← sum_filter]
      calc ∑ j ∈ (range J).filter (fun j => j < n), |ψ n|
          = (((range J).filter (fun j => j < n)).card : ℝ) * |ψ n| := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * |ψ n| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have : ((range J).filter (fun j => j < n)) ⊆ range n := fun j hj => by
              simp only [mem_filter, mem_range] at hj ⊢; exact hj.2
            exact_mod_cast (card_le_card this).trans (card_range n).le
    · exact h.of_nonneg_of_le (fun n => sum_nonneg fun j _ => by split_ifs <;> simp)
        fun n => by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have : ((range J).filter (fun j => j < n)) ⊆ range n := fun j hj => by
            simp only [mem_filter, mem_range] at hj ⊢; exact hj.2
          exact_mod_cast (card_le_card this).trans (card_range n).le
  have hsτ : Summable τ := summable_of_sum_range_le hτ0 hpart
  refine ⟨hsτ.of_nonneg_of_le (fun _ => abs_nonneg _) hα, ?_⟩
  exact (Summable.tsum_le_tsum hα (hsτ.of_nonneg_of_le (fun _ => abs_nonneg _) hα) hsτ).trans
    (Real.tsum_le_of_sum_range_le hτ0 hpart)

/-- Hayashi, (9.2.5), p. 564, coefficient form of `ψ(L) = ψ(1) + (1 − L)α(L)`:
`ψ_0 = ψ(1) + α_0` and `ψ_{j+1} = α_{j+1} − α_j`. -/
theorem eq_9_2_5 {ψ : ℕ → ℝ} (hψ : Summable ψ) :
    ψ 0 = psiOne ψ + bnAlpha ψ 0 ∧ ∀ j, ψ (j + 1) = bnAlpha ψ (j + 1) - bnAlpha ψ j := by
  refine ⟨?_, fun j => ?_⟩
  · unfold psiOne bnAlpha
    rw [hψ.tsum_eq_zero_add]
    ring
  · unfold bnAlpha
    have hs : Summable fun i => ψ (i + (j + 1)) := (summable_nat_add_iff (j + 1)).2 hψ
    rw [hs.tsum_eq_zero_add]
    have e : ∀ i, ψ (i + 1 + (j + 1)) = ψ (i + (j + 1 + 1)) := fun i => by
      congr 1; omega
    simp only [e, zero_add]
    ring

/-- The Beveridge–Nelson identity for a series: if `Σ ψ_j x_j`, `Σ α_j x_j` and
`Σ α_j x_{j+1}` converge, then `Σ_j ψ_j x_j = ψ(1) x_0 + Σ_j α_j x_j − Σ_j α_j x_{j+1}`. -/
theorem bn_series_eq {ψ : ℕ → ℝ} (hψ : Summable ψ) {x : ℕ → ℝ}
    (h1 : Summable fun j => ψ j * x j) (h2 : Summable fun j => bnAlpha ψ j * x j)
    (h3 : Summable fun j => bnAlpha ψ j * x (j + 1)) :
    ∑' j, ψ j * x j = psiOne ψ * x 0 + ∑' j, bnAlpha ψ j * x j -
      ∑' j, bnAlpha ψ j * x (j + 1) := by
  obtain ⟨h0, hs⟩ := eq_9_2_5 hψ
  rw [h1.tsum_eq_zero_add, h2.tsum_eq_zero_add]
  have e : ∀ j, ψ (j + 1) * x (j + 1) =
      bnAlpha ψ (j + 1) * x (j + 1) - bnAlpha ψ j * x (j + 1) := fun j => by rw [hs j]; ring
  simp only [e]
  rw [Summable.tsum_sub ((summable_nat_add_iff 1).2 h2) h3, h0]
  ring

/-- Hayashi, (9.2.6), p. 565, pointwise: `u_t = ψ(1) ε_t + η_t − η_{t−1}` with
`u = asFilt ψ ε`, `η = asFilt α ε`, wherever the three series converge. -/
theorem eq_9_2_6 {ψ : ℕ → ℝ} (hψ : Summable ψ) {Ω : Type*} (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω)
    (h1 : Summable fun j : ℕ => ψ j * ε (t - j) ω)
    (h2 : Summable fun j : ℕ => bnAlpha ψ j * ε (t - j) ω)
    (h3 : Summable fun j : ℕ => bnAlpha ψ j * ε (t - 1 - j) ω) :
    asFilt ψ ε t ω = psiOne ψ * ε t ω + asFilt (bnAlpha ψ) ε t ω -
      asFilt (bnAlpha ψ) ε (t - 1) ω := by
  have e : ∀ j : ℕ, ε (t - 1 - j) ω = ε (t - ((j + 1 : ℕ) : ℤ)) ω := fun j => by
    congr 1; push_cast; ring
  have h3' : Summable fun j : ℕ => bnAlpha ψ j * ε (t - ((j + 1 : ℕ) : ℤ)) ω := by
    simpa only [e] using h3
  have h := bn_series_eq hψ (x := fun j : ℕ => ε (t - j) ω) h1 h2 h3'
  unfold asFilt
  simp only [Nat.cast_zero, sub_zero] at h
  rw [h]
  congr 1
  exact tsum_congr fun j => by rw [e]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The three series of (9.2.6) converge absolutely almost surely when `ε` is strictly
stationary and integrable and `ψ` is one-summable. -/
theorem bn_summable_ae [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (hint : Integrable (ε 0) P) {ψ : ℕ → ℝ}
    (h : IsOneSummable ψ) :
    ∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun j : ℕ => ψ j * ε (t - j) ω) ∧
      Summable (fun j : ℕ => bnAlpha ψ j * ε (t - j) ω) := by
  rw [ae_all_iff]
  intro t
  filter_upwards [(theorem_14_3 hε hst hint (bn_abs_summable h)).1 t,
    (theorem_14_3 hε hst hint (exercise_9_7 h).1).1 t] with ω h1 h2
  exact ⟨h1.of_abs, h2.of_abs⟩

/-- Hayashi, (9.2.6), p. 565, almost surely: `u_t = ψ(1) ε_t + η_t − η_{t−1}` for every `t`. -/
theorem eq_9_2_6_ae [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (hint : Integrable (ε 0) P) {ψ : ℕ → ℝ}
    (h : IsOneSummable ψ) :
    ∀ᵐ ω ∂P, ∀ t : ℤ, asFilt ψ ε t ω = psiOne ψ * ε t ω + asFilt (bnAlpha ψ) ε t ω -
      asFilt (bnAlpha ψ) ε (t - 1) ω := by
  filter_upwards [bn_summable_ae hε hst hint h] with ω hω t
  exact eq_9_2_6 (bn_abs_summable h).of_abs ε t ω (hω t).1 (hω t).2 (hω (t - 1)).2

/-- **Proposition 9.1 (Beveridge–Nelson decomposition)** (Hayashi, p. 565): for a zero-mean
linear I(0) process `u = ψ(L)ε` with one-summable `ψ` and strictly stationary integrable `ε`,
almost surely, for every `t ≥ 0`,
`u_1 + ⋯ + u_t = ψ(1)(ε_1 + ⋯ + ε_t) + η_t − η_0` with `η_t = α(L) ε_t`. -/
theorem prop_9_1 [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (hint : Integrable (ε 0) P) {ψ : ℕ → ℝ}
    (h : IsOneSummable ψ) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω =
      psiOne ψ * ∑ s ∈ range t, ε ((s : ℤ) + 1) ω + asFilt (bnAlpha ψ) ε t ω -
        asFilt (bnAlpha ψ) ε 0 ω := by
  filter_upwards [eq_9_2_6_ae hε hst hint h] with ω hω t
  induction t with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, hω ((n : ℤ) + 1)]
    push_cast
    ring_nf

/-- Proposition 9.1: `η_t = α(L) ε_t` is strictly stationary and ergodic (Proposition 6.1(d),
F5's `theorem_14_6`, since `α` is absolutely summable by Analytical Exercise 7). -/
theorem prop_9_1_eta [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hint : Integrable (ε 0) P)
    {ψ : ℕ → ℝ} (h : IsOneSummable ψ) :
    IsStrictlyStationary P (asFilt (bnAlpha ψ) ε) ∧ IsErgodicProc P (asFilt (bnAlpha ψ) ε) :=
  (theorem_14_6 hε hst herg hint (exercise_9_7 h).1).2

/-- Hayashi, (9.2.7), p. 565: with `Δξ_t = δ + u_t`,
`ξ_t = δ t + ψ(1)(ε_1 + ⋯ + ε_t) + η_t + (ξ_0 − η_0)` almost surely. -/
theorem eq_9_2_7 [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (hint : Integrable (ε 0) P) {ψ : ℕ → ℝ}
    (h : IsOneSummable ψ) (δ : ℝ) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ t ω, ξ t ω = ξ 0 ω + δ * t + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, ξ t ω = δ * t + psiOne ψ * ∑ s ∈ range t, ε ((s : ℤ) + 1) ω +
      asFilt (bnAlpha ψ) ε t ω + (ξ 0 ω - asFilt (bnAlpha ψ) ε 0 ω) := by
  filter_upwards [prop_9_1 hε hst hint h] with ω hω t
  rw [hξ, hω]
  ring

/-! ### Review Questions 9.2.1 and 9.2.3 -/

/-- Hayashi, **Review Question 9.2.1** (p. 572), `ψ(L) = 1 + ψ₁L`: `ψ(1) = 1 + ψ₁`,
`α_0 = −ψ₁`, `α_j = 0` for `j ≥ 1`, and (9.2.5) holds. -/
theorem review_9_2_1_ma1 (ψ1 : ℝ) :
    let ψ : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then ψ1 else 0
    psiOne ψ = 1 + ψ1 ∧ bnAlpha ψ 0 = -ψ1 ∧ (∀ j, 1 ≤ j → bnAlpha ψ j = 0) ∧
      ψ 0 = psiOne ψ + bnAlpha ψ 0 ∧ ∀ j, ψ (j + 1) = bnAlpha ψ (j + 1) - bnAlpha ψ j := by
  intro ψ
  have hψs : Summable ψ := summable_of_ne_finset_zero (s := range 2) fun j hj => by
    simp only [mem_range, not_lt] at hj
    simp only [ψ, show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte]
  have h1 : psiOne ψ = 1 + ψ1 := by
    unfold psiOne
    rw [tsum_eq_sum (s := range 2) fun j hj => by
      simp only [mem_range, not_lt] at hj
      simp only [ψ, show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte]]
    simp [ψ, sum_range_succ]
  have hα : ∀ j, bnAlpha ψ j = if j = 0 then -ψ1 else 0 := fun j => by
    unfold bnAlpha
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      rw [tsum_eq_single 0 fun i hi => by simp [ψ, hi]]
      simp [ψ]
    · have hz : (fun i => ψ (i + (j + 1))) = fun _ => 0 := funext fun i => by
        simp [ψ, show i + (j + 1) ≠ 1 by omega]
      rw [hz, tsum_zero]
      simp [show j ≠ 0 by omega]
  obtain ⟨h5a, h5b⟩ := eq_9_2_5 hψs
  exact ⟨h1, by rw [hα]; simp, fun j hj => by rw [hα]; simp [show j ≠ 0 by omega], h5a, h5b⟩

/-- Hayashi, **Review Question 9.2.1** (p. 572), `ψ(L) = (1 − φL)⁻¹`, `|φ| < 1`:
`ψ(1) = 1/(1 − φ)` and `α_j = −φ^{j+1}/(1 − φ)`. -/
theorem review_9_2_1_ar1 {φ : ℝ} (hφ : |φ| < 1) :
    psiOne (fun j => φ ^ j) = 1 / (1 - φ) ∧
      ∀ j, bnAlpha (fun j => φ ^ j) j = -(φ ^ (j + 1) / (1 - φ)) := by
  have h1 : 1 - φ ≠ 0 := by linarith [le_abs_self φ]
  refine ⟨?_, fun j => ?_⟩
  · unfold psiOne
    rw [tsum_geometric_of_abs_lt_one hφ, one_div]
  · unfold bnAlpha
    simp only [pow_add]
    rw [tsum_mul_right, tsum_geometric_of_abs_lt_one hφ]
    field_simp

/-- Hayashi, **Review Question 9.2.3** (p. 572): for `u_t = ψ_0 ε_t − 2ε_{t−1} + ε_{t−2}`,
`α_0 = 1`, `α_1 = −1`, `α_j = 0` for `j ≥ 2`, so `α(1) = Σ_j α_j = 0` and the long-run variance
`σ² α(1)²` of the stationary component `η_t = ε_t − ε_{t−1}` is zero. -/
theorem review_9_2_3 (ψ0 : ℝ) :
    let ψ : ℕ → ℝ := fun j => if j = 0 then ψ0 else if j = 1 then -2 else if j = 2 then 1 else 0
    bnAlpha ψ 0 = 1 ∧ bnAlpha ψ 1 = -1 ∧ (∀ j, 2 ≤ j → bnAlpha ψ j = 0) ∧
      ∑' j, bnAlpha ψ j = 0 := by
  intro ψ
  have hz : ∀ i, 3 ≤ i → ψ i = 0 := fun i hi => by
    simp [ψ, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]
  have hα : ∀ j, bnAlpha ψ j = if j = 0 then 1 else if j = 1 then -1 else 0 := fun j => by
    unfold bnAlpha
    rw [tsum_eq_sum (s := range 2) fun i hi => by
      simp only [mem_range, not_lt] at hi; exact hz _ (by omega)]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with h | h | h
    · subst h; simp [ψ]; norm_num
    · subst h; simp [ψ]
    · rw [hz (j + 1) (by omega), hz (1 + (j + 1)) (by omega)]
      simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
  refine ⟨by rw [hα]; simp, by rw [hα]; simp, fun j hj => by
    rw [hα]; simp [show j ≠ 0 by omega, show j ≠ 1 by omega], ?_⟩
  rw [tsum_eq_sum (s := range 2) fun j hj => by
    simp only [mem_range, not_lt] at hj
    rw [hα]; simp [show j ≠ 0 by omega, show j ≠ 1 by omega]]
  simp [sum_range_succ, hα]

end Hayashi.UnitRoots
