/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import StructuralEstimation.GMLongRun
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Kernel estimators of the long-run variance (Hayashi §6.6, pp. 408–410; Hansen §14.35,
pp. 483–484)

The sample autocovariances `Γ̂_j = (1/n) Σ_{t=j+1}^n ĝ_t ĝ_{t−j}'` (Hayashi (6.6.3)) and the
kernel estimator `Ŝ = Σ_{j=−n+1}^{n−1} k(j/q(n)) Γ̂_j` (Hayashi (6.6.5)) are Miao's
`gm_sampleAutocov` and `gm_hac` (DynamicProgramming `StructuralEstimation`, Table 12.1), with
the data indexed `t = 0, …, n − 1` and the weights `w_j = k(j/q)`: `hacEst k q ĝ n`.

* Kernels: the truncated kernel (6.6.6) `hacTrunc`, the Bartlett kernel (6.6.7) `hacBartlett`
  (Miao's `gm_bartlett` at `|x|`) and the quadratic spectral kernel (6.6.9) `hacQS` (Miao's
  `gm_qs`, with `k(0) = 1`); each is even, equals `1` at `0`, tends to `1` at `0`, is bounded,
  and has `Σ_{0 ≤ i < N} |k(i/Q)| ≤ B Q` for `Q ≥ 1` (`hack_trunc_props`,
  `hack_bartlett_props`, `hack_qs_props`): the kernel conditions used for consistency in
  `HACConsistency`.
* `eq_6_6_5`: the one-sided form `Γ̂₀ + Σ_{j≥1} k(j/q)(Γ̂_j + Γ̂_j')` equals the two-sided sum
  `Σ_{|j|<n} k(j/q) Γ̂_j` with `Γ̂_{−j} = Γ̂_j'` for an even kernel with `k(0) = 1`.
* `eq_6_6_4`: with the truncated kernel and `q(n) = q`, `Ŝ = Γ̂₀ + Σ_{j=1}^q (Γ̂_j + Γ̂_j')`;
  `eq_14_49` is Hansen's `Ω̂_M` (the same estimator). `eq_6_6_8`: the Newey–West estimator with
  `q(n) = 3` is `Γ̂₀ + (2/3)(Γ̂₁ + Γ̂₁') + (1/3)(Γ̂₂ + Γ̂₂')`. `eq_14_50`: Hansen's Newey–West
  weights `1 − |ℓ|/(M + 1)` are the Bartlett kernel with `q = M + 1`.
* The QS kernel: `hack_qs_eq` (`k(x) = 3(sin m − m cos m)/m³`, `m = 6πx/5`),
  `hack_qs_abs_le` (`|k(x)| ≤ 12/(1 + x²)`), `hack_qs_tendsto` (continuity at `0`),
  `hack_qs_five_fourths` (`k(5/4) ≠ 0`) and `hack_qs_zero_gt_one` (a zero `x* ∈ [10/9, 5/4]`).

**Departures.** The QS formula (6.6.9) is undefined at `x = 0`; `k(0) = 1` (its limit) is
used. Hayashi's "`k(x) ≠ 0` for `|x| > 1` in the QS kernel" (p. 410) is false read literally:
the QS kernel has zeros beyond `1` (`hack_qs_zero_gt_one`); what is true and what the book
uses is that it does not vanish identically there (`hack_qs_five_fourths`).
-/

namespace Econometrics.ErgodicStationary

open Filter Topology Miao.StructuralEstimation

/-! ### The three kernels -/

/-- Hayashi, **(6.6.6)** (p. 409): the truncated kernel, `1` for `|x| ≤ 1`, `0` otherwise. -/
noncomputable def hacTrunc (x : ℝ) : ℝ := if |x| ≤ 1 then 1 else 0

/-- Hayashi, **(6.6.7)** (p. 409): the Bartlett kernel `1 − |x|` for `|x| ≤ 1`, `0` otherwise;
Miao's `gm_bartlett` (Table 12.1) evaluated at `|x|`. -/
noncomputable def hacBartlett (x : ℝ) : ℝ := gm_bartlett |x|

/-- Hayashi, **(6.6.9)** (p. 410): the quadratic spectral kernel
`k(x) = 25/(12π²x²) (sin(6πx/5)/(6πx/5) − cos(6πx/5))` (Miao's `gm_qs`), with `k(0) = 1`. -/
noncomputable def hacQS (x : ℝ) : ℝ := if x = 0 then 1 else gm_qs x

/-- Hayashi, (6.6.7): the Bartlett kernel in the book's form. -/
theorem eq_6_6_7 (x : ℝ) : hacBartlett x = if |x| ≤ 1 then 1 - |x| else 0 := rfl

/-- Hayashi, (6.6.9): away from `0` the QS kernel is the printed formula. -/
theorem eq_6_6_9 {x : ℝ} (hx : x ≠ 0) : hacQS x = 25 / (12 * Real.pi ^ 2 * x ^ 2) *
    (Real.sin (6 * Real.pi * x / 5) / (6 * Real.pi * x / 5) - Real.cos (6 * Real.pi * x / 5)) := by
  simp only [hacQS, hx, ↓reduceIte, gm_qs]

/-- The kernel estimator (Hayashi (6.6.5), Hansen (14.50) for the Bartlett kernel):
`Ŝ = Γ̂₀ + Σ_{j=1}^{n−1} k(j/q)(Γ̂_j + Γ̂_j')`, Miao's `gm_hac` with weights `k(j/q)`. -/
noncomputable def hacEst {K : ℕ} (k : ℝ → ℝ) (q : ℝ) (hs : ℕ → Fin K → ℝ) (n : ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  gm_hac (fun j => k (j / q)) hs n

/-! ### Kernel properties -/

/-- `Σ_{i<N} 1[i ≤ Q] ≤ Q + 1`. -/
theorem hack_count_le {Q : ℝ} (hQ : 0 ≤ Q) (N : ℕ) :
    ∑ i ∈ Finset.range N, (if (i : ℝ) ≤ Q then (1 : ℝ) else 0) ≤ Q + 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : Finset.filter (fun i : ℕ => (i : ℝ) ≤ Q) (Finset.range N) ⊆
      Finset.range (⌊Q⌋₊ + 1) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hi.2))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_range] at h1
  have h2 : ((Finset.filter (fun i : ℕ => (i : ℝ) ≤ Q) (Finset.range N)).card : ℝ) ≤
      ((⌊Q⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  linarith [Nat.floor_le hQ]

/-- A kernel bounded by `1[|x| ≤ 1]` on `x ≥ 0` has `Σ_{i<N} |k(i/Q)| ≤ 2Q` for `Q ≥ 1`. -/
theorem hack_sum_le_of_support {k : ℝ → ℝ} (hk : ∀ x, 0 ≤ x → |k x| ≤ if x ≤ 1 then 1 else 0)
    {Q : ℝ} (hQ : 1 ≤ Q) (N : ℕ) :
    ∑ i ∈ Finset.range N, |k (i / Q)| ≤ 2 * Q := by
  have hQ0 : 0 < Q := by linarith
  calc ∑ i ∈ Finset.range N, |k (i / Q)|
      ≤ ∑ i ∈ Finset.range N, (if (i : ℝ) ≤ Q then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (hk _ (by positivity)).trans (le_of_eq ?_)
        simp only [div_le_one hQ0]
    _ ≤ Q + 1 := hack_count_le hQ0.le N
    _ ≤ 2 * Q := by linarith

/-- The truncated kernel (6.6.6): even, `k(0) = 1`, `|k| ≤ 1`, `k → 1` at `0`, and
`Σ_{i<N} |k(i/Q)| ≤ 2Q` for `Q ≥ 1`. -/
theorem hack_trunc_props :
    (∀ x, hacTrunc (-x) = hacTrunc x) ∧ hacTrunc 0 = 1 ∧ (∀ x, |hacTrunc x| ≤ 2) ∧
      Tendsto hacTrunc (𝓝 0) (𝓝 1) ∧
      ∀ Q : ℝ, 1 ≤ Q → ∀ N, ∑ i ∈ Finset.range N, |hacTrunc (i / Q)| ≤ 2 * Q := by
  refine ⟨fun x => by simp [hacTrunc], by simp [hacTrunc], fun x => ?_, ?_, fun Q hQ N => ?_⟩
  · unfold hacTrunc
    split_ifs <;> norm_num
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    simp only [hacTrunc, hx.le, ↓reduceIte]
  · refine hack_sum_le_of_support (fun x hx => ?_) hQ N
    unfold hacTrunc
    rw [abs_of_nonneg hx]
    split_ifs <;> norm_num

/-- The Bartlett kernel (6.6.7): even, `k(0) = 1`, `|k| ≤ 1`, continuous (so `k → 1` at `0`),
and `Σ_{i<N} |k(i/Q)| ≤ 2Q` for `Q ≥ 1`. -/
theorem hack_bartlett_props :
    (∀ x, hacBartlett (-x) = hacBartlett x) ∧ hacBartlett 0 = 1 ∧
      (∀ x, |hacBartlett x| ≤ 2) ∧ Tendsto hacBartlett (𝓝 0) (𝓝 1) ∧
      ∀ Q : ℝ, 1 ≤ Q → ∀ N, ∑ i ∈ Finset.range N, |hacBartlett (i / Q)| ≤ 2 * Q := by
  have hmem : ∀ x, hacBartlett x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    gm_bartlett_mem_Icc (abs_nonneg x)
  refine ⟨fun x => by simp [hacBartlett], by simp [hacBartlett, gm_bartlett], fun x => ?_, ?_,
    fun Q hQ N => ?_⟩
  · rw [abs_of_nonneg (hmem x).1]
    linarith [(hmem x).2]
  · have hc : Continuous hacBartlett := gm_continuous_bartlett.comp continuous_abs
    have := hc.tendsto 0
    simpa [hacBartlett, gm_bartlett] using this
  · refine hack_sum_le_of_support (fun x hx => ?_) hQ N
    rw [abs_of_nonneg (hmem x).1]
    unfold hacBartlett gm_bartlett
    rw [abs_of_nonneg hx]
    split_ifs <;> linarith

/-! ### The quadratic spectral kernel -/

/-- The QS kernel in the variable `m = 6πx/5`: `k(x) = 3 (sin m − m cos m)/m³` (`x ≠ 0`). -/
theorem hack_qs_eq {x : ℝ} (hx : x ≠ 0) : hacQS x =
    3 * (Real.sin (6 * Real.pi * x / 5) - 6 * Real.pi * x / 5 * Real.cos (6 * Real.pi * x / 5)) /
      (6 * Real.pi * x / 5) ^ 3 := by
  rw [eq_6_6_9 hx]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- `|sin m − m cos m − m³/3| ≤ m⁴/16` for `|m| ≤ 1` (Taylor bounds `Real.sin_bound`,
`Real.cos_bound`). -/
theorem hack_sin_sub_mul_cos {m : ℝ} (hm : |m| ≤ 1) :
    |Real.sin m - m * Real.cos m - m ^ 3 / 3| ≤ |m| ^ 4 / 16 := by
  have h1 := Real.sin_bound hm
  have h2 := Real.cos_bound hm
  have e : Real.sin m - m * Real.cos m - m ^ 3 / 3 =
      (Real.sin m - (m - m ^ 3 / 6)) - m * (Real.cos m - (1 - m ^ 2 / 2)) := by ring
  have h5 : |m| ^ 5 ≤ |m| ^ 4 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hm
  rw [e]
  calc |(Real.sin m - (m - m ^ 3 / 6)) - m * (Real.cos m - (1 - m ^ 2 / 2))|
      ≤ |Real.sin m - (m - m ^ 3 / 6)| + |m| * |Real.cos m - (1 - m ^ 2 / 2)| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ |m| ^ 5 / 100 + |m| * (|m| ^ 4 * (5 / 96)) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg m))
    _ ≤ |m| ^ 4 / 16 := by nlinarith [pow_nonneg (abs_nonneg m) 4]

/-- Near `0` the QS kernel is within `(3/16)|m|` of `1`, `m = 6πx/5`. -/
theorem hack_qs_sub_one {x : ℝ} (hm : |6 * Real.pi * x / 5| ≤ 1) :
    |hacQS x - 1| ≤ 3 / 16 * |6 * Real.pi * x / 5| := by
  by_cases hx : x = 0
  · subst hx
    simp [hacQS]
  set m := 6 * Real.pi * x / 5 with hmdef
  have hm0 : m ≠ 0 := by
    rw [hmdef]
    have := Real.pi_pos
    positivity
  have hm3 : 0 < |m| ^ 3 := by positivity
  rw [hack_qs_eq hx]
  have e : 3 * (Real.sin m - m * Real.cos m) / m ^ 3 - 1 =
      3 * (Real.sin m - m * Real.cos m - m ^ 3 / 3) / m ^ 3 := by
    field_simp
  rw [e, abs_div, abs_mul, abs_pow, div_le_iff₀ hm3]
  have := hack_sin_sub_mul_cos hm
  calc |(3 : ℝ)| * |Real.sin m - m * Real.cos m - m ^ 3 / 3| ≤ 3 * (|m| ^ 4 / 16) := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    _ = 3 / 16 * |m| * |m| ^ 3 := by ring

/-- The QS kernel is continuous at `0` with `k(0) = 1`. -/
theorem hack_qs_tendsto : Tendsto hacQS (𝓝 0) (𝓝 1) := by
  have hc : 0 < 6 * Real.pi / 5 := by have := Real.pi_pos; positivity
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨min (1 / (6 * Real.pi / 5)) (ε / (6 * Real.pi / 5)), by positivity, fun x hx => ?_⟩
  rw [Real.dist_eq, sub_zero] at hx
  have hm : |6 * Real.pi * x / 5| = 6 * Real.pi / 5 * |x| := by
    rw [show 6 * Real.pi * x / 5 = 6 * Real.pi / 5 * x by ring, abs_mul, abs_of_pos hc]
  have h1 : 6 * Real.pi / 5 * |x| < 1 := by
    have := lt_of_lt_of_le hx (min_le_left _ _)
    rwa [lt_div_iff₀ hc, mul_comm] at this
  have h2 : 6 * Real.pi / 5 * |x| < ε := by
    have := lt_of_lt_of_le hx (min_le_right _ _)
    rwa [lt_div_iff₀ hc, mul_comm] at this
  rw [Real.dist_eq]
  have := hack_qs_sub_one (x := x) (by rw [hm]; exact h1.le)
  rw [hm] at this
  linarith

/-- The QS kernel is even. -/
theorem hack_qs_neg (x : ℝ) : hacQS (-x) = hacQS x := by
  by_cases hx : x = 0
  · subst hx
    simp
  rw [hack_qs_eq hx, hack_qs_eq (neg_ne_zero.2 hx)]
  have e : 6 * Real.pi * -x / 5 = -(6 * Real.pi * x / 5) := by ring
  rw [e, Real.sin_neg, Real.cos_neg]
  have hm : 6 * Real.pi * x / 5 ≠ 0 := by have := Real.pi_pos; positivity
  field_simp
  ring

/-- The QS kernel decays like `x⁻²`: `|k(x)| ≤ 12/(1 + x²)`. -/
theorem hack_qs_abs_le (x : ℝ) : |hacQS x| ≤ 12 / (1 + x ^ 2) := by
  have hpi3 := Real.pi_gt_three
  have hx2 : 0 < 1 + x ^ 2 := by positivity
  rw [le_div_iff₀ hx2]
  set m := 6 * Real.pi * x / 5 with hmdef
  have hmx : x ^ 2 ≤ m ^ 2 := by
    rw [hmdef, div_pow, mul_pow, mul_pow]
    have : (36 : ℝ) * 9 / 25 ≤ 6 ^ 2 * Real.pi ^ 2 / 5 ^ 2 := by nlinarith
    nlinarith [sq_nonneg x]
  by_cases hm : |m| ≤ 1
  · have h := hack_qs_sub_one hm
    have hk : |hacQS x| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (hacQS x) 1
      rw [abs_one] at this
      nlinarith [abs_nonneg m]
    have hx1 : x ^ 2 ≤ 1 := by
      have : m ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg m]
      linarith
    nlinarith [abs_nonneg (hacQS x)]
  · rw [not_le] at hm
    have hx : x ≠ 0 := by
      rintro rfl
      simp [hmdef] at hm
      linarith
    have hm0 : m ≠ 0 := by rintro h; rw [h, abs_zero] at hm; linarith
    have hm2 : 0 < m ^ 2 := by positivity
    rw [hack_qs_eq hx]
    have hnum : |Real.sin m - m * Real.cos m| ≤ 2 * |m| := by
      calc |Real.sin m - m * Real.cos m| ≤ |Real.sin m| + |m| * |Real.cos m| := by
            rw [← abs_mul]; exact abs_sub _ _
        _ ≤ 1 + |m| * 1 :=
            add_le_add (Real.abs_sin_le_one m)
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one m) (abs_nonneg m))
        _ ≤ 2 * |m| := by linarith
    have hk : |3 * (Real.sin m - m * Real.cos m) / m ^ 3| ≤ 6 / m ^ 2 := by
      rw [abs_div, abs_mul, abs_pow, div_le_div_iff₀ (by positivity) hm2]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3), ← sq_abs m]
      calc 3 * |Real.sin m - m * Real.cos m| * |m| ^ 2 ≤ 3 * (2 * |m|) * |m| ^ 2 := by
            gcongr
        _ = 6 * |m| ^ 3 := by ring
    have hm1 : 1 ≤ m ^ 2 := by rw [← sq_abs]; nlinarith
    calc |3 * (Real.sin m - m * Real.cos m) / m ^ 3| * (1 + x ^ 2)
        ≤ 6 / m ^ 2 * (1 + x ^ 2) := mul_le_mul_of_nonneg_right hk hx2.le
      _ ≤ 6 / m ^ 2 * (2 * m ^ 2) := by
          gcongr
          linarith
      _ = 12 := by field_simp; ring

/-- `Σ_{i<N} 1/(1 + (i/Q)²) ≤ 4Q` for `Q ≥ 1` (telescoping against `1/(Q + i) − 1/(Q + i + 1)`). -/
theorem hack_sum_inv_one_add_sq {Q : ℝ} (hQ : 1 ≤ Q) (N : ℕ) :
    ∑ i ∈ Finset.range N, 1 / (1 + ((i : ℝ) / Q) ^ 2) ≤ 4 * Q := by
  have hQ0 : 0 < Q := by linarith
  have hterm : ∀ i : ℕ, 1 / (1 + ((i : ℝ) / Q) ^ 2) ≤
      4 * Q ^ 2 * (1 / (Q + i) - 1 / (Q + (i + 1 : ℕ))) := by
    intro i
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have ha : 0 < Q + i := by linarith
    have hb : 0 < Q + (i + 1 : ℕ) := by push_cast; linarith
    have e : 1 / (Q + i) - 1 / (Q + (i + 1 : ℕ)) = 1 / ((Q + i) * (Q + i + 1)) := by
      push_cast
      field_simp
      ring
    rw [e]
    have e2 : 1 / (1 + ((i : ℝ) / Q) ^ 2) = Q ^ 2 / (Q ^ 2 + (i : ℝ) ^ 2) := by
      field_simp
    rw [e2, div_le_iff₀ (by positivity)]
    rw [show 4 * Q ^ 2 * (1 / ((Q + i) * (Q + i + 1))) * (Q ^ 2 + (i : ℝ) ^ 2) =
      Q ^ 2 * (4 * (Q ^ 2 + (i : ℝ) ^ 2) / ((Q + i) * (Q + i + 1))) by ring]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [one_le_div (by positivity)]
    nlinarith [sq_nonneg (Q - i)]
  calc ∑ i ∈ Finset.range N, 1 / (1 + ((i : ℝ) / Q) ^ 2)
      ≤ ∑ i ∈ Finset.range N, 4 * Q ^ 2 * (1 / (Q + i) - 1 / (Q + (i + 1 : ℕ))) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 4 * Q ^ 2 * (1 / (Q + (0 : ℕ)) - 1 / (Q + N)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i : ℕ => 1 / (Q + i))]
    _ ≤ 4 * Q := by
        have : 0 ≤ 1 / (Q + N) := by positivity
        rw [Nat.cast_zero, add_zero]
        have e : 4 * Q ^ 2 * (1 / Q) = 4 * Q := by field_simp
        nlinarith

/-- The QS kernel (6.6.9): even, `k(0) = 1`, `|k| ≤ 12`, `k → 1` at `0`, and
`Σ_{i<N} |k(i/Q)| ≤ 48 Q` for `Q ≥ 1`. -/
theorem hack_qs_props :
    (∀ x, hacQS (-x) = hacQS x) ∧ hacQS 0 = 1 ∧ (∀ x, |hacQS x| ≤ 48) ∧
      Tendsto hacQS (𝓝 0) (𝓝 1) ∧
      ∀ Q : ℝ, 1 ≤ Q → ∀ N, ∑ i ∈ Finset.range N, |hacQS (i / Q)| ≤ 48 * Q := by
  refine ⟨hack_qs_neg, by simp [hacQS], fun x => ?_, hack_qs_tendsto, fun Q hQ N => ?_⟩
  · refine (hack_qs_abs_le x).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg x]
  · calc ∑ i ∈ Finset.range N, |hacQS (i / Q)|
        ≤ ∑ i ∈ Finset.range N, 12 * (1 / (1 + ((i : ℝ) / Q) ^ 2)) :=
          Finset.sum_le_sum fun i _ => by
            rw [mul_one_div]; exact hack_qs_abs_le _
      _ = 12 * ∑ i ∈ Finset.range N, 1 / (1 + ((i : ℝ) / Q) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ 12 * (4 * Q) := by gcongr; exact hack_sum_inv_one_add_sq hQ N
      _ = 48 * Q := by ring

/-- Hayashi, p. 410 ("`k(x) ≠ 0` for `|x| > 1` in the QS kernel"), in the sense the book uses:
the QS kernel does not vanish beyond `1`; e.g. `k(5/4) ≠ 0`. -/
theorem hack_qs_five_fourths : hacQS (5 / 4) ≠ 0 := by
  rw [hack_qs_eq (by norm_num)]
  have e : 6 * Real.pi * (5 / 4 : ℝ) / 5 = 3 * Real.pi / 2 := by ring
  rw [e]
  have hs : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hc : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  rw [hs, hc]
  have := Real.pi_pos
  have : (3 * Real.pi / 2) ^ 3 ≠ 0 := by positivity
  field_simp
  norm_num

/-- Hayashi, p. 410, corrected: the literal claim "`k(x) ≠ 0` for `|x| > 1`" fails, since the
QS kernel has a zero `x* ∈ [10/9, 5/4]` (where `tan m = m`, `m = 6πx/5 ∈ [4π/3, 3π/2]`). -/
theorem hack_qs_zero_gt_one : ∃ x : ℝ, 1 < x ∧ x ≤ 5 / 4 ∧ hacQS x = 0 := by
  have hpi := Real.pi_pos
  set f : ℝ → ℝ := fun m => Real.sin m - m * Real.cos m with hf
  have hcont : ContinuousOn f (Set.Icc (4 * Real.pi / 3) (3 * Real.pi / 2)) :=
    (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
  have hab : 4 * Real.pi / 3 ≤ 3 * Real.pi / 2 := by linarith
  have fa : 0 ≤ f (4 * Real.pi / 3) := by
    have hs : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_three]
    have hc : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_three]
    simp only [hf, hs, hc]
    have h3 : √3 < 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [Real.pi_gt_three]
  have fb : f (3 * Real.pi / 2) ≤ 0 := by
    have hs : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have hc : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    simp only [hf, hs, hc]
    norm_num
  obtain ⟨m, ⟨hm1, hm2⟩, hm⟩ := intermediate_value_Icc' hab hcont ⟨fb, fa⟩
  refine ⟨5 * m / (6 * Real.pi), ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hx : 5 * m / (6 * Real.pi) ≠ 0 := by
      have : 0 < m := by nlinarith
      positivity
    rw [hack_qs_eq hx]
    have e : 6 * Real.pi * (5 * m / (6 * Real.pi)) / 5 = m := by field_simp
    rw [e]
    have : Real.sin m - m * Real.cos m = 0 := hm
    rw [this, mul_zero, zero_div]

/-! ### The estimators -/

/-- `Γ̂_j = 0` for `j ≥ n` (no products are available). -/
theorem hack_sampleAutocov_eq_zero {K : ℕ} (hs : ℕ → Fin K → ℝ) {n j : ℕ} (h : n ≤ j) :
    gm_sampleAutocov hs n j = 0 := by
  simp [gm_sampleAutocov, Finset.Ico_eq_empty_of_le h]

/-- A kernel estimator whose weights vanish beyond lag `q` only uses `Γ̂_1, …, Γ̂_q`. -/
theorem hack_hac_eq_of_support {K : ℕ} (w : ℕ → ℝ) (hs : ℕ → Fin K → ℝ) (n q : ℕ)
    (hw : ∀ j, q < j → w j = 0) :
    gm_hac w hs n = gm_sampleAutocov hs n 0 + ∑ j ∈ Finset.Ico 1 (q + 1),
      w j • (gm_sampleAutocov hs n j + (gm_sampleAutocov hs n j).transpose) := by
  unfold gm_hac
  congr 1
  have hz : ∀ j, (n ≤ j ∨ q < j) → w j • (gm_sampleAutocov hs n j +
      (gm_sampleAutocov hs n j).transpose) = 0 := by
    rintro j (h | h)
    · rw [hack_sampleAutocov_eq_zero hs h, Matrix.transpose_zero, add_zero, smul_zero]
    · rw [hw j h, zero_smul]
  rw [Finset.sum_subset (Finset.Ico_subset_Ico_right (le_max_left n (q + 1))) ?_,
    Finset.sum_subset (Finset.Ico_subset_Ico_right (le_max_right n (q + 1))) ?_]
  · intro j hj hj'
    simp only [Finset.mem_Ico, not_and, not_lt] at hj hj'
    exact hz j (Or.inr (by omega))
  · intro j hj hj'
    simp only [Finset.mem_Ico, not_and, not_lt] at hj hj'
    exact hz j (Or.inl (hj' hj.1))

/-- Hayashi, **(6.6.4)** (p. 408): with the truncated kernel and `q(n) = q`, the kernel
estimator is `Ŝ = Γ̂₀ + Σ_{j=1}^q (Γ̂_j + Γ̂_j')`. -/
theorem eq_6_6_4 {K : ℕ} (hs : ℕ → Fin K → ℝ) (n q : ℕ) (hq : 0 < q) :
    hacEst hacTrunc q hs n = gm_sampleAutocov hs n 0 + ∑ j ∈ Finset.Ico 1 (q + 1),
      (gm_sampleAutocov hs n j + (gm_sampleAutocov hs n j).transpose) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hw : ∀ j : ℕ, q < j → hacTrunc ((j : ℝ) / q) = 0 := by
    intro j hj
    have : (q : ℝ) < j := by exact_mod_cast hj
    have h1 : 1 < (j : ℝ) / q := by rw [one_lt_div hq']; exact this
    simp only [hacTrunc, abs_of_pos (lt_trans one_pos h1), not_le.2 h1, ↓reduceIte]
  rw [hacEst, hack_hac_eq_of_support _ hs n q hw]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : (j : ℝ) ≤ q := by exact_mod_cast (by simp at hj; omega : j ≤ q)
  have h1 : |(j : ℝ) / q| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hq']; exact hj'
  simp only [hacTrunc, h1, ↓reduceIte, one_smul]

/-- Hansen, **(14.49)** (p. 484): `Ω̂_M = Σ_{ℓ=−M}^{M} Γ̂(ℓ)` is the truncated-kernel estimator
with `q = M` (Hansen's `Γ̂(ℓ) = Γ̂_ℓ'` in Hayashi's orientation; the symmetric sum is the
same). -/
theorem eq_14_49 {K : ℕ} (hs : ℕ → Fin K → ℝ) (n M : ℕ) (hM : 0 < M) :
    hacEst hacTrunc M hs n = gm_sampleAutocov hs n 0 + ∑ l ∈ Finset.Ico 1 (M + 1),
      ((gm_sampleAutocov hs n l).transpose + gm_sampleAutocov hs n l) := by
  rw [eq_6_6_4 hs n M hM]
  simp only [add_comm (gm_sampleAutocov hs n _)]

/-- Hayashi, **(6.6.8)** (p. 409): the Newey–West estimator with `q(n) = 3` uses
autocovariances up to two lags: `Ŝ = Γ̂₀ + (2/3)(Γ̂₁ + Γ̂₁') + (1/3)(Γ̂₂ + Γ̂₂')`. -/
theorem eq_6_6_8 {K : ℕ} (hs : ℕ → Fin K → ℝ) (n : ℕ) :
    hacEst hacBartlett 3 hs n = gm_sampleAutocov hs n 0 +
      (2 / 3 : ℝ) • (gm_sampleAutocov hs n 1 + (gm_sampleAutocov hs n 1).transpose) +
      (1 / 3 : ℝ) • (gm_sampleAutocov hs n 2 + (gm_sampleAutocov hs n 2).transpose) := by
  have hw : ∀ j : ℕ, 2 < j → hacBartlett ((j : ℕ) / ((3 : ℕ) : ℝ)) = 0 := by
    intro j hj
    have : (3 : ℝ) ≤ j := by exact_mod_cast hj
    unfold hacBartlett gm_bartlett
    rw [abs_of_nonneg (by positivity)]
    split_ifs with h
    · have : (j : ℝ) / ((3 : ℕ) : ℝ) = 1 :=
        le_antisymm h (by rw [le_div_iff₀ (by norm_num)]; push_cast; linarith)
      rw [this, sub_self]
    · rfl
  have := hack_hac_eq_of_support (fun j : ℕ => hacBartlett ((j : ℝ) / ((3 : ℕ) : ℝ))) hs n 2 hw
  rw [hacEst, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, this]
  rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by norm_num), add_assoc]
  congr 3 <;> norm_num [hacBartlett, gm_bartlett]

/-- Hansen, **(14.50)** (p. 484): the Newey–West weights `1 − |ℓ|/(M + 1)`, `|ℓ| ≤ M`, are the
Bartlett kernel at bandwidth `q = M + 1`, which vanishes for `|ℓ| ≥ M + 1`; so
`Ω̂_nw = Σ_{ℓ=−M}^{M} (1 − |ℓ|/(M+1)) Γ̂(ℓ)` is `hacEst hacBartlett (M + 1)`. -/
theorem eq_14_50 {K : ℕ} (hs : ℕ → Fin K → ℝ) (n M : ℕ) :
    hacEst hacBartlett (M + 1 : ℕ) hs n = gm_sampleAutocov hs n 0 + ∑ l ∈ Finset.Ico 1 (M + 1),
      (1 - (l : ℝ) / (M + 1)) • (gm_sampleAutocov hs n l + (gm_sampleAutocov hs n l).transpose) :=
  by
  have hM : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have hw : ∀ j : ℕ, M < j → hacBartlett ((j : ℝ) / ((M + 1 : ℕ) : ℝ)) = 0 := by
    intro j hj
    have : ((M + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
    unfold hacBartlett gm_bartlett
    rw [abs_of_nonneg (by positivity)]
    split_ifs with h
    · have : (j : ℝ) / ((M + 1 : ℕ) : ℝ) = 1 :=
        le_antisymm h (by rw [le_div_iff₀ hM]; linarith)
      rw [this, sub_self]
    · rfl
  rw [hacEst, hack_hac_eq_of_support _ hs n M hw]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : (l : ℝ) ≤ M + 1 := by exact_mod_cast (by simp at hl; omega : l ≤ M + 1)
  congr 1
  unfold hacBartlett gm_bartlett
  push_cast
  have h' : (l : ℝ) / (M + 1) ≤ 1 := (div_le_one (by positivity)).2 hl'
  rw [abs_of_nonneg (by positivity)]
  simp only [h', ↓reduceIte]

/-- `Σ_{j ∈ (−n, n)} f j = f 0 + Σ_{i=1}^{n−1} (f i + f (−i))` over the integers. -/
theorem hack_sum_Ioo_int {M : Type*} [AddCommMonoid M] (f : ℤ → M) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Ioo (-(n : ℤ)) n, f j = f 0 + ∑ i ∈ Finset.Ico 1 n, (f i + f (-(i : ℤ))) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show Finset.Ioo (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {0} by decide]
    simp
  | succ n hn ih =>
    have hset : Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (n : ℤ) (insert (-(n : ℤ)) (Finset.Ioo (-(n : ℤ)) n)) := by
      ext j
      simp only [Finset.mem_Ioo, Finset.mem_insert]
      push_cast
      omega
    have h1 : (n : ℤ) ∉ insert (-(n : ℤ)) (Finset.Ioo (-(n : ℤ)) n) := by
      simp only [Finset.mem_insert, Finset.mem_Ioo]
      omega
    have h2 : -(n : ℤ) ∉ Finset.Ioo (-(n : ℤ)) n := by
      simp only [Finset.mem_Ioo]
      omega
    rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_Ico_succ_top hn]
    abel

/-- `Γ̂_j` for `j ∈ ℤ`, with `Γ̂_{−j} = Γ̂_j'` (Hayashi, p. 408, "recall: `Γ̂_{−j} = Γ̂_j'`"). -/
noncomputable def hacGammaInt {K : ℕ} (hs : ℕ → Fin K → ℝ) (n : ℕ) (j : ℤ) :
    Matrix (Fin K) (Fin K) ℝ :=
  if 0 ≤ j then gm_sampleAutocov hs n j.toNat else (gm_sampleAutocov hs n (-j).toNat).transpose

/-- Hayashi, **(6.6.5)** (p. 408): for an even kernel with `k(0) = 1`, the kernel estimator is
the two-sided weighted sum `Ŝ = Σ_{j=−n+1}^{n−1} k(j/q(n)) Γ̂_j`. -/
theorem eq_6_6_5 {K : ℕ} {k : ℝ → ℝ} (hk : ∀ x, k (-x) = k x) (hk0 : k 0 = 1) (q : ℝ)
    (hs : ℕ → Fin K → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    hacEst k q hs n = ∑ j ∈ Finset.Ioo (-(n : ℤ)) n, k (j / q) • hacGammaInt hs n j := by
  rw [hack_sum_Ioo_int _ n hn, hacEst, gm_hac]
  simp only [hacGammaInt, Int.cast_zero, zero_div, hk0, one_smul, le_refl, ↓reduceIte,
    Int.toNat_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have hneg : ¬ (0 ≤ -(i : ℤ)) := by omega
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hneg, neg_neg, Int.cast_neg,
    Int.cast_natCast, neg_div, hk, smul_add]

end Econometrics.ErgodicStationary
