/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.Jensen

/-!
# Inequalities for real numbers

Hansen (2022), Appendix B.1, pp. 979–980, with the proofs of §B.5, p. 985.

* The triangle inequality `|∑ xⱼ| ≤ ∑ |xⱼ|` (`eq_B_1`), with the book's two-term step
  (`realnum_abs_add_le`).
* Jensen's inequality for finite weighted means, convex and concave (`eq_B_2`,
  `eq_B_2_concave`), and its equal-weight form (`eq_B_3`, `eq_B_3_concave`).
* The weighted geometric–arithmetic mean inequality (`eq_B_4`).
* Norm monotonicity `(∑ |xⱼ|^s)^{1/s} ≤ (∑ |xⱼ|^t)^{1/t}` for `0 < t ≤ s` (`eq_B_8`), proved
  by normalising to `∑ |yⱼ|^t = 1`; the book defers the proof to *Probability and Statistics
  for Economists*.
* Loève's `c_r` inequalities: `|∑ xⱼ|^r ≤ ∑ |xⱼ|^r` for `0 < r ≤ 1` (`eq_B_5`, from (B.8)),
  `|∑ xⱼ|^r ≤ m^{r-1} ∑ |xⱼ|^r` for `r ≥ 1` (`eq_B_6`), and the two-term form with
  `C_r = max(1, 2^{r-1})` (`eq_B_7`).
-/

namespace Econometrics.Inequalities

open Finset

/-- Hansen, proof of (B.1), p. 985: the case `m = 2`, from `-|xⱼ| ≤ xⱼ ≤ |xⱼ|`. -/
theorem realnum_abs_add_le (x₁ x₂ : ℝ) : |x₁ + x₂| ≤ |x₁| + |x₂| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le x₁, le_abs_self x₁, neg_abs_le x₂, le_abs_self x₂]

/-- Hansen, (B.1), p. 979, **triangle inequality**: `|∑ⱼ xⱼ| ≤ ∑ⱼ |xⱼ|` (the book applies the
two-term case `m - 1` times; here by induction over the index set). -/
theorem eq_B_1 {ι : Type*} (s : Finset ι) (x : ι → ℝ) : |∑ j ∈ s, x j| ≤ ∑ j ∈ s, |x j| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (realnum_abs_add_le _ _).trans (add_le_add le_rfl ih)

/-- Hansen, (B.2), p. 979, **Jensen's inequality**: for convex `g : ℝ → ℝ`, nonnegative weights
summing to one and any reals, `g(∑ aⱼxⱼ) ≤ ∑ aⱼ g(xⱼ)`. -/
theorem eq_B_2 {ι : Type*} (s : Finset ι) {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (a x : ι → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∑ j ∈ s, a j = 1) :
    g (∑ j ∈ s, a j * x j) ≤ ∑ j ∈ s, a j * g (x j) := by
  simpa [smul_eq_mul] using hg.map_sum_le ha ha1 (fun j _ => Set.mem_univ (x j))

/-- Hansen, (B.2), p. 979: for concave `g` the inequality is reversed. -/
theorem eq_B_2_concave {ι : Type*} (s : Finset ι) {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g)
    (a x : ι → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∑ j ∈ s, a j = 1) :
    ∑ j ∈ s, a j * g (x j) ≤ g (∑ j ∈ s, a j * x j) := by
  simpa [smul_eq_mul] using hg.le_map_sum ha ha1 (fun j _ => Set.mem_univ (x j))

/-- Hansen, (B.3), p. 979: Jensen's inequality with equal weights `aⱼ = 1/m`,
`g(m⁻¹ ∑ xⱼ) ≤ m⁻¹ ∑ g(xⱼ)`. -/
theorem eq_B_3 {m : ℕ} (hm : 0 < m) {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (x : Fin m → ℝ) :
    g ((m : ℝ)⁻¹ * ∑ j, x j) ≤ (m : ℝ)⁻¹ * ∑ j, g (x j) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h := eq_B_2 univ hg (fun _ => (m : ℝ)⁻¹) x (fun _ _ => by positivity)
    (by simp [hm'])
  simpa [mul_sum] using h

/-- Hansen, (B.3), p. 979: the equal-weight form for concave `g`. -/
theorem eq_B_3_concave {m : ℕ} (hm : 0 < m) {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g)
    (x : Fin m → ℝ) : (m : ℝ)⁻¹ * ∑ j, g (x j) ≤ g ((m : ℝ)⁻¹ * ∑ j, x j) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h := eq_B_2_concave univ hg (fun _ => (m : ℝ)⁻¹) x (fun _ _ => by positivity)
    (by simp [hm'])
  simpa [mul_sum] using h

/-- Hansen, (B.4), p. 979, **geometric mean inequality**: for nonnegative weights summing to one
and nonnegative `xⱼ`, `∏ xⱼ^{aⱼ} ≤ ∑ aⱼ xⱼ`. -/
theorem eq_B_4 {ι : Type*} (s : Finset ι) (a x : ι → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j)
    (ha1 : ∑ j ∈ s, a j = 1) (hx : ∀ j ∈ s, 0 ≤ x j) :
    ∏ j ∈ s, x j ^ a j ≤ ∑ j ∈ s, a j * x j :=
  Real.geom_mean_le_arith_mean_weighted s a x ha ha1 hx

/-- Norm monotonicity, normalised form: if `∑ |yⱼ|^t = 1` and `0 < t ≤ s` then
`∑ |yⱼ|^s ≤ 1`. -/
theorem realnum_sum_rpow_le_one {ι : Type*} (S : Finset ι) (y : ι → ℝ) {t s : ℝ} (ht : 0 < t)
    (hts : t ≤ s) (h1 : ∑ j ∈ S, |y j| ^ t = 1) : ∑ j ∈ S, |y j| ^ s ≤ 1 := by
  rw [← h1]
  refine sum_le_sum fun j hj => ?_
  have hle : |y j| ^ t ≤ 1 := by
    rw [← h1]
    exact single_le_sum (f := fun j => |y j| ^ t) (fun i _ => by positivity) hj
  have hy1 : |y j| ≤ 1 := by
    by_contra hcon
    have := Real.one_lt_rpow (not_le.mp hcon) ht
    linarith
  exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hy1 ht.le hts

/-- Hansen, (B.8), p. 980, **norm monotonicity**: for `0 < t ≤ s` and any reals,
`(∑ |xⱼ|^s)^{1/s} ≤ (∑ |xⱼ|^t)^{1/t}`. (The book's proof is deferred to *Probability and
Statistics for Economists*, Theorem 2.15; here: normalise so that `∑ |yⱼ|^t = 1`.) -/
theorem eq_B_8 {ι : Type*} (S : Finset ι) (x : ι → ℝ) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    (∑ j ∈ S, |x j| ^ s) ^ (1 / s) ≤ (∑ j ∈ S, |x j| ^ t) ^ (1 / t) := by
  have hs : 0 < s := ht.trans_le hts
  set N := (∑ j ∈ S, |x j| ^ t) ^ (1 / t) with hN
  have hT0 : 0 ≤ ∑ j ∈ S, |x j| ^ t := sum_nonneg fun j _ => by positivity
  rcases hT0.eq_or_lt with hT | hT
  · -- all `xⱼ = 0`
    have hx : ∀ j ∈ S, x j = 0 := by
      intro j hj
      have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hT.symm j hj
      have := (Real.rpow_eq_zero (abs_nonneg _) ht.ne').1 h0
      exact abs_eq_zero.1 this
    have hS : ∑ j ∈ S, |x j| ^ s = 0 :=
      sum_eq_zero fun j hj => by rw [hx j hj, abs_zero, Real.zero_rpow hs.ne']
    rw [hS, Real.zero_rpow (by positivity)]
    positivity
  · have hNpos : 0 < N := Real.rpow_pos_of_pos hT _
    have hNt : N ^ t = ∑ j ∈ S, |x j| ^ t := by
      rw [hN, ← Real.rpow_mul hT.le, one_div_mul_cancel ht.ne', Real.rpow_one]
    set y : ι → ℝ := fun j => x j / N with hy
    have hya : ∀ j, |y j| = |x j| / N := fun j => by
      rw [hy, abs_div, abs_of_pos hNpos]
    have hyp : ∀ p : ℝ, ∀ j, |y j| ^ p = |x j| ^ p / N ^ p := fun p j => by
      rw [hya, Real.div_rpow (abs_nonneg _) hNpos.le]
    have h1 : ∑ j ∈ S, |y j| ^ t = 1 := by
      simp_rw [hyp t, ← sum_div, hNt]
      exact div_self hT.ne'
    have h2 := realnum_sum_rpow_le_one S y ht hts h1
    simp_rw [hyp s, ← sum_div] at h2
    have hNs : 0 < N ^ s := Real.rpow_pos_of_pos hNpos s
    rw [div_le_one hNs] at h2
    calc (∑ j ∈ S, |x j| ^ s) ^ (1 / s) ≤ (N ^ s) ^ (1 / s) :=
          Real.rpow_le_rpow (sum_nonneg fun j _ => by positivity) h2 (by positivity)
      _ = N := by rw [← Real.rpow_mul hNpos.le, mul_one_div_cancel hs.ne', Real.rpow_one]

/-- Hansen, (B.5), p. 979, **Loève's `c_r` inequality** for `0 < r ≤ 1`:
`|∑ xⱼ|^r ≤ ∑ |xⱼ|^r`. (Proof: the triangle inequality and (B.8) with `s = 1`, `t = r`.) -/
theorem eq_B_5 {ι : Type*} (S : Finset ι) (x : ι → ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    |∑ j ∈ S, x j| ^ r ≤ ∑ j ∈ S, |x j| ^ r := by
  have h8 := eq_B_8 S x hr hr1
  simp only [Real.rpow_one, div_one] at h8
  have hsum : 0 ≤ ∑ j ∈ S, |x j| ^ r := sum_nonneg fun j _ => by positivity
  calc |∑ j ∈ S, x j| ^ r ≤ (∑ j ∈ S, |x j|) ^ r :=
        Real.rpow_le_rpow (abs_nonneg _) (eq_B_1 S x) hr.le
    _ ≤ ((∑ j ∈ S, |x j| ^ r) ^ (1 / r)) ^ r :=
        Real.rpow_le_rpow (sum_nonneg fun j _ => abs_nonneg _) h8 hr.le
    _ = ∑ j ∈ S, |x j| ^ r := by
        rw [← Real.rpow_mul hsum, one_div_mul_cancel hr.ne', Real.rpow_one]

/-- Hansen, (B.6), p. 979, **Loève's `c_r` inequality** for `r ≥ 1`:
`|∑_{j=1}^m xⱼ|^r ≤ m^{r-1} ∑ |xⱼ|^r`. -/
theorem eq_B_6 {ι : Type*} (S : Finset ι) (x : ι → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    |∑ j ∈ S, x j| ^ r ≤ (S.card : ℝ) ^ (r - 1) * ∑ j ∈ S, |x j| ^ r :=
  (Real.rpow_le_rpow (abs_nonneg _) (eq_B_1 S x) (by linarith)).trans
    (Real.rpow_sum_le_const_mul_sum_rpow S x hr)

/-- Hansen, (B.7), p. 980: for `m = 2` and `r > 0`, `|a + b|^r ≤ C_r (|a|^r + |b|^r)` with
`C_r = max(1, 2^{r-1})`. -/
theorem eq_B_7 (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    |a + b| ^ r ≤ max 1 ((2 : ℝ) ^ (r - 1)) * (|a| ^ r + |b| ^ r) := by
  have hnn : 0 ≤ |a| ^ r + |b| ^ r := by positivity
  rcases le_total r 1 with h1 | h1
  · have h := eq_B_5 {0, 1} ![a, b] hr h1
    simp at h
    exact h.trans (le_mul_of_one_le_left hnn (le_max_left _ _))
  · have h := eq_B_6 {0, 1} ![a, b] h1
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)

end Econometrics.Inequalities
