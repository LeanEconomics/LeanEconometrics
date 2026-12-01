/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.HACKernels
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The Newey–West estimator is positive semidefinite (Hayashi §6.6, p. 409; Hansen §14.35,
p. 484)

Newey and West (1987): the kernel estimator with the Bartlett kernel is positive semidefinite
in every sample (Hayashi p. 409; Hansen p. 484, "`Ω̂_nw ≥ 0`"); the truncated-kernel estimator
need not be (Hayashi p. 409; Hansen's example `Ω̂₁ = γ̂(0)(1 + 2ρ̂(1))`, p. 484).

* `nw_double_sum_lag`: `Σ_{t,s<n} f(t,s) = Σ_t f(t,t) + Σ_{j=1}^{n−1} Σ_{t=j}^{n−1}
  (f(t, t−j) + f(t−j, t))`.
* `nw_window_count`: two indices `t, s` lie together in exactly `q − |t − s|` (truncated at `0`)
  of the length-`q` windows `{k − q + 1, …, k}`.
* `nw_quad_window`: `q Σ_t y_t² + 2 Σ_{j≥1} (q − j)₊ Σ_t y_t y_{t−j} = Σ_k (Σ_{t ∈ window k} y_t)²`.
* `nw_quad_hac`: the quadratic form of a kernel estimator,
  `x'Ŝx = n⁻¹ [Σ_t y_t² + 2 Σ_{j≥1} w_j Σ_{t≥j} y_t y_{t−j}]` with `y_t = x'ĝ_t`.
* `nw_quad_repr` (the Newey–West representation): with the Bartlett kernel and an integer
  bandwidth `q ≥ 1`, `x'Ŝx = (nq)⁻¹ Σ_k (Σ_{t ∈ window k} x'ĝ_t)²`, and `nw_posSemidef`:
  `Ŝ` is positive semidefinite (Hansen's `Ω̂_nw` is the case `q = M + 1`, `nw_posSemidef_hansen`).
* `nw_trunc_not_posSemidef`: for `n = 3`, `ĝ_t = (−1)^t` and `q = 1` the truncated-kernel
  estimator is `−1/3`; `nw_hansen_omega_one`: Hansen's `Ω̂₁ = γ̂(0)(1 + 2ρ̂(1))`, negative iff
  `ρ̂(1) < −1/2` (for `γ̂(0) > 0`).

**Departure.** The bandwidth `q` is a positive integer (as in Hansen, `q = M + 1`, and Hayashi's
example `q(n) = 3`).
-/

namespace Econometrics.ErgodicStationary

open Matrix Miao.StructuralEstimation

/-- Regrouping a double sum by lags: `Σ_{t,s<n} f(t,s) = Σ_t f(t,t) +
Σ_{j=1}^{n−1} Σ_{t=j}^{n−1} (f(t, t−j) + f(t−j, t))`. -/
theorem nw_double_sum_lag (f : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, f t s = ∑ t ∈ Finset.range n, f t t +
      ∑ j ∈ Finset.Ico 1 n, ∑ t ∈ Finset.Ico j n, (f t (t - j) + f (t - j) t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrefl : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.Ico 1 (n + 1), g (n - j) =
        ∑ s ∈ Finset.range n, g s := by
      intro g
      rw [Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega,
        ← Finset.sum_range_reflect g n]
      exact Finset.sum_congr rfl fun i hi => by
        have := Finset.mem_range.1 hi
        congr 1
        omega
    have hsplit : ∑ t ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), f t s =
        ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, f t s + ∑ t ∈ Finset.range n, f t n +
          ∑ s ∈ Finset.range n, f n s + f n n := by
      rw [Finset.sum_range_succ]
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
      ring
    have hinner : ∀ j ∈ Finset.Ico 1 (n + 1), ∑ t ∈ Finset.Ico j (n + 1),
        (f t (t - j) + f (t - j) t) = ∑ t ∈ Finset.Ico j n, (f t (t - j) + f (t - j) t) +
          (f n (n - j) + f (n - j) n) := by
      intro j hj
      exact Finset.sum_Ico_succ_top (by simp at hj; omega) _
    have hlast : ∑ t ∈ Finset.Ico n n, (f t (t - n) + f (t - n) t) = 0 := by simp
    rw [hsplit, ih, Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hrefl (f n), hrefl (fun s => f s n), Finset.sum_range_succ (fun t => f t t)]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp
    · rw [Finset.sum_Ico_succ_top hpos (fun j => ∑ t ∈ Finset.Ico j n,
        (f t (t - j) + f (t - j) t))]
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      ring

/-- Two indices `t, s < n` lie together in `q − |t − s|` (truncated at `0`) of the windows
`{k − q + 1, …, k}`, `k < n + q`. -/
theorem nw_window_count (n q t s : ℕ) (hs : s < n) :
    ∑ k ∈ Finset.range (n + q), ((if t ≤ k ∧ k < t + q then (1 : ℝ) else 0) *
      (if s ≤ k ∧ k < s + q then 1 else 0)) =
      ((q - (if s ≤ t then t - s else s - t) : ℕ) : ℝ) := by
  have e : ∀ k, ((if t ≤ k ∧ k < t + q then (1 : ℝ) else 0) *
      (if s ≤ k ∧ k < s + q then 1 else 0)) =
      if (t ≤ k ∧ k < t + q) ∧ (s ≤ k ∧ k < s + q) then 1 else 0 := by
    intro k
    split_ifs <;> simp_all
  simp_rw [e]
  rw [Finset.sum_boole]
  congr 1
  split_ifs with hst
  · have hset : Finset.filter (fun k => (t ≤ k ∧ k < t + q) ∧ (s ≤ k ∧ k < s + q))
        (Finset.range (n + q)) = Finset.Ico t (s + q) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, Nat.card_Ico]
    omega
  · have hset : Finset.filter (fun k => (t ≤ k ∧ k < t + q) ∧ (s ≤ k ∧ k < s + q))
        (Finset.range (n + q)) = Finset.Ico s (t + q) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, Nat.card_Ico]
    omega

/-- The Newey–West window identity:
`Σ_{k<n+q} (Σ_{t<n, t ≤ k < t+q} y_t)² = q Σ_t y_t² + 2 Σ_{j=1}^{n−1} (q − j)₊ Σ_{t=j}^{n−1}
y_t y_{t−j}`. -/
theorem nw_quad_window (y : ℕ → ℝ) (n q : ℕ) :
    ∑ k ∈ Finset.range (n + q),
      (∑ t ∈ Finset.range n, if t ≤ k ∧ k < t + q then y t else 0) ^ 2 =
      q * ∑ t ∈ Finset.range n, y t ^ 2 + 2 * ∑ j ∈ Finset.Ico 1 n,
        ((q - j : ℕ) : ℝ) * ∑ t ∈ Finset.Ico j n, y t * y (t - j) := by
  have e1 : ∀ k, (∑ t ∈ Finset.range n, if t ≤ k ∧ k < t + q then y t else 0) ^ 2 =
      ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n,
        ((if t ≤ k ∧ k < t + q then (1 : ℝ) else 0) * (if s ≤ k ∧ k < s + q then 1 else 0)) *
          (y t * y s) := by
    intro k
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ t ∈ Finset.range n, ∑ k ∈ Finset.range (n + q), ∑ s ∈ Finset.range n,
      ((if t ≤ k ∧ k < t + q then (1 : ℝ) else 0) * (if s ≤ k ∧ k < s + q then 1 else 0)) *
        (y t * y s) = ∑ s ∈ Finset.range n,
          ((q - (if s ≤ t then t - s else s - t) : ℕ) : ℝ) * (y t * y s) := by
    intro t _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← Finset.sum_mul, nw_window_count n q t s (Finset.mem_range.1 hs)]
  rw [Finset.sum_congr rfl e2, nw_double_sum_lag (fun t s =>
    ((q - (if s ≤ t then t - s else s - t) : ℕ) : ℝ) * (y t * y s)) n]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.sub_zero]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun t _ => by ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 := (Finset.mem_Ico.1 hj).1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hjt := (Finset.mem_Ico.1 ht).1
    have h1 : t - j ≤ t := Nat.sub_le t j
    have h2 : ¬ t ≤ t - j := by omega
    simp only [h1, h2, ↓reduceIte, show t - (t - j) = j by omega]
    ring

/-- `x'(ab')x = (x'a)(b'x)`. -/
theorem nw_quad_vecMulVec {K : ℕ} (x a b : Fin K → ℝ) :
    x ⬝ᵥ (vecMulVec a b *ᵥ x) = (x ⬝ᵥ a) * (b ⬝ᵥ x) := by
  rw [dotProduct, dotProduct, dotProduct, Finset.sum_mul_sum]
  simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `x'Γ̂_j x = n⁻¹ Σ_{t=j}^{n−1} (x'ĝ_t)(x'ĝ_{t−j})`. -/
theorem nw_quad_sampleAutocov {K : ℕ} (hs : ℕ → Fin K → ℝ) (n j : ℕ) (x : Fin K → ℝ) :
    x ⬝ᵥ (gm_sampleAutocov hs n j *ᵥ x) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico j n, (x ⬝ᵥ hs t) * (x ⬝ᵥ hs (t - j)) := by
  rw [gm_sampleAutocov, smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [nw_quad_vecMulVec, dotProduct_comm (hs (t - j))]

/-- `x'A'x = x'Ax`. -/
theorem nw_quad_transpose {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (x : Fin K → ℝ) :
    x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- The quadratic form of a kernel estimator: with `y_t = x'ĝ_t`,
`x'Ŝx = n⁻¹ [Σ_t y_t² + 2 Σ_{j=1}^{n−1} w_j Σ_{t=j}^{n−1} y_t y_{t−j}]`. -/
theorem nw_quad_hac {K : ℕ} (w : ℕ → ℝ) (hs : ℕ → Fin K → ℝ) (n : ℕ) (x : Fin K → ℝ) :
    x ⬝ᵥ (gm_hac w hs n *ᵥ x) = (n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, (x ⬝ᵥ hs t) ^ 2 +
      2 * ∑ j ∈ Finset.Ico 1 n, w j * ∑ t ∈ Finset.Ico j n, (x ⬝ᵥ hs t) * (x ⬝ᵥ hs (t - j))) := by
  rw [gm_hac, add_mulVec, dotProduct_add, nw_quad_sampleAutocov, sum_mulVec, dotProduct_sum]
  simp only [smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, nw_quad_transpose,
    nw_quad_sampleAutocov, smul_eq_mul, Nat.sub_zero]
  have e : ∀ j ∈ Finset.Ico 1 n, w j * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico j n,
      (x ⬝ᵥ hs t) * (x ⬝ᵥ hs (t - j)) + (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico j n,
      (x ⬝ᵥ hs t) * (x ⬝ᵥ hs (t - j))) = (n : ℝ)⁻¹ * (2 * (w j * ∑ t ∈ Finset.Ico j n,
      (x ⬝ᵥ hs t) * (x ⬝ᵥ hs (t - j)))) := fun j _ => by ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← Finset.mul_sum, Finset.range_eq_Ico, ← mul_add]
  congr 2
  exact Finset.sum_congr rfl fun t _ => by ring

/-- With an integer bandwidth `q ≥ 1`, `q · k_Bartlett(j/q) = (q − j)₊`. -/
theorem nw_bartlett_mul (q j : ℕ) (hq : 0 < q) :
    (q : ℝ) * hacBartlett ((j : ℝ) / q) = ((q - j : ℕ) : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold hacBartlett gm_bartlett
  rw [abs_of_nonneg (by positivity)]
  split_ifs with h
  · have hjq : j ≤ q := by
      have : (j : ℝ) ≤ q := by rwa [div_le_one hq'] at h
      exact_mod_cast this
    rw [Nat.cast_sub hjq]
    field_simp
  · have hjq : q < j := by
      have : (q : ℝ) < j := by rw [not_le, one_lt_div hq'] at h; exact h
      exact_mod_cast this
    rw [Nat.sub_eq_zero_of_le hjq.le]
    simp

/-- The Newey–West representation (Newey and West 1987; Hayashi p. 409): with the Bartlett
kernel and an integer bandwidth `q ≥ 1`,
`x'Ŝx = (nq)⁻¹ Σ_{k<n+q} (Σ_{t<n, t ≤ k < t+q} x'ĝ_t)²`. -/
theorem nw_quad_repr {K : ℕ} (q : ℕ) (hq : 0 < q) (hs : ℕ → Fin K → ℝ) (n : ℕ)
    (x : Fin K → ℝ) :
    x ⬝ᵥ (hacEst hacBartlett q hs n *ᵥ x) = ((n : ℝ) * q)⁻¹ * ∑ k ∈ Finset.range (n + q),
      (∑ t ∈ Finset.range n, if t ≤ k ∧ k < t + q then x ⬝ᵥ hs t else 0) ^ 2 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [hacEst, nw_quad_hac, nw_quad_window (fun t => x ⬝ᵥ hs t) n q, mul_inv, mul_assoc]
  congr 1
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hq', one_mul]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← nw_bartlett_mul q j hq]
  field_simp

/-- **Newey and West (1987)** (Hayashi p. 409; Hansen p. 484): the Bartlett-kernel estimator
`Ŝ = Σ_{|j|<n} k(j/q) Γ̂_j` is positive semidefinite in every sample (integer `q ≥ 1`). -/
theorem nw_posSemidef {K : ℕ} (q : ℕ) (hq : 0 < q) (hs : ℕ → Fin K → ℝ) (n : ℕ) :
    (hacEst hacBartlett q hs n).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact gm_hac_isSymm _ _ _
  · rw [star_trivial, nw_quad_repr q hq hs n x]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => sq_nonneg _)

/-- Hansen, p. 484 (`Ω̂_nw ≥ 0`): the Newey–West estimator (14.50) with lag truncation `M` is
positive semidefinite. -/
theorem nw_posSemidef_hansen {K : ℕ} (M : ℕ) (hs : ℕ → Fin K → ℝ) (n : ℕ) :
    (hacEst hacBartlett (M + 1 : ℕ) hs n).PosSemidef :=
  nw_posSemidef (M + 1) (Nat.succ_pos M) hs n

/-- Hayashi, p. 409 ("this truncated kernel-based `Ŝ` is not guaranteed to be positive
semidefinite"): for `n = 3` observations `ĝ_t = (−1)^t` and `q = 1`,
`Ŝ = Γ̂₀ + 2Γ̂₁ = 1 − 4/3 = −1/3`, so `Ŝ` is not positive semidefinite. -/
theorem nw_trunc_not_posSemidef :
    hacEst hacTrunc 1 (fun t (_ : Fin 1) => (-1 : ℝ) ^ t) 3 0 0 = -1 / 3 ∧
      ¬ (hacEst hacTrunc 1 (fun t (_ : Fin 1) => (-1 : ℝ) ^ t) 3).PosSemidef := by
  have hval : hacEst hacTrunc 1 (fun t (_ : Fin 1) => (-1 : ℝ) ^ t) 3 0 0 = -1 / 3 := by
    have h := eq_6_6_4 (fun t (_ : Fin 1) => (-1 : ℝ) ^ t) 3 1 one_pos
    rw [Nat.cast_one] at h
    rw [h]
    simp only [gm_sampleAutocov, Matrix.add_apply, Matrix.transpose_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul]
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton,
      show Finset.Ico 0 3 = {0, 1, 2} by decide, show Finset.Ico 1 3 = {1, 2} by decide]
    norm_num
  refine ⟨hval, fun h => ?_⟩
  have := h.diag_nonneg (i := 0)
  rw [hval] at this
  norm_num at this

/-- Hansen, p. 484: for scalar `u_t` and `M = 1`, `Ω̂₁ = γ̂(0)(1 + 2ρ̂(1))` with
`ρ̂(1) = γ̂(1)/γ̂(0)`, which is negative exactly when `ρ̂(1) < −1/2` (for `γ̂(0) > 0`). -/
theorem nw_hansen_omega_one (hs : ℕ → Fin 1 → ℝ) (n : ℕ)
    (h0 : 0 < gm_sampleAutocov hs n 0 0 0) :
    hacEst hacTrunc 1 hs n 0 0 = gm_sampleAutocov hs n 0 0 0 *
        (1 + 2 * (gm_sampleAutocov hs n 1 0 0 / gm_sampleAutocov hs n 0 0 0)) ∧
      (hacEst hacTrunc 1 hs n 0 0 < 0 ↔
        gm_sampleAutocov hs n 1 0 0 / gm_sampleAutocov hs n 0 0 0 < -1 / 2) := by
  have h := eq_6_6_4 hs n 1 one_pos
  rw [Nat.cast_one] at h
  have hval : hacEst hacTrunc 1 hs n 0 0 = gm_sampleAutocov hs n 0 0 0 +
      2 * gm_sampleAutocov hs n 1 0 0 := by
    rw [h, show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton]
    simp only [Matrix.add_apply, Matrix.transpose_apply]
    ring
  have hne := h0.ne'
  refine ⟨by rw [hval]; field_simp, ?_⟩
  rw [hval, div_lt_iff₀ h0]
  constructor <;> intro hh <;> linarith

end Econometrics.ErgodicStationary
