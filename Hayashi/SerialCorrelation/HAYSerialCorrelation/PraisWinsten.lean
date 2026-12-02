/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The GLS transformation for AR(1) errors (Prais–Winsten)

Hayashi, *Econometrics* (2000), §6.7, p. 417, (6.7.13)–(6.7.14). For AR(1) errors
`ε_t = φε_{t−1} + η_t` with `|φ| < 1`, `Var(ε₁, …, ε_n) = σ²V` with
`V = (1 − φ²)⁻¹(φ^{|t−s|})` (`prwV`), and the matrix `C` of (6.7.13) (`prwC`: first row
`(√(1 − φ²), 0, …, 0)`, then rows `(…, −φ, 1, …)`).

* `C V C' = I` (`prw_CVCt`): the transformed errors `Cε` are white noise with variance `σ²`.
* Hence `C'C = V⁻¹` (`eq_6_7_13`), which is what the GLS argument of p. 416 needs.
  **Correction:** the text above (6.7.13) says "the square root, `C`, of `V⁻¹` (satisfying
  `C'C = V`)"; `C'C = V` is false (`prw_CtC_ne_V`: `n = 2`, `φ = 1/2`), the correct statement
  being `C'C = V⁻¹`, as on p. 416.
* (6.7.14): the transformed observations are `y₁√(1 − φ²)` and `y_t − φy_{t−1}` (`eq_6_7_14`).
-/

namespace Hayashi.SerialCorrelation

open Matrix

/-- The `ℕ`-indexed entries `φ^{|a−b|}/(1 − φ²)` of `V`. -/
noncomputable def prwVn (φ : ℝ) (a b : ℕ) : ℝ := φ ^ (a - b + (b - a)) / (1 - φ ^ 2)

/-- Hayashi, p. 417: the AR(1) autocovariance matrix (up to `σ²`),
`V = (1 − φ²)⁻¹(φ^{|t−s|})_{t,s}`. -/
noncomputable def prwV (n : ℕ) (φ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => prwVn φ i j

/-- Hayashi, **(6.7.13)**, p. 417: the transformation matrix `C`: `C₁₁ = √(1 − φ²)`,
`C_{tt} = 1` and `C_{t,t−1} = −φ` for `t ≥ 2`, all other entries `0`. -/
noncomputable def prwC (n : ℕ) (φ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (j : ℕ) = i then (if (i : ℕ) = 0 then √(1 - φ ^ 2) else 1)
    else if (j : ℕ) + 1 = i then -φ else 0

/-- The action of a row of `C` on an `ℕ`-indexed vector. -/
noncomputable def prwRow (φ : ℝ) (i : ℕ) (F : ℕ → ℝ) : ℝ :=
  if i = 0 then √(1 - φ ^ 2) * F 0 else F i - φ * F (i - 1)

/-- `Σ_j C_{ij} F_j` is the row action. -/
theorem prw_row_sum {n : ℕ} (φ : ℝ) (i : Fin n) (F : ℕ → ℝ) :
    ∑ j : Fin n, prwC n φ i j * F j = prwRow φ i F := by
  by_cases hi : (i : ℕ) = 0
  · rw [Finset.sum_eq_single i]
    · simp [prwC, prwRow, hi]
    · intro j _ hj
      have hj' : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      have hj1 : (j : ℕ) + 1 ≠ i := by omega
      simp [prwC, hj', hj1]
    · simp
  · set i' : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    have hne : i ≠ i' := fun h => by
      have := congrArg Fin.val h
      simp [i'] at this
      omega
    rw [Finset.sum_eq_add i i' hne]
    · simp [prwC, prwRow, hi, i']
      have h1 : ¬ ((i : ℕ) - 1 = i) := by omega
      have h2 : (i : ℕ) - 1 + 1 = i := by omega
      simp [h1, h2]
      ring
    · intro j _ hj
      have hj1 : (j : ℕ) ≠ i := fun h => hj.1 (Fin.ext h)
      have hj2 : (j : ℕ) + 1 ≠ i := fun h => hj.2 (Fin.ext (by simp [i']; omega))
      simp [prwC, hj1, hj2]
    · simp
    · simp

/-- The entries of `C V C'` as a double row action. -/
theorem prw_CVCt_apply {n : ℕ} (φ : ℝ) (i k : Fin n) :
    (prwC n φ * prwV n φ * (prwC n φ)ᵀ) i k =
      prwRow φ k fun b => prwRow φ i fun a => prwVn φ a b := by
  have hCV : ∀ l : Fin n, (prwC n φ * prwV n φ) i l = prwRow φ i fun a => prwVn φ a l :=
    fun l => by
      rw [Matrix.mul_apply]
      exact prw_row_sum φ i fun a => prwVn φ a l
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hCV]
  have := prw_row_sum φ k fun b => prwRow φ i fun a => prwVn φ a b
  rw [← this]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The key computation: `Σ_{a,b} C_{ia}V_{ab}C_{kb} = δ_{ik}`. -/
theorem prw_row_row {φ : ℝ} (hφ : |φ| < 1) (i k : ℕ) :
    (prwRow φ k fun b => prwRow φ i fun a => prwVn φ a b) = if i = k then 1 else 0 := by
  have hφ2 : 0 < 1 - φ ^ 2 := by nlinarith [abs_nonneg φ, sq_abs φ]
  have hs : √(1 - φ ^ 2) * √(1 - φ ^ 2) = 1 - φ ^ 2 := Real.mul_self_sqrt hφ2.le
  have hV : ∀ a b, prwVn φ a b = φ ^ (a - b + (b - a)) / (1 - φ ^ 2) := fun _ _ => rfl
  rcases Nat.eq_zero_or_pos i with rfl | hi <;> rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [prwRow, ↓reduceIte, hV]
    field_simp
    simp [Real.sq_sqrt hφ2.le]
  · have hk0 : k ≠ 0 := by omega
    simp only [prwRow, ↓reduceIte, hk0, hV]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.zero_sub, zero_add, Nat.sub_zero, add_tsub_cancel_right,
      show (0 : ℕ) ≠ m + 1 by omega, ↓reduceIte]
    field_simp
    ring
  · have hi0 : i ≠ 0 := by omega
    simp only [prwRow, ↓reduceIte, hi0, hV]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.zero_sub, add_zero, Nat.sub_zero, add_tsub_cancel_right]
    field_simp
    ring
  · have hi0 : i ≠ 0 := by omega
    have hk0 : k ≠ 0 := by omega
    simp only [prwRow, hi0, hk0, ↓reduceIte, hV]
    rcases lt_trichotomy i k with h | rfl | h
    · obtain ⟨d, rfl⟩ : ∃ d, k = i + (d + 1) := ⟨k - i - 1, by omega⟩
      have e1 : i - (i + (d + 1)) + (i + (d + 1) - i) = d + 1 := by omega
      have e2 : i - 1 - (i + (d + 1)) + (i + (d + 1) - (i - 1)) = d + 2 := by omega
      have e3 : i - (i + (d + 1) - 1) + (i + (d + 1) - 1 - i) = d := by omega
      have e4 : i - 1 - (i + (d + 1) - 1) + (i + (d + 1) - 1 - (i - 1)) = d + 1 := by omega
      rw [e1, e2, e3, e4, ite_eq_right_iff.2 (by omega)]
      field_simp
      ring
    · have e1 : i - i + (i - i) = 0 := by omega
      have e2 : i - 1 - i + (i - (i - 1)) = 1 := by omega
      have e3 : i - (i - 1) + (i - 1 - i) = 1 := by omega
      have e4 : i - 1 - (i - 1) + (i - 1 - (i - 1)) = 0 := by omega
      rw [e1, e2, e3, e4, ite_eq_left_iff.2 (fun h => absurd rfl h)]
      field_simp
      ring
    · obtain ⟨d, rfl⟩ : ∃ d, i = k + (d + 1) := ⟨i - k - 1, by omega⟩
      have e1 : k + (d + 1) - k + (k - (k + (d + 1))) = d + 1 := by omega
      have e2 : k + (d + 1) - 1 - k + (k - (k + (d + 1) - 1)) = d := by omega
      have e3 : k + (d + 1) - (k - 1) + (k - 1 - (k + (d + 1))) = d + 2 := by omega
      have e4 : k + (d + 1) - 1 - (k - 1) + (k - 1 - (k + (d + 1) - 1)) = d + 1 := by omega
      rw [e1, e2, e3, e4, ite_eq_right_iff.2 (by omega)]
      field_simp
      ring

/-- `C V C' = I`: the transformed AR(1) errors `Cε` have variance `σ²I` (p. 416). -/
theorem prw_CVCt (n : ℕ) {φ : ℝ} (hφ : |φ| < 1) : prwC n φ * prwV n φ * (prwC n φ)ᵀ = 1 := by
  ext i k
  rw [prw_CVCt_apply, prw_row_row hφ, Matrix.one_apply]
  simp [Fin.ext_iff]

/-- Hayashi, **(6.7.13)**, p. 417, corrected: `C` is a square root of `V⁻¹`, `C'C = V⁻¹` (the
text has `C'C = V`, see `prw_CtC_ne_V`). -/
theorem eq_6_7_13 (n : ℕ) {φ : ℝ} (hφ : |φ| < 1) : (prwC n φ)ᵀ * prwC n φ = (prwV n φ)⁻¹ := by
  have h := prw_CVCt n hφ
  have hdet : (prwC n φ).det * (prwV n φ).det * (prwC n φ).det = 1 := by
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hC : IsUnit (prwC n φ).det := isUnit_iff_ne_zero.2 fun h0 => by
    rw [h0, zero_mul, zero_mul] at hdet
    exact zero_ne_one hdet
  have hCt : IsUnit (prwC n φ)ᵀ.det := by rwa [Matrix.det_transpose]
  symm
  refine Matrix.inv_eq_left_inv ?_
  -- `C'C V = C'(C V C')C'⁻¹ = I`
  have e : (prwC n φ)ᵀ * prwC n φ * prwV n φ =
      (prwC n φ)ᵀ * (prwC n φ * prwV n φ * (prwC n φ)ᵀ) * ((prwC n φ)ᵀ)⁻¹ := by
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hCt, Matrix.mul_one]
  rw [h, Matrix.mul_one, Matrix.mul_nonsing_inv _ hCt] at e
  exact e

/-- Correction to p. 417: `C'C = V` is false in general: for `n = 2`, `φ = 1/2`,
`(C'C)₁₂ = −1/2` while `V₁₂ = 2/3`. -/
theorem prw_CtC_ne_V : (prwC 2 (1 / 2))ᵀ * prwC 2 (1 / 2) ≠ prwV 2 (1 / 2) := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, prwC, prwV, prwVn] at h01
  norm_num at h01

/-- Hayashi, **(6.7.14)**, p. 417: the `t`-th transformed observation is `y_t − φy_{t−1}` for
`t ≥ 2`, and `√(1 − φ²)y₁` for `t = 1`. -/
theorem eq_6_7_14 {n : ℕ} (φ : ℝ) (y : Fin n → ℝ) (t : Fin n) :
    (prwC n φ *ᵥ y) t = if (t : ℕ) = 0 then √(1 - φ ^ 2) * y t
      else y t - φ * y ⟨(t : ℕ) - 1, by omega⟩ := by
  set F : ℕ → ℝ := fun a => if h : a < n then y ⟨a, h⟩ else 0
  have hF : ∀ j : Fin n, y j = F j := fun j => by simp [F, j.2]
  have h := prw_row_sum φ t F
  simp only [← hF] at h
  rw [Matrix.mulVec, dotProduct, h, prwRow]
  split_ifs with ht
  · rw [hF t, ht]
  · rw [hF t, hF ⟨(t : ℕ) - 1, by omega⟩]

end Hayashi.SerialCorrelation
