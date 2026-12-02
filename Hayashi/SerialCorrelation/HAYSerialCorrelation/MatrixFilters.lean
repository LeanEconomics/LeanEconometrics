/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Multivariate filters and the VAR stability condition

Hayashi, *Econometrics* (2000), §6.3, pp. 388–389. A square multivariate filter
`A(L) = A₀ + A₁L + A₂L² + ⋯` is a formal power series with matrix coefficients
(`PowerSeries (Matrix (Fin r) (Fin r) R)`, a noncommutative ring).

* (6.3.5): the product of filters is the matrix convolution
  `D_j = A₀B_j + A₁B_{j−1} + ⋯ + A_jB₀` (`eq_6_3_5`).
* (6.3.6) and Review Question 6.3.2: if `A₀` is nonsingular, `A(L)` has an inverse, and inverses
  commute: `A(L)B(L) = I ⇔ B(L)A(L) = I` (`eq_6_3_6`, `mfilt_isUnit`).
* Review Question 6.3.3: matrix filters need not commute (`mfilt_not_comm`).
* Review Question 6.3.4 (the multivariate (6.1.15b)) and 6.3.5
  (`[A(L)B(L)]⁻¹ = B(L)⁻¹A(L)⁻¹`): `mfilt_solve`, `mfilt_mul_inv_rev`.
* (6.3.8) ⇔ (6.3.8′): all roots of `|I − Φ₁z − ⋯ − Φ_pz^p| = 0` lie outside the unit circle iff
  all roots of `|Iλ^p − Φ₁λ^{p−1} − ⋯ − Φ_p| = 0` lie inside (`eq_6_3_8`), and the bivariate
  VAR(1) example on p. 389 (`mfilt_var1_det`).
-/

namespace Hayashi.SerialCorrelation

open PowerSeries Matrix

variable {r : ℕ} {R : Type*} [CommRing R]

/-- Hayashi, **(6.3.5)**, p. 388: the coefficients of the product of two matrix filters are the
matrix convolution `D_j = Σ_{i=0}^{j} A_iB_{j−i}`. -/
theorem eq_6_3_5 (A B : PowerSeries (Matrix (Fin r) (Fin r) R)) (j : ℕ) :
    coeff j (A * B) = ∑ i ∈ Finset.range (j + 1), coeff i A * coeff (j - i) B := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a A * coeff b B)]

/-- Hayashi, p. 388: a square matrix filter with nonsingular leading coefficient `A₀` is
invertible. -/
theorem mfilt_isUnit {A : PowerSeries (Matrix (Fin r) (Fin r) R)}
    (hA : IsUnit (constantCoeff A).det) : IsUnit A :=
  isUnit_iff_constantCoeff.2 ((Matrix.isUnit_iff_isUnit_det _).2 hA)

/-- Hayashi, **(6.3.6)** and **Review Question 6.3.2** (pp. 388, 391): inverses of square matrix
filters commute: if `|A₀| ≠ 0`, then `A(L)B(L) = I ⇔ B(L)A(L) = I`. -/
theorem eq_6_3_6 {A B : PowerSeries (Matrix (Fin r) (Fin r) R)}
    (hA : IsUnit (constantCoeff A).det) : A * B = 1 ↔ B * A = 1 := by
  obtain ⟨u, hu⟩ := mfilt_isUnit hA
  subst hu
  rw [Units.mul_eq_one_iff_inv_eq, Units.mul_eq_one_iff_eq_inv, eq_comm]

/-- The first-degree matrix filter `I + ML`. -/
noncomputable def mfiltLin (M : Matrix (Fin 2) (Fin 2) ℝ) :
    PowerSeries (Matrix (Fin 2) (Fin 2) ℝ) :=
  PowerSeries.mk fun j => if j = 0 then 1 else if j = 1 then M else 0

/-- Hayashi, **Review Question 6.3.3** (p. 391): matrix filters need not commute:
`A(L) = I + A₁L`, `B(L) = I + B₁L` with `A₁B₁ ≠ B₁A₁` give `A(L)B(L) ≠ B(L)A(L)`
(here `A₁ = [[0, 1], [0, 0]]`, `B₁ = [[0, 0], [1, 0]]`; the `L²` coefficients are `A₁B₁` and
`B₁A₁`). -/
theorem mfilt_not_comm :
    mfiltLin !![0, 1; 0, 0] * mfiltLin !![0, 0; 1, 0] ≠
      mfiltLin !![0, 0; 1, 0] * mfiltLin !![0, 1; 0, 0] := by
  intro h
  have h2 := congrArg (coeff 2) h
  simp only [eq_6_3_5, mfiltLin, coeff_mk, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty] at h2
  have := congrFun (congrFun h2 0) 0
  simp at this

/-- Hayashi, **Review Question 6.3.4** (p. 391), the multivariate (6.1.15b): if `A₀` and `B₀`
are nonsingular, `A(L)B(L) = D(L) ⇔ B(L) = A(L)⁻¹D(L) ⇔ A(L) = D(L)B(L)⁻¹` (inverses as
units of the filter ring). -/
theorem mfilt_solve (u v : (PowerSeries (Matrix (Fin r) (Fin r) R))ˣ)
    (D : PowerSeries (Matrix (Fin r) (Fin r) R)) :
    ((u : PowerSeries (Matrix (Fin r) (Fin r) R)) * v = D ↔
        (v : PowerSeries (Matrix (Fin r) (Fin r) R)) = (↑u⁻¹ : PowerSeries _) * D) ∧
      ((u : PowerSeries (Matrix (Fin r) (Fin r) R)) * v = D ↔
        (u : PowerSeries (Matrix (Fin r) (Fin r) R)) = D * (↑v⁻¹ : PowerSeries _)) := by
  constructor
  · constructor
    · intro h
      rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
    · intro h
      rw [h, ← mul_assoc, Units.mul_inv, one_mul]
  · constructor
    · intro h
      rw [← h, mul_assoc, Units.mul_inv, mul_one]
    · intro h
      rw [h, mul_assoc, Units.inv_mul, mul_one]

/-- Hayashi, **Review Question 6.3.5** (p. 391): `[A(L)B(L)]⁻¹ = B(L)⁻¹A(L)⁻¹` when `A₀` and
`B₀` are nonsingular. -/
theorem mfilt_mul_inv_rev (u v : (PowerSeries (Matrix (Fin r) (Fin r) R))ˣ) :
    (u * v)⁻¹ = v⁻¹ * u⁻¹ :=
  mul_inv_rev u v

/-! ### The stability condition (6.3.8) ⇔ (6.3.8′) -/

/-- For `λ ≠ 0`: `Iλ^p − Σ_j Φ_jλ^{p−j} = λ^p(I − Σ_j Φ_j(λ⁻¹)^j)`. -/
theorem mfilt_reverse {p : ℕ} (Φ : ℕ → Matrix (Fin r) (Fin r) ℂ) {lam : ℂ} (hl : lam ≠ 0) :
    lam ^ p • (1 : Matrix (Fin r) (Fin r) ℂ) - ∑ j ∈ Finset.Icc 1 p, lam ^ (p - j) • Φ j =
      lam ^ p • (1 - ∑ j ∈ Finset.Icc 1 p, lam⁻¹ ^ j • Φ j) := by
  rw [smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjp : j ≤ p := (Finset.mem_Icc.1 hj).2
  rw [smul_smul, inv_pow, pow_sub₀ _ hl hjp]

/-- Hayashi, **(6.3.8) ⇔ (6.3.8′)**, p. 389: all roots of `|I − Φ₁z − ⋯ − Φ_pz^p| = 0` are
greater than `1` in absolute value iff all roots of `|Iλ^p − Φ₁λ^{p−1} − ⋯ − Φ_p| = 0` are less
than `1` in absolute value. -/
theorem eq_6_3_8 {p : ℕ} (Φ : ℕ → Matrix (Fin r) (Fin r) ℂ) :
    (∀ z : ℂ, (1 - ∑ j ∈ Finset.Icc 1 p, z ^ j • Φ j).det = 0 → 1 < ‖z‖) ↔
      (∀ lam : ℂ, (lam ^ p • (1 : Matrix (Fin r) (Fin r) ℂ) -
        ∑ j ∈ Finset.Icc 1 p, lam ^ (p - j) • Φ j).det = 0 → ‖lam‖ < 1) := by
  constructor
  · intro h lam hl
    by_contra hge
    have hne : lam ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hge
      exact hge one_pos
    rw [mfilt_reverse Φ hne, Matrix.det_smul] at hl
    have hdet : (1 - ∑ j ∈ Finset.Icc 1 p, lam⁻¹ ^ j • Φ j).det = 0 :=
      (mul_eq_zero.1 hl).resolve_left (pow_ne_zero _ (pow_ne_zero _ hne))
    have := h _ hdet
    rw [norm_inv] at this
    have h1 : 1 ≤ ‖lam‖ := not_lt.1 hge
    have : ‖lam‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  · intro h z hz
    have hne : z ≠ 0 := fun h0 => by
      rw [h0] at hz
      have : ∑ j ∈ Finset.Icc 1 p, (0 : ℂ) ^ j • Φ j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [zero_pow (by have := (Finset.mem_Icc.1 hj).1; omega), zero_smul]
      rw [this, sub_zero, Matrix.det_one] at hz
      exact one_ne_zero hz
    have hdet : ((z⁻¹) ^ p • (1 : Matrix (Fin r) (Fin r) ℂ) -
        ∑ j ∈ Finset.Icc 1 p, (z⁻¹) ^ (p - j) • Φ j).det = 0 := by
      rw [mfilt_reverse Φ (inv_ne_zero hne), Matrix.det_smul, inv_inv, hz, mul_zero]
    have := h _ hdet
    rw [norm_inv] at this
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hne
    rwa [inv_lt_one₀ hpos] at this

/-- Hayashi, p. 389: for the bivariate VAR(1), `|I − Φ₁z| = 1 − (φ₁₁ + φ₂₂)z +
(φ₁₁φ₂₂ − φ₂₁φ₁₂)z²`. -/
theorem mfilt_var1_det (f11 f12 f21 f22 z : R) :
    (1 - z • !![f11, f12; f21, f22] : Matrix (Fin 2) (Fin 2) R).det =
      1 - (f11 + f22) * z + (f11 * f22 - f21 * f12) * z ^ 2 := by
  rw [Matrix.det_fin_two]
  simp
  ring

end Hayashi.SerialCorrelation
