/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFInequalities.RealNumbers
import EMFMatrixAlgebra.Norms

/-!
# Inequalities for vectors

Hansen (2022), Appendix B.2, p. 980, with the proofs of §B.5, pp. 985–986.

Vectors are `a : ι → ℝ` over a finite index type; `‖a‖` is the Euclidean norm `vnorm` of F1
(`Econometrics.MatrixAlgebra.vnorm`), and `‖a‖_p = (∑ |aⱼ|^p)^{1/p}` is `vectorsPNorm p a`.

* `‖a‖ ≤ ∑ |aⱼ|` (`eq_B_9`, by `c_r` with `r = 1/2` as in the book).
* The `c₂` inequality `(a + b)'(a + b) ≤ 2a'a + 2b'b` (`eq_B_10`).
* Hölder `|a'b| ≤ ‖a‖_p ‖b‖_q` (`eq_B_11`), Schwarz `|a'b| ≤ ‖a‖‖b‖` (`eq_B_12`), Minkowski
  `‖a + b‖_p ≤ ‖a‖_p + ‖b‖_p` (`eq_B_13`), and the triangle inequality (`eq_B_14`, from (B.13)
  with `p = 2`).
-/

namespace Econometrics.Inequalities

open Finset Econometrics.MatrixAlgebra

variable {ι : Type*} [Fintype ι]

/-- Hansen, §B.2, p. 980: the `p`-norm `‖a‖_p = (∑ⱼ |aⱼ|^p)^{1/p}`. -/
noncomputable def vectorsPNorm (p : ℝ) (a : ι → ℝ) : ℝ := (∑ j, |a j| ^ p) ^ (1 / p)

/-- The Euclidean norm is the `2`-norm. -/
theorem vectors_vnorm_eq_pnorm (a : ι → ℝ) : vnorm a = vectorsPNorm 2 a := by
  rw [vnorm, vectorsPNorm, Real.sqrt_eq_rpow]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two, sq_abs, sq]

/-- Hansen, (B.9), p. 980, **triangle inequality**: `‖a‖ ≤ ∑ⱼ |aⱼ|` (proof: (B.5) with
`r = 1/2`). -/
theorem eq_B_9 (a : ι → ℝ) : vnorm a ≤ ∑ j, |a j| := by
  have h := eq_B_5 univ (fun j => a j ^ 2) (r := 1 / 2) (by norm_num) (by norm_num)
  have hsum : 0 ≤ ∑ j, a j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  rw [abs_of_nonneg hsum] at h
  calc vnorm a = (∑ j, a j ^ 2) ^ (1 / 2 : ℝ) := by
        rw [vnorm, Real.sqrt_eq_rpow]
        simp [dotProduct, sq]
    _ ≤ ∑ j, |a j ^ 2| ^ (1 / 2 : ℝ) := h
    _ = ∑ j, |a j| := by
        refine sum_congr rfl fun j _ => ?_
        rw [abs_of_nonneg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]

/-- Hansen, (B.10), p. 980, the **`c₂` inequality**: `(a + b)'(a + b) ≤ 2a'a + 2b'b`. -/
theorem eq_B_10 (a b : ι → ℝ) :
    (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  simp only [dotProduct, Pi.add_apply, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (a j - b j)]

/-- Hansen, (B.11), p. 980, **Hölder's inequality**: for conjugate `p, q > 1`,
`|a'b| ≤ ‖a‖_p ‖b‖_q`. -/
theorem eq_B_11 (a b : ι → ℝ) {p q : ℝ} (hpq : p.HolderConjugate q) :
    |a ⬝ᵥ b| ≤ vectorsPNorm p a * vectorsPNorm q b := by
  have h := Real.inner_le_Lp_mul_Lq univ (fun j => |a j|) (fun j => |b j|) hpq
  simp only [abs_abs] at h
  calc |a ⬝ᵥ b| ≤ ∑ j, |a j * b j| := eq_B_1 univ _
    _ = ∑ j, |a j| * |b j| := by simp [abs_mul]
    _ ≤ _ := h

/-- Hansen, (B.12), p. 980, **Schwarz inequality**: `|a'b| ≤ ‖a‖ ‖b‖`. -/
theorem eq_B_12 (a b : ι → ℝ) : |a ⬝ᵥ b| ≤ vnorm a * vnorm b := by
  rw [vectors_vnorm_eq_pnorm, vectors_vnorm_eq_pnorm]
  exact eq_B_11 a b Real.HolderConjugate.two_two

/-- Hansen, (B.13), p. 980, **Minkowski's inequality**: for `p ≥ 1`,
`‖a + b‖_p ≤ ‖a‖_p + ‖b‖_p`. -/
theorem eq_B_13 (a b : ι → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    vectorsPNorm p (a + b) ≤ vectorsPNorm p a + vectorsPNorm p b :=
  Real.Lp_add_le univ a b hp

/-- Hansen, (B.14), p. 980, **triangle inequality**: `‖a + b‖ ≤ ‖a‖ + ‖b‖` ((B.13) with
`p = 2`). -/
theorem eq_B_14 (a b : ι → ℝ) : vnorm (a + b) ≤ vnorm a + vnorm b := by
  simp only [vectors_vnorm_eq_pnorm]
  exact eq_B_13 a b one_le_two

end Econometrics.Inequalities
