/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Probability.Notation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Second moments of regressors (Hayashi Ch 7, pp. 465–469)

The identification arguments of Examples 7.8 and 7.9 and Review Questions 7.2.3–7.2.4 all rest on
one step: "`E(x_t x_t')` is nonsingular, so `x_t'β ≠ x_t'β₀` with positive probability if
`β ≠ β₀`" (Hayashi, pp. 465–466). This module proves it once.

* `ebasMxx P x` is the second-moment matrix `E(xx')` of a random vector `x` with square-integrable
  entries; `ebas_quad` is `h'E(xx')h = E[(x'h)²]` (Hayashi, p. 465).
* `ebas_measure_ne` (Hayashi, p. 466): if `E(xx')` is nonsingular and `h ≠ 0`, then
  `P{x'h ≠ 0} > 0`. Nonsingularity alone suffices (positive definiteness is not used).
* `ebas_integrable_dot`, `ebas_memLp_dot`: integrability of `x'h` and `(x'h)²`.
* `ebas_weighted_det` (Hayashi, p. 478, condition (5) of Example 7.11): with a positive weight
  `c`, `E[c xx']` is nonsingular when `E(xx')` is (`ebas_weighted_quad`:
  `h'E[c xx']h = E[c (x'h)²]`).
* `ebas_integral_mul_condExp`: if `E(g | 𝓜) = q` then `E[f g] = E[f q]` for `𝓜`-measurable `f`
  (the pull-out property and the law of total expectations, used for `E(y | x)` arguments).

Departure: vectors are `Fin p → ℝ` with the dot product, as in F6.
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory Matrix

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Hayashi, p. 465: the second-moment matrix `E(x_t x_t')` of a random vector `x`. -/
noncomputable def ebasMxx {p : ℕ} (P : Measure Ω) (x : Ω → Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => ∫ ω, x ω i * x ω j ∂P

/-- A linear combination `x'h` of square-integrable regressors is square integrable. -/
theorem ebas_memLp_dot {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (h : Fin p → ℝ) :
    MemLp (fun ω => x ω ⬝ᵥ h) 2 P := by
  have : (fun ω => x ω ⬝ᵥ h) = fun ω => ∑ i, x ω i * h i := by
    funext ω
    simp only [dotProduct]
  rw [this]
  exact memLp_finsetSum _ fun i _ => (hx i).mul_const (h i)

/-- `x_i x_j` is integrable for square-integrable regressors. -/
theorem ebas_integrable_mul {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (i j : Fin p) :
    Integrable (fun ω => x ω i * x ω j) P :=
  (hx i).integrable_mul (hx j)

/-- `(x'h)²` is integrable for square-integrable regressors. -/
theorem ebas_integrable_dot {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (h : Fin p → ℝ) :
    Integrable (fun ω => (x ω ⬝ᵥ h) ^ 2) P :=
  (ebas_memLp_dot hx h).integrable_sq

/-- `E(xx')h = E[x (x'h)]`, entry by entry. -/
theorem ebas_mulVec {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (h : Fin p → ℝ) (i : Fin p) :
    (ebasMxx P x *ᵥ h) i = ∫ ω, x ω i * (x ω ⬝ᵥ h) ∂P := by
  have hj : ∀ j, Integrable (fun ω => x ω i * (x ω j * h j)) P := fun j =>
    ((ebas_integrable_mul hx i j).mul_const (h j)).congr (ae_of_all _ fun ω => by ring)
  simp only [ebasMxx, mulVec, dotProduct, of_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hj j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_mul_const]
  congr 1
  funext ω
  ring

/-- The bilinear form of the second-moment matrix: `h'E(xx')h' = E[(x'h)(x'h')]`. -/
theorem ebas_bilin {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (h h' : Fin p → ℝ) :
    h ⬝ᵥ (ebasMxx P x *ᵥ h') = ∫ ω, (x ω ⬝ᵥ h) * (x ω ⬝ᵥ h') ∂P := by
  have hi : ∀ i, Integrable (fun ω => x ω i * (x ω ⬝ᵥ h')) P := fun i =>
    (hx i).integrable_mul (ebas_memLp_dot hx h')
  calc h ⬝ᵥ (ebasMxx P x *ᵥ h') = ∑ i, ∫ ω, h i * (x ω i * (x ω ⬝ᵥ h')) ∂P := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ebas_mulVec hx h' i, integral_const_mul]
    _ = ∫ ω, ∑ i, h i * (x ω i * (x ω ⬝ᵥ h')) ∂P :=
        (integral_finsetSum _ fun i _ => (hi i).const_mul (h i)).symm
    _ = ∫ ω, (x ω ⬝ᵥ h) * (x ω ⬝ᵥ h') ∂P := by
        congr 1
        funext ω
        simp only [← mul_assoc, ← Finset.sum_mul]
        congr 1
        simp only [dotProduct, mul_comm]

/-- Hayashi, p. 465: `h'E(xx')h = E[(x'h)²]`. -/
theorem ebas_quad {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (h : Fin p → ℝ) :
    h ⬝ᵥ (ebasMxx P x *ᵥ h) = ∫ ω, (x ω ⬝ᵥ h) ^ 2 ∂P := by
  have hi : ∀ i, Integrable (fun ω => x ω i * (x ω ⬝ᵥ h)) P := fun i =>
    (hx i).integrable_mul (ebas_memLp_dot hx h)
  calc h ⬝ᵥ (ebasMxx P x *ᵥ h) = ∑ i, ∫ ω, h i * (x ω i * (x ω ⬝ᵥ h)) ∂P := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ebas_mulVec hx h i, integral_const_mul]
    _ = ∫ ω, ∑ i, h i * (x ω i * (x ω ⬝ᵥ h)) ∂P :=
        (integral_finsetSum _ fun i _ => (hi i).const_mul (h i)).symm
    _ = ∫ ω, (x ω ⬝ᵥ h) ^ 2 ∂P := by
        congr 1
        funext ω
        rw [sq]
        simp only [← mul_assoc, ← Finset.sum_mul]
        congr 1
        simp only [dotProduct, mul_comm]

/-- Hayashi, pp. 465–466: if `E(x_t x_t')` is nonsingular and `h ≠ 0`, then `x_t'h ≠ 0` with
positive probability (if `x_t'h = 0` almost surely, then `E(x_t x_t')h = E[x_t(x_t'h)] = 0`). -/
theorem ebas_measure_ne {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0)
    {h : Fin p → ℝ} (hh : h ≠ 0) : P {ω | x ω ⬝ᵥ h ≠ 0} ≠ 0 := by
  intro H
  have hae : ∀ᵐ ω ∂P, x ω ⬝ᵥ h = 0 := by
    rw [ae_iff]
    simpa only [ne_eq] using H
  apply hdet
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨h, hh, funext fun i => ?_⟩
  rw [ebas_mulVec hx h i, Pi.zero_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with ω hω
  simp only [hω, mul_zero, Pi.zero_apply]

/-- The law of total expectations with the pull-out property: if `E(g | 𝓜) = q` and `f` is
`𝓜`-measurable, then `E[f g] = E[f q]`. -/
theorem ebas_integral_mul_condExp {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {f g q : Ω → ℝ} (hf : StronglyMeasurable[m] f) (hg : Integrable g P)
    (hfg : Integrable (f * g) P) (hq : P[g | m] =ᵐ[P] q) :
    ∫ ω, f ω * g ω ∂P = ∫ ω, f ω * q ω ∂P := by
  calc ∫ ω, f ω * g ω ∂P = ∫ ω, P[f * g | m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, (f * P[g | m]) ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hf hfg hg)
    _ = ∫ ω, f ω * q ω ∂P := integral_congr_ae (hq.mono fun ω h => by simp only [Pi.mul_apply, h])

/-- `h'E[c xx']h = E[c (x'h)²]` for a weight `c` with `c x_i x_j` integrable. -/
theorem ebas_weighted_quad {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ} {c : Ω → ℝ}
    (hci : ∀ i j, Integrable (fun ω => c ω * (x ω i * x ω j)) P) (h : Fin p → ℝ) :
    h ⬝ᵥ ((Matrix.of fun i j => ∫ ω, c ω * (x ω i * x ω j) ∂P) *ᵥ h) =
      ∫ ω, c ω * (x ω ⬝ᵥ h) ^ 2 ∂P := by
  have hij : ∀ i j, Integrable (fun ω => h i * (c ω * (x ω i * x ω j) * h j)) P :=
    fun i j => ((hci i j).mul_const (h j)).const_mul (h i)
  have hi : ∀ i, Integrable (fun ω => ∑ j, h i * (c ω * (x ω i * x ω j) * h j)) P :=
    fun i => integrable_finsetSum _ fun j _ => hij i j
  calc h ⬝ᵥ ((Matrix.of fun i j => ∫ ω, c ω * (x ω i * x ω j) ∂P) *ᵥ h)
        = ∑ i, ∑ j, ∫ ω, h i * (c ω * (x ω i * x ω j) * h j) ∂P := by
        simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, integral_mul_const]
    _ = ∫ ω, ∑ i, ∑ j, h i * (c ω * (x ω i * x ω j) * h j) ∂P := by
        rw [integral_finsetSum _ fun i _ => hi i]
        exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hij i j).symm
    _ = ∫ ω, c ω * (x ω ⬝ᵥ h) ^ 2 ∂P := by
        congr 1
        funext ω
        simp only [dotProduct, sq, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring

/-- Hayashi, p. 478 (condition (5) in Example 7.11, cited by Hayashi to Newey–McFadden's
footnote 29): if `c > 0`, `E(xx')` is nonsingular and `c x_i x_j` is integrable, then `E[c xx']`
is nonsingular (`h'E[c xx']h = E[c (x'h)²] > 0` for `h ≠ 0`). -/
theorem ebas_weighted_det {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ} {c : Ω → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0)
    (hc : ∀ ω, 0 < c ω) (hci : ∀ i j, Integrable (fun ω => c ω * (x ω i * x ω j)) P) :
    (Matrix.of fun i j => ∫ ω, c ω * (x ω i * x ω j) ∂P).det ≠ 0 := by
  intro H
  obtain ⟨h, hh, hM⟩ := Matrix.exists_mulVec_eq_zero_iff.2 H
  have hq := ebas_weighted_quad hci h
  rw [hM, dotProduct_zero] at hq
  have hint : Integrable (fun ω => c ω * (x ω ⬝ᵥ h) ^ 2) P := by
    have e : (fun ω => c ω * (x ω ⬝ᵥ h) ^ 2) =
        fun ω => ∑ i, ∑ j, h i * (c ω * (x ω i * x ω j) * h j) := by
      funext ω
      simp only [dotProduct, sq, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hci i j).mul_const (h j)).const_mul (h i)
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => mul_nonneg (hc ω).le (sq_nonneg _))
    hint).1 hq.symm
  apply ebas_measure_ne hx hdet hh
  have h0 : ∀ᵐ ω ∂P, x ω ⬝ᵥ h = 0 := hae.mono fun ω hω => by
    have := (mul_eq_zero.1 hω).resolve_left (hc ω).ne'
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  exact ae_iff.1 h0

end Hayashi.ExtremumEstimators
