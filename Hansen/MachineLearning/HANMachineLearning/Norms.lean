/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFInequalities.Vectors
import EMFMatrixAlgebra.Norms
import HANLeastSquaresAlgebra.Leverage
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# High-dimensional regression and `p`-norms (Hansen, §§29.3–29.4)

Hansen, *Econometrics* (2022), §29.3, pp. 923, and §29.4, p. 924.

The `p`-norm `‖a‖ₚ = (Σ|aⱼ|ᵖ)^{1/p}` is F2's `vectorsPNorm`, the Euclidean norm `‖a‖₂` is F1's
`vnorm`, the sup-norm `‖a‖∞ = maxⱼ |aⱼ|` is Mathlib's norm on `k → ℝ`, and we define the
`1`-norm `l1Norm` and the "0-norm" `l0Norm` (the number of non-zero entries).

Proved:
* §29.3: with more regressors than observations `X'X` is singular (Hansen Ch 3
  `lev_collinear_wide`), and the saturated-model counts `2¹⁰ = 1024`, `2²⁰ > 10⁶`
  (`norms_gram_singular_of_wide`, `norms_saturated_count`);
* the special cases `‖a‖₁`, `‖a‖₂` of the `p`-norm; block additivity `‖a‖ₚᵖ = ‖a₀‖ₚᵖ + ‖a₁‖ₚᵖ`
  (`norms_pnorm_one`, `norms_pnorm_two`, `norms_pnorm_additive`, `norms_l1_split`);
* Hölder (29.1) (F2 `eq_B_11`), its case `p = 1`, `q = ∞` (29.2), Minkowski (29.3) (F2
  `eq_B_13`), norm monotonicity `‖a‖₁ ≥ ‖a‖₂ ≥ ‖a‖∞` (`eq_29_1`, `eq_29_2`, `eq_29_3`,
  `norms_monotone`);
* (29.4) `‖a‖₁ ≤ ‖a‖₂‖a‖₀^{1/2}`, and its form on a set of coordinates used in the proof of
  Theorem 29.3 (`eq_29_4`, `norms_l1_on_le`);
* the "0-norm" is only heuristically a norm: it is not homogeneous (`norms_l0_not_homogeneous`).
-/

namespace Hansen.MachineLearning

open Matrix Finset Econometrics.MatrixAlgebra Econometrics.Inequalities

variable {k : Type*} [Fintype k]

/-- Hansen, p. 924: the `1`-norm `‖a‖₁ = Σⱼ |aⱼ|`. -/
def l1Norm (a : k → ℝ) : ℝ := ∑ j, |a j|

/-- Hansen, p. 924: the "0-norm" `‖a‖₀ = Σⱼ 1{aⱼ ≠ 0}`, the number of non-zero elements. -/
noncomputable def l0Norm (a : k → ℝ) : ℕ := by
  classical exact (univ.filter fun j => a j ≠ 0).card

theorem norms_l1Norm_nonneg (a : k → ℝ) : 0 ≤ l1Norm a :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- Hansen, p. 924: the `1`-norm is the `p`-norm with `p = 1`. -/
theorem norms_pnorm_one (a : k → ℝ) : vectorsPNorm 1 a = l1Norm a := by
  simp [vectorsPNorm, l1Norm]

/-- Hansen, p. 924: the `2`-norm is the `p`-norm with `p = 2` (F2 `vectors_vnorm_eq_pnorm`). -/
theorem norms_pnorm_two (a : k → ℝ) : vectorsPNorm 2 a = vnorm a :=
  (vectors_vnorm_eq_pnorm a).symm

/-- `‖a‖ₚᵖ = Σⱼ |aⱼ|ᵖ` for `p > 0`. -/
theorem norms_pnorm_rpow {m : Type*} [Fintype m] (b : m → ℝ) {p : ℝ} (hp : 0 < p) :
    vectorsPNorm p b ^ p = ∑ j, |b j| ^ p := by
  rw [vectorsPNorm, ← Real.rpow_mul (sum_nonneg fun j _ => by positivity), one_div,
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- Hansen, p. 924, **additivity**: for `a = (a₀, a₁)`, `‖a‖ₚᵖ = ‖a₀‖ₚᵖ + ‖a₁‖ₚᵖ` (`p > 0`). -/
theorem norms_pnorm_additive {l : Type*} [Fintype l] (a : k ⊕ l → ℝ) {p : ℝ} (hp : 0 < p) :
    vectorsPNorm p a ^ p =
      vectorsPNorm p (fun j => a (Sum.inl j)) ^ p +
        vectorsPNorm p (fun j => a (Sum.inr j)) ^ p := by
  rw [norms_pnorm_rpow _ hp, norms_pnorm_rpow _ hp, norms_pnorm_rpow _ hp, Fintype.sum_sum_type]

/-- Hansen, p. 924, additivity for the `1`-norm over a set of coordinates `S` and its
complement (the partition `β = (β₀, β₁)` of §29.11). -/
theorem norms_l1_split [DecidableEq k] (a : k → ℝ) (S : Finset k) :
    l1Norm a = ∑ j ∈ S, |a j| + ∑ j ∈ Sᶜ, |a j| :=
  (sum_add_sum_compl S _).symm

/-- Hansen, (29.1), p. 924, **Hölder's inequality**: `|a'b| ≤ ‖a‖ₚ‖b‖_q` for `1/p + 1/q = 1`
(F2 `eq_B_11`). -/
theorem eq_29_1 (a b : k → ℝ) {p q : ℝ} (hpq : p.HolderConjugate q) :
    |a ⬝ᵥ b| ≤ vectorsPNorm p a * vectorsPNorm q b :=
  eq_B_11 a b hpq

/-- Hansen, (29.2), p. 924: the case `p = 1`, `q = ∞`, `|a'b| ≤ ‖a‖₁‖b‖∞`. -/
theorem eq_29_2 (a b : k → ℝ) : |a ⬝ᵥ b| ≤ l1Norm a * ‖b‖ := by
  calc |a ⬝ᵥ b| ≤ ∑ j, |a j * b j| := by
        simpa [dotProduct] using abs_sum_le_sum_abs (fun j => a j * b j) univ
    _ = ∑ j, |a j| * |b j| := by simp [abs_mul]
    _ ≤ ∑ j, |a j| * ‖b‖ := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm b j) (abs_nonneg _)
    _ = l1Norm a * ‖b‖ := by rw [l1Norm, sum_mul]

/-- Hansen, (29.3), p. 924, **Minkowski's inequality**: `‖a + b‖ₚ ≤ ‖a‖ₚ + ‖b‖ₚ` for `p ≥ 1`
(F2 `eq_B_13`); for `p = 1`, `‖a + b‖₁ ≤ ‖a‖₁ + ‖b‖₁`. -/
theorem eq_29_3 (a b : k → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    vectorsPNorm p (a + b) ≤ vectorsPNorm p a + vectorsPNorm p b ∧
      l1Norm (a + b) ≤ l1Norm a + l1Norm b := by
  refine ⟨eq_B_13 a b hp, ?_⟩
  rw [l1Norm, l1Norm, l1Norm, ← sum_add_distrib]
  exact sum_le_sum fun j _ => abs_add_le _ _

/-- The Euclidean norm squared is `Σⱼ aⱼ²`. -/
theorem norms_vnorm_sq (a : k → ℝ) : vnorm a ^ 2 = ∑ j, a j ^ 2 := by
  rw [vnorm, Real.sq_sqrt (by simpa [dotProduct] using sum_nonneg fun j _ => mul_self_nonneg (a j))]
  simp [dotProduct, sq]

/-- Hansen, p. 924, **norm monotonicity**: `‖a‖₁ ≥ ‖a‖₂ ≥ ‖a‖∞`. -/
theorem norms_monotone (a : k → ℝ) : ‖a‖ ≤ vnorm a ∧ vnorm a ≤ l1Norm a := by
  have hv : 0 ≤ vnorm a := Real.sqrt_nonneg _
  constructor
  · refine (pi_norm_le_iff_of_nonneg hv).2 fun j => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, vnorm]
    refine Real.sqrt_le_sqrt ?_
    simpa [dotProduct, sq] using
      single_le_sum (f := fun i => a i * a i) (fun i _ => mul_self_nonneg (a i)) (mem_univ j)
  · rw [← sq_le_sq₀ hv (norms_l1Norm_nonneg a), norms_vnorm_sq, l1Norm, sq, sum_mul_sum]
    calc ∑ j, a j ^ 2 = ∑ j, |a j| * |a j| := by simp [← sq]
      _ ≤ ∑ i, ∑ j, |a i| * |a j| := sum_le_sum fun i _ =>
          single_le_sum (f := fun j => |a i| * |a j|) (fun j _ => by positivity) (mem_univ i)

/-- Hansen, (29.4), p. 924, on a set of coordinates `S` (the form used in the proof of Theorem
29.3, p. 952): `Σ_{j∈S} |aⱼ| ≤ |S|^{1/2}‖a‖₂`. -/
theorem norms_l1_on_le (a : k → ℝ) (S : Finset k) :
    ∑ j ∈ S, |a j| ≤ Real.sqrt S.card * vnorm a := by
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => |a j|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hS : ∑ j ∈ S, a j ^ 2 ≤ vnorm a ^ 2 := by
    rw [norms_vnorm_sq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun j _ _ => sq_nonneg _
  have h0 : 0 ≤ ∑ j ∈ S, |a j| := sum_nonneg fun j _ => abs_nonneg _
  have hv : 0 ≤ Real.sqrt S.card * vnorm a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← pow_le_pow_iff_left₀ h0 hv two_ne_zero, mul_pow, Real.sq_sqrt (by positivity)]
  calc (∑ j ∈ S, |a j|) ^ 2 ≤ S.card * ∑ j ∈ S, a j ^ 2 := hcs
    _ ≤ S.card * vnorm a ^ 2 := mul_le_mul_of_nonneg_left hS (by positivity)

/-- Hansen, (29.4), p. 924: `‖a‖₁ = Σⱼ |aⱼ| 1{aⱼ ≠ 0} ≤ ‖a‖₂‖a‖₀^{1/2}` (Hölder). -/
theorem eq_29_4 (a : k → ℝ) : l1Norm a ≤ vnorm a * Real.sqrt (l0Norm a) := by
  classical
  set S := univ.filter fun j => a j ≠ 0
  have h1 : l1Norm a = ∑ j ∈ S, |a j| := by
    rw [l1Norm, sum_filter_of_ne]
    intro j _ hj h0
    exact hj (by rw [h0, abs_zero])
  have h2 : (l0Norm a : ℝ) = S.card := by
    simp only [l0Norm, S]
  rw [h1, h2, mul_comm]
  exact norms_l1_on_le a S

/-- Hansen, p. 924: the "0-norm" is "only heuristically labeled as a norm": it is not
homogeneous, `‖2a‖₀ ≠ 2‖a‖₀` for `a = (1)`. -/
theorem norms_l0_not_homogeneous :
    ∃ (a : Fin 1 → ℝ) (c : ℝ), (l0Norm (c • a) : ℝ) ≠ |c| * l0Norm a := by
  refine ⟨fun _ => 1, 2, ?_⟩
  have h : ∀ c : ℝ, c ≠ 0 → l0Norm (c • fun _ : Fin 1 => (1 : ℝ)) = 1 := by
    intro c hc
    classical
    simp [l0Norm, hc]
  rw [h 2 two_ne_zero, show (fun _ : Fin 1 => (1 : ℝ)) = (1 : ℝ) • fun _ => 1 by simp,
    h 1 one_ne_zero]
  norm_num

/-- Hansen, §29.3, p. 923: when `p > n` the matrix `X'X` has deficient rank, so least squares is
not uniquely defined (Hansen Ch 3 `lev_collinear_wide`). -/
theorem norms_gram_singular_of_wide {n : Type*} [Fintype n] [DecidableEq k] (X : Matrix n k ℝ)
    (h : Fintype.card n < Fintype.card k) : (Xᵀ * X).det = 0 := by
  exact Hansen.LeastSquaresAlgebra.lev_collinear_wide X h

/-- Hansen, §29.3, p. 923: a saturated model in `r` binary variables has one regressor per cell
of `{0, 1}ʳ`: ten binary variables give `1024` regressors, twenty give over one million. -/
theorem norms_saturated_count :
    Fintype.card (Fin 10 → Bool) = 1024 ∧ 1000000 < Fintype.card (Fin 20 → Bool) := by
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

end Hansen.MachineLearning
