/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.Homoskedasticity
import HAYLargeSampleTheory.EstimatingS

/-!
# Testing conditional homoskedasticity

Hayashi, *Econometrics* (2000), §2.7, pp. 131–133, with Review Question 2.7.1.

Proved:
* (2.7.1): under conditional homoskedasticity (with Assumptions 2.1–2.6) the two consistent
  estimators of `S` agree in the limit, `Ŝ − s²S_xx = (1/n) Σ (eᵢ² − s²)xᵢxᵢ' →p 0`
  (`eq_2_7_1`), so every element of `cₙ = (1/n) Σ (eᵢ² − s²)ψᵢ` (2.7.2) converges to `0`
  (`eq_2_7_2`);
* Example 2.7 and Review Question 2.7.1: the counts of unique nonconstant elements of `xᵢxᵢ'`,
  `m = 9` for the Cobb–Douglas regressors `(1, log Q, log(p₁/p₃), log(p₂/p₃))` and `m = 8` for
  `(1, q, q², p)`, computed on the exponent vectors of the monomials (`example_2_7`,
  `review_2_7_1`).

White's Proposition 2.6 (`nR² →d χ²(m)`), which the book cites without stating its moment
condition (c), is not formalised: see the source map and corrections.
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

/-- Hayashi, (2.7.1), p. 131: under Assumptions 2.1–2.7, `Ŝ − s²S_xx →p S − σ²Σ_xx = 0`. -/
theorem eq_2_7_1 [IsProbabilityMeasure P] {σ2 : ℝ} (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (h26 : Assumption26 P x) (h27 : Assumption27 P y x β σ2) :
    PlimMat P (fun n ω => sHat y x (olsB y x) n ω - sHom y x n ω) 0 := by
  have h1 := (eq_2_5_4 h h5 h26).1
  have h2 := (homo_plim_sHom h h27).2
  rw [← eq_2_6_4 (h.meas_x 0) h5.g_sq h27] at h2
  intro a b
  have := cmt_plim_add (h1 a b) (cmt_plim_mul (Y := fun _ _ => (-1 : ℝ))
    (h2 a b) (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds))
  simp only [mul_neg, mul_one, add_neg_cancel] at this
  refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [sub_eq_add_neg]

/-- Hayashi, (2.7.2), p. 131: every element `(1/n) Σ (eᵢ² − s²)xᵢₐxᵢᵦ` of `cₙ` converges to `0`
in probability under Assumptions 2.1–2.7. -/
theorem eq_2_7_2 [IsProbabilityMeasure P] {σ2 : ℝ} (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (h26 : Assumption26 P x) (h27 : Assumption27 P y x β σ2)
    (a b : k) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      ((y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2 - olsS2L y x n ω) * (x t ω a * x t ω b))
      atTop (fun _ => 0) := by
  refine (eq_2_7_1 h h5 h26 h27 a b).congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Matrix.sub_apply, sHat, sHom, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    setup_sxx_apply, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The number of unique nonconstant elements of `xx'` when the regressors are the monomials
with exponent vectors `e₀, …` (`e₀ = 0` the constant): the distinct sums `eᵢ + eⱼ`, `i ≤ j`,
other than `0`. -/
def whiteM {r d : ℕ} (e : Fin r → Fin d → ℕ) : ℕ :=
  ((((Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 ≤ ij.2).image
    fun ij => e ij.1 + e ij.2).erase 0).card

/-- Hayashi, **Example 2.7** (p. 132): for the Cobb–Douglas regressors
`(1, log Q, log(p₁/p₃), log(p₂/p₃))` the dimension of `ψᵢ` is `m = 9`. -/
theorem example_2_7 :
    whiteM (r := 4) (d := 3) ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] = 9 := by
  decide

/-- Hayashi, **Review Question 2.7.1** (p. 133): for `xᵢ = (1, qᵢ, qᵢ², pᵢ)'` there are `8`
unique nonconstant elements in `xᵢxᵢ'` (`qᵢ·qᵢ = 1·qᵢ²`). -/
theorem review_2_7_1 : whiteM (r := 4) (d := 2) ![![0, 0], ![1, 0], ![2, 0], ![0, 1]] = 8 := by
  decide

end Hayashi.LargeSampleTheory
