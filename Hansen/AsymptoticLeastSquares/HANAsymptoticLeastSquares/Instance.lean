/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.Setup
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Designs satisfying Assumptions 7.1 and 7.2

Hansen, *Econometrics* (2022), §§7.1–7.3, pp. 162–165. Non-vacuity of `Assumption71` and
`Assumption72`:

* **a heteroskedastic design** (`insth_assumption72`): on `(ℝ × ℝ)^ℕ` with i.i.d. pairs
  `(Zᵢ, Uᵢ)` of independent `N(0, 1)` variables, the regressor `Xᵢ = Zᵢ` (`k = 1`) and the
  dependent variable `Yᵢ = ZᵢUᵢ`. Then `Q_XX = 1`, the projection coefficient is `β = 0`, the
  error is `e = ZU` with `E[e² | X] = X²`, and `Ω = E[X²e²] = E Z⁴ > 0`
  (`insth_projCoef`, `insth_omega`, `insth_omega_pos`);
* **a homoskedastic design** (`insto_assumption72`): Hayashi Ch 2's regression of i.i.d.
  `N(0, 1)` observations on a constant (`instP`, `instY`, `instX`), which satisfies conditional
  homoskedasticity with `σ² = 1` (Hayashi's `inst_assumptions`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal NNReal

/-- The law of one pair `(Z, U)`: two independent standard normals. -/
noncomputable def insthLaw : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- The sample space `(ℝ × ℝ)^ℕ` with i.i.d. pairs `(Zᵢ, Uᵢ)`. -/
noncomputable def insthP : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ => insthLaw

/-- The regressor `Xᵢ = Zᵢ` (`k = 1`). -/
noncomputable def insthX : ℕ → (ℕ → ℝ × ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun t ω => WithLp.toLp 2 fun _ => (ω t).1

/-- The dependent variable `Yᵢ = ZᵢUᵢ`. -/
def insthY : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun t ω => (ω t).1 * (ω t).2

/-- `insthLaw` is a probability measure. -/
theorem insth_isProbabilityMeasure_law : IsProbabilityMeasure insthLaw := by
  unfold insthLaw
  infer_instance

/-- `insthP` is a probability measure. -/
theorem insth_isProbabilityMeasure : IsProbabilityMeasure insthP := by
  have := insth_isProbabilityMeasure_law
  unfold insthP
  infer_instance

/-- The pairs `(Zᵢ, Uᵢ)` are a random sample from `N(0, 1) ⊗ N(0, 1)`. -/
theorem insth_randomSample : RandomSample insthP (fun t ω => ω t) := by
  have := insth_isProbabilityMeasure_law
  exact (randomSample_coord insthLaw).1

/-- `E f(Z₀, U₀) = ∫ f d(N(0, 1) ⊗ N(0, 1))`. -/
theorem insth_integral_eq {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (ω 0) ∂insthP = ∫ z, f z ∂insthLaw := by
  have := insth_isProbabilityMeasure_law
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => insthLaw) 0
  rw [← hmp.map_eq, integral_map (measurable_pi_apply 0).aemeasurable
    hf.aestronglyMeasurable]
  rfl

/-- `Z₀` has every moment. -/
theorem insth_memLp_fst (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : ℕ → ℝ × ℝ => (ω 0).1) p insthP := by
  have := insth_isProbabilityMeasure_law
  have hmp := (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => insthLaw) 0)
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving hmp

/-- `U₀` has every moment. -/
theorem insth_memLp_snd (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : ℕ → ℝ × ℝ => (ω 0).2) p insthP := by
  have := insth_isProbabilityMeasure_law
  have hmp := (measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => insthLaw) 0)
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving hmp

/-- `8⁻¹ + 8⁻¹ = 4⁻¹`. -/
theorem insth_holder_eight : ENNReal.HolderTriple 8 8 4 := ⟨by
  have h : (8 : ℝ≥0∞) = 4 * 2 := by norm_num
  rw [h, ENNReal.mul_inv (by simp) (by simp), ← two_mul, mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]⟩

/-- `E[f(Z)g(U)] = E f(Z) · E g(U)` (independence of `Z` and `U`). -/
theorem insth_integral_mul (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) :
    ∫ ω, f (ω 0).1 * g (ω 0).2 ∂insthP =
      (∫ z, f z ∂gaussianReal 0 1) * ∫ u, g u ∂gaussianReal 0 1 := by
  rw [insth_integral_eq (f := fun z => f z.1 * g z.2)
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd))]
  exact integral_prod_mul f g

/-- `E Z² = 1`. -/
theorem insth_integral_sq : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp [integral_id_gaussianReal])] at hv
  simpa using hv

/-- `E Z⁴ > 0`. -/
theorem insth_integral_four_pos : 0 < ∫ z, z ^ 4 ∂gaussianReal 0 1 := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) one_ne_zero
  have hi : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 4).integrable_norm_pow
      (by norm_num)
    simpa [Even.pow_abs (by decide : Even 4)] using h
  rw [integral_pos_iff_support_of_nonneg (fun z => by positivity) hi]
  have hs : Function.support (fun z : ℝ => z ^ 4) = {0}ᶜ := by
    ext z
    simp
  rw [hs, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _)]
  simp

/-- The regressor coordinate. -/
theorem insth_x_apply (t : ℕ) (ω : ℕ → ℝ × ℝ) (a : Fin 1) : insthX t ω a = (ω t).1 := rfl

/-- `Q_XX = E Z² = 1`. -/
theorem insth_sigmaXX : sigmaXX insthP insthX = 1 := by
  ext a b
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  simp only [sigmaXX, insth_x_apply, Matrix.of_apply, Matrix.one_apply_eq]
  have h := insth_integral_mul (fun z => z ^ 2) (fun _ => 1) (by fun_prop) measurable_const
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  rw [← insth_integral_sq, ← h]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-- `Q_XY = E[Z²U] = 0`. -/
theorem insth_qXY : qXY insthP insthY insthX = 0 := by
  ext a
  rw [Fin.fin_one_eq_zero a]
  simp only [qXY, insth_x_apply, insthY, PiLp.zero_apply]
  have h := insth_integral_mul (fun z => z ^ 2) (fun u => u) (by fun_prop) measurable_id
  simp only [integral_id_gaussianReal, mul_zero] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-- The projection coefficient is `β = 0`. -/
theorem insth_projCoef : projCoef insthP insthY insthX = 0 := by
  rw [projCoef, insth_qXY]
  ext a
  simp [mulVecE]

/-- `Ω = E[X²e²] = E Z⁴ · E U² = E Z⁴`. -/
theorem insth_omega : smat insthP insthY insthX 0 = !![∫ z, z ^ 4 ∂gaussianReal 0 1] := by
  ext a b
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  simp only [smat, olsG, olsErr, insth_x_apply, insthY, inner_zero_right, sub_zero,
    Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.empty_val']
  have h := insth_integral_mul (fun z => z ^ 4) (fun u => u ^ 2) (by fun_prop) (by fun_prop)
  rw [insth_integral_sq, mul_one] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-- `Ω > 0` in the heteroskedastic design. -/
theorem insth_omega_pos : (smat insthP insthY insthX 0).PosDef := by
  rw [insth_omega]
  have hd : !![∫ z, z ^ 4 ∂gaussianReal 0 1] =
      Matrix.diagonal fun _ : Fin 1 => ∫ z, z ^ 4 ∂gaussianReal 0 1 := by
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    rfl
  rw [hd]
  exact Matrix.posDef_diagonal_iff.2 fun _ => insth_integral_four_pos

/-- **Non-vacuity of Assumption 7.2 (and so 7.1)**: the heteroskedastic design
`Y = ZU`, `X = Z` with independent `Z, U ~ N(0, 1)` satisfies Assumption 7.2. -/
theorem insth_assumption72 : Assumption72 insthP insthY insthX := by
  have hS := insth_randomSample
  have h8 := insth_holder_eight
  refine ⟨hS.comp (f := fun z : ℝ × ℝ => (z.1 * z.2,
    (WithLp.toLp 2 fun _ => z.1 : EuclideanSpace ℝ (Fin 1)))) ?_, ?_, ?_, ?_⟩
  · exact (measurable_fst.mul measurable_snd).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_fst)).measurable
  · exact (insth_memLp_fst 8 (by simp)).mul (insth_memLp_snd 8 (by simp))
  · have h := ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))).comp_memLp'
        (insth_memLp_fst 4 (by simp))
    convert h using 1
    funext ω
    ext a
    rw [Fin.fin_one_eq_zero a]
    simp [insth_x_apply]
  · rw [insth_sigmaXX]
    exact Matrix.PosDef.one

/-- **Non-vacuity, homoskedastic design**: Hayashi Ch 2's regression of i.i.d. `N(0, 1)`
observations on a constant satisfies Assumption 7.2. -/
theorem insto_assumption72 : Assumption72 instP instY instX := by
  have hP := inst_isProbabilityMeasure
  obtain ⟨hS, -⟩ := inst_randomSample
  have hxc : Measurable fun _ : ℝ => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) :=
    measurable_const
  refine ⟨hS.comp (f := fun z : ℝ => (z, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))))
    (measurable_id.prodMk hxc), inst_memLp_coord 0 4, memLp_const _, ?_⟩
  have hsxx : sigmaXX instP instX = 1 := by
    ext a b
    simp [sigmaXX, inst_x_apply, Matrix.one_apply, Fin.fin_one_eq_zero a,
      Fin.fin_one_eq_zero b]
  rw [hsxx]
  exact Matrix.PosDef.one

end Hansen.AsymptoticLeastSquares
