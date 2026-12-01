/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.LLN
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The multivariate Lindeberg–Lévy central limit theorem (Hansen §6.4, p. 157; Hayashi §2.1,
pp. 91, 96)

For a random sample `Yᵢ ∈ ℝ^ι` with `E‖Y‖² < ∞`, `√n (Ȳₙ − μ) →d N(0, V)` with
`V = E[(Y − μ)(Y − μ)']`, which may be singular. The proof is Hayashi's (p. 96): the scalar
Lindeberg–Lévy theorem (Mathlib `tendstoInDistribution_inv_sqrt_mul_sum_sub`) for every
projection `λ'Yᵢ`, and the multivariate convergence in distribution theorem (Cramér–Wold, Mathlib
`tendstoInDistribution_iff_tendstoInDistribution_inner`). It is the Euclidean, general-index
form of Miao's `lemma_12_1_1_iid` (StructuralEstimation, for `Fin q`).

* `covMat`, `clt_covMat_quad`, `clt_covMat_posSemidef`: the covariance matrix,
  `λ'Vλ = E[(λ'(Y − μ))²]`,
  and `V ⪰ 0`.
* `clt_multivariate_conv_dist`: Hayashi's multivariate convergence in distribution theorem (p. 91).
* `theorem_6_3`: Hansen Theorem 6.3 (= Hayashi's vector Lindeberg–Lévy CLT, p. 96), with the
  limit `id` on `(ℝ^ι, N(0, V))`; `theorem_6_3_hasLaw`: any limit variable with law `N(0, V)`.
* `clt_tendstoInDistribution_congr_law`: convergence in distribution depends on the limit only
  through its law.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {ι : Type*} [Fintype ι]

/-- Hansen, §6.4, p. 157: the covariance matrix `V = E[(Y − μ)(Y − μ)']` of a random vector,
`μ = E Y` (computed element by element). -/
noncomputable def covMat (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun j k => ∫ ω, (Y ω j - ∫ ω', Y ω' j ∂P) * (Y ω k - ∫ ω', Y ω' k ∂P) ∂P

/-- The coordinates of the mean of an integrable random vector are the means of its
coordinates. -/
theorem clt_integral_euclidean_apply {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : Integrable Y P) (j : ι) : (∫ ω, Y ω ∂P) j = ∫ ω, Y ω j ∂P := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hY
  simpa using h.symm

/-- Hansen, §6.4, p. 157: `λ'Vλ = E[(λ'(Y − μ))²]` for a square-integrable random vector. -/
theorem clt_covMat_quad {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → EuclideanSpace ℝ ι}
    (hL : MemLp Y 2 P)
    (t : ι → ℝ) :
    t ⬝ᵥ (covMat P Y).mulVec t =
      ∫ ω, (∑ j, t j * (Y ω j - ∫ ω', Y ω' j ∂P)) ^ 2 ∂P := by
  set u : Ω → ι → ℝ := fun ω j => Y ω j - ∫ ω', Y ω' j ∂P with hu
  have hL2 : ∀ j, MemLp (fun ω => u ω j) 2 P := fun j =>
    (lln_memLp_two_coord hL j).sub (memLp_const _)
  have hint : ∀ i j, Integrable (fun ω => u ω i * u ω j) P := fun i j =>
    (hL2 i).integrable_mul (hL2 j)
  have hsq : (fun ω => (∑ i, t i * u ω i) ^ 2) =
      fun ω => ∑ i, ∑ j, t i * t j * (u ω i * u ω j) := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change t ⬝ᵥ (covMat P Y).mulVec t = ∫ ω, (∑ i, t i * u ω i) ^ 2 ∂P
  rw [hsq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hint i j).const_mul _]
  simp only [dotProduct, Matrix.mulVec, covMat, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

/-- Hansen, §6.4, p. 157: the covariance matrix of a square-integrable random vector is
positive semidefinite (it may be singular, as Hansen remarks after Theorem 6.3). -/
theorem clt_covMat_posSemidef {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → EuclideanSpace ℝ ι}
    (hL : MemLp Y 2 P) :
    (covMat P Y).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [covMat, Matrix.of_apply, star_trivial]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  · rw [star_trivial, clt_covMat_quad hL]
    exact integral_nonneg fun ω => sq_nonneg _

/-- Convergence in distribution depends on the limit variable only through its law. -/
theorem clt_tendstoInDistribution_congr_law {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    {ν : Measure E} [IsProbabilityMeasure ν] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → E} (h : TendstoInDistribution X atTop id (fun _ => P) ν) (hZ : HasLaw Z ν P') :
    TendstoInDistribution X atTop Z (fun _ => P) P' := by
  refine ⟨h.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have he : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure E) = ⟨ν.map id, inferInstance⟩ :=
    Subtype.ext (show P'.map Z = ν.map id by rw [hZ.map_eq, Measure.map_id])
  rw [he]
  exact h.tendsto

/-- Hayashi, **Multivariate Convergence in Distribution Theorem** (p. 91, citing Rao):
`zₙ →d z` iff `λ'zₙ →d λ'z` for every `λ ∈ ℝ^K` (Mathlib's Cramér–Wold theorem). -/
theorem clt_multivariate_conv_dist {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ℕ → Ω → EuclideanSpace ℝ ι} {Z' : Ω' → EuclideanSpace ℝ ι}
    (hZ : ∀ n, AEMeasurable (Z n) P) (hZ' : AEMeasurable Z' P') :
    TendstoInDistribution Z atTop Z' (fun _ => P) P' ↔
      ∀ t : EuclideanSpace ℝ ι, TendstoInDistribution (fun n ω => inner ℝ t (Z n ω)) atTop
        (fun ω => inner ℝ t (Z' ω)) (fun _ => P) P' := by
  rw [tendstoInDistribution_iff_tendstoInDistribution_inner hZ' hZ]
  simp_rw [real_inner_comm]

/-- `√n · n⁻¹ = (√n)⁻¹`. -/
theorem clt_sqrt_mul_inv (x : ℝ) : Real.sqrt x * x⁻¹ = (Real.sqrt x)⁻¹ := by
  rcases le_or_gt x 0 with h | h
  · simp [Real.sqrt_eq_zero'.2 h]
  · have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 h).ne'
    rw [show x⁻¹ = (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ by
      rw [← mul_inv, Real.mul_self_sqrt h.le], ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- **Theorem 6.3** (Hansen, p. 157), the multivariate Lindeberg–Lévy central limit theorem,
and Hayashi's vector **Lindeberg–Lévy CLT** (p. 96): if `Yᵢ ∈ ℝ^ι` are i.i.d. with
`E‖Y‖² < ∞`, then `√n (Ȳₙ − μ) →d N(0, V)` with `μ = E Y` and `V = E[(Y − μ)(Y − μ)']`; `V`
is only required to be finite (it may be singular). -/
theorem theorem_6_3 [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ ι}
    (hY : RandomSample P Y) (hL : MemLp (Y 0) 2 P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P)) atTop id
      (fun _ => P) (multivariateGaussian 0 (covMat P (Y 0))) := by
  set S := covMat P (Y 0) with hSdef
  have hS : S.PosSemidef := clt_covMat_posSemidef hL
  have hint0 : Integrable (Y 0) P := hL.integrable one_le_two
  set m : EuclideanSpace ℝ ι := ∫ ω', Y 0 ω' ∂P with hm
  have hmj : ∀ j, m j = ∫ ω', Y 0 ω' j ∂P := fun j => clt_integral_euclidean_apply hint0 j
  have hmeas : ∀ n : ℕ, AEMeasurable
      (fun ω => Real.sqrt (n : ℝ) • (sampleMean Y n ω - m)) P := fun n =>
    (((randomSample_measurable_sampleMean hY.measurable n).sub_const m).const_smul
      (Real.sqrt (n : ℝ))).aemeasurable
  rw [tendstoInDistribution_iff_tendstoInDistribution_inner aemeasurable_id hmeas]
  intro t
  set f : EuclideanSpace ℝ ι → ℝ := fun y => ∑ j, t j * (y j - m j) with hfdef
  have hfm : Measurable f := by
    refine Finset.measurable_fun_sum _ fun j _ => measurable_const.mul ?_
    exact ((measurable_pi_apply j).comp (PiLp.continuous_ofLp 2 _).measurable).sub_const _
  set X : ℕ → Ω → ℝ := fun s ω => f (Y s ω) with hXdef
  have hX0L2 : MemLp (X 0) 2 P := by
    have := memLp_finsetSum' (μ := P) (p := 2) Finset.univ
      (f := fun j ω => t j * (Y 0 ω j - m j)) fun j _ =>
        ((lln_memLp_two_coord hL j).sub (memLp_const _)).const_mul _
    convert this using 1
    funext ω
    simp [hXdef, hfdef]
  have hX0mean : ∫ ω, X 0 ω ∂P = 0 := by
    simp only [hXdef, hfdef]
    have hcj : ∀ j, Integrable (fun ω => Y 0 ω j - m j) P := fun j =>
      ((lln_memLp_two_coord hL j).integrable one_le_two).sub (integrable_const _)
    rw [integral_finsetSum _ fun j _ => (hcj j).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_sub ((lln_memLp_two_coord hL j).integrable one_le_two)
      (integrable_const _), hmj]
    simp
  have hvar : Var[X 0; P] = t.ofLp ⬝ᵥ S.mulVec t.ofLp := by
    rw [variance_of_integral_eq_zero (X := X 0) (hfm.comp (hY.measurable 0)).aemeasurable
      hX0mean, hSdef, clt_covMat_quad hL]
    simp only [hXdef, hfdef, hmj]
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ ι => inner ℝ z t)
      (gaussianReal 0 Var[X 0; P].toNNReal) (multivariateGaussian 0 S) := by
    refine ⟨by fun_prop, ?_⟩
    have hL' := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian 0 S) (innerSL ℝ t)
    have hm0 : ∫ z, (innerSL ℝ t) z ∂(multivariateGaussian 0 S) = 0 := by
      rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
        integral_id_multivariateGaussian, map_zero]
    have hfun : (⇑(innerSL ℝ t) : EuclideanSpace ℝ ι → ℝ) = fun z => inner ℝ z t := by
      funext z
      rw [innerSL_apply_apply, real_inner_comm]
    have hfun' : (⇑(innerSL ℝ t) : EuclideanSpace ℝ ι → ℝ) = fun z => inner ℝ t z := by
      funext z
      rw [innerSL_apply_apply]
    have hv0 : Var[⇑(innerSL ℝ t); multivariateGaussian 0 S] =
        t.ofLp ⬝ᵥ S.mulVec t.ofLp := by
      have hc := covarianceBilin_self (μ := multivariateGaussian 0 S) IsGaussian.memLp_two_id t
      rw [covarianceBilin_multivariateGaussian hS] at hc
      rw [hfun', ← hc]
    rw [hm0, hv0, ← hvar, hfun] at hL'
    exact hL'
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hlaw hX0L2
    (hY.indep.comp (fun _ => f) fun _ => hfm) fun s => (hY.identDistrib s).comp hfm
  rw [hX0mean] at hclt
  have heq : (fun (n : ℕ) ω => inner ℝ (Real.sqrt (n : ℝ) • (sampleMean Y n ω - m)) t) =
      fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ * (∑ s ∈ Finset.range n, X s ω - n * 0) := by
    funext n ω
    rw [mul_zero, sub_zero, ← clt_sqrt_mul_inv]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hsm : sampleMean Y n ω - m = (n : ℝ)⁻¹ • ∑ s ∈ Finset.range n, (Y s ω - m) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub, sampleMean,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]
    rw [hsm, inner_smul_left, inner_smul_left, sum_inner, mul_assoc]
    simp only [RCLike.conj_to_real, hXdef, hfdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      PiLp.sub_apply, Finset.mul_sum]
  rw [heq]
  exact hclt

/-- **Theorem 6.3** (Hansen, p. 157) with any limit variable `ξ ~ N(0, V)` on any probability
space: `√n (Ȳₙ − μ) →d ξ`. -/
theorem theorem_6_3_hasLaw [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} (hY : RandomSample P Y) (hL : MemLp (Y 0) 2 P)
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ : Ω' → EuclideanSpace ℝ ι}
    (hξ : HasLaw ξ (multivariateGaussian 0 (covMat P (Y 0))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P)) atTop ξ
      (fun _ => P) P' :=
  clt_tendstoInDistribution_congr_law (theorem_6_3 hY hL) hξ

end Econometrics.Asymptotics
