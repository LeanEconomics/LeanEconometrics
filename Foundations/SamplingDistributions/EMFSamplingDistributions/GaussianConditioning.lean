/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.GaussianQuadratic
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.ConditionalExpectation

/-!
# Conditional distributions of jointly Gaussian vectors

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), Theorem 5.3.8, p. 141
(conditional normal distributions), §5.4, p. 142, and Chapters 25 and 27 (IV probit, Heckman's
selection model (27.7), Exercise 27.8), and Hayashi, *Econometrics* (2000), §8.2–8.3.

For a jointly Gaussian pair `(X, Y)` with `Σ_XX` nonsingular, with `B = Σ_YX Σ_XX⁻¹` (`gcCoef`)
and the residual `Y − BX` (`gcResid`):
* the residual is uncorrelated with, hence independent of, `X` (`gc_cov_resid`, `gc_indep`) —
  "the usable form" of Theorem 5.3.8;
* its mean is `μ_Y − Bμ_X` and its covariance `Σ_YY − Σ_YX Σ_XX⁻¹ Σ_XY` (`gc_resid_mean`,
  `gc_resid_cov`), and its law is `N(μ_Y − Bμ_X, Σ_YY − Σ_YX Σ_XX⁻¹ Σ_XY)` (`gc_resid_law`);
* **Hansen, Theorem 5.3.8**: the conditional law of `Y` given `X = x`, Mathlib's `condDistrib`,
  is `N(μ_Y + Σ_YX Σ_XX⁻¹(x − μ_X), Σ_YY − Σ_YX Σ_XX⁻¹ Σ_XY)` for almost every `x`
  (`gc_condDistrib`); the theorem's second line, `X | Y`, is the same statement with the roles
  exchanged;
* the bivariate case with correlation `ρ` (`gc_biv_indep`, `gc_biv_resid_law`,
  `gc_biv_condDistrib`): `Y | X = x ~ N(μ_Y + ρ(σ_Y/σ_X)(x − μ_X), σ_Y²(1 − ρ²))`, the form used in
  Heckman's model and the IV probit.

The engine is `gc_condDistrib_add`: if `W ⟂ X` and `Y = W + f(X)` then the conditional law of `Y`
given `X = x` is the law of `W` shifted by `f(x)`.
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace

/-- Conditional laws of independent additive decompositions: if `W ⟂ X` and `Y = W + f(X)`, then
for almost every `x` the conditional law of `Y` given `X = x` is the law of `W` shifted by
`f(x)`. -/
theorem gc_condDistrib_add {Ω β E : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [StandardBorelSpace E] [Nonempty E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} {W : Ω → E} (hX : Measurable X) (hW : Measurable W) (hXW : IndepFun X W P)
    {f : β → E} (hf : Measurable f) :
    ∀ᵐ x ∂(P.map X), condDistrib (fun ω ↦ W ω + f (X ω)) X P x =
      (P.map W).map (fun w ↦ w + f x) := by
  set K : Kernel β E := (Kernel.const β (P.map W) ×ₖ Kernel.deterministic f hf).map
    (fun p : E × E ↦ p.1 + p.2)
  have hK : ∀ x, K x = (P.map W).map (fun w ↦ w + f x) := fun x ↦ by
    rw [Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.const_apply,
      Kernel.deterministic_apply, Measure.prod_dirac,
      Measure.map_map measurable_add (by fun_prop)]
    rfl
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ measurable_add
  have h := condDistrib_ae_eq_of_measure_eq_compProd (μ := P) hX.aemeasurable
    (by fun_prop : AEMeasurable (fun ω ↦ W ω + f (X ω)) P) (κ := K) ?_
  · filter_upwards [h] with x hx
    rw [hx, hK]
  · ext s hs
    have hprod : P.map (fun ω ↦ (X ω, W ω)) = (P.map X).prod (P.map W) :=
      (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hW.aemeasurable).1 hXW
    have hg : Measurable (fun p : β × E ↦ (p.1, p.2 + f p.1)) := by fun_prop
    have e : P.map (fun ω ↦ (X ω, W ω + f (X ω))) =
        (P.map (fun ω ↦ (X ω, W ω))).map (fun p ↦ (p.1, p.2 + f p.1)) := by
      rw [Measure.map_map hg (by fun_prop)]; rfl
    rw [e, hprod, Measure.map_apply hg hs, Measure.prod_apply (hg hs),
      Measure.compProd_apply hs]
    refine lintegral_congr fun x ↦ ?_
    rw [hK, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    rfl

/-- The cross-covariance matrix `Σ_UV = (cov[Uᵢ, Vⱼ])ᵢⱼ` of two random vectors. -/
noncomputable def gcCov {Ω ι κ : Type*} [MeasurableSpace Ω] (U : Ω → EuclideanSpace ℝ ι)
    (V : Ω → EuclideanSpace ℝ κ) (P : Measure Ω) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ U ω i, fun ω ↦ V ω j; P]

/-- The population regression coefficient `B = Σ_YX Σ_XX⁻¹` (Hansen, Theorem 5.3.8). -/
noncomputable def gcCoef {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → EuclideanSpace ℝ κ) (P : Measure Ω) : Matrix κ ι ℝ :=
  gcCov Y X P * (gcCov X X P)⁻¹

/-- The regression residual `Y − BX`. -/
noncomputable def gcResid {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → EuclideanSpace ℝ κ) (P : Measure Ω) :
    Ω → EuclideanSpace ℝ κ :=
  fun ω ↦ Y ω - toLp 2 (gcCoef X Y P *ᵥ ofLp (X ω))

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
  {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}

omit [Fintype κ] in
/-- Coordinates of the residual: `(Y − BX)ⱼ = Yⱼ − ∑ₗ Bⱼₗ Xₗ`. -/
theorem gc_resid_apply (ω : Ω) (j : κ) :
    gcResid X Y P ω j = Y ω j - ∑ l, gcCoef X Y P j l * X ω l := by
  simp [gcResid, mulVec, dotProduct]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- The coordinates of a jointly Gaussian pair are square integrable. -/
theorem gc_memLp [Finite ι] [Finite κ] (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    (∀ i, MemLp (fun ω ↦ X ω i) 2 P) ∧ ∀ j, MemLp (fun ω ↦ Y ω j) 2 P := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  exact ⟨fun i ↦ (hXY.fst.map (EuclideanSpace.proj i)).memLp_two,
    fun j ↦ (hXY.snd.map (EuclideanSpace.proj j)).memLp_two⟩

omit [Fintype κ] in
/-- `cov[Xᵢ, (Y − BX)ⱼ] = 0`: the residual is uncorrelated with `X` when `Σ_XX` is nonsingular. -/
theorem gc_cov_resid [Finite κ] (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXX : IsUnit (gcCov X X P).det) (i : ι) (j : κ) :
    cov[fun ω ↦ X ω i, fun ω ↦ gcResid X Y P ω j; P] = 0 := by
  have := Fintype.ofFinite κ
  have := hXY.isProbabilityMeasure
  obtain ⟨hX2, hY2⟩ := gc_memLp hXY
  set B := gcCoef X Y P with hBdef
  have hZ : MemLp (fun ω ↦ ∑ l, B j l * X ω l) 2 P :=
    memLp_finsetSum _ fun l _ ↦ (hX2 l).const_mul _
  have e1 : cov[fun ω ↦ X ω i, fun ω ↦ gcResid X Y P ω j; P] =
      cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; P] -
        cov[fun ω ↦ X ω i, fun ω ↦ ∑ l, B j l * X ω l; P] := by
    simp_rw [gc_resid_apply]
    exact covariance_fun_sub_right (hX2 i) (hY2 j) hZ
  have e2 : cov[fun ω ↦ X ω i, fun ω ↦ ∑ l, B j l * X ω l; P] =
      ∑ l, B j l * cov[fun ω ↦ X ω i, fun ω ↦ X ω l; P] := by
    rw [covariance_fun_sum_right (X := fun l ω ↦ B j l * X ω l)
      (fun l ↦ (hX2 l).const_mul _) (hX2 i)]
    simp_rw [covariance_const_mul_right]
  have hB : B * gcCov X X P = gcCov Y X P := by
    rw [hBdef, gcCoef, Matrix.mul_assoc, nonsing_inv_mul _ hXX, Matrix.mul_one]
  have h := congrFun (congrFun hB j) i
  simp only [mul_apply, gcCov, of_apply] at h
  rw [e1, e2, covariance_comm (fun ω ↦ X ω i) (fun ω ↦ Y ω j), ← h]
  simp_rw [covariance_comm (fun ω ↦ X ω i)]
  simp

omit [Fintype κ] in
/-- `(X, Y − BX)` is jointly Gaussian. -/
theorem gc_hasGaussianLaw_resid [Finite κ] (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    HasGaussianLaw (fun ω ↦ (X ω, gcResid X Y P ω)) P := by
  have := Fintype.ofFinite κ
  set L := (Matrix.toEuclideanLin (gcCoef X Y P)).toContinuousLinearMap
  set T : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ →L[ℝ]
      EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.snd ℝ _ _ - L.comp (ContinuousLinearMap.fst ℝ _ _))
  exact hXY.map T

omit [Fintype κ] in
/-- **Hansen, Theorem 5.3.8** (p. 141), the usable form: for jointly Gaussian `(X, Y)` with
`Σ_XX` nonsingular, the residual `Y − Σ_YX Σ_XX⁻¹ X` is independent of `X` (uncorrelated jointly
Gaussian vectors are independent, Theorem 5.3.2). -/
theorem gc_indep [Finite κ] (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXX : IsUnit (gcCov X X P).det) : IndepFun X (gcResid X Y P) P := by
  have := Fintype.ofFinite κ
  have hp := gc_hasGaussianLaw_resid hXY
  have hq : HasGaussianLaw (fun ω ↦ (fun i ↦ X ω i, fun j ↦ gcResid X Y P ω j)) P :=
    hp.map_equiv ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).prodCongr
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ ↦ ℝ))
  have h := HasGaussianLaw.indepFun_of_covariance_eval (X := fun i ω ↦ X ω i)
    (Y := fun j ω ↦ gcResid X Y P ω j) hq (gc_cov_resid hXY hXX)
  exact h.comp (WithLp.measurable_toLp 2 _) (WithLp.measurable_toLp 2 _)

/-- The mean of the residual: `E[Y − BX] = μ_Y − Bμ_X`. -/
theorem gc_resid_mean (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    P[gcResid X Y P] = P[Y] - toLp 2 (gcCoef X Y P *ᵥ ofLp P[X]) := by
  set L := (Matrix.toEuclideanLin (gcCoef X Y P)).toContinuousLinearMap
  have e : gcResid X Y P = fun ω ↦ Y ω - L (X ω) := rfl
  rw [e, integral_sub hXY.snd.integrable (L.integrable_comp hXY.fst.integrable),
    L.integral_comp_comm hXY.fst.integrable]
  rfl

omit [Fintype κ] in
/-- The covariance of the residual: `var[Y − BX] = Σ_YY − Σ_YX Σ_XX⁻¹ Σ_XY`. -/
theorem gc_resid_cov [Finite κ] (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXX : IsUnit (gcCov X X P).det) :
    gcCov (gcResid X Y P) (gcResid X Y P) P = gcCov Y Y P - gcCoef X Y P * gcCov X Y P := by
  have := Fintype.ofFinite κ
  have := hXY.isProbabilityMeasure
  obtain ⟨hX2, hY2⟩ := gc_memLp hXY
  set b : κ → ι → ℝ := fun j l ↦ gcCoef X Y P j l
  have hZ : ∀ j, MemLp (fun ω ↦ ∑ l, b j l * X ω l) 2 P := fun j ↦
    memLp_finsetSum _ fun l _ ↦ (hX2 l).const_mul _
  have hWe : ∀ j, (fun ω ↦ gcResid X Y P ω j) = fun ω ↦ Y ω j - ∑ l, b j l * X ω l :=
    fun j ↦ funext fun ω ↦ gc_resid_apply ω j
  have hW : ∀ j, MemLp (fun ω ↦ gcResid X Y P ω j) 2 P := fun j ↦ by
    rw [hWe j]; exact (hY2 j).sub (hZ j)
  ext j j'
  rw [Matrix.sub_apply, Matrix.mul_apply]
  simp only [gcCov, of_apply]
  have e1 : cov[fun ω ↦ gcResid X Y P ω j, fun ω ↦ gcResid X Y P ω j'; P] =
      cov[fun ω ↦ gcResid X Y P ω j, fun ω ↦ Y ω j'; P] -
        cov[fun ω ↦ gcResid X Y P ω j, fun ω ↦ ∑ l, b j' l * X ω l; P] := by
    rw [hWe j']
    exact covariance_fun_sub_right (hW j) (hY2 j') (hZ j')
  have e2 : cov[fun ω ↦ gcResid X Y P ω j, fun ω ↦ ∑ l, b j' l * X ω l; P] = 0 := by
    rw [covariance_fun_sum_right (X := fun l ω ↦ b j' l * X ω l)
      (fun l ↦ (hX2 l).const_mul _) (hW j)]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [covariance_const_mul_right, covariance_comm, gc_cov_resid hXY hXX l j, mul_zero]
  have e3 : cov[fun ω ↦ gcResid X Y P ω j, fun ω ↦ Y ω j'; P] =
      cov[fun ω ↦ Y ω j, fun ω ↦ Y ω j'; P] -
        ∑ l, b j l * cov[fun ω ↦ X ω l, fun ω ↦ Y ω j'; P] := by
    rw [hWe j, covariance_fun_sub_left (hY2 j) (hZ j) (hY2 j'),
      covariance_fun_sum_left (X := fun l ω ↦ b j l * X ω l)
        (fun l ↦ (hX2 l).const_mul _) (hY2 j')]
    simp_rw [covariance_const_mul_left]
  rw [e1, e2, e3, sub_zero]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- A covariance matrix is positive semidefinite. -/
theorem gc_cov_posSemidef [Finite κ] [IsFiniteMeasure P] {U : Ω → EuclideanSpace ℝ κ}
    (hU : ∀ j, MemLp (fun ω ↦ U ω j) 2 P) : (gcCov U U P).PosSemidef := by
  have := Fintype.ofFinite κ
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨IsHermitian.ext fun i j ↦ ?_, fun x ↦ ?_⟩
  · simp [gcCov, covariance_comm]
  · have h := covarianceBilin_self_nonneg (μ := P.map (fun ω ↦ toLp 2 (fun j ↦ U ω j)))
      (toLp 2 x)
    rw [covarianceBilin_apply_pi hU] at h
    simp only [star_trivial, dotProduct, mulVec, gcCov, of_apply, Finset.mul_sum]
    refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    ring

/-- The law of the residual is Gaussian with its mean and covariance:
`Y − BX ~ N(E[Y − BX], var[Y − BX])`. -/
theorem gc_resid_law [DecidableEq κ] (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    P.map (gcResid X Y P) =
      multivariateGaussian (P[gcResid X Y P]) (gcCov (gcResid X Y P) (gcResid X Y P) P) := by
  have := hXY.isProbabilityMeasure
  have hW := (gc_hasGaussianLaw_resid hXY).snd
  have hW2 : ∀ j, MemLp (fun ω ↦ gcResid X Y P ω j) 2 P := fun j ↦
    (hW.map (EuclideanSpace.proj j)).memLp_two
  have hS := gc_cov_posSemidef hW2
  have : IsGaussian (P.map (gcResid X Y P)) := hW.isGaussian_map
  refine IsGaussian.ext ?_ ?_
  · rw [integral_id_multivariateGaussian', integral_map hW.aemeasurable aestronglyMeasurable_id]
    rfl
  · ext u v
    rw [covarianceBilin_multivariateGaussian hS]
    change covarianceBilin (P.map (fun ω ↦ toLp 2 (fun j ↦ gcResid X Y P ω j))) u v = _
    rw [covarianceBilin_apply_pi hW2]
    simp only [dotProduct, mulVec, gcCov, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

omit [DecidableEq ι] [Fintype κ] in
/-- Shifting a multivariate normal: `N(m, S) + c = N(m + c, S)`. -/
theorem gc_map_add_const (m c : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} [DecidableEq κ]
    [Fintype κ] (hS : S.PosSemidef) :
    (multivariateGaussian m S).map (fun w ↦ w + c) = multivariateGaussian (m + c) S := by
  have h := gq_affine m hS c (1 : Matrix κ κ ℝ)
  simp only [one_mulVec, toLp_ofLp, Matrix.one_mul, transpose_one, Matrix.mul_one] at h
  rw [add_comm m c, ← h]
  congr 1
  funext w
  exact add_comm w c

/-- **Hansen, Theorem 5.3.8** (p. 141), conditional normal distributions: if `(X, Y)` is jointly
Gaussian with `Σ_XX > 0`, then for almost every `x` the conditional law of `Y` given `X = x`
(Mathlib's `condDistrib`) is
`N(μ_Y + Σ_YX Σ_XX⁻¹ (x − μ_X), Σ_YY − Σ_YX Σ_XX⁻¹ Σ_XY)`. (Hansen also assumes `Σ_YY > 0`; it
is needed only for the second line of the theorem, `X | Y`, which is this statement with the
roles of `X` and `Y` exchanged.) -/
theorem gc_condDistrib [DecidableEq κ] [IsProbabilityMeasure P]
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXX : (gcCov X X P).PosDef) (hXm : Measurable X) (hYm : Measurable Y) :
    ∀ᵐ x ∂(P.map X), condDistrib Y X P x =
      multivariateGaussian (P[Y] + toLp 2 (gcCoef X Y P *ᵥ ofLp (x - P[X])))
        (gcCov Y Y P - gcCoef X Y P * gcCov X Y P) := by
  have hdet : IsUnit (gcCov X X P).det := isUnit_iff_ne_zero.2 hXX.det_pos.ne'
  set L := (Matrix.toEuclideanLin (gcCoef X Y P)).toContinuousLinearMap
  have hL : ∀ x, L x = toLp 2 (gcCoef X Y P *ᵥ ofLp x) := fun x ↦ rfl
  have hWm : Measurable (gcResid X Y P) := hYm.sub (L.measurable.comp hXm)
  have key := gc_condDistrib_add hXm hWm (gc_indep hXY hdet) L.measurable
  have e : (fun ω ↦ gcResid X Y P ω + L (X ω)) = Y := funext fun ω ↦ by
    simp [gcResid, hL]
  rw [e] at key
  have hW := (gc_hasGaussianLaw_resid hXY).snd
  have hS := gc_cov_posSemidef (P := P) (U := gcResid X Y P) fun j ↦
    (hW.map (EuclideanSpace.proj j)).memLp_two
  filter_upwards [key] with x hx
  rw [hx, gc_resid_law hXY, gc_map_add_const _ _ hS, gc_resid_cov hXY hdet, gc_resid_mean hXY,
    ← hL, ← hL, map_sub]
  abel_nf

/-- The bivariate case of Theorem 5.3.8, the usable form: if `(X, Y)` is a Gaussian pair with
`var X > 0` and `b = cov(Y, X)/var X`, then `Y − bX` is independent of `X`. -/
theorem gc_biv_indep {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX : Var[X; P] ≠ 0) : IndepFun X (fun ω ↦ Y ω - cov[Y, X; P] / Var[X; P] * X ω) P := by
  have := hXY.isProbabilityMeasure
  set b := cov[Y, X; P] / Var[X; P]
  have hp : HasGaussianLaw (fun ω ↦ (X ω, Y ω - b * X ω)) P :=
    hXY.map ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - b • ContinuousLinearMap.fst ℝ ℝ ℝ))
  refine hp.indepFun_of_covariance_eq_zero ?_
  have hX2 := hXY.fst.memLp_two
  have hY2 := hXY.snd.memLp_two
  rw [covariance_fun_sub_right hX2 hY2 (hX2.const_mul b), covariance_const_mul_right,
    covariance_self hX2.aemeasurable, covariance_comm]
  simp only [b]
  field_simp
  ring

/-- The bivariate case of Theorem 5.3.8, the law of the residual: `Y − bX ~ N(μ_Y − bμ_X,
σ_Y² − σ_XY²/σ_X²)`. -/
theorem gc_biv_resid_law {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX : Var[X; P] ≠ 0) :
    HasLaw (fun ω ↦ Y ω - cov[Y, X; P] / Var[X; P] * X ω)
      (gaussianReal (P[Y] - cov[Y, X; P] / Var[X; P] * P[X])
        (Var[Y; P] - cov[X, Y; P] ^ 2 / Var[X; P]).toNNReal) P := by
  have := hXY.isProbabilityMeasure
  set b := cov[Y, X; P] / Var[X; P]
  have hW : HasGaussianLaw (fun ω ↦ Y ω - b * X ω) P :=
    hXY.map (ContinuousLinearMap.snd ℝ ℝ ℝ - b • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hX2 := hXY.fst.memLp_two
  have hY2 := hXY.snd.memLp_two
  refine ⟨hW.aemeasurable, ?_⟩
  have hv : Var[fun ω ↦ Y ω - b * X ω; P] = Var[Y; P] - cov[X, Y; P] ^ 2 / Var[X; P] := by
    rw [← covariance_self hW.aemeasurable,
      covariance_fun_sub_fun_sub hY2 (hX2.const_mul b) hY2 (hX2.const_mul b)]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right]
    rw [covariance_self hY2.aemeasurable, covariance_self hX2.aemeasurable,
      covariance_comm X Y]
    simp only [b]
    field_simp
    ring
  rw [hW.map_eq_gaussianReal, integral_sub (hY2.integrable one_le_two)
    ((hX2.integrable one_le_two).const_mul b), integral_const_mul, hv]

/-- **Hansen, Theorem 5.3.8**, bivariate case: if `(X, Y)` is a Gaussian pair with
`var X > 0`, then for almost every `x` the conditional law of `Y` given `X = x` is
`N(μ_Y + b(x − μ_X), σ_Y² − σ_XY²/σ_X²)`, `b = σ_YX/σ_X²`. With `X := Y` and `Y := S*` this is
Hansen's `S* | Y ~ N(Z'γ + σ₂₁σ⁻²(Y − X'β), 1 − σ₂₁²/σ²)` in Heckman's model ((27.7)). -/
theorem gc_biv_condDistrib [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (hX : Var[X; P] ≠ 0) (hXm : Measurable X)
    (hYm : Measurable Y) :
    ∀ᵐ x ∂(P.map X), condDistrib Y X P x =
      gaussianReal (P[Y] + cov[Y, X; P] / Var[X; P] * (x - P[X]))
        (Var[Y; P] - cov[X, Y; P] ^ 2 / Var[X; P]).toNNReal := by
  set b := cov[Y, X; P] / Var[X; P]
  have key := gc_condDistrib_add (W := fun ω ↦ Y ω - b * X ω) hXm (by fun_prop)
    (gc_biv_indep hXY hX)
    (by fun_prop : Measurable fun x : ℝ ↦ b * x)
  have e : (fun ω ↦ (Y ω - b * X ω) + b * X ω) = Y := funext fun ω ↦ sub_add_cancel _ _
  rw [e] at key
  filter_upwards [key] with x hx
  rw [hx, (gc_biv_resid_law hXY hX).map_eq, gaussianReal_map_add_const]
  congr 1
  ring

/-- The correlation form of the bivariate case: with `ρ = σ_XY/(σ_X σ_Y)`, the slope is
`b = ρσ_Y/σ_X` and the conditional variance is `σ_Y²(1 − ρ²)`, so
`Y | X = x ~ N(μ_Y + ρ(σ_Y/σ_X)(x − μ_X), σ_Y²(1 − ρ²))`. -/
theorem gc_biv_rho {X Y : Ω → ℝ} (hX : 0 < Var[X; P]) (hY : 0 < Var[Y; P]) :
    cov[Y, X; P] / Var[X; P] =
        cov[X, Y; P] / (√Var[X; P] * √Var[Y; P]) * (√Var[Y; P] / √Var[X; P]) ∧
      Var[Y; P] - cov[X, Y; P] ^ 2 / Var[X; P] =
        Var[Y; P] * (1 - (cov[X, Y; P] / (√Var[X; P] * √Var[Y; P])) ^ 2) := by
  have hx := Real.sq_sqrt hX.le
  have hy := Real.sq_sqrt hY.le
  have hx' := Real.sqrt_pos.2 hX
  have hy' := Real.sqrt_pos.2 hY
  rw [covariance_comm Y X]
  generalize √Var[X; P] = sx at hx hx' ⊢
  generalize √Var[Y; P] = sy at hy hy' ⊢
  rw [← hx, ← hy]
  constructor
  · field_simp
  · field_simp

/-- Conditional expectations of independent additive decompositions: if `W ⟂ X` and
`Y = W + g(X)` then `E[Y | X] = E[W] + g(X)` almost surely. -/
theorem gc_condExp_add {β : Type*} [mβ : MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → β} {W : Ω → ℝ} (hX : Measurable X)
    (hW : Measurable W) (hXW : IndepFun X W P) (hWi : Integrable W P) {g : β → ℝ}
    (hg : Measurable g) (hgi : Integrable (fun ω ↦ g (X ω)) P) :
    P[fun ω ↦ W ω + g (X ω) | mβ.comap X] =ᵐ[P] fun ω ↦ P[W] + g (X ω) := by
  have hle : mβ.comap X ≤ (inferInstance : MeasurableSpace Ω) := hX.comap_le
  have h1 := condExp_add hWi hgi (mβ.comap X)
  have h2 : P[W | mβ.comap X] =ᵐ[P] fun _ ↦ P[W] :=
    condExp_indep_eq hW.comap_le hle
      (Measurable.stronglyMeasurable (Measurable.of_comap_le le_rfl))
      ((IndepFun_iff_Indep X W P).1 hXW).symm
  have h3 : P[fun ω ↦ g (X ω) | mβ.comap X] = fun ω ↦ g (X ω) :=
    condExp_of_stronglyMeasurable hle
      ((hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable) hgi
  filter_upwards [h1, h2] with ω h1 h2
  rw [show (fun ω ↦ W ω + g (X ω)) = W + fun ω ↦ g (X ω) from rfl, h1, Pi.add_apply, h2, h3]

/-- Hansen, §5.4 (p. 142), the linear conditional mean of jointly normal variables, bivariate
case: `E[Y | X] = μ_Y + b(X − μ_X)` almost surely, `b = σ_YX/σ_X²`. -/
theorem gc_biv_condExp [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (hX : Var[X; P] ≠ 0) (hXm : Measurable X)
    (hYm : Measurable Y) :
    P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ P[Y] + cov[Y, X; P] / Var[X; P] * (X ω - P[X]) := by
  set b := cov[Y, X; P] / Var[X; P]
  have hX1 := hXY.fst.integrable
  have hY1 := hXY.snd.integrable
  have h := gc_condExp_add (W := fun ω ↦ Y ω - b * X ω) hXm (by fun_prop) (gc_biv_indep hXY hX)
    (hY1.sub (hX1.const_mul b)) (by fun_prop : Measurable fun x : ℝ ↦ b * x) (hX1.const_mul b)
  have e : (fun ω ↦ (Y ω - b * X ω) + b * X ω) = Y := funext fun ω ↦ sub_add_cancel _ _
  rw [e] at h
  filter_upwards [h] with ω hω
  rw [hω, integral_sub hY1 (hX1.const_mul b), integral_const_mul]
  ring

/-- Hansen, §5.4 (p. 142), the linear conditional mean of jointly normal vectors: if `(X, Y)` is
jointly Gaussian with `Σ_XX > 0`, then `E[Yⱼ | X] = (μ_Y + Σ_YX Σ_XX⁻¹(X − μ_X))ⱼ` almost surely
for every coordinate `j`. -/
theorem gc_condExp [IsProbabilityMeasure P] (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXX : (gcCov X X P).PosDef) (hXm : Measurable X) (hYm : Measurable Y) (j : κ) :
    P[fun ω ↦ Y ω j | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ (P[Y] + toLp 2 (gcCoef X Y P *ᵥ ofLp (X ω - P[X]))) j := by
  have hdet : IsUnit (gcCov X X P).det := isUnit_iff_ne_zero.2 hXX.det_pos.ne'
  set L := (Matrix.toEuclideanLin (gcCoef X Y P)).toContinuousLinearMap
  have hL : ∀ x, L x = toLp 2 (gcCoef X Y P *ᵥ ofLp x) := fun x ↦ rfl
  have hWm : Measurable (gcResid X Y P) := hYm.sub (L.measurable.comp hXm)
  have hW := (gc_hasGaussianLaw_resid hXY).snd
  set pj := EuclideanSpace.proj (𝕜 := ℝ) (ι := κ) j
  have hind : IndepFun X (fun ω ↦ gcResid X Y P ω j) P :=
    (gc_indep hXY hdet).comp measurable_id pj.continuous.measurable
  have h := gc_condExp_add (W := fun ω ↦ gcResid X Y P ω j) (g := fun x ↦ L x j) hXm
    (pj.continuous.measurable.comp hWm) hind (hW.map pj).integrable
    (pj.continuous.measurable.comp L.measurable) (hXY.fst.map (pj.comp L)).integrable
  have e : (fun ω ↦ gcResid X Y P ω j + L (X ω) j) = fun ω ↦ Y ω j := funext fun ω ↦ by
    simp [gcResid, hL]
  rw [e] at h
  filter_upwards [h] with ω hω
  rw [hω]
  have hm : P[fun ω ↦ gcResid X Y P ω j] = (P[gcResid X Y P]) j :=
    pj.integral_comp_comm hW.integrable
  rw [hm, gc_resid_mean hXY, ← hL, ← hL, map_sub]
  simp only [PiLp.add_apply, PiLp.sub_apply]
  ring

/-- Non-vacuity of the bivariate theorems: two independent standard normals form a Gaussian pair
with `var X = 1 ≠ 0`. -/
theorem gc_biv_instance :
    HasGaussianLaw (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
      Var[fun ω : ℝ × ℝ ↦ ω.1; (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 := by
  refine ⟨IsGaussian.hasGaussianLaw_id, ?_⟩
  rw [← variance_id_map measurable_fst.aemeasurable, Measure.map_fst_prod, measure_univ,
    one_smul, variance_id_gaussianReal]
  rfl

end Econometrics.SamplingDistributions
