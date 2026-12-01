/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.ChiSquared
import EMFMatrixAlgebra.Idempotent
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Gaussian vectors, quadratic forms and Cochran's theorem

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §5.3, pp. 140–141,
§§5.6–5.13, pp. 145–152, and Hayashi, *Econometrics* (2000), §1.4, pp. 33–42. Random vectors are
`Z : Ω → EuclideanSpace ℝ ι` on an arbitrary probability space, with laws given by `HasLaw` and
Mathlib's `stdGaussian`/`multivariateGaussian`.

Proved:
* the coordinates of `Z ~ N(0, I)` are independent `N(0, 1)` (`gq_coord`), `Z'Z ~ χ²ₖ`
  (Hansen, Theorem 5.3.4; `gq_normSq`) and `∑_{i∈s} Zᵢ² ~ χ²_{|s|}` (`gq_sum_sq`);
* orthogonal invariance (Hansen, Exercise 5.2; `gq_orthogonal_invariance`,
  `gq_hasLaw_orthogonal`, `gq_orthogonal_scaled`), affine maps `a + BX ~ N(a + Bμ, BΣB')`
  (Hansen, Theorem 5.2 = 5.3.3; Hayashi (1.4.2); `gq_affine`) and whitening (Hansen,
  Exercise 5.3; `gq_whitening`);
* `Z'AZ ~ χ²_{rank A}` for symmetric idempotent `A` (Hayashi, p. 37, footnote 16, corrected;
  `gq_quadForm_idempotent`), with the `σ`-scaled form `ε'Aε/σ² ~ χ²` for `ε ~ N(0, σ²I)`
  (`gq_standardise`, `gq_quadForm_scaled`);
* `(X − μ)'Σ⁻¹(X − μ) ~ χ²ₖ` for `X ~ N(μ, Σ)`, `Σ > 0` (Hansen, Theorem 5.3.5; Hayashi, p. 41,
  footnote 19; `gq_mahalanobis`);
* independence: `T₁Z ⟂ T₂Z` when `T₁T₂* = 0` (`gq_indepFun_of_adjoint`), its matrix form
  `LZ ⟂ AZ` when `LA' = 0` (`gq_indepFun_mulVec`), Cochran's independence of `Z'AZ` and `Z'BZ`
  for symmetric idempotent `A`, `B` with `AB = 0` (`gq_cochran_indep`), and `LZ ⟂ Z'AZ` when
  `LA = 0` (`gq_linear_quad_indep`, `gq_linear_quad_indep_scaled`): the OLS facts `β̂ ⟂ ê`,
  `β̂ ⟂ s²`.

Correction: Hayashi's footnote 16 (p. 37) asks only that `A` be idempotent; without symmetry the
claim is false (`gq_fn16_printed_false`: `A = [1 1; 0 0]`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder

/-- The coordinates of a standard Gaussian vector `Z ~ N(0, I)` on `EuclideanSpace ℝ ι` are
independent standard normals (Hansen, §5.3, p. 140). -/
theorem gq_coord {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ ι} (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) :
    HasLaw (fun ω ↦ ofLp (Z ω)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P ∧
      (∀ i, HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 1) P) ∧
      iIndepFun (fun i ω ↦ Z ω i) P := by
  have := hZ.isProbabilityMeasure
  have hW : HasLaw (fun ω ↦ ofLp (Z ω)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P := by
    have hof : Measurable (ofLp : EuclideanSpace ℝ ι → ι → ℝ) := WithLp.measurable_ofLp 2 _
    refine ⟨hof.comp_aemeasurable hZ.aemeasurable, ?_⟩
    have hc : (fun ω ↦ ofLp (Z ω)) = ofLp ∘ Z := rfl
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable hof.aemeasurable hZ.aemeasurable, hZ.map_eq,
      ← map_pi_eq_stdGaussian, Measure.map_map hof (WithLp.measurable_toLp 2 _)]
    have hid : (ofLp ∘ toLp 2 : (ι → ℝ) → ι → ℝ) = id := rfl
    rw [hid, Measure.map_id]
  have hi : ∀ i, HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 1) P := fun i ↦
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).comp_hasLaw hW
  refine ⟨hW, hi, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hi i).aemeasurable)]
  simp only [(hi _).map_eq]
  exact hW.map_eq

/-- Sums of squares of coordinates of a standard Gaussian vector: `∑_{i ∈ s} Zᵢ² ~ χ²_{|s|}`. -/
theorem gq_sum_sq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ ι} (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P)
    (s : Finset ι) (hs : s.Nonempty) :
    HasLaw (fun ω ↦ ∑ i ∈ s, Z ω i ^ 2) (chiSq s.card) P :=
  chisq_hasLaw_sum_sq s hs (gq_coord hZ).2.1 (gq_coord hZ).2.2

/-- **Hansen, Theorem 5.3.4** (p. 141): if `Z ~ N(0, Iₖ)` then `Z'Z = ‖Z‖² ~ χ²ₖ`. -/
theorem gq_normSq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ ι} (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) :
    HasLaw (fun ω ↦ ‖Z ω‖ ^ 2) (chiSq (Fintype.card ι)) P := by
  have h := gq_sum_sq hZ Finset.univ Finset.univ_nonempty
  simp only [Finset.card_univ] at h
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  simp [EuclideanSpace.real_norm_sq_eq]

/-- **Hansen, Exercise 5.2** (p. 153), orthogonal invariance: if `Z ~ N(0, I)` and `H'H = I` then
`HZ ~ N(0, I)`. -/
theorem gq_orthogonal_invariance {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ)
    (hH : Hᵀ * H = 1) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (toEuclideanCLM (𝕜 := ℝ) H) =
      stdGaussian (EuclideanSpace ℝ ι) := by
  have hH' : H * Hᵀ = 1 := mul_eq_one_comm.mp hH
  set T := toEuclideanCLM (𝕜 := ℝ) H
  have hstar : ContinuousLinearMap.adjoint T = toEuclideanCLM (𝕜 := ℝ) Hᵀ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
  have hinner : ∀ x y, ⟪(T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) x,
      (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) y⟫ = ⟪x, y⟫ := fun x y ↦ by
    change ⟪T x, T y⟫ = ⟪x, y⟫
    rw [← ContinuousLinearMap.adjoint_inner_right, hstar, ← mul_apply_eq_comp,
      ← map_mul, hH, map_one, one_apply_eq_self]
  have hsurj : Function.Surjective
      ((T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).isometryOfInner hinner) := fun y ↦
    ⟨toEuclideanCLM (𝕜 := ℝ) Hᵀ y, by
      change T (toEuclideanCLM (𝕜 := ℝ) Hᵀ y) = y
      rw [← mul_apply_eq_comp, ← map_mul, hH', map_one,
        one_apply_eq_self]⟩
  have he : ⇑(LinearIsometryEquiv.ofSurjective _ hsurj) = ⇑T := rfl
  rw [← he, stdGaussian_map]

/-- Orthogonal invariance for random vectors: if `Z ~ N(0, I)` and `H'H = I` then `HZ ~ N(0, I)`. -/
theorem gq_hasLaw_orthogonal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (H : Matrix ι ι ℝ) (hH : Hᵀ * H = 1) :
    HasLaw (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) H (Z ω)) (stdGaussian (EuclideanSpace ℝ ι)) P :=
  HasLaw.fun_comp ⟨by fun_prop, gq_orthogonal_invariance H hH⟩ hZ

/-- Gaussian quadratic forms in symmetric idempotent matrices: if `Z ~ N(0, I)` and `A` is
symmetric idempotent of rank `r ≥ 1`, then `Z'AZ ~ χ²_r` (Hayashi, p. 37, footnote 16, with the
symmetry the footnote omits; Hansen, proof of Theorem 5.7, p. 146). With `rank A = tr A`
(`EMFMatrixAlgebra.idem_rank_eq_trace`) the degrees of freedom are also `tr A`. -/
theorem gq_quadForm_idempotent {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hAA : A * A = A) (hr : 0 < A.rank) :
    HasLaw (fun ω ↦ ofLp (Z ω) ⬝ᵥ (A *ᵥ ofLp (Z ω))) (chiSq A.rank) P := by
  classical
  set H := MatrixAlgebra.eigenH hA
  have hHt : (Hᵀ)ᵀ * Hᵀ = 1 := by
    rw [transpose_transpose]; exact (MatrixAlgebra.eigen_H_orthonormal hA).2
  have hW := gq_hasLaw_orthogonal hZ Hᵀ hHt
  set s := Finset.univ.filter (fun i ↦ hA.eigenvalues i = 1)
  have hcard : s.card = A.rank := by
    rw [(MatrixAlgebra.idem_rank_eq_trace hA hAA).2, Fintype.card_subtype]
  have hs : s.Nonempty := Finset.card_pos.mp (hcard ▸ hr)
  have h := gq_sum_sq hW s hs
  rw [hcard] at h
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  simp only
  rw [MatrixAlgebra.eigen_quadForm hA, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases MatrixAlgebra.idem_eigenvalues hA hAA i with h0 | h1
  · simp [h0]
  · simp [h1, H]

/-- The symmetric square root `R = Σ^{1/2}` of a positive definite `Σ` (the matrix of
`multivariateGaussian`): `R' = R`, `RR = Σ`, `R` is nonsingular and `RΣ⁻¹R = I`. -/
theorem gq_sqrt_facts {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S ∧ CFC.sqrt S * CFC.sqrt S = S ∧ IsUnit (CFC.sqrt S).det ∧
      CFC.sqrt S * S⁻¹ * CFC.sqrt S = 1 := by
  set R := CFC.sqrt S
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hRt : Rᵀ = R := by
    have := (CFC.sqrt_nonneg S).isSelfAdjoint
    rwa [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hdetS : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hdetR : IsUnit R.det := by
    rw [← hRR, det_mul] at hdetS
    exact isUnit_of_mul_isUnit_left hdetS
  refine ⟨hRt, hRR, hdetR, ?_⟩
  rw [← hRR, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc, nonsing_inv_mul _ hdetR, Matrix.mul_one, mul_nonsing_inv _ hdetR]

/-- Affine maps of multivariate normal vectors are multivariate normal: if `X ~ N(μ, Σ)` then
`a + BX ~ N(a + Bμ, BΣB')` for any (rectangular) `B` (Hansen, Theorem 5.2 = Theorem 5.3.3,
p. 141; Hayashi, (1.4.2), p. 35). -/
theorem gq_affine {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a : EuclideanSpace ℝ κ)
    (B : Matrix κ ι ℝ) :
    (multivariateGaussian μ S).map (fun x ↦ a + toLp 2 (B *ᵥ ofLp x)) =
      multivariateGaussian (a + toLp 2 (B *ᵥ ofLp μ)) (B * S * Bᵀ) := by
  set L := (Matrix.toEuclideanLin B).toContinuousLinearMap
  have hL : ∀ x, L x = toLp 2 (B *ᵥ ofLp x) := fun x ↦ rfl
  have hcomp : (fun x ↦ a + toLp 2 (B *ᵥ ofLp x)) = (fun y ↦ a + y) ∘ L := by
    funext x; simp [hL]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  have hBS : (B * S * Bᵀ).PosSemidef := by
    have := hS.mul_mul_conjTranspose_same B
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  refine IsGaussian.ext ?_ ?_
  · rw [integral_id_multivariateGaussian', integral_map (by fun_prop) (by fun_prop)]
    set ν := (multivariateGaussian μ S).map L
    have e : ∫ x, id (a + x) ∂ν = ∫ _x, a ∂ν + ∫ x, x ∂ν :=
      integral_add (integrable_const _) IsGaussian.integrable_id
    have e2 : ∫ x, L x ∂(multivariateGaussian μ S) = L (∫ x, x ∂(multivariateGaussian μ S)) :=
      L.integral_comp_comm IsGaussian.integrable_id
    rw [e, integral_const, integral_map (by fun_prop) (by fun_prop), e2,
      integral_id_multivariateGaussian]
    simp [hL]
  · ext u v
    rw [covarianceBilin_map_const_add, covarianceBilin_map IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS, covarianceBilin_multivariateGaussian hBS]
    rw [← LinearMap.adjoint_toContinuousLinearMap,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (ofLp u) B, ← mulVec_transpose]

/-- **Hansen, Exercise 5.2** (p. 153): if `e ~ N(0, Iₙσ²)` and `H'H = Iₙ` then
`u = H'e ~ N(0, Iₙσ²)`. -/
theorem gq_orthogonal_scaled {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {e : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P) (H : Matrix ι ι ℝ)
    (hH : Hᵀ * H = 1) :
    HasLaw (fun ω ↦ toLp 2 (Hᵀ *ᵥ ofLp (e ω)))
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P := by
  have hS : (σ ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef := PosSemidef.one.smul (by positivity)
  have h := gq_affine 0 hS 0 Hᵀ
  rw [transpose_transpose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hH] at h
  simp only [zero_add, WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero] at h
  have hm : Measurable fun x : EuclideanSpace ℝ ι ↦ toLp 2 (Hᵀ *ᵥ ofLp x) :=
    (WithLp.measurable_toLp 2 _).comp (Continuous.measurable (by fun_prop))
  exact HasLaw.fun_comp (Y := fun x : EuclideanSpace ℝ ι ↦ toLp 2 (Hᵀ *ᵥ ofLp x))
    ⟨hm.aemeasurable, h⟩ he

/-- **Hansen, Exercise 5.3** (p. 153), whitening: if `e ~ N(0, Σ)` with `Σ = AA'` and `A`
nonsingular, then `u = A⁻¹e ~ N(0, Iₙ)`. -/
theorem gq_whitening {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {e : Ω → EuclideanSpace ℝ ι} {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (he : HasLaw e (multivariateGaussian 0 (A * Aᵀ)) P) :
    HasLaw (fun ω ↦ toLp 2 (A⁻¹ *ᵥ ofLp (e ω))) (stdGaussian (EuclideanSpace ℝ ι)) P := by
  have hS : (A * Aᵀ).PosSemidef := by
    have := posSemidef_self_mul_conjTranspose A
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hAt : IsUnit Aᵀ.det := by rwa [det_transpose]
  have h := gq_affine 0 hS 0 A⁻¹
  have hI : A⁻¹ * (A * Aᵀ) * A⁻¹ᵀ = 1 := by
    rw [transpose_nonsing_inv, ← Matrix.mul_assoc, nonsing_inv_mul _ hA, Matrix.one_mul,
      mul_nonsing_inv _ hAt]
  rw [hI] at h
  simp only [zero_add, WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero,
    multivariateGaussian_zero_one] at h
  have hm : Measurable fun x : EuclideanSpace ℝ ι ↦ toLp 2 (A⁻¹ *ᵥ ofLp x) :=
    (WithLp.measurable_toLp 2 _).comp (Continuous.measurable (by fun_prop))
  exact HasLaw.fun_comp (Y := fun x : EuclideanSpace ℝ ι ↦ toLp 2 (A⁻¹ *ᵥ ofLp x))
    ⟨hm.aemeasurable, h⟩ he

/-- **Hansen, Theorem 5.3.5** (p. 141) and **Hayashi, p. 41, footnote 19**: if `X ~ N(μ, Σ)`
with `Σ > 0` then `(X − μ)'Σ⁻¹(X − μ) ~ χ²ₖ`, `k = dim X`. -/
theorem gq_mahalanobis {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hX : HasLaw X (multivariateGaussian μ S) P) :
    HasLaw (fun ω ↦ ofLp (X ω - μ) ⬝ᵥ (S⁻¹ *ᵥ ofLp (X ω - μ))) (chiSq (Fintype.card ι)) P := by
  obtain ⟨hRt, hRR, hdetR, hkey⟩ := gq_sqrt_facts hS
  set R := CFC.sqrt S
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ ι ↦ ofLp (x - μ) ⬝ᵥ (S⁻¹ *ᵥ ofLp (x - μ)))
      (chiSq (Fintype.card ι)) (multivariateGaussian μ S) := by
    have h := (gq_normSq (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ ι)))).map_eq
    have hf : Measurable fun x : EuclideanSpace ℝ ι ↦ ofLp (x - μ) ⬝ᵥ (S⁻¹ *ᵥ ofLp (x - μ)) :=
      by fun_prop
    refine ⟨hf.aemeasurable, ?_⟩
    rw [multivariateGaussian, Measure.map_map hf (by fun_prop), ← h]
    congr 1
    funext z
    simp only [Function.comp_apply, add_sub_cancel_left, ofLp_toEuclideanCLM, id_eq,
      EuclideanSpace.real_norm_sq_eq]
    rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hRt,
      ← Matrix.mul_assoc, hkey, vecMul_one]
    simp [dotProduct, sq]
  exact hlaw.comp hX

/-- Independence of linear transformations of a standard Gaussian vector: if `Z ~ N(0, I)` on a
finite-dimensional inner product space and `T₁T₂* = 0`, then `T₁Z` and `T₂Z` are independent
(uncorrelated jointly Gaussian vectors are independent; Hansen, Theorem 5.3.2, p. 141, and
Hayashi, p. 34). -/
theorem gq_indepFun_of_adjoint {Ω E F G : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] {Z : Ω → E}
    (hZ : HasLaw Z (stdGaussian E) P) (T₁ : E →L[ℝ] F) (T₂ : E →L[ℝ] G)
    (h : T₁ ∘L ContinuousLinearMap.adjoint T₂ = 0) :
    IndepFun (fun ω ↦ T₁ (Z ω)) (fun ω ↦ T₂ (Z ω)) P := by
  have hG : HasGaussianLaw (fun ω ↦ (T₁ (Z ω), T₂ (Z ω))) P :=
    hZ.hasGaussianLaw.map_fun (T₁.prod T₂)
  refine hG.indepFun_of_covariance_inner fun x y ↦ ?_
  simp_rw [← ContinuousLinearMap.adjoint_inner_left]
  rw [hZ.covariance_fun_comp (by fun_prop) (by fun_prop),
    ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.comp_apply, h, _root_.zero_apply, inner_zero_right]

/-- Independence of linear forms of a standard Gaussian vector, matrix form: if `Z ~ N(0, I)` and
`LA' = 0` then `LZ` and `AZ` are independent (Hayashi, proof of Proposition 1.3 (2), p. 37:
`b` and `e` are independent; Hansen, Theorem 5.6, p. 146). -/
theorem gq_indepFun_mulVec {Ω ι κ κ' : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Finite κ] [Finite κ'] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (L : Matrix κ ι ℝ) (A : Matrix κ' ι ℝ)
    (h : L * Aᵀ = 0) :
    IndepFun (fun ω ↦ L *ᵥ ofLp (Z ω)) (fun ω ↦ A *ᵥ ofLp (Z ω)) P := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  set T₁ := (Matrix.toEuclideanLin L).toContinuousLinearMap
  set T₂ := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hT : T₁ ∘L ContinuousLinearMap.adjoint T₂ = 0 := by
    rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
    ext y : 1
    change Matrix.toLpLin 2 2 L (Matrix.toLpLin 2 2 Aᵀ y) = 0
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_mulVec, h,
      zero_mulVec]
    rfl
  have hI := (gq_indepFun_of_adjoint hZ T₁ T₂ hT).comp (WithLp.measurable_ofLp 2 _)
    (WithLp.measurable_ofLp 2 _)
  exact hI

/-- For symmetric idempotent `A`, `z'Az = (Az)'(Az)`. -/
theorem gq_quadForm_eq_dotProduct {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hAA : A * A = A) (z : ι → ℝ) :
    z ⬝ᵥ (A *ᵥ z) = (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
  have hAt : Aᵀ = A := by
    have := hA.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  conv_lhs => rw [← hAA, ← mulVec_mulVec]
  rw [dotProduct_mulVec, ← mulVec_transpose, hAt]

/-- **Cochran's theorem**, the independence part: if `Z ~ N(0, I)` and `A`, `B` are symmetric
idempotent with `AB = 0`, then the quadratic forms `Z'AZ` and `Z'BZ` are independent (Hansen,
Theorem 5.13 proof, p. 152; Hayashi, proof of Proposition 1.4 (3), p. 42). -/
theorem gq_cochran_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hAA : A * A = A) (hB : B.IsHermitian) (hBB : B * B = B)
    (hAB : A * B = 0) :
    IndepFun (fun ω ↦ ofLp (Z ω) ⬝ᵥ (A *ᵥ ofLp (Z ω)))
      (fun ω ↦ ofLp (Z ω) ⬝ᵥ (B *ᵥ ofLp (Z ω))) P := by
  classical
  have hBt : Bᵀ = B := by
    have := hB.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hI := (gq_indepFun_mulVec hZ A B (by rw [hBt, hAB])).comp
    (φ := fun v : ι → ℝ ↦ v ⬝ᵥ v) (ψ := fun v : ι → ℝ ↦ v ⬝ᵥ v) (by fun_prop) (by fun_prop)
  refine hI.congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · simp [gq_quadForm_eq_dotProduct hA hAA]
  · simp [gq_quadForm_eq_dotProduct hB hBB]

/-- The independence of a Gaussian linear form and a quadratic form: if `Z ~ N(0, I)`, `A` is
symmetric idempotent and `LA = 0`, then `LZ` and `Z'AZ` are independent (the OLS fact that `β̂`
is independent of `s²`; Hansen, Theorems 5.7–5.8, pp. 146–147; Hayashi, p. 37). -/
theorem gq_linear_quad_indep {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Finite κ] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (L : Matrix κ ι ℝ) {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hAA : A * A = A) (hLA : L * A = 0) :
    IndepFun (fun ω ↦ L *ᵥ ofLp (Z ω)) (fun ω ↦ ofLp (Z ω) ⬝ᵥ (A *ᵥ ofLp (Z ω))) P := by
  classical
  have := Fintype.ofFinite κ
  have hAt : Aᵀ = A := by
    have := hA.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hI := (gq_indepFun_mulVec hZ L A (by rw [hAt, hLA])).comp
    (φ := id) (ψ := fun v : ι → ℝ ↦ v ⬝ᵥ v) measurable_id (by fun_prop)
  refine hI.congr (ae_of_all _ fun ω ↦ rfl) (ae_of_all _ fun ω ↦ ?_)
  simp [gq_quadForm_eq_dotProduct hA hAA]

/-- Standardising `N(0, σ²I)`: if `ε ~ N(0, σ²Iₙ)` with `σ > 0` then `ε/σ ~ N(0, Iₙ)` (Hayashi,
(1.4.1), p. 34, and p. 37: `ε/σ | X ~ N(0, Iₙ)`). -/
theorem gq_standardise {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {ε : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P) :
    HasLaw (fun ω ↦ σ⁻¹ • ε ω) (stdGaussian (EuclideanSpace ℝ ι)) P := by
  have hsq : CFC.sqrt (σ ^ 2 • (1 : Matrix ι ι ℝ)) = σ • 1 := by
    rw [CFC.sqrt_eq_iff _ _ (nonneg_iff_posSemidef.mpr (PosSemidef.one.smul (by positivity)))
      (nonneg_iff_posSemidef.mpr (PosSemidef.one.smul hσ.le))]
    rw [smul_mul_smul_comm, Matrix.one_mul, sq]
  have hmap : (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))).map (fun x ↦ σ⁻¹ • x) =
      stdGaussian (EuclideanSpace ℝ ι) := by
    rw [multivariateGaussian, hsq, Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((fun x : EuclideanSpace ℝ ι ↦ σ⁻¹ • x) ∘
        fun x ↦ 0 + toEuclideanCLM (𝕜 := ℝ) (σ • (1 : Matrix ι ι ℝ)) x) = id := by
      funext x
      simp [map_smul, smul_smul, inv_mul_cancel₀ hσ.ne']
    rw [hid, Measure.map_id]
  exact HasLaw.fun_comp ⟨by fun_prop, hmap⟩ hε

/-- The `σ`-scaled quadratic form: if `ε ~ N(0, σ²Iₙ)` (`σ > 0`) and `A` is symmetric idempotent
of rank `r ≥ 1`, then `ε'Aε/σ² ~ χ²_r` (Hayashi, Proposition 1.3 proof (1), p. 37, with
`A = M`; Hansen, Theorem 5.7, p. 146). -/
theorem gq_quadForm_scaled {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {ε : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P) {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hAA : A * A = A) (hr : 0 < A.rank) :
    HasLaw (fun ω ↦ ofLp (ε ω) ⬝ᵥ (A *ᵥ ofLp (ε ω)) / σ ^ 2) (chiSq A.rank) P := by
  refine (gq_quadForm_idempotent (gq_standardise hσ hε) hA hAA hr).congr
    (ae_of_all _ fun ω ↦ ?_)
  simp only [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  field_simp

/-- The `σ`-scaled independence of a linear and a quadratic form: if `ε ~ N(0, σ²Iₙ)` (`σ > 0`),
`A` is symmetric idempotent and `LA = 0`, then `Lε` and `ε'Aε` are independent (Hayashi,
Proposition 1.3 proof (2), p. 37: `b` and `e'e` are independent given `X`). -/
theorem gq_linear_quad_indep_scaled {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Finite κ] {P : Measure Ω} {ε : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hσ : 0 < σ) (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (L : Matrix κ ι ℝ) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hAA : A * A = A)
    (hLA : L * A = 0) :
    IndepFun (fun ω ↦ L *ᵥ ofLp (ε ω)) (fun ω ↦ ofLp (ε ω) ⬝ᵥ (A *ᵥ ofLp (ε ω))) P := by
  have := Fintype.ofFinite κ
  have hI := (gq_linear_quad_indep (gq_standardise hσ hε) L hA hAA hLA).comp
    (φ := fun v ↦ σ • v) (ψ := fun q ↦ σ ^ 2 * q) (by fun_prop) (by fun_prop)
  refine hI.congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · simp [mulVec_smul, smul_smul, mul_inv_cancel₀ hσ.ne']
  · simp only [Function.comp_apply, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    field_simp

/-- **Hayashi, p. 37, footnote 16, as printed is false**: idempotency without symmetry does not
give a chi-squared law. `A = [1 1; 0 0]` is idempotent (of rank `1`), yet for `Z ~ N(0, I₂)` the
form `Z'AZ = Z₁² + Z₁Z₂` is negative with positive probability, so it has no `χ²` law of any
degrees of freedom. -/
theorem gq_fn16_printed_false :
    (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 1; 0, 0] = !![1, 1; 0, 0] ∧
      ∀ k : ℕ, (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
        (fun z ↦ ofLp z ⬝ᵥ ((!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ofLp z)) ≠ chiSq k := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two], ?_⟩
  intro k hk
  set q : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ ofLp z ⬝ᵥ ((!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ofLp z)
  have hq : Measurable q := by fun_prop
  have h0 : chiSq k (Set.Iio 0) = 0 := by
    have := chisq_ae_nonneg k
    rw [ae_iff] at this
    simp only [not_le] at this
    exact this
  have hpos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin 2))).map q (Set.Iio 0) := by
    rw [Measure.map_apply hq measurableSet_Iio, ← map_pi_eq_stdGaussian,
      Measure.map_apply (WithLp.measurable_toLp 2 _) (hq measurableSet_Iio)]
    have hsub : Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then Set.Ioo (0 : ℝ) 1 else Set.Iio (-1))
        ⊆ toLp 2 ⁻¹' (q ⁻¹' Set.Iio 0) := by
      intro x hx
      have h0 := hx 0 (Set.mem_univ _)
      have h1 := hx 1 (Set.mem_univ _)
      simp only [↓reduceIte, Set.mem_Ioo, Set.mem_Iio, one_ne_zero] at h0 h1
      simp only [Set.mem_preimage, Set.mem_Iio, q]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, empty_val', cons_val_fin_one]
      nlinarith [mul_pos h0.1 (show 0 < -(x 0 + x 1) by linarith)]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp only [↓reduceIte, one_ne_zero]
    have hg : ∀ s : Set ℝ, 0 < volume s → 0 < gaussianReal 0 1 s := fun s hs ↦
      pos_iff_ne_zero.mpr fun h ↦ hs.ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
    exact ENNReal.mul_pos (hg _ (by simp)).ne' (hg _ (by simp)).ne'
  rw [hk, h0] at hpos
  exact lt_irrefl _ hpos

end Econometrics.SamplingDistributions
