/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.LindebergVector
import EMFMatrixAlgebra.Rayleigh

/-!
# Hansen's heterogeneous central limit theorems (Hansen §6.4, p. 158)

* `theorem_6_4`: Hansen's **multivariate Lindeberg CLT** in the book's normalisation. For rows of
  independent mean-zero random vectors `Yₙᵢ ∈ ℝ^k` with `Vₙ = Σᵢ E[YₙᵢYₙᵢ']` positive definite,
  `νₙ² = λ_min(Vₙ)` and the Lindeberg condition (6.2)
  `νₙ⁻² Σᵢ E[‖Yₙᵢ‖² 1{‖Yₙᵢ‖² ≥ ενₙ²}] → 0`, `Vₙ^{−1/2} Σᵢ Yₙᵢ →d N(0, I_k)`. The square root is
  the symmetric `psdSqrt` of `EMFMatrixAlgebra` (Hansen §A.13) and `λ_min` is the smallest
  eigenvalue (`lambdaMin`), which bounds the quadratic form from below (Hansen §A.15,
  `extrema_quad_bounds`), so that `νₙ² ‖Vₙ^{−1/2}y‖² ≤ ‖y‖²` (`hclt_lambdaMin_mul_norm_sq_le`).
* `theorem_6_5`: Hansen's heterogeneous CLT: `n⁻¹ Σᵢ Vₙᵢ → V` and
  `sup_{n,i} E‖Yₙᵢ‖^{2+δ} < ∞` give `√n Ȳₙ →d N(0, V)` (Lyapunov's condition, via
  `lyapunov_clt_vector`); `V > 0` is not needed.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Matrix Econometrics.MatrixAlgebra
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Hansen, Theorem 6.4, p. 158: `λ_min(A)`, the smallest eigenvalue of a symmetric matrix. -/
noncomputable def lambdaMin {A : Matrix κ κ ℝ} (hA : A.IsHermitian) : ℝ :=
  ⨅ i, hA.eigenvalues i

omit [DecidableEq κ] in
/-- The squared Euclidean norm is the dot product `y'y`. -/
theorem hclt_norm_sq_eq_dotProduct (y : EuclideanSpace ℝ κ) : ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- Hansen, Theorem 6.4, p. 158: for `V > 0`, `νₙ² = λ_min(V) > 0`. -/
theorem hclt_lambdaMin_pos [Nonempty κ] {A : Matrix κ κ ℝ} (hA : A.PosDef) :
    0 < lambdaMin hA.isHermitian := by
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := hA.isHermitian.eigenvalues)
  rw [lambdaMin, ← hi]
  exact hA.eigenvalues_pos i

/-- Hansen, §A.15, p. 969: `λ_min(A) x'x ≤ x'Ax`. -/
theorem hclt_lambdaMin_le {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (x : κ → ℝ) :
    lambdaMin hA * (x ⬝ᵥ x) ≤ x ⬝ᵥ A.mulVec x :=
  (extrema_quad_bounds hA x _ (⨆ i, hA.eigenvalues i)
    (fun i => ciInf_le (Set.finite_range _).bddBelow i)
    (fun i => le_ciSup (Set.finite_range _).bddAbove i)).1

/-- For `V > 0` with symmetric square root `R = V^{1/2}` and `A = V^{−1/2} = R⁻¹`:
`R' = R`, `RR = V`, `RA = AR = I`, `A' = A` and `AVA' = I`. -/
theorem hclt_invSqrt_props {V : Matrix κ κ ℝ} (hV : V.PosDef) :
    (psdSqrt hV.isHermitian)⁻¹ᵀ = (psdSqrt hV.isHermitian)⁻¹ ∧
      psdSqrt hV.isHermitian * (psdSqrt hV.isHermitian)⁻¹ = 1 ∧
      (psdSqrt hV.isHermitian)⁻¹ * V * ((psdSqrt hV.isHermitian)⁻¹)ᵀ = 1 := by
  set R := psdSqrt hV.isHermitian with hR
  have hRt : Rᵀ = R := loewner_sqrt_transpose _
  have hRR : R * R = V := loewner_sqrt_mul_self hV.posSemidef
  have hu : IsUnit R.det := isUnit_iff_ne_zero.2 (loewner_sqrt_det_ne_zero hV)
  have hAt : R⁻¹ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRt]
  refine ⟨hAt, mul_nonsing_inv R hu, ?_⟩
  rw [hAt, ← hRR, ← Matrix.mul_assoc, nonsing_inv_mul R hu, Matrix.one_mul,
    mul_nonsing_inv R hu]

/-- Hansen, Theorem 6.4, p. 158 (the normalisation step): for `V > 0` and `z = V^{−1/2}y`,
`λ_min(V) ‖z‖² ≤ ‖y‖²`. -/
theorem hclt_lambdaMin_mul_norm_sq_le {V : Matrix κ κ ℝ} (hV : V.PosDef)
    (y : EuclideanSpace ℝ κ) :
    lambdaMin hV.isHermitian * ‖mulVecE (psdSqrt hV.isHermitian)⁻¹ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set R := psdSqrt hV.isHermitian with hR
  have hRt : Rᵀ = R := loewner_sqrt_transpose _
  have hRR : R * R = V := loewner_sqrt_mul_self hV.posSemidef
  have hRA := (hclt_invSqrt_props hV).2.1
  set z := R⁻¹.mulVec y.ofLp with hz
  have hy : y.ofLp = R.mulVec z := by rw [hz, Matrix.mulVec_mulVec, hRA, Matrix.one_mulVec]
  have hzz : (mulVecE R⁻¹ y).ofLp = z := rfl
  have hsym : ∀ x, x ᵥ* R = R *ᵥ x := fun x => by
    conv_lhs => rw [← hRt]
    exact Matrix.vecMul_transpose R x
  have key : y.ofLp ⬝ᵥ y.ofLp = z ⬝ᵥ V.mulVec z := by
    rw [hy, Matrix.dotProduct_mulVec (R *ᵥ z) R z, hsym, Matrix.mulVec_mulVec, hRR,
      dotProduct_comm]
  rw [hclt_norm_sq_eq_dotProduct, hclt_norm_sq_eq_dotProduct, hzz, key]
  exact hclt_lambdaMin_le hV.isHermitian z

omit [DecidableEq κ] in
/-- `A Σᵢ yᵢ = Σᵢ Ayᵢ`. -/
theorem hclt_mulVecE_sum {ι : Type*} (s : Finset ι) (A : Matrix κ κ ℝ)
    (y : ι → EuclideanSpace ℝ κ) : mulVecE A (∑ i ∈ s, y i) = ∑ i ∈ s, mulVecE A (y i) := by
  ext j
  simp only [slutsky_mulVecE_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq κ] in
/-- A linear image of a mean-zero random vector has mean zero. -/
theorem hclt_integral_mulVecE_eq_zero {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ κ}
    (hY : Integrable Y P) (h0 : ∫ ω, Y ω ∂P = 0) (A : Matrix κ κ ℝ) :
    ∫ ω, mulVecE A (Y ω) ∂P = 0 := by
  classical
  have hL : ∀ x, mulVecE A x = (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x :=
    fun x => rfl
  simp_rw [hL]
  rw [ContinuousLinearMap.integral_comp_comm _ hY, h0, map_zero]

/-- **Theorem 6.4** (Hansen, p. 158), the multivariate Lindeberg CLT. Suppose that for all `n`
the `Yₙᵢ ∈ ℝ^k` (`i ∈ ιₙ`, a finite type) are independent, square integrable, with
`E Yₙᵢ = 0`, variance matrices `Vₙᵢ = E[YₙᵢYₙᵢ']` and `Vₙ = Σᵢ Vₙᵢ`. Suppose
`νₙ² = λ_min(Vₙ) > 0` (`Vₙ` positive definite) and, for all `ε > 0`, (6.2):
`νₙ⁻² Σᵢ E[‖Yₙᵢ‖² 1{‖Yₙᵢ‖² ≥ ενₙ²}] → 0`. Then `Vₙ^{−1/2} Σᵢ Yₙᵢ →d N(0, I_k)`. Each row may
have its own probability measure `Pₙ`. -/
theorem theorem_6_4 [Nonempty κ] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {Y : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ κ}
    (hY : ∀ n k, Measurable (Y n k)) (hind : ∀ n, iIndepFun (Y n) (P n))
    (hL2 : ∀ n k, MemLp (Y n k) 2 (P n)) (h0 : ∀ n k, ∫ ω, Y n k ω ∂(P n) = 0)
    (hV : ∀ n, (∑ k, covMat (P n) (Y n k)).PosDef)
    (h62 : ∀ ε > 0, Tendsto (fun n => (lambdaMin (hV n).isHermitian)⁻¹ *
      ∑ k, ∫ ω, {z : EuclideanSpace ℝ κ | ε * lambdaMin (hV n).isHermitian ≤ ‖z‖ ^ 2}.indicator
        (fun z => ‖z‖ ^ 2) (Y n k ω) ∂(P n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => mulVecE (psdSqrt (hV n).isHermitian)⁻¹ (∑ k, Y n k ω))
      atTop id P (multivariateGaussian 0 1) := by
  set A : ℕ → Matrix κ κ ℝ := fun n => (psdSqrt (hV n).isHermitian)⁻¹ with hA
  set W : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ κ := fun n k ω => mulVecE (A n) (Y n k ω)
    with hW
  have hfun : (fun n ω => mulVecE (psdSqrt (hV n).isHermitian)⁻¹ (∑ k, Y n k ω)) =
      fun n ω => ∑ k, W n k ω := by
    funext n ω
    exact hclt_mulVecE_sum _ _ _
  rw [hfun]
  have hWm : ∀ n k, Measurable (W n k) := fun n k =>
    (slutsky_continuous_mulVecE (A n)).measurable.comp (hY n k)
  have hWL2 : ∀ n k, MemLp (W n k) 2 (P n) := fun n k =>
    (hL2 n k).of_le_mul (hWm n k).aestronglyMeasurable
      (ae_of_all _ fun ω => slutsky_norm_mulVecE_le (A n) (Y n k ω))
  refine lindeberg_clt_vector_quad hWm
    (fun n => (hind n).comp _ fun _ => (slutsky_continuous_mulVecE (A n)).measurable) hWL2
    (fun n k => hclt_integral_mulVecE_eq_zero ((hL2 n k).integrable one_le_two) (h0 n k) (A n))
    Matrix.PosSemidef.one (fun t => ?_) (fun ε hε => ?_)
  · -- the variance is exactly the identity
    refine tendsto_const_nhds.congr fun n => ?_
    obtain ⟨hAt, -, hAVA⟩ := hclt_invSqrt_props (hV n)
    have e1 : ∀ k ω, inner ℝ (W n k ω) t = inner ℝ (Y n k ω) (mulVecE (A n)ᵀ t) := fun k ω =>
      slutsky_inner_mulVecE _ _ _
    simp_rw [e1]
    rw [lindv_sum_integral_inner_sq (hL2 n) (h0 n)]
    have key : ((A n)ᵀ.mulVec t.ofLp) ⬝ᵥ (∑ k, covMat (P n) (Y n k)).mulVec
        ((A n)ᵀ.mulVec t.ofLp) =
        t.ofLp ⬝ᵥ (A n * (∑ k, covMat (P n) (Y n k)) * (A n)ᵀ).mulVec t.ofLp := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec t.ofLp (A n),
        ← Matrix.mulVec_transpose]
    simp only [mulVecE, WithLp.ofLp_toLp]
    rw [key, hAVA]
  · -- the Lindeberg condition from (6.2)
    have hlim := h62 (ε ^ 2) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => Finset.sum_nonneg fun k _ => integral_nonneg fun ω =>
        Set.indicator_nonneg (fun z _ => sq_nonneg _) _) fun n => ?_
    set ν := lambdaMin (hV n).isHermitian with hν
    have hν0 : 0 < ν := hclt_lambdaMin_pos (hV n)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← integral_const_mul]
    have hS : MeasurableSet {z : EuclideanSpace ℝ κ | ε ^ 2 * ν ≤ ‖z‖ ^ 2} :=
      measurableSet_le measurable_const (continuous_norm.pow 2).measurable
    have hint : Integrable (fun ω => {z : EuclideanSpace ℝ κ | ε ^ 2 * ν ≤ ‖z‖ ^ 2}.indicator
        (fun z => ‖z‖ ^ 2) (Y n k ω)) (P n) := by
      have : (fun ω => {z : EuclideanSpace ℝ κ | ε ^ 2 * ν ≤ ‖z‖ ^ 2}.indicator
          (fun z => ‖z‖ ^ 2) (Y n k ω)) = (Y n k ⁻¹' {z : EuclideanSpace ℝ κ |
            ε ^ 2 * ν ≤ ‖z‖ ^ 2}).indicator (fun ω => ‖Y n k ω‖ ^ 2) := by
        funext ω; simp [Set.indicator]
      rw [this]
      exact (hL2 n k).norm.integrable_sq.indicator (hY n k hS)
    refine integral_mono (lindv_integrable_indicator (hWm n k) (hWL2 n k) ε)
      (hint.const_mul _) fun ω => ?_
    have hb := hclt_lambdaMin_mul_norm_sq_le (hV n) (Y n k ω)
    change {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}.indicator (fun z => ‖z‖ ^ 2)
        (mulVecE (psdSqrt (hV n).isHermitian)⁻¹ (Y n k ω)) ≤ ν⁻¹ *
      {z : EuclideanSpace ℝ κ | ε ^ 2 * ν ≤ ‖z‖ ^ 2}.indicator (fun z => ‖z‖ ^ 2) (Y n k ω)
    by_cases hw : ε ≤ ‖mulVecE (psdSqrt (hV n).isHermitian)⁻¹ (Y n k ω)‖
    · have hmem : Y n k ω ∈ {z : EuclideanSpace ℝ κ | ε ^ 2 * ν ≤ ‖z‖ ^ 2} := by
        change ε ^ 2 * ν ≤ ‖Y n k ω‖ ^ 2
        have : ε ^ 2 ≤ ‖mulVecE (psdSqrt (hV n).isHermitian)⁻¹ (Y n k ω)‖ ^ 2 :=
          pow_le_pow_left₀ hε.le hw 2
        nlinarith
      rw [Set.indicator_of_mem (show mulVecE (psdSqrt (hV n).isHermitian)⁻¹ (Y n k ω) ∈
        {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖} from hw), Set.indicator_of_mem hmem,
        inv_mul_eq_div, le_div_iff₀ hν0, mul_comm]
      exact hb
    · rw [Set.indicator_of_notMem (show mulVecE (psdSqrt (hV n).isHermitian)⁻¹ (Y n k ω) ∉
        {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖} from hw)]
      exact mul_nonneg (inv_nonneg.2 hν0.le) (Set.indicator_nonneg (fun z _ => sq_nonneg _) _)

omit [DecidableEq κ] in
/-- Lyapunov's sum for the scaled rows of Theorem 6.5: if `E‖Yₙᵢ‖^{2+δ} ≤ C`, then
`Σ_{i<n} E‖n^{−1/2}Yₙᵢ‖^{2+δ} ≤ C n^{−δ/2}` for `n ≥ 1`. -/
theorem hclt_lyapunov_sum_le {P : Measure Ω} {Y : (n : ℕ) → Fin n → Ω → EuclideanSpace ℝ κ}
    {δ C : ℝ} (hC : ∀ n i, ∫ ω, ‖Y n i ω‖ ^ (2 + δ) ∂P ≤ C) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i, ∫ ω, ‖(Real.sqrt n)⁻¹ • Y n i ω‖ ^ (2 + δ) ∂P ≤ C * ((Real.sqrt n)⁻¹ ^ δ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set c := (Real.sqrt n)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hn0)
  have hpow : c ^ (2 + δ) * n = c ^ δ := by
    rw [Real.rpow_add hc0, Real.rpow_two, hc, inv_pow, Real.sq_sqrt hn0.le, mul_comm,
      ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
  have e : ∀ i ω, ‖c • Y n i ω‖ ^ (2 + δ) = c ^ (2 + δ) * ‖Y n i ω‖ ^ (2 + δ) := fun i ω => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0, Real.mul_rpow hc0.le (norm_nonneg _)]
  simp_rw [e, integral_const_mul]
  calc ∑ i : Fin n, c ^ (2 + δ) * ∫ ω, ‖Y n i ω‖ ^ (2 + δ) ∂P
      ≤ ∑ i : Fin n, c ^ (2 + δ) * C :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hC n i)
          (Real.rpow_nonneg hc0.le _)
    _ = C * (c ^ (2 + δ) * n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = C * c ^ δ := by rw [hpow]

/-- **Theorem 6.5** (Hansen, p. 158). Suppose `Yₙᵢ ∈ ℝ^k`, `i = 1, …, n`, are independent (for
each `n`) but not necessarily identically distributed, with `E Yₙᵢ = 0` and variance matrices
`Vₙᵢ = E[YₙᵢYₙᵢ']`. Suppose `n⁻¹ Σᵢ Vₙᵢ → V` and, for some `δ > 0`, (6.3)
`sup_{n,i} E‖Yₙᵢ‖^{2+δ} < ∞`. Then `√n Ȳ →d N(0, V)`. Hansen assumes `V > 0`; any limit `V`
works (it is automatically positive semidefinite). -/
theorem theorem_6_5 {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : (n : ℕ) → Fin n → Ω → EuclideanSpace ℝ κ}
    (hY : ∀ n i, Measurable (Y n i)) (hind : ∀ n, iIndepFun (Y n) P)
    (hL2 : ∀ n i, MemLp (Y n i) 2 P) (h0 : ∀ n i, ∫ ω, Y n i ω ∂P = 0) {V : Matrix κ κ ℝ}
    (hV : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i, covMat P (Y n i)) atTop (𝓝 V))
    {δ C : ℝ} (hδ : 0 < δ) (hint : ∀ n i, Integrable (fun ω => ‖Y n i ω‖ ^ (2 + δ)) P)
    (hC : ∀ n i, ∫ ω, ‖Y n i ω‖ ^ (2 + δ) ∂P ≤ C) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i, Y n i ω)) atTop id
      (fun _ => P) (multivariateGaussian 0 V) := by
  set X : (n : ℕ) → Fin n → Ω → EuclideanSpace ℝ κ := fun n i ω => (Real.sqrt n)⁻¹ • Y n i ω
    with hX
  have hfun : (fun (n : ℕ) ω => Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i, Y n i ω)) =
      fun n ω => ∑ i, X n i ω := by
    funext n ω
    rw [smul_smul, clt_sqrt_mul_inv, Finset.smul_sum]
  rw [hfun]
  have hXm : ∀ n i, Measurable (X n i) := fun n i =>
    (hY n i).const_smul ((Real.sqrt (n : ℝ))⁻¹)
  have hXL2 : ∀ n i, MemLp (X n i) 2 P := fun n i =>
    (hL2 n i).const_smul ((Real.sqrt (n : ℝ))⁻¹)
  have hpsd : V.PosSemidef := lindv_posSemidef_of_tendsto (fun n => by
    classical
    exact (Matrix.posSemidef_sum _ fun k _ => clt_covMat_posSemidef (hL2 n k)).smul
      (inv_nonneg.2 (Nat.cast_nonneg n))) hV
  refine lindeberg_clt_vector_quad (P := fun _ => P) hXm
    (fun n => (hind n).comp _ fun _ => measurable_const_smul _) hXL2
    (fun n i => by rw [integral_smul, h0 n i, smul_zero]) hpsd (fun t => ?_)
    (lindv_lindeberg_of_lyapunov (P := fun _ => P) hXm hXL2 hδ
      (fun n i => ?_) ?_)
  · have hc : Continuous fun A : Matrix κ κ ℝ => t.ofLp ⬝ᵥ A.mulVec t.ofLp :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    refine ((hc.tendsto V).comp hV).congr fun n => ?_
    simp only [Function.comp_apply, hX, real_inner_smul_left, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), integral_const_mul]
    rw [← Finset.mul_sum, lindv_sum_integral_inner_sq (hL2 n) (h0 n), Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  · have e : (fun ω => ‖X n i ω‖ ^ (2 + δ)) =
        fun ω => (Real.sqrt n)⁻¹ ^ (2 + δ) * ‖Y n i ω‖ ^ (2 + δ) := by
      funext ω
      rw [hX, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
        Real.mul_rpow (inv_nonneg.2 (Real.sqrt_nonneg _)) (norm_nonneg _)]
    rw [e]
    exact (hint n i).const_mul _
  · have hlim : Tendsto (fun n : ℕ => C * ((Real.sqrt n)⁻¹ ^ δ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h2 := (h1.rpow_const (p := δ) (Or.inr hδ.le))
      rw [Real.zero_rpow hδ.ne'] at h2
      simpa using h2.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => Finset.sum_nonneg fun i _ => integral_nonneg fun ω =>
        Real.rpow_nonneg (norm_nonneg _) _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hclt_lyapunov_sum_le hC hn

end Econometrics.Asymptotics
