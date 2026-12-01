/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.Testing
import HAYFiniteSampleOLS.Restricted

/-!
# Implications of conditional homoskedasticity

Hayashi, *Econometrics* (2000), §2.6, pp. 126–130, with Review Questions 2.6.1–2.6.2.

Proved:
* Example 2.6: `εᵢ = ηᵢf(xᵢ)` with `ηᵢ` independent of `xᵢ` has
  `E(εᵢ² | xᵢ) = f(xᵢ)²E(ηᵢ²)` (`example_2_6`);
* the bridge to Chapter 1: with the data matrix `X` of the first `n` observations,
  `X'X = n·S_xx`, `b` is Chapter 1's `(X'X)⁻¹X'y`, `s²` is Chapter 1's `s²` (`homo_olsCoef_eq`,
  `homo_olsS2_eq`); with `Ŝ = s²S_xx`, `Avar(b)^ = s²S_xx⁻¹ = n·s²(X'X)⁻¹` (2.6.2) (`eq_2_6_2`),
  the robust `t`-ratio equals Chapter 1's `t`-ratio (2.6.3) (`eq_2_6_3`) and the Wald statistic
  equals `#r·F` (p. 128) (`homo_wald_eq_F`);
* (2.6.4): under conditional homoskedasticity `S = σ²Σ_xx` and `E(εᵢ²) = σ²` (`eq_2_6_4`,
  `homo_integral_sq`); hence `Σ_xx` is nonsingular when `S` is (`homo_rank_of_S`) and
  `Avar(b) = σ²Σ_xx⁻¹` (2.6.5) (`eq_2_6_5`);
* **Proposition 2.5** (`prop_2_5_a`, `prop_2_5_b`, `prop_2_5_c_t`, `prop_2_5_c_F`): `b` is
  consistent and asymptotically normal with `Avar(b) = σ²Σ_xx⁻¹`; `s²S_xx⁻¹` is consistent; the
  usual `t`-ratio (1.4.5) is asymptotically `N(0, 1)` and `#r·F` (1.4.9) is asymptotically
  `χ²(#r)`;
* Review Question 2.6.1: without Assumption 2.7, `s²S_xx⁻¹ →p E(εᵢ²)Σ_xx⁻¹`, which is `Avar(b)`
  only if `S = E(εᵢ²)Σ_xx` (`homo_review_2_6_1`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.SamplingDistributions
open Hayashi.FiniteSampleOLS

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

/-! ### Example 2.6 -/

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, **Example 2.6** (p. 127): if `εᵢ = ηᵢf(xᵢ)` with `ηᵢ` independent of `xᵢ`, then
`E(εᵢ² | xᵢ) = f(xᵢ)²E(ηᵢ²)`: unconditionally homoskedastic errors can be conditionally
heteroskedastic. -/
theorem example_2_6 [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ k} {η : Ω → ℝ}
    (hX : Measurable X) (hη : Measurable η) (hind : IndepFun η X P)
    (hη2 : Integrable (fun ω => η ω ^ 2) P) {f : EuclideanSpace ℝ k → ℝ} (hf : Measurable f)
    (hfη : Integrable (fun ω => (η ω * f (X ω)) ^ 2) P) :
    P[fun ω => (η ω * f (X ω)) ^ 2 | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω => f (X ω) ^ 2 * ∫ ω', η ω' ^ 2 ∂P := by
  set m := MeasurableSpace.comap X inferInstance
  have hm : m ≤ mΩ := hX.comap_le
  have hfm : StronglyMeasurable[m] fun ω => f (X ω) ^ 2 :=
    ((hf.comp (comap_measurable X)).pow_const 2).stronglyMeasurable
  have he : (fun ω => (η ω * f (X ω)) ^ 2) = (fun ω => f (X ω) ^ 2) * fun ω => η ω ^ 2 := by
    funext ω
    simp only [Pi.mul_apply]
    ring
  rw [he]
  have h1 := condExp_mul_of_stronglyMeasurable_left hfm (by rw [← he]; exact hfη) hη2
  refine h1.trans ?_
  have hind2 : Indep (MeasurableSpace.comap (fun ω => η ω ^ 2) inferInstance) m P := by
    have h := hind.comp (measurable_id.pow_const 2) measurable_id
    exact (IndepFun_iff_Indep _ _ _).1 h
  have h2 := condExp_indep_eq ((hη.pow_const 2).comap_le) hm
    (comap_measurable (fun ω => η ω ^ 2)).stronglyMeasurable hind2
  filter_upwards [h2] with ω hω
  simp only [Pi.mul_apply, hω]

/-! ### The data matrix and Chapter 1's statistics -/

/-- The `n × K` data matrix `X` of the first `n` observations (Hayashi (1.1.8), p. 6). -/
def dataX (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : Matrix (Fin n) k ℝ :=
  Matrix.of fun i a => x i ω a

/-- The vector `y` of the first `n` observations. -/
def dataY (y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin n → ℝ := fun i => y i ω

omit mΩ in
/-- `(cA)⁻¹ = c⁻¹A⁻¹` for `c ≠ 0` (both sides are `0` when `A` is singular). -/
theorem homo_inv_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix k k ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hA]
  · have hA' : ¬IsUnit (c • A).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff, not_and_or]
      exact Or.inr hA
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, Matrix.nonsing_inv_apply_not_isUnit _ hA',
      smul_zero]

omit mΩ in
/-- `A⁻¹AA⁻¹ = A⁻¹` for every square matrix (Lean's `A⁻¹ = 0` when `A` is singular). -/
theorem homo_inv_mul_mul_inv (A : Matrix k k ℝ) : A⁻¹ * A * A⁻¹ = A⁻¹ := by
  by_cases hA : IsUnit A.det
  · rw [Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, Matrix.zero_mul, Matrix.zero_mul]

omit mΩ [DecidableEq k] [Fintype k] in
/-- `X'X = n S_xx`. -/
theorem homo_XtX (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    (dataX x n ω).transpose * dataX x n ω = (n : ℝ) • sxx x n ω := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dataX, Matrix.of_apply, Matrix.smul_apply,
    setup_sxx_apply, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => x i ω a * x i ω b) n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]

omit mΩ [DecidableEq k] in
/-- `X'y = n s_xy`. -/
theorem homo_Xty (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    (dataX x n ω).transpose *ᵥ dataY y n ω = (n : ℝ) • (sxy y x n ω).ofLp := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dataX, dataY, Matrix.of_apply,
    sxy, Econometrics.Asymptotics.sampleMean, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul,
    WithLp.ofLp_sum, Finset.sum_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => x i ω a * y i ω) n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit mΩ in
/-- Chapter 1's `b = (X'X)⁻¹X'y` is `S_xx⁻¹s_xy` (Hayashi (1.2.5′), p. 18). -/
theorem homo_olsCoef_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) : olsCoef (dataX x n ω) (dataY y n ω) = (olsB y x n ω).ofLp := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [olsCoef, homo_XtX, homo_Xty, homo_inv_smul hn', Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, inv_mul_cancel₀ hn', one_smul]
  simp [olsB, mulVecE]

omit mΩ in
/-- Chapter 1's residual `eᵢ = yᵢ − xᵢ'b`. -/
theorem homo_olsResid_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) (i : Fin n) :
    olsResid (dataX x n ω) (dataY y n ω) i = y i ω - inner ℝ (x i ω) (olsB y x n ω) := by
  rw [olsResid, homo_olsCoef_eq y x hn ω]
  simp only [Pi.sub_apply, dataY, Matrix.mulVec, dotProduct, dataX, Matrix.of_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

omit mΩ in
/-- Chapter 1's `s² = e'e/(n − K)` is `olsS2L`. -/
theorem homo_olsS2_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) : olsS2 (dataX x n ω) (dataY y n ω) = olsS2L y x n ω := by
  simp only [olsS2, olsS2L, dotProduct, homo_olsResid_eq y x hn ω, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => (y i ω - inner ℝ (x i ω) (olsB y x n ω)) *
    (y i ω - inner ℝ (x i ω) (olsB y x n ω))) n, div_eq_inv_mul]
  simp only [sq]

/-- The estimator `Ŝ = s²S_xx` of Section 2.6 (p. 127). -/
noncomputable def sHom (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    Matrix k k ℝ :=
  olsS2L y x n ω • sxx x n ω

omit mΩ in
/-- Hayashi, (2.6.2), p. 127: with `Ŝ = s²S_xx`, `Avar(b)^ = s²S_xx⁻¹ = n·s²(X'X)⁻¹`. -/
theorem eq_2_6_2 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) :
    avarHat x (sHom y x) n ω = olsS2L y x n ω • (sxx x n ω)⁻¹ ∧
      olsS2L y x n ω • (sxx x n ω)⁻¹ =
        (n : ℝ) • (olsS2L y x n ω • ((dataX x n ω).transpose * dataX x n ω)⁻¹) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨?_, ?_⟩
  · rw [avarHat, sHom, Matrix.mul_smul, Matrix.smul_mul, homo_inv_mul_mul_inv]
  · rw [homo_XtX, homo_inv_smul hn', smul_smul, smul_smul, mul_comm (n : ℝ), mul_assoc,
      mul_inv_cancel₀ hn', mul_one]

omit mΩ in
/-- Hayashi, (2.6.3), p. 127: with `Ŝ = s²S_xx` the robust `t`-ratio is numerically Chapter 1's
`t`-ratio `(bⱼ − β̄ⱼ)/√(s²((X'X)⁻¹)ⱼⱼ)`. -/
theorem eq_2_6_3 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) (j : k) (βbar : ℝ) :
    tRatio (dataX x n ω) (dataY y n ω) j βbar = tRobust y x (sHom y x) j βbar n ω := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  rw [tRatio, tRobust, (eq_2_6_2 y x hn ω).1, homo_olsCoef_eq y x hn ω, homo_olsS2_eq y x hn ω,
    homo_XtX, homo_inv_smul hn']
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [show olsS2L y x n ω * ((n : ℝ)⁻¹ * (sxx x n ω)⁻¹ j j) =
      (n : ℝ)⁻¹ * (olsS2L y x n ω * (sxx x n ω)⁻¹ j j) by ring,
    Real.sqrt_mul hn0, Real.sqrt_inv]
  have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
  field_simp

omit mΩ in
/-- Hayashi, p. 128: with `Ŝ = s²S_xx` the Wald statistic (2.4.2) is numerically `#r·F`, `F`
the Chapter 1 ratio (1.4.9). -/
theorem homo_wald_eq_F {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (R : Matrix q k ℝ) (r : EuclideanSpace ℝ q) :
    (Fintype.card q : ℝ) * fWald (dataX x n ω) (dataY y n ω) R r.ofLp =
      waldStat y x (sHom y x) R r n ω := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq : (Fintype.card q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [fWald, waldStat, (eq_2_6_2 y x hn ω).1, homo_olsCoef_eq y x hn ω, homo_olsS2_eq y x hn ω,
    homo_XtX, homo_inv_smul hn', smul_smul, mul_comm (olsS2L y x n ω), ← smul_smul,
    Matrix.mul_smul, Matrix.smul_mul, homo_inv_smul (inv_ne_zero hn'), inv_inv,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc', mul_div_cancel_left₀ _ hq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, mulVecE, star_trivial, WithLp.ofLp_sub]
  rw [dotProduct_comm]


/-! ### `S = σ²Σ_xx` and Proposition 2.5 -/

omit [DecidableEq k] in
/-- Under Assumption 2.7, `E(εᵢ²)` exists and equals `σ²` (Law of Total Expectations, p. 126);
integrability is forced because Lean's conditional expectation of a non-integrable function
is `0 ≠ σ²`. -/
theorem homo_integral_sq [IsProbabilityMeasure P] {σ2 : ℝ} (hx0 : Measurable (x 0))
    (h27 : Assumption27 P y x β σ2) :
    Integrable (fun ω => olsErr y x β 0 ω ^ 2) P ∧ ∫ ω, olsErr y x β 0 ω ^ 2 ∂P = σ2 := by
  have hm : MeasurableSpace.comap (x 0) inferInstance ≤ mΩ := hx0.comap_le
  have hint : Integrable (fun ω => olsErr y x β 0 ω ^ 2) P := by
    by_contra hn
    have h := h27.2 0
    rw [condExp_of_not_integrable hn] at h
    obtain ⟨ω, hω⟩ := h.exists
    exact h27.1.ne' (by simpa using hω.symm)
  refine ⟨hint, ?_⟩
  rw [← integral_condExp hm, integral_congr_ae (h27.2 0)]
  simp

omit [DecidableEq k] in
/-- Hayashi, (2.6.4), p. 128: under conditional homoskedasticity `S = E(xᵢxᵢ'εᵢ²) = σ²Σ_xx`. -/
theorem eq_2_6_4 [IsProbabilityMeasure P] {σ2 : ℝ} (hx0 : Measurable (x 0))
    (hg2 : MemLp (olsG y x β 0) 2 P) (h27 : Assumption27 P y x β σ2) :
    smat P y x β = σ2 • sigmaXX P x := by
  obtain ⟨hint, -⟩ := homo_integral_sq hx0 h27
  have hm : MeasurableSpace.comap (x 0) inferInstance ≤ mΩ := hx0.comap_le
  ext a b
  have hab : StronglyMeasurable[MeasurableSpace.comap (x 0) inferInstance]
      fun ω => x 0 ω a * x 0 ω b :=
    (((covstat_measurable_coord a).comp (comap_measurable (x 0))).mul
      ((covstat_measurable_coord b).comp (comap_measurable (x 0)))).stronglyMeasurable
  have he : (fun ω => olsG y x β 0 ω a * olsG y x β 0 ω b) =
      (fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y x β 0 ω ^ 2 := by
    funext ω
    simp only [olsG, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hprod : Integrable ((fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y x β 0 ω ^ 2) P := by
    rw [← he]
    exact (lln_memLp_two_coord hg2 a).integrable_mul (lln_memLp_two_coord hg2 b)
  have h1 := condExp_mul_of_stronglyMeasurable_left hab hprod hint
  simp only [smat, sigmaXX, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he, ← integral_condExp hm, integral_congr_ae h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h27.2 0] with ω hω
  simp only [Pi.mul_apply, hω]
  ring

/-- Hayashi, p. 128: since `S` is nonsingular (Assumption 2.5), `S = σ²Σ_xx` forces `Σ_xx` to
be nonsingular: Assumption 2.4 is implied. -/
theorem homo_rank_of_S [IsProbabilityMeasure P] {σ2 : ℝ} (hx0 : Measurable (x 0))
    (h5 : Assumption25 P y x β) (h27 : Assumption27 P y x β σ2) : (sigmaXX P x).det ≠ 0 := by
  have h := h5.S_nonsing
  rw [eq_2_6_4 hx0 h5.g_sq h27, Matrix.det_smul] at h
  exact right_ne_zero_of_mul h

omit mΩ in
/-- `Σ⁻¹(cΣ)Σ⁻¹ = cΣ⁻¹`. -/
theorem homo_inv_smul_inv (c : ℝ) (A : Matrix k k ℝ) : A⁻¹ * (c • A) * A⁻¹ = c • A⁻¹ := by
  rw [Matrix.mul_smul, Matrix.smul_mul, homo_inv_mul_mul_inv]

/-- Hayashi, (2.6.5), p. 128: under conditional homoskedasticity `Avar(b) = σ²Σ_xx⁻¹`. -/
theorem eq_2_6_5 [IsProbabilityMeasure P] {σ2 : ℝ} (hx0 : Measurable (x 0))
    (hg2 : MemLp (olsG y x β 0) 2 P) (h27 : Assumption27 P y x β σ2) :
    avar P y x β = σ2 • (sigmaXX P x)⁻¹ := by
  rw [avar, eq_2_6_4 hx0 hg2 h27, homo_inv_smul_inv]

/-- Hayashi, **Proposition 2.5 (a)** (p. 129): under Assumptions 2.1–2.5 and 2.7, `b` is
consistent and `√n(b − β) →d N(0, σ²Σ_xx⁻¹)`. -/
theorem prop_2_5_a [IsProbabilityMeasure P] {σ2 : ℝ} (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (h27 : Assumption27 P y x β σ2) :
    TendstoInMeasure P (olsB y x) atTop (fun _ => β) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - β)) atTop id
        (fun _ => P) (multivariateGaussian 0 (σ2 • (sigmaXX P x)⁻¹)) := by
  refine ⟨prop_2_1_a h, ?_⟩
  rw [← eq_2_6_5 (h.meas_x 0) h5.g_sq h27]
  exact prop_2_1_b h h5

/-- `s²` is measurable. -/
theorem homo_measurable_s2 (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t)) (n : ℕ) :
    Measurable (olsS2L y x n) := by
  have hb := setup_measurable_olsB hy hx n
  refine measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)
  exact ((hy t).sub ((continuous_fst.inner continuous_snd).measurable.comp
    ((hx t).prodMk hb))).pow_const 2

/-- `s² →p σ²` and `s²S_xx →p σ²Σ_xx = S` under Assumptions 2.1–2.4 and 2.7 (p. 128). -/
theorem homo_plim_sHom [IsProbabilityMeasure P] {σ2 : ℝ} (h : OLSAssumptions P y x β)
    (h27 : Assumption27 P y x β σ2) :
    TendstoInMeasure P (olsS2L y x) atTop (fun _ => σ2) ∧
      PlimMat P (sHom y x) (σ2 • sigmaXX P x) := by
  obtain ⟨hint, hE⟩ := homo_integral_sq (h.meas_x 0) h27
  have hs := prop_2_2 h hint
  rw [hE] at hs
  refine ⟨hs, fun i j => ?_⟩
  have := cmt_plim_mul hs (setup_plim_sxx h i j)
  exact this

/-- Hayashi, **Proposition 2.5 (b)** (p. 129): under Assumptions 2.1–2.5 and 2.7,
`Avar(b)^ = s²S_xx⁻¹ →p σ²Σ_xx⁻¹ = Avar(b)`. -/
theorem prop_2_5_b [IsProbabilityMeasure P] {σ2 : ℝ} (h : OLSAssumptions P y x β)
    (h27 : Assumption27 P y x β σ2) :
    PlimMat P (fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹) (σ2 • (sigmaXX P x)⁻¹) := by
  have hs := (homo_plim_sHom h h27).1
  have hA := cmt_plimMat_inv (setup_plim_sxx h) h.rank
  intro i j
  have := cmt_plim_mul hs (hA i j)
  exact this

/-- Hayashi, **Proposition 2.5 (c)**, `t` part (p. 129): under Assumptions 2.1–2.5 and 2.7 and
`H₀ : βⱼ = β̄ⱼ`, Chapter 1's `t`-ratio (1.4.5) computed from the first `n` observations is
asymptotically `N(0, 1)`. -/
theorem prop_2_5_c_t [IsProbabilityMeasure P] {σ2 : ℝ} (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (h27 : Assumption27 P y x β σ2) (j : k) :
    TendstoInDistribution (fun n ω => tRatio (dataX x n ω) (dataY y n ω) j (β j)) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
  have hS : PlimMat P (sHom y x) (smat P y x β) := by
    rw [eq_2_6_4 (h.meas_x 0) h5.g_sq h27]
    exact (homo_plim_sHom h h27).2
  have hSm : ∀ n, Measurable (sHom y x n) := fun n =>
    (homo_measurable_s2 h.meas_y h.meas_x n).smul (setup_measurable_sxx h.meas_x n)
  have ht := prop_2_3_a h h5 hS hSm j
  refine setup_tendstoInDistribution_congr ht 1 (fun n hn ω => (eq_2_6_3 y x hn ω j (β j)).symm)
    fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (measurable_const' fun ω ω' => ?_).aemeasurable
    rw [Subsingleton.elim (dataX x 0 ω) (dataX x 0 ω'),
      Subsingleton.elim (dataY y 0 ω) (dataY y 0 ω')]
  · have hm : Measurable (tRobust y x (sHom y x) j (β j) n) :=
      (measurable_const.mul (((covstat_measurable_coord j).comp
        (setup_measurable_olsB h.meas_y h.meas_x n)).sub measurable_const)).div
        (Real.continuous_sqrt.measurable.comp (test_measurable_avarHat h.meas_x hSm n).eval_matrix)
    have he : (fun ω => tRatio (dataX x n ω) (dataY y n ω) j (β j)) =
        tRobust y x (sHom y x) j (β j) n := funext fun ω => eq_2_6_3 y x hn ω j (β j)
    rw [he]
    exact hm.aemeasurable

/-- `sHom` is measurable. -/
theorem homo_measurable_sHom (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (n : ℕ) : Measurable (sHom y x n) :=
  (homo_measurable_s2 hy hx n).smul (setup_measurable_sxx hx n)

/-- Hayashi, **Proposition 2.5 (c)**, `F` part (p. 129): under Assumptions 2.1–2.5 and 2.7 and
`H₀ : Rβ = r` (`R` of full row rank), `#r·F` with Chapter 1's `F` ratio (1.4.9) is
asymptotically `χ²(#r)`. -/
theorem prop_2_5_c_F {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] [IsProbabilityMeasure P] {σ2 : ℝ}
    (h : OLSAssumptions P y x β) (h5 : Assumption25 P y x β) (h27 : Assumption27 P y x β σ2)
    (R : Matrix q k ℝ) (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q)
    (h0 : mulVecE R β = r) :
    TendstoInDistribution
      (fun n ω => (Fintype.card q : ℝ) * fWald (dataX x n ω) (dataY y n ω) R r.ofLp) atTop id
      (fun _ => P) (chiSq (Fintype.card q)) := by
  have hS : PlimMat P (sHom y x) (smat P y x β) := by
    rw [eq_2_6_4 (h.meas_x 0) h5.g_sq h27]
    exact (homo_plim_sHom h h27).2
  have hSm := homo_measurable_sHom h.meas_y h.meas_x
  have hW := prop_2_3_b h h5 hS hSm R hR r h0
  refine setup_tendstoInDistribution_congr hW 1 (fun n hn ω => (homo_wald_eq_F y x hn ω R r).symm)
    fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (measurable_const' fun ω ω' => ?_).aemeasurable
    rw [Subsingleton.elim (dataX x 0 ω) (dataX x 0 ω'),
      Subsingleton.elim (dataY y 0 ω) (dataY y 0 ω')]
  · have hb := setup_measurable_olsB h.meas_y h.meas_x n
    have hv : Measurable fun ω => mulVecE R (olsB y x n ω) - r :=
      ((slutsky_continuous_mulVecE R).measurable.comp hb).sub measurable_const
    have hA : Measurable fun ω => (R * avarHat x (sHom y x) n ω * R.transpose)⁻¹ :=
      setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul
        measurable_const (test_measurable_avarHat h.meas_x hSm n)) measurable_const)
    have hm : Measurable (waldStat y x (sHom y x) R r n) :=
      measurable_const.mul ((continuous_fst.inner continuous_snd).measurable.comp
        (hv.prodMk (setup_measurable_mulVecE.comp (hA.prodMk hv))))
    have he : (fun ω => (Fintype.card q : ℝ) * fWald (dataX x n ω) (dataY y n ω) R r.ofLp) =
        waldStat y x (sHom y x) R r n := funext fun ω => homo_wald_eq_F y x hn ω R r
    rw [he]
    exact hm.aemeasurable

/-- Hayashi, **Review Question 2.6.1** (p. 130): without Assumption 2.7, the finite-sample
formula (2.6.2) `s²S_xx⁻¹` converges to `E(εᵢ²)Σ_xx⁻¹`, which equals `Avar(b)` (2.3.4) if and
only if `S = E(εᵢ²)Σ_xx`: in general (2.6.2) is not consistent for `Avar(b)`. -/
theorem homo_review_2_6_1 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (he : Integrable (fun ω => olsErr y x β 0 ω ^ 2) P) :
    PlimMat P (fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹)
        ((∫ ω, olsErr y x β 0 ω ^ 2 ∂P) • (sigmaXX P x)⁻¹) ∧
      ((∫ ω, olsErr y x β 0 ω ^ 2 ∂P) • (sigmaXX P x)⁻¹ = avar P y x β ↔
        smat P y x β = (∫ ω, olsErr y x β 0 ω ^ 2 ∂P) • sigmaXX P x) := by
  set c := ∫ ω, olsErr y x β 0 ω ^ 2 ∂P
  have hs := prop_2_2 h he
  have hA := cmt_plimMat_inv (setup_plim_sxx h) h.rank
  refine ⟨fun i j => ?_, ⟨fun hc => ?_, fun hS => ?_⟩⟩
  · have := cmt_plim_mul hs (hA i j)
    exact this
  · have hu : IsUnit (sigmaXX P x).det := isUnit_iff_ne_zero.2 h.rank
    have h1 : sigmaXX P x * avar P y x β * sigmaXX P x = smat P y x β := by
      rw [avar, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    rw [← h1, ← hc, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hu, Matrix.smul_mul,
      Matrix.one_mul]
  · rw [avar, hS, homo_inv_smul_inv]

end Hayashi.LargeSampleTheory
