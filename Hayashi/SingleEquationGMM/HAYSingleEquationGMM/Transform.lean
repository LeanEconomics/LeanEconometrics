/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.JTest

/-!
# Linear combinations of instruments

Hayashi, *Econometrics* (2000), Review Questions 3.3.8 (p. 204) and 3.5.8 (pp. 216–217). The
transformed instruments `x̂ᵢ = Axᵢ` (`A` a `q × K` matrix) are used again for the subset tests
of §3.6 (`x_{i1} = F'xᵢ`).

Proved:
* the sample and population moments of `Axᵢ` (`trans_sxz`, `trans_sxy`, `trans_gbar`,
  `trans_sigmaXZ`, `trans_smat`);
* linear combinations of a martingale difference sequence are one (`trans_mds`);
* **Review Question 3.3.8**: if Assumptions 3.1–3.4 hold for `xᵢ` and `AΣ_xz` has full column
  rank, they hold for `Axᵢ`; if moreover Assumption 3.5 holds for `xᵢ` and `A` has full row rank,
  it holds for `Axᵢ` (with `S` replaced by `ASA'`); Assumption 3.6 carries over too
  (`review_3_3_8`, `trans_assumption35`, `trans_assumption36`);
* **Review Question 3.5.8**: GMM with the orthogonality conditions `A E(gᵢ) = 0` is GMM with
  `Ŵ = A'(AŜA')⁻¹A` (`review_3_5_8_a`), and when `q = K` with `A` nonsingular it coincides with the
  efficient GMM estimator of `E(gᵢ) = 0` (`review_3_5_8_b`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l q : Type*} [Fintype k] [Fintype l]
  [Fintype q] [DecidableEq k] [DecidableEq l] [DecidableEq q]

/-- Hayashi, Review Question 3.3.8 (p. 204): the transformed instruments `x̂ᵢ = Axᵢ`. -/
noncomputable def xTrans (A : Matrix q k ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → EuclideanSpace ℝ q :=
  fun t ω => mulVecE A (x t ω)

omit mΩ [DecidableEq k] [DecidableEq l] [DecidableEq q] [Fintype l] [Fintype q] in
/-- `S_x̂z = AS_xz`. -/
theorem trans_sxz (A : Matrix q k ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (z : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    sxz (xTrans A x) z n ω = A * sxz x z n ω := by
  ext a b
  simp only [gset_sxz_apply, Matrix.mul_apply, xTrans, slutsky_mulVecE_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring

omit mΩ [DecidableEq k] [DecidableEq l] [DecidableEq q] in
/-- `s_x̂y = As_xy`. -/
theorem trans_sxy (A : Matrix q k ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) : sxy y (xTrans A x) n ω = mulVecE A (sxy y x n ω) := by
  ext a
  simp only [sxy, sampleMean, xTrans, slutsky_mulVecE_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by ring

omit mΩ [Fintype q] [DecidableEq k] [DecidableEq l] [DecidableEq q] in
/-- `ĝᵢ = x̂ᵢεᵢ = Agᵢ`. -/
theorem trans_g (A : Matrix q k ℝ) (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (t : ℕ) (ω : Ω) :
    gmmG y z (xTrans A x) δ t ω = mulVecE A (gmmG y z x δ t ω) := by
  simp only [gmmG, xTrans, ols_mulVecE_smul]

omit mΩ [DecidableEq k] [DecidableEq l] [DecidableEq q] in
/-- `ḡ` for `x̂ᵢ` is `Aḡ`. -/
theorem trans_gbar (A : Matrix q k ℝ) (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δ : EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    gbarG y z (xTrans A x) δ n ω = mulVecE A (gbarG y z x δ n ω) := by
  ext a
  simp only [gbarG, sampleMean, trans_g, slutsky_mulVecE_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by ring

omit [Fintype l] [DecidableEq k] [DecidableEq l] [DecidableEq q] [Fintype q] in
/-- `Σ_x̂z = AΣ_xz` when the cross moments exist. -/
theorem trans_sigmaXZ {P : Measure Ω} (A : Matrix q k ℝ) {x : ℕ → Ω → EuclideanSpace ℝ k}
    {z : ℕ → Ω → EuclideanSpace ℝ l} (hxz : ∀ a b, Integrable (fun ω => x 0 ω a * z 0 ω b) P) :
    sigmaXZ P (xTrans A x) z = A * sigmaXZ P x z := by
  ext a b
  simp only [sigmaXZ, Matrix.of_apply, Matrix.mul_apply, xTrans, slutsky_mulVecE_apply,
    Finset.sum_mul]
  rw [integral_finsetSum _ fun c _ => ?_]
  · exact Finset.sum_congr rfl fun c _ => by rw [← integral_const_mul]; simp only [mul_assoc]
  · simpa only [mul_assoc] using (hxz c b).const_mul (A a c)

omit [DecidableEq k] [DecidableEq l] [DecidableEq q] [Fintype q] in
/-- `S` for `x̂ᵢ` is `ASA'` when `S` is finite. -/
theorem trans_smat {P : Measure Ω} (A : Matrix q k ℝ) {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (hg2 : MemLp (gmmG y z x δ 0) 2 P) :
    smatG P y z (xTrans A x) δ = A * smatG P y z x δ * A.transpose := by
  ext a b
  set g := gmmG y z x δ 0
  have hint : ∀ c d, Integrable (fun ω => g ω c * g ω d) P :=
    fun c d => (lln_memLp_two_coord hg2 c).integrable_mul (lln_memLp_two_coord hg2 d)
  have hpt : ∀ ω, (∑ c, A a c * g ω c) * (∑ d, A b d * g ω d) =
      ∑ c, ∑ d, (A a c * A b d) * (g ω c * g ω d) := fun ω => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have hL : smatG P y z (xTrans A x) δ a b =
      ∑ c, ∑ d, (A a c * A b d) * ∫ ω, g ω c * g ω d ∂P := by
    simp only [smatG, Matrix.of_apply, trans_g, slutsky_mulVecE_apply]
    rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun d _ => (hint c d).const_mul _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum _ fun d _ => (hint c d).const_mul _]
    exact Finset.sum_congr rfl fun d _ => integral_const_mul _ _
  rw [hL]
  simp only [smatG, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring

omit [Fintype q] [DecidableEq k] [DecidableEq l] [DecidableEq q] in
/-- Linear combinations of a vector martingale difference sequence are a martingale difference
sequence (with respect to the same filtration). -/
theorem trans_mds {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → EuclideanSpace ℝ k} (hg : IsMDSVec P ℱ g) (A : Matrix q k ℝ) :
    IsMDSVec P ℱ (fun t ω => mulVecE A (g t ω)) := by
  intro a
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · simp only [slutsky_mulVecE_apply]
    exact (Finset.measurable_sum _ fun c _ =>
      (((hg c).1 t).measurable.const_mul (A a c))).stronglyMeasurable
  · simp only [slutsky_mulVecE_apply]
    exact integrable_finsetSum _ fun c _ => ((hg c).2.1 t).const_mul _
  · simp only [slutsky_mulVecE_apply]
    have h1 : P[fun ω => ∑ c, A a c * g t ω c | ℱ t] =ᵐ[P]
        ∑ c, P[fun ω => A a c * g t ω c | ℱ t] := by
      have := condExp_finsetSum (m := ℱ t) (μ := P) (s := Finset.univ)
        (f := fun c ω => A a c * g t ω c) fun c _ => ((hg c).2.1 t).const_mul _
      simpa [Finset.sum_fn] using this
    refine h1.trans ?_
    have h2 : ∀ c, P[fun ω => A a c * g t ω c | ℱ t] =ᵐ[P] 0 := fun c => by
      have := condExp_smul (A a c) (fun ω => g t ω c) (ℱ t) (μ := P)
      have e : (fun ω => A a c * g t ω c) = (A a c • fun ω => g t ω c) := by
        funext ω; simp
      rw [e]
      refine this.trans ?_
      filter_upwards [(hg c).2.2 t] with ω hω
      simp [hω]
    have h3 : ∀ᵐ ω ∂P, ∀ c, P[fun ω => A a c * g t ω c | ℱ t] ω = 0 :=
      ae_all_iff.2 fun c => h2 c
    filter_upwards [h3] with ω hω
    simp [Finset.sum_apply, hω]

omit [DecidableEq q] in
omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, **Review Question 3.3.8** (p. 204), Assumptions 3.1–3.4: if they hold for `xᵢ` and
`AΣ_xz` has full column rank, they hold for `x̂ᵢ = Axᵢ` (`Σ_x̂z = AΣ_xz`). -/
theorem review_3_3_8 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) (A : Matrix q k ℝ)
    (hA : (A * sigmaXZ P x z).rank = Fintype.card l) :
    GMMAssumptions P y z (xTrans A x) δ := by
  classical
  have hxm : ∀ t, Measurable (xTrans A x t) := fun t =>
    (slutsky_continuous_mulVecE A).measurable.comp (h.meas_x t)
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k =>
      (w.1, w.2.1, mulVecE A w.2.2) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((slutsky_continuous_mulVecE A).measurable.comp (measurable_snd.comp measurable_snd)))
  obtain ⟨hst, herg⟩ := gset_erg_comp h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hf
  have hgfun : gmmG y z (xTrans A x) δ = fun t ω => mulVecE A (gmmG y z x δ t ω) :=
    funext fun t => funext fun ω => trans_g A y z x δ t ω
  obtain ⟨hgst, -⟩ := gset_erg_g h.meas_y h.meas_z h.meas_x h.stationary h.ergodic δ
  have hgint : ∀ t, Integrable (gmmG y z x δ t) P := fun t =>
    (stat_identDistrib (gset_measurable_g h.meas_y h.meas_z h.meas_x δ) hgst t).integrable_iff.2
      h.g_int
  refine ⟨h.meas_y, h.meas_z, hxm, hst, herg, fun a b => ?_, ?_, fun t a => ?_, ?_⟩
  · simp only [xTrans, slutsky_mulVecE_apply, Finset.sum_mul]
    exact integrable_finsetSum _ fun c _ => by
      simpa only [mul_assoc] using (h.xz_int c b).const_mul (A a c)
  · rw [hgfun]
    exact (Matrix.toEuclideanLin A).toContinuousLinearMap.integrable_comp h.g_int
  · have hc : ∀ c, Integrable (fun ω => x t ω c * olsErr y z δ t ω) P := fun c => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) c).integrable_comp (hgint t)
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp [gmmG, mul_comm]
    simp only [xTrans, slutsky_mulVecE_apply, Finset.sum_mul]
    rw [integral_finsetSum _ fun c _ => by
      simpa only [mul_assoc] using (hc c).const_mul (A a c)]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp_rw [mul_assoc]
    rw [integral_const_mul, h.orthogonality t c, mul_zero]
  · rw [trans_sigmaXZ A h.xz_int]
    exact hA

omit [DecidableEq l] in
/-- Hayashi, **Review Question 3.3.8** (p. 204), Assumption 3.5: if it holds for `xᵢ` and `A`
(`q × K`, `q ≤ K`) has full row rank, it holds for `x̂ᵢ = Axᵢ`, with `S` replaced by `ASA'`. -/
theorem trans_assumption35 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h5 : Assumption35 P y z x δ) (A : Matrix q k ℝ) (hA : A.rank = Fintype.card q) :
    Assumption35 P y z (xTrans A x) δ ∧
      smatG P y z (xTrans A x) δ = A * smatG P y z x δ * A.transpose := by
  classical
  have hgfun : gmmG y z (xTrans A x) δ = fun t ω => mulVecE A (gmmG y z x δ t ω) :=
    funext fun t => funext fun ω => trans_g A y z x δ t ω
  have hS := trans_smat A h5.g_sq
  obtain ⟨ℱ, hmds⟩ := h5.mds
  refine ⟨⟨⟨ℱ, ?_⟩, ?_, ?_⟩, hS⟩
  · rw [hgfun]; exact trans_mds hmds A
  · rw [hgfun]
    exact h5.g_sq.of_le_mul (c := ∑ i, ∑ j, |A i j|)
      ((slutsky_continuous_mulVecE A).comp_aestronglyMeasurable h5.g_sq.aestronglyMeasurable)
      (ae_of_all _ fun ω => slutsky_norm_mulVecE_le A _)
  · rw [hS]
    have h1 := (theorem_A_4_1 (smatG P y z x δ) A.transpose).2 (gset_smat_posDef h5)
      (by rw [Matrix.rank_transpose, hA])
    rw [Matrix.transpose_transpose] at h1
    exact h1.det_pos.ne'

omit [Fintype l] [Fintype q] [DecidableEq k] [DecidableEq l] [DecidableEq q] in
/-- Hayashi, Review Question 3.3.8: Assumption 3.6 carries over to `x̂ᵢ = Axᵢ`. -/
theorem trans_assumption36 {P : Measure Ω} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (h36 : Assumption36 P z x) (A : Matrix q k ℝ) :
    Assumption36 P z (xTrans A x) := by
  intro a b
  simp only [xTrans, slutsky_mulVecE_apply, Finset.sum_mul]
  exact memLp_finsetSum _ fun c _ => by simpa only [mul_assoc] using (h36 c b).const_mul (A a c)

omit [Fintype q] [DecidableEq k] [DecidableEq q] in
/-- `(AS)'W(AS) = S'(A'WA)S` and `(AS)'W(Ab) = S'(A'WA)b`: GMM on the moments `Agₙ` with weight
`W` is GMM on `gₙ` with weight `A'WA`. -/
theorem trans_gmmCoef [Fintype q] (A : Matrix q k ℝ) (Sxz : Matrix k l ℝ) (W : Matrix q q ℝ)
    (b : EuclideanSpace ℝ k) :
    gmmCoef (A * Sxz) W (mulVecE A b) = gmmCoef Sxz (A.transpose * W * A) b := by
  rw [gmmCoef, gmmCoef, an_mulVecE_mulVecE, Matrix.transpose_mul]
  congr 1
  simp only [Matrix.mul_assoc]

omit mΩ [DecidableEq k] in
/-- Hayashi, **Review Question 3.5.8** (pp. 216–217): the efficient GMM estimator exploiting
`A E(gᵢ) = 0` (instruments `Axᵢ`, `S_xz`, `s_xy`, `S` replaced by `AS_xz`, `As_xy`, `AŜA'`) is
(3.4.8) with `Ŵ = A'(AŜA')⁻¹A`. -/
theorem review_3_5_8_a (A : Matrix q k ℝ) (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Shat : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) :
    gmmEst y z (xTrans A x) (fun n ω => (A * Shat n ω * A.transpose)⁻¹) n ω =
      gmmEst y z x (fun n ω => A.transpose * (A * Shat n ω * A.transpose)⁻¹ * A) n ω := by
  simp only [gmmEst, trans_sxz, trans_sxy, trans_gmmCoef]

omit mΩ in
/-- Hayashi, **Review Question 3.5.8** (p. 217): if `q = K` and `A` is nonsingular, the efficient
GMM estimator with `AE(gᵢ) = 0` is numerically the efficient GMM estimator with `E(gᵢ) = 0`. -/
theorem review_3_5_8_b (A : Matrix k k ℝ) (hA : A.det ≠ 0) (y : ℕ → Ω → ℝ)
    (z : ℕ → Ω → EuclideanSpace ℝ l) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (Shat : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) :
    gmmEst y z (xTrans A x) (fun n ω => (A * Shat n ω * A.transpose)⁻¹) n ω =
      gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω := by
  rw [review_3_5_8_a]
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hAt : IsUnit A.transpose.det := by rwa [Matrix.det_transpose]
  have e : A.transpose * (A * Shat n ω * A.transpose)⁻¹ * A = (Shat n ω)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc A.transpose * (A.transpose⁻¹ * ((Shat n ω)⁻¹ * A⁻¹)) * A
        = (A.transpose * A.transpose⁻¹) * (Shat n ω)⁻¹ * (A⁻¹ * A) := by
          simp only [Matrix.mul_assoc]
      _ = (Shat n ω)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hAt, Matrix.nonsing_inv_mul _ hAu, Matrix.one_mul,
            Matrix.mul_one]
  simp only [gmmEst, e]

end Hayashi.SingleEquationGMM
