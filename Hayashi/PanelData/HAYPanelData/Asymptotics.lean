/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYPanelData.Within
import HAYLargeSampleTheory.Setup
import EMFAsymptotics.CLT
import EMFAsymptotics.Slutsky

/-!
# Large-sample theory of the fixed-effects estimator

Hayashi, *Econometrics* (2000), §5.2, pp. 330–336, and §5.3, p. 340: the estimator (5.2.4) and
its sampling error (5.2.5), and the asymptotic theory behind Propositions 5.1, 5.3 and 5.4.

The sample is i.i.d. across individuals `i` (F4's `RandomSample` of an observation `Xᵢ` in an
arbitrary measurable space `O`). The transformed regressors `F̃ᵢ = F̃(Xᵢ)` (`M × #β`) and the
transformed errors `η̃ᵢ = η̃(Xᵢ)` are measurable functions of the observation, and
`ỹᵢ = F̃ᵢβ + η̃ᵢ` (5.2.1). This covers the balanced panel (`F̃ = QF`, `η̃ = Qη`, Proposition 5.1)
and the unbalanced panel (`F̃ = QᵢFᵢ` with the annihilator of the selection vector, Proposition
5.4) at once. The fixed-effects estimator is `β̂ = ((1/n)Σ F̃ᵢ'F̃ᵢ)⁻¹(1/n)Σ F̃ᵢ'ỹᵢ` (`feEstT`).

Proved, by Kolmogorov's strong law and the Lindeberg–Levy central limit theorem (F4):
* the sampling identity `(1/n)ΣF̃ᵢ'ỹᵢ = ((1/n)ΣF̃ᵢ'F̃ᵢ)β + (1/n)ΣF̃ᵢ'η̃ᵢ` and (5.2.5)
  (`feasy_sampling`, `eq_5_2_5_generic`);
* consistency when `E(F̃ᵢ'η̃ᵢ) = 0` and `E(F̃ᵢ'F̃ᵢ)` is nonsingular (`feasy_consistent`);
* asymptotic normality with `Avar(β̂) = [E(F̃'F̃)]⁻¹E(F̃'η̃η̃'F̃)[E(F̃'F̃)]⁻¹` (5.2.23)
  (`feasy_normal`); the middle matrix need only be positive semi-definite;
* the plim of `(1/n)Σ(aᵢ − Bᵢdₙ)(aᵢ − Bᵢdₙ)'` when `dₙ →p 0` (`feasy_resid_plim`), which gives
  the consistency of `V̂` (5.2.9) (`feasy_plim_Vhat`) and of the robust estimate (5.2.24)
  (`feasy_robust_avar`), and of the homoskedastic estimate (5.2.8) (`feasy_homo_avar`).
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open Econometrics.Asymptotics Hayashi.LargeSampleTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι p O : Type*} [Fintype ι] [Fintype p]
  [DecidableEq p] [MeasurableSpace O]

/-! ### The estimator -/

/-- `F̃ᵢ'v` as a Euclidean vector. -/
noncomputable def feFv (F : Matrix ι p ℝ) (v : ι → ℝ) : EuclideanSpace ℝ p :=
  WithLp.toLp 2 (Fᵀ *ᵥ v)

/-- Hayashi, (5.2.4), p. 330: `(1/n)Σᵢ F̃ᵢ'F̃ᵢ`. -/
noncomputable def feSFF (Ft : ℕ → Ω → Matrix ι p ℝ) (n : ℕ) (ω : Ω) : Matrix p p ℝ :=
  sampleMeanMat (fun i ω => (Ft i ω)ᵀ * Ft i ω) n ω

/-- Hayashi, (5.2.4), p. 330: `(1/n)Σᵢ F̃ᵢ'ỹᵢ`. -/
noncomputable def feSFy (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ p :=
  sampleMean (fun i ω => feFv (Ft i ω) (yt i ω)) n ω

/-- Hayashi, **(5.2.4)**, p. 330: the fixed-effects estimator on transformed data,
`β̂ = ((1/n)Σᵢ F̃ᵢ'F̃ᵢ)⁻¹(1/n)Σᵢ F̃ᵢ'ỹᵢ` (`0` if the matrix is singular). -/
noncomputable def feEstT (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ p :=
  mulVecE (feSFF Ft n ω)⁻¹ (feSFy Ft yt n ω)

/-- `E(F̃ᵢ'F̃ᵢ)`. -/
noncomputable def feA (P : Measure Ω) (FO : O → Matrix ι p ℝ) (X : ℕ → Ω → O) :
    Matrix p p ℝ :=
  Matrix.of fun a b => ∫ ω, ((FO (X 0 ω))ᵀ * FO (X 0 ω)) a b ∂P

/-- `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)`. -/
noncomputable def feS (P : Measure Ω) (FO : O → Matrix ι p ℝ) (eO : O → ι → ℝ)
    (X : ℕ → Ω → O) : Matrix p p ℝ :=
  Matrix.of fun a b => ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a *
    feFv (FO (X 0 ω)) (eO (X 0 ω)) b ∂P

/-! ### Algebra -/

omit [DecidableEq p] in
omit [Fintype p] in
/-- Coordinates of `F'v`. -/
theorem feasy_feFv_apply (F : Matrix ι p ℝ) (v : ι → ℝ) (a : p) :
    feFv F v a = ∑ m, F m a * v m := by
  simp [feFv, Matrix.mulVec, dotProduct]

omit [DecidableEq p] in
/-- `F'(Fβ + η) = (F'F)β + F'η`. -/
theorem feasy_feFv_add (F : Matrix ι p ℝ) (β : EuclideanSpace ℝ p) (e : ι → ℝ) :
    feFv F (F *ᵥ β.ofLp + e) = mulVecE (Fᵀ * F) β + feFv F e := by
  simp only [feFv, mulVecE, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rfl

omit [Fintype ι] [DecidableEq p] in
omit mΩ in
/-- The sample mean of `Mᵢβ` is `((1/n)ΣMᵢ)β`. -/
theorem feasy_sampleMean_mulVecE {q : Type*} [Fintype q] (M : ℕ → Ω → Matrix q p ℝ)
    (β : EuclideanSpace ℝ p) (n : ℕ) (ω : Ω) :
    sampleMean (fun i ω => mulVecE (M i ω) β) n ω = mulVecE (sampleMeanMat M n ω) β := by
  ext a
  simp only [sampleMean, sampleMeanMat, mulVecE, PiLp.smul_apply, smul_eq_mul,
    Matrix.smul_mulVec, Matrix.sum_mulVec, WithLp.ofLp_toLp]
  rw [WithLp.ofLp_sum]
  simp [Finset.sum_apply]

omit [Fintype ι] [Fintype p] [DecidableEq p] in
omit mΩ in
/-- The sample mean of a sum. -/
theorem feasy_sampleMean_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y Z : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    sampleMean (fun i ω => Y i ω + Z i ω) n ω = sampleMean Y n ω + sampleMean Z n ω := by
  simp [sampleMean, Finset.sum_add_distrib, smul_add]

omit [DecidableEq p] in
omit mΩ in
/-- Hayashi, (5.2.1)–(5.2.5), p. 331: with `ỹᵢ = F̃ᵢβ + η̃ᵢ`,
`(1/n)ΣF̃ᵢ'ỹᵢ = ((1/n)ΣF̃ᵢ'F̃ᵢ)β + (1/n)ΣF̃ᵢ'η̃ᵢ`. -/
theorem feasy_sampling (Ft : ℕ → Ω → Matrix ι p ℝ) (et : ℕ → Ω → ι → ℝ)
    (β : EuclideanSpace ℝ p) (n : ℕ) (ω : Ω) :
    feSFy Ft (fun i ω => Ft i ω *ᵥ β.ofLp + et i ω) n ω =
      mulVecE (feSFF Ft n ω) β + feSFy Ft et n ω := by
  simp only [feSFy, feasy_feFv_add, feasy_sampleMean_add, feasy_sampleMean_mulVecE, feSFF]

omit mΩ in
/-- Hayashi, **(5.2.5)**, p. 331: the sampling error
`β̂ − β = ((1/n)ΣF̃ᵢ'F̃ᵢ)⁻¹(1/n)ΣF̃ᵢ'η̃ᵢ` on samples with `ΣF̃ᵢ'F̃ᵢ` nonsingular. -/
theorem eq_5_2_5_generic (Ft : ℕ → Ω → Matrix ι p ℝ) (et : ℕ → Ω → ι → ℝ)
    (β : EuclideanSpace ℝ p) (n : ℕ) (ω : Ω) (hA : (feSFF Ft n ω).det ≠ 0) :
    feEstT Ft (fun i ω => Ft i ω *ᵥ β.ofLp + et i ω) n ω - β =
      mulVecE (feSFF Ft n ω)⁻¹ (feSFy Ft et n ω) := by
  rw [feEstT, feasy_sampling]
  ext a
  simp [mulVecE, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)]

omit mΩ in
/-- The decomposition `β̂ − β = Â⁻¹ḡ + (Â⁻¹Â − I)β`, valid on every sample. -/
theorem feasy_decomp (Ft : ℕ → Ω → Matrix ι p ℝ) (et : ℕ → Ω → ι → ℝ)
    (β : EuclideanSpace ℝ p) (n : ℕ) (ω : Ω) :
    feEstT Ft (fun i ω => Ft i ω *ᵥ β.ofLp + et i ω) n ω - β =
      mulVecE (feSFF Ft n ω)⁻¹ (feSFy Ft et n ω) +
        mulVecE ((feSFF Ft n ω)⁻¹ * feSFF Ft n ω - 1) β := by
  rw [feEstT, feasy_sampling]
  ext a
  simp only [mulVecE, PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_add,
    Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.sub_apply]
  ring

/-! ### Limits -/

omit [Fintype ι] [DecidableEq p] in
/-- `A(cv) = c(Av)`. -/
theorem feasy_mulVecE_smul (A : Matrix ι p ℝ) (c : ℝ) (v : EuclideanSpace ℝ p) :
    mulVecE A (c • v) = c • mulVecE A v := by
  ext a
  simp [mulVecE, Matrix.mulVec_smul]

omit [Fintype ι] [DecidableEq p] in
/-- `ω ↦ A(ω)v(ω)` is measurable. -/
theorem feasy_measurable_mulVec {q : Type*} {A : Ω → Matrix q p ℝ} (hA : Measurable A)
    {v : Ω → p → ℝ} (hv : Measurable v) : Measurable fun ω => A ω *ᵥ v ω := by
  refine measurable_pi_iff.2 fun m => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun a _ => hA.eval_matrix.mul ((measurable_pi_apply a).comp hv)

omit [DecidableEq p] in
omit [Fintype p] in
/-- `F̃ᵢ'F̃ᵢ` is a measurable function of the observation. -/
theorem feasy_measurable_FF {FO : O → Matrix ι p ℝ} (hF : Measurable FO) :
    Measurable fun o => (FO o)ᵀ * FO o :=
  setup_measurable_matMul (Measurable.of_eval_matrix _ fun _ _ => hF.eval_matrix) hF

omit [DecidableEq p] [Fintype p] in
/-- `F̃ᵢ'η̃ᵢ` is a measurable function of the observation. -/
theorem feasy_measurable_Fv [Finite p] {FO : O → Matrix ι p ℝ} (hF : Measurable FO)
    {eO : O → ι → ℝ} (he : Measurable eO) : Measurable fun o => feFv (FO o) (eO o) := by
  have := Fintype.ofFinite p
  refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
  refine measurable_pi_iff.2 fun a => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun m _ =>
    (hF.eval_matrix).mul ((measurable_pi_apply m).comp he)

omit [DecidableEq p] in
omit [Fintype p] [MeasurableSpace O] in
/-- The entries of `F̃'F̃` are integrable when the products `f̃ₘₐf̃ₕᵦ` are. -/
theorem feasy_integrable_FF {P : Measure Ω} {X : ℕ → Ω → O} {FO : O → Matrix ι p ℝ}
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P) (a b : p) :
    Integrable (fun ω => ((FO (X 0 ω))ᵀ * FO (X 0 ω)) a b) P := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact integrable_finsetSum _ fun m _ => hFF m a b

omit [DecidableEq p] in
omit [Fintype p] [MeasurableSpace O] in
/-- The coordinates of `F̃'η̃` are integrable when the products `f̃ₘₐη̃ₘ` are. -/
theorem feasy_integrable_Fv {P : Measure Ω} {X : ℕ → Ω → O} {FO : O → Matrix ι p ℝ}
    {eO : O → ι → ℝ} (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P)
    (a : p) : Integrable (fun ω => feFv (FO (X 0 ω)) (eO (X 0 ω)) a) P := by
  simp only [feasy_feFv_apply]
  exact integrable_finsetSum _ fun m _ => hFe m a

omit [DecidableEq p] in
omit [Fintype p] in
/-- `(1/n)ΣF̃ᵢ'F̃ᵢ →p E(F̃ᵢ'F̃ᵢ)` (Kolmogorov's strong law, element by element). -/
theorem feasy_plim_SFF {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO)
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P) :
    PlimMat P (feSFF (fun i ω => FO (X i ω))) (feA P FO X) := fun a b =>
  (lln_matrix hX (M := fun o => (FO o)ᵀ * FO o)
    (fun _ _ => (feasy_measurable_FF hF).eval_matrix) (feasy_integrable_FF hFF) a b).2

omit [DecidableEq p] in
/-- `(1/n)ΣF̃ᵢ'η̃ᵢ →p E(F̃ᵢ'η̃ᵢ)`. -/
theorem feasy_plim_gbar {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P) :
    TendstoInMeasure P (feSFy (fun i ω => FO (X i ω)) (fun i ω => eO (X i ω))) atTop
      (fun _ => ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) ∂P) :=
  (theorem_6_2 hX (feasy_measurable_Fv hF he)
    (Integrable.of_eval_piLp fun a => feasy_integrable_Fv hFe a)).1

omit [DecidableEq p] in
omit [MeasurableSpace O] in
/-- Under the orthogonality `E(F̃ᵢ'η̃ᵢ) = 0` the mean vanishes. -/
theorem feasy_mean_zero {P : Measure Ω} {X : ℕ → Ω → O} {FO : O → Matrix ι p ℝ}
    {eO : O → ι → ℝ} (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0) :
    ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) ∂P = 0 := by
  ext a
  have hint := Integrable.of_eval_piLp (μ := P) fun a => feasy_integrable_Fv hFe a
  rw [show (∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) ∂P) a =
      ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P from
    clt_integral_euclidean_apply hint a, horth a]
  rfl

/-- **Consistency** of the fixed-effects estimator (Hayashi, Propositions 5.1(a), 5.3(a) and
5.4, pp. 331, 336, 340): for an i.i.d. sample with `E(F̃ᵢ'η̃ᵢ) = 0` and `E(F̃ᵢ'F̃ᵢ)`
nonsingular, `β̂ →p β`. -/
theorem feasy_consistent {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P)
    (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) :
    TendstoInMeasure P (feEstT (fun i ω => FO (X i ω))
      (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω))) atTop (fun _ => β) := by
  rw [modes_tendstoInMeasure_iff_sub]
  have hAn := feasy_plim_SFF hX hF hFF
  have hg := feasy_plim_gbar hX hF he hFe
  rw [feasy_mean_zero hFe horth] at hg
  have h1 := setup_plim_mulVecE (cmt_plimMat_inv hAn hA) hg
  have h2 := setup_plim_inv_mul_sub hAn hA (fun _ => 1) β
  have h3 := cmt_plim_add h1 h2
  refine h3.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · simp only [one_smul, feasy_decomp]
  · ext a
    simp [mulVecE]

omit [DecidableEq p] in
omit [Fintype p] in
/-- `(1/n)ΣF̃ᵢ'F̃ᵢ` is measurable. -/
theorem feasy_measurable_SFF {X : ℕ → Ω → O} (hX : ∀ i, Measurable (X i))
    {FO : O → Matrix ι p ℝ} (hF : Measurable FO) (n : ℕ) :
    Measurable (feSFF (fun i ω => FO (X i ω)) n) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [feSFF, lln_sampleMeanMat_apply]
  exact randomSample_measurable_sampleMean
    (fun i => ((feasy_measurable_FF hF).eval_matrix).comp (hX i)) n

/-- The fixed-effects estimator is measurable. -/
theorem feasy_measurable_est {X : ℕ → Ω → O} (hX : ∀ i, Measurable (X i))
    {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {yt : ℕ → Ω → ι → ℝ}
    (hy : ∀ i, Measurable (yt i)) (n : ℕ) :
    Measurable (feEstT (fun i ω => FO (X i ω)) yt n) := by
  have hv : ∀ i, Measurable fun ω => feFv (FO (X i ω)) (yt i ω) := fun i => by
    have h := feasy_measurable_Fv (O := O × (ι → ℝ)) (FO := fun o => FO o.1) (eO := fun o => o.2)
      (hF.comp measurable_fst) measurable_snd
    exact h.comp ((hX i).prodMk (hy i))
  exact setup_measurable_mulVecE.comp ((setup_measurable_inv.comp
    (feasy_measurable_SFF hX hF n)).prodMk (randomSample_measurable_sampleMean hv n))

omit [DecidableEq p] in
omit [Fintype p] [MeasurableSpace O] in
/-- `E(F̃'F̃)` is symmetric. -/
theorem feasy_feA_transpose (P : Measure Ω) (FO : O → Matrix ι p ℝ) (X : ℕ → Ω → O) :
    (feA P FO X)ᵀ = feA P FO X := by
  ext a b
  simp only [feA, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply]
  exact integral_congr_ae (ae_of_all _ fun ω => Finset.sum_congr rfl fun m _ => mul_comm _ _)

omit [DecidableEq p] in
omit [Fintype p] [MeasurableSpace O] in
/-- With `E(F̃'η̃) = 0` the covariance matrix of `F̃'η̃` is `E(F̃'η̃η̃'F̃)`. -/
theorem feasy_covMat_eq {P : Measure Ω} {X : ℕ → Ω → O} {FO : O → Matrix ι p ℝ}
    {eO : O → ι → ℝ} (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0) :
    covMat P (fun ω => feFv (FO (X 0 ω)) (eO (X 0 ω))) = feS P FO eO X := by
  ext a b
  simp only [covMat, feS, Matrix.of_apply, horth, sub_zero]

/-- **Asymptotic normality** of the fixed-effects estimator (Hayashi, Propositions 5.1(a),
5.3(a) and 5.4, (5.2.23), pp. 331, 336, 340): for an i.i.d. sample with `E(F̃ᵢ'η̃ᵢ) = 0`,
`E(F̃ᵢ'F̃ᵢ)` nonsingular and `E‖F̃ᵢ'η̃ᵢ‖² < ∞`,
`√n(β̂ − β) →d N(0, [E(F̃'F̃)]⁻¹E(F̃'η̃η̃'F̃)[E(F̃'F̃)]⁻¹)`. -/
theorem feasy_normal {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hL : MemLp (fun ω => feFv (FO (X 0 ω)) (eO (X 0 ω))) 2 P)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (feEstT (fun i ω => FO (X i ω))
      (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)) n ω - β)) atTop id (fun _ => P)
      (multivariateGaussian 0 ((feA P FO X)⁻¹ * feS P FO eO X * (feA P FO X)⁻¹)) := by
  have hY : RandomSample P (fun i ω => feFv (FO (X i ω)) (eO (X i ω))) :=
    hX.comp (feasy_measurable_Fv hF he)
  have hmean : ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) ∂P = 0 := by
    ext a
    have hint := hL.integrable one_le_two
    rw [clt_integral_euclidean_apply hint a, horth a]
    rfl
  have hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      feSFy (fun i ω => FO (X i ω)) (fun i ω => eO (X i ω)) n ω) atTop id (fun _ => P)
      (multivariateGaussian 0 (feS P FO eO X)) := by
    have h := theorem_6_3 hY hL
    beta_reduce at h
    rw [hmean, feasy_covMat_eq horth] at h
    simp only [sub_zero] at h
    unfold feSFy
    exact h
  have hS : (feS P FO eO X).PosSemidef := by
    rw [← feasy_covMat_eq horth]
    exact clt_covMat_posSemidef hL
  have hAn := feasy_plim_SFF hX hF hFF
  have hAi := cmt_plimMat_inv hAn hA
  have hgm : ∀ n, Measurable (feSFy (fun i ω => FO (X i ω)) (fun i ω => eO (X i ω)) n) :=
    fun n => randomSample_measurable_sampleMean hY.measurable n
  have hAim : ∀ n, Measurable fun ω => (feSFF (fun i ω => FO (X i ω)) n ω)⁻¹ := fun n =>
    setup_measurable_inv.comp (feasy_measurable_SFF hX.measurable hF n)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (feSFF (fun i ω => FO (X i ω)) n ω)⁻¹
      (√(n : ℝ) • feSFy (fun i ω => FO (X i ω)) (fun i ω => eO (X i ω)) n ω)) P := fun n => by
    have h2 : Measurable fun ω =>
        √(n : ℝ) • feSFy (fun i ω => FO (X i ω)) (fun i ω => eO (X i ω)) n ω :=
      (hgm n).fun_const_smul _
    exact (setup_measurable_mulVecE.comp ((hAim n).prodMk h2)).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS hclt hAi hm
  rw [Matrix.transpose_nonsing_inv, feasy_feA_transpose] at h1
  have h2 := setup_plim_inv_mul_sub hAn hA (fun n => √(n : ℝ)) β
  have hyt : ∀ i, Measurable fun ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω) := fun i =>
    (feasy_measurable_mulVec (hF.comp (hX.measurable i)) measurable_const).add
      (he.comp (hX.measurable i))
  have hYm : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) • (feEstT (fun i ω => FO (X i ω))
      (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)) n ω - β)) P := fun n => by
    have h3 := feasy_measurable_est hX.measurable hF hyt n
    exact ((h3.sub measurable_const).fun_const_smul _).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hYm
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, feasy_decomp, smul_add, feasy_mulVecE_smul]
  abel

/-! ### Residual second moments -/

/-- The stacked vector `wᵢ = (aᵢ, vec Bᵢ)`. -/
def feW {q r : Type*} (a : q → ℝ) (B : Matrix q r ℝ) : q ⊕ (q × r) → ℝ :=
  Sum.elim a fun c => B c.1 c.2

/-- The selection-and-shift matrix `L(d)` with `L(d)wᵢ = aᵢ − Bᵢd`. -/
def feL {q r : Type*} [DecidableEq q] (d : r → ℝ) : Matrix q (q ⊕ (q × r)) ℝ :=
  Matrix.of fun j c => Sum.elim (fun j' => if j = j' then 1 else 0)
    (fun c' => if j = c'.1 then -d c'.2 else 0) c

omit [Fintype ι] [Fintype p] [DecidableEq p] in
/-- `L(d)w = a − Bd`. -/
theorem feasy_feL_mulVec {q r : Type*} [Fintype q] [Fintype r] [DecidableEq q] (d : r → ℝ)
    (a : q → ℝ) (B : Matrix q r ℝ) : feL d *ᵥ feW a B = a - B *ᵥ d := by
  ext j
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [feL, feW, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.sub_apply]
  rw [Finset.sum_eq_single j (fun b _ hb => Finset.sum_eq_zero fun c _ => by
    simp [Ne.symm hb]) (by simp)]
  simp [Matrix.mulVec, dotProduct, sub_eq_add_neg, Finset.sum_neg_distrib, mul_comm]

omit [Fintype ι] [Fintype p] [DecidableEq p] in
/-- `L(0)ML(0)'` picks the `(a, a)` block. -/
theorem feasy_feL_zero {q r : Type*} [Fintype q] [Fintype r] [DecidableEq q]
    (M : Matrix (q ⊕ (q × r)) (q ⊕ (q × r)) ℝ) :
    feL (0 : r → ℝ) * M * (feL (0 : r → ℝ))ᵀ = Matrix.of fun j l => M (Sum.inl j) (Sum.inl l) := by
  ext j l
  simp [feL, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply]

/-- **Residual second moments**: for an i.i.d. sample of `(aᵢ, Bᵢ)` with finite second moments
and `dₙ →p 0`, `(1/n)Σᵢ(aᵢ − Bᵢdₙ)(aᵢ − Bᵢdₙ)' →p E(aᵢaᵢ')`. -/
theorem feasy_resid_plim {q r : Type*} [Finite q] [Fintype r]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O} (hX : RandomSample P X)
    {aO : O → q → ℝ} (ha : Measurable aO) {BO : O → Matrix q r ℝ} (hB : Measurable BO)
    (haa : ∀ j l, Integrable (fun ω => aO (X 0 ω) j * aO (X 0 ω) l) P)
    (hab : ∀ j l b, Integrable (fun ω => aO (X 0 ω) j * BO (X 0 ω) l b) P)
    (hbb : ∀ j a l b, Integrable (fun ω => BO (X 0 ω) j a * BO (X 0 ω) l b) P)
    {d : ℕ → Ω → r → ℝ} (hd : ∀ b, TendstoInMeasure P (fun n ω => d n ω b) atTop (fun _ => 0)) :
    PlimMat P (fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ range n,
        vecMulVec (aO (X i ω) - BO (X i ω) *ᵥ d n ω) (aO (X i ω) - BO (X i ω) *ᵥ d n ω))
      (Matrix.of fun j l => ∫ ω, aO (X 0 ω) j * aO (X 0 ω) l ∂P) := by
  classical
  have := Fintype.ofFinite q
  have hwm : Measurable fun o => feW (aO o) (BO o) := by
    refine measurable_pi_iff.2 fun c => ?_
    rcases c with j | ⟨j, b⟩
    · exact (measurable_pi_apply j).comp ha
    · exact hB.eval_matrix
  have hM : ∀ c c', Measurable fun o => vecMulVec (feW (aO o) (BO o)) (feW (aO o) (BO o)) c c' :=
    fun c c' => ((measurable_pi_apply c).comp hwm).mul ((measurable_pi_apply c').comp hwm)
  have hint : ∀ c c', Integrable (fun ω => vecMulVec (feW (aO (X 0 ω)) (BO (X 0 ω)))
      (feW (aO (X 0 ω)) (BO (X 0 ω))) c c') P := by
    intro c c'
    simp only [vecMulVec_apply]
    rcases c with j | ⟨j, a⟩ <;> rcases c' with l | ⟨l, b⟩
    · exact haa j l
    · exact hab j l b
    · simpa [feW, mul_comm] using hab l j a
    · exact hbb j a l b
  have hWW : PlimMat P (sampleMeanMat (fun i ω => vecMulVec (feW (aO (X i ω)) (BO (X i ω)))
      (feW (aO (X i ω)) (BO (X i ω)))))
      (Matrix.of fun c c' => ∫ ω, vecMulVec (feW (aO (X 0 ω)) (BO (X 0 ω)))
        (feW (aO (X 0 ω)) (BO (X 0 ω))) c c' ∂P) := fun c c' =>
    (lln_matrix hX (M := fun o => vecMulVec (feW (aO o) (BO o)) (feW (aO o) (BO o)))
      (fun c c' => hM c c') hint c c').2
  have hL : PlimMat P (fun n ω => feL (q := q) (d n ω)) (feL (0 : r → ℝ)) := by
    intro j c
    rcases c with j' | ⟨j', b⟩
    · simp only [feL, Matrix.of_apply, Sum.elim_inl]
      exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
    · simp only [feL, Matrix.of_apply, Sum.elim_inr]
      by_cases hj : j = j'
      · simp only [hj, ↓reduceIte, Pi.zero_apply, neg_zero]
        have := cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const (P := P)
          (tendsto_const_nhds (x := (-1 : ℝ)))) (hd b)
        simpa using this
      · simp only [hj, ↓reduceIte]
        exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have hLt : PlimMat P (fun n ω => (feL (q := q) (d n ω))ᵀ) (feL (0 : r → ℝ))ᵀ :=
    fun c j => hL j c
  have h := cmt_plimMat_mul (cmt_plimMat_mul hL hWW) hLt
  rw [feasy_feL_zero] at h
  refine fun j l => (h j l).congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_) ?_
  · simp only [sampleMeanMat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
      Matrix.sum_mul, mul_vecMulVec, vecMulVec_mul, Matrix.vecMul_transpose, feasy_feL_mulVec]
  · exact Eventually.of_forall fun _ => by simp [vecMulVec_apply, feW]

/-! ### Estimating the asymptotic variance -/

/-- The fixed-effects residuals `η̂ᵢ = ỹᵢ − F̃ᵢβ̂` (Hayashi, (5.2.9) and (5.2.24)). -/
noncomputable def feResid (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n i : ℕ) (ω : Ω) :
    ι → ℝ :=
  yt i ω - Ft i ω *ᵥ (feEstT Ft yt n ω).ofLp

/-- Hayashi, **(5.2.9)**, p. 332: `V̂ = (1/n)Σᵢ(ỹᵢ − F̃ᵢβ̂)(ỹᵢ − F̃ᵢβ̂)'`. -/
noncomputable def feVhat (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    Matrix ι ι ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, vecMulVec (feResid Ft yt n i ω) (feResid Ft yt n i ω)

/-- Hayashi, **(5.2.8)**, p. 331: `Avar̂(β̂) = Â⁻¹((1/n)ΣF̃ᵢ'V̂F̃ᵢ)Â⁻¹`, `Â = (1/n)ΣF̃ᵢ'F̃ᵢ`. -/
noncomputable def feAvarHomo (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ)
    (ω : Ω) : Matrix p p ℝ :=
  (feSFF Ft n ω)⁻¹ * ((n : ℝ)⁻¹ • ∑ i ∈ range n, (Ft i ω)ᵀ * feVhat Ft yt n ω * Ft i ω) *
    (feSFF Ft n ω)⁻¹

/-- Hayashi, **(5.2.24)**, p. 336: the middle matrix `(1/n)Σᵢ F̃ᵢ'η̂ᵢη̂ᵢ'F̃ᵢ`. -/
noncomputable def feSrob (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    Matrix p p ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, vecMulVec ((Ft i ω)ᵀ *ᵥ feResid Ft yt n i ω)
    ((Ft i ω)ᵀ *ᵥ feResid Ft yt n i ω)

/-- Hayashi, **(5.2.24)**, p. 336: `Avar̂(β̂) = Â⁻¹((1/n)ΣF̃ᵢ'η̂ᵢη̂ᵢ'F̃ᵢ)Â⁻¹`. -/
noncomputable def feAvarRob (Ft : ℕ → Ω → Matrix ι p ℝ) (yt : ℕ → Ω → ι → ℝ) (n : ℕ)
    (ω : Ω) : Matrix p p ℝ :=
  (feSFF Ft n ω)⁻¹ * feSrob Ft yt n ω * (feSFF Ft n ω)⁻¹

/-- `E(η̃ᵢη̃ᵢ')`. -/
noncomputable def feV (P : Measure Ω) (eO : O → ι → ℝ) (X : ℕ → Ω → O) : Matrix ι ι ℝ :=
  Matrix.of fun m h => ∫ ω, eO (X 0 ω) m * eO (X 0 ω) h ∂P

/-- `E(F̃ᵢ'VF̃ᵢ)` for a constant `V`. -/
noncomputable def feFVF (P : Measure Ω) (FO : O → Matrix ι p ℝ) (V : Matrix ι ι ℝ)
    (X : ℕ → Ω → O) : Matrix p p ℝ :=
  Matrix.of fun a b => ∫ ω, ((FO (X 0 ω))ᵀ * V * FO (X 0 ω)) a b ∂P

omit [Fintype p] [DecidableEq p] in
omit mΩ in
/-- With `ỹᵢ = F̃ᵢβ + η̃ᵢ` the residual is `η̂ᵢ = η̃ᵢ − F̃ᵢ(β̂ − β)`. -/
theorem feasy_resid_eq [Fintype p] (Ft : ℕ → Ω → Matrix ι p ℝ) (et : ℕ → Ω → ι → ℝ)
    (β : EuclideanSpace ℝ p) (n i : ℕ) (ω : Ω) [DecidableEq p] :
    feResid Ft (fun i ω => Ft i ω *ᵥ β.ofLp + et i ω) n i ω = et i ω - Ft i ω *ᵥ
      (feEstT Ft (fun i ω => Ft i ω *ᵥ β.ofLp + et i ω) n ω - β).ofLp := by
  rw [feResid, WithLp.ofLp_sub, Matrix.mulVec_sub]
  abel

/-- The coordinates of `β̂ − β` converge to zero in probability. -/
theorem feasy_coord_plim {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P)
    (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) (b : p) :
    TendstoInMeasure P (fun n ω => (feEstT (fun i ω => FO (X i ω))
      (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)) n ω - β).ofLp b) atTop (fun _ => 0) := by
  have h := feasy_consistent hX hF he hFF hFe horth hA β
  rw [modes_tendstoInMeasure_iff_sub, modes_tendstoInMeasure_euclidean_iff] at h
  simpa using h b

/-- Hayashi, Review Question 5.2.5 and **(5.2.9)**, p. 332: `V̂ →p E(η̃ᵢη̃ᵢ')` (with
`E(f̃ᵢₘₐf̃ᵢₕᵦ)`, `E(f̃ᵢₘₐη̃ᵢₕ)` and `E(η̃ᵢₘη̃ᵢₕ)` finite). -/
theorem feasy_plim_Vhat {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a h b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) h b) P)
    (hFe : ∀ m h a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) h) P)
    (hee : ∀ m h, Integrable (fun ω => eO (X 0 ω) m * eO (X 0 ω) h) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) :
    PlimMat P (feVhat (fun i ω => FO (X i ω)) (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)))
      (feV P eO X) := by
  have hd := feasy_coord_plim hX hF he (fun m a b => hFF m a m b) (fun m a => hFe m m a) horth hA β
  have h := feasy_resid_plim hX he hF hee (fun j l b => by simpa [mul_comm] using hFe l j b)
    hFF hd
  refine fun j l => (h j l).congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_) ?_
  · simp only [feVhat, feasy_resid_eq]
  · exact Eventually.of_forall fun _ => rfl

/-- Hayashi, **(5.2.24)** and Proposition 5.3(b), p. 336: under the fourth-moment conditions
(the finiteness of `E(f̃ₘₐη̃ₘf̃ₕᵦη̃ₕ)`, `E(f̃ₘₐη̃ₘf̃ₕᵦf̃ₕ꜀)`, `E(f̃ₘₐf̃ₘᵦf̃ₕ꜀f̃ₕ_d)`), the middle
matrix `(1/n)ΣF̃ᵢ'η̂ᵢη̂ᵢ'F̃ᵢ →p E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ)`. -/
theorem feasy_plim_Srob {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P)
    (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P)
    (h4ee : ∀ m h a b, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m *
      (FO (X 0 ω) h b * eO (X 0 ω) h)) P)
    (h4ef : ∀ m h a b c, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m *
      (FO (X 0 ω) h b * FO (X 0 ω) h c)) P)
    (h4ff : ∀ m h a b c d, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b *
      (FO (X 0 ω) h c * FO (X 0 ω) h d)) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) :
    PlimMat P (feSrob (fun i ω => FO (X i ω)) (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)))
      (feS P FO eO X) := by
  have hd := feasy_coord_plim hX hF he hFF hFe horth hA β
  have hFt : Measurable fun o => (FO o)ᵀ := Measurable.of_eval_matrix _ fun _ _ => hF.eval_matrix
  have ha : Measurable fun o => (FO o)ᵀ *ᵥ eO o := feasy_measurable_mulVec hFt he
  have hB : Measurable fun o => (FO o)ᵀ * FO o := feasy_measurable_FF hF
  have haa : ∀ j l, Integrable (fun ω => ((FO (X 0 ω))ᵀ *ᵥ eO (X 0 ω)) j *
      ((FO (X 0 ω))ᵀ *ᵥ eO (X 0 ω)) l) P := fun j l => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun h _ => h4ee m h j l
  have hab : ∀ j l b, Integrable (fun ω => ((FO (X 0 ω))ᵀ *ᵥ eO (X 0 ω)) j *
      ((FO (X 0 ω))ᵀ * FO (X 0 ω)) l b) P := fun j l b => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
      Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun h _ => h4ef m h j l b
  have hbb : ∀ j a l b, Integrable (fun ω => ((FO (X 0 ω))ᵀ * FO (X 0 ω)) j a *
      ((FO (X 0 ω))ᵀ * FO (X 0 ω)) l b) P := fun j a l b => by
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun h _ => h4ff m h j a l b
  have h := feasy_resid_plim hX ha hB haa hab hbb hd
  refine fun j l => (h j l).congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_) ?_
  · simp only [feSrob, feasy_resid_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  · exact Eventually.of_forall fun _ => by simp [feS, feFv]

/-- Hayashi, **Proposition 5.3(b)** core (p. 336): the robust estimate (5.2.24) is consistent
for `[E(F̃'F̃)]⁻¹E(F̃'η̃η̃'F̃)[E(F̃'F̃)]⁻¹`. -/
theorem feasy_robust_avar {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P)
    (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P)
    (h4ee : ∀ m h a b, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m *
      (FO (X 0 ω) h b * eO (X 0 ω) h)) P)
    (h4ef : ∀ m h a b c, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m *
      (FO (X 0 ω) h b * FO (X 0 ω) h c)) P)
    (h4ff : ∀ m h a b c d, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b *
      (FO (X 0 ω) h c * FO (X 0 ω) h d)) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) :
    PlimMat P (feAvarRob (fun i ω => FO (X i ω)) (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)))
      ((feA P FO X)⁻¹ * feS P FO eO X * (feA P FO X)⁻¹) := by
  have hAi := cmt_plimMat_inv (feasy_plim_SFF hX hF hFF) hA
  exact cmt_plimMat_mul (cmt_plimMat_mul hAi
    (feasy_plim_Srob hX hF he hFF hFe h4ee h4ef h4ff horth hA β)) hAi

omit [Fintype p] [DecidableEq p] in
omit mΩ in
/-- The middle of (5.2.8): `(1/n)Σ F̃ᵢ'V̂F̃ᵢ = Σₕ Σₘ V̂ₘₕ (1/n)Σᵢ f̃ᵢₘf̃ᵢₕ'`. -/
theorem feasy_middle_apply (Ft : ℕ → Ω → Matrix ι p ℝ) (V : Matrix ι ι ℝ) (n : ℕ) (ω : Ω)
    (a b : p) : ((n : ℝ)⁻¹ • ∑ i ∈ range n, (Ft i ω)ᵀ * V * Ft i ω) a b =
      ∑ h, ∑ m, V m h * ((n : ℝ)⁻¹ * ∑ i ∈ range n, Ft i ω m a * Ft i ω h b) := by
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [Fintype p] [DecidableEq p] [MeasurableSpace O] in
/-- `E(F̃'VF̃) = Σₕ Σₘ Vₘₕ E(f̃ₘf̃ₕ')`. -/
theorem feasy_feFVF_apply {P : Measure Ω} {X : ℕ → Ω → O} {FO : O → Matrix ι p ℝ}
    (hFF : ∀ m a h b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) h b) P)
    (V : Matrix ι ι ℝ) (a b : p) :
    feFVF P FO V X a b = ∑ h, ∑ m, V m h * ∫ ω, FO (X 0 ω) m a * FO (X 0 ω) h b ∂P := by
  have e : ∀ ω, ((FO (X 0 ω))ᵀ * V * FO (X 0 ω)) a b =
      ∑ h, ∑ m, V m h * (FO (X 0 ω) m a * FO (X 0 ω) h b) := fun ω => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  simp only [feFVF, Matrix.of_apply, e]
  have hi : ∀ h m, Integrable (fun ω => V m h * (FO (X 0 ω) m a * FO (X 0 ω) h b)) P :=
    fun h m => (hFF m a h b).const_mul _
  refine (integral_finsetSum _ fun h _ => integrable_finsetSum _ fun m _ => hi h m).trans ?_
  refine Finset.sum_congr rfl fun h _ => ?_
  refine (integral_finsetSum _ fun m _ => hi h m).trans ?_
  exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _

/-- Hayashi, **Proposition 5.1(b)** core (p. 331): the estimate (5.2.8) with `V̂` of (5.2.9)
converges to `[E(F̃'F̃)]⁻¹E(F̃'VF̃)[E(F̃'F̃)]⁻¹` with `V = E(η̃ᵢη̃ᵢ')`. -/
theorem feasy_homo_avar {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a h b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) h b) P)
    (hFe : ∀ m h a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) h) P)
    (hee : ∀ m h, Integrable (fun ω => eO (X 0 ω) m * eO (X 0 ω) h) P)
    (horth : ∀ a, ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) :
    PlimMat P (feAvarHomo (fun i ω => FO (X i ω))
        (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)))
      ((feA P FO X)⁻¹ * feFVF P FO (feV P eO X) X * (feA P FO X)⁻¹) := by
  have hAi := cmt_plimMat_inv (feasy_plim_SFF hX hF (fun m a b => hFF m a m b)) hA
  have hV := feasy_plim_Vhat hX hF he hFF hFe hee horth hA β
  have hmean : ∀ m a h b, TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, FO (X i ω) m a * FO (X i ω) h b) atTop
      (fun _ => ∫ ω, FO (X 0 ω) m a * FO (X 0 ω) h b ∂P) := fun m a h b =>
    (theorem_6_2 hX ((hF.eval_matrix).mul hF.eval_matrix) (hFF m a h b)).1
  have hmid : PlimMat P (fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ range n, (FO (X i ω))ᵀ *
      feVhat (fun i ω => FO (X i ω)) (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω)) n ω *
        FO (X i ω)) (feFVF P FO (feV P eO X) X) := by
    intro a b
    have hconv := setup_plim_sum Finset.univ fun h _ => setup_plim_sum Finset.univ fun m _ =>
      cmt_plim_mul (hV m h) (hmean m a h b)
    rw [← feasy_feFVF_apply hFF] at hconv
    refine hconv.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
      (Eventually.of_forall fun _ => rfl)
    exact (feasy_middle_apply (fun i ω => FO (X i ω)) _ n ω a b).symm
  exact cmt_plimMat_mul (cmt_plimMat_mul hAi hmid) hAi

end Hayashi.PanelData
