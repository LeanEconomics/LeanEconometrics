/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Homoskedasticity

/-!
# The GMM Hausman principle

Hayashi, *Econometrics* (2000), Analytical Exercise 9 (pp. 248–249) and (3.8.18) (p. 233).

For two GMM estimators `δ̂₁ = δ̂(Ŵ₁)`, `δ̂₂ = δ̂(Ŵ₂)` with `Ŵⱼ →p Wⱼ` (symmetric, `Σ'WⱼΣ`
nonsingular), `Qⱼ = Σ'WⱼΣ` and `Aᵢⱼ = Qᵢ⁻¹Σ'WᵢSWⱼΣQⱼ⁻¹` (`aMat`):
* **Analytical Exercise 9(a)**: `(√n(δ̂₁ − δ), √n(δ̂₂ − δ))` is jointly asymptotically normal with
  covariance `[A₁₁ A₁₂; A₂₁ A₂₂]` (`exercise_3_9_a`, on `ℝ^{L ⊕ L}`);
* **(b)**: `√n q = √n(δ̂₁ − δ̂₂) →d N(0, A₁₁ + A₂₂ − A₁₂ − A₂₁)` (`exercise_3_9_b`);
* **(c)**: with `W₂ = S⁻¹`, `A₁₂ = A₂₁ = A₂₂ = (Σ'S⁻¹Σ)⁻¹` and
  `Avar(q) = A₁₁ − (Σ'S⁻¹Σ)⁻¹ = Avar(δ̂(Ŵ₁)) − Avar(δ̂(Ŝ⁻¹))` (`exercise_3_9_c`, and the limit law
  `exercise_3_9_c_law`);
* (3.8.18): under conditional homoskedasticity, 2SLS with the instruments `x_{i1} = F'xᵢ` is
  GMM with the (singular) `W₁ = F(F'S_xxF)⁻¹F'`, and `Avar(δ̄ − δ̂) = Avar(δ̄) − Avar(δ̂)`
  (`eq_3_8_18`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-- Hayashi, Analytical Exercise 9(a) (p. 249): `Aᵢⱼ = Qᵢ⁻¹Σ'WᵢSWⱼΣQⱼ⁻¹`, `Qⱼ = Σ'WⱼΣ`. -/
noncomputable def aMat (A : Matrix k l ℝ) (W₁ W₂ S : Matrix k k ℝ) : Matrix l l ℝ :=
  (A.transpose * W₁ * A)⁻¹ * (A.transpose * W₁ * S * W₂ * A) * (A.transpose * W₂ * A)⁻¹

/-- The stacked vector `(u', v')'` in `ℝ^{L ⊕ L}`. -/
def stackE (u v : EuclideanSpace ℝ l) : EuclideanSpace ℝ (l ⊕ l) :=
  WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)

/-- `M = (Σ'WΣ)⁻¹Σ'W`. -/
noncomputable def mMat (A : Matrix k l ℝ) (W : Matrix k k ℝ) : Matrix l k ℝ :=
  (A.transpose * W * A)⁻¹ * A.transpose * W

omit [DecidableEq k] in
/-- `MᵢSMⱼ' = Aᵢⱼ` for symmetric `Wⱼ`. -/
theorem haus_MSM (A : Matrix k l ℝ) {W₁ W₂ : Matrix k k ℝ} (hW₂ : W₂.transpose = W₂)
    (S : Matrix k k ℝ) : mMat A W₁ * S * (mMat A W₂).transpose = aMat A W₁ W₂ S := by
  have hQt : (A.transpose * W₂ * A).transpose = A.transpose * W₂ * A := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hW₂,
      Matrix.mul_assoc]
  rw [mMat, mMat, Matrix.transpose_mul, Matrix.transpose_mul, hW₂, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hQt, aMat]
  simp only [Matrix.mul_assoc]

omit [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- The joint linear representation: stacking `M̂₁ḡ` and `M̂₂ḡ`. -/
theorem haus_stack_mulVecE (M₁ M₂ : Matrix l k ℝ) (g : EuclideanSpace ℝ k) :
    stackE (mulVecE M₁ g) (mulVecE M₂ g) = mulVecE (Matrix.fromRows M₁ M₂) g := by
  ext i
  rcases i with i | i <;> simp [stackE, mulVecE, Matrix.fromRows_mulVec]

/-- Hayashi, **Analytical Exercise 9(a)** (p. 249): under Assumptions 3.1–3.5, with
`Ŵⱼ →p Wⱼ` (measurable, `Wⱼ` symmetric, `Σ'WⱼΣ` nonsingular),
`(√n(δ̂₁ − δ), √n(δ̂₂ − δ)) →d N(0, [A₁₁ A₁₂; A₂₁ A₂₂])`. -/
theorem exercise_3_9_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {W₁h W₂h : ℕ → Ω → Matrix k k ℝ} (hW₁m : ∀ n, Measurable (W₁h n))
    (hW₂m : ∀ n, Measurable (W₂h n)) {W₁ W₂ : Matrix k k ℝ} (hW₁ : PlimMat P W₁h W₁)
    (hW₂ : PlimMat P W₂h W₂) (hW₁t : W₁.transpose = W₁) (hW₂t : W₂.transpose = W₂)
    (hQ₁ : ((sigmaXZ P x z).transpose * W₁ * sigmaXZ P x z).det ≠ 0)
    (hQ₂ : ((sigmaXZ P x z).transpose * W₂ * sigmaXZ P x z).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => stackE (√(n : ℝ) • (gmmEst y z x W₁h n ω - δ))
      (√(n : ℝ) • (gmmEst y z x W₂h n ω - δ))) atTop id (fun _ => P)
      (multivariateGaussian 0 (Matrix.fromBlocks
        (aMat (sigmaXZ P x z) W₁ W₁ (smatG P y z x δ))
        (aMat (sigmaXZ P x z) W₁ W₂ (smatG P y z x δ))
        (aMat (sigmaXZ P x z) W₂ W₁ (smatG P y z x δ))
        (aMat (sigmaXZ P x z) W₂ W₂ (smatG P y z x δ)))) := by
  set Sg := sigmaXZ P x z
  have hclt := gset_clt h h5.mds h5.g_sq
  have hS := (gset_smat_posDef h5).posSemidef
  have hM₁ := gasy_plim_M (gset_plim_sxz h) hW₁ hQ₁
  have hM₂ := gasy_plim_M (gset_plim_sxz h) hW₂ hQ₂
  have hM : PlimMat P (fun n ω => Matrix.fromRows (mMat (sxz x z n ω) (W₁h n ω))
      (mMat (sxz x z n ω) (W₂h n ω))) (Matrix.fromRows (mMat Sg W₁) (mMat Sg W₂)) := by
    intro i j
    rcases i with i | i
    · exact hM₁ i j
    · exact hM₂ i j
  have hMm : ∀ n, Measurable fun ω => Matrix.fromRows (mMat (sxz x z n ω) (W₁h n ω))
      (mMat (sxz x z n ω) (W₂h n ω)) := fun n => by
    have hA := gset_measurable_sxz h.meas_x h.meas_z n
    have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
      Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
    have hm : ∀ {W : ℕ → Ω → Matrix k k ℝ}, (∀ n, Measurable (W n)) →
        Measurable fun ω => mMat (sxz x z n ω) (W n ω) := fun {W} hW =>
      setup_measurable_matMul (setup_measurable_matMul (setup_measurable_inv.comp
        (setup_measurable_matMul (setup_measurable_matMul hAt (hW n)) hA)) hAt) (hW n)
    refine Measurable.of_eval_matrix _ fun i j => ?_
    rcases i with i | i
    · exact (hm hW₁m).eval_matrix
    · exact (hm hW₂m).eval_matrix
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (Matrix.fromRows
      (mMat (sxz x z n ω) (W₁h n ω)) (mMat (sxz x z n ω) (W₂h n ω)))
      (√(n : ℝ) • gbarG y z x δ n ω)) P := fun n =>
    (setup_measurable_mulVecE.comp ((hMm n).prodMk
      ((gset_measurable_gbar h.meas_y h.meas_z h.meas_x δ n).const_smul (√(n : ℝ))))).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS hclt hM hmeas
  have hcov : Matrix.fromRows (mMat Sg W₁) (mMat Sg W₂) * smatG P y z x δ *
      (Matrix.fromRows (mMat Sg W₁) (mMat Sg W₂)).transpose = Matrix.fromBlocks
        (aMat Sg W₁ W₁ (smatG P y z x δ)) (aMat Sg W₁ W₂ (smatG P y z x δ))
        (aMat Sg W₂ W₁ (smatG P y z x δ)) (aMat Sg W₂ W₂ (smatG P y z x δ)) := by
    rw [Matrix.fromRows_mul, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols,
      haus_MSM Sg hW₁t, haus_MSM Sg hW₂t, haus_MSM Sg hW₁t, haus_MSM Sg hW₂t]
  rw [hcov] at h1
  have hY : ∀ n : ℕ, AEMeasurable (fun ω => stackE (√(n : ℝ) • (gmmEst y z x W₁h n ω - δ))
      (√(n : ℝ) • (gmmEst y z x W₂h n ω - δ))) P := fun n => by
    have h1m : Measurable fun ω => √(n : ℝ) • (gmmEst y z x W₁h n ω - δ) :=
      ((gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x hW₁m n).sub
        measurable_const).const_smul (√(n : ℝ))
    have h2m : Measurable fun ω => √(n : ℝ) • (gmmEst y z x W₂h n ω - δ) :=
      ((gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x hW₂m n).sub
        measurable_const).const_smul (√(n : ℝ))
    refine ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)).aemeasurable
    rcases i with i | i
    · exact (covstat_measurable_coord i).comp h1m
    · exact (covstat_measurable_coord i).comp h2m
  have hr₁ := gasy_plim_remainder (gset_plim_sxz h) hW₁ hQ₁ (fun n => √(n : ℝ)) δ
  have hr₂ := gasy_plim_remainder (gset_plim_sxz h) hW₂ hQ₂ (fun n => √(n : ℝ)) δ
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hY
  rw [modes_tendstoInMeasure_euclidean_iff]
  intro i
  rcases i with i | i
  · have := (modes_tendstoInMeasure_euclidean_iff.1 hr₁) i
    refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [Pi.sub_apply, PiLp.sub_apply, eq_3_5_3, ← haus_stack_mulVecE]
    simp [stackE, mMat]
  · have := (modes_tendstoInMeasure_euclidean_iff.1 hr₂) i
    refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [Pi.sub_apply, PiLp.sub_apply, eq_3_5_3, ← haus_stack_mulVecE]
    simp [stackE, mMat]

/-- Hayashi, **Analytical Exercise 9(b)** (p. 249): under the hypotheses of part (a),
`√n q = √n(δ̂₁ − δ̂₂) →d N(0, Avar(q))`, `Avar(q) = A₁₁ + A₂₂ − A₁₂ − A₂₁`. -/
theorem exercise_3_9_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {W₁h W₂h : ℕ → Ω → Matrix k k ℝ} (hW₁m : ∀ n, Measurable (W₁h n))
    (hW₂m : ∀ n, Measurable (W₂h n)) {W₁ W₂ : Matrix k k ℝ} (hW₁ : PlimMat P W₁h W₁)
    (hW₂ : PlimMat P W₂h W₂) (hW₁t : W₁.transpose = W₁) (hW₂t : W₂.transpose = W₂)
    (hQ₁ : ((sigmaXZ P x z).transpose * W₁ * sigmaXZ P x z).det ≠ 0)
    (hQ₂ : ((sigmaXZ P x z).transpose * W₂ * sigmaXZ P x z).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y z x W₁h n ω -
      gmmEst y z x W₂h n ω)) atTop id (fun _ => P)
      (multivariateGaussian 0 (aMat (sigmaXZ P x z) W₁ W₁ (smatG P y z x δ) +
        aMat (sigmaXZ P x z) W₂ W₂ (smatG P y z x δ) -
        aMat (sigmaXZ P x z) W₁ W₂ (smatG P y z x δ) -
        aMat (sigmaXZ P x z) W₂ W₁ (smatG P y z x δ))) := by
  have ha := exercise_3_9_a h h5 hW₁m hW₂m hW₁ hW₂ hW₁t hW₂t hQ₁ hQ₂
  set D : Matrix l (l ⊕ l) ℝ := Matrix.fromCols 1 (-1)
  have hS := (gset_smat_posDef h5).posSemidef
  have hpsd : (Matrix.fromBlocks (aMat (sigmaXZ P x z) W₁ W₁ (smatG P y z x δ))
      (aMat (sigmaXZ P x z) W₁ W₂ (smatG P y z x δ))
      (aMat (sigmaXZ P x z) W₂ W₁ (smatG P y z x δ))
      (aMat (sigmaXZ P x z) W₂ W₂ (smatG P y z x δ))).PosSemidef := by
    rw [← haus_MSM _ hW₁t, ← haus_MSM _ hW₂t, ← haus_MSM _ hW₁t, ← haus_MSM _ hW₂t,
      ← Matrix.fromRows_mul_fromCols, ← Matrix.transpose_fromRows, ← Matrix.fromRows_mul]
    have := hS.mul_mul_conjTranspose_same (Matrix.fromRows (mMat (sigmaXZ P x z) W₁)
      (mMat (sigmaXZ P x z) W₂))
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hc := ha.continuous_comp (slutsky_continuous_mulVecE D)
  have hc' := slutsky_tendstoInDistribution_id_of_hasLaw hc
    ⟨(slutsky_continuous_mulVecE D).aemeasurable,
      slutsky_map_multivariateGaussian_mulVecE D hpsd⟩
  have hcov : D * Matrix.fromBlocks (aMat (sigmaXZ P x z) W₁ W₁ (smatG P y z x δ))
      (aMat (sigmaXZ P x z) W₁ W₂ (smatG P y z x δ))
      (aMat (sigmaXZ P x z) W₂ W₁ (smatG P y z x δ))
      (aMat (sigmaXZ P x z) W₂ W₂ (smatG P y z x δ)) * D.transpose =
      aMat (sigmaXZ P x z) W₁ W₁ (smatG P y z x δ) + aMat (sigmaXZ P x z) W₂ W₂ (smatG P y z x δ)
        - aMat (sigmaXZ P x z) W₁ W₂ (smatG P y z x δ)
        - aMat (sigmaXZ P x z) W₂ W₁ (smatG P y z x δ) := by
    simp only [D, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.transpose_one, Matrix.transpose_neg,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_one]
    abel
  rw [hcov] at hc'
  refine hc'.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  ext i
  simp [D, stackE, mulVecE, Matrix.fromCols_mulVec, smul_sub, Matrix.neg_mulVec]

/-- Hayashi, **Analytical Exercise 9(c)** (p. 249), the algebra: with `W₂ = S⁻¹`
(`S` nonsingular; `W₁` any weight with `Σ'W₁Σ` nonsingular), `A₁₂ = A₂₁ = A₂₂ = (Σ'S⁻¹Σ)⁻¹`, so
`A₁₁ + A₂₂ − A₁₂ − A₂₁ = A₁₁ − (Σ'S⁻¹Σ)⁻¹`. -/
theorem exercise_3_9_c (A : Matrix k l ℝ) {W₁ S : Matrix k k ℝ} (hS : S.det ≠ 0)
    (hQ₁ : (A.transpose * W₁ * A).det ≠ 0)
    (hG : (A.transpose * S⁻¹ * A).det ≠ 0) :
    aMat A W₁ S⁻¹ S = (A.transpose * S⁻¹ * A)⁻¹ ∧ aMat A S⁻¹ W₁ S = (A.transpose * S⁻¹ * A)⁻¹ ∧
      aMat A S⁻¹ S⁻¹ S = (A.transpose * S⁻¹ * A)⁻¹ ∧
      aMat A W₁ W₁ S + aMat A S⁻¹ S⁻¹ S - aMat A W₁ S⁻¹ S - aMat A S⁻¹ W₁ S =
        aMat A W₁ W₁ S - (A.transpose * S⁻¹ * A)⁻¹ := by
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hS
  have h12 : aMat A W₁ S⁻¹ S = (A.transpose * S⁻¹ * A)⁻¹ := by
    have e : A.transpose * W₁ * S * S⁻¹ * A = A.transpose * W₁ * A := by
      rw [Matrix.mul_assoc (A.transpose * W₁) S, Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one]
    rw [aMat, e, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hQ₁), Matrix.one_mul]
  have h21 : aMat A S⁻¹ W₁ S = (A.transpose * S⁻¹ * A)⁻¹ := by
    have e : A.transpose * S⁻¹ * S * W₁ * A = A.transpose * W₁ * A := by
      rw [Matrix.mul_assoc (A.transpose) S⁻¹ S, Matrix.nonsing_inv_mul _ hSu, Matrix.mul_one]
    rw [aMat, e, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hQ₁),
      Matrix.mul_one]
  have h22 : aMat A S⁻¹ S⁻¹ S = (A.transpose * S⁻¹ * A)⁻¹ := by
    rw [aMat, ← sandwich, gEff_sandwich_inv A hS hG]
  refine ⟨h12, h21, h22, ?_⟩
  rw [h12, h21, h22]
  abel

/-- Hayashi, **Analytical Exercise 9(c)** (p. 249): under Assumptions 3.1–3.5 with `Ŵ₁` as in
part (a) and `Ŵ₂ = Ŝ⁻¹` (`Ŝ →p S`), `√n(δ̂(Ŵ₁) − δ̂(Ŝ⁻¹)) →d N(0, Avar(δ̂(Ŵ₁)) − Avar(δ̂(Ŝ⁻¹)))`
with `Avar(δ̂(Ŝ⁻¹)) = (Σ'S⁻¹Σ)⁻¹`. -/
theorem exercise_3_9_c_law {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {W₁h : ℕ → Ω → Matrix k k ℝ} (hW₁m : ∀ n, Measurable (W₁h n)) {W₁ : Matrix k k ℝ}
    (hW₁ : PlimMat P W₁h W₁) (hW₁t : W₁.transpose = W₁)
    (hQ₁ : ((sigmaXZ P x z).transpose * W₁ * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y z x W₁h n ω -
      gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω)) atTop id (fun _ => P)
      (multivariateGaussian 0 (sandwich (sigmaXZ P x z) W₁ (smatG P y z x δ) -
        ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ * sigmaXZ P x z)⁻¹)) := by
  have hSpd := gset_smat_posDef h5
  have hG := (gasy_QW_posDef hSpd.inv h.rank).det_pos.ne'
  have hSt := gset_smat_transpose P y z x δ
  have hSit : (smatG P y z x δ)⁻¹.transpose = (smatG P y z x δ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSt]
  have hb := exercise_3_9_b h h5 hW₁m (fun n => setup_measurable_inv.comp (hSm n)) hW₁
    (cmt_plimMat_inv hS h5.S_nonsing) hW₁t hSit hQ₁ hG
  rwa [(exercise_3_9_c _ h5.S_nonsing hQ₁ hG).2.2.2] at hb

/-- Hayashi, (3.8.18), p. 233: under conditional homoskedasticity let `δ̄` be 2SLS with the
instruments `x_{i1} = F'xᵢ` (GMM with the singular weight `W₁ = F(F'Σ_xxF)⁻¹F'` in the limit) and
`δ̂` the efficient estimator with all instruments (`W₂ = S⁻¹`). Then
`Avar(δ̄ − δ̂) = Avar(δ̄) − Avar(δ̂)`: the algebra of Analytical Exercise 9(c). -/
theorem eq_3_8_18 {k₁ : Type*} [Fintype k₁] [DecidableEq k₁] (A : Matrix k l ℝ)
    (F : Matrix k k₁ ℝ) {Sxx S : Matrix k k ℝ} (hS : S.det ≠ 0)
    (hQ₁ : (A.transpose * (F * (F.transpose * Sxx * F)⁻¹ * F.transpose) * A).det ≠ 0)
    (hG : (A.transpose * S⁻¹ * A).det ≠ 0) :
    let W₁ := F * (F.transpose * Sxx * F)⁻¹ * F.transpose
    aMat A W₁ W₁ S + aMat A S⁻¹ S⁻¹ S - aMat A W₁ S⁻¹ S - aMat A S⁻¹ W₁ S =
      sandwich A W₁ S - (A.transpose * S⁻¹ * A)⁻¹ := by
  intro W₁
  rw [(exercise_3_9_c A hS hQ₁ hG).2.2.2]
  rfl

end Hayashi.SingleEquationGMM
