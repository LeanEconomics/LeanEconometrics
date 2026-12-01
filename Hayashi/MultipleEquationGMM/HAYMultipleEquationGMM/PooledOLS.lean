/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.CommonCoefficients

/-!
# Pooled OLS

Hayashi, *Econometrics* (2000), §4.6, pp. 290–291, and Analytical Exercise 11 (p. 316).

Pooled OLS is the common-coefficient GMM estimator (4.6.8) with `σ̂ᵐʰ = 1` for `m = h` and `0`
otherwise, i.e. with `Ŵ = I_M ⊗ S_xx⁻¹` (`pooledGMM`), under the SUR assumption `zᵢₘ = Dₘ'xᵢ`.

* (4.6.11): it equals `[Σₘ (1/n)Σᵢ zᵢₘzᵢₘ']⁻¹Σₘ (1/n)Σᵢ zᵢₘyᵢₘ` (`pooledEst`, `eq_4_6_11`), OLS on
  the pooled sample of size `Mn` (`eq_4_6_11_pooled`).
* (4.6.12) and **Analytical Exercise 11**: it is the efficient GMM estimator exploiting
  `E(zᵢ₁εᵢ₁ + ⋯ + z_{iM}ε_{iM}) = 0`, an IV estimator since there are as many orthogonality
  conditions as coefficients (`eq_4_6_12`, `exercise_4_11`).
* (4.6.13)–(4.6.14): consistency and asymptotic normality with the sandwich
  `[Σₘ E(zᵢₘzᵢₘ')]⁻¹[Σₘ Σₕ σₘₕE(zᵢₘzᵢₕ')][Σₘ E(zᵢₘzᵢₘ')]⁻¹` and its consistent estimate
  (`eq_4_6_13`, `eq_4_6_14`); `E(Zᵢ'Zᵢ) = Σₘ E(zᵢₘzᵢₘ')` is nonsingular (Review Question 4.6.7(b),
  `review_4_6_7_b`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Econometrics.SamplingDistributions
open Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {l : Type*} [Fintype l] [DecidableEq l] {k : Type*} [Fintype k] [DecidableEq k]

/-- Hayashi, (4.6.11), p. 291: pooled OLS, `[Σₘ (1/n)Σᵢ zᵢₘzᵢₘ']⁻¹ Σₘ (1/n)Σᵢ zᵢₘyᵢₘ`. -/
noncomputable def pooledEst (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ)
    (ω : Ω) : EuclideanSpace ℝ l :=
  mulVecE (∑ m, sxx (z m) n ω)⁻¹ (∑ m, sxy (y m) (z m) n ω)

/-- Hayashi, p. 290: pooled OLS as a GMM estimator, (4.6.8) with `σ̂ᵐʰ = δₘₕ`, that is the
common-coefficient GMM estimator with `Ŵ = I_M ⊗ ((1/n)Σᵢ xᵢxᵢ')⁻¹`. -/
noncomputable def pooledGMM (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ l :=
  ccEst (kk := fun _ => k) y (surZ (ll := fun _ => l) D xc) (fun _ => xc)
    (fun n ω => kronS 1 (sxx xc n ω)⁻¹) n ω

omit mΩ [Fintype ι] [DecidableEq ι] [Fintype l] [DecidableEq l] [DecidableEq k] in
/-- The rows of the stacked `S_xz` under the SUR assumption are `S_xxDₘ`. -/
theorem pooled_rows (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (m : ι) :
    ccRows (ccSxz (kk := fun _ => k) (fun _ => xc) (surZ (ll := fun _ => l) D xc) n ω) m =
      sxx xc n ω * D m :=
  sur_sxz xc (D m) n ω

omit mΩ [Fintype ι] [DecidableEq ι] [Fintype l] [DecidableEq l] [DecidableEq k] in
/-- `(1/n)Σᵢ zᵢₘzᵢₘ' = Dₘ'S_xxDₘ` under the SUR assumption. -/
theorem pooled_szz (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (m h : ι) :
    sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω =
      (D m).transpose * sxx xc n ω * D h :=
  sur_sxz_lin xc (D m) (D h) n ω

omit mΩ [Fintype ι] [DecidableEq ι] [Fintype l] [DecidableEq l] [DecidableEq k] in
/-- `(1/n)Σᵢ zᵢₘzᵢₘ' = Dₘ'S_xxDₘ` (as `S_zz,m`). -/
theorem pooled_sxx_z (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (m : ι) : sxx (surZ (ll := fun _ => l) D xc m) n ω = (D m).transpose * sxx xc n ω * D m :=
  pooled_szz D xc n ω m m

/-- Summing a double sum against the identity keeps the diagonal. -/
theorem pooled_sum_one {X : Type*} [AddCommMonoid X] [Module ℝ X] (f : ι → ι → X) :
    ∑ m, ∑ h, (1 : Matrix ι ι ℝ) m h • f m h = ∑ m, f m m := by
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Matrix.one_apply, ite_smul]

omit mΩ in
/-- Hayashi, **(4.6.11)**, p. 291: pooled OLS, the GMM estimator (4.6.8) with `σ̂ᵐʰ = δₘₕ`, is
`[Σₘ (1/n)Σᵢ zᵢₘzᵢₘ']⁻¹ Σₘ (1/n)Σᵢ zᵢₘyᵢₘ` (on samples with `S_xx` nonsingular). -/
theorem eq_4_6_11 (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) (hxx : (sxx xc n ω).det ≠ 0) :
    pooledGMM y D xc n ω = pooledEst y (surZ (ll := fun _ => l) D xc) n ω := by
  have hEt := sur_sxx_transpose xc n ω
  have hQ := cc_kron_quad (ccSxz (kk := fun _ => k) (fun _ => xc) (surZ (ll := fun _ => l) D xc)
    n ω) hxx hEt D (pooled_rows D xc n ω) 1
  have hv := cc_kron_vec (ccSxz (kk := fun _ => k) (fun _ => xc) (surZ (ll := fun _ => l) D xc)
    n ω) hxx hEt D (pooled_rows D xc n ω) 1 (meSxy (kk := fun _ => k) y (fun _ => xc) n ω).ofLp
  rw [pooled_sum_one] at hQ hv
  have e1 : ∑ m, (D m).transpose * sxx xc n ω * D m =
      ∑ m, sxx (surZ (ll := fun _ => l) D xc m) n ω :=
    Finset.sum_congr rfl fun m _ => (pooled_szz D xc n ω m m).symm
  have e2 : ∑ m, ((D m).transpose *ᵥ fun a => (meSxy (kk := fun _ => k) y (fun _ => xc) n ω) ⟨m, a⟩)
      = (∑ m, sxy (y m) (surZ (ll := fun _ => l) D xc m) n ω).ofLp := by
    rw [WithLp.ofLp_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := sur_sxy xc (D m) (y m) n ω
    rw [show sxy (y m) (surZ (ll := fun _ => l) D xc m) n ω =
      mulVecE (D m).transpose (sxy (y m) xc n ω) from this]
    rfl
  rw [e1] at hQ
  rw [e2] at hv
  rw [pooledGMM, ccEst, lgmmEst, gmmCoef, pooledEst]
  simp only [mulVecE]
  rw [Matrix.mul_assoc _ _ (kronS 1 (sxx xc n ω)⁻¹), ← Matrix.mulVec_mulVec, hv, hQ]

omit mΩ [DecidableEq ι] in
/-- Hayashi, p. 291: pooled OLS "is simply the OLS estimator on the sample of size `Mn`":
`(Σᵢ Σₘ zᵢₘzᵢₘ')⁻¹ Σᵢ Σₘ zᵢₘyᵢₘ` (for `n ≥ 1` with the moment matrix nonsingular). -/
theorem eq_4_6_11_pooled (y : ι → ℕ → Ω → ℝ) (z : ι → ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ)
    (ω : Ω) (hn : n ≠ 0)
    (hdet : (∑ t ∈ Finset.range n, ∑ m, vecMulVec (z m t ω : l → ℝ) (z m t ω : l → ℝ)).det ≠ 0) :
    pooledEst y z n ω = mulVecE (∑ t ∈ Finset.range n, ∑ m,
        vecMulVec (z m t ω : l → ℝ) (z m t ω : l → ℝ))⁻¹
      (∑ t ∈ Finset.range n, ∑ m, y m t ω • z m t ω) := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  have hA : ∑ m, sxx (z m) n ω = (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, ∑ m,
      vecMulVec (z m t ω : l → ℝ) (z m t ω : l → ℝ) := by
    simp only [sxx, sampleMeanMat, Finset.smul_sum]
    rw [Finset.sum_comm]
  have hb : ∑ m, sxy (y m) (z m) n ω = (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, ∑ m,
      y m t ω • z m t ω := by
    simp only [sxy, sampleMean, Finset.smul_sum]
    rw [Finset.sum_comm]
  set A := ∑ t ∈ Finset.range n, ∑ m, vecMulVec (z m t ω : l → ℝ) (z m t ω : l → ℝ)
  have hinv : ((n : ℝ)⁻¹ • A)⁻¹ = (n : ℝ) • A⁻¹ := by
    apply inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn),
      one_smul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)]
  rw [pooledEst, hA, hb, hinv, ols_mulVecE_smul]
  ext j
  simp only [mulVecE, PiLp.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Pi.smul_apply,
    WithLp.ofLp_toLp]
  field_simp

/-! ### Analytical Exercise 11 -/

/-- The `Σₘ Kₘ × L` stacking `F = [D₁; …; D_M]` with `F'gᵢ = Σₘ zᵢₘεᵢₘ`. -/
def pooledF (D : ι → Matrix k l ℝ) : Matrix (Σ _ : ι, k) l ℝ :=
  Matrix.of fun p j => D p.1 p.2 j

omit mΩ [DecidableEq ι] [DecidableEq l] [DecidableEq k] in
/-- Hayashi, **(4.6.12)**, p. 291, and Analytical Exercise 11: under the SUR assumption the `L`
orthogonality conditions `E(zᵢ₁εᵢ₁ + ⋯ + z_{iM}ε_{iM}) = 0` are the linear combinations `F'gᵢ` of
the `MK` orthogonality conditions, `F = [D₁; …; D_M]`. -/
theorem eq_4_6_12 (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ) (xc : ℕ → Ω → EuclideanSpace ℝ k)
    (δ : EuclideanSpace ℝ l) (t : ℕ) (ω : Ω) :
    mulVecE (pooledF D).transpose
        (meG (kk := fun _ => k) (ll := fun _ => l) y (surZ D xc) (fun _ => xc) (fun _ => δ) t ω) =
      ∑ m, olsErr (y m) (surZ (ll := fun _ => l) D xc m) δ t ω • surZ (ll := fun _ => l) D xc m t ω
    := by
  ext j
  simp only [mulVecE, Matrix.mulVec, dotProduct, Matrix.transpose_apply, pooledF,
    Matrix.of_apply, Fintype.sum_sigma, me_G_apply, gmmG, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, surZ, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

omit mΩ [DecidableEq ι] [DecidableEq l] [DecidableEq k] in
/-- `F'S_xz = Σₘ (1/n)Σᵢ zᵢₘzᵢₘ'` and `F's_xy = Σₘ (1/n)Σᵢ zᵢₘyᵢₘ`: the sample analogue of the
orthogonality conditions (4.6.12) is `gₙ(δ̃) = Σₘ s_zy,m − (Σₘ S_zz,m)δ̃` (the hint to
Analytical Exercise 11). -/
theorem pooled_F_moments (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    (pooledF D).transpose * ccSxz (kk := fun _ => k) (fun _ => xc)
        (surZ (ll := fun _ => l) D xc) n ω = ∑ m, sxx (surZ (ll := fun _ => l) D xc m) n ω ∧
    mulVecE (pooledF D).transpose (meSxy (kk := fun _ => k) y (fun _ => xc) n ω) =
      ∑ m, sxy (y m) (surZ (ll := fun _ => l) D xc m) n ω := by
  constructor
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, pooledF, Matrix.of_apply,
      Fintype.sum_sigma, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : sxx (surZ (ll := fun _ => l) D xc m) n ω i j =
        ((D m).transpose * (sxx xc n ω * D m)) i j := by
      rw [← Matrix.mul_assoc]
      exact congrFun (congrFun (pooled_szz D xc n ω m m) i) j
    have h2 : ∀ a, sxz xc (surZ (ll := fun _ => l) D xc m) n ω a j = (sxx xc n ω * D m) a j :=
      fun a => congrFun (congrFun (sur_sxz xc (D m) n ω) a) j
    rw [h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.transpose_apply, ← h2 a]
    rfl
  · ext j
    simp only [mulVecE, Matrix.mulVec, dotProduct, Matrix.transpose_apply, pooledF,
      Matrix.of_apply, Fintype.sum_sigma, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := congrArg (fun v : EuclideanSpace ℝ l => v j) (sur_sxy xc (D m) (y m) n ω)
    simp only [mulVecE, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at this
    exact this.symm

omit mΩ [DecidableEq ι] [DecidableEq k] in
/-- Hayashi, **Analytical Exercise 11** (p. 316): for the model of Proposition 4.7, the GMM
estimator exploiting the `L` orthogonality conditions `E(zᵢ₁εᵢ₁ + ⋯ + z_{iM}εᵢₘ) = 0` (with any
nonsingular weighting matrix — in particular the efficient one) is the IV estimator solving
`gₙ(δ̃) = 0`, which is pooled OLS (on samples with `Σₘ S_zz,m` nonsingular). -/
theorem exercise_4_11 (y : ι → ℕ → Ω → ℝ) (D : ι → Matrix k l ℝ)
    (xc : ℕ → Ω → EuclideanSpace ℝ k) (W : ℕ → Ω → Matrix l l ℝ) (n : ℕ) (ω : Ω)
    (hdet : (∑ m, sxx (surZ (ll := fun _ => l) D xc m) n ω).det ≠ 0) (hW : (W n ω).det ≠ 0) :
    lgmmEst (fun n ω => (pooledF D).transpose * ccSxz (kk := fun _ => k) (fun _ => xc)
        (surZ (ll := fun _ => l) D xc) n ω) W
      (fun n ω => mulVecE (pooledF D).transpose (meSxy (kk := fun _ => k) y (fun _ => xc) n ω))
      n ω = pooledEst y (surZ (ll := fun _ => l) D xc) n ω := by
  obtain ⟨e1, e2⟩ := pooled_F_moments y D xc n ω
  rw [lgmmEst, e1, e2, eq_3_4_4 _ _ hdet hW, pooledEst]

/-! ### Asymptotic variance of pooled OLS: (4.6.13)–(4.6.14) -/

omit [Fintype ι] [Fintype k] in
omit [DecidableEq ι] [DecidableEq k] in
/-- `(Σ ⊗ B)' = Σ' ⊗ B'`. -/
theorem kronS_transpose (Sg : Matrix ι ι ℝ) (B : Matrix k k ℝ) :
    (kronS Sg B).transpose = kronS Sg.transpose B.transpose := by
  ext p q
  rfl

/-- The pooled-OLS sandwich: with `A` stacked with blocks `EDₘ`, `W = I ⊗ E⁻¹` and
`S = C ⊗ E`, `sandwich(A, W, S) = [Σₘ Dₘ'EDₘ]⁻¹[Σₘ Σₕ cₘₕDₘ'EDₕ][Σₘ Dₘ'EDₘ]⁻¹`. -/
theorem pooled_sandwich_alg (A : Matrix (Σ _ : ι, k) l ℝ) {E : Matrix k k ℝ} (hE : E.det ≠ 0)
    (hEt : E.transpose = E) (D : ι → Matrix k l ℝ) (hA : ∀ m, ccRows A m = E * D m)
    (C : Matrix ι ι ℝ) :
    sandwich A (kronS 1 E⁻¹) (kronS C E) =
      (∑ m, (D m).transpose * E * D m)⁻¹ * (∑ m, ∑ h, C m h • ((D m).transpose * E * D h)) *
        (∑ m, (D m).transpose * E * D m)⁻¹ := by
  have hu := isUnit_iff_ne_zero.2 hE
  have hQ := cc_kron_quad A hE hEt D hA 1
  rw [pooled_sum_one] at hQ
  have hmid : A.transpose * kronS (1 : Matrix ι ι ℝ) E⁻¹ * kronS C E *
      kronS (1 : Matrix ι ι ℝ) E⁻¹ * A = A.transpose * kronS C E⁻¹ * A := by
    have : kronS (1 : Matrix ι ι ℝ) E⁻¹ * kronS C E * kronS (1 : Matrix ι ι ℝ) E⁻¹ =
        kronS C E⁻¹ := by
      rw [kronS_mul, kronS_mul, Matrix.one_mul, Matrix.mul_one, nonsing_inv_mul _ hu,
        Matrix.one_mul]
    rw [← this]
    simp only [Matrix.mul_assoc]
  rw [sandwich, hQ, hmid, cc_kron_quad A hE hEt D hA C]

/-- Hayashi, **(4.6.13)**, p. 291: under the assumptions of Proposition 4.7 (with at least one
equation and one instrument), pooled OLS (the GMM estimator with `Ŵ = I_M ⊗ S_xx⁻¹`) is
consistent and asymptotically normal with
`Avar(δ̂_pooled OLS) = [Σₘ E(zᵢₘzᵢₘ')]⁻¹[Σₘ Σₕ σₘₕE(zᵢₘzᵢₕ')][Σₘ E(zᵢₘzᵢₘ')]⁻¹`. -/
theorem eq_4_6_13 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h4 : Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ) :
    TendstoInMeasure P (pooledGMM y D xc) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (pooledGMM y D xc n ω - δ)) atTop id
      (fun _ => P) (multivariateGaussian 0
        ((∑ m, sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc m))⁻¹ *
          (∑ m, ∑ h, σ m h •
            sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h)) *
          (∑ m, sigmaXZ P (surZ (ll := fun _ => l) D xc m)
            (surZ (ll := fun _ => l) D xc m))⁻¹)) := by
  set m₀ := Classical.arbitrary ι
  have L := cc_linGMM h h4 h5
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨m₀, a⟩ ⟨m₀, b⟩
  have hpd : (sigmaXX P xc).PosDef := homo_sigmaXX_posDef h.meas_x h5 h47 m₀
  have hdet := hpd.det_pos.ne'
  have hEt := ols_sigmaXX_transpose P xc
  have hsxx := cc_plim_sxx h hint
  have hW : PlimMat P (fun n ω => kronS (1 : Matrix ι ι ℝ) (sxx xc n ω)⁻¹)
      (kronS (1 : Matrix ι ι ℝ) (sigmaXX P xc)⁻¹) :=
    fun p q => cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)
      (cmt_plimMat_inv hsxx hdet p.2 q.2)
  have hWm : ∀ n, Measurable fun ω => kronS (1 : Matrix ι ι ℝ) (sxx xc n ω)⁻¹ := fun n =>
    Measurable.of_eval_matrix _ fun _ _ => measurable_const.mul
      (setup_measurable_inv.comp (setup_measurable_sxx (h.meas_x m₀) n)).eval_matrix
  have hWt : (kronS (1 : Matrix ι ι ℝ) (sigmaXX P xc)⁻¹).transpose =
      kronS 1 (sigmaXX P xc)⁻¹ := by
    rw [kronS_transpose, Matrix.transpose_one, Matrix.transpose_nonsing_inv, hEt]
  have hrows : ∀ m, ccRows (ccSigmaXZ (kk := fun _ => k) P (fun _ => xc)
      (surZ (ll := fun _ => l) D xc)) m = sigmaXX P xc * D m := fun m =>
    (eq_4_5_16' (ll := fun _ => l) hint hdet D m m).1
  have h1pd : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  have hQpd := gasy_QW_posDef (kronS_posDef h1pd hpd.inv) L.rank
  have hQ := hQpd.det_pos.ne'
  have hzz : ∀ m h', sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h') =
      (D m).transpose * sigmaXX P xc * D h' := fun m h' => sur_sigmaXZ_lin hint (D m) (D h')
  refine ⟨lgmm_consistent L hW hQ, ?_⟩
  have hn := lgmm_normal L hWm hW hWt hQ
  rw [eq_4_5_9 (h.meas_x m₀) h5.g_sq h47, pooled_sandwich_alg _ hdet hEt D hrows σ] at hn
  simp only [hzz]
  exact hn

/-- Hayashi, **(4.6.14)**, p. 291: on samples with `S_xx` nonsingular the estimated sandwich of
pooled OLS is `[Σₘ S_zz,m]⁻¹[Σₘ Σₕ σ̂ₘₕ(1/n)Σᵢ zᵢₘzᵢₕ'][Σₘ S_zz,m]⁻¹`, and (with `Σ̂ →p Σ`) it is
consistent for `Avar(δ̂_pooled OLS)`. -/
theorem eq_4_6_14 [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h4 : Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ) {Sh : ℕ → Ω → Matrix ι ι ℝ} (hSh : PlimMat P Sh σ) :
    (∀ n ω, (sxx xc n ω).det ≠ 0 →
      sandwich (ccSxz (kk := fun _ => k) (fun _ => xc) (surZ (ll := fun _ => l) D xc) n ω)
        (kronS 1 (sxx xc n ω)⁻¹) (kronS (Sh n ω) (sxx xc n ω)) =
      (∑ m, sxx (surZ (ll := fun _ => l) D xc m) n ω)⁻¹ * (∑ m, ∑ h, Sh n ω m h •
        sxz (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc h) n ω) *
        (∑ m, sxx (surZ (ll := fun _ => l) D xc m) n ω)⁻¹) ∧
    PlimMat P (fun n ω => sandwich (ccSxz (kk := fun _ => k) (fun _ => xc)
        (surZ (ll := fun _ => l) D xc) n ω) (kronS 1 (sxx xc n ω)⁻¹) (kronS (Sh n ω) (sxx xc n ω)))
      (sandwich (ccSigmaXZ (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
        (kronS 1 (sigmaXX P xc)⁻¹) (kronS σ (sigmaXX P xc))) := by
  set m₀ := Classical.arbitrary ι
  have L := cc_linGMM h h4 h5
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨m₀, a⟩ ⟨m₀, b⟩
  have hpd : (sigmaXX P xc).PosDef := homo_sigmaXX_posDef h.meas_x h5 h47 m₀
  have hdet := hpd.det_pos.ne'
  have hsxx := cc_plim_sxx h hint
  have hW : PlimMat P (fun n ω => kronS (1 : Matrix ι ι ℝ) (sxx xc n ω)⁻¹)
      (kronS (1 : Matrix ι ι ℝ) (sigmaXX P xc)⁻¹) :=
    fun p q => cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)
      (cmt_plimMat_inv hsxx hdet p.2 q.2)
  have h1pd : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  have hQ := (gasy_QW_posDef (kronS_posDef h1pd hpd.inv) L.rank).det_pos.ne'
  refine ⟨fun n ω hxx => ?_, lgmm_avar (cc_plim_sxz h) hW hQ (cc_plim_kronS h hint hSh)⟩
  rw [pooled_sandwich_alg _ hxx (sur_sxx_transpose xc n ω) D (pooled_rows D xc n ω)]
  simp only [pooled_szz, pooled_sxx_z]

omit [DecidableEq l] in
/-- Hayashi, **Review Question 4.6.7(b)** (p. 296): under the assumptions of Proposition 4.7,
`E(Zᵢ'Zᵢ) = Σₘ E(zᵢₘzᵢₘ')` (4.6.13′) is invertible (replace `Σ⁻¹` by `I` in (a)): it is
`Σ_xz'(I ⊗ E(xᵢxᵢ')⁻¹)Σ_xz` with `Σ_xz` of full column rank. -/
theorem review_4_6_7_b [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ι → ℕ → Ω → ℝ} {D : ι → Matrix k l ℝ} {xc : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ : Matrix ι ι ℝ}
    (h : MEAssumptions (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h4 : Assumption44' (kk := fun _ => k) P (fun _ => xc) (surZ (ll := fun _ => l) D xc))
    (h5 : Assumption45 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ))
    (h47 : Assumption47 (kk := fun _ => k) (ll := fun _ => l) P y (surZ D xc) (fun _ => xc)
      (fun _ => δ) σ) :
    (∑ m, sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc m)).PosDef := by
  set m₀ := Classical.arbitrary ι
  have L := cc_linGMM h h4 h5
  have hint : ∀ a b, Integrable (fun ω => xc 0 ω a * xc 0 ω b) P := fun a b =>
    homo_xx_integrable h.meas_x h5 h47 ⟨m₀, a⟩ ⟨m₀, b⟩
  have hpd : (sigmaXX P xc).PosDef := homo_sigmaXX_posDef h.meas_x h5 h47 m₀
  have hdet := hpd.det_pos.ne'
  have hrows : ∀ m, ccRows (ccSigmaXZ (kk := fun _ => k) P (fun _ => xc)
      (surZ (ll := fun _ => l) D xc)) m = sigmaXX P xc * D m := fun m =>
    (eq_4_5_16' (ll := fun _ => l) hint hdet D m m).1
  have h1pd : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  have hQpd := gasy_QW_posDef (kronS_posDef h1pd hpd.inv) L.rank
  rw [cc_kron_quad _ hdet (ols_sigmaXX_transpose P xc) D hrows, pooled_sum_one] at hQpd
  have hzz : ∀ m, sigmaXZ P (surZ (ll := fun _ => l) D xc m) (surZ (ll := fun _ => l) D xc m) =
      (D m).transpose * sigmaXX P xc * D m := fun m => sur_sigmaXZ_lin hint (D m) (D m)
  simp only [hzz]
  exact hQpd

end Hayashi.MultipleEquationGMM
