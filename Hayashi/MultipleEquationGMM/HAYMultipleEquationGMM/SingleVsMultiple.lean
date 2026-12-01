/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.Asymptotics
import HAYSingleEquationGMM.Homoskedasticity

/-!
# Single-equation versus multiple-equation estimation

Hayashi, *Econometrics* (2000), §4.4, pp. 271–274, with Review Question 4.4.1.

* (4.4.1): equation-by-equation GMM is the multiple-equation GMM estimator with a block-diagonal
  weighting matrix — `S_xz'ŴS_xz` and `(S_xz'ŴS_xz)⁻¹S_xz'Ŵ` are block diagonal (formulas (A.5),
  (A.9)) — whenever every equation's `S_xz,m'ŴₘₘS_xz,m` is nonsingular (`me_gmmCoef_blockDiag`,
  `eq_4_4_1`); equation-by-equation 2SLS is the case `Ŵₘₘ = S_xx,m⁻¹` (`review_4_4_1`).
* **Proposition 4.3 (a)**: if every equation is just identified, equation-by-equation and
  multiple-equation GMM (any nonsingular weights) are numerically equal to the IV estimator
  `S_xz⁻¹s_xy` (`prop_4_3_a`).
* (4.4.2)–(4.4.3) and **Proposition 4.3 (b)**: if the equations are "unrelated", `S` is block
  diagonal, `S⁻¹` is the block diagonal of the `Sₘₘ⁻¹` (`eq_4_4_3`), and efficient
  equation-by-equation GMM is asymptotically equivalent to efficient multiple-equation GMM:
  `√n` times the difference `→p 0` (`prop_4_3_b`; the version with the weighting matrices is
  `eq_4_4_4_equiv`).
* (4.4.4), "joint estimation can be hazardous": if the orthogonality conditions fail,
  `plim δ̂(Ŵ) − δ = (Σ'WΣ)⁻¹Σ'W E(gᵢ)` (`eq_4_4_4`); with block-diagonal `W` (equation-by-equation
  GMM) the bias of an equation whose own orthogonality conditions hold is zero
  (`eq_4_4_4_ebe`). That the bias of the other equations can be nonzero under joint estimation
  is Analytical Exercise 9 (`Exercises`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {kk ll : ι → Type*} [∀ m, Fintype (kk m)] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (kk m)]
  [∀ m, DecidableEq (ll m)]

/-! ### Block-diagonal weighting matrices -/

/-- The `m`-th block `vₘ` of a stacked vector, as a vector of `ℝ^{Kₘ}`. -/
def meBlock (v : EuclideanSpace ℝ (Σ m, kk m)) (m : ι) : EuclideanSpace ℝ (kk m) :=
  WithLp.toLp 2 fun a => v ⟨m, a⟩

/-- Hayashi, (4.4.1), p. 271: the equation-by-equation GMM estimator, the stack of the
single-equation estimators `δ̂ₘ(Ŵₘₘ) = (S_xz,m'ŴₘₘS_xz,m)⁻¹S_xz,m'Ŵₘₘs_xy,m`. -/
noncomputable def meEbe (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (Wm : (m : ι) → ℕ → Ω → Matrix (kk m) (kk m) ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Σ m, ll m) :=
  WithLp.toLp 2 fun p => gmmEst (y p.1) (z p.1) (x p.1) (Wm p.1) n ω p.2

omit [(m : ι) → DecidableEq (kk m)] in
/-- Hayashi, (A.5) and (A.9) as used on p. 271: for block-diagonal `A` and `W` with every
`Aₘ'WₘAₘ` nonsingular, `(A'WA)⁻¹A'W` is block diagonal with blocks `(Aₘ'WₘAₘ)⁻¹Aₘ'Wₘ`. -/
theorem me_M_blockDiag (A : (m : ι) → Matrix (kk m) (ll m) ℝ)
    (W : (m : ι) → Matrix (kk m) (kk m) ℝ) (hQ : ∀ m, ((A m).transpose * W m * A m).det ≠ 0) :
    ((blockDiagonal' A).transpose * blockDiagonal' W * blockDiagonal' A)⁻¹ *
        (blockDiagonal' A).transpose * blockDiagonal' W =
      blockDiagonal' fun m => ((A m).transpose * W m * A m)⁻¹ * (A m).transpose * W m := by
  have hM : (blockDiagonal' A).transpose * blockDiagonal' W * blockDiagonal' A =
      blockDiagonal' fun m => (A m).transpose * W m * A m := by
    rw [blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  rw [hM, part_blockDiagonal_inv _ hQ, blockDiagonal'_transpose, ← blockDiagonal'_mul,
    ← blockDiagonal'_mul]

omit [(m : ι) → DecidableEq (kk m)] in
/-- Hayashi, (4.4.1), p. 271, at the level of the moments: with block-diagonal `A = S_xz` and
`W = diag(Ŵₘₘ)`, the multiple-equation GMM formula is, block by block, the single-equation
formula `(Aₘ'ŴₘₘAₘ)⁻¹Aₘ'Ŵₘₘbₘ`, whenever every `Aₘ'ŴₘₘAₘ` is nonsingular. -/
theorem me_gmmCoef_blockDiag (A : (m : ι) → Matrix (kk m) (ll m) ℝ)
    (W : (m : ι) → Matrix (kk m) (kk m) ℝ) (hQ : ∀ m, ((A m).transpose * W m * A m).det ≠ 0)
    (b : EuclideanSpace ℝ (Σ m, kk m)) (p : Σ m, ll m) :
    gmmCoef (blockDiagonal' A) (blockDiagonal' W) b p =
      gmmCoef (A p.1) (W p.1) (meBlock b p.1) p.2 := by
  rw [gmmCoef, me_M_blockDiag A W hQ, me_blockDiag_mulVecE]
  rfl

omit mΩ in
omit [(m : ι) → DecidableEq (kk m)] in
/-- Hayashi, **(4.4.1)**, p. 271: the equation-by-equation GMM estimator with weights `Ŵₘₘ` is
the multiple-equation GMM estimator `δ̂(Ŵ)` with `Ŵ = diag(Ŵ₁₁, …, Ŵ_MM)` (on every sample on
which each `S_xz,m'ŴₘₘS_xz,m` is nonsingular): "the equation-by-equation GMM is a particular
multiple-equation GMM". -/
theorem eq_4_4_1 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (Wm : (m : ι) → ℕ → Ω → Matrix (kk m) (kk m) ℝ) (n : ℕ) (ω : Ω)
    (hQ : ∀ m, ((sxz (x m) (z m) n ω).transpose * Wm m n ω * sxz (x m) (z m) n ω).det ≠ 0) :
    meEst y z x (fun n ω => blockDiagonal' fun m => Wm m n ω) n ω = meEbe y z x Wm n ω := by
  ext p
  rw [meEst, lgmmEst, meSxz, me_gmmCoef_blockDiag _ _ hQ]
  rfl

omit mΩ in
/-- Hayashi, **Review Question 4.4.1** (p. 274): equation-by-equation 2SLS is the
multiple-equation GMM estimator (4.2.3) with `Ŵ` block diagonal and
`Ŵₘₘ = ((1/n)Σᵢ xᵢₘxᵢₘ')⁻¹` (where the blocks `S_xz,m'S_xx,m⁻¹S_xz,m` are nonsingular). -/
theorem review_4_4_1 (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)) (n : ℕ) (ω : Ω)
    (hQ : ∀ m, ((sxz (x m) (z m) n ω).transpose * (sxx (x m) n ω)⁻¹ *
      sxz (x m) (z m) n ω).det ≠ 0) :
    meEst y z x (fun n ω => blockDiagonal' fun m => (sxx (x m) n ω)⁻¹) n ω =
      WithLp.toLp 2 fun p => tsls (y p.1) (z p.1) (x p.1) n ω p.2 :=
  eq_4_4_1 y z x (fun m n ω => (sxx (x m) n ω)⁻¹) n ω hQ

/-! ### Proposition 4.3 (a): just-identified systems -/

/-- A block-diagonal matrix with nonsingular square blocks is nonsingular, with the
block-diagonal inverse. -/
theorem me_blockDiag_det_ne_zero (A : (m : ι) → Matrix (kk m) (kk m) ℝ)
    (hA : ∀ m, (A m).det ≠ 0) : (blockDiagonal' A).det ≠ 0 := by
  have h : blockDiagonal' A * blockDiagonal' (fun m => (A m)⁻¹) = 1 := by
    rw [← blockDiagonal'_mul]
    have : (fun m => A m * (A m)⁻¹) = (1 : ∀ m, Matrix (kk m) (kk m) ℝ) := by
      funext m
      exact mul_nonsing_inv (A m) (isUnit_iff_ne_zero.mpr (hA m))
    rw [this, blockDiagonal'_one]
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact left_ne_zero_of_mul_eq_one hd

omit mΩ in
/-- Hayashi, **Proposition 4.3 (a)** (p. 273): if every equation is just identified
(`Lₘ = Kₘ`, `S_xz,m` square and nonsingular), the multiple-equation GMM estimator with any
nonsingular `Ŵ` equals the multiple-equation IV estimator `S_xz⁻¹s_xy`, which is the collection of
the single-equation IV estimators `S_xz,m⁻¹s_xy,m`, which equal the equation-by-equation GMM
estimators with any nonsingular `Ŵₘₘ`. -/
theorem prop_4_3_a (y : ι → ℕ → Ω → ℝ) (z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m))
    (W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ)
    (Wm : (m : ι) → ℕ → Ω → Matrix (kk m) (kk m) ℝ) (n : ℕ) (ω : Ω)
    (hA : ∀ m, (sxz (x m) (z m) n ω).det ≠ 0) (hW : (W n ω).det ≠ 0)
    (hWm : ∀ m, (Wm m n ω).det ≠ 0) :
    meEst y z x W n ω = mulVecE (meSxz x z n ω)⁻¹ (meSxy y x n ω) ∧
    (∀ p : Σ m, kk m, meEst y z x W n ω p =
      mulVecE (sxz (x p.1) (z p.1) n ω)⁻¹ (sxy (y p.1) (x p.1) n ω) p.2) ∧
    meEst y z x W n ω = meEbe y z x Wm n ω := by
  have hdet := me_blockDiag_det_ne_zero (fun m => sxz (x m) (z m) n ω) hA
  have h1 : meEst y z x W n ω = mulVecE (meSxz x z n ω)⁻¹ (meSxy y x n ω) := by
    rw [meEst, lgmmEst]
    unfold meSxz
    rw [eq_3_4_4 _ _ hdet hW]
  have h2 : ∀ p : Σ m, kk m, meEst y z x W n ω p =
      mulVecE (sxz (x p.1) (z p.1) n ω)⁻¹ (sxy (y p.1) (x p.1) n ω) p.2 := fun p => by
    rw [h1, meSxz, part_blockDiagonal_inv _ hA, me_blockDiag_mulVecE]
    rfl
  refine ⟨h1, h2, ?_⟩
  ext p
  rw [h2 p]
  simp only [meEbe, gmmEst, eq_3_4_4 _ _ (hA p.1) (hWm p.1)]

/-! ### Proposition 4.3 (b): unrelated equations -/

omit [∀ m, Fintype (kk m)] [∀ m, Fintype (ll m)] [∀ m, DecidableEq (ll m)] in
omit [Fintype ι] [(m : ι) → DecidableEq (kk m)] in
/-- Block-diagonal random matrices converge in probability when their blocks do (Hayashi
(4.4.2), p. 272). -/
theorem me_plim_blockDiag {P : Measure Ω} {W : (m : ι) → ℕ → Ω → Matrix (kk m) (ll m) ℝ}
    {W₀ : (m : ι) → Matrix (kk m) (ll m) ℝ} (hW : ∀ m, PlimMat P (W m) (W₀ m)) :
    PlimMat P (fun n ω => blockDiagonal' fun m => W m n ω) (blockDiagonal' W₀) := by
  rintro ⟨m, a⟩ ⟨m', b⟩
  by_cases hmh : m = m'
  · subst hmh
    simp only [blockDiagonal'_apply_eq]
    exact hW m a b
  · simp only [blockDiagonal'_apply_ne _ _ _ hmh]
    exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds

omit [Fintype ι] [DecidableEq ι] [(m : ι) → Fintype (kk m)] [(m : ι) → DecidableEq (kk m)] in
/-- The diagonal blocks `Sₘₘ` of a positive definite `S` are positive definite. -/
theorem me_partBlock_posDef {S : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : S.PosDef) (m : ι) :
    (partBlock S m m).PosDef :=
  hS.submatrix (e := Sigma.mk m) sigma_mk_injective

/-- Hayashi, **(4.4.3)**, p. 272: if the equations are "unrelated", `E(εᵢₘεᵢₕxᵢₘxᵢₕ') = 0` for
`m ≠ h`, then `S` is block diagonal, `S = diag(S₁₁, …, S_MM)`, and (for `S` positive definite)
`S⁻¹ = diag(S₁₁⁻¹, …, S_MM⁻¹)`, the probability limit (4.4.2) of the efficient
equation-by-equation weighting matrix. -/
theorem eq_4_4_3 {S : Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : S.PosDef)
    (hunrel : ∀ m h, m ≠ h → partBlock S m h = 0) :
    S = blockDiagonal' (fun m => partBlock S m m) ∧
      S⁻¹ = blockDiagonal' (fun m => (partBlock S m m)⁻¹) := by
  have hS' : S = blockDiagonal' (fun m => partBlock S m m) := by
    ext ⟨m, a⟩ ⟨m', b⟩
    by_cases hmh : m = m'
    · subst hmh
      simp [partBlock]
    · rw [blockDiagonal'_apply_ne _ _ _ hmh]
      exact congrFun (congrFun (hunrel m m' hmh) a) b
  refine ⟨hS', ?_⟩
  conv_lhs => rw [hS']
  exact part_blockDiagonal_inv _ fun m => (me_partBlock_posDef hS m).det_pos.ne'

/-- Hayashi, p. 272 and Review Question 3.5.3, the step to (4.4.4): if the equations are
unrelated and `Ŵ = diag(Ŵ₁₁, …, Ŵ_MM)` with `Ŵₘₘ →p Sₘₘ⁻¹` (efficient equation-by-equation
weighting), then `Ŵ − Ŝ⁻¹ →p 0` for consistent `Ŝ`, and
`√n δ̂(Ŵ) − √n δ̂(Ŝ⁻¹) →p 0`. -/
theorem eq_4_4_4_equiv {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    (hunrel : ∀ m h, m ≠ h → partBlock (meSmat P y z x δ) m h = 0)
    {Wm : (m : ι) → ℕ → Ω → Matrix (kk m) (kk m) ℝ}
    (hWm : ∀ m, PlimMat P (Wm m) (partBlock (meSmat P y z x δ) m m)⁻¹)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ)) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) • meEst y z x (fun n ω => blockDiagonal' fun m => Wm m n ω) n ω -
        √(n : ℝ) • meEst y z x (fun n ω => (Shat n ω)⁻¹) n ω) atTop 0 := by
  have hL := me_linGMM h h4 h5
  have hS' := eq_4_4_3 hL.S_posDef hunrel
  have h1 : PlimMat P (fun n ω => blockDiagonal' fun m => Wm m n ω) (meSmat P y z x δ)⁻¹ := by
    rw [hS'.2]
    exact me_plim_blockDiag hWm
  exact lgmm_equiv hL h1 (cmt_plimMat_inv hS hL.S_posDef.det_pos.ne')
    (lgmm_G_posDef hL).det_pos.ne'

/-- `S_xz,m'ŴₘₘS_xz,m` is nonsingular with probability approaching one when `Ŵₘₘ →p Sₘₘ⁻¹`. -/
theorem me_prob_block_singular {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    {Wm : (m : ι) → ℕ → Ω → Matrix (kk m) (kk m) ℝ}
    (hWm : ∀ m, PlimMat P (Wm m) (partBlock (meSmat P y z x δ) m m)⁻¹) (m : ι) :
    Tendsto (fun n => P {ω | ((sxz (x m) (z m) n ω).transpose * Wm m n ω *
      sxz (x m) (z m) n ω).det = 0}) atTop (𝓝 0) := by
  obtain ⟨hst, herg⟩ := me_erg_eq h m
  have hA := gset_plim_sxz' (h.meas_y m) (h.meas_z m) (h.meas_x m) hst herg (h.xz_int m)
  have hpd := me_partBlock_posDef (me_smat_posDef h5) m
  exact review_3_4_5 hA (hWm m) (gasy_QW_posDef hpd.inv (h4 m)).det_pos.ne'

/-- Hayashi, **Proposition 4.3 (b)** (p. 273): if the equations are "unrelated" in the sense of
(4.4.3), the efficient equation-by-equation GMM estimator (each equation estimated by
single-equation GMM with `Ŵₘₘ →p Sₘₘ⁻¹`) and the efficient multiple-equation GMM estimator
`δ̂(Ŝ⁻¹)` are asymptotically equivalent: `√n` times their difference converges to zero in
probability. -/
theorem prop_4_3_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} {δ : (m : ι) → EuclideanSpace ℝ (ll m)}
    (h : MEAssumptions P y z x δ) (h4 : Assumption44 P x z) (h5 : Assumption45 P y z x δ)
    (hunrel : ∀ m h, m ≠ h → partBlock (meSmat P y z x δ) m h = 0)
    {Wm : (m : ι) → ℕ → Ω → Matrix (kk m) (kk m) ℝ}
    (hWm : ∀ m, PlimMat P (Wm m) (partBlock (meSmat P y z x δ) m m)⁻¹)
    {Shat : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} (hS : PlimMat P Shat (meSmat P y z x δ)) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • (meEbe y z x Wm n ω -
      meEst y z x (fun n ω => (Shat n ω)⁻¹) n ω)) atTop 0 := by
  have h1 := eq_4_4_4_equiv h h4 h5 hunrel hWm hS
  -- the two estimators differ only where some block is singular
  have hbad : Tendsto (fun (n : ℕ) => P {ω | √(n : ℝ) • meEbe y z x Wm n ω -
      √(n : ℝ) • meEst y z x (fun n ω => blockDiagonal' fun m => Wm m n ω) n ω ≠ 0}) atTop
      (𝓝 0) := by
    have hsum := tendsto_finsetSum Finset.univ fun m (_ : m ∈ Finset.univ) =>
      me_prob_block_singular h h4 h5 hWm m
    simp only [Finset.sum_const_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le _ _)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra hne
    push Not at hne
    apply hω
    rw [eq_4_4_1 y z x Wm n ω hne, sub_self]
  have h2 := setup_tendstoInMeasure_of_ne_zero hbad
  have h3 := cmt_plim_add (β := 0) (γ := 0) h2 h1
  rw [add_zero] at h3
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [smul_sub]
  abel

/-! ### Misspecification: (4.4.4) -/

omit [DecidableEq ι] [(m : ι) → DecidableEq (kk m)] [(m : ι) → DecidableEq (ll m)] in
/-- Without the orthogonality conditions, `ḡ →p E(gᵢ)` under Assumption 4.2 when `E(gᵢ)`
exists (the ergodic theorem). -/
theorem me_plim_gbar_mean {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    (hst : IsStrictlyStationary P (meW y z x)) (herg : IsErgodicProc P (meW y z x))
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} (hint : Integrable (meG y z x δ 0) P) :
    TendstoInMeasure P (meGbar y z x δ) atTop (fun _ => ∫ ω, meG y z x δ 0 ω ∂P) :=
  (theorem_14_9 (fun t => (me_measurable_Gmap δ).comp (me_measurable_W hy hz hx t))
    (stat_comp (me_measurable_W hy hz hx) hst (me_measurable_Gmap δ))
    (erg_comp herg (me_measurable_Gmap δ)) hint).2

omit [(m : ι) → DecidableEq (kk m)] in
/-- Hayashi, **(4.4.4)**, p. 274: if the orthogonality conditions fail (for instance only for
the `M`-th equation, `E(x_{iM}ε_{iM}) ≠ 0`), then under Assumption 4.2, `S_xz →p Σ_xz` and
`Ŵ →p W` (`Σ_xz'WΣ_xz` nonsingular), `plim δ̂(Ŵ) − δ = (Σ_xz'WΣ_xz)⁻¹Σ_xz'W E(gᵢ)`, where `E(gᵢ)`
stacks the `E(xᵢₘεᵢₘ)`. -/
theorem eq_4_4_4 {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → ℕ → Ω → ℝ}
    {z : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (ll m)}
    {x : (m : ι) → ℕ → Ω → EuclideanSpace ℝ (kk m)} (hy : ∀ m t, Measurable (y m t))
    (hz : ∀ m t, Measurable (z m t)) (hx : ∀ m t, Measurable (x m t))
    (hst : IsStrictlyStationary P (meW y z x)) (herg : IsErgodicProc P (meW y z x))
    {δ : (m : ι) → EuclideanSpace ℝ (ll m)} (hint : Integrable (meG y z x δ 0) P)
    (hxz : ∀ m a b, Integrable (fun ω => x m 0 ω a * z m 0 ω b) P)
    {W : ℕ → Ω → Matrix (Σ m, kk m) (Σ m, kk m) ℝ} {W₀ : Matrix (Σ m, kk m) (Σ m, kk m) ℝ}
    (hW : PlimMat P W W₀) (hQ : ((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z).det ≠ 0) :
    TendstoInMeasure P (meEst y z x W) atTop (fun _ => meStack δ +
      mulVecE (((meSigmaXZ P x z).transpose * W₀ * meSigmaXZ P x z)⁻¹ *
        (meSigmaXZ P x z).transpose * W₀) (∫ ω, meG y z x δ 0 ω ∂P)) := by
  have hA : PlimMat P (meSxz x z) (meSigmaXZ P x z) := by
    classical
    rintro ⟨m, a⟩ ⟨m', b⟩
    by_cases hmh : m = m'
    · subst hmh
      simp only [meSxz, meSigmaXZ, blockDiagonal'_apply_eq]
      exact gset_plim_sxz' (hy m) (hz m) (hx m)
        (stat_comp (me_measurable_W hy hz hx) hst (measurable_pi_apply m))
        (erg_comp herg (measurable_pi_apply m)) (hxz m) a b
    · simp only [meSxz, meSigmaXZ, blockDiagonal'_apply_ne _ _ _ hmh]
      exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  exact lgmm_bias (eq_4_2_5 y z x δ) hA (me_plim_gbar_mean hy hz hx hst herg hint) hW hQ

omit [(m : ι) → DecidableEq (kk m)] in
/-- Hayashi, p. 274: "this problem does not arise for the equation-by-equation GMM which
constrains `Ŵ` to be block diagonal": with `W = diag(Wₘₘ)` (each `Σ_xz,m'WₘₘΣ_xz,m`
nonsingular) the asymptotic bias `(Σ'WΣ)⁻¹Σ'W E(gᵢ)` of (4.4.4) in equation `m` is
`(Σₘ'WₘₘΣₘ)⁻¹Σₘ'Wₘₘ E(xᵢₘεᵢₘ)`, zero whenever equation `m`'s own orthogonality conditions hold. -/
theorem eq_4_4_4_ebe (A : (m : ι) → Matrix (kk m) (ll m) ℝ)
    (W : (m : ι) → Matrix (kk m) (kk m) ℝ) (hQ : ∀ m, ((A m).transpose * W m * A m).det ≠ 0)
    (g₀ : EuclideanSpace ℝ (Σ m, kk m)) (m : ι) (hm : meBlock g₀ m = 0) (j : ll m) :
    mulVecE (((blockDiagonal' A).transpose * blockDiagonal' W * blockDiagonal' A)⁻¹ *
      (blockDiagonal' A).transpose * blockDiagonal' W) g₀ ⟨m, j⟩ = 0 := by
  rw [me_M_blockDiag A W hQ, me_blockDiag_mulVecE]
  have e : (fun a => g₀ ⟨m, a⟩) = 0 := funext fun a => congrFun (congrArg WithLp.ofLp hm) a
  simp only at e ⊢
  rw [e, Matrix.mulVec_zero, Pi.zero_apply]

end Hayashi.MultipleEquationGMM
