/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYPanelData.Hausman

/-!
# The GMM interpretation of fixed effects

Hayashi, *Econometrics* (2000), Analytical Exercise 2 (pp. 352–355) and Analytical
Exercise 5(c) (p. 357).

`C` is an `M × (M − 1)` matrix of full column rank with `C'1_M = 0` (condition (8)).
Premultiplying the `M` equations (5.1.1″) by `C'` gives the `M − 1` equations
`ŷᵢ = F̂ᵢβ + η̂ᵢ` (9), with `ŷᵢ = C'yᵢ`, `F̂ᵢ = C'Fᵢ` and `η̂ᵢ = C'ηᵢ`. The `j`-th row of `F̂ᵢ` is
`Âⱼ'xᵢ` with `Âⱼ = Σₘ cₘⱼAₘ` (`gmA`), so the transformed system is again an error-components
model, now with no time-invariant regressors (`B = 0` with no columns), no individual effect,
and error covariance `C'ΣC`.

Proved:
* **Ex. 2(b)**: `ŷᵢ = F̂ᵢβ + η̂ᵢ` (`exercise_5_2_b`), and `η̂ᵢ = C'ηᵢ = C'εᵢ` (`gm_eta`);
* **Ex. 2(c)**: the transformed system satisfies all the assumptions of the error-components
  model (`exercise_5_2_c`); its identification condition is equivalent to (5.1.15)
  (`gm_ident_iff`), and `E(ĝᵢĝᵢ') = (C'ΣC) ⊗ E(xᵢxᵢ')` (`exercise_5_2_c_S`);
* **Ex. 2(d), (h)**: the GMM estimator (7) with `Ŵ = (C'C)⁻¹ ⊗ S_xx⁻¹` (10), or with
  `Ψ̂ = σ̂²C'C` (16), is numerically the fixed-effects estimator (`exercise_5_2_d`,
  `exercise_5_2_h`); under (15), `Ψ = σ²C'C` and `σ̂²C'C` is consistent (`exercise_5_2_h_psi`);
* **Ex. 2(e)**: the efficient GMM estimator is (12) (`exercise_5_2_e_formula`), it is
  consistent, asymptotically normal and efficient (`exercise_5_2_e`), and its asymptotic
  variance is `[E(F̂ᵢ'Ψ⁻¹F̂ᵢ)]⁻¹` (13) (`exercise_5_2_e_avar`);
* **Ex. 2(f)**: `Ψ̂` of (14) is consistent (`exercise_5_2_f`);
* **Ex. 2(g)**: Sargan's statistic is asymptotically `χ²(K(M − 1) − #β)` (`exercise_5_2_g`);
* **Ex. 5(c)**: `E(F̂ᵢ'Ψ⁻¹F̂ᵢ)` is positive definite (`exercise_5_5_c`).

The `p ⊕ Empty`-indexed coefficient of the transformed model is `β` with an empty `γ`; the
block identities `gm_block_SFF`, `gm_block_SFy` translate.
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM
open Econometrics.SamplingDistributions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι κ k p q O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q] [MeasurableSpace O]

/-! ### The transformed system -/

/-- Hayashi, Ex. 2(b), p. 352: the `j`-th row of `F̂ᵢ = C'Fᵢ` is `Âⱼ'xᵢ` with `Âⱼ = Σₘ cₘⱼAₘ`. -/
def gmA (C : Matrix ι κ ℝ) (A : ι → Matrix k p ℝ) : κ → Matrix k p ℝ :=
  fun j => Matrix.of fun l a => ∑ m, C m j * A m l a

/-- Hayashi, Ex. 2(b), p. 352: `ŷᵢ = C'yᵢ`. -/
def gmY (C : Matrix ι κ ℝ) (yO : O → ι → ℝ) : O → κ → ℝ := fun o => Cᵀ *ᵥ yO o

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq k] [Fintype p] [DecidableEq p] in
/-- `F̂ᵢ = C'Fᵢ`. -/
theorem gm_F (C : Matrix ι κ ℝ) (A : ι → Matrix k p ℝ) (x : EuclideanSpace ℝ k) :
    ecF (gmA C A) x = Cᵀ * ecF A x := by
  ext j a
  simp only [ecF, gmA, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- `C'1_M = 0` columnwise: `Σₘ cₘⱼ = 0`. -/
theorem gm_colsum {C : Matrix ι κ ℝ} (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (j : κ) :
    ∑ m, C m j = 0 := by
  have := congrFun h1 j
  simpa [Matrix.mulVec, dotProduct] using this

omit [Fintype κ] [DecidableEq κ] in
/-- `C'Q = C'` when `C'1_M = 0`. -/
theorem gm_CtQ {C : Matrix ι κ ℝ} (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) :
    Cᵀ * withinQ ι = Cᵀ := by
  ext j m
  simp only [Matrix.mul_apply, within_Q_apply, Matrix.transpose_apply, mul_sub, mul_ite,
    mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, ← Finset.sum_mul, gm_colsum h1 j, zero_mul, sub_zero]

omit [DecidableEq q] [MeasurableSpace O] in
omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq k] [DecidableEq p] in
/-- The composite error of the transformed system: `ε̂ᵢⱼ = Σₘ cₘⱼεᵢₘ`, i.e. `ε̂ᵢ = C'εᵢ`. -/
theorem gm_eps {C : Matrix ι κ ℝ} (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (yO : O → ι → ℝ)
    (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ)
    (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) (o : O) (j : κ) :
    ecEps (gmY C yO) xO (gmA C A) (0 : Matrix k Empty ℝ) β 0 o j =
      ∑ m, C m j * ecEps yO xO A B β γ o m := by
  have hF : ∀ (A' : ι → Matrix k p ℝ) m, ((A' m)ᵀ *ᵥ (xO o).ofLp) ⬝ᵥ β.ofLp =
      (ecF A' (xO o) *ᵥ β.ofLp) m := fun A' m => rfl
  have hF' : ((gmA C A j)ᵀ *ᵥ (xO o).ofLp) ⬝ᵥ β.ofLp =
      (ecF (gmA C A) (xO o) *ᵥ β.ofLp) j := rfl
  simp only [ecEps, hF, hF', gm_F, ← Matrix.mulVec_mulVec, gmY, Matrix.transpose_zero,
    Matrix.zero_mulVec, zero_dotProduct, sub_zero, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, gm_colsum h1 j, zero_mul]
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq k] [DecidableEq p] [DecidableEq q]
  [MeasurableSpace O] in
/-- Hayashi, Ex. 2(c) hint, p. 353: `η̂ᵢ = C'ηᵢ = C'εᵢ` (since `εᵢ = 1_M·αᵢ + ηᵢ`). -/
theorem gm_eta {C : Matrix ι κ ℝ} (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (yO : O → ι → ℝ)
    (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ)
    (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) (o : O) (j : κ) :
    ecEta (gmY C yO) xO (fun _ => 0) (gmA C A) (0 : Matrix k Empty ℝ) β 0 o j =
      ∑ m, C m j * ecEta yO xO αO A B β γ o m ∧
    ecEta (gmY C yO) xO (fun _ => 0) (gmA C A) (0 : Matrix k Empty ℝ) β 0 o j =
      ∑ m, C m j * ecEps yO xO A B β γ o m := by
  have e2 : ecEta (gmY C yO) xO (fun _ => 0) (gmA C A) (0 : Matrix k Empty ℝ) β 0 o j =
      ∑ m, C m j * ecEps yO xO A B β γ o m := by
    rw [ecEta, gm_eps h1 yO xO A B β γ o j, sub_zero]
  refine ⟨e2.trans ?_, e2⟩
  have e3 : ∀ m, ecEps yO xO A B β γ o m = ecEta yO xO αO A B β γ o m + αO o := fun m => by
    simp [ecEta]
  simp only [e3, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, gm_colsum h1 j, zero_mul,
    add_zero]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq k] [DecidableEq p] [DecidableEq q]
  [MeasurableSpace O] in
/-- Hayashi, **Analytical Exercise 2(b)** (p. 352): premultiplying (5.1.1″) by `C'` gives the
`M − 1` equations `ŷᵢ = F̂ᵢβ + η̂ᵢ` (9), `ŷᵢ = C'yᵢ`, `F̂ᵢ = C'Fᵢ`, `η̂ᵢ = C'ηᵢ`: the fixed effect
and the time-invariant regressors drop out. -/
theorem exercise_5_2_b {C : Matrix ι κ ℝ} (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (yO : O → ι → ℝ)
    (xO : O → EuclideanSpace ℝ k) (αO : O → ℝ) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ)
    (β : EuclideanSpace ℝ p) (γ : EuclideanSpace ℝ q) (o : O) :
    gmY C yO o = (Cᵀ * ecF A (xO o)) *ᵥ β.ofLp +
      Cᵀ *ᵥ fun m => ecEta yO xO αO A B β γ o m := by
  ext j
  have h := (gm_eta h1 yO xO αO A B β γ o j).1
  have e : ecEta (gmY C yO) xO (fun _ => 0) (gmA C A) (0 : Matrix k Empty ℝ) β 0 o j =
      gmY C yO o j - ((Cᵀ * ecF A (xO o)) *ᵥ β.ofLp) j := by
    simp only [ecEta, ecEps, Matrix.transpose_zero, Matrix.zero_mulVec, zero_dotProduct,
      sub_zero]
    rw [← gm_F]
    rfl
  have hη : (Cᵀ *ᵥ fun m => ecEta yO xO αO A B β γ o m) j =
      ∑ m, C m j * ecEta yO xO αO A B β γ o m := by
    simp [Matrix.mulVec, dotProduct]
  rw [Pi.add_apply, hη, ← h, e]
  ring

/-! ### Analytical Exercise 2(c): the transformed system is an error-components model -/

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype p] [DecidableEq p] in
/-- `Â` stacked: `E(F̂ᵢ ⊗ xᵢ)`'s coefficient matrix is `(C' ⊗ I_K)A`. -/
theorem gm_Ast (C : Matrix ι κ ℝ) (A : ι → Matrix k p ℝ) :
    ecAst (gmA C A) = exKron Cᵀ (1 : Matrix k k ℝ) * ecAst A := by
  ext ⟨j, l⟩ a
  simp [ecAst, gmA, exKron, Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]

omit [DecidableEq p] in
/-- Hayashi, Ex. 2(c) hint (answer sheet), p. 353: `(C' ⊗ I_K)A` and `(Q ⊗ I_K)A` have the same
rank, because `Q ⊗ I = (C(C'C)⁻¹ ⊗ I)(C' ⊗ I)` and `C' ⊗ I = (C' ⊗ I)(Q ⊗ I)`. -/
theorem gm_rank_eq {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0)
    (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (hcard : Fintype.card κ + 1 = Fintype.card ι)
    (M : Matrix (Σ _ : ι, k) p ℝ) :
    (exKron Cᵀ (1 : Matrix k k ℝ) * M).rank =
      (exKron (withinQ ι) (1 : Matrix k k ℝ) * M).rank := by
  have e1 : exKron (withinQ ι) (1 : Matrix k k ℝ) =
      exKron (C * (Cᵀ * C)⁻¹) (1 : Matrix k k ℝ) * exKron Cᵀ (1 : Matrix k k ℝ) := by
    rw [ex_kron_mul, Matrix.mul_one, ← exercise_5_2_11 C hC h1 hcard, projMat]
  have e2 : exKron Cᵀ (1 : Matrix k k ℝ) =
      exKron Cᵀ (1 : Matrix k k ℝ) * exKron (withinQ ι) (1 : Matrix k k ℝ) := by
    rw [ex_kron_mul, Matrix.mul_one, gm_CtQ h1]
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [e2, Matrix.mul_assoc]
    exact Matrix.rank_mul_le_right _ _
  · conv_lhs => rw [e1, Matrix.mul_assoc]
    exact Matrix.rank_mul_le_right _ _

omit [DecidableEq p] in
/-- A matrix with an extra empty block of columns has the rank of the matrix. -/
theorem gm_rank_fromCols_empty {r : Type*} (M : Matrix r p ℝ)
    (N : Matrix r Empty ℝ) : (Matrix.fromCols M N).rank = M.rank := by
  have e : Matrix.fromCols M N = M.submatrix (Equiv.refl r) (Equiv.sumEmpty p Empty) := by
    ext i c
    rcases c with a | e
    · rfl
    · exact e.elim
  rw [e, Matrix.rank_submatrix]

omit [MeasurableSpace O] in
omit [DecidableEq p] in
/-- Hayashi, Ex. 2(c), p. 353: the identification condition of the transformed system,
`E(F̂ᵢ ⊗ xᵢ)` of full column rank, is equivalent to (5.1.15) (given `E(xᵢxᵢ')` nonsingular). -/
theorem gm_ident_iff {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → EuclideanSpace ℝ k}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (hxx : (sigmaXX P (ecX xO X)).det ≠ 0)
    (A : ι → Matrix k p ℝ) {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0)
    (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (hcard : Fintype.card κ + 1 = Fintype.card ι) :
    Assumption44' (kk := fun _ => k) P (fun _ => ecX xO X)
      (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X) ↔ FEIdent P xO X A := by
  rw [Assumption44', haus_Sxz_eq hx, Matrix.rank_mul_eq_right_of_det_ne_zero _ _
    (idn_kron_one_det hxx), ecH, gm_rank_fromCols_empty, gm_Ast, gm_rank_eq hC h1 hcard,
    ← idn_Aq_eq, exercise_5_6_b hx A hxx]
  simp

omit [DecidableEq ι] in
/-- `(C' ⊗ I_K)ᵀ` acts injectively when `C` has full column rank. -/
theorem gm_vecMul_injective {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0) :
    Function.Injective (exKron Cᵀ (1 : Matrix k k ℝ)).vecMul := by
  intro v w hvw
  simp only at hvw
  have h0 : (v - w) ᵥ* exKron Cᵀ (1 : Matrix k k ℝ) = 0 := by
    rw [Matrix.sub_vecMul, hvw, sub_self]
  have hl : ∀ l, (fun j => (v - w) ⟨j, l⟩) = 0 := fun l => by
    have hCw : C *ᵥ (fun j => (v - w) ⟨j, l⟩) = 0 := by
      ext m
      have := congrFun h0 ⟨m, l⟩
      simpa [Matrix.vecMul, dotProduct, exKron, Fintype.sum_sigma, Matrix.one_apply,
        Matrix.mulVec, mul_comm] using this
    refine Matrix.eq_zero_of_mulVec_eq_zero hC ?_
    rw [← Matrix.mulVec_mulVec, hCw, Matrix.mulVec_zero]
  funext r
  have := congrFun (hl r.2) r.1
  exact sub_eq_zero.1 this

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, **Analytical Exercise 2(c)** (p. 353): if `{yᵢ, Zᵢ}` satisfies the assumptions of
the error-components model (5.1.1″), (5.1.2), (5.1.8), (5.1.4)–(5.1.6), and (5.1.15) holds,
then `{ŷᵢ, F̂ᵢ}` satisfies the assumptions of the random-effects model for the `M − 1` equation
system (9): it is i.i.d., `E(η̂ᵢ ⊗ xᵢ) = 0`, `E(F̂ᵢ ⊗ xᵢ)` has full column rank,
`E(η̂ᵢη̂ᵢ' | xᵢ) = C'ΣC` and `E(ĝᵢĝᵢ')` is nonsingular. -/
theorem exercise_5_2_c [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) (hfe : FEIdent P xO X A)
    {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0) (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0)
    (hcard : Fintype.card κ + 1 = Fintype.card ι) :
    ECModel P X (gmY C yO) xO (fun _ => 0) (gmA C A) (0 : Matrix k Empty ℝ) β 0
      (Cᵀ * σ * C) := by
  have hxx : (sigmaXX P (ecX xO X)).det ≠ 0 :=
    ((eq_5_1_6' h.iid.measurable h.meas_x h.g_sq h.homo).1 h.S_nonsing).2
  have hη : ∀ m, MemLp (fun ω => ecEta yO xO αO A B β γ (X 0 ω) m) 2 P :=
    prop_memLp_eta h.α_sq h.eps_sq
  have hxc : ∀ l, MemLp (fun ω => xO (X 0 ω) l) 2 P := lln_memLp_two_coord h.x_sq
  -- the products `ε̂ᵢⱼε̂ᵢₕ` as combinations of the `εᵢₘεᵢₘ'`
  have hprod : ∀ (j h' : κ) (t : ℕ),
      (fun ω => olsErr (ecY (gmY C yO) X j) (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X j)
        (ecDelta β 0) t ω * olsErr (ecY (gmY C yO) X h')
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X h') (ecDelta β 0) t ω) =
      ∑ m, ∑ m', (C m j * C m' h') • fun ω =>
        olsErr (ecY yO X m) (ecZ A B xO X m) (ecDelta β γ) t ω *
          olsErr (ecY yO X m') (ecZ A B xO X m') (ecDelta β γ) t ω := by
    intro j h' t
    funext ω
    simp only [ec_olsErr, gm_eps h1 yO xO A B β γ, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring
  refine ⟨h.iid, feasy_measurable_mulVec measurable_const h.meas_y, h.meas_x,
    measurable_const, h.x_sq, memLp_const 0, fun j => ?_, fun j => by simp, fun j l => ?_,
    (gm_ident_iff h.x_sq hxx A hC h1 hcard).2 hfe, fun j h' t => ?_, ?_, ?_⟩
  · -- `E(ε̂ᵢⱼ²) < ∞`
    simp only [gm_eps h1 yO xO A B β γ]
    exact memLp_finsetSum _ fun m _ => (h.eps_sq m).const_mul _
  · -- `E(xᵢₗη̂ᵢⱼ) = 0`
    have hg := fun o => (gm_eta h1 yO xO αO A B β γ o j).1
    simp only [hg, Finset.mul_sum]
    have hi : ∀ m, Integrable (fun ω => xO (X 0 ω) l * (C m j *
        ecEta yO xO αO A B β γ (X 0 ω) m)) P := fun m => by
      simp only [mul_left_comm (xO _ l)]
      exact ((hxc l).integrable_mul (hη m)).const_mul _
    rw [integral_finsetSum _ fun m _ => hi m]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [mul_left_comm (xO _ l)]
    rw [integral_const_mul, h.orth_η m l, mul_zero]
  · -- conditional homoskedasticity with `C'ΣC`
    obtain hH := fun m m' => h.homo m m' t
    refine ⟨?_, ?_⟩
    · rw [hprod]
      exact integrable_finsetSum' _ fun m _ => integrable_finsetSum' _ fun m' _ =>
        (hH m m').1.smul _
    · rw [hprod]
      set e : ι → ι → Ω → ℝ := fun m m' ω =>
        olsErr (ecY yO X m) (ecZ A B xO X m) (ecDelta β γ) t ω *
          olsErr (ecY yO X m') (ecZ A B xO X m') (ecDelta β γ) t ω with he
      set 𝓜 := MeasurableSpace.comap (fun ω => (ecX xO X t ω, ecX xO X t ω))
        (inferInstance : MeasurableSpace (EuclideanSpace ℝ k × EuclideanSpace ℝ k)) with h𝓜
      change P[∑ m, ∑ m', (C m j * C m' h') • e m m' | 𝓜] =ᵐ[P]
        fun _ => (Cᵀ * σ * C) j h'
      have hi : ∀ m m', Integrable (e m m') P := fun m m' => (hH m m').1
      have hc : ∀ m m', P[e m m' | 𝓜] =ᵐ[P] fun _ => σ m m' := fun m m' => (hH m m').2
      have A1 := condExp_finsetSum (μ := P) (s := Finset.univ)
        (f := fun m => ∑ m', (C m j * C m' h') • e m m')
        (fun m _ => integrable_finsetSum' _ fun m' _ => (hi m m').smul _) 𝓜
      have A2 := fun m => condExp_finsetSum (μ := P) (s := Finset.univ)
        (f := fun m' => (C m j * C m' h') • e m m') (fun m' _ => (hi m m').smul _) 𝓜
      have A3 := fun m m' => condExp_smul (μ := P) (C m j * C m' h') (e m m') 𝓜
      filter_upwards [A1, ae_all_iff.2 A2, ae_all_iff.2 fun m => ae_all_iff.2 (A3 m),
        ae_all_iff.2 fun m => ae_all_iff.2 (hc m)] with ω e1 e2 e3 e4
      rw [e1, Finset.sum_apply]
      simp only [e2, Finset.sum_apply, e3, Pi.smul_apply, e4, smul_eq_mul]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring
  · -- `E(ĝᵢĝᵢ') < ∞`
    refine MemLp.of_eval_piLp fun r => ?_
    simp only [ec_meG_apply, gm_eps h1 yO xO A B β γ, Finset.sum_mul, mul_assoc]
    refine memLp_finsetSum _ fun m _ => ?_
    have := (lln_memLp_two_coord h.g_sq ⟨m, r.2⟩).const_mul (C m r.1)
    simpa only [ec_meG_apply] using this
  · -- `E(ĝᵢĝᵢ') = (C' ⊗ I)E(gᵢgᵢ')(C ⊗ I)` is positive definite
    have hg : ∀ ω, meG (kk := fun _ => k) (ll := fun _ => p ⊕ Empty) (ecY (gmY C yO) X)
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X) (fun _ => ecX xO X)
        (fun _ => ecDelta β 0) 0 ω = mulVecE (exKron Cᵀ (1 : Matrix k k ℝ))
        (meG (kk := fun _ => k) (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X)
          (fun _ => ecX xO X) (fun _ => ecDelta β γ) 0 ω) := fun ω => by
      ext r
      simp only [ec_meG_apply, gm_eps h1 yO xO A B β γ, mulVecE, WithLp.ofLp_toLp,
        Matrix.mulVec, dotProduct, exKron, Matrix.of_apply, Fintype.sum_sigma,
        Matrix.transpose_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hS := me_smat_posDef (review_5_1_1 h).2.2.1
    have hpd := hS.mul_mul_conjTranspose_same (gm_vecMul_injective (k := k) hC)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpd
    unfold meSmat at hpd
    rw [← idn_integral_quad h.g_sq] at hpd
    have e : meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ Empty) P (ecY (gmY C yO) X)
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X) (fun _ => ecX xO X)
        (fun _ => ecDelta β 0) = Matrix.of fun a b => ∫ ω,
          mulVecE (exKron Cᵀ (1 : Matrix k k ℝ)) (meG (kk := fun _ => k)
            (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X) (fun _ => ecX xO X)
            (fun _ => ecDelta β γ) 0 ω) a *
          mulVecE (exKron Cᵀ (1 : Matrix k k ℝ)) (meG (kk := fun _ => k)
            (ll := fun _ => p ⊕ q) (ecY yO X) (ecZ A B xO X) (fun _ => ecX xO X)
            (fun _ => ecDelta β γ) 0 ω) b ∂P := by
      ext a b
      simp only [meSmat, Matrix.of_apply]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp only [hg])
    rw [e]
    exact hpd.det_pos.ne'

omit [DecidableEq p] [DecidableEq q] in
/-- Hayashi, Ex. 2(c), p. 353: `E(ĝᵢĝᵢ') = E(η̂ᵢη̂ᵢ') ⊗ E(xᵢxᵢ')` with `E(η̂ᵢη̂ᵢ') = C'ΣC`, so its
nonsingularity is that of `E(xᵢxᵢ')` (and of `C'ΣC`). -/
theorem exercise_5_2_c_S [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) (hfe : FEIdent P xO X A)
    {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0) (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0)
    (hcard : Fintype.card κ + 1 = Fintype.card ι) :
    meSmat (kk := fun _ => k) (ll := fun _ => p ⊕ Empty) P (ecY (gmY C yO) X)
      (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X) (fun _ => ecX xO X)
      (fun _ => ecDelta β 0) = kronS (Cᵀ * σ * C) (sigmaXX P (ecX xO X)) := by
  have h' := exercise_5_2_c h hfe hC h1 hcard
  exact eq_4_5_9 (fun t => h'.meas_x.comp (h'.iid.measurable t)) h'.g_sq h'.homo

/-! ### Block identities -/

omit mΩ [Fintype ι] [DecidableEq ι] [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q]
  [DecidableEq q] [MeasurableSpace O] in
/-- The `β`-coordinates of `ẑᵢⱼ = Dⱼ'xᵢ` are the `j`-th row of `Fᵢ`. -/
theorem gm_z_inl (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (xO : O → EuclideanSpace ℝ k)
    (X : ℕ → Ω → O) (m : ι) (t : ℕ) (ω : Ω) (a : p) :
    ecZ A B xO X m t ω (Sum.inl a) = ecF A (xO (X t ω)) m a := by
  simp [ecZ, surZ, ecX, mulVecE, ecD, ecF, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Reordering a triple sum. -/
theorem gm_sum3 {α β γ : Type*} [Fintype β] [Fintype γ] (s : Finset α) (f : α → β → γ → ℝ) :
    ∑ t ∈ s, ∑ h, ∑ j, f t h j = ∑ j, ∑ h, ∑ t ∈ s, f t h j :=
  calc ∑ t ∈ s, ∑ h, ∑ j, f t h j = ∑ h, ∑ t ∈ s, ∑ j, f t h j := Finset.sum_comm
    _ = ∑ h, ∑ j, ∑ t ∈ s, f t h j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ h, ∑ t ∈ s, f t h j := Finset.sum_comm

omit mΩ [DecidableEq κ] [Fintype p] [DecidableEq p] in
/-- Hayashi, (4.6.8) for the transformed system: `ΣⱼΣₕ wʲʰ(1/n)Σᵢẑᵢⱼẑᵢₕ'` restricted to the `β`
block is `(1/n)ΣᵢF̂ᵢ'WF̂ᵢ`. -/
theorem gm_block_SFF {l : Type*} {z : κ → ℕ → Ω → EuclideanSpace ℝ l} (e : p → l)
    (G : ℕ → Matrix κ p ℝ) (ω : Ω) (hz : ∀ j t a, z j t ω (e a) = G t j a)
    (W : Matrix κ κ ℝ) (n : ℕ) :
    (∑ j, ∑ h, W j h • sxz (z j) (z h) n ω).submatrix e e =
      (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, (G t)ᵀ * W * G t := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    gset_sxz_apply, hz, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [gm_sum3]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ =>
    Finset.sum_congr rfl fun t _ => by ring

omit mΩ [DecidableEq κ] [Fintype p] [DecidableEq p] in
/-- Hayashi, (4.6.8) for the transformed system: `ΣⱼΣₕ wʲʰ(1/n)Σᵢẑᵢⱼŷᵢₕ` restricted to the `β`
block is `(1/n)ΣᵢF̂ᵢ'Wŷᵢ`. -/
theorem gm_block_SFy {l : Type*} [Fintype l] {z : κ → ℕ → Ω → EuclideanSpace ℝ l}
    {yh : κ → ℕ → Ω → ℝ} (e : p → l) (G : ℕ → Matrix κ p ℝ) (yv : ℕ → κ → ℝ) (ω : Ω)
    (hz : ∀ j t a, z j t ω (e a) = G t j a) (hy : ∀ h t, yh h t ω = yv t h)
    (W : Matrix κ κ ℝ) (n : ℕ) (a : p) :
    (∑ j, ∑ h, W j h • (sxy (yh h) (z j) n ω).ofLp) (e a) =
      ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, (G t)ᵀ *ᵥ (W *ᵥ yv t)) a := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sxy, sampleMean, WithLp.ofLp_smul,
    WithLp.ofLp_sum, hz, hy, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum]
  rw [gm_sum3]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ =>
    Finset.sum_congr rfl fun t _ => by ring

/-- With no `γ`, the `β` block of `M⁻¹v` is `(M_ββ)⁻¹v_β`. -/
theorem gm_inl_inv (M : Matrix (p ⊕ Empty) (p ⊕ Empty) ℝ) (v : p ⊕ Empty → ℝ) (a : p) :
    mulVecE M⁻¹ (WithLp.toLp 2 v) (Sum.inl a) =
      ((M.submatrix Sum.inl Sum.inl)⁻¹ *ᵥ fun b => v (Sum.inl b)) a := by
  have e : M.submatrix Sum.inl Sum.inl = M.submatrix (Equiv.sumEmpty p Empty).symm
      (Equiv.sumEmpty p Empty).symm := rfl
  rw [e, Matrix.inv_submatrix_equiv]
  simp [mulVecE, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- `(c⁻¹M)⁻¹(c⁻¹v) = M⁻¹v` for `c ≠ 0`. -/
theorem gm_inv_smul_mulVec {c : ℝ} (hc : c ≠ 0) (M : Matrix p p ℝ) (v : p → ℝ) :
    (c⁻¹ • M)⁻¹ *ᵥ (c⁻¹ • v) = M⁻¹ *ᵥ v := by
  by_cases hM : IsUnit M.det
  · have e : (c⁻¹ • M)⁻¹ = c • M⁻¹ := by
      have := Matrix.inv_smul' (A := M) (k := Units.mk0 c⁻¹ (inv_ne_zero hc)) hM
      simpa [Units.smul_def] using this
    rw [e, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · have h2 : ¬IsUnit (c⁻¹ • M).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff, not_and_or]
      exact Or.inr hM
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.nonsing_inv_apply_not_isUnit _ h2]
    simp

omit [MeasurableSpace O] in
omit mΩ in
/-- The random-effects estimator of the transformed system with `Σ̂ = c·C'C` (`c ≠ 0`) is the
fixed-effects estimator (on samples with `S_xx` nonsingular). -/
theorem gm_re_fe {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0)
    (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (hcard : Fintype.card κ + 1 = Fintype.card ι)
    (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ) (X : ℕ → Ω → O)
    {c : ℝ} (hc : c ≠ 0) (n : ℕ) (ω : Ω) (hxx : (sxx (ecX xO X) n ω).det ≠ 0) (a : p) :
    reEst (ecY (gmY C yO) X) (ecD (gmA C A) (0 : Matrix k Empty ℝ)) (ecX xO X)
      (fun _ _ => c • (Cᵀ * C)) n ω (Sum.inl a) = ecFE yO xO A X n ω a := by
  have hS : (c • (Cᵀ * C)).det ≠ 0 := by
    rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hc) hC
  have hW : (c • (Cᵀ * C))⁻¹ = c⁻¹ • (Cᵀ * C)⁻¹ := by
    have := Matrix.inv_smul' (A := Cᵀ * C) (k := Units.mk0 c hc) (isUnit_iff_ne_zero.2 hC)
    simpa [Units.smul_def] using this
  have hP : C * (Cᵀ * C)⁻¹ * Cᵀ = withinQ ι := exercise_5_2_11 C hC h1 hcard
  have hG : ∀ (F : Matrix ι p ℝ), (Cᵀ * F)ᵀ * (c⁻¹ • (Cᵀ * C)⁻¹) * (Cᵀ * F) =
      c⁻¹ • ((withinQ ι * F)ᵀ * (withinQ ι * F)) := fun F => by
    rw [(fe_Q_gram F 0).1, ← hP]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
  have hv : ∀ (F : Matrix ι p ℝ) (y : ι → ℝ), (Cᵀ * F)ᵀ *ᵥ ((c⁻¹ • (Cᵀ * C)⁻¹) *ᵥ (Cᵀ *ᵥ y)) =
      c⁻¹ • ((withinQ ι * F)ᵀ *ᵥ (withinQ ι *ᵥ y)) := fun F y => by
    rw [(fe_Q_gram F y).2, ← hP]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.smul_mul]
  rw [reEst_eq _ _ _ _ n ω hS hxx, gm_inl_inv]
  have hz : ∀ j t b, surZ (ll := fun _ => p ⊕ Empty) (ecD (gmA C A) (0 : Matrix k Empty ℝ))
      (ecX xO X) j t ω (Sum.inl b) = (Cᵀ * ecF A (xO (X t ω))) j b := fun j t b => by
    rw [← gm_F]; exact gm_z_inl (gmA C A) 0 xO X j t ω b
  have hM := gm_block_SFF Sum.inl (fun t => Cᵀ * ecF A (xO (X t ω))) ω hz
    ((c • (Cᵀ * C))⁻¹) n
  have hy : ∀ h t, ecY (gmY C yO) X h t ω = (Cᵀ *ᵥ yO (X t ω)) h := fun h t => rfl
  have hM' : (∑ m, ∑ h, (c • (Cᵀ * C))⁻¹ m h • sxz (surZ (ll := fun _ => p ⊕ Empty)
      (ecD (gmA C A) 0) (ecX xO X) m) (surZ (ll := fun _ => p ⊕ Empty) (ecD (gmA C A) 0)
      (ecX xO X) h) n ω).submatrix Sum.inl Sum.inl =
      c⁻¹ • feSFF (fun i ω => ecFt A (xO (X i ω))) n ω := by
    rw [hM, hW]
    simp only [hG, feSFF, sampleMeanMat, ecFt, Finset.smul_sum, smul_comm c⁻¹]
  have hv' : (fun b => (∑ m, ∑ h, (c • (Cᵀ * C))⁻¹ m h • (sxy (ecY (gmY C yO) X h)
      (surZ (ll := fun _ => p ⊕ Empty) (ecD (gmA C A) 0) (ecX xO X) m) n ω).ofLp)
      (Sum.inl b)) = c⁻¹ • (feSFy (fun i ω => ecFt A (xO (X i ω)))
        (fun i ω => withinQ ι *ᵥ yO (X i ω)) n ω).ofLp := by
    funext b
    rw [gm_block_SFy Sum.inl (fun t => Cᵀ * ecF A (xO (X t ω)))
      (fun t => Cᵀ *ᵥ yO (X t ω)) ω hz hy, hW]
    simp only [hv, feSFy, sampleMean, feFv, ecFt, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, WithLp.ofLp_smul, WithLp.ofLp_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hM', hv', gm_inv_smul_mulVec hc]
  rfl

omit [MeasurableSpace O] in
omit mΩ in
/-- Hayashi, **Analytical Exercise 2(d)** (p. 353): the fixed-effects estimator (5.2.4) is the
GMM estimator (7) for the transformed system with `S_xz = (1/n)ΣF̂ᵢ ⊗ xᵢ`, `s_xy = (1/n)Σŷᵢ ⊗ xᵢ`
and `Ŵ = (C'C)⁻¹ ⊗ S_xx⁻¹` (10) — the random-effects form (4.6.8) with `Σ̂ = C'C`, in which
`xᵢ` disappears. -/
theorem exercise_5_2_d {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0)
    (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (hcard : Fintype.card κ + 1 = Fintype.card ι)
    (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ) (X : ℕ → Ω → O)
    (n : ℕ) (ω : Ω) (hxx : (sxx (ecX xO X) n ω).det ≠ 0) (a : p) :
    reEst (ecY (gmY C yO) X) (ecD (gmA C A) (0 : Matrix k Empty ℝ)) (ecX xO X)
      (fun _ _ => Cᵀ * C) n ω (Sum.inl a) = ecFE yO xO A X n ω a := by
  have := gm_re_fe hC h1 hcard yO xO A X one_ne_zero n ω hxx a
  simpa only [one_smul] using this

omit [MeasurableSpace O] in
omit mΩ in
/-- Hayashi, **Analytical Exercise 2(h)** (p. 354): with `Ψ̂ = σ̂²C'C` (16) (`σ̂² ≠ 0`), the
efficient GMM estimator (12) is numerically the fixed-effects estimator. -/
theorem exercise_5_2_h {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0)
    (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (hcard : Fintype.card κ + 1 = Fintype.card ι)
    (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ) (X : ℕ → Ω → O)
    (s2 : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (hs : s2 n ω ≠ 0) (hxx : (sxx (ecX xO X) n ω).det ≠ 0)
    (a : p) :
    reEst (ecY (gmY C yO) X) (ecD (gmA C A) (0 : Matrix k Empty ℝ)) (ecX xO X)
      (fun n ω => s2 n ω • (Cᵀ * C)) n ω (Sum.inl a) = ecFE yO xO A X n ω a :=
  gm_re_fe hC h1 hcard yO xO A X hs n ω hxx a

omit [Fintype κ] [DecidableEq κ] in
/-- Hayashi, Ex. 2(h), (15)–(16) (p. 354): if `E(ηᵢηᵢ') = σ²I_M` then
`Ψ = E(η̂ᵢη̂ᵢ') = C'E(ηᵢηᵢ')C = σ²C'C`, and `σ̂² →p σ²` gives `Ψ̂ = σ̂²C'C →p Ψ`. -/
theorem exercise_5_2_h_psi {P : Measure Ω} (C : Matrix ι κ ℝ) {s2 : ℕ → Ω → ℝ} {σ2 : ℝ}
    (hs : TendstoInMeasure P s2 atTop (fun _ => σ2)) :
    Cᵀ * (σ2 • (1 : Matrix ι ι ℝ)) * C = σ2 • (Cᵀ * C) ∧
      PlimMat P (fun n ω => s2 n ω • (Cᵀ * C)) (σ2 • (Cᵀ * C)) := by
  refine ⟨by simp [Matrix.mul_smul, Matrix.smul_mul], fun a b => ?_⟩
  have := cmt_plim_mul hs (modes_tendstoInMeasure_of_tendsto_const (P := P)
    (tendsto_const_nhds (x := (Cᵀ * C) a b)))
  simpa only [Matrix.smul_apply, smul_eq_mul] using this

/-! ### Analytical Exercise 2(e)–(g): efficient GMM on the transformed system -/

omit [DecidableEq ι] [MeasurableSpace O] in
omit mΩ in
/-- Hayashi, **Analytical Exercise 2(e)**, (12) (p. 354): the efficient GMM estimator of the
transformed system is `β̂ = ((1/n)ΣF̂ᵢ'Ψ̂⁻¹F̂ᵢ)⁻¹(1/n)ΣF̂ᵢ'Ψ̂⁻¹ŷᵢ` (on samples with `Ψ̂`, `S_xx`
nonsingular). -/
theorem exercise_5_2_e_formula {C : Matrix ι κ ℝ} (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k)
    (A : ι → Matrix k p ℝ) (X : ℕ → Ω → O) (Sh : ℕ → Ω → Matrix κ κ ℝ) (n : ℕ) (ω : Ω)
    (hS : (Sh n ω).det ≠ 0) (hxx : (sxx (ecX xO X) n ω).det ≠ 0) (a : p) :
    reEst (ecY (gmY C yO) X) (ecD (gmA C A) (0 : Matrix k Empty ℝ)) (ecX xO X) Sh n ω
      (Sum.inl a) = (((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, (Cᵀ * ecF A (xO (X t ω)))ᵀ *
        (Sh n ω)⁻¹ * (Cᵀ * ecF A (xO (X t ω))))⁻¹ *ᵥ ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n,
          (Cᵀ * ecF A (xO (X t ω)))ᵀ *ᵥ ((Sh n ω)⁻¹ *ᵥ (Cᵀ *ᵥ yO (X t ω))))) a := by
  have hz : ∀ j t b, surZ (ll := fun _ => p ⊕ Empty) (ecD (gmA C A) (0 : Matrix k Empty ℝ))
      (ecX xO X) j t ω (Sum.inl b) = (Cᵀ * ecF A (xO (X t ω))) j b := fun j t b => by
    rw [← gm_F]; exact gm_z_inl (gmA C A) 0 xO X j t ω b
  rw [reEst_eq _ _ _ _ n ω hS hxx, gm_inl_inv,
    gm_block_SFF Sum.inl (fun t => Cᵀ * ecF A (xO (X t ω))) ω hz]
  congr 2
  funext b
  exact gm_block_SFy Sum.inl (fun t => Cᵀ * ecF A (xO (X t ω))) (fun t => Cᵀ *ᵥ yO (X t ω)) ω
    hz (fun _ _ => rfl) _ n b

omit [DecidableEq q] in
/-- Hayashi, **Analytical Exercise 2(e)** (p. 354): applying Proposition 4.7 to the `M − 1`
equations (9), the efficient GMM (random-effects) estimator with `Ψ̂ →p Ψ = C'ΣC` is consistent
and asymptotically normal, and efficient among GMM estimators for (9). -/
theorem exercise_5_2_e [Nonempty ι] [Nonempty κ] [Nonempty k] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k}
    {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p}
    {γ : EuclideanSpace ℝ q} {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ)
    (hfe : FEIdent P xO X A) {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0)
    (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (hcard : Fintype.card κ + 1 = Fintype.card ι)
    {Sh : ℕ → Ω → Matrix κ κ ℝ} (hSh : PlimMat P Sh (Cᵀ * σ * C))
    (hShm : ∀ n, Measurable (Sh n)) :
    TendstoInMeasure P (reEst (ecY (gmY C yO) X) (ecD (gmA C A) (0 : Matrix k Empty ℝ))
      (ecX xO X) Sh) atTop (fun _ => ecDelta β 0) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (reEst (ecY (gmY C yO) X)
      (ecD (gmA C A) (0 : Matrix k Empty ℝ)) (ecX xO X) Sh n ω - ecDelta β 0)) atTop id
      (fun _ => P) (multivariateGaussian 0 (∑ j, ∑ h', (Cᵀ * σ * C)⁻¹ j h' •
        sigmaXZ P (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X j)
          (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X h'))⁻¹) ∧
    (∀ W : Matrix (Σ _ : κ, k) (Σ _ : κ, k) ℝ, W.transpose = W →
      ((ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X)
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X)).transpose * W *
        ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X)
          (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X)).det ≠ 0 →
      (sandwich (ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X)
          (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X)) W
          (kronS (Cᵀ * σ * C) (sigmaXX P (ecX xO X))) - (∑ j, ∑ h', (Cᵀ * σ * C)⁻¹ j h' •
        sigmaXZ P (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X j)
          (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X h'))⁻¹).PosSemidef) :=
  ec_prop_4_7 (exercise_5_2_c h hfe hC h1 hcard) hSh hShm

omit [DecidableEq κ] [Fintype p] [DecidableEq p] in
/-- `(G'WG)ₐᵦ = ΣⱼΣₕ gⱼₐwⱼₕgₕᵦ`. -/
theorem gm_quad_apply (G : Matrix κ p ℝ) (W : Matrix κ κ ℝ) (a b : p) :
    (Gᵀ * W * G) a b = ∑ j, ∑ h, G j a * W j h * G h b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

omit [DecidableEq ι] [DecidableEq k] [MeasurableSpace O] in
/-- Hayashi, **Analytical Exercise 2(e)**, (13) (p. 354): the `β` block of
`ΣⱼΣₕψʲʰE(ẑᵢⱼẑᵢₕ')` is `E(F̂ᵢ'Ψ⁻¹F̂ᵢ)`, so `Avar(β̂) = [E(F̂ᵢ'Ψ⁻¹F̂ᵢ)]⁻¹`. -/
theorem exercise_5_2_e_avar {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → EuclideanSpace ℝ k}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) (C : Matrix ι κ ℝ)
    (Ψ : Matrix κ κ ℝ) :
    (∑ j, ∑ h', Ψ⁻¹ j h' • sigmaXZ P (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X j)
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X h')).submatrix Sum.inl Sum.inl =
      (Matrix.of fun a b => ∫ ω, ((Cᵀ * ecF A (xO (X 0 ω)))ᵀ * Ψ⁻¹ *
        (Cᵀ * ecF A (xO (X 0 ω)))) a b ∂P) ∧
    ((∑ j, ∑ h', Ψ⁻¹ j h' • sigmaXZ P (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X j)
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X h'))⁻¹).submatrix Sum.inl Sum.inl =
      (Matrix.of fun a b => ∫ ω, ((Cᵀ * ecF A (xO (X 0 ω)))ᵀ * Ψ⁻¹ *
        (Cᵀ * ecF A (xO (X 0 ω)))) a b ∂P)⁻¹ := by
  have hG : ∀ j a, MemLp (fun ω => (Cᵀ * ecF A (xO (X 0 ω))) j a) 2 P := fun j a => by
    simp only [Matrix.mul_apply]
    exact memLp_finsetSum _ fun m _ => (prop_memLp_F hx A m a).const_mul _
  have e1 : (∑ j, ∑ h', Ψ⁻¹ j h' • sigmaXZ P (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X j)
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X h')).submatrix Sum.inl Sum.inl =
      Matrix.of fun a b => ∫ ω, ((Cᵀ * ecF A (xO (X 0 ω)))ᵀ * Ψ⁻¹ *
        (Cᵀ * ecF A (xO (X 0 ω)))) a b ∂P := by
    ext a b
    have hi : ∀ j h', Integrable (fun ω => (Cᵀ * ecF A (xO (X 0 ω))) j a * Ψ⁻¹ j h' *
        (Cᵀ * ecF A (xO (X 0 ω))) h' b) P := fun j h' => by
      simp only [mul_comm _ (Ψ⁻¹ j h'), mul_assoc]
      exact ((hG j a).integrable_mul (hG h' b)).const_mul _
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      sigmaXZ, Matrix.of_apply, gm_z_inl, gm_F, gm_quad_apply]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun h' _ => hi j h']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun h' _ => hi j h']
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  refine ⟨e1, ?_⟩
  rw [← e1]
  have e : ∀ (M : Matrix (p ⊕ Empty) (p ⊕ Empty) ℝ), M.submatrix Sum.inl Sum.inl =
      M.submatrix (Equiv.sumEmpty p Empty).symm (Equiv.sumEmpty p Empty).symm := fun _ => rfl
  rw [e, e, Matrix.inv_submatrix_equiv]

omit [DecidableEq q] in
omit [DecidableEq p] in
/-- Hayashi, **Analytical Exercise 5(c)** (p. 357): `E(F̂ᵢ'Ψ⁻¹F̂ᵢ)` in (13) is positive definite
(hence nonsingular), because `E(F̂ᵢ ⊗ xᵢ)` has full column rank (Ex. 2(c)). -/
theorem exercise_5_5_c [Nonempty ι] [Nonempty κ] [Nonempty k] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k}
    {αO : O → ℝ} {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p}
    {γ : EuclideanSpace ℝ q} {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ)
    (hfe : FEIdent P xO X A) {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0)
    (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (hcard : Fintype.card κ + 1 = Fintype.card ι) :
    (Matrix.of fun a b => ∫ ω, ((Cᵀ * ecF A (xO (X 0 ω)))ᵀ * (Cᵀ * σ * C)⁻¹ *
      (Cᵀ * ecF A (xO (X 0 ω)))) a b ∂P).PosDef := by
  classical
  have h' := exercise_5_2_c h hfe hC h1 hcard
  obtain ⟨hm1, h4, h5, h7⟩ := review_5_1_1 h'
  have hS := me_smat_posDef h5
  rw [exercise_5_2_c_S h hfe hC h1 hcard] at hS
  have hdet := (eq_5_1_6' h'.iid.measurable h'.meas_x h'.g_sq h'.homo).1 h'.S_nonsing
  have hxx : ∀ a b, Integrable (fun ω => ecX xO X 0 ω a * ecX xO X 0 ω b) P := fun a b =>
    (lln_memLp_two_coord h.x_sq a).integrable_mul (lln_memLp_two_coord h.x_sq b)
  have e9 := eq_4_6_9 (D := ecD (gmA C A) (0 : Matrix k Empty ℝ)) hxx hdet.2 hdet.1
  have hinj := (loewner_rank_eq_card_iff_injective _).1 h4
  have hpd := hS.inv.conjTranspose_mul_mul_same hinj
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpd
  have e9' : (ccSigmaXZ (kk := fun _ => k) P (fun _ => ecX xO X)
      (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X)).transpose *
      (kronS (Cᵀ * σ * C) (sigmaXX P (ecX xO X)))⁻¹ * ccSigmaXZ (kk := fun _ => k) P
        (fun _ => ecX xO X) (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X) =
      ∑ j, ∑ h', (Cᵀ * σ * C)⁻¹ j h' • sigmaXZ P (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X j)
        (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X h') := e9
  rw [e9'] at hpd
  rw [← (exercise_5_2_e_avar h.x_sq A C (Cᵀ * σ * C)).1]
  exact hpd.submatrix Sum.inl_injective

/-- Hayashi, (14) (p. 354): `Ψ̂ = (1/n)Σᵢ(ŷᵢ − F̂ᵢβ̂_FE)(ŷᵢ − F̂ᵢβ̂_FE)'`. -/
noncomputable def gmPsiHat (C : Matrix ι κ ℝ) (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k)
    (A : ι → Matrix k p ℝ) (X : ℕ → Ω → O) (n : ℕ) (ω : Ω) : Matrix κ κ ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
    vecMulVec (Cᵀ *ᵥ yO (X i ω) - (Cᵀ * ecF A (xO (X i ω))) *ᵥ (ecFE yO xO A X n ω).ofLp)
      (Cᵀ *ᵥ yO (X i ω) - (Cᵀ * ecF A (xO (X i ω))) *ᵥ (ecFE yO xO A X n ω).ofLp)

omit mΩ [Fintype κ] [DecidableEq κ] [DecidableEq k] [MeasurableSpace O] in
/-- `Ψ̂ = C'V̂C` with `V̂` the fixed-effects residual matrix (5.2.9). -/
theorem gm_PsiHat_eq {C : Matrix ι κ ℝ} (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) (yO : O → ι → ℝ)
    (xO : O → EuclideanSpace ℝ k) (A : ι → Matrix k p ℝ) (X : ℕ → Ω → O) (n : ℕ) (ω : Ω) :
    gmPsiHat C yO xO A X n ω = Cᵀ * feVhat (fun i ω => ecFt A (xO (X i ω)))
      (fun i ω => withinQ ι *ᵥ yO (X i ω)) n ω * C := by
  have hr : ∀ i, Cᵀ *ᵥ yO (X i ω) - (Cᵀ * ecF A (xO (X i ω))) *ᵥ (ecFE yO xO A X n ω).ofLp =
      Cᵀ *ᵥ feResid (fun i ω => ecFt A (xO (X i ω))) (fun i ω => withinQ ι *ᵥ yO (X i ω))
        n i ω := fun i => by
    rw [feResid, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ecFt,
      ← Matrix.mul_assoc, gm_CtQ h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have hvv : ∀ v : ι → ℝ, vecMulVec (Cᵀ *ᵥ v) (Cᵀ *ᵥ v) = Cᵀ * vecMulVec v v * C := fun v => by
    ext j h'
    simp only [vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring
  simp only [gmPsiHat, hr, hvv, feVhat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul]

omit [DecidableEq q] in
omit [DecidableEq κ] in
omit [Fintype κ] in
/-- Hayashi, **Analytical Exercise 2(f)** (p. 354): `Ψ̂` of (14) is consistent for
`Ψ = E(η̂ᵢη̂ᵢ') = C'ΣC`. -/
theorem exercise_5_2_f [Nonempty ι] [Nonempty k] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) (hfe : FEIdent P xO X A)
    {C : Matrix ι κ ℝ} [Finite κ] (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0) :
    PlimMat P (gmPsiHat C yO xO A X) (Cᵀ * σ * C) := by
  have := Fintype.ofFinite κ
  have hfm := prop_feModel_of_ecModel h hfe
  obtain ⟨hFF, hFe, hee⟩ := prop_integrable hfm
  have hV := feasy_plim_Vhat hfm.iid (prop_measurable_Ft hfm.meas_x A)
    (prop_measurable_Et hfm.meas_y hfm.meas_x hfm.meas_α A B β γ) hFF hFe hee (eq_5_2_10 hfm)
    (prop_feA_det hfm) β
  have hyt : (fun i ω => ecFt A (xO (X i ω)) *ᵥ β.ofLp + ecEt yO xO αO A B β γ (X i ω)) =
      fun i ω => withinQ ι *ᵥ yO (X i ω) := by
    funext i ω; exact (prop_Qy yO xO αO A B β γ (X i ω)).symm
  rw [hyt, (eq_5_2_11 hfm h.homo).1] at hV
  have hc := cmt_plimMat_comp hV (g := fun V => Cᵀ * V * C)
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).continuousAt
  have hQC : withinQ ι * C = C := by
    have := congrArg Matrix.transpose (gm_CtQ h1)
    rwa [Matrix.transpose_mul, within_Q_transpose, Matrix.transpose_transpose] at this
  have e : Cᵀ * (withinQ ι * σ * withinQ ι) * C = Cᵀ * σ * C := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hQC, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      gm_CtQ h1, Matrix.mul_assoc]
  rw [e] at hc
  refine fun j h' => (hc j h').congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (Eventually.of_forall fun _ => rfl)
  simp only [gm_PsiHat_eq h1]

omit [DecidableEq q] in
/-- Hayashi, **Analytical Exercise 2(g)** (p. 354): Sargan's statistic for the efficient GMM
estimator of the transformed system, `J = n·gₙ(β̂)'Ŝ⁻¹gₙ(β̂)` with `Ŝ = Ψ̂ ⊗ S_xx` and
`gₙ(β̂) = s_xy − S_xzβ̂`, is asymptotically `χ²(K(M − 1) − #β)` (Proposition 4.7(c)). -/
theorem exercise_5_2_g [Nonempty ι] [Nonempty κ] [Nonempty k] {P : Measure Ω}
    [IsProbabilityMeasure P]
    [IsProbabilityMeasure (chiSq (Fintype.card (Σ _ : κ, k) - Fintype.card (p ⊕ Empty)))]
    {X : ℕ → Ω → O} {yO : O → ι → ℝ} {xO : O → EuclideanSpace ℝ k} {αO : O → ℝ}
    {A : ι → Matrix k p ℝ} {B : Matrix k q ℝ} {β : EuclideanSpace ℝ p} {γ : EuclideanSpace ℝ q}
    {σ : Matrix ι ι ℝ} (h : ECModel P X yO xO αO A B β γ σ) (hfe : FEIdent P xO X A)
    {C : Matrix ι κ ℝ} (hC : (Cᵀ * C).det ≠ 0) (h1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = 0)
    (hcard : Fintype.card κ + 1 = Fintype.card ι)
    (hKL : Fintype.card (p ⊕ Empty) < Fintype.card (Σ _ : κ, k))
    {Sh : ℕ → Ω → Matrix κ κ ℝ} (hSh : PlimMat P Sh (Cᵀ * σ * C))
    (hShm : ∀ n, Measurable (Sh n)) :
    TendstoInDistribution (lgmmJ (ccSxz (kk := fun _ => k) (fun _ => ecX xO X)
      (ecZ (gmA C A) (0 : Matrix k Empty ℝ) xO X))
      (fun n ω => kronS (Sh n ω) (sxx (ecX xO X) n ω))
      (fun n ω => kronS (Sh n ω) (sxx (ecX xO X) n ω))
      (meSxy (kk := fun _ => k) (ecY (gmY C yO) X) (fun _ => ecX xO X))) atTop id
      (fun _ => P) (chiSq (Fintype.card (Σ _ : κ, k) - Fintype.card (p ⊕ Empty))) := by
  obtain ⟨hm1, h4, h5, h7⟩ := review_5_1_1 (exercise_5_2_c h hfe hC h1 hcard)
  exact prop_4_7_c hKL hm1 h4 h5 h7 hSh hShm

end Hayashi.PanelData
