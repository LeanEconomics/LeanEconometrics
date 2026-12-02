/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYPanelData.ErrorComponents
import HAYMultipleEquationGMM.Exercises

/-!
# Identification of the fixed-effects estimator

Hayashi, *Econometrics* (2000), (5.1.15), p. 328, and Analytical Exercises 5, 6 and 7,
pp. 356–358 (the "optional" nonsingularity proofs of Propositions 5.1 and 5.3).

The regressors are `Fᵢ = (I_M ⊗ xᵢ')A` (Exercise 6(a)): `fᵢₘ = Aₘ'xᵢ`. With `A` the stacked
`MK × #β` matrix, the transformed regressors are `F̃ᵢ = QFᵢ`, whose `(m, a)` entry is
`Σⱼ [(Q ⊗ I_K)A]₍ₘ,ⱼ₎ₐ xᵢⱼ` (`idn_Ft_apply`); `(Q ⊗ I_K)A` is `ecAq A`. All the population
matrices of the fixed-effects estimator are then quadratic forms in `(Q ⊗ I_K)A`:
* (Exercise 6(b) hint) `E(F̃ᵢ ⊗ xᵢ) = [I_M ⊗ E(xᵢxᵢ')](Q ⊗ I_K)A` (`idn_QFx_eq`);
* `E(F̃ᵢ'F̃ᵢ) = A'(Q ⊗ I_K)[I_M ⊗ E(xᵢxᵢ')](Q ⊗ I_K)A` (`idn_feA_eq`), and, for a constant
  `V`, `E(F̃ᵢ'VF̃ᵢ) = A'(Q ⊗ I_K)[V ⊗ E(xᵢxᵢ')](Q ⊗ I_K)A` (`idn_feFVF_eq`);
* (Exercise 7(a)) `F̃ᵢ'η̃ᵢ = A'(Q ⊗ I_K)gᵢ` with `gᵢ = εᵢ ⊗ xᵢ` (`exercise_5_7_a`), so
  `E(F̃ᵢ'η̃ᵢη̃ᵢ'F̃ᵢ) = A'(Q ⊗ I_K)E(gᵢgᵢ')(Q ⊗ I_K)A` (`idn_feS_eq`).

Proved: Exercise 5(a) with its hint (`exercise_5_5_a`, `exercise_5_5_a_hint`), 5(b)
(`exercise_5_5_b`), Exercise 6 (`exercise_5_6_a`, `exercise_5_6_b`) and Exercise 7(b)
(`exercise_5_7_b`): (5.1.15) and (5.1.6) make `E(F̃'F̃)`, `E[F̃'E(η̃η̃')F̃]` and `E(F̃'η̃η̃'F̃)`
positive definite. Exercise 5(c) is in `GMMInterpretation`.
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι k p q O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype k] [DecidableEq k] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [MeasurableSpace O]

/-- Hayashi, Analytical Exercise 6, p. 357: `(Q ⊗ I_K)A`, with `A` (`MK × #β`) stacking the
`Aₘ`; its `((m, j), a)` entry is `Σₕ qₘₕ(Aₕ)ⱼₐ`. -/
noncomputable def ecAq (A : ι → Matrix k p ℝ) : Matrix (Σ _ : ι, k) p ℝ :=
  Matrix.of fun r a => ∑ h, withinQ ι r.1 h * A h r.2 a

/-- Hayashi, (5.2.2), p. 330: the transformed regressors `F̃ᵢ = QFᵢ`. -/
noncomputable def ecFt (A : ι → Matrix k p ℝ) (x : EuclideanSpace ℝ k) : Matrix ι p ℝ :=
  withinQ ι * ecF A x

/-- Hayashi, (5.1.15), p. 328: `E(QFᵢ ⊗ xᵢ)` (`MK × #β`), with `((m, j), a)` entry
`E[(QFᵢ)ₘₐxᵢⱼ]`. -/
noncomputable def ecQFx (P : Measure Ω) (xO : O → EuclideanSpace ℝ k) (X : ℕ → Ω → O)
    (A : ι → Matrix k p ℝ) : Matrix (Σ _ : ι, k) p ℝ :=
  Matrix.of fun r a => ∫ ω, ecFt A (xO (X 0 ω)) r.1 a * xO (X 0 ω) r.2 ∂P

/-- Hayashi, **(5.1.15)**, p. 328: the identification condition for fixed-effects estimation,
`E(QFᵢ ⊗ xᵢ)` has full column rank. -/
def FEIdent (P : Measure Ω) (xO : O → EuclideanSpace ℝ k) (X : ℕ → Ω → O)
    (A : ι → Matrix k p ℝ) : Prop :=
  (ecQFx P xO X A).rank = Fintype.card p

omit [DecidableEq k] [DecidableEq p] in
omit [Fintype p] in
/-- The entries of `F̃ᵢ`: `(QFᵢ)ₘₐ = Σⱼ [(Q ⊗ I_K)A]₍ₘ,ⱼ₎ₐ xᵢⱼ`. -/
theorem idn_Ft_apply (A : ι → Matrix k p ℝ) (x : EuclideanSpace ℝ k) (m : ι) (a : p) :
    ecFt A x m a = ∑ j, ecAq A ⟨m, j⟩ a * x j := by
  simp only [ecFt, ecF, ecAq, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by ring

omit [Fintype p] [DecidableEq p] in
/-- `(Q ⊗ I_K)` fixes `(Q ⊗ I_K)A`. -/
theorem idn_kronQ_Aq (A : ι → Matrix k p ℝ) :
    exKron (withinQ ι) (1 : Matrix k k ℝ) * ecAq A = ecAq A := by
  ext ⟨m, j⟩ a
  have h1 : (exKron (withinQ ι) (1 : Matrix k k ℝ) * ecAq A) ⟨m, j⟩ a =
      ∑ h, withinQ ι m h * ecAq A ⟨h, j⟩ a := by
    simp [exKron, Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]
  rw [h1]
  simp only [ecAq, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, ← Matrix.mul_apply, within_Q_idem]

omit [DecidableEq k] [DecidableEq p] in
/-- `E[(Σⱼuⱼxⱼ)(Σₗvₗxₗ)] = Σⱼ Σₗ uⱼvₗE(xⱼxₗ)`. -/
theorem idn_integral_bilin {P : Measure Ω} {x : Ω → EuclideanSpace ℝ k} (hx : MemLp x 2 P)
    (u v : k → ℝ) :
    ∫ ω, (∑ j, u j * x ω j) * (∑ l, v l * x ω l) ∂P =
      ∑ j, ∑ l, u j * v l * ∫ ω, x ω j * x ω l ∂P := by
  have hjl : ∀ j l, Integrable (fun ω => u j * v l * (x ω j * x ω l)) P := fun j l =>
    ((lln_memLp_two_coord hx j).integrable_mul (lln_memLp_two_coord hx l)).const_mul _
  have e : ∀ ω, (∑ j, u j * x ω j) * (∑ l, v l * x ω l) =
      ∑ j, ∑ l, u j * v l * (x ω j * x ω l) := fun ω => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hjl j l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => hjl j l]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

omit [DecidableEq k] [DecidableEq p] in
/-- `E[(Σₗuₗxₗ)xⱼ] = Σₗ uₗE(xₗxⱼ)`. -/
theorem idn_integral_lin {P : Measure Ω} {x : Ω → EuclideanSpace ℝ k} (hx : MemLp x 2 P)
    (u : k → ℝ) (j : k) :
    ∫ ω, (∑ l, u l * x ω l) * x ω j ∂P = ∑ l, u l * ∫ ω, x ω l * x ω j ∂P := by
  have hl : ∀ l, Integrable (fun ω => u l * (x ω l * x ω j)) P := fun l =>
    ((lln_memLp_two_coord hx l).integrable_mul (lln_memLp_two_coord hx j)).const_mul _
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun l _ => hl l]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

omit [DecidableEq k] [Fintype p] [DecidableEq p] in
omit [DecidableEq ι] in
/-- `([V ⊗ S]Aq)` entrywise. -/
theorem idn_kron_mul_apply (Aq : Matrix (Σ _ : ι, k) p ℝ) (V : Matrix ι ι ℝ) (S : Matrix k k ℝ)
    (m : ι) (j : k) (a : p) :
    (kronS V S * Aq) ⟨m, j⟩ a = ∑ h, V m h * ∑ l, S j l * Aq ⟨h, l⟩ a := by
  simp only [kronS, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq k] [DecidableEq p] in
omit [Fintype p] in
omit [DecidableEq ι] in
/-- `(Aq'[V ⊗ S]Aq)` entrywise. -/
theorem idn_quad_apply (Aq : Matrix (Σ _ : ι, k) p ℝ) (V : Matrix ι ι ℝ) (S : Matrix k k ℝ)
    (a b : p) : (Aqᵀ * kronS V S * Aq) a b =
      ∑ m, ∑ h, V m h * ∑ j, ∑ l, Aq ⟨m, j⟩ a * S j l * Aq ⟨h, l⟩ b := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, idn_kron_mul_apply, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq k] [DecidableEq p] in
omit [Fintype p] [MeasurableSpace O] in
/-- Hayashi, Analytical Exercise 6(b), hint (p. 358):
`E(F̃ᵢ ⊗ xᵢ) = [I_M ⊗ E(xᵢxᵢ')](Q ⊗ I_K)A`. -/
theorem idn_QFx_eq {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) :
    ecQFx P xO X A = kronS (1 : Matrix ι ι ℝ) (sigmaXX P (ecX xO X)) * ecAq A := by
  ext ⟨m, j⟩ a
  rw [idn_kron_mul_apply]
  simp only [ecQFx, Matrix.of_apply, idn_Ft_apply, idn_integral_lin hx, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [sigmaXX, ecX, Matrix.of_apply]
  rw [mul_comm]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)

omit [DecidableEq k] [Fintype p] [DecidableEq p] in
omit [MeasurableSpace O] in
/-- `E(F̃ᵢ'VF̃ᵢ) = A'(Q ⊗ I_K)[V ⊗ E(xᵢxᵢ')](Q ⊗ I_K)A` for a constant `V`. -/
theorem idn_feFVF_eq {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) (V : Matrix ι ι ℝ) :
    feFVF P (fun o => ecFt A (xO o)) V X =
      (ecAq A)ᵀ * kronS V (sigmaXX P (ecX xO X)) * ecAq A := by
  ext a b
  rw [idn_quad_apply]
  have e : ∀ ω, ((ecFt A (xO (X 0 ω)))ᵀ * V * ecFt A (xO (X 0 ω))) a b =
      ∑ m, ∑ h, V m h * ((∑ j, ecAq A ⟨m, j⟩ a * xO (X 0 ω) j) *
        (∑ l, ecAq A ⟨h, l⟩ b * xO (X 0 ω) l)) := fun ω => by
    have e' : ((ecFt A (xO (X 0 ω)))ᵀ * V * ecFt A (xO (X 0 ω))) a b =
        ∑ m, ∑ h, V m h * (ecFt A (xO (X 0 ω)) m a * ecFt A (xO (X 0 ω)) h b) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => by ring
    rw [e']
    simp only [idn_Ft_apply]
  have hi : ∀ m h, Integrable (fun ω => V m h * ((∑ j, ecAq A ⟨m, j⟩ a * xO (X 0 ω) j) *
      (∑ l, ecAq A ⟨h, l⟩ b * xO (X 0 ω) l))) P := fun m h => by
    refine Integrable.const_mul ?_ _
    simp only [Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
      (((lln_memLp_two_coord hx j).const_mul (ecAq A ⟨m, j⟩ a)).integrable_mul
        ((lln_memLp_two_coord hx l).const_mul (ecAq A ⟨h, l⟩ b)))
  simp only [feFVF, Matrix.of_apply, e]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun h _ => hi m h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun h _ => hi m h]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [integral_const_mul, idn_integral_bilin hx]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [sigmaXX, ecX, Matrix.of_apply]
  ring

omit [DecidableEq k] [Fintype p] [DecidableEq p] in
omit [MeasurableSpace O] in
/-- `E(F̃ᵢ'F̃ᵢ) = A'(Q ⊗ I_K)[I_M ⊗ E(xᵢxᵢ')](Q ⊗ I_K)A`. -/
theorem idn_feA_eq {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) :
    feA P (fun o => ecFt A (xO o)) X =
      (ecAq A)ᵀ * kronS (1 : Matrix ι ι ℝ) (sigmaXX P (ecX xO X)) * ecAq A := by
  rw [← idn_feFVF_eq hx A 1]
  ext a b
  simp only [feA, feFVF, Matrix.of_apply, Matrix.mul_one]

/-! ### Analytical Exercise 6 -/

/-- Hayashi, Analytical Exercise 6, p. 357: the stacked `MK × #β` matrix `A = (A₁', …, A_M')'`
with `Aₘ` picking `fᵢₘ` out of `xᵢ`. -/
def ecAst (A : ι → Matrix k p ℝ) : Matrix (Σ _ : ι, k) p ℝ := Matrix.of fun r a => A r.1 r.2 a

omit [DecidableEq ι] [DecidableEq k] [Fintype p] [DecidableEq p] in
/-- Hayashi, **Analytical Exercise 6(a)**, p. 357: `Fᵢ = (I_M ⊗ xᵢ')A`. -/
theorem exercise_5_6_a [DecidableEq ι] (A : ι → Matrix k p ℝ) (x : EuclideanSpace ℝ k) (m : ι)
    (a : p) :
    ecF A x m a = (exKron (1 : Matrix ι ι ℝ) (Matrix.of fun (_ : Unit) j => x j) * ecAst A)
      ⟨m, ()⟩ a := by
  simp [ecF, ecAst, exKron, Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply,
    Matrix.mulVec, dotProduct, mul_comm]

omit [Fintype p] [DecidableEq p] in
/-- `(Q ⊗ I_K)A` is `Q ⊗ I_K` times the stacked `A`. -/
theorem idn_Aq_eq (A : ι → Matrix k p ℝ) :
    ecAq A = exKron (withinQ ι) (1 : Matrix k k ℝ) * ecAst A := by
  ext ⟨m, j⟩ a
  simp [ecAq, ecAst, exKron, Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]

omit [DecidableEq p] in
/-- `I_M ⊗ E(xᵢxᵢ')` is nonsingular when `E(xᵢxᵢ')` is. -/
theorem idn_kron_one_det {S : Matrix k k ℝ} (hS : S.det ≠ 0) :
    (kronS (1 : Matrix ι ι ℝ) S).det ≠ 0 := by
  rw [kronS_det, Matrix.det_one, one_pow, one_mul]
  exact pow_ne_zero _ hS

omit [DecidableEq p] in
omit [MeasurableSpace O] in
/-- Hayashi, **Analytical Exercise 6(b)**, pp. 357–358: when `E(xᵢxᵢ')` is nonsingular, the rank
condition (5.1.15) can be written as `rank[(Q ⊗ I_K)A] = #β` (the hint:
`E(F̃ᵢ ⊗ xᵢ) = [I_M ⊗ E(xᵢxᵢ')](Q ⊗ I_K)A`, `idn_QFx_eq`). -/
theorem exercise_5_6_b {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ)
    (hxx : (sigmaXX P (ecX xO X)).det ≠ 0) :
    FEIdent P xO X A ↔ (ecAq A).rank = Fintype.card p := by
  rw [FEIdent, idn_QFx_eq hx, Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (idn_kron_one_det hxx)]

/-! ### Analytical Exercise 5(a) -/

omit [Fintype ι] [DecidableEq ι] [DecidableEq k] [Fintype p] [DecidableEq p] in
omit [MeasurableSpace O] in
/-- `E(fᵢₘₐxᵢⱼ) = (Aₘ'E(xᵢxᵢ'))ₐⱼ` and `E(fᵢₘₐfᵢₕᵦ) = (Aₘ'E(xᵢxᵢ')Aₕ)ₐᵦ`. -/
theorem idn_moments_f {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ) (m h : ι) :
    (Matrix.of fun a j => ∫ ω, ecF A (xO (X 0 ω)) m a * xO (X 0 ω) j ∂P) =
        (A m)ᵀ * sigmaXX P (ecX xO X) ∧
      (Matrix.of fun a b => ∫ ω, ecF A (xO (X 0 ω)) m a * ecF A (xO (X 0 ω)) h b ∂P) =
        (A m)ᵀ * sigmaXX P (ecX xO X) * A h := by
  have hF : ∀ ω (g : ι) (c : p), ecF A (xO (X 0 ω)) g c = ∑ j, A g j c * xO (X 0 ω) j :=
    fun ω g c => by simp [ecF, Matrix.mulVec, dotProduct]
  refine ⟨?_, ?_⟩
  · ext a j
    simp only [Matrix.of_apply, hF, idn_integral_lin hx, Matrix.mul_apply, Matrix.transpose_apply,
      sigmaXX, ecX]
  · ext a b
    simp only [Matrix.of_apply, hF]
    rw [idn_integral_bilin hx]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sigmaXX, ecX, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype ι] [DecidableEq ι] [Fintype p] [DecidableEq p] in
omit [MeasurableSpace O] in
/-- Hayashi, Analytical Exercise 5(a), hint (p. 356): since the elements of `fᵢₘ` are among
those of `xᵢ`, `E(fᵢₘfᵢₕ') = E(fᵢₘxᵢ')[E(xᵢxᵢ')]⁻¹E(xᵢfᵢₕ')` (with `E(xᵢxᵢ')` nonsingular). -/
theorem exercise_5_5_a_hint {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ)
    (hxx : (sigmaXX P (ecX xO X)).det ≠ 0) (m h : ι) :
    (Matrix.of fun a b => ∫ ω, ecF A (xO (X 0 ω)) m a * ecF A (xO (X 0 ω)) h b ∂P) =
      (Matrix.of fun a j => ∫ ω, ecF A (xO (X 0 ω)) m a * xO (X 0 ω) j ∂P) *
        (sigmaXX P (ecX xO X))⁻¹ *
        (Matrix.of fun a j => ∫ ω, ecF A (xO (X 0 ω)) h a * xO (X 0 ω) j ∂P)ᵀ := by
  rw [(idn_moments_f hx A m h).2, (idn_moments_f hx A m m).1, (idn_moments_f hx A h h).1,
    Matrix.transpose_mul, Matrix.transpose_transpose, ols_sigmaXX_transpose,
    Matrix.mul_assoc ((A m)ᵀ * _), ← Matrix.mul_assoc _ (sigmaXX P (ecX xO X)),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hxx), Matrix.one_mul]

omit [DecidableEq p] [MeasurableSpace O] in
/-- Hayashi, **Analytical Exercise 5(a)**, pp. 356–357: under (5.1.15) with `E(xᵢxᵢ')` positive
definite, `E(F̃ᵢ'F̃ᵢ)` is positive definite (hence invertible), and
`E(F̃ᵢ'F̃ᵢ) = E(QFᵢ ⊗ xᵢ)'(I_M ⊗ [E(xᵢxᵢ')]⁻¹)E(QFᵢ ⊗ xᵢ)`. -/
theorem exercise_5_5_a {P : Measure Ω} {xO : O → EuclideanSpace ℝ k} {X : ℕ → Ω → O}
    (hx : MemLp (fun ω => xO (X 0 ω)) 2 P) (A : ι → Matrix k p ℝ)
    (hxx : (sigmaXX P (ecX xO X)).PosDef) (hid : FEIdent P xO X A) :
    (feA P (fun o => ecFt A (xO o)) X).PosDef ∧
      feA P (fun o => ecFt A (xO o)) X = (ecQFx P xO X A)ᵀ *
        kronS (1 : Matrix ι ι ℝ) (sigmaXX P (ecX xO X))⁻¹ * ecQFx P xO X A := by
  have hdet := hxx.det_pos.ne'
  have hrank := (exercise_5_6_b hx A hdet).1 hid
  refine ⟨?_, ?_⟩
  · rw [idn_feA_eq hx]
    exact (theorem_A_4_1 _ _).2 (kronS_posDef Matrix.PosDef.one hxx) hrank
  · set S := sigmaXX P (ecX xO X)
    have hk : kronS (1 : Matrix ι ι ℝ) S⁻¹ * kronS 1 S = 1 := by
      rw [kronS_mul, Matrix.one_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
        kronS_one]
    have ht : (kronS (1 : Matrix ι ι ℝ) S * ecAq A)ᵀ = (ecAq A)ᵀ * kronS 1 S := by
      rw [Matrix.transpose_mul, kronS_transpose, Matrix.transpose_one, ols_sigmaXX_transpose]
    rw [idn_feA_eq hx, idn_QFx_eq hx, ht]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kronS 1 S⁻¹), hk, Matrix.one_mul]

/-! ### Analytical Exercise 7 -/

omit [DecidableEq k] [DecidableEq p] [DecidableEq q] in
omit [MeasurableSpace O] in
/-- Hayashi, **Analytical Exercise 7(a)**, p. 358: `F̃ᵢ'η̃ᵢ = A'(Q ⊗ I_K)gᵢ` with
`gᵢ = εᵢ ⊗ xᵢ` (the fixed effect drops out since `Q1_M = 0`). -/
theorem exercise_5_7_a [Nonempty ι] (yO : O → ι → ℝ) (xO : O → EuclideanSpace ℝ k)
    (αO : O → ℝ) (A : ι → Matrix k p ℝ) (B : Matrix k q ℝ) (β : EuclideanSpace ℝ p)
    (γ : EuclideanSpace ℝ q) (o : O) :
    feFv (ecFt A (xO o)) (withinQ ι *ᵥ fun m => ecEta yO xO αO A B β γ o m) =
      mulVecE (ecAq A)ᵀ (WithLp.toLp 2 fun r => ecEps yO xO A B β γ o r.1 * xO o r.2) := by
  have hQη : withinQ ι *ᵥ (fun m => ecEta yO xO αO A B β γ o m) =
      withinQ ι *ᵥ fun m => ecEps yO xO A B β γ o m := by
    have e : (fun m => ecEta yO xO αO A B β γ o m) =
        (fun m => ecEps yO xO A B β γ o m) - fun _ => αO o := by
      funext m; simp [ecEta]
    rw [e, Matrix.mulVec_sub, (within_Q_mulVec_eq_zero_iff _).2 ⟨αO o, rfl⟩, sub_zero]
  rw [hQη]
  have hft : (ecFt A (xO o))ᵀ *ᵥ (withinQ ι *ᵥ fun m => ecEps yO xO A B β γ o m) =
      (ecFt A (xO o))ᵀ *ᵥ fun m => ecEps yO xO A B β γ o m := by
    rw [ecFt, Matrix.transpose_mul, within_Q_transpose, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      within_Q_idem]
  ext a
  simp only [feFv, hft, mulVecE, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, idn_Ft_apply, Fintype.sum_sigma, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype p] [DecidableEq p] in
/-- `E[(Mg)(Mg)'] = M E(gg') M'` for a square-integrable random vector `g`. -/
theorem idn_integral_quad {κ : Type*} [Fintype κ] {P : Measure Ω}
    {g : Ω → EuclideanSpace ℝ κ} (hg : MemLp g 2 P) (M : Matrix p κ ℝ) :
    (Matrix.of fun a b => ∫ ω, mulVecE M (g ω) a * mulVecE M (g ω) b ∂P) =
      M * (Matrix.of fun r r' => ∫ ω, g ω r * g ω r' ∂P) * Mᵀ := by
  ext a b
  have hi : ∀ r r', Integrable (fun ω => M a r * M b r' * (g ω r * g ω r')) P := fun r r' =>
    ((lln_memLp_two_coord hg r).integrable_mul (lln_memLp_two_coord hg r')).const_mul _
  have e : ∀ ω, mulVecE M (g ω) a * mulVecE M (g ω) b =
      ∑ r, ∑ r', M a r * M b r' * (g ω r * g ω r') := fun ω => by
    simp only [mulVecE, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring
  rw [Matrix.of_apply]
  simp_rw [e]
  rw [integral_finsetSum Finset.univ fun r _ =>
    integrable_finsetSum Finset.univ fun r' _ => hi r r']
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum Finset.univ fun r' _ => hi r r']
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [integral_const_mul]
  ring

end Hayashi.PanelData
