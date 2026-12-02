/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Rayleigh
import EMFMatrixAlgebra.Loewner
import HAYFiniteSampleOLS.Moments
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Approximate factor models and factor-augmented regression

Hansen, *Econometrics* (2022), §§11.14–11.16, pp. 324–328: Theorem 11.9, Assumption 11.1 and
(11.26).

Least squares for the factor model: with a centred sample `X₁, …, Xₙ` (the rows of `X`),
`Σ̂ = n⁻¹∑ᵢXᵢXᵢ'` and the criterion `n⁻¹∑ᵢ(Xᵢ − ΛFᵢ)'(Xᵢ − ΛFᵢ)` (`afmCrit`).

Proved:
* the concentration step: for fixed `Λ` the least-squares factors are
  `F̂ᵢ(Λ) = (Λ'Λ)⁻¹Λ'Xᵢ` (`afm_proj`), and the concentrated criterion is
  `tr Σ̂ − tr((Λ'Λ)⁻¹Λ'Σ̂Λ)` (`afm_concentrated`);
* **Theorem 11.9**: every `(Λ, F)` with `Λ` of full column rank has criterion at least
  `tr Σ̂ − ∑ⱼ₌₁ʳ d̂ⱼ` (Ky Fan, F1 `extrema_kyFan_ratio`) (`theorem_11_9_lower`), and
  `Λ̂ = ĤD̂^{1/2}`, `F̂ᵢ = D̂^{-1/2}Ĥ'Xᵢ` attain it and satisfy `n⁻¹∑ᵢF̂ᵢF̂ᵢ' = Iᵣ`
  (`theorem_11_9`);
* §11.14: the idealised factor estimate `F̂ = D⁻¹Λ'X = F + D⁻¹Λ'u` (`D = Λ'Λ`) is unbiased with
  variance `D⁻¹Λ'ΨΛD⁻¹` (`afm_factor_var`); `x'D⁻¹Λ'ΨΛD⁻¹x ≤ (B/c)x'x` when `Ψ ≤ BI` and
  `Λ'Λ ≥ cI` (`afm_quad_bound`); **Assumption 11.1** (`Assumption111`, with a proved instance
  `afm_assumption111_instance`) implies `var[F̂ⱼ] → 0` as `k → ∞` (`afm_var_tendsto`);
* §11.16, (11.26): `β* = (D⁻¹Λ'(ΛΛ' + Ψ)ΛD⁻¹)⁻¹D⁻¹Λ'Λβ = (Iᵣ + D⁻¹Λ'ΨΛD⁻¹)⁻¹β` (`eq_11_26`).
-/

namespace Hansen.MultivariateRegression

open Matrix MeasureTheory ProbabilityTheory Filter Topology Econometrics.MatrixAlgebra
  Hayashi.FiniteSampleOLS

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hansen, p. 325: the least-squares criterion `n⁻¹∑ᵢ(Xᵢ − ΛFᵢ)'(Xᵢ − ΛFᵢ)` for `r` factors. -/
noncomputable def afmCrit {r : ℕ} (X : Matrix n k ℝ) (Λ : Matrix k (Fin r) ℝ)
    (F : Matrix n (Fin r) ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * ∑ i, (X i - Λ *ᵥ F i) ⬝ᵥ (X i - Λ *ᵥ F i)

/-- The sample covariance `Σ̂ = n⁻¹∑ᵢXᵢXᵢ' = n⁻¹X'X` of a centred sample. -/
noncomputable def afmSigma (X : Matrix n k ℝ) : Matrix k k ℝ :=
  (Fintype.card n : ℝ)⁻¹ • (Xᵀ * X)

omit [Fintype k] [DecidableEq k] in
/-- `Σ̂` is symmetric. -/
theorem afm_sigma_isHermitian (X : Matrix n k ℝ) : (afmSigma X).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, afmSigma, transpose_smul,
    transpose_mul, transpose_transpose]

omit [DecidableEq k] in
/-- Hansen, p. 325: for fixed `Λ` (full column rank) and `f̂ = (Λ'Λ)⁻¹Λ'x`,
`‖x − Λf‖² = ‖x − Λf̂‖² + ‖Λ(f − f̂)‖²` and `‖x − Λf̂‖² = x'x − x'Λ(Λ'Λ)⁻¹Λ'x`. -/
theorem afm_proj {r : ℕ} (Λ : Matrix k (Fin r) ℝ) (hΛ : (Λᵀ * Λ).det ≠ 0) (x : k → ℝ)
    (f : Fin r → ℝ) :
    (x - Λ *ᵥ f) ⬝ᵥ (x - Λ *ᵥ f) =
        (x - Λ *ᵥ ((Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x))) ⬝ᵥ (x - Λ *ᵥ ((Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x))) +
          (Λ *ᵥ (f - (Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x))) ⬝ᵥ (Λ *ᵥ (f - (Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x))) ∧
      (x - Λ *ᵥ ((Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x))) ⬝ᵥ (x - Λ *ᵥ ((Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x))) =
        x ⬝ᵥ x - x ⬝ᵥ (Λ *ᵥ ((Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x))) := by
  set fh := (Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ x)
  set e := x - Λ *ᵥ fh
  have hN : Λᵀ *ᵥ e = 0 := by
    have h3 : Λᵀ * (Λ * ((Λᵀ * Λ)⁻¹ * Λᵀ)) = Λᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΛ),
        Matrix.one_mul]
    simp only [e, fh, mulVec_sub, mulVec_mulVec]
    rw [h3, sub_self]
  have horth : ∀ g : Fin r → ℝ, (Λ *ᵥ g) ⬝ᵥ e = 0 := by
    intro g
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hN, zero_dotProduct]
  constructor
  · have : x - Λ *ᵥ f = e - Λ *ᵥ (f - fh) := by
      simp only [e, mulVec_sub]; abel
    have gen : ∀ a b : k → ℝ, b ⬝ᵥ a = 0 → (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a + b ⬝ᵥ b := by
      intro a b h
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm a b, h]
      ring
    rw [this]
    exact gen e _ (horth _)
  · have h1 : e ⬝ᵥ e = x ⬝ᵥ e := by
      rw [show e ⬝ᵥ e = x ⬝ᵥ e - (Λ *ᵥ fh) ⬝ᵥ e by simp only [e, sub_dotProduct], horth,
        sub_zero]
    rw [h1]
    simp only [e, dotProduct_sub]

omit [DecidableEq k] in
/-- `∑ᵢ Xᵢ'MXᵢ = n tr(MΣ̂)`. -/
theorem afm_sum_quad [Nonempty n] (X : Matrix n k ℝ) (M : Matrix k k ℝ) :
    ∑ i, X i ⬝ᵥ (M *ᵥ X i) = (Fintype.card n : ℝ) * (M * afmSigma X).trace := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [afmSigma, Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn,
    one_mul]
  simp only [dotProduct, mulVec, trace, diag, mul_apply, transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq k] in
/-- Hansen, p. 325, the concentrated criterion: with `F̂ᵢ(Λ) = (Λ'Λ)⁻¹Λ'Xᵢ`,
`n⁻¹∑ᵢ‖Xᵢ − ΛF̂ᵢ(Λ)‖² = tr Σ̂ − tr((Λ'Λ)⁻¹Λ'Σ̂Λ)`, and it bounds the criterion at every `F`. -/
theorem afm_concentrated [Nonempty n] {r : ℕ} (X : Matrix n k ℝ) (Λ : Matrix k (Fin r) ℝ)
    (hΛ : (Λᵀ * Λ).det ≠ 0) (F : Matrix n (Fin r) ℝ) :
    afmCrit X Λ (Matrix.of fun i => (Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ X i)) =
        (afmSigma X).trace - ((Λᵀ * Λ)⁻¹ * (Λᵀ * afmSigma X * Λ)).trace ∧
      afmCrit X Λ (Matrix.of fun i => (Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ X i)) ≤ afmCrit X Λ F := by
  classical
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  constructor
  · have hs : afmCrit X Λ (Matrix.of fun i => (Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ X i)) =
        (Fintype.card n : ℝ)⁻¹ * (∑ i, X i ⬝ᵥ X i -
          ∑ i, X i ⬝ᵥ (Λ *ᵥ ((Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ X i)))) := by
      rw [afmCrit, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (afm_proj Λ hΛ (X i) 0).2
    rw [hs]
    have e1 := afm_sum_quad X 1
    simp only [one_mulVec, Matrix.one_mul] at e1
    have e2 := afm_sum_quad X (Λ * (Λᵀ * Λ)⁻¹ * Λᵀ)
    have e2' : ∑ i, X i ⬝ᵥ (Λ *ᵥ ((Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ X i))) =
        ∑ i, X i ⬝ᵥ ((Λ * (Λᵀ * Λ)⁻¹ * Λᵀ) *ᵥ X i) := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [e2', e1, e2, ← mul_sub, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  · simp only [afmCrit]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    rw [(afm_proj Λ hΛ (X i) (F i)).1]
    have h := dotProduct_self_star_nonneg (Λ *ᵥ (F i - (Λᵀ * Λ)⁻¹ *ᵥ (Λᵀ *ᵥ X i)))
    simp only [star_trivial] at h
    exact le_add_of_nonneg_right h

/-- **Hansen, Theorem 11.9** (p. 325), the lower bound: for every `Λ` of full column rank and
every `F`, the least-squares criterion is at least `tr Σ̂ − ∑ⱼ₌₁ʳ d̂ⱼ`, `d̂₁ ≥ ⋯` the eigenvalues
of `Σ̂`. -/
theorem theorem_11_9_lower [Nonempty n] {r : ℕ} (X : Matrix n k ℝ) (hr : r ≤ Fintype.card k)
    (Λ : Matrix k (Fin r) ℝ) (hΛ : (Λᵀ * Λ).det ≠ 0) (F : Matrix n (Fin r) ℝ) :
    (afmSigma X).trace - ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
      (afm_sigma_isHermitian X).eigenvalues₀ j ≤ afmCrit X Λ F := by
  obtain ⟨h1, h2⟩ := afm_concentrated X Λ hΛ F
  have hk := (extrema_kyFan_ratio (afm_sigma_isHermitian X) hr Λ hΛ).2
  linarith

/-- The first `r` ordered eigenvectors of `Σ̂`, as the columns of `Ĥ`, satisfy `Ĥ'Ĥ = Iᵣ` and
`Ĥ'Σ̂Ĥ = D̂ = diag(d̂₁, …, d̂ᵣ)`. -/
theorem afm_H_facts {r : ℕ} (X : Matrix n k ℝ) (hr : r ≤ Fintype.card k) :
    let H : Matrix k (Fin r) ℝ :=
      Matrix.of fun a j => eigenVec (afm_sigma_isHermitian X) (Fin.castLE hr j) a
    Hᵀ * H = 1 ∧ Hᵀ * afmSigma X * H =
      diagonal fun j => (afm_sigma_isHermitian X).eigenvalues₀ (Fin.castLE hr j) := by
  intro H
  set hS := afm_sigma_isHermitian X
  refine ⟨(extrema_eigvec_matrix hS (Fin.castLE hr) (Fin.castLE_injective hr)).1, ?_⟩
  ext i j
  have hcol : ∀ j, (fun a => H a j) = eigenVec hS (Fin.castLE hr j) := fun j => rfl
  have e : (Hᵀ * afmSigma X * H) i j =
      eigenVec hS (Fin.castLE hr i) ⬝ᵥ (afmSigma X *ᵥ eigenVec hS (Fin.castLE hr j)) := by
    rw [← hcol, ← hcol]
    simp only [mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e, eigen_eigenVec_mulVec, dotProduct_smul, eigen_eigenVec_dotProduct, diagonal_apply,
    smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · have : Fin.castLE hr i ≠ Fin.castLE hr j := fun h' => h (Fin.castLE_injective hr h')
    simp [h, this]

/-- **Hansen, Theorem 11.9** (p. 325): let `D̂ = diag(d̂₁, …, d̂ᵣ)` and `Ĥ = [ĥ₁, …, ĥᵣ]` be the
first `r` eigenvalues (assumed positive) and eigenvectors of `Σ̂`. Then `Λ̂ = ĤD̂^{1/2}` and
`F̂ᵢ = D̂^{-1/2}Ĥ'Xᵢ` minimise the least-squares criterion, with minimum `tr Σ̂ − ∑ⱼ₌₁ʳ d̂ⱼ`
(`theorem_11_9_lower` for the bound), and satisfy the normalisation `n⁻¹∑ᵢF̂ᵢF̂ᵢ' = Iᵣ`. -/
theorem theorem_11_9 [Nonempty n] {r : ℕ} (X : Matrix n k ℝ) (hr : r ≤ Fintype.card k)
    (hd : ∀ j : Fin r, 0 < (afm_sigma_isHermitian X).eigenvalues₀ (Fin.castLE hr j)) :
    let d : Fin r → ℝ := fun j => (afm_sigma_isHermitian X).eigenvalues₀ (Fin.castLE hr j)
    let H : Matrix k (Fin r) ℝ :=
      Matrix.of fun a j => eigenVec (afm_sigma_isHermitian X) (Fin.castLE hr j) a
    let Lhat : Matrix k (Fin r) ℝ := H * diagonal fun j => √(d j)
    let Fhat : Matrix n (Fin r) ℝ :=
      Matrix.of fun i => (diagonal fun j => (√(d j))⁻¹) *ᵥ (Hᵀ *ᵥ X i)
    afmCrit X Lhat Fhat = (afmSigma X).trace -
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
          (afm_sigma_isHermitian X).eigenvalues₀ j ∧
      (Fintype.card n : ℝ)⁻¹ • (Fhatᵀ * Fhat) = 1 := by
  intro d H Lhat Fhat
  obtain ⟨hHH, hHSH⟩ := afm_H_facts X hr
  have hsq : ∀ j, √(d j) * √(d j) = d j := fun j => Real.mul_self_sqrt (hd j).le
  have hsqpos : ∀ j, 0 < √(d j) := fun j => Real.sqrt_pos.mpr (hd j)
  have hLL : Lhatᵀ * Lhat = diagonal d := by
    simp only [Lhat, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Hᵀ, hHH, Matrix.one_mul, diagonal_mul_diagonal]
    exact congrArg diagonal (funext hsq)
  have hLLinv : (Lhatᵀ * Lhat)⁻¹ = diagonal fun j => (d j)⁻¹ := by
    rw [hLL]
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun j => inv_mul_cancel₀ (hd j).ne')
  have hdet : (Lhatᵀ * Lhat).det ≠ 0 := by
    rw [hLL, det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ => (hd j).ne'
  have hM : (Lhatᵀ * Lhat)⁻¹ * Lhatᵀ = (diagonal fun j => (√(d j))⁻¹) * Hᵀ := by
    rw [hLLinv]
    simp only [Lhat, transpose_mul, diagonal_transpose]
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    congr 2
    funext j
    have h1 := (hsqpos j).ne'
    nth_rewrite 1 [← hsq j]
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ h1, mul_one]
  have hF : Fhat = Matrix.of fun i => (Lhatᵀ * Lhat)⁻¹ *ᵥ (Lhatᵀ *ᵥ X i) := by
    ext i j
    change ((diagonal fun j => (√(d j))⁻¹) *ᵥ (Hᵀ *ᵥ X i)) j =
      ((Lhatᵀ * Lhat)⁻¹ *ᵥ (Lhatᵀ *ᵥ X i)) j
    rw [mulVec_mulVec (X i) (Lhatᵀ * Lhat)⁻¹, hM, ← mulVec_mulVec]
  have hLSL : Lhatᵀ * afmSigma X * Lhat = diagonal fun j => √(d j) * d j * √(d j) := by
    simp only [Lhat, transpose_mul, diagonal_transpose]
    rw [show (diagonal fun j => √(d j)) * Hᵀ * afmSigma X * (H * diagonal fun j => √(d j)) =
      (diagonal fun j => √(d j)) * (Hᵀ * afmSigma X * H) * diagonal fun j => √(d j) by
        simp only [Matrix.mul_assoc], hHSH, diagonal_mul_diagonal, diagonal_mul_diagonal]
  refine ⟨?_, ?_⟩
  · rw [hF, (afm_concentrated X Lhat hdet 0).1, hLLinv, hLSL, diagonal_mul_diagonal,
      trace_diagonal, extrema_filter_lt_eq_map hr, Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := (hd j).ne'
    simp only [Fin.castLEEmb_apply]
    change _ = d j
    rw [show √(d j) * d j * √(d j) = d j * (√(d j) * √(d j)) by ring, hsq j]
    field_simp
  · have hFm : Fhat = X * H * diagonal fun j => (√(d j))⁻¹ := by
      ext i j
      change ((diagonal fun j => (√(d j))⁻¹) *ᵥ (Hᵀ *ᵥ X i)) j = _
      rw [mulVec_mulVec]
      simp only [mulVec, dotProduct, mul_apply, diagonal_apply, transpose_apply, ite_mul,
        mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hFm, transpose_mul, transpose_mul, diagonal_transpose]
    have : (Fintype.card n : ℝ)⁻¹ • ((diagonal fun j => (√(d j))⁻¹) * (Hᵀ * Xᵀ) *
        (X * H * diagonal fun j => (√(d j))⁻¹)) =
        (diagonal fun j => (√(d j))⁻¹) * (Hᵀ * afmSigma X * H) *
          diagonal fun j => (√(d j))⁻¹ := by
      simp only [afmSigma, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [this, hHSH, diagonal_mul_diagonal, diagonal_mul_diagonal,
      ← diagonal_one]
    refine congrArg diagonal (funext fun j => ?_)
    have h1 := (hsqpos j).ne'
    have h2 := hsq j
    have h3 : √(d j) ^ 2 = d j := Real.sq_sqrt (hd j).le
    change (√(d j))⁻¹ * d j * (√(d j))⁻¹ = 1
    field_simp
    linarith

/-! ### Assumption 11.1 and large-`k` consistency of the factors -/

omit [DecidableEq k] in
/-- Hansen, p. 326: the idealised factor estimate `F̂ = D⁻¹Λ'X` with `D = Λ'Λ` satisfies
`F̂ = F + D⁻¹Λ'u` for `X = ΛF + u`. -/
theorem afm_factor_eq {r : ℕ} (Λ : Matrix k (Fin r) ℝ) (hD : (Λᵀ * Λ).det ≠ 0)
    (f : Fin r → ℝ) (u : k → ℝ) :
    ((Λᵀ * Λ)⁻¹ * Λᵀ) *ᵥ (Λ *ᵥ f + u) = f + ((Λᵀ * Λ)⁻¹ * Λᵀ) *ᵥ u := by
  rw [mulVec_add, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD),
    one_mulVec]

omit [DecidableEq k] in
/-- Hansen, p. 327: `F̂ − F = D⁻¹Λ'u` has mean zero and variance `D⁻¹Λ'ΨΛD⁻¹` when `E u = 0`,
`E[uu'] = Ψ`. -/
theorem afm_factor_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ} {u : Ω → k → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (h0 : ∀ i, ∫ ω, u ω i ∂P = 0) (Λ : Matrix k (Fin r) ℝ) (Ψ : Matrix k k ℝ)
    (hV : varMat P u = Ψ) :
    meanVec P (fun ω => ((Λᵀ * Λ)⁻¹ * Λᵀ) *ᵥ u ω) = 0 ∧
      varMat P (fun ω => ((Λᵀ * Λ)⁻¹ * Λᵀ) *ᵥ u ω) = (Λᵀ * Λ)⁻¹ * Λᵀ * Ψ * Λ * (Λᵀ * Λ)⁻¹ := by
  have hm := moments_meanVec_affine (fun i => (hu i).integrable one_le_two) 0 ((Λᵀ * Λ)⁻¹ * Λᵀ)
  have hv := moments_varMat_affine hu 0 ((Λᵀ * Λ)⁻¹ * Λᵀ)
  simp only [zero_add] at hm hv
  have hmu : meanVec P u = 0 := funext h0
  refine ⟨by rw [hm, hmu, mulVec_zero], ?_⟩
  rw [hv, hV, transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_mul,
    transpose_transpose]
  simp only [Matrix.mul_assoc]

omit [Fintype k] [DecidableEq k] in
/-- For symmetric `M`, `v'(Mw) = (Mv)'w`. -/
theorem afm_symm_dot {q : Type*} [Fintype q] {M : Matrix q q ℝ} (hM : Mᵀ = M) (v w : q → ℝ) :
    v ⬝ᵥ (M *ᵥ w) = (M *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM]

/-- Hansen, p. 327: if `Ψ ≥ 0`, `Ψ ≤ B·I` (`λ_max(Ψ) ≤ B`, `B ≥ 0`) and `Λ'Λ ≥ c·I`
(`λ_min(Λ'Λ) ≥ c > 0`), then `0 ≤ x'D⁻¹Λ'ΨΛD⁻¹x ≤ (B/c)x'x`: the variance of `F̂` is at most
`B/λ_min(Λ'Λ)`. -/
theorem afm_quad_bound {r : ℕ} (Λ : Matrix k (Fin r) ℝ) {Ψ : Matrix k k ℝ} (hΨ : Ψ.PosSemidef)
    {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hBΨ : (B • (1 : Matrix k k ℝ) - Ψ).PosSemidef)
    (hD : (Λᵀ * Λ - c • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef) (x : Fin r → ℝ) :
    0 ≤ x ⬝ᵥ (((Λᵀ * Λ)⁻¹ * Λᵀ * Ψ * Λ * (Λᵀ * Λ)⁻¹) *ᵥ x) ∧
      x ⬝ᵥ (((Λᵀ * Λ)⁻¹ * Λᵀ * Ψ * Λ * (Λᵀ * Λ)⁻¹) *ᵥ x) ≤ B / c * (x ⬝ᵥ x) := by
  set D := Λᵀ * Λ
  have hcI : (c • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := PosDef.one.smul hc
  have hDpd : D.PosDef := by
    have h := hcI.add_posSemidef hD
    rwa [add_sub_cancel] at h
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.mpr hDpd.det_pos.ne'
  have hDt : Dᵀ = D := by simp only [D, transpose_mul, transpose_transpose]
  have hDit : D⁻¹ᵀ = D⁻¹ := by rw [transpose_nonsing_inv, hDt]
  set y := D⁻¹ *ᵥ x
  have e1 : x ⬝ᵥ ((D⁻¹ * Λᵀ * Ψ * Λ * D⁻¹) *ᵥ x) = (Λ *ᵥ y) ⬝ᵥ (Ψ *ᵥ (Λ *ᵥ y)) := by
    simp only [y, ← mulVec_mulVec]
    rw [afm_symm_dot hDit, dotProduct_mulVec, vecMul_transpose]
  have hDy : D *ᵥ y = x := by
    simp only [y, mulVec_mulVec, mul_nonsing_inv _ hDu, one_mulVec]
  have e2 : (Λ *ᵥ y) ⬝ᵥ (Λ *ᵥ y) = x ⬝ᵥ (D⁻¹ *ᵥ x) := by
    have : y ⬝ᵥ (D *ᵥ y) = (Λ *ᵥ y) ⬝ᵥ (Λ *ᵥ y) := by
      simp only [D]
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [← this, hDy, dotProduct_comm]
  have hz := hBΨ.dotProduct_mulVec_nonneg (Λ *ᵥ y)
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hz
  have hinv : (c⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) - D⁻¹).PosSemidef := by
    have h := loewner_inv_antitone hDpd hcI hD
    have hci : (c • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ = c⁻¹ • 1 := by
      refine inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hc.ne', one_smul, Matrix.one_mul]
    rwa [hci] at h
  have hx := hinv.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hx
  have h0 := hΨ.dotProduct_mulVec_nonneg (Λ *ᵥ y)
  simp only [star_trivial] at h0
  rw [e1]
  refine ⟨h0, ?_⟩
  calc (Λ *ᵥ y) ⬝ᵥ (Ψ *ᵥ (Λ *ᵥ y)) ≤ B * ((Λ *ᵥ y) ⬝ᵥ (Λ *ᵥ y)) := by linarith
    _ = B * (x ⬝ᵥ (D⁻¹ *ᵥ x)) := by rw [e2]
    _ ≤ B * (c⁻¹ * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (by linarith) hB
    _ = B / c * (x ⬝ᵥ x) := by ring

variable (r : ℕ) (Λ : (kk : ℕ) → Matrix (Fin kk) (Fin r) ℝ)
  (Ψ : (kk : ℕ) → Matrix (Fin kk) (Fin kk) ℝ) in
/-- **Hansen, Assumption 11.1** (p. 326), for a sequence of models indexed by the number of
variables `k`: (1) `λ_max(Ψ) ≤ B < ∞`, i.e. `Ψₖ ≤ B·I`; (2) `λ_min(Λₖ'Λₖ) → ∞`, i.e.
`Λₖ'Λₖ ≥ cₖ·I` with `cₖ → ∞`. -/
structure Assumption111 : Prop where
  /-- 11.1.1: the idiosyncratic covariances are uniformly bounded. -/
  bounded : ∃ B : ℝ, ∀ kk, (B • (1 : Matrix (Fin kk) (Fin kk) ℝ) - Ψ kk).PosSemidef
  /-- 11.1.2: the smallest eigenvalue of `Λ'Λ` diverges. -/
  growing : ∃ c : ℕ → ℝ, Filter.Tendsto c atTop atTop ∧
    ∀ kk, ((Λ kk)ᵀ * Λ kk - c kk • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef

/-- Non-vacuity of Assumption 11.1: one factor with unit loadings, `Λₖ = (1, …, 1)'`, and
`Ψₖ = Iₖ` (`B = 1`, `λ_min(Λₖ'Λₖ) = k`). -/
theorem afm_assumption111_instance :
    Assumption111 1 (fun kk => Matrix.of fun (_ : Fin kk) (_ : Fin 1) => (1 : ℝ))
      (fun kk => (1 : Matrix (Fin kk) (Fin kk) ℝ)) := by
  refine ⟨⟨1, fun kk => by rw [one_smul, sub_self]; exact PosSemidef.zero⟩,
    ⟨fun kk => (kk : ℝ), tendsto_natCast_atTop_atTop, fun kk => ?_⟩⟩
  have : (Matrix.of fun (_ : Fin kk) (_ : Fin 1) => (1 : ℝ))ᵀ *
      Matrix.of (fun (_ : Fin kk) (_ : Fin 1) => (1 : ℝ)) = (kk : ℝ) • 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [mul_apply]
  rw [this, sub_self]
  exact PosSemidef.zero

/-- Hansen, p. 327: under Assumption 11.1 (with `Ψₖ ≥ 0` covariance matrices) the variance of each
idealised factor estimate, `var[F̂ⱼ] = (D⁻¹Λ'ΨΛD⁻¹)ⱼⱼ ≤ B/λ_min(Λ'Λ)`, tends to zero as
`k → ∞`: `F̂` is consistent for `F` as `k → ∞`. -/
theorem afm_var_tendsto {r : ℕ} {Λ : (kk : ℕ) → Matrix (Fin kk) (Fin r) ℝ}
    {Ψ : (kk : ℕ) → Matrix (Fin kk) (Fin kk) ℝ} (h : Assumption111 r Λ Ψ)
    (hΨ : ∀ kk, (Ψ kk).PosSemidef) (a : Fin r) :
    Filter.Tendsto (fun kk => (((Λ kk)ᵀ * Λ kk)⁻¹ * (Λ kk)ᵀ * Ψ kk * Λ kk *
      ((Λ kk)ᵀ * Λ kk)⁻¹) a a) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := h.bounded
  obtain ⟨c, hct, hc⟩ := h.growing
  set B' := max B 0
  have hB' : ∀ kk, (B' • (1 : Matrix (Fin kk) (Fin kk) ℝ) - Ψ kk).PosSemidef := by
    intro kk
    have : B' • (1 : Matrix (Fin kk) (Fin kk) ℝ) - Ψ kk =
        (B • 1 - Ψ kk) + (B' - B) • (1 : Matrix (Fin kk) (Fin kk) ℝ) := by
      rw [sub_smul]; abel
    rw [this]
    exact (hB kk).add (PosSemidef.one.smul (sub_nonneg.mpr (le_max_left _ _)))
  have hpos : ∀ᶠ kk in atTop, 0 < c kk := hct.eventually_gt_atTop 0
  have hlim : Filter.Tendsto (fun kk => B' / c kk) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hct
  have hx : ∀ kk, (((Λ kk)ᵀ * Λ kk)⁻¹ * (Λ kk)ᵀ * Ψ kk * Λ kk * ((Λ kk)ᵀ * Λ kk)⁻¹) a a =
      Pi.single a 1 ⬝ᵥ ((((Λ kk)ᵀ * Λ kk)⁻¹ * (Λ kk)ᵀ * Ψ kk * Λ kk * ((Λ kk)ᵀ * Λ kk)⁻¹) *ᵥ
        Pi.single a (1 : ℝ)) := by
    intro kk
    simp [mulVec_single]
  have hxx : (Pi.single a (1 : ℝ)) ⬝ᵥ Pi.single a 1 = 1 := by simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hpos] with kk hk
    rw [hx]
    exact (afm_quad_bound (Λ kk) (hΨ kk) (le_max_right _ _) hk (hB' kk) (hc kk)
      (Pi.single a 1)).1
  · filter_upwards [hpos] with kk hk
    rw [hx]
    have := (afm_quad_bound (Λ kk) (hΨ kk) (le_max_right _ _) hk (hB' kk) (hc kk)
      (Pi.single a 1)).2
    rwa [hxx, mul_one] at this

/-! ### Factor-augmented regression -/

omit [DecidableEq k] in
/-- **Hansen, (11.26)** (p. 328): with `E[XX'] = ΛΛ' + Ψ`, `E[XY] = Λβ` and `Λ'Λ = D` nonsingular,
`β* = (D⁻¹Λ'(ΛΛ' + Ψ)ΛD⁻¹)⁻¹D⁻¹Λ'Λβ = (Iᵣ + D⁻¹Λ'ΨΛD⁻¹)⁻¹β`. -/
theorem eq_11_26 {r : ℕ} (Λ : Matrix k (Fin r) ℝ) (Ψ : Matrix k k ℝ)
    (hD : (Λᵀ * Λ).det ≠ 0) (β : Fin r → ℝ) :
    ((Λᵀ * Λ)⁻¹ * Λᵀ * (Λ * Λᵀ + Ψ) * Λ * (Λᵀ * Λ)⁻¹)⁻¹ *ᵥ
        (((Λᵀ * Λ)⁻¹ * Λᵀ) *ᵥ (Λ *ᵥ β)) =
      (1 + (Λᵀ * Λ)⁻¹ * Λᵀ * Ψ * Λ * (Λᵀ * Λ)⁻¹)⁻¹ *ᵥ β := by
  have hu := isUnit_iff_ne_zero.mpr hD
  have h1 : (Λᵀ * Λ)⁻¹ * Λᵀ * (Λ * Λᵀ + Ψ) * Λ * (Λᵀ * Λ)⁻¹ =
      1 + (Λᵀ * Λ)⁻¹ * Λᵀ * Ψ * Λ * (Λᵀ * Λ)⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    congr 1
    calc (Λᵀ * Λ)⁻¹ * Λᵀ * (Λ * Λᵀ) * Λ * (Λᵀ * Λ)⁻¹
        = ((Λᵀ * Λ)⁻¹ * (Λᵀ * Λ)) * ((Λᵀ * Λ) * (Λᵀ * Λ)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hu, mul_nonsing_inv _ hu, Matrix.one_mul]
  have h2 : ((Λᵀ * Λ)⁻¹ * Λᵀ) *ᵥ (Λ *ᵥ β) = β := by
    rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, one_mulVec]
  rw [h1, h2]

end Hansen.MultivariateRegression
