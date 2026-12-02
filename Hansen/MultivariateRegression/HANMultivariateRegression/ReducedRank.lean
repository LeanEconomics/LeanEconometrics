/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.MinMax
import EMFMatrixAlgebra.Idempotent
import EMFMatrixAlgebra.Determinant
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Reduced rank regression

Hansen, *Econometrics* (2022), §11.11, pp. 317–320, Theorem 11.7. `Ỹ` (`n × m`) and `X̃`
(`n × k`) are the residual matrices from the multivariate regressions of `Y` and `X` on `Z`;
`G` is `k × r`. Given `G` the Gaussian maximum-likelihood estimators of `A`, `C`, `Σ` are least
squares (Hayashi's `mvr_ml_eq_ols` with the Frisch–Waugh–Lovell theorem), with
`nΣ̂(G) = Ỹ'Ỹ − Ỹ'X̃G(G'X̃'X̃G)⁻¹G'X̃'Ỹ` (`rrS`); the concentrated log-likelihood is
`ℓ̃ₙ(G) = −(nm/2)(log(2π) + 1) − (n/2) log det Σ̂(G)` (`rrLogLik`).

Proved:
* the Theorem A.1.8 step of (11.20):
  `det(nΣ̂(G)) = det(Ỹ'Ỹ) det(G'(X̃'X̃ − X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃)G)/det(G'X̃'X̃G)` (`eq_11_20_det`), with
  `X̃'X̃ − X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃ = X̃'M_Ỹ X̃ ≥ 0` (`rr_sub_eq`);
* **Theorem 11.7**: under the normalisation `G'X̃'X̃G = Iᵣ`, the minimum of `det Σ̂(G)` (the
  maximum of `ℓ̃ₙ`) is `det(Ỹ'Ỹ/n) ∏ⱼ₌₁ʳ (1 − λ̂ⱼ)`, where `λ̂₁ ≥ ⋯` are the generalised eigenvalues
  of `X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃` with respect to `X̃'X̃` (`theorem_11_7_min`); it is attained at the
  generalised eigenvectors of the `r` largest eigenvalues (`theorem_11_7_argmin`); and the
  maximised likelihood is `−(nm/2)(log(2π) + 1) − (n/2) log det(Ỹ'Ỹ/n) − (n/2)∑ⱼ log(1 − λ̂ⱼ)`
  (`theorem_11_7_loglik`), with each `λ̂ⱼ < 1` when `X̃'M_Ỹ X̃ > 0` (`rr_genEig_lt_one`).

The book's constant `(m/2)(n log(2π) − 1)` (and `log det(Ỹ'Ỹ)` for `log det Σ̂`) is misprinted;
the correct constant is in `rrLogLik` (`theorem_11_7_printed_const_false`, corrections).
-/

namespace Hansen.MultivariateRegression

open Matrix Econometrics.MatrixAlgebra

variable {n p k : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype k]
  [DecidableEq k]

/-- `nΣ̂(G) = Ỹ'Ỹ − Ỹ'X̃G(G'X̃'X̃G)⁻¹G'X̃'Ỹ` (Hansen, p. 318). -/
noncomputable def rrS {r : ℕ} (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (G : Matrix k (Fin r) ℝ) :
    Matrix p p ℝ :=
  Ytᵀ * Yt - Ytᵀ * Xt * G * (Gᵀ * (Xtᵀ * Xt) * G)⁻¹ * (Gᵀ * (Xtᵀ * Yt))

/-- `X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃`. -/
noncomputable def rrA (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) : Matrix k k ℝ :=
  Xtᵀ * Yt * (Ytᵀ * Yt)⁻¹ * (Ytᵀ * Xt)

/-- Hansen, p. 318: the concentrated log-likelihood
`ℓ̃ₙ(G) = −(nm/2)(log(2π) + 1) − (n/2) log det Σ̂(G)`. -/
noncomputable def rrLogLik {r : ℕ} (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ)
    (G : Matrix k (Fin r) ℝ) : ℝ :=
  -((Fintype.card n : ℝ) * Fintype.card p / 2) * (Real.log (2 * Real.pi) + 1) -
    (Fintype.card n : ℝ) / 2 * Real.log (((Fintype.card n : ℝ)⁻¹ • rrS Xt Yt G).det)

omit [DecidableEq n] [Fintype k] [DecidableEq k] in
/-- `X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃` is symmetric. -/
theorem rr_A_isHermitian (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) : (rrA Xt Yt).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp only [rrA, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]

omit [Fintype k] [DecidableEq k] in
/-- `X̃'X̃ − X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃ = X̃'M_Ỹ X̃`, positive semidefinite, and `X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃` is
symmetric. -/
theorem rr_sub_eq [Finite k] (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (hY : (Ytᵀ * Yt).det ≠ 0) :
    Xtᵀ * Xt - rrA Xt Yt = Xtᵀ * annMat Yt * Xt ∧ (Xtᵀ * Xt - rrA Xt Yt).PosSemidef ∧
      (rrA Xt Yt).IsHermitian := by
  have e : Xtᵀ * Xt - rrA Xt Yt = Xtᵀ * annMat Yt * Xt := by
    simp only [rrA, annMat, projMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  refine ⟨e, ?_, ?_⟩
  · rw [e]
    have h := (idem_projMat_annMat_posSemidef Yt hY).2.conjTranspose_mul_mul_same Xt
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [rrA, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq k] in
/-- **Hansen, (11.20)** (p. 318), the Theorem A.1.8 step:
`det(Ỹ'Ỹ − Ỹ'X̃G(G'X̃'X̃G)⁻¹G'X̃'Ỹ) =
det(Ỹ'Ỹ) det(G'(X̃'X̃ − X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃)G)/det(G'X̃'X̃G)`. -/
theorem eq_11_20_det {r : ℕ} (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (G : Matrix k (Fin r) ℝ)
    (hY : (Ytᵀ * Yt).det ≠ 0) (hG : (Gᵀ * (Xtᵀ * Xt) * G).det ≠ 0) :
    (rrS Xt Yt G).det =
      (Ytᵀ * Yt).det / (Gᵀ * (Xtᵀ * Xt) * G).det * (Gᵀ * (Xtᵀ * Xt - rrA Xt Yt) * G).det := by
  have h := theorem_A_1_8 (Ytᵀ * Yt) (Ytᵀ * Xt * G) (Gᵀ * (Xtᵀ * Yt)) (Gᵀ * (Xtᵀ * Xt) * G)
    hY hG
  have e : Gᵀ * (Xtᵀ * Xt - rrA Xt Yt) * G =
      Gᵀ * (Xtᵀ * Xt) * G - Gᵀ * (Xtᵀ * Yt) * (Ytᵀ * Yt)⁻¹ * (Ytᵀ * Xt * G) := by
    simp only [rrA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [rrS, h, e]

omit [DecidableEq n] [DecidableEq k] in
/-- Under the normalisation `G'X̃'X̃G = Iᵣ`, `det(nΣ̂(G)) = det(Ỹ'Ỹ) det(G'(X̃'X̃ − A)G)`. -/
theorem rr_det_normalised {r : ℕ} (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ)
    (G : Matrix k (Fin r) ℝ) (hY : (Ytᵀ * Yt).det ≠ 0) (hG : Gᵀ * (Xtᵀ * Xt) * G = 1) :
    (rrS Xt Yt G).det = (Ytᵀ * Yt).det * (Gᵀ * (Xtᵀ * Xt - rrA Xt Yt) * G).det := by
  rw [eq_11_20_det Xt Yt G hY (by rw [hG, det_one]; exact one_ne_zero), hG, det_one, div_one]

omit [DecidableEq n] in
/-- **Hansen, Theorem 11.7** (p. 320), the minimisation: if `X̃'X̃ > 0` and `Ỹ'Ỹ` is nonsingular,
then over `G` with `G'X̃'X̃G = Iᵣ` (`r ≤ k`) the least value of `det(nΣ̂(G))` is
`det(Ỹ'Ỹ)∏ⱼ₌₁ʳ(1 − λ̂ⱼ)`, `λ̂₁ ≥ ⋯ ≥ λ̂ₖ` the generalised eigenvalues of `X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃` with
respect to `X̃'X̃`. -/
theorem theorem_11_7_min (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (hX : (Xtᵀ * Xt).PosDef)
    (hY : (Ytᵀ * Yt).det ≠ 0) {r : ℕ} (hr : r ≤ Fintype.card k) :
    IsLeast {q | ∃ G : Matrix k (Fin r) ℝ, Gᵀ * (Xtᵀ * Xt) * G = 1 ∧ q = (rrS Xt Yt G).det}
      ((Ytᵀ * Yt).det * ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
        (1 - genEig hX (rr_A_isHermitian Xt Yt) j)) := by
  classical
  obtain ⟨-, hpsd, hA⟩ := rr_sub_eq Xt Yt hY
  obtain ⟨⟨G0, hG0, hq0⟩, hmin⟩ := (minmax_gen_det_one_sub hX hA hpsd hr).2
  refine ⟨⟨G0, hG0, by rw [rr_det_normalised Xt Yt G0 hY hG0, ← hq0]⟩, ?_⟩
  rintro q ⟨G, hG, rfl⟩
  rw [rr_det_normalised Xt Yt G hY hG]
  have hYpos : 0 ≤ (Ytᵀ * Yt).det := by
    have h := posSemidef_conjTranspose_mul_self Yt
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.det_nonneg
  exact mul_le_mul_of_nonneg_left (hmin ⟨G, hG, rfl⟩) hYpos

omit [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [DecidableEq k] in
/-- `(V e)'M(V e) = (V'MV)ₑₑ` for a column selection `e`. -/
theorem rr_submatrix_sandwich {r : ℕ} (V M : Matrix k k ℝ) (e : Fin r → k) :
    (V.submatrix id e)ᵀ * M * V.submatrix id e = (Vᵀ * M * V).submatrix e e := by
  ext i j
  simp only [mul_apply, transpose_apply, submatrix_apply, id]

omit [DecidableEq n] in
/-- **Hansen, Theorem 11.7** (p. 320), the argmin: the generalised eigenvectors `v₁, …, vᵣ` of
`X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃` with respect to `X̃'X̃` for the `r` largest eigenvalues satisfy the
normalisation `Ĝ'X̃'X̃Ĝ = Iᵣ` and attain the least value `det(Ỹ'Ỹ)∏ⱼ(1 − λ̂ⱼ)` of `det(nΣ̂(G))`. -/
theorem theorem_11_7_argmin (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (hX : (Xtᵀ * Xt).PosDef)
    (hY : (Ytᵀ * Yt).det ≠ 0) {r : ℕ} (hr : r ≤ Fintype.card k) :
    let Ghat := (genVecMat hX (rr_A_isHermitian Xt Yt)).submatrix id
      (fun j : Fin r => eigenIdx k (Fin.castLE hr j))
    Ghatᵀ * (Xtᵀ * Xt) * Ghat = 1 ∧
      (rrS Xt Yt Ghat).det = (Ytᵀ * Yt).det * ∏ j ∈ Finset.univ.filter
        (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
          (1 - genEig hX (rr_A_isHermitian Xt Yt) j) := by
  classical
  intro Ghat
  set hA := (rr_A_isHermitian Xt Yt)
  set V := genVecMat hX hA
  set e : Fin r → k := fun j => eigenIdx k (Fin.castLE hr j)
  have he : Function.Injective e :=
    (eigenIdx k).injective.comp (Fin.castLE_injective hr)
  have hinj' : ∀ i j : Fin r, eigenIdx k (Fin.castLE hr i) = eigenIdx k (Fin.castLE hr j) ↔
      i = j := fun i j => he.eq_iff
  have hC := geneig_genC_isHermitian hX hA
  obtain ⟨hAV, hVBV⟩ := geneig_reduction hX hA
  have hB1 : Ghatᵀ * (Xtᵀ * Xt) * Ghat = 1 := by
    rw [rr_submatrix_sandwich, hVBV]
    ext i j
    simp only [submatrix_apply, one_apply, hinj']
  have hVAV : Vᵀ * rrA Xt Yt * V = diagonal hC.eigenvalues := by
    rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVBV, Matrix.one_mul]
  have hA1 : Ghatᵀ * rrA Xt Yt * Ghat =
      diagonal fun j : Fin r => genEig hX hA (Fin.castLE hr j) := by
    rw [rr_submatrix_sandwich, hVAV]
    ext i j
    simp only [submatrix_apply, diagonal_apply, hinj']
    by_cases h : i = j
    · subst h; simp only [ite_true]; exact (eigen_eigenvalues_eigenIdx hC _).1
    · simp only [h, ite_false]
  refine ⟨hB1, ?_⟩
  rw [rr_det_normalised Xt Yt Ghat hY hB1, Matrix.mul_sub, Matrix.sub_mul, hB1, hA1,
    extrema_filter_lt_eq_map hr, Finset.prod_map]
  congr 1
  rw [show (1 : Matrix (Fin r) (Fin r) ℝ) - diagonal (fun j => genEig hX hA (Fin.castLE hr j)) =
    diagonal (fun j => 1 - genEig hX hA (Fin.castLE hr j)) by
      rw [← diagonal_one, diagonal_sub], det_diagonal]
  rfl

omit [DecidableEq n] in
/-- When `X̃'M_Ỹ X̃ = X̃'X̃ − X̃'Ỹ(Ỹ'Ỹ)⁻¹Ỹ'X̃` is positive definite, every generalised eigenvalue
`λ̂ⱼ < 1`. -/
theorem rr_genEig_lt_one (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ) (hX : (Xtᵀ * Xt).PosDef)
    (hBA : (Xtᵀ * Xt - rrA Xt Yt).PosDef)
    (j : Fin (Fintype.card k)) : genEig hX (rr_A_isHermitian Xt Yt) j < 1 := by
  classical
  set hA := (rr_A_isHermitian Xt Yt)
  have hC := geneig_genC_isHermitian hX hA
  obtain ⟨hSt, -, hTBT, hSu⟩ := geneig_sqrt_facts hX
  set T := (psdSqrt hX.isHermitian)⁻¹
  have hTt : Tᵀ = T := by rw [transpose_nonsing_inv, hSt]
  have hTinj : Function.Injective T.mulVec := by
    have hTu : IsUnit T := (isUnit_iff_isUnit_det _).mpr (by
      rw [det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hSu.ne_zero))
    exact mulVec_injective_iff_isUnit.mpr hTu
  have hpd : (1 - genC hX (rrA Xt Yt)).PosDef := by
    have h := hBA.conjTranspose_mul_mul_same hTinj
    rw [conjTranspose_eq_transpose_of_trivial, hTt, Matrix.mul_sub, Matrix.sub_mul, hTBT] at h
    exact h
  have hk : 0 < Fintype.card k := Fin.pos j
  obtain ⟨-, -, hx1, hxq⟩ := extrema_rayleigh_max hC hk
  have hpos := hpd.dotProduct_mulVec_pos (x := eigenVec hC ⟨0, hk⟩) (by
    intro h0; rw [h0, dotProduct_zero] at hx1; exact zero_ne_one hx1)
  simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, hx1, hxq] at hpos
  have hle : hC.eigenvalues₀ j ≤ hC.eigenvalues₀ ⟨0, hk⟩ :=
    hC.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  change hC.eigenvalues₀ j < 1
  linarith

omit [DecidableEq n] [DecidableEq k] in
/-- `det(G'(X̃'X̃ − A)G) > 0` for `G'X̃'X̃G = I` when `X̃'X̃ − A > 0`. -/
theorem rr_det_pos {r : ℕ} (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ)
    (hBA : (Xtᵀ * Xt - rrA Xt Yt).PosDef) (G : Matrix k (Fin r) ℝ)
    (hG : Gᵀ * (Xtᵀ * Xt) * G = 1) : 0 < (Gᵀ * (Xtᵀ * Xt - rrA Xt Yt) * G).det := by
  have hinj : Function.Injective G.mulVec := by
    intro x y hxy
    have := congrArg (fun v => (Gᵀ * (Xtᵀ * Xt)) *ᵥ v) hxy
    simp only [mulVec_mulVec, hG, one_mulVec] at this
    exact this
  have h := hBA.conjTranspose_mul_mul_same hinj
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.det_pos

omit [DecidableEq n] in
/-- **Hansen, Theorem 11.7** (p. 320), the maximised likelihood: if `X̃'X̃ > 0`, `Ỹ'Ỹ > 0` and
`X̃'M_Ỹ X̃ > 0`, the greatest value of `ℓ̃ₙ(G)` over `G'X̃'X̃G = Iᵣ` is
`−(nm/2)(log(2π) + 1) − (n/2) log det(Ỹ'Ỹ/n) − (n/2)∑ⱼ₌₁ʳ log(1 − λ̂ⱼ)`. -/
theorem theorem_11_7_loglik [Nonempty n] (Xt : Matrix n k ℝ) (Yt : Matrix n p ℝ)
    (hX : (Xtᵀ * Xt).PosDef) (hY : (Ytᵀ * Yt).PosDef) (hBA : (Xtᵀ * Xt - rrA Xt Yt).PosDef)
    {r : ℕ} (hr : r ≤ Fintype.card k) :
    IsGreatest {v | ∃ G : Matrix k (Fin r) ℝ, Gᵀ * (Xtᵀ * Xt) * G = 1 ∧ v = rrLogLik Xt Yt G}
      (-((Fintype.card n : ℝ) * Fintype.card p / 2) * (Real.log (2 * Real.pi) + 1) -
        (Fintype.card n : ℝ) / 2 * Real.log (((Fintype.card n : ℝ)⁻¹ • (Ytᵀ * Yt)).det) -
        (Fintype.card n : ℝ) / 2 * ∑ j ∈ Finset.univ.filter
          (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
            Real.log (1 - genEig hX (rr_A_isHermitian Xt Yt) j)) := by
  classical
  set hYd := hY.det_pos.ne'
  set hA := (rr_A_isHermitian Xt Yt)
  set c : ℝ := (Fintype.card n : ℝ)⁻¹ ^ Fintype.card p
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hc : 0 < c := pow_pos (inv_pos.mpr hn) _
  set P := ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
    (1 - genEig hX hA j)
  have hfac : ∀ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
      0 < 1 - genEig hX hA j := fun j _ => sub_pos.mpr (rr_genEig_lt_one Xt Yt hX hBA j)
  have hP : 0 < P := Finset.prod_pos hfac
  have hval : ∀ G : Matrix k (Fin r) ℝ, Gᵀ * (Xtᵀ * Xt) * G = 1 →
      rrLogLik Xt Yt G = -((Fintype.card n : ℝ) * Fintype.card p / 2) *
        (Real.log (2 * Real.pi) + 1) - (Fintype.card n : ℝ) / 2 *
          (Real.log (c * (Ytᵀ * Yt).det) + Real.log (Gᵀ * (Xtᵀ * Xt - rrA Xt Yt) * G).det) := by
    intro G hG
    rw [rrLogLik, det_smul, rr_det_normalised Xt Yt G hYd hG, ← mul_assoc,
      Real.log_mul (mul_pos hc hY.det_pos).ne' (rr_det_pos Xt Yt hBA G hG).ne']
  have htarget : Real.log (((Fintype.card n : ℝ)⁻¹ • (Ytᵀ * Yt)).det) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < r),
        Real.log (1 - genEig hX hA j) = Real.log (c * (Ytᵀ * Yt).det) + Real.log P := by
    rw [det_smul, Real.log_prod (fun j hj => (hfac j hj).ne')]
  obtain ⟨hG1, hdet⟩ := theorem_11_7_argmin Xt Yt hX hYd hr
  set Ghat := (genVecMat hX hA).submatrix id (fun j : Fin r => eigenIdx k (Fin.castLE hr j))
  have hGP : (Ghatᵀ * (Xtᵀ * Xt - rrA Xt Yt) * Ghat).det = P := by
    have h := rr_det_normalised Xt Yt Ghat hYd hG1
    rw [hdet] at h
    exact (mul_left_cancel₀ hY.det_pos.ne' h).symm
  refine ⟨⟨Ghat, hG1, ?_⟩, ?_⟩
  · rw [hval Ghat hG1, hGP, sub_sub, ← mul_add, htarget]
  · rintro v ⟨G, hG, rfl⟩
    rw [hval G hG, sub_sub, ← mul_add, htarget]
    have hmin := (minmax_gen_det_one_sub hX hA (rr_sub_eq Xt Yt hYd).2.1 hr).2.2 ⟨G, hG, rfl⟩
    have hlog := Real.log_le_log hP hmin
    have : (0 : ℝ) ≤ Fintype.card n / 2 := by positivity
    nlinarith

/-- **Hansen, Theorem 11.7, printed constant refuted** (p. 318, p. 320): Hansen writes the
constant of the concentrated log-likelihood as `(m/2)(n log(2π) − 1)`; the Gaussian
log-likelihood maximised over `Σ` has constant `−(nm/2)(log(2π) + 1)` (`rrLogLik`). They differ
already at `n = m = 1`. -/
theorem theorem_11_7_printed_const_false :
    ¬ ∀ nn mm : ℝ, mm / 2 * (nn * Real.log (2 * Real.pi) - 1) =
      -(nn * mm / 2) * (Real.log (2 * Real.pi) + 1) := by
  intro h
  have h1 := h 1 1
  have hpos : 0 < Real.log (2 * Real.pi) :=
    Real.log_pos (by nlinarith [Real.two_le_pi])
  linarith

end Hansen.MultivariateRegression
