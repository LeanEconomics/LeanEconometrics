/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANPanelData.FixedEffects
import HAYPanelData.GMMInterpretation
import Mathlib.Analysis.Matrix.Order

/-!
# First differencing and forward orthogonal deviations

Hansen, *Econometrics* (2022), §17.10, pp. 612–613, §17.43, pp. 649–650, and Exercise 17.6.

Individual `i` is observed in the `Tᵢ = nᵢ + 1` periods `Fin (nᵢ + 1)`. The `(Tᵢ − 1) × Tᵢ`
differencing operator `Dᵢ` (`difD`) is the transpose of Hayashi's first-difference matrix
(`firstDiff`, Hayashi Ch 5, Analytical Exercise 2), so Hayashi's facts `Dᵢ1ᵢ = 0`, `DᵢDᵢ'`
nonsingular (`exercise_5_2_a_diff`) and `C(C'C)⁻¹C' = Q` (`exercise_5_2_11`) apply.

Proved:
* `(DᵢYᵢ)ₜ = Yᵢ,ₜ₊₁ − Yᵢₜ` (`dif_D_mulVec`); **(17.29)** differencing eliminates `uᵢ`
  (`eq_17_29`); **(17.30)** the three forms of the differenced estimator `β̂_Δ` (`difEst`,
  `eq_17_30`); **(17.31)** `H = DᵢDᵢ'` is tridiagonal with `2` on and `−1` next to the
  diagonal (`eq_17_31`); with serially uncorrelated homoskedastic errors `var(Δεᵢ) = σ²H`
  (`dif_var`);
* `Mᵢ = Dᵢ'(DᵢDᵢ')⁻¹Dᵢ` is the within operator (`dif_M_eq`), so GLS on the differenced
  equation with `H` is the fixed-effects estimator (`dif_gls_eq_fe`); more generally, for any
  transformation `Cᵢ` (`(Tᵢ − 1) × Tᵢ`, `Cᵢ1ᵢ = 0`, full row rank), GLS after it is the
  fixed-effects estimator (`dif_proj`, `dif_gls_any`, `dif_gls_any_gls`), and under i.i.d.
  errors the fixed-effects estimator is Gauss–Markov efficient relative to least squares after
  any such transformation (`dif_fe_efficient`, Hayashi's Proposition 1.7(c)), in particular
  relative to `β̂_Δ` (`dif_fe_efficient_diff`; non-vacuity `dif_instance`);
* **Exercise 17.6**: for `T = 2`, `β̂_Δ = β̂_fe` (`exercise_17_6`);
* §17.43: the forward orthogonal deviations operator `Aᵢ` (17.111) (`difA`) satisfies
  `Aᵢ1ᵢ = 0`, `AᵢAᵢ' = I`, `Aᵢ'Aᵢ = Mᵢ` (`dif_fod_one`, `dif_fod_orth`, `dif_fod_M`), so
  the transformed errors have variance `σ²I` (`dif_fod_var`, (17.112)).
-/

namespace Hansen.PanelData

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS
  Hayashi.PanelData

variable {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*} [∀ i, Fintype (τ i)]
  [∀ i, DecidableEq (τ i)] {k : Type*} [Fintype k] [DecidableEq k]
  {κ : N → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Transformations that eliminate the individual effect -/

/-- Hansen, §17.10, p. 613: if `C` (rows `κ`, columns `ι`) satisfies `C1 = 0`, has full row
rank and `card κ + 1 = card ι`, then `C'(CC')⁻¹C = M`, the within operator (Hayashi's (11),
`exercise_5_2_11`, applied to `C'`). -/
theorem dif_proj {ι κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ'] [DecidableEq κ']
    (C : Matrix κ' ι ℝ) (h1 : C *ᵥ (fun _ => (1 : ℝ)) = 0) (hC : (C * Cᵀ).det ≠ 0)
    (hcard : Fintype.card κ' + 1 = Fintype.card ι) :
    Cᵀ * (C * Cᵀ)⁻¹ * C = withinQ ι := by
  have h := exercise_5_2_11 Cᵀ (by rwa [transpose_transpose]) (by rwa [transpose_transpose])
    hcard
  rwa [projMat, transpose_transpose] at h

omit [∀ i, DecidableEq (κ i)] [∀ i, DecidableEq (τ i)] [∀ i, Fintype (κ i)] in
/-- A rectangular block-diagonal matrix acts block by block on a stacked vector. -/
theorem dif_blk_mulVec_stack (C : ∀ i, Matrix (κ i) (τ i) ℝ) (y : ∀ i, τ i → ℝ) :
    blockDiagonal' C *ᵥ pnlStackV y = pnlStackV (fun i => C i *ᵥ y i) := by
  ext ⟨i, t⟩
  simp only [Matrix.mulVec, dotProduct, pnlStackV, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun s _ => by
    rw [blockDiagonal'_apply_ne C t s (Ne.symm hj), zero_mul]) (by simp)]
  simp only [blockDiagonal'_apply_eq]

omit [DecidableEq N] in
/-- Hansen, §17.10, p. 613: for transformations `Cᵢ` with `Cᵢ1ᵢ = 0`, full row rank and
`Tᵢ − 1` rows, GLS on the transformed equation `CᵢYᵢ = CᵢXᵢβ + Cᵢεᵢ` with weight
`(CᵢCᵢ')⁻¹`, `(Σ(CᵢXᵢ)'(CᵢCᵢ')⁻¹CᵢXᵢ)⁻¹Σ(CᵢXᵢ)'(CᵢCᵢ')⁻¹CᵢYᵢ`, is the fixed-effects
estimator. -/
theorem dif_gls_any (C : ∀ i, Matrix (κ i) (τ i) ℝ) (h1 : ∀ i, C i *ᵥ (fun _ => (1 : ℝ)) = 0)
    (hC : ∀ i, (C i * (C i)ᵀ).det ≠ 0)
    (hcard : ∀ i, Fintype.card (κ i) + 1 = Fintype.card (τ i)) (X : ∀ i, Matrix (τ i) k ℝ)
    (y : ∀ i, τ i → ℝ) :
    (∑ i, (C i * X i)ᵀ * (C i * (C i)ᵀ)⁻¹ * (C i * X i))⁻¹ *ᵥ
        ∑ i, ((C i * X i)ᵀ * (C i * (C i)ᵀ)⁻¹) *ᵥ (C i *ᵥ y i) = pnlFE X y := by
  have hM := fun i => dif_proj (C i) (h1 i) (hC i) (hcard i)
  have e1 : ∀ i, (C i * X i)ᵀ * (C i * (C i)ᵀ)⁻¹ * (C i * X i) =
      (X i)ᵀ * withinQ (τ i) * X i := fun i => by
    rw [← hM i, transpose_mul]
    simp only [Matrix.mul_assoc]
  have e2 : ∀ i, ((C i * X i)ᵀ * (C i * (C i)ᵀ)⁻¹) *ᵥ (C i *ᵥ y i) =
      (X i)ᵀ *ᵥ (withinQ (τ i) *ᵥ y i) := fun i => by
    rw [← hM i, transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  simp only [e1, e2, pnlFE]

/-- Hansen, §17.10, p. 613: the same statement with Hayashi's GLS estimator on the stacked
transformed data, `V = diag{CᵢCᵢ'}`. -/
theorem dif_gls_any_gls (C : ∀ i, Matrix (κ i) (τ i) ℝ)
    (h1 : ∀ i, C i *ᵥ (fun _ => (1 : ℝ)) = 0) (hC : ∀ i, (C i * (C i)ᵀ).det ≠ 0)
    (hcard : ∀ i, Fintype.card (κ i) + 1 = Fintype.card (τ i)) (X : ∀ i, Matrix (τ i) k ℝ)
    (y : ∀ i, τ i → ℝ) :
    glsCoef (pnlStack fun i => C i * X i) (blockDiagonal' fun i => C i * (C i)ᵀ)
      (pnlStackV fun i => C i *ᵥ y i) = pnlFE X y := by
  rw [glsCoef, pnl_blk_inv _ hC, pnl_stack_gram_blk, pnl_stack_mulVec_blk]
  exact dif_gls_any C h1 hC hcard X y

omit [∀ i, DecidableEq (τ i)] [DecidableEq k] [∀ i, Fintype (κ i)]
  [∀ i, DecidableEq (κ i)] in
/-- The transformed data of the fixed-effects model: `CᵢYᵢ = CᵢXᵢβ + Cᵢεᵢ` stacked, i.e.
`(diag Cᵢ)Y = (CX)β + (diag Cᵢ)ε` when `Cᵢ1ᵢ = 0`. -/
theorem dif_model (C : ∀ i, Matrix (κ i) (τ i) ℝ) (h1 : ∀ i, C i *ᵥ (fun _ => (1 : ℝ)) = 0)
    (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (u : N → ℝ) (e : (Σ i, τ i) → ℝ) :
    pnlStackV (fun i => C i *ᵥ fxeModel X β u e i) =
      (pnlStack fun i => C i * X i) *ᵥ β + blockDiagonal' C *ᵥ e := by
  have he : e = pnlStackV (fun i t => e ⟨i, t⟩) := rfl
  rw [pnl_stack_mulVec_right, he, dif_blk_mulVec_stack]
  ext ⟨i, t⟩
  have hu : C i *ᵥ (fun _ => u i) = 0 := by
    rw [show (fun _ => u i) = u i • (fun _ : τ i => (1 : ℝ)) by funext; simp,
      Matrix.mulVec_smul, h1 i, smul_zero]
  simp only [pnlStackV, fxeModel, Matrix.mulVec_add, hu, add_zero, Pi.add_apply,
    Matrix.mulVec_mulVec]

/-- The stacked transformed error `(diag Cᵢ)ε` of i.i.d. errors has mean zero and variance
`σ²·diag{CᵢCᵢ'}`, positive definite when every `CᵢCᵢ'` is nonsingular. -/
theorem dif_errorMoments {P : Measure Ω} [IsProbabilityMeasure P]
    (C : ∀ i, Matrix (κ i) (τ i) ℝ) (hC : ∀ i, (C i * (C i)ᵀ).det ≠ 0)
    {ε : Ω → (Σ i, τ i) → ℝ} {σ2 : ℝ} (hε : ErrorMoments (Σ i, τ i) P ε σ2 1) :
    ErrorMoments (Σ i, κ i) P (fun ω => blockDiagonal' C *ᵥ ε ω) σ2
      (blockDiagonal' fun i => C i * (C i)ᵀ) where
  memLp c := by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun d _ => (hε.memLp d).const_mul _
  mean_zero c := by
    have h := moments_meanVec_affine (fun d => (hε.memLp d).integrable one_le_two) 0
      (blockDiagonal' C)
    rw [show meanVec P ε = 0 from funext hε.mean_zero, Matrix.mulVec_zero, add_zero] at h
    have := congrFun h c
    simpa [meanVec] using this
  var_eq := by
    have h := moments_varMat_affine hε.memLp 0 (blockDiagonal' C)
    simp only [zero_add] at h
    rw [h, hε.var_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      blockDiagonal'_transpose, ← blockDiagonal'_mul]
  σ2_pos := hε.σ2_pos
  posDef := by
    have hps : (blockDiagonal' fun i => C i * (C i)ᵀ).PosSemidef := by
      rw [blockDiagonal'_mul, ← blockDiagonal'_transpose]
      have := posSemidef_self_mul_conjTranspose (blockDiagonal' C)
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    refine hps.posDef_iff_det_ne_zero.2 (Matrix.isUnit_det_of_right_inverse
      (B := blockDiagonal' fun i => (C i * (C i)ᵀ)⁻¹) ?_).ne_zero
    rw [← blockDiagonal'_mul]
    have : (fun i => C i * (C i)ᵀ * (C i * (C i)ᵀ)⁻¹) = fun _ => 1 :=
      funext fun i => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hC i))
    rw [this]
    exact blockDiagonal'_one

/-- Hansen, §17.10, p. 613: under i.i.d. errors (`var ε = σ²I_n`) the fixed-effects estimator
is Gauss–Markov efficient in the class of least-squares estimators applied after a
transformation `Cᵢ` that eliminates the fixed effect: `var(β̂_C) − var(β̂_fe) ≥ 0`, where
`β̂_C` is least squares of `CᵢYᵢ` on `CᵢXᵢ`. The proof: GLS after `Cᵢ` is `β̂_fe`
(`dif_gls_any_gls`), and Hayashi's Proposition 1.7(c) (`prop_1_7_c`). -/
theorem dif_fe_efficient {P : Measure Ω} [IsProbabilityMeasure P]
    (C : ∀ i, Matrix (κ i) (τ i) ℝ) (h1 : ∀ i, C i *ᵥ (fun _ => (1 : ℝ)) = 0)
    (hC : ∀ i, (C i * (C i)ᵀ).det ≠ 0)
    (hcard : ∀ i, Fintype.card (κ i) + 1 = Fintype.card (τ i)) (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : (∑ i, (C i * X i)ᵀ * (C i * X i)).det ≠ 0) (β : k → ℝ) (u : Ω → N → ℝ)
    {ε : Ω → (Σ i, τ i) → ℝ} {σ2 : ℝ} (hε : ErrorMoments (Σ i, τ i) P ε σ2 1) :
    (varMat P (fun ω => olsCoef (pnlStack fun i => C i * X i)
        (pnlStackV fun i => C i *ᵥ fxeModel X β (u ω) (ε ω) i)) -
      varMat P (fun ω => pnlFE X (fxeModel X β (u ω) (ε ω)))).PosSemidef := by
  classical
  set Xs := pnlStack fun i => C i * X i with hXs_def
  have hXs : (Xsᵀ * Xs).det ≠ 0 := by rwa [hXs_def, pnl_stack_gram]
  have hes := dif_errorMoments C hC hε
  have hfe : ∀ ω, pnlFE X (fxeModel X β (u ω) (ε ω)) =
      glsCoef Xs (blockDiagonal' fun i => C i * (C i)ᵀ)
        (Xs *ᵥ β + blockDiagonal' C *ᵥ ε ω) := fun ω => by
    rw [← dif_model C h1 X β (u ω) (ε ω), dif_gls_any_gls C h1 hC hcard]
  have hols : ∀ b : k → ℝ, (fun ω => ((Xsᵀ * Xs)⁻¹ * Xsᵀ) *ᵥ
      (Xs *ᵥ b + blockDiagonal' C *ᵥ ε ω)) =
      fun ω => olsCoef Xs (Xs *ᵥ b + blockDiagonal' C *ᵥ ε ω) := fun b => by
    funext ω
    rw [olsCoef, Matrix.mulVec_mulVec]
  have hint := fun c => (hes.memLp c).integrable one_le_two
  have h := prop_1_7_c Xs hXs hes ((Xsᵀ * Xs)⁻¹ * Xsᵀ)
    (fun b => by rw [hols b]; exact prop_1_1_a _ hXs b hint hes.mean_zero) β
  rw [hols β] at h
  simp only [dif_model C h1, hfe]
  exact h

/-! ### First differences (§17.10) -/

/-- Hansen, §17.10, p. 612: the `(T − 1) × T` differencing operator `D` (here `T = n + 1`), with
rows `(0, …, −1, 1, …, 0)`; it is the transpose of Hayashi's `firstDiff`. -/
def difD (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ := (firstDiff n)ᵀ

/-- Hansen, §17.10, p. 612: `(DY)ₜ = ΔYₜ₊₁ = Yₜ₊₁ − Yₜ`. -/
theorem dif_D_mulVec (n : ℕ) (y : Fin (n + 1) → ℝ) (j : Fin n) :
    (difD n *ᵥ y) j = y j.succ - y j.castSucc := by
  simp [difD, firstDiff, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- `D1 = 0` and `DD'` is nonsingular (Hayashi's Analytical Exercise 2(a),
`exercise_5_2_a_diff`). -/
theorem dif_D_one (n : ℕ) :
    difD n *ᵥ (fun _ => (1 : ℝ)) = 0 ∧ (difD n * (difD n)ᵀ).det ≠ 0 := by
  obtain ⟨h1, h2⟩ := exercise_5_2_a_diff n
  refine ⟨h2, ?_⟩
  rwa [difD, transpose_transpose]

omit [DecidableEq k] in
/-- Hansen, **(17.29)**, p. 612: differencing `Yᵢ = Xᵢβ + 1ᵢuᵢ + εᵢ` gives
`ΔYᵢ = ΔXᵢβ + Δεᵢ`; the individual effect `uᵢ` is eliminated. -/
theorem eq_17_29 (n : ℕ) (X : Matrix (Fin (n + 1)) k ℝ) (β : k → ℝ) (u : ℝ)
    (ε : Fin (n + 1) → ℝ) :
    difD n *ᵥ (X *ᵥ β + (fun _ => u) + ε) = (difD n * X) *ᵥ β + difD n *ᵥ ε := by
  have hu : difD n *ᵥ (fun _ => u) = 0 := by
    rw [show (fun _ => u) = u • (fun _ : Fin (n + 1) => (1 : ℝ)) by funext; simp,
      Matrix.mulVec_smul, (dif_D_one n).1, smul_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, hu, add_zero, Matrix.mulVec_mulVec]

/-- Hansen, **(17.30)**, p. 612: the differenced estimator
`β̂_Δ = (ΣΔXᵢ'ΔXᵢ)⁻¹ΣΔXᵢ'ΔYᵢ`, `ΔXᵢ = DᵢXᵢ`, for individuals observed in `Tᵢ = nᵢ + 1`
periods. -/
noncomputable def difEst (T : N → ℕ) (X : ∀ i, Matrix (Fin (T i + 1)) k ℝ)
    (y : ∀ i, Fin (T i + 1) → ℝ) : k → ℝ :=
  (∑ i, (difD (T i) * X i)ᵀ * (difD (T i) * X i))⁻¹ *ᵥ
    ∑ i, (difD (T i) * X i)ᵀ *ᵥ (difD (T i) *ᵥ y i)

omit [DecidableEq N] in
/-- Hansen, **(17.30)**, p. 612: `β̂_Δ` is least squares of the stacked `ΔY` on the stacked `ΔX`
(sums over `t ≥ 2`), and `β̂_Δ = (ΣXᵢ'Dᵢ'DᵢXᵢ)⁻¹ΣXᵢ'Dᵢ'DᵢYᵢ`. -/
theorem eq_17_30 (T : N → ℕ) (X : ∀ i, Matrix (Fin (T i + 1)) k ℝ)
    (y : ∀ i, Fin (T i + 1) → ℝ) :
    difEst T X y = olsCoef (pnlStack fun i => difD (T i) * X i)
        (pnlStackV fun i => difD (T i) *ᵥ y i) ∧
      difEst T X y = (∑ i, (X i)ᵀ * (difD (T i))ᵀ * difD (T i) * X i)⁻¹ *ᵥ
        ∑ i, ((X i)ᵀ * (difD (T i))ᵀ * difD (T i)) *ᵥ y i := by
  refine ⟨by rw [olsCoef, pnl_stack_gram, pnl_stack_mulVec, difEst], ?_⟩
  rw [difEst]
  simp only [transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Hansen, **(17.31)**, p. 613: `H = DD'` has `2` on the diagonal, `−1` on the first
off-diagonals and `0` elsewhere. -/
theorem eq_17_31 (n : ℕ) (i j : Fin n) :
    (difD n * (difD n)ᵀ) i j =
      if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := by
  simp only [difD, transpose_transpose, Matrix.mul_apply, transpose_apply, firstDiff, of_apply,
    sub_mul, mul_sub, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- Hansen, p. 613: if the `εᵢₜ` are serially uncorrelated and homoskedastic
(`var εᵢ = σ²I`), the differenced error `Δεᵢ = Dᵢεᵢ` has variance `σ²H`. -/
theorem dif_var {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) {ε : Ω → Fin (n + 1) → ℝ}
    (hε : ∀ t, MemLp (fun ω => ε ω t) 2 P) {σ2 : ℝ} (hv : varMat P ε = σ2 • 1) :
    varMat P (fun ω => difD n *ᵥ ε ω) = σ2 • (difD n * (difD n)ᵀ) := by
  have h := moments_varMat_affine hε 0 (difD n)
  simp only [zero_add] at h
  rw [h, hv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- Hansen, p. 613: `Mᵢ = Dᵢ'(DᵢDᵢ')⁻¹Dᵢ` is the within transformation matrix. -/
theorem dif_M_eq (n : ℕ) :
    (difD n)ᵀ * (difD n * (difD n)ᵀ)⁻¹ * difD n = withinQ (Fin (n + 1)) :=
  dif_proj (difD n) (dif_D_one n).1 (dif_D_one n).2 (by simp)

/-- Hansen, p. 613: GLS on the differenced equation with `H = DᵢDᵢ'`,
`β̃_Δ = (ΣΔXᵢ'H⁻¹ΔXᵢ)⁻¹ΣΔXᵢ'H⁻¹ΔYᵢ`, equals the fixed-effects estimator; also in Hayashi's
`glsCoef` form on the stacked differences. -/
theorem dif_gls_eq_fe (T : N → ℕ) (X : ∀ i, Matrix (Fin (T i + 1)) k ℝ)
    (y : ∀ i, Fin (T i + 1) → ℝ) :
    (∑ i, (difD (T i) * X i)ᵀ * (difD (T i) * (difD (T i))ᵀ)⁻¹ * (difD (T i) * X i))⁻¹ *ᵥ
        ∑ i, ((difD (T i) * X i)ᵀ * (difD (T i) * (difD (T i))ᵀ)⁻¹) *ᵥ
          (difD (T i) *ᵥ y i) = pnlFE X y ∧
      glsCoef (pnlStack fun i => difD (T i) * X i)
        (blockDiagonal' fun i => difD (T i) * (difD (T i))ᵀ)
        (pnlStackV fun i => difD (T i) *ᵥ y i) = pnlFE X y :=
  ⟨dif_gls_any (fun i => difD (T i)) (fun i => (dif_D_one _).1) (fun i => (dif_D_one _).2)
      (fun i => by simp) X y,
    dif_gls_any_gls (fun i => difD (T i)) (fun i => (dif_D_one _).1)
      (fun i => (dif_D_one _).2) (fun i => by simp) X y⟩

/-- Hansen, p. 613: under i.i.d. errors the fixed-effects estimator is more efficient than the
differenced estimator: `var(β̂_Δ) − var(β̂_fe) ≥ 0`. -/
theorem dif_fe_efficient_diff {P : Measure Ω} [IsProbabilityMeasure P] (T : N → ℕ)
    (X : ∀ i, Matrix (Fin (T i + 1)) k ℝ)
    (hX : (∑ i, (difD (T i) * X i)ᵀ * (difD (T i) * X i)).det ≠ 0) (β : k → ℝ)
    (u : Ω → N → ℝ) {ε : Ω → (Σ i, Fin (T i + 1)) → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments (Σ i, Fin (T i + 1)) P ε σ2 1) :
    (varMat P (fun ω => difEst T X (fxeModel X β (u ω) (ε ω))) -
      varMat P (fun ω => pnlFE X (fxeModel X β (u ω) (ε ω)))).PosSemidef := by
  have h := dif_fe_efficient (fun i => difD (T i)) (fun i => (dif_D_one _).1)
    (fun i => (dif_D_one _).2) (fun i => by simp) X hX β u hε
  simpa only [← (eq_17_30 T X _).1] using h

/-- The regressor `Xₜ = t`, `t = 0, 1`. -/
def difX0 : Matrix (Fin 2) Unit ℝ := Matrix.of fun t _ => ((t : ℕ) : ℝ)

/-- Non-vacuity of `dif_fe_efficient_diff`: one individual, `T = 2`, `Xₜ = t` gives
`ΣΔXᵢ'ΔXᵢ = 1`; i.i.d. Gaussian errors satisfy `ErrorMoments` with `V = I`
(`moments_gaussian`). -/
theorem dif_instance :
    (∑ _i : Unit, (difD 1 * difX0)ᵀ * (difD 1 * difX0)).det ≠ 0 ∧
    ErrorMoments (Σ _i : Unit, Fin 2)
      (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Σ _i : Unit, Fin 2) _ ℝ)))
      (fun x : EuclideanSpace ℝ (Σ _i : Unit, Fin 2) => fun c => x c) 1 1 := by
  refine ⟨?_, moments_gaussian one_pos PosDef.one⟩
  simp [Matrix.det_unique, Matrix.mul_apply, difD, firstDiff, difX0, Fin.sum_univ_two]

/-- `D'D = 2M` when `T = 2`. -/
theorem dif_two : (difD 1)ᵀ * difD 1 = (2 : ℝ) • withinQ (Fin 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [difD, firstDiff, within_Q_apply, Matrix.mul_apply] <;> norm_num

omit [DecidableEq N] in
/-- Hansen, **Exercise 17.6** (p. 651) and p. 613: when `T = 2` the differenced estimator
equals the fixed-effects estimator (for every sample, singular or not). -/
theorem exercise_17_6 (X : N → Matrix (Fin 2) k ℝ) (y : N → Fin 2 → ℝ) :
    difEst (fun _ => 1) X y = pnlFE X y := by
  have e1 : ∀ i, (difD 1 * X i)ᵀ * (difD 1 * X i) =
      (2 : ℝ) • ((X i)ᵀ * withinQ (Fin 2) * X i) := fun i => by
    rw [transpose_mul, show (X i)ᵀ * (difD 1)ᵀ * (difD 1 * X i) =
      (X i)ᵀ * ((difD 1)ᵀ * difD 1) * X i by simp only [Matrix.mul_assoc], dif_two]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have e2 : ∀ i, (difD 1 * X i)ᵀ *ᵥ (difD 1 *ᵥ y i) =
      (2 : ℝ) • ((X i)ᵀ *ᵥ (withinQ (Fin 2) *ᵥ y i)) := fun i => by
    rw [Matrix.mulVec_mulVec, transpose_mul, Matrix.mul_assoc, dif_two, Matrix.mul_smul,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have h := gm_inv_smul_mulVec (c := (2 : ℝ)⁻¹) (inv_ne_zero two_ne_zero)
    (∑ i, (X i)ᵀ * withinQ (Fin 2) * X i) (∑ i, (X i)ᵀ *ᵥ (withinQ (Fin 2) *ᵥ y i))
  rw [inv_inv] at h
  rw [difEst, pnlFE]
  simp only [e1, e2, ← Finset.smul_sum]
  exact h

/-! ### Forward orthogonal deviations (§17.43) -/

/-- Hansen, §17.43, p. 649: the scale `cₜ = √((T − t)/(T − t + 1))` of (17.111), for the
`t`-th of the first `T − 1 = n` periods (counted from `0`, so `T − t` becomes `n − t`). -/
noncomputable def difC (n : ℕ) (t : Fin n) : ℝ :=
  Real.sqrt (((n : ℝ) - t) / ((n : ℝ) - t + 1))

/-- Hansen, **(17.111)**, p. 649: the `(T − 1) × T` forward orthogonal deviations operator
`A`, row `t`: `cₜ` times `(0, …, 0, 1, −1/(T − t), …, −1/(T − t))`. -/
noncomputable def difA (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun t s => difC n t *
    (if s = t.castSucc then 1 else if t.castSucc < s then -((n : ℝ) - t)⁻¹ else 0)

/-- `Σₛ rₛf(s) = f(a) + bΣ_{s > a}f(s)` for the row pattern `rₛ = 1` at `a`, `b` after `a`. -/
theorem dif_row_sum (n : ℕ) (a : Fin (n + 1)) (b : ℝ) (f : Fin (n + 1) → ℝ) :
    ∑ s, (if s = a then 1 else if a < s then b else 0) * f s =
      f a + b * ∑ s ∈ Finset.Ioi a, f s := by
  have e : ∀ s : Fin (n + 1), (if s = a then 1 else if a < s then b else 0) * f s =
      (if s = a then f s else 0) + (if a < s then b * f s else 0) := fun s => by
    by_cases h : s = a
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ← Finset.sum_filter, Finset.filter_lt_eq_Ioi, ← Finset.mul_sum]
  simp

/-- The number of periods after `t` is `n − t`: `#{s : t < s} = n − t`. -/
theorem dif_card_Ioi (n : ℕ) (t : Fin n) :
    ((Finset.Ioi t.castSucc).card : ℝ) = (n : ℝ) - t := by
  rw [Fin.card_Ioi, Fin.val_castSucc, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- `n − t > 0` for `t < n`. -/
theorem dif_pos (n : ℕ) (t : Fin n) : (0 : ℝ) < (n : ℝ) - t := by
  have : (t : ℝ) + 1 ≤ n := by exact_mod_cast t.isLt
  linarith

/-- `cₜ² = (T − t)/(T − t + 1)`. -/
theorem dif_C_sq (n : ℕ) (t : Fin n) :
    difC n t * difC n t = ((n : ℝ) - t) / ((n : ℝ) - t + 1) := by
  have h := dif_pos n t
  exact Real.mul_self_sqrt (div_nonneg h.le (by linarith))

/-- Hansen, **(17.111)**, p. 649: `Y*ₜ = cₜ(Yₜ − (Yₜ₊₁ + ⋯ + Y_T)/(T − t))`. -/
theorem eq_17_111 (n : ℕ) (y : Fin (n + 1) → ℝ) (t : Fin n) :
    (difA n *ᵥ y) t =
      difC n t * (y t.castSucc - (∑ s ∈ Finset.Ioi t.castSucc, y s) / ((n : ℝ) - t)) := by
  have h := dif_row_sum n t.castSucc (-((n : ℝ) - t)⁻¹) y
  simp only [Matrix.mulVec, dotProduct, difA, of_apply, mul_assoc]
  rw [← Finset.mul_sum, h]
  ring

/-- The row sums of the pattern vanish: `1 + (n − t)·(−1/(n − t)) = 0`. -/
theorem dif_row_one (n : ℕ) (t : Fin n) :
    ∑ s, (if s = t.castSucc then 1 else if t.castSucc < s then -((n : ℝ) - t)⁻¹ else 0) *
      (1 : ℝ) = 0 := by
  rw [dif_row_sum]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [dif_card_Ioi, neg_mul, inv_mul_cancel₀ (dif_pos n t).ne']
  ring

/-- Hansen, §17.43, p. 649: `A1 = 0`, so the transformation eliminates the individual
effect. -/
theorem dif_fod_one (n : ℕ) : difA n *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  ext t
  have h := dif_row_one n t
  simp only [Matrix.mulVec, dotProduct, difA, of_apply, Pi.zero_apply, mul_assoc]
  rw [← Finset.mul_sum, h, mul_zero]

/-- Rows of the pattern at `t < t'` are orthogonal. -/
theorem dif_row_orth (n : ℕ) (t t' : Fin n) (h : t < t') :
    ∑ s, (if s = t.castSucc then 1 else if t.castSucc < s then -((n : ℝ) - t)⁻¹ else 0) *
      (if s = t'.castSucc then 1 else if t'.castSucc < s then -((n : ℝ) - t')⁻¹ else 0) =
      0 := by
  have hlt : t.castSucc < t'.castSucc := Fin.castSucc_lt_castSucc_iff.2 h
  rw [dif_row_sum]
  have h0 : (if t.castSucc = t'.castSucc then (1 : ℝ) else
      if t'.castSucc < t.castSucc then -((n : ℝ) - t')⁻¹ else 0) = 0 := by
    simp only [hlt.ne, not_lt.2 hlt.le, ↓reduceIte]
  have hsub : ∑ s ∈ Finset.Ioi t.castSucc, (if s = t'.castSucc then (1 : ℝ) else
      if t'.castSucc < s then -((n : ℝ) - t')⁻¹ else 0) =
      ∑ s, (if s = t'.castSucc then (1 : ℝ) else
        if t'.castSucc < s then -((n : ℝ) - t')⁻¹ else 0) * 1 := by
    simp only [mul_one]
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    have hs' : s ≤ t.castSucc := not_lt.1 (by simpa using hs)
    simp only [ne_of_lt (lt_of_le_of_lt hs' hlt), not_lt.2 (le_trans hs' hlt.le),
      ↓reduceIte]
  rw [h0, hsub, dif_row_one, mul_zero, add_zero]

/-- Hansen, §17.43, p. 649: `AA' = I_{T−1}` (the rows of `A` are orthonormal). -/
theorem dif_fod_orth (n : ℕ) : difA n * (difA n)ᵀ = 1 := by
  ext t t'
  simp only [Matrix.mul_apply, transpose_apply, difA, of_apply]
  have e : ∀ s : Fin (n + 1),
      difC n t * (if s = t.castSucc then 1 else
        if t.castSucc < s then -((n : ℝ) - t)⁻¹ else 0) *
      (difC n t' * (if s = t'.castSucc then 1 else
        if t'.castSucc < s then -((n : ℝ) - t')⁻¹ else 0)) =
      difC n t * difC n t' * ((if s = t.castSucc then 1 else
        if t.castSucc < s then -((n : ℝ) - t)⁻¹ else 0) *
      (if s = t'.castSucc then 1 else
        if t'.castSucc < s then -((n : ℝ) - t')⁻¹ else 0)) := fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum]
  rcases lt_trichotomy t t' with h | h | h
  · rw [dif_row_orth n t t' h, mul_zero, Matrix.one_apply_ne h.ne]
  · subst h
    rw [Matrix.one_apply_eq, dif_row_sum]
    simp only [↓reduceIte]
    have hI : ∑ s ∈ Finset.Ioi t.castSucc, (if s = t.castSucc then (1 : ℝ) else
        if t.castSucc < s then -((n : ℝ) - t)⁻¹ else 0) =
        ((Finset.Ioi t.castSucc).card : ℝ) * -((n : ℝ) - t)⁻¹ := by
      rw [Finset.cast_card, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : t.castSucc < s := by simpa using hs
      simp only [ne_of_gt hs', hs', ↓reduceIte, one_mul]
    rw [hI, dif_card_Ioi, dif_C_sq]
    have hp := dif_pos n t
    field_simp
  · rw [Finset.sum_congr rfl fun s _ => mul_comm _ _, dif_row_orth n t' t h, mul_zero,
      Matrix.one_apply_ne h.ne']

/-- Hansen, §17.43, p. 649: `A'A = M`, the within operator (Hayashi's (11), `exercise_5_2_11`,
since `A'` satisfies Hayashi's condition (8)). -/
theorem dif_fod_M (n : ℕ) : (difA n)ᵀ * difA n = withinQ (Fin (n + 1)) := by
  have h := dif_proj (difA n) (dif_fod_one n) (by rw [dif_fod_orth]; simp) (by simp)
  rwa [dif_fod_orth, inv_one, Matrix.mul_one] at h

/-- Hansen, p. 649 and (17.112): if the `εᵢₜ` are serially uncorrelated and homoskedastic
(`var εᵢ = σ²I`), the transformed errors `ε*ᵢ = Aεᵢ` have variance `σ²AA' = σ²I`, the same
covariance structure as `εᵢ`. -/
theorem dif_fod_var {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ)
    {ε : Ω → Fin (n + 1) → ℝ} (hε : ∀ t, MemLp (fun ω => ε ω t) 2 P) {σ2 : ℝ}
    (hv : varMat P ε = σ2 • 1) :
    varMat P (fun ω => difA n *ᵥ ε ω) = σ2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have h := moments_varMat_affine hε 0 (difA n)
  simp only [zero_add] at h
  rw [h, hv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, dif_fod_orth]

omit [DecidableEq k] in
/-- Hansen, §17.43, p. 649: applying `A` to `Yᵢ = Xᵢβ + 1ᵢuᵢ + εᵢ` gives
`Y*ᵢ = X*ᵢβ + ε*ᵢ`, free of `uᵢ`. -/
theorem dif_fod_model (n : ℕ) (X : Matrix (Fin (n + 1)) k ℝ) (β : k → ℝ) (u : ℝ)
    (ε : Fin (n + 1) → ℝ) :
    difA n *ᵥ (X *ᵥ β + (fun _ => u) + ε) = (difA n * X) *ᵥ β + difA n *ᵥ ε := by
  have hu : difA n *ᵥ (fun _ => u) = 0 := by
    rw [show (fun _ => u) = u • (fun _ : Fin (n + 1) => (1 : ℝ)) by funext; simp,
      Matrix.mulVec_smul, dif_fod_one, smul_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, hu, add_zero, Matrix.mulVec_mulVec]

end Hansen.PanelData
