/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANPanelData.Asymptotics
import HAYSingleEquationGMM.Asymptotics
import HAYSingleEquationGMM.Efficiency
import HANInstrumentalVariables.Estimators

/-!
# Fixed-effects instrumental variables

Hansen, *Econometrics* (2022), §§17.28–17.31, pp. 631–634.

Proved:
* (17.69): the stacked model `Y = Xβ + Du + ε` (`eq_17_69`);
* §17.28, p. 632: 2SLS of `Y` on `(D, X)` with instruments `(D, Z)` gives, for `β`, the 2SLS
  estimator on the within-transformed data, `β̂_2sls = (Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẋ)⁻¹(Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẏ)`
  (`fiv_within`), a corollary of Hansen's (12.32) (`eq_12_32`) with `M_D = diag{Mᵢ}`
  (`pnl_annMat_D`); the dummies are listed first, Hansen's `(X, D)` order being a relabelling;
* §17.31, p. 634: `Ż'Du = 0` (`fiv_Zdot_D`), the population moments
  `E[Żᵢ'(Ẏᵢ − Ẋᵢβ)] = 0` at the true `β` (`fiv_moment`), and the just-identified 2SLS solves
  `Ż'(Ẏ − Ẋβ̂) = 0` (`fiv_just_solves`);
* **Assumption 17.4** (`Assumption174`) and **Theorem 17.4** (`theorem_17_4`):
  `√N(β̂_2sls − β) →d N(0, V_β)`,
  `V_β = (Q_ZX'Q_ZZ⁻¹Q_ZX)⁻¹(Q_ZX'Q_ZZ⁻¹Ω_ZεQ_ZZ⁻¹Q_ZX)(Q_ZX'Q_ZZ⁻¹Q_ZX)⁻¹`, following
  Hayashi's proof of Proposition 3.1(b) (`prop_3_1_b`) with `Â = (1/N)ΣŻᵢ'Ẋᵢ`,
  `Ŵ = ((1/N)ΣŻᵢ'Żᵢ)⁻¹`, `ḡ = (1/N)ΣŻᵢ'εᵢ`; consistency (`fiv_consistent`); the homoskedastic
  form `V_β = (Q_ZX'Q_ZZ⁻¹Q_ZX)⁻¹σ²` when `Ω_Zε = σ²Q_ZZ` (`fiv_homoskedastic`);
* non-vacuity: Assumption 17.2 with `Zᵢ = Xᵢ` gives Assumption 17.4 (`fiv_assumption174_of_172`),
  so the Gaussian panel of `asy_assumption172_instance` satisfies it
  (`fiv_assumption174_instance`).

Correction: the printed `V_β` of Theorem 17.4 writes `Ω_ZZ`, which is not defined; it is
`Q_ZZ = E[Żᵢ'Żᵢ]` of Assumption 17.4.4.
-/

namespace Hansen.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.MatrixAlgebra Hayashi.LargeSampleTheory
open Hayashi.PanelData Hayashi.SingleEquationGMM

/-! ### §17.28: the within form of fixed-effects 2SLS -/

/-- Hansen, **(17.69)**, p. 631: stacking `Yᵢ = Xᵢβ + 1ᵢuᵢ + εᵢ` gives `Y = Xβ + Du + ε`. -/
theorem eq_17_69 {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*} {k : Type*}
    [Fintype k] (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ)
    (u : N → ℝ) (ε : ∀ i, τ i → ℝ) :
    pnlStackV (fun i => X i *ᵥ β + (fun _ => u i) + ε i) =
      pnlStack X *ᵥ β + pnlD N τ *ᵥ u + pnlStackV ε := by
  ext ⟨i, t⟩
  simp only [pnlStackV, pnlStack, pnlD, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- 2SLS with instruments `MZ` for a symmetric idempotent `M`: `X'P_{MZ}X = (MX)'P_{MZ}(MX)` and
`X'P_{MZ}Y = (MX)'P_{MZ}(MY)`, so the coefficient is 2SLS on the transformed data. -/
theorem fiv_tsls_annih {m k l : Type*} [Fintype m] [Fintype k] [DecidableEq k] [Fintype l]
    [DecidableEq l] (M : Matrix m m ℝ) (hMt : Mᵀ = M) (hMM : M * M = M) (Z : Matrix m l ℝ)
    (X : Matrix m k ℝ) (y : m → ℝ) :
    (Xᵀ * projMat (M * Z) * X)⁻¹ *ᵥ ((Xᵀ * projMat (M * Z)) *ᵥ y) =
      Hansen.InstrumentalVariables.tslsData (M * Z) (M * X) (M *ᵥ y) := by
  have hMMZ : M * (M * Z) = M * Z := by rw [← Matrix.mul_assoc, hMM]
  have hPM : projMat (M * Z) * M = projMat (M * Z) := by
    simp only [projMat, Matrix.transpose_mul, hMt, Matrix.mul_assoc, hMMZ, hMM]
  have hMP : M * projMat (M * Z) = projMat (M * Z) := by
    calc M * projMat (M * Z) = (projMat (M * Z) * M)ᵀ := by
          rw [Matrix.transpose_mul, idem_projMat_transpose, hMt]
      _ = projMat (M * Z) := by rw [hPM, idem_projMat_transpose]
  have h1 : (M * X)ᵀ * projMat (M * Z) * (M * X) = Xᵀ * projMat (M * Z) * X := by
    calc (M * X)ᵀ * projMat (M * Z) * (M * X) = Xᵀ * (M * projMat (M * Z) * M) * X := by
          rw [Matrix.transpose_mul, hMt]
          simp only [Matrix.mul_assoc]
      _ = Xᵀ * projMat (M * Z) * X := by rw [hMP, hPM]
  have h2 : ((M * X)ᵀ * projMat (M * Z)) *ᵥ (M *ᵥ y) = (Xᵀ * projMat (M * Z)) *ᵥ y := by
    calc ((M * X)ᵀ * projMat (M * Z)) *ᵥ (M *ᵥ y) = (Xᵀ * (M * projMat (M * Z) * M)) *ᵥ y := by
          rw [Matrix.mulVec_mulVec, Matrix.transpose_mul, hMt]
          simp only [Matrix.mul_assoc]
      _ = (Xᵀ * projMat (M * Z)) *ᵥ y := by rw [hMP, hPM]
  rw [Hansen.InstrumentalVariables.tslsData, h1, h2]

/-- Hansen, §17.28, p. 632: the 2SLS estimator of the fixed-effects model, 2SLS of `Y` on
`(D, X)` with instruments `(D, Z)`, gives for `β` the 2SLS estimator on the within-transformed
data, `β̂_2sls = (Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẋ)⁻¹(Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẏ)` (Hansen's (12.32), `eq_12_32`, with
`M_D = diag{Mᵢ}`, `M_DY = Ẏ`, `M_DX = Ẋ`, `M_DZ = Ż`). -/
theorem fiv_within {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*}
    [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)] [∀ i, Nonempty (τ i)] {k l : Type*}
    [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] (X : ∀ i, Matrix (τ i) k ℝ)
    (Z : ∀ i, Matrix (τ i) l ℝ) (y : ∀ i, τ i → ℝ)
    (h2 : ((pnlStack fun i => withinQ (τ i) * Z i)ᵀ *
      (pnlStack fun i => withinQ (τ i) * Z i)).det ≠ 0)
    (hZ : ((fromCols (pnlD N τ) (pnlStack Z))ᵀ * fromCols (pnlD N τ) (pnlStack Z)).det ≠ 0)
    (hX : ((fromCols (pnlD N τ) (projMat (fromCols (pnlD N τ) (pnlStack Z)) * pnlStack X))ᵀ *
      fromCols (pnlD N τ) (projMat (fromCols (pnlD N τ) (pnlStack Z)) * pnlStack X)).det ≠ 0) :
    (fun j => Hansen.InstrumentalVariables.tslsData (fromCols (pnlD N τ) (pnlStack Z))
        (fromCols (pnlD N τ) (pnlStack X)) (pnlStackV y) (Sum.inr j)) =
      Hansen.InstrumentalVariables.tslsData (pnlStack fun i => withinQ (τ i) * Z i)
        (pnlStack fun i => withinQ (τ i) * X i) (pnlStackV fun i => withinQ (τ i) *ᵥ y i) := by
  have hD := pnl_D_gram_det (N := N) (τ := τ)
  have hZw := (eq_17_19 Z y).2
  have hXw := (eq_17_19 X y).2
  have hYw := (eq_17_19 X y).1
  rw [← hZw] at h2
  rw [Hansen.InstrumentalVariables.eq_12_32 (pnlD N τ) (pnlStack Z) hD h2 hZ (pnlStack X)
    (pnlStackV y) hX, fiv_tsls_annih _ (idem_annMat_transpose _)
    (idem_annMat_idempotent _ hD), hZw, hXw, hYw]

/-- Hansen, §17.28, p. 632, in the printed form: the within 2SLS estimator is
`(Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẋ)⁻¹(Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẏ)` (Hansen's (12.29), `eq_12_29`). -/
theorem fiv_within_eq {m k l : Type*} [Fintype m] [Fintype k] [DecidableEq k] [Fintype l]
    [DecidableEq l] (Zd : Matrix m l ℝ) (Xd : Matrix m k ℝ) (yd : m → ℝ)
    (hZ : (Zdᵀ * Zd).det ≠ 0) :
    Hansen.InstrumentalVariables.tslsData Zd Xd yd =
      (Xdᵀ * Zd * (Zdᵀ * Zd)⁻¹ * (Zdᵀ * Xd))⁻¹ *ᵥ ((Xdᵀ * Zd * (Zdᵀ * Zd)⁻¹ * Zdᵀ) *ᵥ yd) :=
  (Hansen.InstrumentalVariables.eq_12_29 Zd Xd yd hZ).2.symm

/-! ### §17.31: moment conditions -/

/-- Hansen, §17.31, p. 634: `Ż'Du = Z'M_DDu = 0`, since `u` enters through the column space of
`D`. -/
theorem fiv_Zdot_D {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*}
    [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)] [∀ i, Nonempty (τ i)] {l : Type*}
    (Z : ∀ i, Matrix (τ i) l ℝ) (u : N → ℝ) :
    (pnlStack fun i => withinQ (τ i) * Z i)ᵀ *ᵥ (pnlD N τ *ᵥ u) = 0 := by
  rw [← (eq_17_19 Z (fun i _ => (0 : ℝ))).2, Matrix.transpose_mul, idem_annMat_transpose,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, idem_annMat_mul_self _ pnl_D_gram_det,
    Matrix.mul_zero, Matrix.zero_mulVec]

/-- Hansen, §17.31, p. 634: the just-identified 2SLS estimator solves the sample moment equations
`Ż'(Ẏ − Ẋβ̂) = 0` (`ℓ = k`, `Ż'Ẋ` and `Ż'Ż` nonsingular; `β̂_2sls = (Ż'Ẋ)⁻¹Ż'Ẏ` by Hansen's
`est_tsls_just`). -/
theorem fiv_just_solves {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (Zd Xd : Matrix m k ℝ) (yd : m → ℝ) (hZ : (Zdᵀ * Zd).det ≠ 0) (hZX : (Zdᵀ * Xd).det ≠ 0) :
    Zdᵀ *ᵥ (yd - Xd *ᵥ Hansen.InstrumentalVariables.tslsData Zd Xd yd) = 0 := by
  classical
  rw [Hansen.InstrumentalVariables.est_tsls_just Zd Xd yd hZ hZX,
    Hansen.InstrumentalVariables.ivData,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hZX), Matrix.one_mulVec, sub_self]

/-! ### Assumption 17.4 and Theorem 17.4 -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι k l O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] [MeasurableSpace O]

/-- Hansen, (17.70) and Assumption 17.4.4, p. 633: `Q_ZZ = E[Żᵢ'Żᵢ]`, `Żᵢ = MZᵢ`. -/
noncomputable def fivQZZ (P : Measure Ω) (zO : O → Matrix ι l ℝ) (X : ℕ → Ω → O) :
    Matrix l l ℝ :=
  feA P (fun o => withinQ ι * zO o) X

/-- Hansen, (17.71) and Assumption 17.4.5, p. 633: `Q_ZX = E[Żᵢ'Ẋᵢ]` (`ℓ × k`). -/
noncomputable def fivQZX (P : Measure Ω) (zO : O → Matrix ι l ℝ) (xO : O → Matrix ι k ℝ)
    (X : ℕ → Ω → O) : Matrix l k ℝ :=
  Matrix.of fun a b => ∫ ω, ((withinQ ι * zO (X 0 ω))ᵀ * (withinQ ι * xO (X 0 ω))) a b ∂P

/-- Hansen, Theorem 17.4, p. 633: `Ω_Zε = E[Żᵢ'εᵢεᵢ'Żᵢ]`. -/
noncomputable def fivOmega (P : Measure Ω) (zO : O → Matrix ι l ℝ) (eO : O → ι → ℝ)
    (X : ℕ → Ω → O) : Matrix l l ℝ :=
  feS P (fun o => withinQ ι * zO o) eO X

/-- `Q̂_ZX = (1/N)ΣŻᵢ'Ẋᵢ`. -/
noncomputable def fivSZX (X : ℕ → Ω → O) (zO : O → Matrix ι l ℝ) (xO : O → Matrix ι k ℝ)
    (n : ℕ) (ω : Ω) : Matrix l k ℝ :=
  sampleMeanMat (fun i ω => (withinQ ι * zO (X i ω))ᵀ * (withinQ ι * xO (X i ω))) n ω

/-- `Q̂_ZZ = (1/N)ΣŻᵢ'Żᵢ`. -/
noncomputable def fivSZZ (X : ℕ → Ω → O) (zO : O → Matrix ι l ℝ) (n : ℕ) (ω : Ω) :
    Matrix l l ℝ :=
  feSFF (fun i ω => withinQ ι * zO (X i ω)) n ω

/-- `Q̂_ZY = (1/N)ΣŻᵢ'Ẏᵢ`. -/
noncomputable def fivSZY (X : ℕ → Ω → O) (zO : O → Matrix ι l ℝ) (y : ℕ → Ω → ι → ℝ) (n : ℕ)
    (ω : Ω) : EuclideanSpace ℝ l :=
  feSFy (fun i ω => withinQ ι * zO (X i ω)) (fun i ω => withinQ ι *ᵥ y i ω) n ω

/-- Hansen, §17.28, p. 632: the fixed-effects 2SLS estimator from the first `N` individuals,
`β̂_2sls = (Q̂_ZX'Q̂_ZZ⁻¹Q̂_ZX)⁻¹Q̂_ZX'Q̂_ZZ⁻¹Q̂_ZY` (Hayashi's `gmmCoef` with `Â = Q̂_ZX`,
`Ŵ = Q̂_ZZ⁻¹`), the sample-moment form of `(Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẋ)⁻¹(Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẏ)`. -/
noncomputable def fivEst (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (zO : O → Matrix ι l ℝ)
    (y : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ k :=
  gmmCoef (fivSZX X zO xO n ω) (fivSZZ X zO n ω)⁻¹ (fivSZY X zO y n ω)

variable (P : Measure Ω) (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (zO : O → Matrix ι l ℝ)
  (eO : O → ι → ℝ) in
/-- Hansen, **Assumption 17.4** (p. 633), for the balanced panel `Yᵢ = Xᵢβ + 1uᵢ + εᵢ` (17.4.1,
built into `asyY`): `(εᵢ, Xᵢ, Zᵢ)` are measurable functions of i.i.d. observations (17.4.2);
`E[Zᵢₛεᵢₜ] = 0` for all `s, t` (17.4.3); `Q_ZZ = E[Żᵢ'Żᵢ] > 0` (17.4.4);
`rank Q_ZX = k` (17.4.5); `E εᵢₜ⁴ < ∞` (17.4.6); `E‖Xᵢₜ‖² < ∞` (17.4.7); `E‖Zᵢₜ‖⁴ < ∞` (17.4.8);
moments coordinatewise. -/
structure Assumption174 : Prop where
  /-- 17.4.1: `T ≥ 2`. -/
  two_le : 2 ≤ Fintype.card ι
  /-- 17.4.2: the individuals are i.i.d. -/
  iid : RandomSample P X
  /-- `Xᵢ` is measurable. -/
  meas_x : Measurable xO
  /-- `Zᵢ` is measurable. -/
  meas_z : Measurable zO
  /-- `εᵢ` is measurable. -/
  meas_e : Measurable eO
  /-- 17.4.3: `E[Zᵢₛεᵢₜ] = 0` for all `s, t`. -/
  orth : ∀ s t a, ∫ ω, zO (X 0 ω) s a * eO (X 0 ω) t ∂P = 0
  /-- 17.4.4: `Q_ZZ > 0`. -/
  posDef : (fivQZZ P zO X).PosDef
  /-- 17.4.5: `rank Q_ZX = k`. -/
  rank : (fivQZX P zO xO X).rank = Fintype.card k
  /-- 17.4.6: `E εᵢₜ⁴ < ∞`. -/
  e_four : ∀ t, MemLp (fun ω => eO (X 0 ω) t) 4 P
  /-- 17.4.7: `E‖Xᵢₜ‖² < ∞`. -/
  x_two : ∀ t a, MemLp (fun ω => xO (X 0 ω) t a) 2 P
  /-- 17.4.8: `E‖Zᵢₜ‖⁴ < ∞`. -/
  z_four : ∀ t a, MemLp (fun ω => zO (X 0 ω) t a) 4 P

variable {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → Matrix ι k ℝ} {zO : O → Matrix ι l ℝ}
  {eO : O → ι → ℝ}

omit [DecidableEq k] [DecidableEq l] [Fintype l] in
/-- Hansen, p. 634: Assumption 17.4.3 gives `E[Żᵢ'εᵢ] = 0`. -/
theorem fiv_orth [IsProbabilityMeasure P] (h : Assumption174 P X xO zO eO) (a : l) :
    ∫ ω, feFv (withinQ ι * zO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0 := by
  simpa using asy_orth_lin h.z_four h.e_four h.orth (withinQ ι) 1 a

omit [DecidableEq k] [DecidableEq l] [Fintype l] in
/-- Hansen, §17.31, p. 634: the population moment conditions `E[Żᵢ'(Ẏᵢ − Ẋᵢβ)] = 0` hold at the
true `β`, whatever the effects `uᵢ` (`Ẏᵢ − Ẋᵢβ = Mεᵢ`, `Żᵢ'Mεᵢ = Żᵢ'εᵢ`). -/
theorem fiv_moment [IsProbabilityMeasure P] (h : Assumption174 P X xO zO eO)
    (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) (a : l) :
    ∫ ω, feFv (withinQ ι * zO (X 0 ω))
      (withinQ ι *ᵥ asyY X xO eO β u 0 ω - (withinQ ι * xO (X 0 ω)) *ᵥ β.ofLp) a ∂P = 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by have := h.two_le; omega)
  have e : ∀ ω, withinQ ι *ᵥ asyY X xO eO β u 0 ω - (withinQ ι * xO (X 0 ω)) *ᵥ β.ofLp =
      withinQ ι *ᵥ eO (X 0 ω) := fun ω => by
    rw [asyY, eq_5_2_1, add_sub_cancel_left]
  simp only [e, asy_Fv_within]
  exact fiv_orth h a

omit mΩ [DecidableEq k] [DecidableEq l] [MeasurableSpace O] in
/-- The sample moments: `Q̂_ZY = Q̂_ZXβ + ḡ`, `ḡ = (1/N)ΣŻᵢ'εᵢ`, whatever the effects `uᵢ`. -/
theorem fiv_SZY [Nonempty ι] (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (zO : O → Matrix ι l ℝ)
    (eO : O → ι → ℝ) (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    fivSZY X zO (asyY X xO eO β u) n ω = mulVecE (fivSZX X zO xO n ω) β +
      feSFy (fun i ω => withinQ ι * zO (X i ω)) (fun i ω => eO (X i ω)) n ω := by
  have h : ∀ i ω, feFv (withinQ ι * zO (X i ω)) (withinQ ι *ᵥ asyY X xO eO β u i ω) =
      mulVecE ((withinQ ι * zO (X i ω))ᵀ * (withinQ ι * xO (X i ω))) β +
        feFv (withinQ ι * zO (X i ω)) (eO (X i ω)) := fun i ω => by
    rw [asyY, eq_5_2_1, ← asy_Fv_within (zO (X i ω)) (eO (X i ω))]
    ext a
    simp [feFv, mulVecE, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  simp only [fivSZY, feSFy, h, feasy_sampleMean_add, feasy_sampleMean_mulVecE]
  rfl

omit mΩ [MeasurableSpace O] in
/-- Hansen, p. 634 (as in Hayashi's (3.4.11)): `β̂_2sls − β = M̂ḡ + (M̂Q̂_ZX − I)β` with
`M̂ = (Q̂_ZX'ŴQ̂_ZX)⁻¹Q̂_ZX'Ŵ`, valid on every sample (the second term vanishes when
`Q̂_ZX'ŴQ̂_ZX` is nonsingular). -/
theorem fiv_decomp [Nonempty ι] (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ)
    (zO : O → Matrix ι l ℝ) (eO : O → ι → ℝ) (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) :
    fivEst X xO zO (asyY X xO eO β u) n ω - β =
      mulVecE (((fivSZX X zO xO n ω)ᵀ * (fivSZZ X zO n ω)⁻¹ * fivSZX X zO xO n ω)⁻¹ *
        (fivSZX X zO xO n ω)ᵀ * (fivSZZ X zO n ω)⁻¹)
        (feSFy (fun i ω => withinQ ι * zO (X i ω)) (fun i ω => eO (X i ω)) n ω) +
      mulVecE (((fivSZX X zO xO n ω)ᵀ * (fivSZZ X zO n ω)⁻¹ * fivSZX X zO xO n ω)⁻¹ *
        (fivSZX X zO xO n ω)ᵀ * (fivSZZ X zO n ω)⁻¹ * fivSZX X zO xO n ω - 1) β := by
  rw [fivEst, fiv_SZY, galg_coef_sub]

omit [DecidableEq k] [DecidableEq l] [Fintype k] [Fintype l] in
/-- `Ẋᵢ'`-type products are measurable. -/
theorem fiv_measurable_ZX (hz : Measurable zO) (hx : Measurable xO) :
    Measurable fun o => (withinQ ι * zO o)ᵀ * (withinQ ι * xO o) :=
  setup_measurable_matMul (Measurable.of_eval_matrix _ fun _ _ =>
    (asy_measurable_within (withinQ ι) hz).eval_matrix) (asy_measurable_within (withinQ ι) hx)

omit [DecidableEq k] [DecidableEq l] [Fintype l] in
/-- Hansen, p. 634 (WLLN): `Q̂_ZX →p Q_ZX`. -/
theorem fiv_plim_SZX [IsProbabilityMeasure P] (h : Assumption174 P X xO zO eO) :
    PlimMat P (fivSZX X zO xO) (fivQZX P zO xO X) := fun a b =>
  (lln_matrix h.iid (M := fun o => (withinQ ι * zO o)ᵀ * (withinQ ι * xO o))
    (fun _ _ => (fiv_measurable_ZX h.meas_z h.meas_x).eval_matrix) (fun a b => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact integrable_finsetSum _ fun m _ =>
        ((asy_memLp_mul _ h.z_four m a).mono_exponent (p := 2) (by norm_num)).integrable_mul
          (asy_memLp_mul _ h.x_two m b)) a b).2

omit [DecidableEq k] in
/-- Hansen, p. 634 (WLLN): `Q̂_ZZ →p Q_ZZ`, hence `Ŵ = Q̂_ZZ⁻¹ →p Q_ZZ⁻¹`. -/
theorem fiv_plim_W [IsProbabilityMeasure P] (h : Assumption174 P X xO zO eO) :
    PlimMat P (fun n ω => (fivSZZ X zO n ω)⁻¹) (fivQZZ P zO X)⁻¹ := by
  have h1 : PlimMat P (feSFF (fun i ω => withinQ ι * zO (X i ω)))
      (feA P (fun o => withinQ ι * zO o) X) :=
    feasy_plim_SFF (FO := fun o => withinQ ι * zO o) h.iid
      (asy_measurable_within _ h.meas_z) fun m a b =>
        asy_integrable_mul (asy_memLp_mul _ h.z_four m a) (asy_memLp_mul _ h.z_four m b)
  exact cmt_plimMat_inv h1 h.posDef.det_pos.ne'

/-- Hansen, (17.70)–(17.71): `Q_ZX'Q_ZZ⁻¹Q_ZX` is positive definite (Hayashi's
`gasy_QW_posDef`), hence nonsingular. -/
theorem fiv_Q_det (h : Assumption174 P X xO zO eO) :
    ((fivQZX P zO xO X)ᵀ * (fivQZZ P zO X)⁻¹ * fivQZX P zO xO X).det ≠ 0 :=
  (gasy_QW_posDef h.posDef.inv h.rank).det_pos.ne'

/-- Hansen, §17.30: under Assumption 17.4, `β̂_2sls →p β` (as Hayashi's Proposition 3.1(a)). -/
theorem fiv_consistent [IsProbabilityMeasure P] (h : Assumption174 P X xO zO eO)
    (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) :
    TendstoInMeasure P (fivEst X xO zO (asyY X xO eO β u)) atTop (fun _ => β) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by have := h.two_le; omega)
  have hFz := asy_measurable_within (withinQ ι) h.meas_z
  have hg := feasy_plim_gbar h.iid hFz h.meas_e fun m a =>
    asy_integrable_mul (asy_memLp_mul _ h.z_four m a) (h.e_four m)
  have hm0 : ∫ ω, feFv (withinQ ι * zO (X 0 ω)) (eO (X 0 ω)) ∂P = 0 :=
    feasy_mean_zero (FO := fun o => withinQ ι * zO o) (eO := eO) (fun m a =>
      asy_integrable_mul (asy_memLp_mul _ h.z_four m a) (h.e_four m)) (fiv_orth h)
  rw [hm0] at hg
  rw [modes_tendstoInMeasure_iff_sub]
  have h1 := setup_plim_mulVecE (gasy_plim_M (fiv_plim_SZX h) (fiv_plim_W h) (fiv_Q_det h)) hg
  have h2 := gasy_plim_remainder (fiv_plim_SZX h) (fiv_plim_W h) (fiv_Q_det h) (fun _ => 1) β
  have h3 := cmt_plim_add h1 h2
  refine h3.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · simp only [one_smul, fiv_decomp]
  · ext a
    simp [mulVecE]

omit [DecidableEq k] [DecidableEq l] [Fintype k] [Fintype l] in
/-- `Q̂_ZX` is measurable. -/
theorem fiv_measurable_SZX (hX : ∀ i, Measurable (X i)) (hz : Measurable zO)
    (hx : Measurable xO) (n : ℕ) : Measurable (fivSZX X zO xO n) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [fivSZX, lln_sampleMeanMat_apply]
  exact randomSample_measurable_sampleMean
    (fun i => ((fiv_measurable_ZX hz hx).eval_matrix).comp (hX i)) n

/-- Hansen, **Theorem 17.4** (p. 633): under Assumption 17.4, as `N → ∞`,
`√N(β̂_2sls − β) →d N(0, V_β)` with
`V_β = (Q_ZX'Q_ZZ⁻¹Q_ZX)⁻¹(Q_ZX'Q_ZZ⁻¹Ω_ZεQ_ZZ⁻¹Q_ZX)(Q_ZX'Q_ZZ⁻¹Q_ZX)⁻¹` (Hayashi's
`sandwich`; the printed `Ω_ZZ` is `Q_ZZ`), `Ω_Zε = E[Żᵢ'εᵢεᵢ'Żᵢ]`, whatever the effects `uᵢ`.
The book omits the proof ("similar to Theorem 17.2"); it follows Hayashi's Proposition 3.1(b):
`√N(β̂ − β) = M̂·√Nḡ + √N(M̂Q̂_ZX − I)β`, `M̂ →p M`, `√Nḡ →d N(0, Ω_Zε)` by the CLT. -/
theorem theorem_17_4 [IsProbabilityMeasure P] (h : Assumption174 P X xO zO eO)
    (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (fivEst X xO zO (asyY X xO eO β u) n ω -
      β)) atTop id (fun _ => P)
      (multivariateGaussian 0 (sandwich (fivQZX P zO xO X) (fivQZZ P zO X)⁻¹
        (fivOmega P zO eO X))) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by have := h.two_le; omega)
  have hFz := asy_measurable_within (withinQ ι) h.meas_z
  have horth := fiv_orth h
  have hcov := feasy_covMat_eq (FO := fun o => withinQ ι * zO o) (X := X) (eO := eO) horth
  have hL : MemLp (fun ω => feFv (withinQ ι * zO (X 0 ω)) (eO (X 0 ω))) 2 P :=
    asy_memLp_Fv (asy_memLp_mul _ h.z_four) h.e_four
  have hY : RandomSample P (fun i ω => feFv (withinQ ι * zO (X i ω)) (eO (X i ω))) :=
    h.iid.comp (feasy_measurable_Fv hFz h.meas_e)
  have hmean : ∫ ω, feFv (withinQ ι * zO (X 0 ω)) (eO (X 0 ω)) ∂P = 0 := by
    ext a
    have hint := hL.integrable one_le_two
    rw [clt_integral_euclidean_apply hint a, horth a]
    rfl
  have hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      feSFy (fun i ω => withinQ ι * zO (X i ω)) (fun i ω => eO (X i ω)) n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 (fivOmega P zO eO X)) := by
    have h6 := theorem_6_3 hY hL
    beta_reduce at h6
    rw [hmean, hcov] at h6
    simp only [sub_zero] at h6
    unfold feSFy
    exact h6
  have hS : (fivOmega P zO eO X).PosSemidef := by
    rw [fivOmega, ← hcov]
    exact clt_covMat_posSemidef hL
  have hA := fiv_plim_SZX h
  have hW := fiv_plim_W h
  have hQ := fiv_Q_det h
  have hWt : ((fivQZZ P zO X)⁻¹)ᵀ = (fivQZZ P zO X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, fivQZZ, feasy_feA_transpose]
  have hAm := fiv_measurable_SZX h.iid.measurable h.meas_z h.meas_x
  have hWm : ∀ n, Measurable fun ω => (fivSZZ X zO n ω)⁻¹ := fun n =>
    setup_measurable_inv.comp (feasy_measurable_SFF h.iid.measurable hFz n)
  have hgm : ∀ n, Measurable
      (feSFy (fun i ω => withinQ ι * zO (X i ω)) (fun i ω => eO (X i ω)) n) :=
    fun n => randomSample_measurable_sampleMean hY.measurable n
  have hMm : ∀ n, Measurable fun ω => ((fivSZX X zO xO n ω)ᵀ * (fivSZZ X zO n ω)⁻¹ *
      fivSZX X zO xO n ω)⁻¹ * (fivSZX X zO xO n ω)ᵀ * (fivSZZ X zO n ω)⁻¹ := fun n => by
    have hAt : Measurable fun ω => (fivSZX X zO xO n ω)ᵀ :=
      Measurable.of_eval_matrix _ fun i j => (hAm n).eval_matrix
    exact setup_measurable_matMul (setup_measurable_matMul (setup_measurable_inv.comp
      (setup_measurable_matMul (setup_measurable_matMul hAt (hWm n)) (hAm n))) hAt) (hWm n)
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (((fivSZX X zO xO n ω)ᵀ *
      (fivSZZ X zO n ω)⁻¹ * fivSZX X zO xO n ω)⁻¹ * (fivSZX X zO xO n ω)ᵀ *
      (fivSZZ X zO n ω)⁻¹) (√(n : ℝ) • feSFy (fun i ω => withinQ ι * zO (X i ω))
        (fun i ω => eO (X i ω)) n ω)) P := fun n => by
    have h2 : Measurable fun ω => √(n : ℝ) • feSFy (fun i ω => withinQ ι * zO (X i ω))
        (fun i ω => eO (X i ω)) n ω := (hgm n).fun_const_smul _
    exact (setup_measurable_mulVecE.comp ((hMm n).prodMk h2)).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS hclt (gasy_plim_M hA hW hQ) hmeas
  rw [gasy_MSM _ hWt] at h1
  have h2 := gasy_plim_remainder hA hW hQ (fun n => √(n : ℝ)) β
  have hest : ∀ n ω, fivEst X xO zO (asyY X xO eO β u) n ω =
      gmmCoef (fivSZX X zO xO n ω) (fivSZZ X zO n ω)⁻¹ (mulVecE (fivSZX X zO xO n ω) β +
        feSFy (fun i ω => withinQ ι * zO (X i ω)) (fun i ω => eO (X i ω)) n ω) :=
    fun n ω => by rw [fivEst, fiv_SZY]
  have hYm : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) •
      (fivEst X xO zO (asyY X xO eO β u) n ω - β)) P := fun n => by
    simp only [hest, gmmCoef]
    have hb : Measurable fun ω => mulVecE (fivSZX X zO xO n ω) β +
        feSFy (fun i ω => withinQ ι * zO (X i ω)) (fun i ω => eO (X i ω)) n ω :=
      (setup_measurable_mulVecE.comp ((hAm n).prodMk measurable_const)).add (hgm n)
    exact (((setup_measurable_mulVecE.comp ((hMm n).prodMk hb)).sub
      measurable_const).fun_const_smul _).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hYm
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, fiv_decomp, smul_add, feasy_mulVecE_smul]
  abel

/-- Hansen, p. 634: if `Ω_Zε = σ²Q_ZZ` (homoskedastic, serially uncorrelated errors), the
asymptotic variance of Theorem 17.4 simplifies to `V_β = (Q_ZX'Q_ZZ⁻¹Q_ZX)⁻¹σ²` (Hayashi's
`gEff_sandwich_inv`). -/
theorem fiv_homoskedastic (h : Assumption174 P X xO zO eO) {σ2 : ℝ}
    (hΩ : fivOmega P zO eO X = σ2 • fivQZZ P zO X) :
    sandwich (fivQZX P zO xO X) (fivQZZ P zO X)⁻¹ (fivOmega P zO eO X) =
      σ2 • ((fivQZX P zO xO X)ᵀ * (fivQZZ P zO X)⁻¹ * fivQZX P zO xO X)⁻¹ := by
  rw [hΩ, ← gEff_sandwich_inv _ h.posDef.det_pos.ne' (fiv_Q_det h)]
  simp only [sandwich, Matrix.mul_smul, Matrix.smul_mul]

/-! ### Non-vacuity -/

omit [DecidableEq k] in
/-- With `Zᵢ = Xᵢ` (the regressors as their own instruments), Assumption 17.2 implies
Assumption 17.4. -/
theorem fiv_assumption174_of_172 [IsProbabilityMeasure P] (h : Assumption172 P X xO eO) :
    Assumption174 P X xO xO eO := by
  classical
  have hQ : fivQZZ P xO X = asyQT P xO X := rfl
  have hQZX : fivQZX P xO xO X = asyQT P xO X := by
    ext a b
    simp only [fivQZX, asyQT, feA, Matrix.of_apply]
  refine ⟨h.two_le, h.iid, h.meas_x, h.meas_x, h.meas_e, h.orth, hQ ▸ h.posDef, ?_, h.e_four,
    fun t a => (h.x_four t a).mono_exponent (p := 2) (by norm_num), h.x_four⟩
  rw [hQZX]
  exact Matrix.rank_of_isUnit _
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h.posDef.det_pos.ne'))

/-- **Non-vacuity of Assumption 17.4** (Hansen, p. 633): the Gaussian panel of
`asy_assumption172_instance` (`T = 2`, `k = ℓ = 1`, `Xᵢ = (ξᵢ, −ξᵢ)'`, `εᵢ = (εᵢ, −εᵢ)'`) with
instrument `Zᵢ = Xᵢ` satisfies Assumption 17.4. -/
theorem fiv_assumption174_instance :
    Assumption174 Hayashi.SingleEquationGMM.ginstP (fun t ω => ω t) asyInstX asyInstX
      asyInstE := by
  have := Hayashi.SingleEquationGMM.ginst_isProb
  exact fiv_assumption174_of_172 asy_assumption172_instance

end Hansen.PanelData
