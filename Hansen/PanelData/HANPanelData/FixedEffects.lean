/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANPanelData.Basics

/-!
# Finite-sample theory of the fixed-effects estimator

Hansen, *Econometrics* (2022), §§17.9, 17.12, 17.22–17.23, pp. 611–616, 626–628; Exercises
17.2–17.5, 17.8, 17.10–17.12.

**Conditioning.** As in Hayashi's Chapter 1 (`HAYFiniteSampleOLS.Moments`), "conditional on `X`"
is formalised with fixed regressor matrices `Xᵢ` and a random idiosyncratic error
`ε : Ω → (Σ i, τ i) → ℝ`; the individual effects `u : Ω → N → ℝ` are arbitrary (no assumption
at all, not even measurability), as in the fixed-effects model (17.15)–(17.18). Expectations of
matrix-valued estimators are taken entry by entry.

Proved:
* §17.9: `β̂_fe = β + (ΣXᵢ'MᵢXᵢ)⁻¹X'M_Dε` whatever `u` (`fxe_affine`), so `β̂_fe` is unbiased
  under (17.18) (`fxe_unbiased`); **(17.24)** `V_fe = (ΣẊᵢ'Ẋᵢ)⁻¹(ΣẊᵢ'ΣᵢẊᵢ)(ΣẊᵢ'Ẋᵢ)⁻¹` when
  `var ε = diag{Σᵢ}` (`eq_17_24`, Exercise 17.4); **(17.27)** (`eq_17_27`); **(17.28)**
  `V⁰_fe ≥ V_pool` when `u = 0` (`eq_17_28`, Exercise 17.5);
* §17.12: **(17.37)** `σ̂_ε² = Σε̂ᵢ'ε̂ᵢ/(n − N − k)` is unbiased (`eq_17_37`, Exercise 17.8): via
  Theorem 17.1 it is `s²` of the dummy-variable regression, and Hayashi's Proposition 1.2
  applies; the cluster estimators (17.38)–(17.40) (`fxeCluster`); with residuals built from the
  true `β`, `Ẋᵢ'ε̂ᵢ = Ẋᵢ'εᵢ` (`fxe_resid_true`) and the idealised cluster estimator is unbiased for
  `V_fe` (`fxe_cluster_unbiased`), p. 616;
* §17.22: **(17.56)** (`eq_17_56`); **(17.57)** (`eq_17_57`, Exercise 17.10); the bias of the
  White-type estimator, p. 627 (`fxe_white_bias`); **(17.59)** (`eq_17_59`) and the
  Stock–Watson estimator **(17.58)** is unbiased (`eq_17_58`, Exercise 17.11);
* §17.23: **(17.61)**, **(17.62)** (`eq_17_61`, `eq_17_62`) and the unbalanced estimator
  **(17.60)** is unbiased, including the `Tᵢ = 2` branch (`eq_17_60`, Exercise 17.12);
* Exercise 17.3: `var(Ẋᵢₜ) ≤ var(Xᵢₜ)` is false for a single `t` (`exercise_17_3_printed_false`)
  but true summed over `t` (`exercise_17_3`);
* Exercise 17.2: `E[εᵢₜ|Xᵢₜ] = 0` does not make `β̂_fe` unbiased (`exercise_17_2`).
* non-vacuity: Gaussian errors satisfy the hypotheses of the cluster and Stock–Watson results
  (`fxe_cluster_instance`, `fxe_sw_instance`); (17.27)–(17.28) and (17.37) use Hayashi's
  `ErrorMoments`, whose Gaussian instance is `moments_gaussian`.

Departures (`docs/corrections.md`): the Stock–Watson bias calculation and (17.58) use the
degree-of-freedom factor `n/(n − N) = T/(T − 1)` ("setting `k = 0`", p. 627); p. 612 refers to
"Exercise 17.28" for (17.28), which does not exist (the chapter has 18 exercises; it is Exercise
17.5); Exercise 17.3 is false as printed.
-/

namespace Hansen.PanelData

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS
  Hayashi.PanelData

variable {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*} [∀ i, Fintype (τ i)]
  [∀ i, DecidableEq (τ i)] {k : Type*} [Fintype k] [DecidableEq k]
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Unbiasedness and the variance of the fixed-effects estimator (§17.9) -/

/-- Hansen, **(17.16)**, p. 607: the fixed-effects model `Yᵢ = Xᵢβ + 1ᵢuᵢ + εᵢ`. -/
def fxeModel (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (u : N → ℝ) (e : (Σ i, τ i) → ℝ) :
    ∀ i, τ i → ℝ :=
  fun i => X i *ᵥ β + (fun _ => u i) + fun t => e ⟨i, t⟩

omit [MeasurableSpace Ω] in
/-- Hansen, p. 611: `β̂_fe = β + (ΣXᵢ'MᵢXᵢ)⁻¹X'M_Dε`, an affine function of `ε` alone. -/
theorem fxe_affine [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ)
    (u : Ω → N → ℝ) (ε : Ω → (Σ i, τ i) → ℝ)
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0) :
    (fun ω => pnlFE X (fxeModel X β (u ω) (ε ω))) =
      fun ω => β + ((∑ i, (X i)ᵀ * withinQ (τ i) * X i)⁻¹ *
        ((pnlStack X)ᵀ * blockDiagonal' fun i => withinQ (τ i))) *ᵥ ε ω := by
  funext ω
  have hε : ε ω = pnlStackV (fun i t => ε ω ⟨i, t⟩) := rfl
  refine (eq_17_35 X β (u ω) (fun i t => ε ω ⟨i, t⟩) hA).trans ?_
  rw [← Matrix.mulVec_mulVec, hε, pnl_stack_mulVec_blk]
  simp only [Matrix.mulVec_mulVec]
  rfl

omit [DecidableEq N] in
/-- Hansen, p. 611: under strict mean independence (17.18) (here: fixed `X`, `E ε = 0`) the
fixed-effects estimator is unbiased, whatever the individual effects `u`. -/
theorem fxe_unbiased [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (u : Ω → N → ℝ) {ε : Ω → (Σ i, τ i) → ℝ}
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0)
    (hint : ∀ c, Integrable (fun ω => ε ω c) P) (hmean : ∀ c, ∫ ω, ε ω c ∂P = 0) :
    meanVec P (fun ω => pnlFE X (fxeModel X β (u ω) (ε ω))) = β := by
  classical
  rw [fxe_affine X β u ε hA, moments_meanVec_affine hint, show meanVec P ε = 0 from funext hmean,
    Matrix.mulVec_zero, add_zero]

/-- Hansen, **(17.24)**, p. 611: the sandwich
`(ΣẊᵢ'Ẋᵢ)⁻¹(ΣẊᵢ'ΣᵢẊᵢ)(ΣẊᵢ'Ẋᵢ)⁻¹` with `Ẋᵢ = MᵢXᵢ`. -/
noncomputable def fxeVfe (X : ∀ i, Matrix (τ i) k ℝ) (S : ∀ i, Matrix (τ i) (τ i) ℝ) :
    Matrix k k ℝ :=
  (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ *
    (∑ i, (withinQ (τ i) * X i)ᵀ * S i * (withinQ (τ i) * X i)) *
    (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹

omit [DecidableEq N] [Fintype k] [DecidableEq k] in
/-- `ΣẊᵢ'Ẋᵢ = ΣXᵢ'MᵢXᵢ`. -/
theorem fxe_gram (X : ∀ i, Matrix (τ i) k ℝ) :
    ∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i) = ∑ i, (X i)ᵀ * withinQ (τ i) * X i :=
  Finset.sum_congr rfl fun i _ => (fe_Q_gram (X i) 0).1

omit [DecidableEq N] in
/-- `ΣXᵢ'MᵢXᵢ` is symmetric, so `(ΣẊᵢ'Ẋᵢ)⁻¹` is symmetric. -/
theorem fxe_ginv_transpose (X : ∀ i, Matrix (τ i) k ℝ) :
    (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ᵀ =
      (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ := by
  rw [transpose_nonsing_inv, transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_mul, transpose_transpose]

/-- Hansen, **(17.24)**, p. 611, and Exercise 17.4: if `var ε = diag{Σ₁, …, Σ_N}` then
`V_fe = var β̂_fe = (ΣẊᵢ'Ẋᵢ)⁻¹(ΣẊᵢ'ΣᵢẊᵢ)(ΣẊᵢ'Ẋᵢ)⁻¹`, whatever the individual effects. -/
theorem eq_17_24 [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (u : Ω → N → ℝ) {ε : Ω → (Σ i, τ i) → ℝ}
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0)
    (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) (S : ∀ i, Matrix (τ i) (τ i) ℝ)
    (hV : varMat P ε = blockDiagonal' S) :
    varMat P (fun ω => pnlFE X (fxeModel X β (u ω) (ε ω))) = fxeVfe X S := by
  have hS : ∀ i, (withinQ (τ i) * X i)ᵀ * S i * (withinQ (τ i) * X i) =
      (X i)ᵀ * (withinQ (τ i) * S i * withinQ (τ i)) * X i := fun i => by
    rw [transpose_mul, within_Q_transpose]
    simp only [Matrix.mul_assoc]
  have hGt := fxe_ginv_transpose X
  rw [fxe_gram] at hGt
  rw [fxe_affine X β u ε hA, moments_varMat_affine hL, hV, fxeVfe, fxe_gram,
    Finset.sum_congr rfl fun i _ => hS i,
    ← pnl_stack_gram_blk X (fun i => withinQ (τ i) * S i * withinQ (τ i)) X,
    blockDiagonal'_mul (fun i => withinQ (τ i) * S i), blockDiagonal'_mul, transpose_mul,
    transpose_mul, hGt, transpose_transpose, blockDiagonal'_transpose]
  simp only [within_Q_transpose, Matrix.mul_assoc]

/-- Hansen, **(17.27)**, p. 612: under (17.25)–(17.26) (`Σᵢ = Iσ_ε²`),
`V⁰_fe = σ_ε²(ΣẊᵢ'Ẋᵢ)⁻¹`. -/
theorem eq_17_27 [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (u : Ω → N → ℝ) {ε : Ω → (Σ i, τ i) → ℝ}
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0)
    (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) {σ2 : ℝ} (hV : varMat P ε = σ2 • 1) :
    varMat P (fun ω => pnlFE X (fxeModel X β (u ω) (ε ω))) =
      σ2 • (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ := by
  have hB : (σ2 • 1 : Matrix (Σ i, τ i) (Σ i, τ i) ℝ) =
      blockDiagonal' fun i => σ2 • (1 : Matrix (τ i) (τ i) ℝ) := by
    rw [← blockDiagonal'_one, ← blockDiagonal'_smul]
    rfl
  rw [hB] at hV
  rw [eq_17_24 X β u hA hL _ hV, fxeVfe]
  have hu : (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i)).det ≠ 0 := by
    rwa [fxe_gram]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hu), Matrix.one_mul]

/-- Hansen, **(17.28)**, p. 612, and Exercise 17.5: with no individual effect (`u = 0`) and
(17.25)–(17.26), `V⁰_fe = σ_ε²(ΣẊᵢ'Ẋᵢ)⁻¹ ≥ σ_ε²(ΣXᵢ'Xᵢ)⁻¹ = V_pool`: demeaning reduces the
variation in the regressors, `ΣXᵢ'Xᵢ − ΣXᵢ'MᵢXᵢ = Σ(PᵢXᵢ)'(PᵢXᵢ) ≥ 0`. -/
theorem eq_17_28 [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) {ε : Ω → (Σ i, τ i) → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments (Σ i, τ i) P ε σ2 1)
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0) :
    (∑ i, (X i)ᵀ * X i).det ≠ 0 ∧
    ((∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ -
      (∑ i, (X i)ᵀ * X i)⁻¹).PosSemidef ∧
    (varMat P (fun ω => pnlFE X (fxeModel X β 0 (ε ω))) -
      varMat P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + ε ω))).PosSemidef := by
  set B := ∑ i, (X i)ᵀ * withinQ (τ i) * X i with hBdef
  set A := ∑ i, (X i)ᵀ * X i with hAdef
  have hBpsd : B.PosSemidef := by
    rw [hBdef, ← fxe_gram]
    refine posSemidef_sum _ fun i _ => ?_
    simpa [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (withinQ (τ i) * X i)
  have hBpd : B.PosDef := hBpsd.posDef_iff_det_ne_zero.2 hA
  have hR : ∀ i, (X i)ᵀ * X i - (X i)ᵀ * withinQ (τ i) * X i =
      ((1 - withinQ (τ i)) * X i)ᵀ * ((1 - withinQ (τ i)) * X i) := fun i => by
    have h1 : (1 - withinQ (τ i))ᵀ * (1 - withinQ (τ i)) = 1 - withinQ (τ i) := by
      rw [transpose_sub, transpose_one, within_Q_transpose, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, within_Q_idem]
      abel
    have h2 : ((1 - withinQ (τ i)) * X i)ᵀ * ((1 - withinQ (τ i)) * X i) =
        (X i)ᵀ * ((1 - withinQ (τ i)) * X i) := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - withinQ (τ i))ᵀ, h1]
    rw [h2, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
  have hdiff : (A - B).PosSemidef := by
    rw [hAdef, hBdef, ← Finset.sum_sub_distrib]
    refine posSemidef_sum _ fun i _ => ?_
    rw [hR]
    have := posSemidef_conjTranspose_mul_self ((1 - withinQ (τ i)) * X i)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hApd : A.PosDef := by
    rw [show A = B + (A - B) by abel]
    exact hBpd.add_posSemidef hdiff
  have hloew := loewner_inv_antitone hApd hBpd hdiff
  rw [hBdef, ← fxe_gram] at hloew
  refine ⟨hApd.det_pos.ne', hloew, ?_⟩
  have hfe := eq_17_27 X β (fun _ => (0 : N → ℝ)) hA hε.memLp hε.var_eq
  have hXs : ((pnlStack X)ᵀ * pnlStack X).det ≠ 0 := by
    rw [pnl_stack_gram]
    exact hApd.det_pos.ne'
  rw [hfe, prop_1_1_b _ hXs β hε, pnl_stack_gram, ← smul_sub]
  exact hloew.smul hε.σ2_pos.le

/-! ### The classical error-variance estimator (§17.12) -/

/-- Hansen, **(17.37)**, p. 615, and Exercise 17.8: under (17.18), (17.25), (17.26) (here: fixed
`X`, `E ε = 0`, `var ε = σ_ε²I_n`), whatever the individual effects `u`,
`σ̂_ε² = (n − N − k)⁻¹Σᵢε̂ᵢ'ε̂ᵢ` with `ε̂ᵢ = Ẏᵢ − Ẋᵢβ̂_fe` is unbiased: by Theorem 17.1 it is the
`s²` of the dummy-variable regression on `N + k` regressors (Hayashi's Proposition 1.2; the
balanced case is Hayashi's Analytical Exercise 1(c), `exercise_5_1_c_s2`). -/
theorem eq_17_37 [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ)
    (hW : ((fromCols (pnlD N τ) (pnlStack X))ᵀ * fromCols (pnlD N τ) (pnlStack X)).det ≠ 0)
    (β : k → ℝ) (u : Ω → N → ℝ) {ε : Ω → (Σ i, τ i) → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments (Σ i, τ i) P ε σ2 1)
    (hnk : Fintype.card N + Fintype.card k < Fintype.card (Σ i, τ i)) :
    ∫ ω, (∑ i, (withinQ (τ i) *ᵥ fxeModel X β (u ω) (ε ω) i -
        (withinQ (τ i) * X i) *ᵥ pnlFE X (fxeModel X β (u ω) (ε ω))) ⬝ᵥ
      (withinQ (τ i) *ᵥ fxeModel X β (u ω) (ε ω) i -
        (withinQ (τ i) * X i) *ᵥ pnlFE X (fxeModel X β (u ω) (ε ω)))) /
      ((Fintype.card (Σ i, τ i) : ℝ) - Fintype.card N - Fintype.card k) ∂P = σ2 := by
  set W := fromCols (pnlD N τ) (pnlStack X) with hWdef
  have hpt : ∀ ω, (∑ i, (withinQ (τ i) *ᵥ fxeModel X β (u ω) (ε ω) i -
        (withinQ (τ i) * X i) *ᵥ pnlFE X (fxeModel X β (u ω) (ε ω))) ⬝ᵥ
      (withinQ (τ i) *ᵥ fxeModel X β (u ω) (ε ω) i -
        (withinQ (τ i) * X i) *ᵥ pnlFE X (fxeModel X β (u ω) (ε ω)))) /
      ((Fintype.card (Σ i, τ i) : ℝ) - Fintype.card N - Fintype.card k) =
      olsS2 W (W *ᵥ Sum.elim 0 β + ε ω) := fun ω => by
    have hy : pnlStackV (fxeModel X β (u ω) (ε ω)) = W *ᵥ Sum.elim (u ω) β + ε ω := by
      ext ⟨i, t⟩
      simp [hWdef, fxeModel, pnlStackV, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, pnlD,
        pnlStack, Matrix.fromCols]
      ring
    have h1 := (theorem_17_1 X (fxeModel X β (u ω) (ε ω)) hW).2
    have h2 : olsResid W (pnlStackV (fxeModel X β (u ω) (ε ω))) =
        olsResid W (W *ᵥ Sum.elim 0 β + ε ω) := by
      rw [hy, alg_resid_eq_ann_err W hW, alg_resid_eq_ann_err W hW]
    rw [olsS2, ← h2, h1, Fintype.card_sum, Nat.cast_add, ← sub_sub]
    congr 1
    simp only [dotProduct, pnlStackV, Fintype.sum_sigma]
  refine (integral_congr_ae (ae_of_all _ hpt)).trans ?_
  exact prop_1_2 W hW _ hε (by rwa [Fintype.card_sum])

/-! ### Second moments of linear forms -/

omit [MeasurableSpace Ω] in
/-- A linear form `a'ε` in a random vector with square-integrable coordinates is square
integrable. -/
theorem fxe_memLp_dot [MeasurableSpace Ω] {n : Type*} [Fintype n] {P : Measure Ω}
    {e : Ω → n → ℝ} (hL : ∀ c, MemLp (fun ω => e ω c) 2 P) (a : n → ℝ) :
    MemLp (fun ω => a ⬝ᵥ e ω) 2 P := by
  simp only [dotProduct]
  exact memLp_finsetSum _ fun c _ => (hL c).const_mul (a c)

/-- `E[(a'ε)(b'ε)] = Σ_c Σ_c' a_c b_c' E[ε_c ε_c']`. -/
theorem fxe_E_bilin {n : Type*} [Fintype n] {P : Measure Ω} {e : Ω → n → ℝ}
    (hL : ∀ c, MemLp (fun ω => e ω c) 2 P) (a b : n → ℝ) :
    ∫ ω, (a ⬝ᵥ e ω) * (b ⬝ᵥ e ω) ∂P = ∑ c, ∑ c', a c * b c' * ∫ ω, e ω c * e ω c' ∂P := by
  have hint : ∀ c c', Integrable (fun ω => a c * e ω c * (b c' * e ω c')) P := fun c c' => by
    refine (((hL c).integrable_mul (hL c')).const_mul (a c * b c')).congr
      (ae_of_all _ fun ω => ?_)
    simp only [Pi.mul_apply]
    ring
  have h : ∀ ω, (a ⬝ᵥ e ω) * (b ⬝ᵥ e ω) = ∑ c, ∑ c', a c * e ω c * (b c' * e ω c') :=
    fun ω => by
      simp only [dotProduct]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
  simp_rw [h]
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ => hint c c']
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ fun c' _ => hint c c']
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [show (fun ω => a c * e ω c * (b c' * e ω c')) = fun ω => (a c * b c') * (e ω c * e ω c')
    by funext ω; ring, integral_const_mul]

/-- Non-vacuity of (17.26) + (17.55) as used in `fxe_white_bias`, `eq_17_58`, `eq_17_60`: for
`σᵢₜ² > 0`, Gaussian errors `ε ~ N(0, diag(σᵢₜ²))` have mean zero, finite second moments and
`E[εᵢₜεⱼₛ] = σᵢₜ²` if `(i, t) = (j, s)`, `0` otherwise. -/
theorem fxe_sw_instance (σ2 : ∀ i, τ i → ℝ) (hσ : ∀ i t, 0 < σ2 i t) :
    (∀ c, MemLp (fun x : EuclideanSpace ℝ (Σ i, τ i) => x c) 2
      (multivariateGaussian 0 ((1 : ℝ) • diagonal fun c : Σ i, τ i => σ2 c.1 c.2))) ∧
    (∀ c, ∫ x : EuclideanSpace ℝ (Σ i, τ i), x c ∂(multivariateGaussian 0
      ((1 : ℝ) • diagonal fun c : Σ i, τ i => σ2 c.1 c.2)) = 0) ∧
    ∀ c c', ∫ x : EuclideanSpace ℝ (Σ i, τ i), x c * x c' ∂(multivariateGaussian 0
      ((1 : ℝ) • diagonal fun c : Σ i, τ i => σ2 c.1 c.2)) =
      if c = c' then σ2 c.1 c.2 else 0 := by
  have hE := moments_gaussian one_pos (PosDef.diagonal fun c : Σ i, τ i => hσ c.1 c.2)
  refine ⟨hE.memLp, hE.mean_zero, fun c c' => ?_⟩
  rw [moments_second hE c c']
  simp [Matrix.diagonal_apply]

/-- Non-vacuity of the hypotheses of `fxe_cluster_unbiased` (and of `eq_17_24` with
`Σᵢ = σ²Iᵢ`): Gaussian errors `ε ~ N(0, σ²I_n)`, `σ² > 0`, have `E[εε'] = diag{σ²Iᵢ}`. -/
theorem fxe_cluster_instance {σ2 : ℝ} (hσ : 0 < σ2) :
    (∀ c, MemLp (fun x : EuclideanSpace ℝ (Σ i, τ i) => x c) 2
      (multivariateGaussian 0 (σ2 • (1 : Matrix (Σ i, τ i) (Σ i, τ i) ℝ)))) ∧
    ∀ c c', ∫ x : EuclideanSpace ℝ (Σ i, τ i), x c * x c' ∂(multivariateGaussian 0
      (σ2 • (1 : Matrix (Σ i, τ i) (Σ i, τ i) ℝ))) =
      blockDiagonal' (fun i => σ2 • (1 : Matrix (τ i) (τ i) ℝ)) c c' := by
  have hE := moments_gaussian hσ (PosDef.one (n := Σ i, τ i))
  have hB : (blockDiagonal' fun i => σ2 • (1 : Matrix (τ i) (τ i) ℝ)) =
      σ2 • (1 : Matrix (Σ i, τ i) (Σ i, τ i) ℝ) := by
    rw [← blockDiagonal'_one, ← blockDiagonal'_smul]
    rfl
  refine ⟨hE.memLp, fun c c' => ?_⟩
  rw [moments_second hE c c', hB, Matrix.smul_apply, smul_eq_mul]

/-! ### Cluster-robust covariance matrix estimation (§17.12) -/

/-- Hansen, **(17.38)**, p. 615: the cluster-robust estimator
`(Ẋ'Ẋ)⁻¹(ΣẊᵢ'ε̂ᵢε̂ᵢ'Ẋᵢ)(Ẋ'Ẋ)⁻¹`, for given residual vectors `ε̂ᵢ`. -/
noncomputable def fxeCluster (X : ∀ i, Matrix (τ i) k ℝ) (e : ∀ i, τ i → ℝ) : Matrix k k ℝ :=
  (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ *
    (∑ i, vecMulVec ((withinQ (τ i) * X i)ᵀ *ᵥ e i) ((withinQ (τ i) * X i)ᵀ *ᵥ e i)) *
    (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹

/-- Hansen, **(17.39)**, p. 615: C. Hansen's adjustment `(N/(N − 1))·V̂_fe^cluster`. -/
noncomputable def fxeCluster39 (X : ∀ i, Matrix (τ i) k ℝ) (e : ∀ i, τ i → ℝ) : Matrix k k ℝ :=
  ((Fintype.card N : ℝ) / (Fintype.card N - 1)) • fxeCluster X e

/-- Hansen, **(17.40)**, p. 616: the adjustment `((n − 1)/(n − N − k))(N/(N − 1))`. -/
noncomputable def fxeCluster40 (X : ∀ i, Matrix (τ i) k ℝ) (e : ∀ i, τ i → ℝ) : Matrix k k ℝ :=
  (((Fintype.card (Σ i, τ i) : ℝ) - 1) /
      ((Fintype.card (Σ i, τ i) : ℝ) - Fintype.card N - Fintype.card k)) • fxeCluster39 X e

omit [DecidableEq N] [Fintype N] [DecidableEq k] in
/-- Hansen, p. 616: with residuals built from the true `β` (and estimated fixed effects),
`ε̂ᵢ = Ẏᵢ − Ẋᵢβ = ε̇ᵢ = Mᵢεᵢ` and `Ẋᵢ'ε̂ᵢ = Ẋᵢ'εᵢ`. -/
theorem fxe_resid_true (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (u : N → ℝ)
    (e : (Σ i, τ i) → ℝ) (i : N) [Nonempty (τ i)] :
    withinQ (τ i) *ᵥ fxeModel X β u e i - (withinQ (τ i) * X i) *ᵥ β =
      withinQ (τ i) *ᵥ (fun t => e ⟨i, t⟩) ∧
    (withinQ (τ i) * X i)ᵀ *ᵥ (withinQ (τ i) *ᵥ fun t => e ⟨i, t⟩) =
      (withinQ (τ i) * X i)ᵀ *ᵥ fun t => e ⟨i, t⟩ := by
  refine ⟨by rw [fxeModel, eq_5_2_1, add_sub_cancel_left], ?_⟩
  rw [Matrix.mulVec_mulVec, transpose_mul, within_Q_transpose, Matrix.mul_assoc, within_Q_idem]

/-- Hansen, p. 616: if `E[εᵢεᵢ'] = Σᵢ` and errors are uncorrelated across individuals
(`E[εε'] = diag{Σᵢ}`), the idealised cluster estimator built from `ε̂ᵢ = Mᵢεᵢ` (residuals with
the true `β`) is unbiased for `V_fe`: no degree-of-freedom adjustment is needed. -/
theorem fxe_cluster_unbiased {P : Measure Ω} (X : ∀ i, Matrix (τ i) k ℝ)
    [∀ i, Nonempty (τ i)] {ε : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P)
    (S : ∀ i, Matrix (τ i) (τ i) ℝ)
    (hS : ∀ c c', ∫ ω, ε ω c * ε ω c' ∂P = blockDiagonal' S c c') (a b : k) :
    ∫ ω, fxeCluster X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) a b ∂P =
      fxeVfe X S a b := by
  set G := (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ with hG
  have hLi : ∀ i, ∀ t, MemLp (fun ω => (fun t => ε ω ⟨i, t⟩) t) 2 P := fun i t => hL ⟨i, t⟩
  have hpt : ∀ ω, fxeCluster X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) a b =
      ∑ i, ((fun t => (G * (withinQ (τ i) * X i)ᵀ) a t) ⬝ᵥ fun t => ε ω ⟨i, t⟩) *
        ((fun t => ((withinQ (τ i) * X i) * G) t b) ⬝ᵥ fun t => ε ω ⟨i, t⟩) := fun ω => by
    rw [fxeCluster, ← hG, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(fxe_resid_true X 0 0 (ε ω) i).2, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      vecMulVec_apply, Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Matrix.vecMul_vecMul]
    rw [dotProduct_comm (fun t => ((withinQ (τ i) * X i) * G) t b)]
    rfl
  have hint : ∀ i, Integrable (fun ω =>
      ((fun t => (G * (withinQ (τ i) * X i)ᵀ) a t) ⬝ᵥ fun t => ε ω ⟨i, t⟩) *
        ((fun t => ((withinQ (τ i) * X i) * G) t b) ⬝ᵥ fun t => ε ω ⟨i, t⟩)) P := fun i =>
    (fxe_memLp_dot (hLi i) _).integrable_mul (fxe_memLp_dot (hLi i) _)
  rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum Finset.univ fun i _ => hint i,
    fxeVfe, ← hG, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fxe_E_bilin (hLi i)]
  simp only [hS, blockDiagonal'_apply_eq]
  rw [show G * ((withinQ (τ i) * X i)ᵀ * S i * (withinQ (τ i) * X i)) * G =
    (G * (withinQ (τ i) * X i)ᵀ) * S i * ((withinQ (τ i) * X i) * G) by
      simp only [Matrix.mul_assoc]]
  set L := G * (withinQ (τ i) * X i)ᵀ
  set R := (withinQ (τ i) * X i) * G
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-! ### Heteroskedasticity-robust estimation: Stock–Watson (§§17.22–17.23) -/

/-- Hansen, (17.56) and pp. 626–627: the sandwich `(Ẋ'Ẋ)⁻¹(ΣᵢΣₜẊᵢₜẊᵢₜ'wᵢₜ)(Ẋ'Ẋ)⁻¹` with
weights `wᵢₜ` (`wᵢₜ = σᵢₜ²` gives (17.56), `wᵢₜ = ε̂ᵢₜ²` the White-type estimator). -/
noncomputable def fxeSand (X : ∀ i, Matrix (τ i) k ℝ) (w : ∀ i, τ i → ℝ) : Matrix k k ℝ :=
  (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ *
    (∑ i, ∑ t, w i t • vecMulVec ((withinQ (τ i) * X i) t) ((withinQ (τ i) * X i) t)) *
    (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹

omit [Fintype k] [DecidableEq k] in
/-- `A'diag(s)A = Σₜ sₜ·AₜAₜ'`. -/
theorem fxe_quad_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι k ℝ) (s : ι → ℝ) :
    Aᵀ * diagonal s * A = ∑ t, s t • vecMulVec (A t) (A t) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

omit [Fintype k] [DecidableEq k] in
/-- `A'A = Σₜ AₜAₜ'`. -/
theorem fxe_gram_rows {ι : Type*} [Fintype ι] (A : Matrix ι k ℝ) :
    Aᵀ * A = ∑ t, vecMulVec (A t) (A t) := by
  ext a b
  simp [Matrix.mul_apply, vecMulVec_apply, Matrix.sum_apply]

omit [DecidableEq N] in
/-- Hansen, **(17.56)**, p. 626: with `Σᵢ = diag(σᵢₜ²)` (serially uncorrelated, heteroskedastic
errors (17.55)), `V_fe = (Ẋ'Ẋ)⁻¹(ΣᵢΣₜẊᵢₜẊᵢₜ'σᵢₜ²)(Ẋ'Ẋ)⁻¹`. -/
theorem eq_17_56 (X : ∀ i, Matrix (τ i) k ℝ) (σ2 : ∀ i, τ i → ℝ) :
    fxeVfe X (fun i => diagonal (σ2 i)) = fxeSand X σ2 := by
  simp only [fxeVfe, fxeSand, fxe_quad_diag]

omit [DecidableEq N] in
/-- Weights constant within individuals: `fxeSand X (cᵢ) = (Ẋ'Ẋ)⁻¹(ΣẊᵢ'Ẋᵢcᵢ)(Ẋ'Ẋ)⁻¹`, the
form of `B̂_fe` in (17.58). -/
theorem fxe_sand_const (X : ∀ i, Matrix (τ i) k ℝ) (c : N → ℝ) :
    fxeSand X (fun i _ => c i) =
      (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ *
        (∑ i, c i • ((withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))) *
        (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ := by
  rw [fxeSand]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.smul_sum, fxe_gram_rows]

omit [DecidableEq N] in
/-- The sandwich is linear in the weights: a sum of fixed matrices. -/
theorem fxe_sand_expand (X : ∀ i, Matrix (τ i) k ℝ) (w : ∀ i, τ i → ℝ) :
    fxeSand X w = ∑ i, ∑ t, w i t •
      ((∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ *
        vecMulVec ((withinQ (τ i) * X i) t) ((withinQ (τ i) * X i) t) *
        (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹) := by
  rw [fxeSand, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq N] in
/-- Linearity of the sandwich in the weights. -/
theorem fxe_sand_lin (X : ∀ i, Matrix (τ i) k ℝ) (c d : ℝ) (w w' : ∀ i, τ i → ℝ) :
    fxeSand X (fun i t => c * w i t + d * w' i t) = c • fxeSand X w + d • fxeSand X w' := by
  simp only [fxe_sand_expand, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

omit [DecidableEq N] in
/-- The sandwich depends on the weights only through `ΣₜwᵢₜẊᵢₜẊᵢₜ'`. -/
theorem fxe_sand_congr (X : ∀ i, Matrix (τ i) k ℝ) (w w' : ∀ i, τ i → ℝ)
    (h : ∀ i, ∑ t, w i t • vecMulVec ((withinQ (τ i) * X i) t) ((withinQ (τ i) * X i) t) =
      ∑ t, w' i t • vecMulVec ((withinQ (τ i) * X i) t) ((withinQ (τ i) * X i) t)) :
    fxeSand X w = fxeSand X w' := by
  simp only [fxeSand]
  rw [Finset.sum_congr rfl fun i _ => h i]

omit [DecidableEq N] in
/-- Expectation of a sandwich with random weights: `E[fxeSand X w] = fxeSand X (E w)`. -/
theorem fxe_sand_expect {P : Measure Ω} (X : ∀ i, Matrix (τ i) k ℝ) (w : ∀ i, τ i → Ω → ℝ)
    (hw : ∀ i t, Integrable (w i t) P) (a b : k) :
    ∫ ω, fxeSand X (fun i t => w i t ω) a b ∂P = fxeSand X (fun i t => ∫ ω, w i t ω ∂P) a b := by
  simp only [fxe_sand_expand, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun t _ => (hw i t).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ fun t _ => (hw i t).mul_const _]
  exact Finset.sum_congr rfl fun t _ => integral_mul_const _ _

omit [Fintype N] [∀ i, Fintype (τ i)] [Fintype k] [DecidableEq k] in
/-- Hansen, (17.26) and (17.55): errors uncorrelated across all `(i, t)` with
`E εᵢₜ² = σᵢₜ²` restrict to individual `i`. -/
theorem fxe_restrict {P : Measure Ω} {ε : Ω → (Σ i, τ i) → ℝ} (σ2 : ∀ i, τ i → ℝ)
    (hS : ∀ c c', ∫ ω, ε ω c * ε ω c' ∂P = if c = c' then σ2 c.1 c.2 else 0) (i : N)
    (t s : τ i) : ∫ ω, ε ω ⟨i, t⟩ * ε ω ⟨i, s⟩ ∂P = if t = s then σ2 i t else 0 := by
  rw [hS]
  by_cases h : t = s
  · subst h
    simp
  · simp [h]

/-- Hansen, **(17.61)**, p. 628 (unbalanced; **(17.57)** for a balanced panel): with residuals
built from the true `β`, `ε̂ᵢₜ = εᵢₜ − ε̄ᵢ`, serially uncorrelated errors and
`E εᵢₜ² = σᵢₜ²`, `E ε̂ᵢₜ² = ((Tᵢ − 2)/Tᵢ)σᵢₜ² + σ̄ᵢ²/Tᵢ` with `σ̄ᵢ² = Tᵢ⁻¹Σₜσᵢₜ²`. -/
theorem eq_17_61 (ι : Type*) [Fintype ι] [DecidableEq ι] {P : Measure Ω} {e : Ω → ι → ℝ}
    (hL : ∀ t, MemLp (fun ω => e ω t) 2 P) (σ2 : ι → ℝ)
    (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) (t : ι) :
    ∫ ω, (withinQ ι *ᵥ e ω) t ^ 2 ∂P =
      ((Fintype.card ι - 2) / Fintype.card ι) * σ2 t +
        (∑ s, σ2 s) / Fintype.card ι / Fintype.card ι := by
  have : Nonempty ι := ⟨t⟩
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h : ∀ ω, (withinQ ι *ᵥ e ω) t ^ 2 =
      ((fun s => withinQ ι t s) ⬝ᵥ e ω) * ((fun s => withinQ ι t s) ⬝ᵥ e ω) := fun ω => sq _
  simp_rw [h]
  rw [fxe_E_bilin hL]
  simp only [hS, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    within_Q_apply]
  have key : ∀ c, ((if t = c then (1 : ℝ) else 0) - (Fintype.card ι : ℝ)⁻¹) *
      ((if t = c then (1 : ℝ) else 0) - (Fintype.card ι : ℝ)⁻¹) * σ2 c =
      (if t = c then (1 - 2 * (Fintype.card ι : ℝ)⁻¹) * σ2 c else 0) +
        (Fintype.card ι : ℝ)⁻¹ ^ 2 * σ2 c := fun c => by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun c _ => key c, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum]
  field_simp

/-- Hansen, **(17.57)**, p. 627, and Exercise 17.10: in a balanced panel (`Tᵢ = T`),
`E ε̂ᵢₜ² = ((T − 2)/T)σᵢₜ² + σ̄ᵢ²/T`, `σ̄ᵢ² = T⁻¹Σₜσᵢₜ²`. -/
theorem eq_17_57 (ι : Type*) [Fintype ι] [DecidableEq ι] {T : ℕ} (hT : Fintype.card ι = T)
    {P : Measure Ω} {e : Ω → ι → ℝ} (hL : ∀ t, MemLp (fun ω => e ω t) 2 P) (σ2 : ι → ℝ)
    (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) (t : ι) :
    ∫ ω, (withinQ ι *ᵥ e ω) t ^ 2 ∂P = ((T - 2) / T) * σ2 t + ((∑ s, σ2 s) / T) / T := by
  rw [eq_17_61 ι hL σ2 hS t, hT]

/-- Hansen, **(17.62)**, p. 628 (and (17.59) for a balanced panel): for `Tᵢ ≥ 2`,
`σ̂ᵢ² = (Tᵢ − 1)⁻¹Σₜε̂ᵢₜ²` has `E σ̂ᵢ² = σ̄ᵢ²`. -/
theorem eq_17_62 (ι : Type*) [Fintype ι] [DecidableEq ι] (h2 : 2 ≤ Fintype.card ι)
    {P : Measure Ω} {e : Ω → ι → ℝ} (hL : ∀ t, MemLp (fun ω => e ω t) 2 P) (σ2 : ι → ℝ)
    (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) :
    ∫ ω, (∑ t, (withinQ ι *ᵥ e ω) t ^ 2) / (Fintype.card ι - 1) ∂P =
      (∑ s, σ2 s) / Fintype.card ι := by
  have hT : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hT1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h2
    linarith
  have hint : ∀ t, Integrable (fun ω => (withinQ ι *ᵥ e ω) t ^ 2) P := fun t =>
    (fxe_memLp_dot hL (fun s => withinQ ι t s)).integrable_sq
  rw [integral_div, integral_finsetSum Finset.univ fun t _ => hint t]
  simp only [eq_17_61 ι hL σ2 hS]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- Hansen, **(17.59)**, p. 627, and Exercise 17.11(a): balanced panel with `T ≥ 2`,
`E σ̂ᵢ² = σ̄ᵢ²` for `σ̂ᵢ² = (T − 1)⁻¹Σₜε̂ᵢₜ²`. -/
theorem eq_17_59 (ι : Type*) [Fintype ι] [DecidableEq ι] {T : ℕ} (hT : Fintype.card ι = T)
    (h2 : 2 ≤ T) {P : Measure Ω} {e : Ω → ι → ℝ} (hL : ∀ t, MemLp (fun ω => e ω t) 2 P)
    (σ2 : ι → ℝ) (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) :
    ∫ ω, (∑ t, (withinQ ι *ᵥ e ω) t ^ 2) / (T - 1) ∂P = (∑ s, σ2 s) / T := by
  subst hT
  exact eq_17_62 ι h2 hL σ2 hS

/-- Hansen, p. 626: the White-type estimator `V̂_fe` with the degree-of-freedom factor
`n/(n − N) = T/(T − 1)` (balanced panel, "setting `k = 0`", p. 627). -/
noncomputable def fxeWhite (T : ℕ) (X : ∀ i, Matrix (τ i) k ℝ) (e : ∀ i, τ i → ℝ) :
    Matrix k k ℝ :=
  ((T : ℝ) / (T - 1)) • fxeSand X (fun i t => e i t ^ 2)

/-- Hansen, **(17.58)**, p. 627: the Stock–Watson estimator
`Ṽ_fe = ((T − 1)/(T − 2))(V̂_fe − B̂_fe/(T − 1))`, `B̂_fe = (Ẋ'Ẋ)⁻¹(ΣẊᵢ'Ẋᵢσ̂ᵢ²)(Ẋ'Ẋ)⁻¹`
(`fxe_sand_const`), `σ̂ᵢ² = (T − 1)⁻¹Σₜε̂ᵢₜ²` (17.59). -/
noncomputable def fxeSW (T : ℕ) (X : ∀ i, Matrix (τ i) k ℝ) (e : ∀ i, τ i → ℝ) :
    Matrix k k ℝ :=
  (((T : ℝ) - 1) / (T - 2)) • (fxeWhite T X e -
    (1 / ((T : ℝ) - 1)) • fxeSand X (fun i _ => (∑ t, e i t ^ 2) / ((T : ℝ) - 1)))

/-- Hansen, p. 627: in a balanced panel with residuals from the true `β`, serially
uncorrelated errors and `E εᵢₜ² = σᵢₜ²`,
`E V̂_fe = ((T − 2)/(T − 1))V_fe + (T − 1)⁻¹(Ẋ'Ẋ)⁻¹(ΣẊᵢ'Ẋᵢσ̄ᵢ²)(Ẋ'Ẋ)⁻¹`: `V̂_fe` is biased
unless the errors are homoskedastic. -/
theorem fxe_white_bias {P : Measure Ω} (X : ∀ i, Matrix (τ i) k ℝ)
    {ε : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) (σ2 : ∀ i, τ i → ℝ)
    (hS : ∀ c c', ∫ ω, ε ω c * ε ω c' ∂P = if c = c' then σ2 c.1 c.2 else 0) {T : ℕ}
    (hT : ∀ i, Fintype.card (τ i) = T) (h2 : 2 ≤ T) (a b : k) :
    ∫ ω, fxeWhite T X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) a b ∂P =
      ((((T : ℝ) - 2) / (T - 1)) • fxeVfe X (fun i => diagonal (σ2 i)) +
        (1 / ((T : ℝ) - 1)) • fxeSand X (fun i _ => (∑ s, σ2 i s) / T)) a b := by
  have hint : ∀ i t, Integrable (fun ω => (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) P :=
    fun i t => (fxe_memLp_dot (fun s => hL ⟨i, s⟩) (fun s => withinQ (τ i) t s)).integrable_sq
  have h2' : (2 : ℝ) ≤ T := by exact_mod_cast h2
  have hT1 : (T : ℝ) - 1 ≠ 0 := by linarith
  have hT0 : (T : ℝ) ≠ 0 := by linarith
  simp only [fxeWhite, Matrix.smul_apply, smul_eq_mul]
  rw [integral_const_mul,
    fxe_sand_expect X (fun i t ω => (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) hint, eq_17_56]
  have hw : (fun i t => ∫ ω, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 ∂P) =
      fun i t => ((T - 2) / T) * σ2 i t + (1 / T) * ((∑ s, σ2 i s) / T) := by
    funext i t
    rw [eq_17_57 (τ i) (hT i) (fun s => hL ⟨i, s⟩) (σ2 i) (fxe_restrict σ2 hS i) t]
    ring
  rw [hw, fxe_sand_lin X _ _ σ2 (fun i _ => (∑ s, σ2 i s) / T)]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- Hansen, **(17.58)**, p. 627, and Exercise 17.11(b): in a balanced panel with `T ≥ 3`,
residuals from the true `β`, serially uncorrelated errors and `E εᵢₜ² = σᵢₜ²`, the
Stock–Watson estimator is unbiased: `E Ṽ_fe = V_fe` (entrywise). -/
theorem eq_17_58 {P : Measure Ω} (X : ∀ i, Matrix (τ i) k ℝ)
    {ε : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) (σ2 : ∀ i, τ i → ℝ)
    (hS : ∀ c c', ∫ ω, ε ω c * ε ω c' ∂P = if c = c' then σ2 c.1 c.2 else 0) {T : ℕ}
    (hT : ∀ i, Fintype.card (τ i) = T) (h3 : 3 ≤ T) (a b : k) :
    ∫ ω, fxeSW T X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) a b ∂P =
      fxeVfe X (fun i => diagonal (σ2 i)) a b := by
  have h3' : (3 : ℝ) ≤ T := by exact_mod_cast h3
  have hT1 : (T : ℝ) - 1 ≠ 0 := by linarith
  have hT2 : (T : ℝ) - 2 ≠ 0 := by linarith
  have hsq : ∀ i t, Integrable (fun ω => (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) P :=
    fun i t => (fxe_memLp_dot (fun s => hL ⟨i, s⟩) (fun s => withinQ (τ i) t s)).integrable_sq
  have hsig : ∀ i, Integrable (fun ω =>
      (∑ t, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) / ((T : ℝ) - 1)) P := fun i =>
    (integrable_finsetSum Finset.univ fun t _ => hsq i t).div_const _
  have hpt : ∀ ω, fxeSW T X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) =
      fxeSand X (fun i t => ((T : ℝ) / (T - 2)) *
          (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 +
        (-1 / ((T : ℝ) - 2)) *
          ((∑ t, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) / ((T : ℝ) - 1))) := fun ω => by
    rw [fxe_sand_lin X _ _ (fun i t => (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2)
      (fun i _ => (∑ t, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) / ((T : ℝ) - 1)),
      fxeSW, fxeWhite, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    · field_simp
    · field_simp
  have hint : ∀ i t, Integrable (fun ω => ((T : ℝ) / (T - 2)) *
      (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 + (-1 / ((T : ℝ) - 2)) *
      ((∑ t, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) / ((T : ℝ) - 1))) P := fun i t =>
    ((hsq i t).const_mul _).add ((hsig i).const_mul _)
  rw [integral_congr_ae (ae_of_all _ fun ω => congrFun (congrFun (hpt ω) a) b),
    fxe_sand_expect X _ hint, eq_17_56]
  congr 1
  funext i t
  rw [integral_add ((hsq i t).const_mul _) ((hsig i).const_mul _), integral_const_mul,
    integral_const_mul, eq_17_57 (τ i) (hT i) (fun s => hL ⟨i, s⟩) (σ2 i) (fxe_restrict σ2 hS i) t,
    eq_17_59 (τ i) (hT i) (by omega) (fun s => hL ⟨i, s⟩) (σ2 i) (fxe_restrict σ2 hS i)]
  field_simp
  ring

/-- Hansen, **(17.60)**, p. 627: the unbalanced Stock–Watson-type estimator
`Ṽ_fe = (Ẋ'Ẋ)⁻¹Ω̃_fe(Ẋ'Ẋ)⁻¹`, `Ω̃_fe = ΣᵢΣₜẊᵢₜẊᵢₜ'[((Tᵢε̂ᵢₜ² − σ̂ᵢ²)/(Tᵢ − 2))1{Tᵢ > 2} +
(Tᵢε̂ᵢₜ²/(Tᵢ − 1))1{Tᵢ = 2}]`, `σ̂ᵢ² = (Tᵢ − 1)⁻¹Σₜε̂ᵢₜ²`. -/
noncomputable def fxeSWu (X : ∀ i, Matrix (τ i) k ℝ) (e : ∀ i, τ i → ℝ) : Matrix k k ℝ :=
  fxeSand X fun i t =>
    ((Fintype.card (τ i) * e i t ^ 2 - (∑ s, e i s ^ 2) / ((Fintype.card (τ i) : ℝ) - 1)) /
      ((Fintype.card (τ i) : ℝ) - 2)) * (if 2 < Fintype.card (τ i) then 1 else 0) +
    (Fintype.card (τ i) * e i t ^ 2 / ((Fintype.card (τ i) : ℝ) - 1)) *
      (if Fintype.card (τ i) = 2 then 1 else 0)

omit [Fintype k] [DecidableEq k] in
/-- `1'Ẋᵢ = 0`: the columns of `MᵢA` sum to zero. -/
theorem fxe_colsum {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : Matrix ι k ℝ)
    (a : k) : ∑ t, (withinQ ι * A) t a = 0 := by
  have h1 : ∀ s, ∑ t, withinQ ι t s = 0 := fun s => by
    simpa [vecMul, dotProduct] using congrFun (within_vecMul_Q_one (ι := ι)) s
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, h1]

omit [Fintype k] [DecidableEq k] in
/-- With `Tᵢ = 2`, `Ẋᵢ₁ = −Ẋᵢ₂`, so `ẊᵢₜẊᵢₜ'` does not depend on `t` and
`Σₜ σ̄ᵢ²ẊᵢₜẊᵢₜ' = Σₜ σᵢₜ²ẊᵢₜẊᵢₜ'` (the `Tᵢ = 2` branch of (17.60)). -/
theorem fxe_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (h2 : Fintype.card ι = 2)
    (A : Matrix ι k ℝ) (σ2 : ι → ℝ) :
    ∑ t, ((∑ s, σ2 s) / 2) • vecMulVec ((withinQ ι * A) t) ((withinQ ι * A) t) =
      ∑ t, σ2 t • vecMulVec ((withinQ ι * A) t) ((withinQ ι * A) t) := by
  obtain ⟨x, y, hxy, hu⟩ := Finset.card_eq_two.1
    (by rw [Finset.card_univ]; exact h2 : (Finset.univ : Finset ι).card = 2)
  have : Nonempty ι := ⟨x⟩
  have hcol : ∀ a, (withinQ ι * A) y a = -(withinQ ι * A) x a := fun a => by
    have h := fxe_colsum A a
    rw [hu, Finset.sum_pair hxy] at h
    linarith
  have hvv : vecMulVec ((withinQ ι * A) y) ((withinQ ι * A) y) =
      vecMulVec ((withinQ ι * A) x) ((withinQ ι * A) x) := by
    ext a b
    simp only [vecMulVec_apply, hcol]
    ring
  rw [hu, Finset.sum_pair hxy, Finset.sum_pair hxy, Finset.sum_pair hxy, hvv, ← add_smul,
    ← add_smul]
  congr 1
  ring

/-- `Mᵢ = 0` when `Tᵢ = 1`. -/
theorem fxe_Q_card_one {ι : Type*} [Fintype ι] [DecidableEq ι] (h1 : Fintype.card ι = 1) :
    withinQ ι = 0 := by
  ext t s
  have hts : t = s := Fintype.card_le_one_iff.mp h1.le t s
  rw [within_Q_apply, h1]
  simp [hts]

/-- Hansen, **(17.60)**, p. 628, and Exercise 17.12(c): in an unbalanced panel with residuals
from the true `β`, serially uncorrelated errors and `E εᵢₜ² = σᵢₜ²`, the estimator (17.60) is
unbiased for `V_fe`; the `Tᵢ = 2` branch is unbiased only after summing over `t`
(`fxe_pair`), and individuals with `Tᵢ = 1` contribute nothing (`Ẋᵢ = 0`). -/
theorem eq_17_60 [∀ i, Nonempty (τ i)] {P : Measure Ω} (X : ∀ i, Matrix (τ i) k ℝ)
    {ε : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) (σ2 : ∀ i, τ i → ℝ)
    (hS : ∀ c c', ∫ ω, ε ω c * ε ω c' ∂P = if c = c' then σ2 c.1 c.2 else 0) (a b : k) :
    ∫ ω, fxeSWu X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) a b ∂P =
      fxeVfe X (fun i => diagonal (σ2 i)) a b := by
  have hsq : ∀ i t, Integrable (fun ω => (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) P :=
    fun i t => (fxe_memLp_dot (fun s => hL ⟨i, s⟩) (fun s => withinQ (τ i) t s)).integrable_sq
  have hsig : ∀ i, Integrable (fun ω => (∑ t, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) /
      ((Fintype.card (τ i) : ℝ) - 1)) P := fun i =>
    (integrable_finsetSum Finset.univ fun t _ => hsq i t).div_const _
  have hint : ∀ i t, Integrable (fun ω =>
      ((Fintype.card (τ i) * (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 -
          (∑ s, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) s ^ 2) /
            ((Fintype.card (τ i) : ℝ) - 1)) / ((Fintype.card (τ i) : ℝ) - 2)) *
        (if 2 < Fintype.card (τ i) then 1 else 0) +
      (Fintype.card (τ i) * (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 /
          ((Fintype.card (τ i) : ℝ) - 1)) * (if Fintype.card (τ i) = 2 then 1 else 0)) P :=
    fun i t => (((((hsq i t).const_mul _).sub (hsig i)).div_const _).mul_const _).add
      ((((hsq i t).const_mul _).div_const _).mul_const _)
  simp only [fxeSWu]
  rw [fxe_sand_expect X _ hint, eq_17_56]
  refine congrFun (congrFun (fxe_sand_congr X _ σ2 fun i => ?_) a) b
  have hE1 := eq_17_61 (τ i) (fun s => hL ⟨i, s⟩) (σ2 i) (fxe_restrict σ2 hS i)
  set Tr : ℝ := (Fintype.card (τ i) : ℝ) with hTr
  set I1 : ℝ := if 2 < Fintype.card (τ i) then 1 else 0 with hI1
  set I2 : ℝ := if Fintype.card (τ i) = 2 then 1 else 0 with hI2
  have hEw : ∀ t, ∫ ω, ((Tr * (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 -
          (∑ s, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) s ^ 2) / (Tr - 1)) / (Tr - 2)) * I1 +
      (Tr * (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 / (Tr - 1)) * I2 ∂P =
      (Tr / (Tr - 2) * I1 + Tr / (Tr - 1) * I2) *
          ∫ ω, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 ∂P +
        (-1 / (Tr - 2) * I1) *
          ∫ ω, (∑ s, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) s ^ 2) / (Tr - 1) ∂P := fun t => by
    have h := integral_add ((hsq i t).const_mul (Tr / (Tr - 2) * I1 + Tr / (Tr - 1) * I2))
      ((hsig i).const_mul (-1 / (Tr - 2) * I1))
    rw [integral_const_mul, integral_const_mul] at h
    rw [← h]
    congr 1
    funext ω
    ring
  simp only [hEw, hE1]
  rcases lt_trichotomy (Fintype.card (τ i)) 2 with hlt | heq | hgt
  · have h1 : Fintype.card (τ i) = 1 := by
      have := Fintype.card_pos (α := τ i)
      omega
    have h0 : ∀ x, (0 : Matrix (τ i) k ℝ) x = 0 := fun x => rfl
    simp [fxe_Q_card_one h1, h0]
  · rw [← fxe_pair heq (X i) (σ2 i)]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    have hI1' : I1 = 0 := by rw [hI1]; simp [heq]
    have hI2' : I2 = 1 := by rw [hI2]; simp [heq]
    have hT' : Tr = 2 := by rw [hTr, heq]; norm_num
    rw [hI1', hI2', hT']
    norm_num
    ring
  · have h2 : ¬ Fintype.card (τ i) = 2 := by omega
    have hE2 := eq_17_62 (τ i) hgt.le (fun s => hL ⟨i, s⟩) (σ2 i) (fxe_restrict σ2 hS i)
    rw [← hTr] at hE2
    rw [hE2]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    have hI1' : I1 = 1 := by rw [hI1]; simp [hgt]
    have hI2' : I2 = 0 := by rw [hI2]; simp [h2]
    have h2' : (2 : ℝ) < Tr := by rw [hTr]; exact_mod_cast hgt
    have hT0 : Tr ≠ 0 := by linarith
    have hT2 : Tr - 2 ≠ 0 := by linarith
    rw [hI1', hI2']
    field_simp
    ring

/-! ### Exercises 17.2 and 17.3 -/

/-- Hansen, Exercise 17.3, p. 651, corrected: summed over the periods, demeaning reduces
variance, `Σₜ var(Ẋᵢₜ) ≤ Σₜ var(Xᵢₜ)`, i.e. `tr(MᵢΣMᵢ) ≤ tr Σ` for `Σ = var(Xᵢ)`; the
difference is `tr(PᵢΣPᵢ) = Σₜ var(X̄ᵢ) ≥ 0`. -/
theorem exercise_17_3 (ι : Type*) [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Ω → ι → ℝ} (hx : ∀ t, MemLp (fun ω => x ω t) 2 P) :
    ∑ t, Var[fun ω => (withinQ ι *ᵥ x ω) t; P] ≤ ∑ t, Var[fun ω => x ω t; P] := by
  have hv : ∀ A : Matrix ι ι ℝ,
      ∑ t, Var[fun ω => (A *ᵥ x ω) t; P] = (A * varMat P x * Aᵀ).trace := fun A => by
    rw [← moments_varMat_affine hx 0 A, Matrix.trace]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Matrix.diag, varMat, crossCov, Matrix.of_apply, zero_add]
    exact (covariance_self (X := fun ω => (A *ᵥ x ω) t)
      (fxe_memLp_dot hx (fun s => A t s)).aestronglyMeasurable.aemeasurable).symm
  have h1 := hv 1
  simp only [Matrix.one_mulVec, Matrix.one_mul, transpose_one, Matrix.mul_one] at h1
  have hR := hv (1 - withinQ ι)
  have hnn : 0 ≤ ((1 - withinQ ι) * varMat P x * (1 - withinQ ι)ᵀ).trace := by
    rw [← hR]
    exact Finset.sum_nonneg fun t _ => variance_nonneg _ _
  have hRt : (1 - withinQ ι)ᵀ = 1 - withinQ ι := by
    rw [transpose_sub, transpose_one, within_Q_transpose]
  have hRR : (1 - withinQ ι) * (1 - withinQ ι) = 1 - withinQ ι := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, within_Q_idem]
    abel
  have e1 : (withinQ ι * varMat P x * (withinQ ι)ᵀ).trace = (varMat P x * withinQ ι).trace := by
    rw [within_Q_transpose, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      within_Q_idem]
  have e2 : ((1 - withinQ ι) * varMat P x * (1 - withinQ ι)ᵀ).trace =
      (varMat P x * (1 - withinQ ι)).trace := by
    rw [hRt, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hRR]
  have e3 : (varMat P x * withinQ ι).trace + (varMat P x * (1 - withinQ ι)).trace =
      (varMat P x).trace := by
    rw [← Matrix.trace_add, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  rw [hv, h1]
  linarith

/-- The `3 × 2` loading matrix of the counterexample to Exercise 17.3:
`X₁ = Z₁`, `X₂ = Z₂`, `X₃ = −Z₂`. -/
def fxeEx3A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, -1]

/-- The law `N(0, I₂)` of `Z = (Z₁, Z₂)` (two independent standard normals). -/
noncomputable def fxeEx3P : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Hansen, Exercise 17.3, p. 651, is false as printed for a single period: with `T = 3`,
`X = AZ`, `Z ~ N(0, I₂)` (so `X₁` is uncorrelated with — for the Gaussian law, independent of —
`(X₂, X₃)`, `X₃ = −X₂`, unit variances), `var(Ẋ₂) = 10/9 > 1 = var(X₂)`. -/
theorem exercise_17_3_printed_false :
    varMat fxeEx3P (fun z : EuclideanSpace ℝ (Fin 2) => fxeEx3A *ᵥ fun j => z j) =
      !![1, 0, 0; 0, 1, -1; 0, -1, 1] ∧
    (∀ z : EuclideanSpace ℝ (Fin 2), (fxeEx3A *ᵥ fun j => z j) 2 = -(fxeEx3A *ᵥ fun j => z j) 1) ∧
    Var[fun z : EuclideanSpace ℝ (Fin 2) => (fxeEx3A *ᵥ fun j => z j) 1; fxeEx3P] = 1 ∧
    Var[fun z : EuclideanSpace ℝ (Fin 2) =>
      (withinQ (Fin 3) *ᵥ (fxeEx3A *ᵥ fun j => z j)) 1; fxeEx3P] = 10 / 9 := by
  have hE : ErrorMoments (Fin 2) fxeEx3P (fun z : EuclideanSpace ℝ (Fin 2) => fun i => z i) 1 1 :=
    moments_gaussian one_pos PosDef.one
  have : IsProbabilityMeasure fxeEx3P := by
    rw [fxeEx3P]
    infer_instance
  have hV : ∀ B : Matrix (Fin 3) (Fin 2) ℝ,
      varMat fxeEx3P (fun z : EuclideanSpace ℝ (Fin 2) => B *ᵥ fun j => z j) = B * Bᵀ :=
    fun B => by
      have h := moments_varMat_affine hE.memLp 0 B
      simp only [zero_add] at h
      rw [h, hE.var_eq, one_smul, Matrix.mul_one]
  have hVar : ∀ B : Matrix (Fin 3) (Fin 2) ℝ, ∀ t,
      Var[fun z : EuclideanSpace ℝ (Fin 2) => (B *ᵥ fun j => z j) t; fxeEx3P] = (B * Bᵀ) t t :=
    fun B t => by
      rw [← covariance_self (X := fun z : EuclideanSpace ℝ (Fin 2) => (B *ᵥ fun j => z j) t)
        (fxe_memLp_dot hE.memLp (fun s => B t s)).aestronglyMeasurable.aemeasurable, ← hV B]
      simp [varMat, crossCov]
  refine ⟨?_, fun z => ?_, ?_, ?_⟩
  · rw [hV]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fxeEx3A, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [fxeEx3A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hVar]
    simp [fxeEx3A, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Matrix.mulVec_mulVec]
    rw [hVar]
    simp [fxeEx3A, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, within_Q_apply]
    norm_num

/-- The uniform law on `{−1, 1}²`: `(ε₁, ε₂)` independent, each `±1` with probability `1/2`. -/
noncomputable def fxeFour : Measure (ℝ × ℝ) :=
  (4⁻¹ : ENNReal) • (Measure.dirac (1, 1) + Measure.dirac (1, -1) + Measure.dirac (-1, 1) +
    Measure.dirac (-1, -1))

/-- Integrals against `fxeFour` are averages over the four points. -/
theorem fxe_four_integral (f : ℝ × ℝ → ℝ) :
    ∫ ω, f ω ∂fxeFour = (f (1, 1) + f (1, -1) + f (-1, 1) + f (-1, -1)) / 4 := by
  have hd : ∀ a : ℝ × ℝ, Integrable f (Measure.dirac a) := fun a => integrable_dirac enorm_lt_top
  rw [fxeFour, integral_smul_measure,
    integral_add_measure (((hd _).add_measure (hd _)).add_measure (hd _)) (hd _),
    integral_add_measure ((hd _).add_measure (hd _)) (hd _), integral_add_measure (hd _) (hd _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The regressor of the counterexample to Exercise 17.2: `X₁ = 0`, `X₂ = ε₁`. -/
def fxeEx2X (ω : ℝ × ℝ) : Matrix (Fin 2) Unit ℝ := Matrix.of fun t _ => if t = 0 then 0 else ω.1

/-- The errors of the counterexample to Exercise 17.2: `(ε₁, ε₂) = ω`. -/
def fxeEx2e (ω : ℝ × ℝ) : Fin 2 → ℝ := fun t => if t = 0 then ω.1 else ω.2

/-- The fixed-effects estimator in the counterexample at a support point:
`β̂_fe = β + ε₁ε₂ − 1`. -/
theorem fxe_ex2_point (β : Unit → ℝ) (a b : ℝ) (ha : a ^ 2 = 1) :
    pnlFE (N := Unit) (τ := fun _ => Fin 2) (fun _ => fxeEx2X (a, b))
      (fun _ => fxeEx2X (a, b) *ᵥ β + fxeEx2e (a, b)) () = β () + a * b - 1 := by
  have hA : (∑ _ : Unit, (fxeEx2X (a, b))ᵀ * withinQ (Fin 2) * fxeEx2X (a, b)) =
      (2⁻¹ : ℝ) • (1 : Matrix Unit Unit ℝ) := by
    ext u v
    simp [fxeEx2X, Matrix.mul_apply, Fin.sum_univ_two, within_Q_apply]
    linear_combination ha / 2
  have hAi : (∑ _ : Unit, (fxeEx2X (a, b))ᵀ * withinQ (Fin 2) * fxeEx2X (a, b))⁻¹ =
      (2 : ℝ) • (1 : Matrix Unit Unit ℝ) := by
    rw [hA]
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul, Matrix.one_mul]
    norm_num
  rw [pnlFE, hAi]
  simp [fxeEx2X, fxeEx2e, Matrix.mulVec, dotProduct, Fin.sum_univ_two, within_Q_apply,
    Matrix.mul_apply]
  linear_combination (β () - 1) * ha

/-- Hansen, Exercise 17.2, p. 651: `E[εᵢₜ|Xᵢₜ] = 0` is not sufficient for `β̂_fe` to be unbiased.
With `N = 1`, `T = 2`, `k = 1`, `ε₁, ε₂ = ±1` independent and equally likely, `X₁ = 0`,
`X₂ = ε₁`: `E[g(Xₜ)εₜ] = 0` for every `g` and `t` (so `E[εₜ|Xₜ] = 0`), but
`E[β̂_fe] − β = −1`. Strict exogeneity (17.18) fails: `X₂` depends on `ε₁`. -/
theorem exercise_17_2 (β : Unit → ℝ) :
    fxeFour Set.univ = 1 ∧
    (∀ (g : ℝ → ℝ) (t : Fin 2), ∫ ω, g (fxeEx2X ω t ()) * fxeEx2e ω t ∂fxeFour = 0) ∧
    ∫ ω, (pnlFE (N := Unit) (τ := fun _ => Fin 2) (fun _ => fxeEx2X ω)
      (fun _ => fxeEx2X ω *ᵥ β + fxeEx2e ω) () - β ()) ∂fxeFour = -1 := by
  refine ⟨?_, fun g t => ?_, ?_⟩
  · have h : (4⁻¹ : ENNReal) + 4⁻¹ + 4⁻¹ + 4⁻¹ = 1 := by
      rw [show (4⁻¹ : ENNReal) + 4⁻¹ + 4⁻¹ + 4⁻¹ = 4 * 4⁻¹ by ring,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    simpa [fxeFour, Measure.add_apply] using h
  · rw [fxe_four_integral]
    fin_cases t <;> simp [fxeEx2X, fxeEx2e]
  · rw [fxe_four_integral, fxe_ex2_point β 1 1 (by norm_num), fxe_ex2_point β 1 (-1) (by norm_num),
      fxe_ex2_point β (-1) 1 (by norm_num), fxe_ex2_point β (-1) (-1) (by norm_num)]
    ring

end Hansen.PanelData
