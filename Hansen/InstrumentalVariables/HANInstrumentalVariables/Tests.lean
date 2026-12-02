/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANInstrumentalVariables.Asymptotics
import HANInstrumentalVariables.Estimators
import HANInstrumentalVariables.LIML
import HANNormalRegression.LikelihoodRatio
import HAYSingleEquationGMM.CTest

/-!
# Control functions, endogeneity and overidentification tests (Hansen §§12.26, 12.28–12.32)

Hansen, *Econometrics* (2022), §12.26, pp. 365–366, and §§12.28–12.32, pp. 370–381.

Algebra (data matrices):
* (12.60)–(12.61) (`eq_12_61`): least squares of `Y` on `(X, Û₂)`, `Û₂ = M_ZX₂` the reduced-form
  residuals (the control function regression), gives the 2SLS coefficient on `X`; the key step
  `M_{Û₂}X = P_ZX` (`tests_ann_control`);
* the Durbin–Wu–Hausman step (p. 374, `tests_dwh_contrast`): `β̂₁ − β̃₁ = (X₁'X₁)⁻¹X₁'X₂(β̃₂ − β̂₂)`
  for any two estimators satisfying the `X₁` normal equations (OLS and 2SLS do,
  `tests_tsls_normal_X1`), so the full contrast carries no information beyond `β̂₂ − β̃₂`;
* Basmann's statistic is an increasing function of Sargan's (p. 377, `tests_basmann`); Sargan's
  statistic and 2SLS are invariant to `Z ↦ ZC` (p. 378, `tests_rotation`).

Distribution theory:
* **Theorem 12.10** (`theorem_12_10`): with `Â = A(X, Z)` and `v | X, Z ~ N(0, σ²)`, conditional on
  `(X, Z)` the regressors `Ŵ = (W₁, Ŵ₂)` are fixed and under `H₀ : β₂ = 0` the `F` statistic is
  exactly `F_{q,n−k}` and each `t`-statistic is exactly `t_{n−k}` (Hansen Ch 5's
  `theorem_5_13`, `theorem_5_12`). The printed claim that the `t`-statistics are exactly
  `N(0, 1)` is not right for the homoskedastic `t`-statistic (corrections).
* **Theorem 12.15** (`theorem_12_15`): `e | X, Z ~ N(0, σ²)` ⇒ the control-function `F` statistic
  for `α = 0` is exactly `F(k₂, n − k₁ − 2k₂)` (Ch 5's `theorem_5_13` with regressors `(X, Û₂)`).
* **Theorem 12.16** (`theorem_12_16`): Sargan's `S →d χ²_{ℓ−k}` under Assumption 12.2 and
  `E[e² | Z] = σ²` (Hayashi's Proposition 3.9(d), `prop_3_9_d`), with the size statement.
* **Theorem 12.17** (`theorem_12_17`): the Sargan difference `C = S − S_a` and `C*` (with the
  full-sample `σ̂²`) are both `→d χ²_{ℓ_b}` (Hayashi's Proposition 3.7, `prop_3_7`, applied with
  `Ŝ = σ̂²Q̂_ZZ` and `Ŝ₁₁ = σ̃²Q̂_{Z_aZ_a}` or `σ̂²Q̂_{Z_aZ_a}`).
-/

namespace Hansen.InstrumentalVariables

open Matrix Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS Hayashi.SingleEquationGMM
open Hansen.LeastSquaresAlgebra

variable {m k l : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype l]
  [DecidableEq l]

/-! ### The control function regression -/

/-- Hansen, p. 371: with `X = [Z₁, X₂]`, `Z₁ = ZS`, and `Û₂ = M_ZX₂`, `M_{Û₂}X = [Z₁, P_ZX₂] =
P_ZX` (`Û₂'Z₁ = 0` and `Û₂'X₂ = Û₂'Û₂`). -/
theorem tests_ann_control {k₁ k₂ : Type*} [Fintype k₂]
    [DecidableEq k₂] (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (X2 : Matrix m k₂ ℝ) (hU : ((annMat Z * X2)ᵀ * (annMat Z * X2)).det ≠ 0) :
    annMat (annMat Z * X2) * fromCols (Z * S) X2 = projMat Z * fromCols (Z * S) X2 := by
  have hMZ1 : annMat Z * (Z * S) = 0 := by
    rw [annMat, Matrix.sub_mul, Matrix.one_mul,
      Hayashi.SingleEquationGMM.tsls_predetermined Z hZ S, sub_self]
  set U := annMat Z * X2
  have hUt : Uᵀ = X2ᵀ * annMat Z := by rw [transpose_mul, idem_annMat_transpose]
  have hUZ1 : Uᵀ * (Z * S) = 0 := by rw [hUt, Matrix.mul_assoc, hMZ1, Matrix.mul_zero]
  have hUX2 : Uᵀ * X2 = Uᵀ * U := by
    rw [hUt, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (annMat Z),
      idem_annMat_idempotent Z hZ]
  have h1 : annMat U * (Z * S) = Z * S := by
    rw [annMat, Matrix.sub_mul, Matrix.one_mul, projMat, Matrix.mul_assoc, hUZ1,
      Matrix.mul_zero, sub_zero]
  have h2 : annMat U * X2 = projMat Z * X2 := by
    rw [annMat, Matrix.sub_mul, Matrix.one_mul, projMat, Matrix.mul_assoc, hUX2,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hU), Matrix.mul_one]
    simp only [U, annMat, Matrix.sub_mul, Matrix.one_mul]
    abel
  rw [Matrix.mul_fromCols, Matrix.mul_fromCols, h1, h2,
    Hayashi.SingleEquationGMM.tsls_predetermined Z hZ S]

/-- Hansen, **(12.61)**, pp. 370–371: least squares of `Y` on `(X, Û₂)` gives
`β̂ = (X̃'X̃)⁻¹X̃'Y` with `X̃ = M_{Û₂}X = P_ZX`, i.e. `β̂ = (X'P_ZX)⁻¹X'P_ZY = β̂_2sls`: the control
function estimator of `β` is 2SLS (FWL, Hansen Ch 3's `eq_3_39`). -/
theorem eq_12_61 {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ) (X2 : Matrix m k₂ ℝ)
    (hU : ((annMat Z * X2)ᵀ * (annMat Z * X2)).det ≠ 0)
    (hX : ((fromCols (fromCols (Z * S) X2) (annMat Z * X2))ᵀ *
      fromCols (fromCols (Z * S) X2) (annMat Z * X2)).det ≠ 0) (y : m → ℝ) :
    (fun j => olsCoef (fromCols (fromCols (Z * S) X2) (annMat Z * X2)) y (Sum.inl j)) =
      tslsData Z (fromCols (Z * S) X2) y := by
  set X := fromCols (Z * S) X2
  set U := annMat Z * X2
  have h := (eq_3_39 X U hX y one_ne_zero).2.2.2.2.1
  rw [h, one_smul, one_smul]
  have hM := tests_ann_control Z hZ S X2 hU
  have hMt : Xᵀ * annMat U = Xᵀ * projMat Z := by
    have := congrArg transpose hM
    rwa [transpose_mul, transpose_mul, idem_annMat_transpose, idem_projMat_transpose] at this
  have hMM : Xᵀ * annMat U * X = Xᵀ * projMat Z * X := by
    rw [Matrix.mul_assoc, hM, ← Matrix.mul_assoc]
  rw [hMM, hMt, tslsData]

/-! ### Durbin–Wu–Hausman -/

omit [DecidableEq m] in
/-- Hansen, p. 374: if `(b₁, b₂)` and `(c₁, c₂)` both satisfy the `X₁` normal equations
`X₁'(Y − X₁β₁ − X₂β₂) = 0` (as OLS and 2SLS do), then
`b₁ − c₁ = (X₁'X₁)⁻¹X₁'X₂(c₂ − b₂)`: the contrast of the coefficients on `X₁` is a linear function
of the contrast on `X₂`, so the full contrast gives the same statistic. -/
theorem tests_dwh_contrast {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    (X1 : Matrix m k₁ ℝ) (X2 : Matrix m k₂ ℝ) (hX1 : (X1ᵀ * X1).det ≠ 0) (y : m → ℝ)
    (b₁ c₁ : k₁ → ℝ) (b₂ c₂ : k₂ → ℝ) (hb : X1ᵀ *ᵥ (y - X1 *ᵥ b₁ - X2 *ᵥ b₂) = 0)
    (hc : X1ᵀ *ᵥ (y - X1 *ᵥ c₁ - X2 *ᵥ c₂) = 0) :
    b₁ - c₁ = (X1ᵀ * X1)⁻¹ *ᵥ ((X1ᵀ * X2) *ᵥ (c₂ - b₂)) := by
  have hu : IsUnit (X1ᵀ * X1).det := isUnit_iff_ne_zero.2 hX1
  have h : (X1ᵀ * X1) *ᵥ (b₁ - c₁) = (X1ᵀ * X2) *ᵥ (c₂ - b₂) := by
    have e := congrArg₂ (· - ·) hb hc
    simp only [sub_zero, Matrix.mulVec_sub] at e
    simp only [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
    linear_combination (exp := 1) -e
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

omit [DecidableEq m] in
/-- Hansen, p. 374: the 2SLS estimator satisfies the `X₁` normal equations when `X₁ = ZS` is among
the instruments (`X₁'ê = X̂₁'ê = 0`). -/
theorem tests_tsls_normal_X1 {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    [DecidableEq k₂] (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (X2 : Matrix m k₂ ℝ) (y : m → ℝ)
    (hX : ((fromCols (Z * S) X2)ᵀ * projMat Z * fromCols (Z * S) X2).det ≠ 0) :
    (Z * S)ᵀ *ᵥ (y - (Z * S) *ᵥ (fun j => tslsData Z (fromCols (Z * S) X2) y (Sum.inl j)) -
      X2 *ᵥ (fun j => tslsData Z (fromCols (Z * S) X2) y (Sum.inr j))) = 0 := by
  have h := est_fitted_resid Z (fromCols (Z * S) X2) y hX
  rw [Matrix.mul_fromCols, Hayashi.SingleEquationGMM.tsls_predetermined Z hZ S,
    transpose_fromCols, fromRows_mulVec] at h
  have hr : y - fromCols (Z * S) X2 *ᵥ tslsData Z (fromCols (Z * S) X2) y =
      y - (Z * S) *ᵥ (fun j => tslsData Z (fromCols (Z * S) X2) y (Sum.inl j)) -
        X2 *ᵥ (fun j => tslsData Z (fromCols (Z * S) X2) y (Sum.inr j)) := by
    rw [show tslsData Z (fromCols (Z * S) X2) y = Sum.elim
        (fun j => tslsData Z (fromCols (Z * S) X2) y (Sum.inl j))
        (fun j => tslsData Z (fromCols (Z * S) X2) y (Sum.inr j)) by
      funext i; rcases i <;> rfl, fromCols_mulVec_sumElim]
    abel
  rw [← hr]
  funext j
  have := congrFun h (Sum.inl j)
  simpa using this

/-! ### Sargan's statistic -/

/-- Hansen, p. 377 (Basmann's statistic): with `σ̃² = σ̂²(1 − S/n)` (`σ̃² = n⁻¹ν̂'ν̂`,
`ν̂ = ê − Zα̂`, so `ν̂'ν̂ = ê'ê − ê'P_Zê`), Basmann's `S σ̂²/σ̃² = S/(1 − S/n)` is a strictly
increasing function of Sargan's `S` on `[0, n)`: the two tests are equivalent. -/
theorem tests_basmann {n : ℝ} (hn : 0 < n) :
    StrictMonoOn (fun S : ℝ => S / (1 - S / n)) (Set.Ico 0 n) := by
  intro a ha b hb hab
  simp only [Set.mem_Ico] at ha hb
  have h1 : 0 < 1 - a / n := by rw [sub_pos, div_lt_one hn]; exact ha.2
  have h2 : 0 < 1 - b / n := by rw [sub_pos, div_lt_one hn]; exact hb.2
  simp only
  rw [div_lt_div_iff₀ h1 h2]
  have : a * (1 - b / n) - b * (1 - a / n) = a - b := by field_simp; ring
  nlinarith

omit [DecidableEq m] in
/-- Hansen, p. 378: replacing the instruments `Z` by `ZC`, `C` nonsingular, leaves `P_Z`, hence
the 2SLS estimator and Sargan's statistic `ê'P_Zê/σ̂²`, unchanged (F1's
`idem_projMat_mul_right`). -/
theorem tests_rotation (Z : Matrix m l ℝ) (C : Matrix l l ℝ) (hC : C.det ≠ 0)
    (X : Matrix m k ℝ) (y : m → ℝ) :
    projMat (Z * C) = projMat Z ∧ tslsData (Z * C) X y = tslsData Z X y := by
  have h := idem_projMat_mul_right Z C hC
  exact ⟨h, by rw [tslsData, tslsData, h]⟩

/-! ### Theorems 12.16 and 12.17 -/

end Hansen.InstrumentalVariables

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics Econometrics.SamplingDistributions Hayashi.LargeSampleTheory
open Hansen.HypothesisTesting Hayashi.SingleEquationGMM Hansen.AsymptoticLeastSquares
open Matrix

variable {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {y : ℕ → Ω → ℝ}
  {X : ℕ → Ω → EuclideanSpace ℝ k} {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

/-- Hansen, **Theorem 12.16** (p. 377): under Assumption 12.2 and `E[e² | Z] = σ²`, with
`ℓ > k`, Sargan's statistic (12.67) `S = ê'P_Zê/σ̂² →d χ²_{ℓ−k}` (Hayashi's Proposition 3.9(d),
`prop_3_9_d`, in moment form), and `P[S > c] → 1 − G_{ℓ−k}(c)`, so the test with `c` the
`1 − α` quantile has asymptotic size `α`. -/
theorem theorem_12_16 [IsProbabilityMeasure P]
    [IsProbabilityMeasure (chiSq (Fintype.card l - Fintype.card k))]
    (hKL : Fintype.card k < Fintype.card l) (h : Assumption122 P y X Z β) {σ2 : ℝ}
    (h37 : Assumption37 P y X Z β σ2) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoInDistribution (sargan y X Z) atTop id (fun _ => P)
        (chiSq (Fintype.card l - Fintype.card k)) ∧
      Tendsto (fun n => P.real {ω | quantile (cdf (chiSq (Fintype.card l - Fintype.card k)))
        (1 - α) < sargan y X Z n ω}) atTop (𝓝 α) := by
  have hm : 0 < Fintype.card l - Fintype.card k := by omega
  have hS := prop_3_9_d hKL (asy_gmmAssumptions h.base) (asy_assumption35 h) h37 h.base.z_sq
    h.base.x_sq
  refine ⟨hS, ?_⟩
  have h1 := ttest_chiSq_tail hm hS
    (quantile (cdf (chiSq (Fintype.card l - Fintype.card k))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

/-- Hansen, **Theorem 12.17** (p. 380), for `C*`: with the instrument subset `Z_a = F'Z`
(`F` of full column rank `ℓ_a < ℓ`, `rank(F'Q_ZX) = k`), under Assumption 12.2 and
`E[e² | Z] = σ²`, the difference of Sargan statistics computed with the common
`Ŝ = σ̂²Q̂_ZZ` (`σ̂²` from the full-sample 2SLS residuals; `Ŝ_aa = F'ŜF = σ̂²Q̂_{Z_aZ_a}`),
`C* = S − S_a`, satisfies `C* →d χ²_{ℓ_b}`, `ℓ_b = ℓ − ℓ_a` (Hayashi's Proposition 3.7,
`prop_3_7`, with Hayashi's (3.8.2) for `Ŝ`). -/
theorem theorem_12_17 [IsProbabilityMeasure P] {la : Type*} [Fintype la] [DecidableEq la]
    [IsProbabilityMeasure (chiSq (Fintype.card l - Fintype.card la))]
    (hK : Fintype.card la < Fintype.card l) (h : Assumption122 P y X Z β) {σ2 : ℝ}
    (h37 : Assumption37 P y X Z β σ2) (F : Matrix l la ℝ) (hF : F.rank = Fintype.card la)
    (h1 : (F.transpose * sigmaXZ P Z X).rank = Fintype.card k) :
    TendstoInDistribution (cStat y X Z F (sHomG y X Z (tsls y X Z))
        (fun n ω => F.transpose * sHomG y X Z (tsls y X Z) n ω * F)) atTop id (fun _ => P)
      (chiSq (Fintype.card l - Fintype.card la)) := by
  have hg := asy_gmmAssumptions h.base
  have h5 := asy_assumption35 h
  obtain ⟨hy, hx, hz⟩ := asy_meas h.base.sample
  have hS := eq_3_8_2 hg h5 h37 h.base.z_sq h.base.x_sq
  have hSm : ∀ n, Measurable (sHomG y X Z (tsls y X Z) n) := fun n =>
    (homo3_measurable hy hx hz n).2.1.smul (setup_measurable_sxx hz n)
  have hS11 : PlimMat P (fun n ω => F.transpose * sHomG y X Z (tsls y X Z) n ω * F)
      (F.transpose * smatG P y X Z β * F) :=
    cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_const F.transpose) hS) (gasy_plimMat_const F)
  have hS11m : ∀ n, Measurable fun ω => F.transpose * sHomG y X Z (tsls y X Z) n ω * F :=
    fun n => setup_measurable_matMul (setup_measurable_matMul measurable_const (hSm n))
      measurable_const
  exact prop_3_7 hK hg h5 F hF h1 hS hSm hS11 hS11m

end Hansen.InstrumentalVariables
