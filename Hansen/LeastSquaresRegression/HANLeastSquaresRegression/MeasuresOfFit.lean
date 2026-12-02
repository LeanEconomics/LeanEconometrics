/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANLeastSquaresRegression.CovarianceEstimation
import HANLeastSquaresAlgebra.Exercises
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Sparse dummies, measures of fit and multicollinearity

Hansen, *Econometrics* (2022), §4.16, pp. 117–119 (sparse dummy variables), §4.18, p. 121
(`R²`, `R̄²`, `R̃²`) and §4.20, pp. 123–124 (multicollinearity).

Proved:
* §4.16, the regression `Y = β₁D + β₂ + e` with a dummy equal to one for a single observation
  `i₀` (`n₁ = 1`): `(X'X)⁻¹ = (n − 1)⁻¹[n −1; −1 1]`, `V_β̂₁ = σ²n/(n − 1)`, `hᵢ₀ᵢ₀ = 1`,
  `êᵢ₀ = 0`, `Σ XᵢXᵢ'êᵢ² = [0 0; 0 (n − 2)s²]`, `V̂^HC1 = s²n/(n − 1)²[1 −1; −1 1]`,
  `E[V̂^HC1_β̂₁ | X] = V_β̂₁/(n − 1)`, and the HC1 variance estimate of `β̂₁ + β̂₂` is `0` while its
  variance is `σ²` (`sparse_dummy`);
* §4.18: `R̄² = 1 − s²/σ̃²_Y = 1 − (n − 1)(1 − R²)/(n − k) ≤ R²`; **the second printed form of
  `R̄²` has the degrees of freedom swapped**: it exceeds `R²` whenever `k ≥ 2` and the fit is
  imperfect (`fit_rbarSq_printed_false`, with a concrete regression in
  `fit_rbarSq_printed_instance`); `R̃²` can be negative (`fit_rtildeSq_intercept`: always, in
  the intercept-only model);
* §4.20: with `n⁻¹X'X = [1 ρ; ρ 1]`, `var[β̂ | X] = σ²/(n(1 − ρ²))[1 −ρ; −ρ 1]`, and the variance of
  each coefficient tends to infinity as `ρ → 1` (`eq_4_20_var`, `eq_4_20_tendsto`).
-/

namespace Hansen.LeastSquaresRegression

open Matrix MeasureTheory ProbabilityTheory Filter Topology Hayashi.FiniteSampleOLS
  Econometrics.MatrixAlgebra Hansen.LeastSquaresAlgebra

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-! ### §4.16 Sparse dummy variables -/

/-- Hansen, (4.45), p. 118: the regressors `(Dᵢ, 1)` of the dummy-variable regression with a
dummy equal to one for the single observation `i₀` (`n₁ = 1`). -/
def sparseX (i₀ : n) : Matrix n (Fin 2) ℝ :=
  Matrix.of fun i j => ![if i = i₀ then 1 else 0, 1] j

/-- The sum of `f` over the observations other than `i₀`. -/
theorem sparse_sum_ne (i₀ : n) (f : n → ℝ) :
    ∑ i, f i = f i₀ + ∑ i, (if i = i₀ then 0 else f i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
  simp only [↓reduceIte, add_zero]
  exact Finset.sum_congr rfl fun i hi => by
    simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]

/-- Hansen, p. 118, the sparse dummy regression: `X'X = [1 1; 1 n]` and
`(X'X)⁻¹ = (n − 1)⁻¹[n −1; −1 1]` (for `n ≥ 2`). -/
theorem sparse_gram (i₀ : n) (hn : 2 ≤ Fintype.card n) :
    (sparseX i₀)ᵀ * sparseX i₀ = !![1, 1; 1, (Fintype.card n : ℝ)] ∧
      ((sparseX i₀)ᵀ * sparseX i₀)⁻¹ =
        ((Fintype.card n : ℝ) - 1)⁻¹ • !![(Fintype.card n : ℝ), -1; -1, 1] := by
  have hG : (sparseX i₀)ᵀ * sparseX i₀ = !![1, 1; 1, (Fintype.card n : ℝ)] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sparseX, mul_apply, Finset.sum_ite_eq']
  refine ⟨hG, ?_⟩
  have hn1 : (Fintype.card n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
    linarith
  rw [hG]
  apply inv_eq_left_inv
  ext a b
  fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Hansen, §4.16, pp. 118–119, the sparse dummy regression with `n₁ = 1` under
homoskedasticity (`n ≥ 3`): `V_β̂₁ = σ²n/(n − 1)`; the dummy observation has `hᵢ₀ᵢ₀ = 1` and
`êᵢ₀ = 0`; `Σ XᵢXᵢ'êᵢ² = [0 0; 0 (n − 2)s²]`; `V̂^HC1 = s²n/(n − 1)²[1 −1; −1 1]`, so
`E[V̂^HC1_β̂₁ | X] = σ²n/(n − 1)² = V_β̂₁/(n − 1)`; for `θ̂ = β̂₁ + β̂₂` the HC1 estimate (the
sum of the four entries) is `0`, while `var[θ̂ | X] = σ²`. -/
theorem sparse_dummy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (i₀ : n) (hn : 3 ≤ Fintype.card n) (β : Fin 2 → ℝ) {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) :
    varMat P (fun ω => olsCoef (sparseX i₀) (sparseX i₀ *ᵥ β + e ω)) 0 0 =
        σ2 * ((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1)) ∧
      leverage (sparseX i₀) i₀ = 1 ∧ (∀ y, olsResid (sparseX i₀) y i₀ = 0) ∧
      (∀ y, ∑ i, olsResid (sparseX i₀) y i ^ 2 • vecMulVec (sparseX i₀ i) (sparseX i₀ i) =
        !![0, 0; 0, ((Fintype.card n : ℝ) - 2) * olsS2 (sparseX i₀) y]) ∧
      (∀ y, covHC1 (sparseX i₀) y = (olsS2 (sparseX i₀) y * Fintype.card n /
        ((Fintype.card n : ℝ) - 1) ^ 2) • !![1, -1; -1, 1]) ∧
      ∫ ω, covHC1 (sparseX i₀) (sparseX i₀ *ᵥ β + e ω) 0 0 ∂P =
        σ2 * Fintype.card n / ((Fintype.card n : ℝ) - 1) ^ 2 ∧
      (∀ y, ∑ a, ∑ b, covHC1 (sparseX i₀) y a b = 0) ∧
      ∑ a, ∑ b, varMat P (fun ω => olsCoef (sparseX i₀) (sparseX i₀ *ᵥ β + e ω)) a b = σ2 := by
  set X := sparseX i₀ with hXd
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN3 : (3 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hn
  have hN1 : N - 1 ≠ 0 := by linarith
  have hN2 : N - 2 ≠ 0 := by linarith
  obtain ⟨hG, hGi⟩ := sparse_gram i₀ (by omega)
  rw [← hXd, ← hN] at hG hGi
  have hX : (Xᵀ * X).det ≠ 0 := by
    rw [hG, det_fin_two_of]
    intro h
    apply hN1
    linarith
  have hcol : ∀ l, X l 0 = if l = i₀ then 1 else 0 := fun l => by simp [hXd, sparseX]
  have hdum := fun y => lev_single_dummy X hX i₀ 0 hcol y
  have hV : varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) = σ2 • (Xᵀ * X)⁻¹ :=
    prop_1_1_b X hX β he
  have hmeat : ∀ y, ∑ i, olsResid X y i ^ 2 • vecMulVec (X i) (X i) =
      !![0, 0; 0, (N - 2) * olsS2 X y] := by
    intro y
    have hssr : (N - 2) * olsS2 X y = ∑ i, olsResid X y i ^ 2 := by
      rw [olsS2, Fintype.card_fin, ← hN]
      push_cast
      field_simp
      simp [dotProduct, sq]
    rw [hssr]
    ext a b
    have hX0 : ∀ i, i ≠ i₀ → X i 0 = 0 := fun i hi => by simp [hXd, sparseX, hi]
    have hX1 : ∀ i, X i 1 = 1 := fun i => by simp [hXd, sparseX]
    have hr : olsResid X y i₀ = 0 := (hdum y).2
    have hterm : ∀ i, (olsResid X y i ^ 2 • vecMulVec (X i) (X i)) a b =
        if a = 1 ∧ b = 1 then olsResid X y i ^ 2 else 0 := by
      intro i
      rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      by_cases hi : i = i₀
      · rw [hi, hr]
        simp
      · fin_cases a <;> fin_cases b <;> simp [hX0 i hi, hX1]
    rw [Matrix.sum_apply]
    simp_rw [hterm]
    fin_cases a <;> fin_cases b <;> simp
  have hHC1 : ∀ y, covHC1 X y = (olsS2 X y * N / (N - 1) ^ 2) • !![1, -1; -1, 1] := by
    intro y
    rw [covHC1, covHC0, covSandwich, Fintype.card_fin, ← hN, hmeat y, hGi]
    ext a b
    fin_cases a <;> fin_cases b
    all_goals simp
    all_goals field_simp
  refine ⟨?_, (hdum 0).1, fun y => (hdum y).2, hmeat, hHC1, ?_, fun y => ?_, ?_⟩
  · rw [hV, hGi]
    simp only [Matrix.smul_apply, smul_eq_mul, of_apply, cons_val', cons_val_zero, empty_val',
      cons_val_fin_one]
    field_simp
  · simp_rw [hHC1]
    simp only [Matrix.smul_apply, smul_eq_mul, of_apply, cons_val', cons_val_zero, empty_val',
      cons_val_fin_one, mul_one]
    rw [integral_div, integral_mul_const, prop_1_2 X hX β he (by simp; omega)]
  · rw [hHC1]
    simp [Fin.sum_univ_two]
  · rw [hV, hGi]
    simp [Fin.sum_univ_two]
    field_simp
    ring

/-! ### §4.18 Measures of fit -/

/-- Hansen, p. 121: `R̄² = 1 − s²/σ̃²_Y` with `σ̃²_Y = (n − 1)⁻¹Σ(Yᵢ − Ȳ)²` (the first, correct,
form of the display). -/
noncomputable def rbarSq (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  1 - olsS2 X y / (tss y / ((Fintype.card n : ℝ) - 1))

/-- Hansen, p. 121: the second printed form of `R̄²`,
`1 − (n − 1)⁻¹Σêᵢ² / ((n − k)⁻¹Σ(Yᵢ − Ȳ)²)`, with the degrees of freedom swapped. -/
noncomputable def rbarSqPrinted (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  1 - ((Fintype.card n : ℝ) - 1)⁻¹ * (olsResid X y ⬝ᵥ olsResid X y) /
    (((Fintype.card n : ℝ) - Fintype.card k)⁻¹ * tss y)

/-- Hansen, p. 121: `R̃² = 1 − Σẽᵢ²/Σ(Yᵢ − Ȳ)² = 1 − σ̃²/σ̂²_Y`, with the prediction errors. -/
noncomputable def rtildeSq (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  1 - (∑ i, looResid X y i ^ 2) / tss y

omit [DecidableEq n] in
/-- Hansen, p. 121: `R̄² = 1 − s²/σ̃²_Y = 1 − ((n − 1)/(n − k))(1 − R²)`, and with at least one
regressor and `n > k`, `R̄² ≤ R²`. -/
theorem fit_rbarSq (X : Matrix n k ℝ) (y : n → ℝ) (hnk : Fintype.card k < Fintype.card n)
    (h1 : 1 < Fintype.card n) (ht : 0 < tss y) :
    rbarSq X y = 1 - ((Fintype.card n : ℝ) - 1) / ((Fintype.card n : ℝ) - Fintype.card k) *
        (1 - rsq X y) ∧
      (1 ≤ Fintype.card k → rbarSq X y ≤ rsq X y) := by
  have hn1 : (0 : ℝ) < (Fintype.card n : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card n := by exact_mod_cast h1
    linarith
  have hnk' : (0 : ℝ) < (Fintype.card n : ℝ) - Fintype.card k := by
    have : (Fintype.card k : ℝ) < Fintype.card n := by exact_mod_cast hnk
    linarith
  have he : rbarSq X y = 1 - ((Fintype.card n : ℝ) - 1) / ((Fintype.card n : ℝ) - Fintype.card k) *
      (1 - rsq X y) := by
    rw [rbarSq, rsq, olsS2]
    field_simp
    ring
  refine ⟨he, fun hk => ?_⟩
  rw [he]
  have hk' : (1 : ℝ) ≤ Fintype.card k := by exact_mod_cast hk
  have hr : 0 ≤ 1 - rsq X y := by
    rw [rsq, sub_sub_cancel]
    exact div_nonneg (alg_dot_self_nonneg _) ht.le
  have hq : 1 ≤ ((Fintype.card n : ℝ) - 1) / ((Fintype.card n : ℝ) - Fintype.card k) := by
    rw [le_div_iff₀ hnk']
    linarith
  nlinarith

omit [DecidableEq n] in
/-- Hansen, p. 121, **the printed second form of `R̄²` is false**: it equals
`1 − ((n − k)/(n − 1))(1 − R²)`, which with `k ≥ 2` regressors and an imperfect fit
(`Σêᵢ² > 0`) is strictly larger than `R²`, whereas `R̄² = 1 − s²/σ̃²_Y` is strictly smaller. -/
theorem fit_rbarSq_printed_false (X : Matrix n k ℝ) (y : n → ℝ)
    (hnk : Fintype.card k < Fintype.card n) (hk : 2 ≤ Fintype.card k) (ht : 0 < tss y)
    (hs : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    rbarSqPrinted X y = 1 - ((Fintype.card n : ℝ) - Fintype.card k) /
        ((Fintype.card n : ℝ) - 1) * (1 - rsq X y) ∧
      rsq X y < rbarSqPrinted X y ∧ rbarSq X y < rsq X y := by
  have hk' : (2 : ℝ) ≤ Fintype.card k := by exact_mod_cast hk
  have hnk' : (Fintype.card k : ℝ) < Fintype.card n := by exact_mod_cast hnk
  have hn1 : (0 : ℝ) < (Fintype.card n : ℝ) - 1 := by linarith
  have hnk0 : (0 : ℝ) < (Fintype.card n : ℝ) - Fintype.card k := by linarith
  have hr : 0 < 1 - rsq X y := by
    rw [rsq, sub_sub_cancel]
    exact div_pos hs ht
  have hp : rbarSqPrinted X y = 1 - ((Fintype.card n : ℝ) - Fintype.card k) /
      ((Fintype.card n : ℝ) - 1) * (1 - rsq X y) := by
    rw [rbarSqPrinted, rsq]
    field_simp
    ring
  refine ⟨hp, ?_, ?_⟩
  · rw [hp]
    have hq : ((Fintype.card n : ℝ) - Fintype.card k) / ((Fintype.card n : ℝ) - 1) < 1 := by
      rw [div_lt_one hn1]
      linarith
    nlinarith
  · rw [(fit_rbarSq X y hnk (by omega) ht).1]
    have hq : 1 < ((Fintype.card n : ℝ) - 1) / ((Fintype.card n : ℝ) - Fintype.card k) := by
      rw [one_lt_div hnk0]
      linarith
    nlinarith

/-- A concrete regression for `fit_rbarSq_printed_false`: an intercept and `x = (−1, 0, 1)'`
(`n = 3`, `k = 2`, `X'X = diag(3, 2)`), `Y = (1, −2, 1)'`. Then `β̂ = 0`, `ê = Y`,
`Σêᵢ² = Σ(Yᵢ − Ȳ)² = 6`, `R² = 0`, while the printed formula gives `1/2` and `R̄² = −1`. -/
theorem fit_rbarSq_printed_instance :
    ((!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ *
      (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ)).det ≠ 0 ∧
      rsq (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) ![1, -2, 1] = 0 ∧
      rbarSqPrinted (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) ![1, -2, 1] = 1 / 2 ∧
      rbarSq (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) ![1, -2, 1] = -1 := by
  have hres : olsResid (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) ![1, -2, 1] =
      ![1, -2, 1] := by
    have hXy : (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ *ᵥ ![1, -2, 1] = 0 := by
      ext j
      fin_cases j
      all_goals simp [mulVec, dotProduct, Fin.sum_univ_three]
      all_goals norm_num
    simp [olsResid, olsCoef, hXy]
  have htss : tss (![1, -2, 1] : Fin 3 → ℝ) = 6 := by
    simp [tss, sampleMean, Fin.sum_univ_three]
    norm_num
  have hssr : olsResid (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) ![1, -2, 1] ⬝ᵥ
      olsResid (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) ![1, -2, 1] = 6 := by
    rw [hres]
    simp [dotProduct, Fin.sum_univ_three]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [det_fin_two]
    simp [mul_apply, Fin.sum_univ_three]
    norm_num
  · rw [rsq, hssr, htss]
    norm_num
  · rw [rbarSqPrinted, hssr, htss]
    simp
    norm_num
  · rw [rbarSq, olsS2, hssr, htss]
    simp
    norm_num

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 121: "`R̃²` can even be negative". In the intercept-only model (`n ≥ 2`,
`Σ(Yᵢ − Ȳ)² > 0`), `ẽᵢ = (n/(n − 1))(Yᵢ − Ȳ)` (Exercise 3.19), so
`R̃² = 1 − (n/(n − 1))² < 0`. -/
theorem fit_rtildeSq_intercept (y : n → ℝ) (hn : 2 ≤ Fintype.card n) (ht : 0 < tss y) :
    rtildeSq (oneCol n) y = 1 - ((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1)) ^ 2 ∧
      rtildeSq (oneCol n) y < 0 := by
  have hN : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
  have hsum : ∑ i, looResid (oneCol n) y i ^ 2 =
      ((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1)) ^ 2 * tss y := by
    rw [tss, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [exercise_3_19 y (by omega) i, mul_pow]
  have h1 : rtildeSq (oneCol n) y =
      1 - ((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1)) ^ 2 := by
    rw [rtildeSq, hsum, mul_div_assoc, div_self ht.ne', mul_one]
  refine ⟨h1, ?_⟩
  rw [h1, sub_neg]
  have hpos : (0 : ℝ) < (Fintype.card n : ℝ) - 1 := by linarith
  have : 1 < (Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1) := by
    rw [one_lt_div hpos]
    linarith
  nlinarith

/-! ### §4.20 Multicollinearity -/

omit [DecidableEq n] in
/-- Hansen, §4.20, p. 123: if `n⁻¹X'X = [1 ρ; ρ 1]` with `|ρ| < 1`, then in the homoskedastic
model `var[β̂ | X] = σ²(X'X)⁻¹ = σ²/(n(1 − ρ²))[1 −ρ; −ρ 1]`. -/
theorem eq_4_20_var (X : Matrix n (Fin 2) ℝ) {ρ : ℝ} (hρ : |ρ| < 1)
    (hXX : Xᵀ * X = (Fintype.card n : ℝ) • !![1, ρ; ρ, 1]) (hn : 0 < Fintype.card n) (σ2 : ℝ) :
    σ2 • (Xᵀ * X)⁻¹ =
      (σ2 / ((Fintype.card n : ℝ) * (1 - ρ ^ 2))) • !![1, -ρ; -ρ, 1] := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast hn
  have hρ2 : 0 < 1 - ρ ^ 2 := by
    have := sq_lt_one_iff_abs_lt_one ρ |>.mpr hρ
    linarith
  have hinv : (Xᵀ * X)⁻¹ = (1 / ((Fintype.card n : ℝ) * (1 - ρ ^ 2))) • !![1, -ρ; -ρ, 1] := by
    rw [hXX]
    apply inv_eq_left_inv
    ext a b
    fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  rw [hinv, smul_smul]
  congr 1
  field_simp

/-- Hansen, §4.20, p. 123: the variance `σ²[n(1 − ρ²)]⁻¹` of each coefficient tends to infinity
as `ρ → 1`. -/
theorem eq_4_20_tendsto {N σ2 : ℝ} (hN : 0 < N) (hσ : 0 < σ2) :
    Tendsto (fun ρ : ℝ => σ2 / (N * (1 - ρ ^ 2))) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝 1) (𝓝 (1 - 1 ^ 2)) :=
        (continuous_const.sub (continuous_pow 2)).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
      simp only [Set.mem_Ioi]
      nlinarith [hρ.1, hρ.2]
  have h2 := (h1.inv_tendsto_nhdsGT_zero).const_mul_atTop (div_pos hσ hN)
  refine h2.congr fun ρ => ?_
  simp only [Pi.inv_apply, div_eq_mul_inv, mul_inv]
  ring

end Hansen.LeastSquaresRegression
