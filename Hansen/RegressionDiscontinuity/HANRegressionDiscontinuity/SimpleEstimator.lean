/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANRegressionDiscontinuity.Estimation

/-!
# A simple RD estimator: the window regression (21.4)

Hansen, *Econometrics* (2022), §21.8, pp. 754–755, and Exercise 21.4, p. 758.

The regression (21.4), `Y = β₀ + β₁X + β₃(X − c)D + θD + e` with `D = 1{X ≥ c}`, estimated by
least squares on the window `|X − c| ≤ h`, is weighted least squares on the full sample with the
design `(1, X, (X − c)D, D)` (`rdSimpleDesign`) and the 0/1 window weights (`rdWin`); the
coefficient vector is ordered `(β₀, β₁, β₃, θ)`. The unnormalized rectangular kernel is
`K(u) = 1/2` for `|u| ≤ 1` (`rectU`, p. 752).

Proved (Exercise 21.4):
* the window sum of squares splits into the two one-sided local linear criteria with the
  rectangular kernel, after the reparametrisation `(β₀ + β₁c, β₁)` below the cut-off and
  `(β₀ + β₁c + θ, β₁ + β₃)` above it (`simple_wssr_split`);
* hence, when both one-sided designs are invertible, the window regression has a unique
  least-squares solution, its normal equations are nonsingular, and its `θ̂` equals the
  rectangular-kernel local linear RD estimator `θ̂ = [β̂₁(c)]₁ − [β̂₀(c)]₁` (`exercise_21_4`,
  with `simple_gram_isUnit` for weighted least squares in general);
* the heteroskedasticity-robust (White) variance of `θ̂` from the window regression is the RD
  variance estimator `[V̂₀]₁₁ + [V̂₁]₁₁` of p. 751 with the same residuals (`simple_se_eq`),
  so "inference can proceed conventionally using regression standard errors" (p. 755).
-/

namespace Hansen.RegressionDiscontinuity

open Matrix Finset

open Hansen.NonparametricRegression

variable {n : ℕ}

/-- Hansen, p. 752: the unnormalized rectangular kernel `K(u) = 1/2` for `|u| ≤ 1`. -/
noncomputable def rectU (u : ℝ) : ℝ := if |u| ≤ 1 then 1 / 2 else 0

/-- Hansen, (21.4), p. 754: the regressors `(1, X, (X − c)D, D)` with `D = 1{X ≥ c}`. -/
noncomputable def rdSimpleDesign (X : Fin n → ℝ) (c : ℝ) : Matrix (Fin n) (Fin 4) ℝ :=
  fun i => ![1, X i, (X i - c) * (if c ≤ X i then 1 else 0), if c ≤ X i then 1 else 0]

/-- Hansen, p. 755: the window indicator `1{|Xᵢ − c| ≤ h}`. -/
noncomputable def rdWin (X : Fin n → ℝ) (c h : ℝ) : Fin n → ℝ :=
  fun i => if |X i - c| ≤ h then 1 else 0

/-- The reparametrisation below the cut-off: `(β₀ + β₁c, β₁)`. -/
def simpleTL (c : ℝ) (β : Fin 4 → ℝ) : Fin 2 → ℝ := ![β 0 + β 1 * c, β 1]

/-- The reparametrisation above the cut-off: `(β₀ + β₁c + θ, β₁ + β₃)`. -/
def simpleTR (c : ℝ) (β : Fin 4 → ℝ) : Fin 2 → ℝ := ![β 0 + β 1 * c + β 3, β 1 + β 2]

/-- `rectU((Xᵢ − c)/h) = 1/2 · 1{|Xᵢ − c| ≤ h}` for `h > 0`. -/
theorem simple_rectU_eq (X : Fin n → ℝ) (c : ℝ) {h : ℝ} (hh : 0 < h) (i : Fin n) :
    rectU ((X i - c) / h) = 1 / 2 * rdWin X c h i := by
  unfold rectU rdWin
  simp only [abs_div, abs_of_pos hh, div_le_one hh]
  split_ifs <;> norm_num

/-- Exercise 21.4, the key identity: the window sum of squares of (21.4) at `β` is twice the
sum of the two one-sided rectangular-kernel local linear criteria at `(β₀ + β₁c, β₁)` and
`(β₀ + β₁c + θ, β₁ + β₃)`. -/
theorem simple_wssr_split (X Y : Fin n → ℝ) (c : ℝ) {h : ℝ} (hh : 0 < h) (β : Fin 4 → ℝ) :
    wssr (rdSimpleDesign X c) (rdWin X c h) Y β =
      2 * (wssr (lpDesign 1 X c) (rdW0 rectU X c c h) Y (simpleTL c β) +
        wssr (lpDesign 1 X c) (rdW1 rectU X c c h) Y (simpleTR c β)) := by
  unfold wssr
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rdW0, rdW1, simple_rectU_eq X c hh i]
  simp only [rdSimpleDesign, simpleTL, simpleTR, lpDesign, mulVec, dotProduct,
    Fin.sum_univ_four]
  by_cases hc : c ≤ X i
  · simp [hc, not_lt.2 hc]
    ring
  · simp [hc, not_le.1 hc]
    ring

/-- Weighted least squares with a unique minimiser has nonsingular normal equations: if some
`β*` is the only minimiser of `Σ wᵢ(Yᵢ − Zᵢ'β)²` (`w ≥ 0`), then `Z'WZ` is invertible. -/
theorem simple_gram_isUnit {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (Y : Fin n → ℝ) (β : Fin k → ℝ)
    (huniq : ∀ b, wssr Z w Y b = wssr Z w Y β → b = β) :
    IsUnit (Zᵀ * diagonal w * Z).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hG : (Zᵀ * diagonal w * Z) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  have hq : ∑ i, w i * (Z *ᵥ (u - v)) i ^ 2 = 0 := by
    have : (u - v) ⬝ᵥ ((Zᵀ * diagonal w * Z) *ᵥ (u - v)) = 0 := by rw [hG, dotProduct_zero]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
    rw [← this]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hz : ∀ i, w i * (Z *ᵥ (u - v)) i = 0 := fun i => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)).1
      hq i (Finset.mem_univ i)
    rcases mul_eq_zero.1 h0 with h | h
    · simp [h]
    · simp [pow_eq_zero_iff two_ne_zero |>.1 h]
  have hs : ∀ b, wssr Z w Y (b + (u - v)) = wssr Z w Y b := fun b => by
    unfold wssr
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_add, Pi.add_apply]
    linear_combination (2 * ((Z *ᵥ b) i - Y i) + (Z *ᵥ (u - v)) i) * hz i
  have h1 := huniq (β + (u - v)) (hs β)
  have : u - v = 0 := by
    have := congrArg (fun x => x - β) h1
    simpa using this
  exact sub_eq_zero.1 this

/-- **Exercise 21.4** (Hansen, p. 758; §21.8, pp. 754–755). With `h > 0` and both one-sided
rectangular-kernel designs at `c` invertible, let `β̂₀ = β̂₀(c)`, `β̂₁ = β̂₁(c)` be the one-sided
local linear fits with the rectangular kernel and bandwidth `h`. Then the window regression
(21.4) has nonsingular normal equations, its least squares coefficients are
`(β̂₀₁ − cβ̂₀₂, β̂₀₂, β̂₁₂ − β̂₀₂, β̂₁₁ − β̂₀₁)`, and in particular its `θ̂` is the local linear RD
estimator with the rectangular kernel. -/
theorem exercise_21_4 (X Y : Fin n → ℝ) (c : ℝ) {h : ℝ} (hh : 0 < h)
    (hdet₀ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW0 rectU X c c h) * lpDesign 1 X c).det)
    (hdet₁ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW1 rectU X c c h) * lpDesign 1 X c).det) :
    IsUnit ((rdSimpleDesign X c)ᵀ * diagonal (rdWin X c h) * rdSimpleDesign X c).det ∧
      wlsCoef (rdSimpleDesign X c) (rdWin X c h) Y =
        ![rdCoef0 rectU X Y c c h 0 - c * rdCoef0 rectU X Y c c h 1, rdCoef0 rectU X Y c c h 1,
          rdCoef1 rectU X Y c c h 1 - rdCoef0 rectU X Y c c h 1,
          rdCoef1 rectU X Y c c h 0 - rdCoef0 rectU X Y c c h 0] ∧
      wlsCoef (rdSimpleDesign X c) (rdWin X c h) Y 3 = rdEst rectU X Y c h := by
  have hK : ∀ u, 0 ≤ rectU u := fun u => by unfold rectU; split_ifs <;> norm_num
  set a := rdCoef0 rectU X Y c c h with ha
  set b := rdCoef1 rectU X Y c c h with hb
  set βs : Fin 4 → ℝ := ![a 0 - c * a 1, a 1, b 1 - a 1, b 0 - a 0] with hβs
  have hTL : simpleTL c βs = a := by
    ext j; fin_cases j <;> simp [simpleTL, hβs]; ring
  have hTR : simpleTR c βs = b := by
    ext j; fin_cases j <;> simp [simpleTR, hβs]; ring
  have hmin0 := rd_coef0_min hK X Y c c h hdet₀
  have hmin1 := rd_coef1_min hK X Y c c h hdet₁
  have hle : ∀ β, wssr (rdSimpleDesign X c) (rdWin X c h) Y βs ≤
      wssr (rdSimpleDesign X c) (rdWin X c h) Y β := fun β => by
    rw [simple_wssr_split X Y c hh, simple_wssr_split X Y c hh, hTL, hTR]
    have := (hmin0 (simpleTL c β)).1
    have := (hmin1 (simpleTR c β)).1
    linarith
  have huniq : ∀ β, wssr (rdSimpleDesign X c) (rdWin X c h) Y β =
      wssr (rdSimpleDesign X c) (rdWin X c h) Y βs → β = βs := fun β hβ => by
    rw [simple_wssr_split X Y c hh, simple_wssr_split X Y c hh, hTL, hTR] at hβ
    have h0 := (hmin0 (simpleTL c β)).1
    have h1 := (hmin1 (simpleTR c β)).1
    have e0 := (hmin0 (simpleTL c β)).2 (by linarith)
    have e1 := (hmin1 (simpleTR c β)).2 (by linarith)
    have c00 := congrFun e0 0
    have c01 := congrFun e0 1
    have c10 := congrFun e1 0
    have c11 := congrFun e1 1
    simp only [simpleTL, simpleTR, Matrix.cons_val_zero, Matrix.cons_val_one] at c00 c01 c10 c11
    rw [← ha] at c00 c01
    rw [← hb] at c10 c11
    rw [c01] at c00 c10 c11
    ext j; fin_cases j <;> simp [hβs] <;> linarith
  have hw : ∀ i, 0 ≤ rdWin X c h i := fun i => by unfold rdWin; split_ifs <;> norm_num
  have hdet := simple_gram_isUnit _ hw Y βs huniq
  have hols := wls_min (rdSimpleDesign X c) hw Y hdet βs
  have heq : wlsCoef (rdSimpleDesign X c) (rdWin X c h) Y = βs :=
    huniq _ (le_antisymm hols.1 (hle _))
  refine ⟨hdet, heq, ?_⟩
  rw [heq, rdEst]
  simp [hβs, ha, hb]

/-- Hansen, p. 755: "inference can proceed conventionally using regression standard errors".
The White (HC0) variance of `θ̂` from the window regression, `[A diag(ê²) A']₄₄` with
`A = (Z'WZ)⁻¹Z'W`, equals the RD variance estimator `[V̂₀]₁₁ + [V̂₁]₁₁` (p. 751, rectangular
kernel) computed from the same residuals `ê`. -/
theorem simple_se_eq (X : Fin n → ℝ) (c : ℝ) {h : ℝ} (hh : 0 < h)
    (hdet₀ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW0 rectU X c c h) * lpDesign 1 X c).det)
    (hdet₁ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW1 rectU X c c h) * lpDesign 1 X c).det)
    (et : Fin n → ℝ) :
    (wlsMat (rdSimpleDesign X c) (rdWin X c h) * diagonal (fun i => et i ^ 2) *
        (wlsMat (rdSimpleDesign X c) (rdWin X c h))ᵀ) 3 3 = rdVarHat rectU X c h et := by
  have hrow : ∀ i, wlsMat (rdSimpleDesign X c) (rdWin X c h) 3 i =
      wlsMat (lpDesign 1 X c) (rdW1 rectU X c c h) 0 i -
        wlsMat (lpDesign 1 X c) (rdW0 rectU X c c h) 0 i := fun i => by
    have h1 := (exercise_21_4 X (Pi.single i 1) c hh hdet₀ hdet₁).2.2
    rw [wlsCoef_eq_mulVec, rd_est_eq_sum] at h1
    simpa [mulVec, dotProduct, Pi.single_apply] using h1
  rw [rd_sandwich_apply, rd_varHat_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hrow]

end Hansen.RegressionDiscontinuity
