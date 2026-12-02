/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYExtremumEstimators.RegressionNormality
import HAYExtremumEstimators.NumericalOptimization
import HAYFiniteSampleOLS.Exercises
import EMFExtremumEstimators.Exercises
import EMFAsymptotics.ContinuousMapping

/-!
# Analytical Exercise 3: the trinity for the linear regression model (Hayashi, pp. 503–505)

The normal linear regression model with the restriction `Rβ = c` (`R` an `r × K` matrix); the
data are `y` (`n × 1`) and `X` (`n × K`), `SSR_U = e'e` and `SSR_R = ẽ'ẽ` are the unrestricted
and restricted sums of squared residuals, `σ̂² = SSR_U/n`, `σ̃² = SSR_R/n`, and
`Σ̂ = diag((1/σ̂²)(1/n)X'X, 1/(2σ̂⁴))` (`Σ̃` likewise). Analytical Exercises 1, 2 and 3(b), (e)
(the LR form), (f) are proved in F6 (`Econometrics.ExtremumEstimators.exercise_7_1_*`,
`exercise_7_2_*`, `exercise_7_3_b`, `exercise_7_3_e_LR`, `exercise_7_3_f`).

* `exercise_7_3_a`: `β̂` is OLS and `β̃` restricted least squares (Hayashi Ch 1).
* `exercise_7_3_b`: `Qₙ(θ̂) = −½log(2π) − ½ − ½log(SSR_U/n)` and the same for `θ̃`.
* `exercise_7_3_c`: if `(1/n)X'X →p E(xx')` and `σ̂² →p σ₀² > 0`, then `Σ̂ →p
  diag(E(xx')/σ₀², 1/(2σ₀⁴))`, which is `−E[H(w; θ₀)]` (`eq_7_3_18`).
* `exercise_7_3_d_wald`: `W = n·a(θ̂)'[A Σ̂⁻¹ A']⁻¹a(θ̂) = n(Rβ̂ − c)'[R(X'X)⁻¹R']⁻¹(Rβ̂ − c)/SSR_U`
  with `A = (R ⋮ 0)`.
* `exercise_7_3_d_score`, `exercise_7_3_d_lm`: the score at `θ̃` is
  `((1/n)X'ẽ/σ̃², 0)` and `LM = n·s̃'Σ̃⁻¹s̃ = n·ẽ'Pẽ/SSR_R`, `P = X(X'X)⁻¹X'`.
* `exercise_7_3_d_lr`: `LR = 2n[Qₙ(θ̂) − Qₙ(θ̃)] = n[log(SSR_R/n) − log(SSR_U/n)]`.
* `exercise_7_3_e`: `W = n(SSR_R − SSR_U)/SSR_U`, `LM = n(SSR_R − SSR_U)/SSR_R`,
  `LR = n log(SSR_R/SSR_U)` (with Hayashi Ch 1's Analytical Exercise 5 identities), and
  `exercise_7_3_f'`: `W ≥ LR ≥ LM` (F6's `exercise_7_3_f`).
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory Matrix Filter Topology
open Hayashi.FiniteSampleOLS Econometrics.Asymptotics Econometrics.MatrixAlgebra

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

omit mΩ in
/-- **Hayashi, Analytical Exercise 3(a)** (p. 503): the unrestricted ML estimator `β̂` is OLS
(it maximises the log likelihood over all `(β, σ²)`, with `σ̂² = SSR_U/n`), and the restricted ML
estimator `β̃` is restricted least squares: it satisfies `Rβ̃ = c`, minimises `SSR` subject to
`Rβ = c`, and `(β̃, SSR_R/n)` maximises the log likelihood subject to `Rβ = c` (Hayashi Ch 1,
Proposition 1.5, (1.4.10) and (1.5.17)). -/
theorem exercise_7_3_a {n K r : ℕ} [Nonempty (Fin n)] (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix (Fin r) (Fin K) ℝ) (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0)
    (y : Fin n → ℝ) (c : Fin r → ℝ) (hU : 0 < olsResid X y ⬝ᵥ olsResid X y)
    (hR : 0 < ssr X y (rlsCoef X y R c)) :
    (∀ β γ, 0 < γ → logLik X y β γ ≤
      logLik X y (olsCoef X y) (olsResid X y ⬝ᵥ olsResid X y / n)) ∧
    R *ᵥ rlsCoef X y R c = c ∧ (∀ β, R *ᵥ β = c → ssr X y (rlsCoef X y R c) ≤ ssr X y β) ∧
    ∀ β γ, R *ᵥ β = c → 0 < γ → logLik X y β γ ≤
      logLik X y (rlsCoef X y R c) (ssr X y (rlsCoef X y R c) / n) := by
  have h1 := (prop_1_5 X hX y hU).1
  have h2 := rls_min X hX R hW y c
  have h3 := (eq_1_5_17 X hX R hW y c hR).1
  simp only [Fintype.card_fin] at h1 h3
  exact ⟨h1, h2.1, h2.2, h3⟩

omit mΩ in
/-- **Hayashi, Analytical Exercise 3(b)** (p. 503): `Qₙ(θ̂) = −½log(2π) − ½ − ½log(SSR_U/n)`,
`Qₙ(θ̃) = −½log(2π) − ½ − ½log(SSR_R/n)`, with `Qₙ = (1/n) log L` and `σ̂² = SSR_U/n`,
`σ̃² = SSR_R/n` (the hint). -/
theorem exercise_7_3_b {n K : ℕ} [Nonempty (Fin n)] (X : Matrix (Fin n) (Fin K) ℝ)
    (y : Fin n → ℝ) (β : Fin K → ℝ) (hS : 0 < ssr X y β) :
    (n : ℝ)⁻¹ * logLik X y β (ssr X y β / n) =
      -(1 / 2) * Real.log (2 * Real.pi) - 1 / 2 - (1 / 2) * Real.log (ssr X y β / n) := by
  have h := (review_1_5_3 X y β hS).2
  simp only [Fintype.card_fin] at h
  rw [h]
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := Fin.pos_iff_nonempty.2 inferInstance
    exact_mod_cast this.ne'
  field_simp
  ring

/-- A constant sequence converges in probability to its value. -/
theorem exer_const {P : Measure Ω} (c : ℝ) :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => c) atTop fun _ => c := by
  intro ε hε
  have : {ω : Ω | ε ≤ edist c c} = ∅ := by
    ext ω
    simp [hε.ne']
  simp only [this, measure_empty, tendsto_const_nhds]

/-- **Hayashi, Analytical Exercise 3(c)** (p. 504): `Σ̂ = diag((1/σ̂²)(1/n)X'X, 1/(2σ̂⁴))` is
consistent for `diag(E(xx')/σ₀², 1/(2σ₀⁴))` (which is `−E[H(w_t; θ₀)]`, `eq_7_3_18`) when
`(1/n)X'X →p E(xx')` and `σ̂² →p σ₀² > 0` (the consistency of `θ̂`, Example 7.8); the same
holds for `Σ̃` with `σ̃²`. -/
theorem exercise_7_3_c {K : ℕ} {P : Measure Ω} {Sxx : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ}
    {Mxx : Matrix (Fin K) (Fin K) ℝ} {s2h : ℕ → Ω → ℝ} {s2 : ℝ} (hs : 0 < s2)
    (hS : PlimMat P Sxx Mxx) (hσ : TendstoInMeasure P s2h atTop fun _ => s2) :
    PlimMat P (fun n ω => fromBlocks ((s2h n ω)⁻¹ • Sxx n ω) 0 0
        ((2 * s2h n ω ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (fromBlocks (s2⁻¹ • Mxx) 0 0 ((2 * s2 ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  have hsq : TendstoInMeasure P (fun n ω => 2 * s2h n ω ^ 2) atTop fun _ => 2 * s2 ^ 2 := by
    have h := cmt_plim_mul (cmt_plim_mul (exer_const (P := P) (2 : ℝ)) hσ) hσ
    simpa [sq, mul_assoc] using h
  intro a b
  rcases a with i | i <;> rcases b with j | j
  · simp only [fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul]
    have h := cmt_plim_div (hS i j) hσ hs.ne'
    simpa [div_eq_inv_mul] using h
  · simpa using exer_const (P := P) (0 : ℝ)
  · simpa using exer_const (P := P) (0 : ℝ)
  · simp only [fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
    have h := cmt_plim_div (exer_const (P := P) ((1 : Matrix (Fin 1) (Fin 1) ℝ) i j)) hsq
      (by positivity)
    simpa [div_eq_inv_mul, mul_comm] using h

/-- Hayashi, Analytical Exercise 3, p. 503: `Σ̂ = diag((1/σ²)(1/n)X'X, 1/(2σ⁴))` evaluated at a
variance `σ²` (`σ̂²` or `σ̃²`). -/
noncomputable def exerSig {n K : ℕ} (X : Matrix (Fin n) (Fin K) ℝ) (s2 : ℝ) :
    Matrix (Fin K ⊕ Fin 1) (Fin K ⊕ Fin 1) ℝ :=
  fromBlocks (s2⁻¹ • ((n : ℝ)⁻¹ • (Xᵀ * X))) 0 0 ((2 * s2 ^ 2)⁻¹ • 1)

omit mΩ in
/-- `Σ̂⁻¹ = diag(σ²·n(X'X)⁻¹, 2σ⁴)`. -/
theorem exer_sig_inv {n K : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin K) ℝ}
    (hX : (Xᵀ * X).det ≠ 0) {s2 : ℝ} (hs : 0 < s2) :
    (exerSig X s2)⁻¹ = fromBlocks ((s2 * n) • (Xᵀ * X)⁻¹) 0 0 ((2 * s2 ^ 2) • 1) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hu := isUnit_iff_ne_zero.2 hX
  have hA : (s2⁻¹ • ((n : ℝ)⁻¹ • (Xᵀ * X))) * ((s2 * n) • (Xᵀ * X)⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, mul_nonsing_inv _ hu, smul_smul,
      smul_smul]
    convert one_smul ℝ (1 : Matrix (Fin K) (Fin K) ℝ) using 2
    field_simp
  have hD : ((2 * s2 ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * ((2 * s2 ^ 2) • 1) = 1 := by
    rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ (by positivity), one_smul]
  refine Matrix.inv_eq_right_inv ?_
  rw [exerSig, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hA, hD, fromBlocks_one]

omit mΩ in
/-- **Hayashi, Analytical Exercise 3(d)** (p. 504), the Wald statistic: with `A = (R ⋮ 0)` and
`Σ̂` at `σ̂² = SSR_U/n`, `W = n·a'[AΣ̂⁻¹A']⁻¹a = n·(Rβ̂ − c)'[R(X'X)⁻¹R']⁻¹(Rβ̂ − c)/SSR_U`,
`a = Rβ̂ − c`. -/
theorem exercise_7_3_d_wald {n K r : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix (Fin r) (Fin K) ℝ) (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0)
    (y : Fin n → ℝ) (c : Fin r → ℝ) (hU : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    (n : ℝ) * ((R *ᵥ olsCoef X y - c) ⬝ᵥ
        ((fromCols R 0 * (exerSig X (olsResid X y ⬝ᵥ olsResid X y / n))⁻¹ *
          (fromCols R (0 : Matrix (Fin r) (Fin 1) ℝ))ᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - c))) =
      n * ((R *ᵥ olsCoef X y - c) ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - c))) /
        (olsResid X y ⬝ᵥ olsResid X y) := by
  set SU := olsResid X y ⬝ᵥ olsResid X y
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : 0 < SU / n := div_pos hU (by exact_mod_cast hn)
  have hASA : fromCols R 0 * (exerSig X (SU / n))⁻¹ * (fromCols R (0 : Matrix (Fin r) (Fin 1) ℝ))ᵀ
      = SU • (R * (Xᵀ * X)⁻¹ * Rᵀ) := by
    rw [exer_sig_inv hn hX hs, fromCols_mul_fromBlocks, transpose_fromCols,
      fromCols_mul_fromRows]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, transpose_zero, Matrix.mul_smul,
      Matrix.smul_mul]
    rw [div_mul_cancel₀ _ hn', Matrix.mul_assoc]
  rw [hASA]
  have hinv : (SU • (R * (Xᵀ * X)⁻¹ * Rᵀ))⁻¹ = SU⁻¹ • (R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ :=
    Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hU.ne', mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hW),
        one_smul])
  rw [hinv, smul_mulVec, dotProduct_smul, smul_eq_mul]
  field_simp

omit mΩ in
/-- **Hayashi, Analytical Exercise 3(d)**, the score at the restricted estimate
`θ̃ = (β̃, σ̃²)`, `σ̃² = SSR_R/n`, `ẽ = y − Xβ̃`: along every direction `d = (h, k)`,
`∂Qₙ(θ̃)/∂θ'd = (1/n)Σ s(w_t; θ̃)'d = ((1/(nσ̃²))X'ẽ)'h` (the `σ²`-component vanishes). -/
theorem exercise_7_3_d_score {n K : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin K) ℝ)
    (y : Fin n → ℝ) (β : Fin K → ℝ) (hS : 0 < ssr X y β) (d : (Fin K → ℝ) × ℝ) :
    (n : ℝ)⁻¹ * ∑ t, rnScore (y t, X t) (β, ssr X y β / n) d =
      ((n * (ssr X y β / n))⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) ⬝ᵥ d.1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set S := ssr X y β
  have he : ∀ t, y t - X t ⬝ᵥ β = (y - X *ᵥ β) t := fun t => rfl
  have hcross : ∑ t, (y - X *ᵥ β) t * (X t ⬝ᵥ d.1) = (Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ d.1 := by
    rw [nopt_transpose]
    simp only [dotProduct, mulVec]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hSS : ∑ t, (y - X *ᵥ β) t ^ 2 = S := by simp only [S, ssr, dotProduct, sq]
  simp only [rn_score_eq, he, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ∑ t, (y - X *ᵥ β) t / (S / n) * (X t ⬝ᵥ d.1) =
      (∑ t, (y - X *ᵥ β) t * (X t ⬝ᵥ d.1)) / (S / n) by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by ring, hcross, hSS, smul_dotProduct, smul_eq_mul]
  field_simp
  ring

omit mΩ in
/-- **Hayashi, Analytical Exercise 3(d)** (p. 504), the LM statistic: with the score
`s̃ = ((1/(nσ̃²))X'ẽ, 0)` at `θ̃` (`exercise_7_3_d_score`) and `Σ̃` at `σ̃² = SSR_R/n`,
`LM = n·s̃'Σ̃⁻¹s̃ = n·ẽ'Pẽ/SSR_R`, `P = X(X'X)⁻¹X'`. -/
theorem exercise_7_3_d_lm {n K : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : Fin n → ℝ) (β : Fin K → ℝ) (hS : 0 < ssr X y β) :
    (n : ℝ) * (Sum.elim ((n * (ssr X y β / n))⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) (0 : Fin 1 → ℝ) ⬝ᵥ
        ((exerSig X (ssr X y β / n))⁻¹ *ᵥ
          Sum.elim ((n * (ssr X y β / n))⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) (0 : Fin 1 → ℝ))) =
      n * ((y - X *ᵥ β) ⬝ᵥ (projMat X *ᵥ (y - X *ᵥ β))) / ssr X y β := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set S := ssr X y β
  have hs : 0 < S / n := div_pos hS (by exact_mod_cast hn)
  rw [exer_sig_inv hn hX hs, fromBlocks_mulVec]
  have h1 : (fun i => Sum.elim ((n * (S / n))⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) (0 : Fin 1 → ℝ)
      (Sum.inl i)) = (n * (S / n))⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β)) := rfl
  have h2 : (fun i => Sum.elim ((n * (S / n))⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) (0 : Fin 1 → ℝ)
      (Sum.inr i)) = 0 := rfl
  simp only [Function.comp_def, h1, h2, mulVec_zero, add_zero, sumElim_dotProduct_sumElim,
    zero_dotProduct]
  have hP : (Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (y - X *ᵥ β))) =
      (y - X *ᵥ β) ⬝ᵥ (projMat X *ᵥ (y - X *ᵥ β)) := by
    rw [nopt_transpose, dotProduct_comm, projMat, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hP]
  field_simp

omit mΩ in
/-- **Hayashi, Analytical Exercise 3(d)**, the LR statistic: with
`Qₙ(θ) = (1/n) log L(β, σ²)`, `LR = 2n[Qₙ(θ̂) − Qₙ(θ̃)] = n[log(SSR_R/n) − log(SSR_U/n)]`
(`exercise_7_3_b`). -/
theorem exercise_7_3_d_lr {n K : ℕ} [Nonempty (Fin n)] (X : Matrix (Fin n) (Fin K) ℝ)
    (y : Fin n → ℝ) (b bt : Fin K → ℝ) (hU : 0 < ssr X y b) (hR : 0 < ssr X y bt) :
    2 * n * ((n : ℝ)⁻¹ * logLik X y b (ssr X y b / n) -
        (n : ℝ)⁻¹ * logLik X y bt (ssr X y bt / n)) =
      n * (Real.log (ssr X y bt / n) - Real.log (ssr X y b / n)) := by
  rw [exercise_7_3_b X y b hU, exercise_7_3_b X y bt hR]
  ring

omit mΩ in
/-- **Hayashi, Analytical Exercise 3(e)** (p. 504): by Hayashi Ch 1's Analytical Exercise 5
(`SSR_R − SSR_U = (Rβ̂ − c)'[R(X'X)⁻¹R']⁻¹(Rβ̂ − c) = ẽ'Pẽ`),
`W = n(SSR_R − SSR_U)/SSR_U`, `LM = n(SSR_R − SSR_U)/SSR_R` and `LR = n log(SSR_R/SSR_U)`. -/
theorem exercise_7_3_e {n K r : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix (Fin r) (Fin K) ℝ) (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0)
    (y : Fin n → ℝ) (c : Fin r → ℝ) (hU : 0 < olsResid X y ⬝ᵥ olsResid X y)
    (hR : 0 < ssr X y (rlsCoef X y R c)) :
    n * ((R *ᵥ olsCoef X y - c) ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - c))) /
        (olsResid X y ⬝ᵥ olsResid X y) =
      n * (ssr X y (rlsCoef X y R c) - ssr X y (olsCoef X y)) / ssr X y (olsCoef X y) ∧
    n * ((y - X *ᵥ rlsCoef X y R c) ⬝ᵥ (projMat X *ᵥ (y - X *ᵥ rlsCoef X y R c))) /
        ssr X y (rlsCoef X y R c) =
      n * (ssr X y (rlsCoef X y R c) - ssr X y (olsCoef X y)) / ssr X y (rlsCoef X y R c) ∧
    (n : ℝ) * (Real.log (ssr X y (rlsCoef X y R c) / n) - Real.log (ssr X y (olsCoef X y) / n)) =
      n * Real.log (ssr X y (rlsCoef X y R c) / ssr X y (olsCoef X y)) := by
  obtain ⟨e1, e2, e3, e4⟩ := exercise_1_5_b X hX R hW y c
  have hSU : ssr X y (olsCoef X y) = olsResid X y ⬝ᵥ olsResid X y := rfl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · rw [← e2, ← e1, hSU]
  · rw [← e4, ← e3, ← e2, ← e1]
  · rw [← Real.log_div (div_pos hR hn').ne' (div_pos (hSU ▸ hU) hn').ne', div_div_div_cancel_right₀
      hn'.ne']

omit mΩ in
/-- Hayashi, Analytical Exercise 3(f) (p. 505), for the statistics of the linear regression
model: `W ≥ LR ≥ LM` (F6's `exercise_7_3_f`, since `SSR_U ≤ SSR_R`). -/
theorem exercise_7_3_f' {n K r : ℕ} (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix (Fin r) (Fin K) ℝ) (y : Fin n → ℝ) (c : Fin r → ℝ)
    (hU : 0 < ssr X y (olsCoef X y)) :
    n * ((ssr X y (rlsCoef X y R c) - ssr X y (olsCoef X y)) / ssr X y (olsCoef X y)) ≥
        n * Real.log (ssr X y (rlsCoef X y R c) / ssr X y (olsCoef X y)) ∧
      n * Real.log (ssr X y (rlsCoef X y R c) / ssr X y (olsCoef X y)) ≥
        n * ((ssr X y (rlsCoef X y R c) - ssr X y (olsCoef X y)) /
          ssr X y (rlsCoef X y R c)) :=
  Econometrics.ExtremumEstimators.exercise_7_3_f (Nat.cast_nonneg n) hU
    (eq_1_2_1 X hX y (rlsCoef X y R c)).2

end Hayashi.ExtremumEstimators
