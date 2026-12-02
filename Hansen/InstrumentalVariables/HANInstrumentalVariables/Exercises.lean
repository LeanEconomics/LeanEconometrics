/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANInstrumentalVariables.Identification
import HANInstrumentalVariables.Estimators
import HANInstrumentalVariables.Variance

/-!
# Exercises (Hansen §12.43, pp. 407–413)

The analytic content of Exercises 12.1–12.21 (12.22–12.27 are empirical).

* 12.1 (`exercise_12_1`): with a dummy instrument `D` in `Y = Zβ + e`, `β̂ = Ȳ₁/Z̄₁` (the means
  over `D = 1`).
* 12.2, 12.21 (`exercise_12_2`): GLS with known `σ²(x)` is IV with `Z = X/σ²(X)`.
* 12.3 (`exercise_12_3`): IV never fits better than OLS: `Σẽᵢ² ≥ Σêᵢ²` in every sample.
* 12.4 (`exercise_12_4`): the method of moments estimator of `Γ` is `(Z'Z)⁻¹Z'X`.
* 12.5 (`exercise_12_5`): `rank Γ < k` ⇒ `β` is not identified.
* 12.7 (`exercise_12_7_b`): with `Z = (X, X²)`, 2SLS is OLS (Hayashi `tsls_ols`).
* 12.8 (`exercise_12_8`): supply–demand with exclusions: the demand slope is identified from the
  reduced form iff the supply shifter enters supply (`b₂ ≠ 0`).
* 12.9 (`exercise_12_9`): with fixed `(X, Z)`, `β̂_iv − β = (Z'X)⁻¹Z'e` (unbiased when
  `E[e | X, Z] = 0`) and its conditional variance `(Z'X)⁻¹Z'DZ(X'Z)⁻¹`.
* 12.10 (`exercise_12_10_a`): `E[Xν] = 0` for the control function error.
* 12.11 (`exercise_12_11_c`): the reduced form of `X²` and the identification condition
  `γ₁ ≠ 0`.
* 12.13 (`exercise_12_13`): `H₀ : β₂ = 0` iff `λ₂ = 0` when `rank Γ₂₂ = k₂`.
* 12.14 (`exercise_12_14_a`): the decomposition `β̂₁ = β₁ + b₁ₙ + r₁ₙ`.
* 12.15 (`exercise_12_15_a`, `exercise_12_15_d`): `Z` alone cannot identify `(β₁, β₂)`;
  with `(Z, Z²)` relevance is `π₂ ≠ 0`.
* 12.16 (`exercise_12_16_a`, `exercise_12_16_f`): `β = λ/γ`, `E[Zu] = 0`, and the delta-method
  variance of ILS equals the 2SLS variance.
* 12.17, 12.20 (`exercise_12_20`): the two-step coefficient is 2SLS but the second-stage residual
  variance differs from the 2SLS one (a two-observation example).
-/

namespace Hansen.InstrumentalVariables

open Matrix Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS Hayashi.SingleEquationGMM

variable {m k l : Type*} [Fintype m] [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

/-- Hansen, **Exercise 12.1**: in `Y = Zβ + e` (scalars) the IV estimator with a dummy
instrument `D` is `β̂ = Σ DᵢYᵢ/Σ DᵢZᵢ = Ȳ₁/Z̄₁`, the ratio of the means over the observations
with `D = 1`. -/
theorem exercise_12_1 (D z y : m → ℝ) (h1 : ∑ i, D i ≠ 0) :
    (∑ i, D i * y i) / ∑ i, D i * z i =
      ((∑ i, D i * y i) / ∑ i, D i) / ((∑ i, D i * z i) / ∑ i, D i) := by
  rw [div_div_div_cancel_right₀ h1]

omit [DecidableEq k] in
/-- Hansen, **Exercises 12.2 and 12.21**: GLS with known `σ²(Xᵢ)` is the IV estimator with the
instrument `Zᵢ = Xᵢ/σ²(Xᵢ)`: `(Z'X)⁻¹Z'Y = (X'D⁻¹X)⁻¹X'D⁻¹Y`, `D = diag(σ²(Xᵢ))`. -/
theorem exercise_12_2 [DecidableEq m] [DecidableEq k] (X : Matrix m k ℝ) (s2 : m → ℝ)
    (y : m → ℝ) :
    ivData (diagonal (fun i => (s2 i)⁻¹) * X) X y =
      (Xᵀ * diagonal (fun i => (s2 i)⁻¹) * X)⁻¹ *ᵥ ((Xᵀ * diagonal (fun i => (s2 i)⁻¹)) *ᵥ y) := by
  rw [ivData, transpose_mul, diagonal_transpose, Matrix.mulVec_mulVec]

/-- Hansen, **Exercise 12.3**: IV never fits better than OLS: for every instrument and every
sample, `Σẽᵢ² ≥ Σêᵢ²` (OLS minimises the sum of squared residuals, Hayashi's (1.2.1)); so the
answer is "no", whether or not `X` is endogenous. -/
theorem exercise_12_3 (X : Matrix m k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : m → ℝ) (b : k → ℝ) :
    ssr X y (olsCoef X y) ≤ ssr X y b :=
  (eq_1_2_1 X hX y b).2

omit [Fintype k] [DecidableEq k] in
/-- Hansen, **Exercise 12.4**: the sample analogue of `E[Zu'] = 0`, `Z'(X − ZΓ̂) = 0`, holds iff
`Γ̂ = (Z'Z)⁻¹Z'X` (when `Z'Z` is nonsingular). -/
theorem exercise_12_4 (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (hZ : (Zᵀ * Z).det ≠ 0)
    (G : Matrix l k ℝ) : Zᵀ * (X - Z * G) = 0 ↔ G = (Zᵀ * Z)⁻¹ * (Zᵀ * X) := by
  have hu : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.2 hZ
  constructor
  · intro h
    rw [Matrix.mul_sub, sub_eq_zero, ← Matrix.mul_assoc] at h
    rw [h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  · rintro rfl
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mul, sub_self]

omit [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- Hansen, **Exercise 12.5**: if `rank Γ < k` then `β` is not identified: some `β' ≠ β` gives the
same reduced form `Γβ' = Γβ` (`eq_12_22`). -/
theorem exercise_12_5 [Finite l] (G : Matrix l k ℝ) (hG : G.rank < Fintype.card k) (β : k → ℝ) :
    ∃ β' : k → ℝ, β' ≠ β ∧ G *ᵥ β' = G *ᵥ β := by
  by_contra hcon
  push Not at hcon
  have h := (eq_12_22 G (β := β) rfl).1 fun b hb => by
    by_contra hne
    exact hcon b hne hb
  omega

omit [Fintype k] [DecidableEq k] in
/-- Hansen, **Exercise 12.7 (b)**: with the instruments `Z = (X, X²)` (so `X = ZF`), 2SLS equals
least squares, since `P_ZX = X` (Hayashi's `tsls_ols`). -/
theorem exercise_12_7_b {k' : Type*} [Fintype k'] [DecidableEq k'] (Z : Matrix m l ℝ)
    (hZ : (Zᵀ * Z).det ≠ 0) (F : Matrix l k' ℝ) (y : m → ℝ) :
    tslsData Z (Z * F) y = olsCoef (Z * F) y := by
  rw [tslsData, olsCoef]
  exact tsls_ols Z hZ F y

/-- Hansen, **Exercise 12.8**: in `Q = a₀ + a₁P + a₂Y + e₁` (demand), `Q = b₀ + b₁P + b₂W + e₂`
(supply), `a₁ ≠ b₁`, the equilibrium price has reduced-form coefficient `b₂/(a₁ − b₁)` on the wage
`W` and the quantity `a₁b₂/(a₁ − b₁)`; their ratio recovers the demand slope `a₁` exactly when
`b₂ ≠ 0` (symmetrically, supply is identified iff `a₂ ≠ 0`). -/
theorem exercise_12_8 {a0 a1 a2 b0 b1 b2 Y W e1 e2 p q : ℝ} (hab : a1 ≠ b1)
    (hd : q = a0 + a1 * p + a2 * Y + e1) (hs : q = b0 + b1 * p + b2 * W + e2) :
    p = (b0 - a0 + b2 * W - a2 * Y + e2 - e1) / (a1 - b1) ∧
      q = a0 + a2 * Y + e1 + a1 * ((b0 - a0 + b2 * W - a2 * Y + e2 - e1) / (a1 - b1)) ∧
      (b2 ≠ 0 → (a1 * b2 / (a1 - b1)) / (b2 / (a1 - b1)) = a1) := by
  have h' : a1 - b1 ≠ 0 := sub_ne_zero.2 hab
  have hp : p = (b0 - a0 + b2 * W - a2 * Y + e2 - e1) / (a1 - b1) := by
    field_simp
    linarith
  refine ⟨hp, by rw [hd, hp]; ring, fun hb => ?_⟩
  field_simp

omit [DecidableEq l] in
/-- Hansen, **Exercise 12.9**: with `(X, Z)` fixed (just identified, `Z'X` nonsingular) and
`Y = Xβ + e`, `β̂_iv − β = (Z'X)⁻¹Z'e`, linear in `e` (so `E[β̂_iv | X, Z] = β` when
`E[e | X, Z] = 0`), and for `var[e | X, Z] = D`, the conditional variance
`(Z'X)⁻¹Z'D((Z'X)⁻¹Z')' = (Z'X)⁻¹(Z'DZ)(X'Z)⁻¹`. -/
theorem exercise_12_9 (Z X : Matrix m k ℝ) (hZX : (Zᵀ * X).det ≠ 0) (β : k → ℝ) (e : m → ℝ)
    (D : Matrix m m ℝ) :
    ivData Z X (X *ᵥ β + e) - β = (Zᵀ * X)⁻¹ *ᵥ (Zᵀ *ᵥ e) ∧
      (Zᵀ * X)⁻¹ * Zᵀ * D * ((Zᵀ * X)⁻¹ * Zᵀ)ᵀ = (Zᵀ * X)⁻¹ * (Zᵀ * D * Z) * (Xᵀ * Z)⁻¹ := by
  have hu : IsUnit (Zᵀ * X).det := isUnit_iff_ne_zero.2 hZX
  refine ⟨?_, ?_⟩
  · rw [ivData, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec,
      add_sub_cancel_left]
  · rw [transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_mul,
      transpose_transpose]
    simp only [Matrix.mul_assoc]

omit [DecidableEq k] [DecidableEq l] in
/-- Hansen, **Exercise 12.10 (a)**: in `X = Γ'Z + u` with `E[Ze] = 0`, `E[Zu'] = 0` and the
control function `e = u'γ + ν`, `E[uν] = 0`, the moments satisfy `E[Xν] = 0`: with
`E[Zν] = E[Ze] − E[Zu']γ = 0`, `E[Xν] = Γ'E[Zν] + E[uν] = 0` (moment algebra). -/
theorem exercise_12_10_a (G : Matrix l k ℝ) (γ : k → ℝ) (EZe : l → ℝ) (EZu : Matrix l k ℝ)
    (Euv : k → ℝ) (hZe : EZe = 0) (hZu : EZu = 0) (huv : Euv = 0) :
    Gᵀ *ᵥ (EZe - EZu *ᵥ γ) + Euv = 0 := by
  rw [hZe, hZu, huv]
  simp

/-- Hansen, **Exercise 12.11 (c)**: with `X = γ₀ + γ₁Z + u`, `X² = γ₀² + 2γ₀γ₁Z + γ₁²Z² +
(2γ₀u + 2γ₁Zu + u²)`; the coefficients of `(X, X²)` on the excluded instruments `(Z, Z²)` form
`Γ₂₂ = [γ₁ 2γ₀γ₁; 0 γ₁²]` with `det Γ₂₂ = γ₁³`, so the structural equation (12.93) is
identified iff `γ₁ ≠ 0`. -/
theorem exercise_12_11_c (γ0 γ1 Z u : ℝ) :
    (γ0 + γ1 * Z + u) ^ 2 =
      γ0 ^ 2 + 2 * γ0 * γ1 * Z + γ1 ^ 2 * Z ^ 2 + (2 * γ0 * u + 2 * γ1 * Z * u + u ^ 2) ∧
    (!![γ1, 2 * γ0 * γ1; 0, γ1 ^ 2] : Matrix (Fin 2) (Fin 2) ℝ).det = γ1 ^ 3 ∧
    ((!![γ1, 2 * γ0 * γ1; 0, γ1 ^ 2] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 ↔ γ1 ≠ 0) := by
  refine ⟨by ring, by rw [det_fin_two_of]; ring, ?_⟩
  rw [det_fin_two_of]
  constructor
  · intro h h1; apply h; rw [h1]; ring
  · intro h; have : γ1 * γ1 ^ 2 - 2 * γ0 * γ1 * 0 = γ1 ^ 3 := by ring
    rw [this]; exact pow_ne_zero 3 h

omit [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- Hansen, **Exercise 12.13**: since `λ₂ = Γ₂₂β₂` (12.15), if `rank Γ₂₂ = k₂` then
`H₀ : β₂ = 0` holds iff `λ₂ = 0`: `H₀` can be tested by a Wald test of `λ₂ = 0` in the reduced
form (12.95) estimated by OLS. -/
theorem exercise_12_13 [Fintype k] [Finite l] (G22 : Matrix l k ℝ) (hG : G22.rank = Fintype.card k)
    (β₂ : k → ℝ) : G22 *ᵥ β₂ = 0 ↔ β₂ = 0 := by
  have hinj := (loewner_rank_eq_card_iff_injective G22).1 hG
  constructor
  · intro h; exact hinj (by rw [h, Matrix.mulVec_zero])
  · rintro rfl; exact Matrix.mulVec_zero _

omit [DecidableEq l] in
/-- Hansen, **Exercise 12.14 (a)**: the misspecified IV regression of `Y₁` on `Z₁` with
instruments `Z₂` (`ℓ₂ = k₁`), when `Y₁ = Z₁β₁ + Y₂β₂ + e`:
`β̂₁ = β₁ + b₁ₙ + r₁ₙ` with `b₁ₙ = (Z₂'Z₁)⁻¹Z₂'Y₂β₂` (free of `e`) and
`r₁ₙ = (Z₂'Z₁)⁻¹Z₂'e`. -/
theorem exercise_12_14_a {k₂ : Type*} [Fintype k₂] (Z1 Z2 : Matrix m k ℝ) (Y2 : Matrix m k₂ ℝ)
    (hZ : (Z2ᵀ * Z1).det ≠ 0) (β₁ : k → ℝ) (β₂ : k₂ → ℝ) (e : m → ℝ) :
    ivData Z2 Z1 (Z1 *ᵥ β₁ + Y2 *ᵥ β₂ + e) =
      β₁ + (Z2ᵀ * Z1)⁻¹ *ᵥ ((Z2ᵀ * Y2) *ᵥ β₂) + (Z2ᵀ * Z1)⁻¹ *ᵥ (Z2ᵀ *ᵥ e) := by
  have hu : IsUnit (Z2ᵀ * Z1).det := isUnit_iff_ne_zero.2 hZ
  have hA : (Z2ᵀ * Z1)⁻¹ *ᵥ (Z2ᵀ *ᵥ (Z1 *ᵥ β₁)) = β₁ := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]
  rw [ivData, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, hA,
    Matrix.mulVec_mulVec (M := Z2ᵀ) (N := Y2)]

/-- Hansen, **Exercise 12.15 (a)**: in `Y₁ = Zβ₁ + Y₂β₂ + e` with the single instrument `Z`
(`ℓ = 1 < k = 2`), the order condition fails, so `(β₁, β₂)` cannot be estimated by 2SLS
(no `1 × 2` matrix has rank 2). -/
theorem exercise_12_15_a (A : Matrix (Fin 1) (Fin 2) ℝ) : A.rank ≠ Fintype.card (Fin 2) := by
  intro h
  have := eq_3_3_5 A h
  simp at this

/-- Hansen, **Exercise 12.15 (d)**: with the instruments `(Z, Z²)` and the reduced form
`Y₂ = π₁Z + π₂Z² + u`, `Γ̄ = [1 π₁; 0 π₂]` has full rank iff `π₂ ≠ 0` (the relevance condition
on the excluded instrument `Z²`, `ident_rank_gammaBar_iff`). -/
theorem exercise_12_15_d (π1 π2 : ℝ) :
    (gammaBar (k₁ := Fin 1) (k₂ := Fin 1) (l₂ := Fin 1) (fun _ _ => π1) (fun _ _ => π2)).rank =
      Fintype.card (Fin 1 ⊕ Fin 1) ↔ π2 ≠ 0 := by
  refine (ident_rank_gammaBar_iff _ _).trans ((loewner_rank_eq_card_iff_injective _).trans ?_)
  constructor
  · intro h h0
    have := @h (fun _ => 1) 0 (by funext i; simp [Matrix.mulVec, dotProduct, h0])
    simpa using congrFun this 0
  · intro h u v huv
    funext i
    rw [Fin.fin_one_eq_zero i]
    have := congrFun huv 0
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at this
    exact mul_left_cancel₀ h this

/-- Hansen, **Exercise 12.16 (a)**: with `Y = Xβ + e`, `X = γZ + u₂`: `Y = Zλ + u₁`,
`λ = γβ`, `u₁ = e + u₂β`; so `β = λ/γ` when `γ ≠ 0`, and `E[Zu₁] = E[Ze] + βE[Zu₂] = 0`. -/
theorem exercise_12_16_a (β γ Z e u2 : ℝ) (EZe EZu2 : ℝ) (h1 : EZe = 0) (h2 : EZu2 = 0) :
    (γ * Z + u2) * β + e = Z * (γ * β) + (e + u2 * β) ∧
      (γ ≠ 0 → γ * β / γ = β) ∧ EZe + β * EZu2 = 0 := by
  refine ⟨by ring, fun hγ => by field_simp, by rw [h1, h2]; ring⟩

/-- Hansen, **Exercise 12.16 (e)–(f)**: the delta-method variance of the indirect least squares
estimator `β̂ = λ̂/γ̂`, with `√n(θ̂ − θ) →d N(0, Ω_u/(EZ²)²)`, `Ω_u = [ω₁₁ ω₁₂; ω₁₂ ω₂₂]`, is
`g'Ω_ug/(EZ²)²` with gradient `g = (1/γ, −λ/γ²)`, `λ = γβ`; it equals
`(ω₁₁ − 2βω₁₂ + β²ω₂₂)/(γEZ²)² = E[Z²e²]/(E[ZX])²` (since `(1, −β)u = e`,
`(1, −β)Ω_u(1, −β)' = E[Z²e²]`, `E[ZX] = γEZ²`), the 2SLS variance of Theorem 12.2. -/
theorem exercise_12_16_f (β γ EZ2 o11 o12 o22 : ℝ) (hγ : γ ≠ 0) (hZ : EZ2 ≠ 0) :
    ((1 / γ) ^ 2 * o11 + 2 * (1 / γ) * (-(γ * β) / γ ^ 2) * o12 +
        (-(γ * β) / γ ^ 2) ^ 2 * o22) / EZ2 ^ 2 =
      (o11 - 2 * β * o12 + β ^ 2 * o22) / (γ * EZ2) ^ 2 := by
  field_simp
  ring

/-- Hansen, **Exercises 12.17 and 12.20**: the two-step computation gives the 2SLS coefficient
(`est_fitted_eq`) but its residual `v̂ = Y − X̂β̂` differs from the 2SLS residual `ê = Y − Xβ̂`
((12.41)), so the second-stage variance estimate and standard errors are wrong in general. With
`n = 2`, `Z = (1, 0)'`, `X = (1, 1)'`, `Y = (1, 0)'`: `β̂ = 1`, `X̂ = (1, 0)'`, `Σv̂ᵢ² = 0` but
`Σêᵢ² = 1`. -/
theorem exercise_12_20 :
    let z : Fin 2 → ℝ := ![1, 0]
    let x : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![1, 0]
    let b := (∑ i, z i * y i) / ∑ i, z i * x i
    let xh : Fin 2 → ℝ := fun i => z i * ((∑ j, z j * x j) / ∑ j, z j ^ 2)
    b = 1 ∧ (∑ i, (y i - xh i * b) ^ 2) = 0 ∧ (∑ i, (y i - x i * b) ^ 2) = 1 := by
  simp [Fin.sum_univ_two]

end Hansen.InstrumentalVariables
