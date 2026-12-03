/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANPanelData.FixedEffects
import HANPanelData.RandomEffects

/-!
# Exercises of Chapter 17

Hansen, *Econometrics* (2022), §17.44, pp. 651–652: the analytic parts of the exercises.

Each exercise restates the module theorem that proves it:
* Exercise 17.1(a): (17.11)–(17.12) (`eq_17_11`, `eq_17_12`) — `exercise_17_1_a`;
  17.1(b): (17.13) (`eq_17_13`) — `exercise_17_1_b`;
* Exercise 17.2: `exercise_17_2` (`HANPanelData.FixedEffects`);
* Exercise 17.3: `exercise_17_3`, `exercise_17_3_printed_false` (`HANPanelData.FixedEffects`);
* Exercise 17.4: (17.24) (`eq_17_24`) — `exercise_17_4`;
* Exercise 17.5: (17.28) (`eq_17_28`) — `exercise_17_5`;
* Exercise 17.6: `exercise_17_6` (`HANPanelData.Differencing`);
* Exercise 17.7: the levels error `eᵢₜ = uᵢ + εᵢₜ` has `E[eᵢₜ²] = σ_u² + σ_ε²`, which justifies
  `σ̂_u² = σ̂_e² − σ̂_ε²` (`exercise_17_7`, from `rnd_cov`);
* Exercise 17.8: (17.37) (`eq_17_37`) — `exercise_17_8`;
* Exercise 17.9: `exercise_17_9` (`HANPanelData.Asymptotics`);
* Exercise 17.10: (17.57) (`eq_17_57`) — `exercise_17_10`;
* Exercise 17.11(a): (17.59) (`eq_17_59`) — `exercise_17_11_a`; 17.11(b): (17.58)
  (`eq_17_58`) — `exercise_17_11_b`;
* Exercise 17.12(a)–(c): (17.61), (17.62), (17.60) (`eq_17_61`, `eq_17_62`, `eq_17_60`) —
  `exercise_17_12_a`, `exercise_17_12_b`, `exercise_17_12_c`;
* Exercise 17.13: regressing `Ẏ` on `(Ẋ, (Ẋ)²)` is wrong, since `(X²)˙ ≠ (Ẋ)²`; with `N = 1`,
  `T = 3`, `X = (0, 1, 2)`, `Y = X²` (`β = (0, 1)`, no error) it gives `(2, 1/3)`, while the
  fixed-effects estimator, least squares of `Ẏ` on `(Ẋ, (X²)˙)`, gives `(0, 1)`
  (`exercise_17_13`);
* Exercise 17.14: `exercise_17_14` (`HANPanelData.TimeInvariant`);
* Exercises 17.15–17.18 are empirical (not formalised).
-/

namespace Hansen.PanelData

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS
  Hayashi.PanelData

variable {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*} [∀ i, Fintype (τ i)]
  [∀ i, DecidableEq (τ i)] {k : Type*} [Fintype k] [DecidableEq k]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, **Exercise 17.1(a)** (p. 651): show (17.11) and (17.12): under Assumption 17.1 the
GLS and pooled estimators are unbiased with variances `σ_ε²(ΣXᵢ'Ωᵢ⁻¹Xᵢ)⁻¹` and
`σ_ε²(ΣXᵢ'Xᵢ)⁻¹(ΣXᵢ'ΩᵢXᵢ)(ΣXᵢ'Xᵢ)⁻¹` (`eq_17_11`, `eq_17_12`). -/
theorem exercise_17_1_a {P : Measure Ω} [IsProbabilityMeasure P] (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : (∑ i, (X i)ᵀ * X i).det ≠ 0) (β : k → ℝ) {r σε2 : ℝ} (hr : 0 ≤ r)
    {e : Ω → (Σ i, τ i) → ℝ}
    (he : ErrorMoments (Σ i, τ i) P e σε2 (blockDiagonal' fun i => rndOmega (τ i) r)) :
    (meanVec P (fun ω => glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) r)
      (pnlStack X *ᵥ β + e ω)) = β ∧
    varMat P (fun ω => glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) r)
      (pnlStack X *ᵥ β + e ω)) = σε2 • (∑ i, (X i)ᵀ * (rndOmega (τ i) r)⁻¹ * X i)⁻¹) ∧
    (meanVec P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + e ω)) = β ∧
    varMat P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + e ω)) =
      σε2 • ((∑ i, (X i)ᵀ * X i)⁻¹ * (∑ i, (X i)ᵀ * rndOmega (τ i) r * X i) *
        (∑ i, (X i)ᵀ * X i)⁻¹)) :=
  ⟨eq_17_11 X hX β hr he, eq_17_12 X hX β he⟩

/-- Hansen, **Exercise 17.1(b)** (p. 651): show (17.13), `V_gls ≤ V_pool` (`eq_17_13`). -/
theorem exercise_17_1_b {P : Measure Ω} [IsProbabilityMeasure P] (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : (∑ i, (X i)ᵀ * X i).det ≠ 0) (β : k → ℝ) {r σε2 : ℝ} (hr : 0 ≤ r)
    {e : Ω → (Σ i, τ i) → ℝ}
    (he : ErrorMoments (Σ i, τ i) P e σε2 (blockDiagonal' fun i => rndOmega (τ i) r)) :
    (σε2 • ((∑ i, (X i)ᵀ * X i)⁻¹ * (∑ i, (X i)ᵀ * rndOmega (τ i) r * X i) *
        (∑ i, (X i)ᵀ * X i)⁻¹) -
      σε2 • (∑ i, (X i)ᵀ * (rndOmega (τ i) r)⁻¹ * X i)⁻¹).PosSemidef :=
  (eq_17_13 X hX β hr he).2

/-- Hansen, **Exercise 17.4** (p. 651): show (17.24), `V_fe = (ΣẊᵢ'Ẋᵢ)⁻¹(ΣẊᵢ'ΣᵢẊᵢ)(ΣẊᵢ'Ẋᵢ)⁻¹`
(`eq_17_24`). -/
theorem exercise_17_4 [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (u : Ω → N → ℝ) {ε : Ω → (Σ i, τ i) → ℝ}
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0)
    (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) (S : ∀ i, Matrix (τ i) (τ i) ℝ)
    (hV : varMat P ε = blockDiagonal' S) :
    varMat P (fun ω => pnlFE X (fxeModel X β (u ω) (ε ω))) = fxeVfe X S :=
  eq_17_24 X β u hA hL S hV

/-- Hansen, **Exercise 17.5** (p. 651): show (17.28): with no individual effect and i.i.d.
errors, `V⁰_fe ≥ V_pool` (`eq_17_28`). -/
theorem exercise_17_5 [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) {ε : Ω → (Σ i, τ i) → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments (Σ i, τ i) P ε σ2 1)
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0) :
    ((∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ -
      (∑ i, (X i)ᵀ * X i)⁻¹).PosSemidef ∧
    (varMat P (fun ω => pnlFE X (fxeModel X β 0 (ε ω))) -
      varMat P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + ε ω))).PosSemidef :=
  (eq_17_28 X β hε hA).2

omit [∀ i, Fintype (τ i)] in
/-- Hansen, **Exercise 17.7** (p. 651), analytic part: under Assumption 17.1 the levels error
`eᵢₜ = uᵢ + εᵢₜ` has `E[eᵢₜ²] = σ_u² + σ_ε²`, so `σ_u² = E[eᵢₜ²] − σ_ε²`; this justifies
estimating `σ_u²` by `σ̂_e² − σ̂_ε²`, with `σ̂_e² = n⁻¹ΣᵢΣₜêᵢₜ²` from the levels residuals and
`σ̂_ε²` the fixed-effects error variance (17.37) (from `rnd_cov`). -/
theorem exercise_17_7 {P : Measure Ω} [IsProbabilityMeasure P] {u : Ω → N → ℝ}
    {ε : Ω → (Σ i, τ i) → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (hε : ∀ c, MemLp (fun ω => ε ω c) 2 P) (hu0 : ∀ i, ∫ ω, u ω i ∂P = 0)
    (hε0 : ∀ c, ∫ ω, ε ω c ∂P = 0) (huε : crossCov P u ε = 0) {σu2 σε2 : ℝ}
    (hvu : varMat P u = σu2 • 1) (hvε : varMat P ε = σε2 • 1) (c : Σ i, τ i) :
    ∫ ω, (pnlD N τ *ᵥ u ω + ε ω) c ^ 2 ∂P = σu2 + σε2 ∧
      σu2 = ∫ ω, (pnlD N τ *ᵥ u ω + ε ω) c ^ 2 ∂P - σε2 := by
  have hv := congrFun (congrFun (rnd_cov hu hε huε hvu hvε).1 c) c
  have hm : ∫ ω, (pnlD N τ *ᵥ u ω + ε ω) c ∂P = 0 := by
    simp only [rnd_D_mulVec, Pi.add_apply]
    rw [integral_add ((hu c.1).integrable one_le_two) ((hε c).integrable one_le_two), hu0, hε0,
      add_zero]
  have h1 : ∫ ω, (pnlD N τ *ᵥ u ω + ε ω) c ^ 2 ∂P = σu2 + σε2 := by
    obtain ⟨i, t⟩ := c
    simp only [varMat, crossCov, of_apply, covariance, hm, sub_zero] at hv
    rw [blockDiagonal'_apply_eq] at hv
    simp only [Matrix.add_apply, Matrix.smul_apply, onesMat, of_apply, smul_eq_mul, mul_one,
      Matrix.one_apply_eq] at hv
    simpa [sq] using hv
  exact ⟨h1, by rw [h1]; ring⟩

/-- Hansen, **Exercise 17.8** (p. 651): `σ̂_ε²` of (17.37) is unbiased under (17.18), (17.25),
(17.26) (`eq_17_37`). -/
theorem exercise_17_8 [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ)
    (hW : ((fromCols (pnlD N τ) (pnlStack X))ᵀ * fromCols (pnlD N τ) (pnlStack X)).det ≠ 0)
    (β : k → ℝ) (u : Ω → N → ℝ) {ε : Ω → (Σ i, τ i) → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments (Σ i, τ i) P ε σ2 1)
    (hnk : Fintype.card N + Fintype.card k < Fintype.card (Σ i, τ i)) :
    ∫ ω, (∑ i, (withinQ (τ i) *ᵥ fxeModel X β (u ω) (ε ω) i -
        (withinQ (τ i) * X i) *ᵥ pnlFE X (fxeModel X β (u ω) (ε ω))) ⬝ᵥ
      (withinQ (τ i) *ᵥ fxeModel X β (u ω) (ε ω) i -
        (withinQ (τ i) * X i) *ᵥ pnlFE X (fxeModel X β (u ω) (ε ω)))) /
      ((Fintype.card (Σ i, τ i) : ℝ) - Fintype.card N - Fintype.card k) ∂P = σ2 :=
  eq_17_37 X hW β u hε hnk

/-- Hansen, **Exercise 17.10** (p. 652): show (17.57),
`E[ε̇ᵢₜ²] = ((T − 2)/T)σᵢₜ² + T⁻²Σₛσᵢₛ²` (`eq_17_57`). -/
theorem exercise_17_10 (ι : Type*) [Fintype ι] [DecidableEq ι] {T : ℕ}
    (hT : Fintype.card ι = T) {P : Measure Ω} {e : Ω → ι → ℝ}
    (hL : ∀ t, MemLp (fun ω => e ω t) 2 P) (σ2 : ι → ℝ)
    (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) (t : ι) :
    ∫ ω, (withinQ ι *ᵥ e ω) t ^ 2 ∂P = ((T - 2) / T) * σ2 t + ((∑ s, σ2 s) / T) / T :=
  eq_17_57 ι hT hL σ2 hS t

/-- Hansen, **Exercise 17.11(a)** (p. 652): `σ̂ᵢ²` of (17.59) is unbiased for
`σᵢ² = T⁻¹Σₜσᵢₜ²` (`eq_17_59`). -/
theorem exercise_17_11_a (ι : Type*) [Fintype ι] [DecidableEq ι] {T : ℕ}
    (hT : Fintype.card ι = T) (h2 : 2 ≤ T) {P : Measure Ω} {e : Ω → ι → ℝ}
    (hL : ∀ t, MemLp (fun ω => e ω t) 2 P) (σ2 : ι → ℝ)
    (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) :
    ∫ ω, (∑ t, (withinQ ι *ᵥ e ω) t ^ 2) / (T - 1) ∂P = (∑ s, σ2 s) / T :=
  eq_17_59 ι hT h2 hL σ2 hS

/-- Hansen, **Exercise 17.11(b)** (p. 652): the Stock–Watson estimator `Ṽ_fe` (17.58) is
unbiased for `V_fe` (`eq_17_58`). -/
theorem exercise_17_11_b {P : Measure Ω} (X : ∀ i, Matrix (τ i) k ℝ)
    {ε : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) (σ2 : ∀ i, τ i → ℝ)
    (hS : ∀ c c', ∫ ω, ε ω c * ε ω c' ∂P = if c = c' then σ2 c.1 c.2 else 0) {T : ℕ}
    (hT : ∀ i, Fintype.card (τ i) = T) (h3 : 3 ≤ T) (a b : k) :
    ∫ ω, fxeSW T X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) a b ∂P =
      fxeVfe X (fun i => diagonal (σ2 i)) a b :=
  eq_17_58 X hL σ2 hS hT h3 a b

/-- Hansen, **Exercise 17.12(a)** (p. 652): show (17.61) (`eq_17_61`). -/
theorem exercise_17_12_a (ι : Type*) [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {e : Ω → ι → ℝ} (hL : ∀ t, MemLp (fun ω => e ω t) 2 P) (σ2 : ι → ℝ)
    (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) (t : ι) :
    ∫ ω, (withinQ ι *ᵥ e ω) t ^ 2 ∂P =
      ((Fintype.card ι - 2) / Fintype.card ι) * σ2 t +
        (∑ s, σ2 s) / Fintype.card ι / Fintype.card ι :=
  eq_17_61 ι hL σ2 hS t

/-- Hansen, **Exercise 17.12(b)** (p. 652): show (17.62) (`eq_17_62`). -/
theorem exercise_17_12_b (ι : Type*) [Fintype ι] [DecidableEq ι] (h2 : 2 ≤ Fintype.card ι)
    {P : Measure Ω} {e : Ω → ι → ℝ} (hL : ∀ t, MemLp (fun ω => e ω t) 2 P) (σ2 : ι → ℝ)
    (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) :
    ∫ ω, (∑ t, (withinQ ι *ᵥ e ω) t ^ 2) / (Fintype.card ι - 1) ∂P =
      (∑ s, σ2 s) / Fintype.card ι :=
  eq_17_62 ι h2 hL σ2 hS

/-- Hansen, **Exercise 17.12(c)** (p. 652): the unbalanced estimator `Ṽ_fe` (17.60) is
unbiased for `V_fe` (`eq_17_60`). -/
theorem exercise_17_12_c [∀ i, Nonempty (τ i)] {P : Measure Ω} (X : ∀ i, Matrix (τ i) k ℝ)
    {ε : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) (σ2 : ∀ i, τ i → ℝ)
    (hS : ∀ c c', ∫ ω, ε ω c * ε ω c' ∂P = if c = c' then σ2 c.1 c.2 else 0) (a b : k) :
    ∫ ω, fxeSWu X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) a b ∂P =
      fxeVfe X (fun i => diagonal (σ2 i)) a b :=
  eq_17_60 X hL σ2 hS a b

/-! ### Exercise 17.13 -/

/-- The regressor `X = (0, 1, 2)` of the Exercise 17.13 counterexample. -/
def exercise_17_13_x : Fin 3 → ℝ := ![0, 1, 2]

/-- The correct regressor matrix `(Xᵢₜ, Xᵢₜ²)`. -/
def exercise_17_13_X : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun t j => if j = 0 then exercise_17_13_x t else exercise_17_13_x t ^ 2

/-- The researcher's regressor matrix `(Ẋᵢₜ, Ẋᵢₜ²)`. -/
noncomputable def exercise_17_13_W : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun t j => if j = 0 then (withinQ (Fin 3) *ᵥ exercise_17_13_x) t
    else (withinQ (Fin 3) *ᵥ exercise_17_13_x) t ^ 2

/-- Hansen, **Exercise 17.13** (p. 652): in `Yᵢₜ = Xᵢₜβ₁ + Xᵢₜ²β₂ + uᵢ + εᵢₜ`, regressing `Ẏᵢₜ`
on `(Ẋᵢₜ, Ẋᵢₜ²)` is not the fixed-effects estimator, because the within transform of `X²` is
not the square of `Ẋ`. With `N = 1`, `T = 3`, `X = (0, 1, 2)`, `Y = X²` (`β = (0, 1)`, no
error), `(X²)˙ = (−5/3, −2/3, 7/3) ≠ (Ẋ)² = (1, 0, 1)`, the researcher's regression gives
`(2, 1/3)`, while the correct fixed-effects estimator (least squares of `Ẏ` on
`(Ẋ, (X²)˙)`, `pnlFE` with regressors `(X, X²)`) recovers `(0, 1)`. -/
theorem exercise_17_13 :
    withinQ (Fin 3) *ᵥ (fun t => exercise_17_13_x t ^ 2) ≠
        (fun t => (withinQ (Fin 3) *ᵥ exercise_17_13_x) t ^ 2) ∧
      olsCoef exercise_17_13_W (withinQ (Fin 3) *ᵥ fun t => exercise_17_13_x t ^ 2) =
        ![2, 1 / 3] ∧
      pnlFE (fun _ : Unit => exercise_17_13_X)
        (fun _ : Unit => fun t => exercise_17_13_x t ^ 2) = ![0, 1] := by
  have hx : withinQ (Fin 3) *ᵥ exercise_17_13_x = ![-1, 0, 1] := by
    funext t
    rw [eq_5_1_11]
    fin_cases t <;> simp [exercise_17_13_x, Fin.sum_univ_three] <;> norm_num
  have hy : withinQ (Fin 3) *ᵥ (fun t => exercise_17_13_x t ^ 2) = ![-5 / 3, -2 / 3, 7 / 3] := by
    funext t
    rw [eq_5_1_11]
    fin_cases t <;> simp [exercise_17_13_x, Fin.sum_univ_three] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, hy]
    intro h
    have := congrFun h 1
    norm_num at this
  · have hW : exercise_17_13_W = !![-1, 1; 0, 0; 1, 1] := by
      ext t j
      fin_cases t <;> fin_cases j <;> simp [exercise_17_13_W, hx]
    rw [hW, hy]
    have hdet : ((!![-1, 1; 0, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ *
        (!![-1, 1; 0, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ)).det ≠ 0 := by
      simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
    refine (alg_normal_eq_unique' _ hdet _ ?_).symm
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  · have hmod : (fun _ : Unit => fun t => exercise_17_13_x t ^ 2) =
        fun i => exercise_17_13_X *ᵥ ![0, 1] + (fun _ => (0 : Unit → ℝ) i) + 0 := by
      funext i t
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, exercise_17_13_X, of_apply]
      simp
    have hA : (∑ _i : Unit, exercise_17_13_Xᵀ * withinQ (Fin 3) * exercise_17_13_X).det ≠ 0 := by
      simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three, within_Q_apply,
        exercise_17_13_X, exercise_17_13_x]
      norm_num
    rw [hmod, eq_17_35 (fun _ => exercise_17_13_X) ![0, 1] 0 (fun _ => 0) hA]
    simp

end Hansen.PanelData
