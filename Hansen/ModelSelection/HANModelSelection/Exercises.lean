/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANModelSelection.Criteria
import HANModelSelection.Mallows
import HANModelSelection.Averaging
import HAYFiniteSampleOLS.Restricted
import HANLeastSquaresAlgebra.Partitioned

/-!
# Exercises (Hansen, §28.33, pp. 920–921)

Proved:
* **Exercise 28.1**: (28.1)–(28.2) (`exercise_28_1`);
* **Exercise 28.2**: Mallows for weighted least squares, `A = X(X'ΩX)⁻¹X'Ω`, `tr A = k`, and
  `E[C*ₚ] = R` (`exercise_28_2`);
* **Exercise 28.3**: in backward stepwise AIC regression, dropping regressor `j` changes the
  regression AIC by `n log(1 + t_j²/(n − k)) − 2`, increasing in `t_j²`, so the smallest change
  is the smallest `|t_j|` (`exercise_28_3`; Hayashi's `F = t²` and `F` in `SSR` form);
* **Exercise 28.4** (corrected): adding `x` to an active set with annihilator `M` lowers the SSE
  by `(x'ê)²/(x'Mx)` (`exercise_28_4`); the printed rule "largest absolute correlation of `x`
  with `ê`" is false in general (`exercise_28_4_printed_false`): it is right for the residualised
  regressor `Mx` (`exercise_28_4_cos`), and for the raw regressor when `x'Mx = x'x` (e.g. at the
  first step, `M = I`);
* **Exercises 28.6, 28.7**: `theorem_28_11` and (28.21)–(28.23), `wmse_lamHat_mean`
  (`exercise_28_6`, `exercise_28_7`);
* **Exercise 28.9**: for uncorrelated unbiased estimators the trace MSE of `Σwₘθ̂ₘ` is
  `Σwₘ²tr Vₘ` (`exercise_28_9_mse`), minimised on `Σwₘ = 1` by `wₘ ∝ 1/tr Vₘ`
  (`exercise_28_9`), and for two estimators the weights of (a) (`exercise_28_9_a`);
* **Exercise 28.10**: (a) the Mallows averaging criterion in fitted-value form
  (`exercise_28_10_a`); (b) without the penalty and with nested models the largest model gets
  weight one (`exercise_28_10_b`);
* **Exercise 28.11**: the JMA criterion (`exercise_28_11`).

Exercise 28.5 is interpretive (the conditional law of reported estimates after selection; no
analytic claim), Exercise 28.12 empirical; Exercise 28.8 is not formalised (see the source map).
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
  Hansen.LeastSquaresAlgebra

/-- **Exercise 28.1** (Hansen, p. 920): (28.1) `wmse θ̂ = K` and (28.2) `wmse 0 = λ`. -/
theorem exercise_28_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : Type*} [Fintype k] [DecidableEq k] {u : Ω → k → ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u 1 V) (θ : k → ℝ) :
    wmse P (fun ω => θ + u ω) θ V⁻¹ = Fintype.card k ∧
      wmse P (fun _ => (0 : k → ℝ)) θ V⁻¹ = wmseLam V θ :=
  ⟨eq_28_1 hu θ, eq_28_2 θ V⟩

/-- **Exercise 28.2** (Hansen, p. 920): weighted least squares `m̂ = AY`,
`A = X(X'ΩX)⁻¹X'Ω`, is a linear estimator with `tr A = k`, so its Mallows criterion is
`ê'ê + 2σ̃²k` and `E[C*ₚ] = R` (Theorem 28.5) under conditional homoskedasticity. -/
theorem exercise_28_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] (X : Matrix n k ℝ)
    (Ωw : Matrix n n ℝ) (hXΩ : (Xᵀ * Ωw * X).det ≠ 0) {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (m : n → ℝ) {s2t : Ω → ℝ} (hs : Integrable s2t P)
    (hs2 : ∫ ω, s2t ω ∂P = σ2) :
    (X * (Xᵀ * Ωw * X)⁻¹ * Xᵀ * Ωw).trace = Fintype.card k ∧
      ∫ ω, (mallowsCp (X * (Xᵀ * Ωw * X)⁻¹ * Xᵀ * Ωw) (s2t ω) (m + e ω) - e ω ⬝ᵥ e ω) ∂P =
        mallowsR P (X * (Xᵀ * Ωw * X)⁻¹ * Xᵀ * Ωw) m e := by
  refine ⟨?_, theorem_28_5 he _ m hs hs2⟩
  rw [Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hXΩ), trace_one]

/-- The restriction `βⱼ = 0` (dropping regressor `j`). -/
def exRow {k : Type*} [DecidableEq k] (j : k) : Matrix (Fin 1) k ℝ :=
  Matrix.of fun _ l => if l = j then (1 : ℝ) else 0

/-- **Exercise 28.3** (Hansen, p. 920; §28.15, p. 890): backward stepwise AIC. Dropping
regressor `j` (least squares under `βⱼ = 0`, Hayashi's `rlsCoef`) gives
`SSE₋ⱼ/SSE = 1 + tⱼ²/(n − k)` (Hayashi `eq_1_4_9_eq_1_4_11`, `rls_F_eq_t_sq`), so the regression
AIC (28.4) changes by `n log(1 + tⱼ²/(n − k)) − 2`; this is increasing in `tⱼ²`, so the regressor
whose omission changes AIC least is the one with the smallest `|tⱼ|`. -/
theorem exercise_28_3 {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (hnk : (Fintype.card k : ℝ) < Fintype.card n)
    (hssr : 0 < ssr X y (olsCoef X y)) :
    (∀ j, ssr X y (rlsCoef X y (exRow j) ![0]) / ssr X y (olsCoef X y) =
      1 + tRatio X y j 0 ^ 2 / ((Fintype.card n : ℝ) - Fintype.card k)) ∧
    (∀ j j', Fintype.card n * Real.log (1 + tRatio X y j 0 ^ 2 /
        ((Fintype.card n : ℝ) - Fintype.card k)) - 2 ≤
      Fintype.card n * Real.log (1 + tRatio X y j' 0 ^ 2 /
        ((Fintype.card n : ℝ) - Fintype.card k)) - 2 ↔ |tRatio X y j 0| ≤ |tRatio X y j' 0|) := by
  have hd : (0 : ℝ) < (Fintype.card n : ℝ) - Fintype.card k := by linarith
  have hn : (0 : ℝ) < Fintype.card n := by
    have : (0 : ℝ) ≤ Fintype.card k := Nat.cast_nonneg _
    linarith
  have hratio : ∀ j, ssr X y (rlsCoef X y (exRow j) ![0]) / ssr X y (olsCoef X y) =
      1 + tRatio X y j 0 ^ 2 / ((Fintype.card n : ℝ) - Fintype.card k) := by
    intro j
    have hR : ∀ z : Fin 1 → ℝ, z ᵥ* exRow j = 0 → z = 0 := by
      intro z hz
      have h := congrFun hz j
      simp [exRow, vecMul, dotProduct] at h
      ext a; fin_cases a; simpa using h
    have hW := rls_W_det_ne_zero X hX (exRow j) hR
    have h1 := eq_1_4_9_eq_1_4_11 X hX (exRow j) hW y ![0] hnk hssr.ne'
    have h2 := rls_F_eq_t_sq X hX y j 0 hnk.le
    have h3 : fWald X y (exRow j) ![0] = tRatio X y j 0 ^ 2 := h2
    rw [h1, fSSR] at h3
    simp only [Fintype.card_fin, Nat.cast_one, div_one] at h3
    rw [div_div_eq_mul_div, div_eq_iff (by positivity)] at h3
    field_simp
    linarith
  refine ⟨hratio, fun j j' => ?_⟩
  have hmono : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (Fintype.card n * Real.log (1 + a / ((Fintype.card n : ℝ) - Fintype.card k)) - 2 ≤
        Fintype.card n * Real.log (1 + b / ((Fintype.card n : ℝ) - Fintype.card k)) - 2 ↔
        a ≤ b) := by
    intro a b ha hb
    have hpa : 0 < 1 + a / ((Fintype.card n : ℝ) - Fintype.card k) := by positivity
    have hpb : 0 < 1 + b / ((Fintype.card n : ℝ) - Fintype.card k) := by positivity
    rw [sub_le_sub_iff_right, mul_le_mul_iff_of_pos_left hn, Real.log_le_log_iff hpa hpb,
      add_le_add_iff_left, div_le_div_iff_of_pos_right hd]
  rw [hmono _ _ (sq_nonneg _) (sq_nonneg _), sq_le_sq]

/-- **Exercise 28.4** (Hansen, p. 920; §28.15, p. 890), corrected. Adding a regressor `x` to an
active set `X₂` (annihilator `M = M₂`, residual `ê = MY`) gives
`SSE = ê'ê − (x'ê)²/(x'Mx)`: the step lowers the SSE by `(x'ê)²/(x'Mx)` (`x'ê = x'MY`). -/
theorem exercise_28_4 {n k₂ : Type*} [Fintype n] [Fintype k₂] [DecidableEq n] [DecidableEq k₂]
    (x : n → ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols (Matrix.of fun i (_ : Fin 1) => x i) X₂)ᵀ *
      fromCols (Matrix.of fun i (_ : Fin 1) => x i) X₂).det ≠ 0)
    (y : n → ℝ) (hxMx : 0 < x ⬝ᵥ (annMat X₂ *ᵥ x)) :
    ssr (fromCols (Matrix.of fun i (_ : Fin 1) => x i) X₂) y
        (olsCoef (fromCols (Matrix.of fun i (_ : Fin 1) => x i) X₂) y) =
      y ⬝ᵥ (annMat X₂ *ᵥ y) - (x ⬝ᵥ (annMat X₂ *ᵥ y)) ^ 2 / (x ⬝ᵥ (annMat X₂ *ᵥ x)) := by
  set X₁ : Matrix n (Fin 1) ℝ := Matrix.of fun i (_ : Fin 1) => x i
  set Z := fromCols X₁ X₂
  set M := annMat X₂
  obtain ⟨hconc, hinner, hbest⟩ := eq_3_34 X₁ X₂ hX y
  have hMs : Mᵀ = M := idem_annMat_transpose X₂
  have hX₁ : ∀ g : Fin 1 → ℝ, X₁ *ᵥ g = g 0 • x := by
    intro g; ext i; simp [X₁, mulVec, dotProduct]; ring
  -- the concentrated criterion as a scalar quadratic
  have hq : ∀ g : Fin 1 → ℝ, (y - X₁ *ᵥ g) ⬝ᵥ (M *ᵥ (y - X₁ *ᵥ g)) =
      y ⬝ᵥ (M *ᵥ y) - 2 * g 0 * (x ⬝ᵥ (M *ᵥ y)) + g 0 ^ 2 * (x ⬝ᵥ (M *ᵥ x)) := by
    intro g
    have hs : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hMs, dotProduct_comm]
    rw [hX₁, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, hs]
    simp only [smul_eq_mul, dotProduct_smul]; ring
  set a := y ⬝ᵥ (M *ᵥ y)
  set b := x ⬝ᵥ (M *ᵥ y)
  set c := x ⬝ᵥ (M *ᵥ x)
  set bh : Fin 1 → ℝ := fun j => olsCoef Z y (Sum.inl j)
  -- the full SSE equals the concentrated criterion at β̂₁
  have hfull : ssr Z y (olsCoef Z y) = (y - X₁ *ᵥ bh) ⬝ᵥ (M *ᵥ (y - X₁ *ᵥ bh)) := by
    apply le_antisymm
    · rw [← hinner bh]; exact (eq_1_2_1 Z hX y _).2
    · have hsplit : olsCoef Z y = Sum.elim bh (fun j => olsCoef Z y (Sum.inr j)) := by
        ext j; cases j <;> rfl
      have := hconc bh (fun j => olsCoef Z y (Sum.inr j))
      rw [← hsplit] at this; exact this
  rw [hfull, hq]
  apply le_antisymm
  · -- the value at β̂₁ is at most the value at the scalar minimiser
    have h := hbest (fun _ => b / c)
    rw [hq, hq] at h
    have : a - 2 * (b / c) * b + (b / c) ^ 2 * c = a - b ^ 2 / c := by field_simp; ring
    linarith
  · -- and at least the scalar minimum
    have : a - b ^ 2 / c ≤ a - 2 * bh 0 * b + bh 0 ^ 2 * c := by
      have hsq : 0 ≤ c * (bh 0 - b / c) ^ 2 := mul_nonneg hxMx.le (sq_nonneg _)
      have e : c * (bh 0 - b / c) ^ 2 = a - 2 * bh 0 * b + bh 0 ^ 2 * c - (a - b ^ 2 / c) := by
        field_simp; ring
      linarith
    exact this

/-- Hansen, Exercise 28.4, corrected selection rule: the SSE reduction
`(x'ê)²/(x'Mx) = ‖ê‖²·cos²(Mx, ê)` is the squared correlation (cosine) of the residual with the
residualised regressor `Mx` (`ê = MY`, `M` symmetric idempotent). -/
theorem exercise_28_4_cos {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hMs : Mᵀ = M)
    (hMi : M * M = M) (x y : n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ (M *ᵥ y) ∧ x ⬝ᵥ (M *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  have key : ∀ v : n → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ v) = x ⬝ᵥ (M *ᵥ v) := by
    intro v
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hMs, mulVec_mulVec, hMi,
      dotProduct_comm]
  exact ⟨(key y).symm, (key x).symm⟩

/-- Hansen, Exercise 28.4 as printed is false: the regressor with the largest absolute
(uncentred) correlation with the current residual need not lower the SSE most. With `n = 3`,
active set `X₁ = e₁` (so `M = diag(0, 1, 1)`, `ê = (0, 1, 1)` for `Y = (0, 1, 1)`),
`x_a = (0, 1, 0)` has correlation `1/√2` and lowers the SSE by `1`, while `x_b = (2, 1, 1)` has
correlation `2/√12 < 1/√2` but lowers the SSE by `2` (formula of `exercise_28_4`). -/
theorem exercise_28_4_printed_false :
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, 1]
    let e : Fin 3 → ℝ := ![0, 1, 1]
    let xa : Fin 3 → ℝ := ![0, 1, 0]
    let xb : Fin 3 → ℝ := ![2, 1, 1]
    |xb ⬝ᵥ e| / (√(xb ⬝ᵥ xb) * √(e ⬝ᵥ e)) < |xa ⬝ᵥ e| / (√(xa ⬝ᵥ xa) * √(e ⬝ᵥ e)) ∧
      (xa ⬝ᵥ e) ^ 2 / (xa ⬝ᵥ (M *ᵥ xa)) < (xb ⬝ᵥ e) ^ 2 / (xb ⬝ᵥ (M *ᵥ xb)) := by
  intro M e xa xb
  have h1 : xb ⬝ᵥ e = 2 := by norm_num [xb, e, dotProduct, Fin.sum_univ_three]
  have h2 : xa ⬝ᵥ e = 1 := by simp [xa, e, dotProduct, Fin.sum_univ_three]
  have h3 : xb ⬝ᵥ xb = 6 := by norm_num [xb, dotProduct, Fin.sum_univ_three]
  have h4 : xa ⬝ᵥ xa = 1 := by simp [xa, dotProduct, Fin.sum_univ_three]
  have h5 : xa ⬝ᵥ (M *ᵥ xa) = 1 := by
    simp [M, xa, dotProduct, mulVec, Matrix.diagonal, Fin.sum_univ_three]
  have h6 : xb ⬝ᵥ (M *ᵥ xb) = 2 := by
    norm_num [M, xb, dotProduct, mulVec, Matrix.diagonal, Fin.sum_univ_three]
  rw [h1, h2, h3, h4, h5, h6]
  have he : 0 < √(e ⬝ᵥ e) := Real.sqrt_pos.2 (by simp [e, dotProduct, Fin.sum_univ_three])
  have h6' : (2 : ℝ) < √6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor
  · rw [Real.sqrt_one, one_mul, abs_two, abs_one, div_lt_div_iff₀ (by positivity) he]
    nlinarith
  · norm_num

/-- **Exercise 28.6** (Hansen, p. 920): Theorem 28.11 with (28.21)–(28.23). -/
theorem exercise_28_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k] {u : Ω → k → ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u 1 V) (θ : k → ℝ) (w : ℝ) :
    meanVec P (fun ω => (1 - w) • (θ + u ω)) - θ = -(w • θ) ∧
      varMat P (fun ω => (1 - w) • (θ + u ω)) = (1 - w) ^ 2 • V ∧
      wmse P (fun ω => (1 - w) • (θ + u ω)) θ V⁻¹ =
        Fintype.card k * (1 - w) ^ 2 + w ^ 2 * wmseLam V θ :=
  ⟨eq_28_21 hu θ w, (eq_28_22 hu θ w).2, eq_28_23 hu θ w⟩

/-- **Exercise 28.7** (Hansen, p. 920): `λ̂ = θ̂'V⁻¹θ̂ − K` is unbiased for `λ = θ'V⁻¹θ`. -/
theorem exercise_28_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : Type*} [Fintype k] [DecidableEq k] {u : Ω → k → ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u 1 V) (θ : k → ℝ) :
    ∫ ω, ((θ + u ω) ⬝ᵥ (V⁻¹ *ᵥ (θ + u ω)) - Fintype.card k) ∂P = wmseLam V θ :=
  (wmse_lamHat_mean hu θ).2

/-- **Exercise 28.9** (Hansen, p. 920), the moment step: for unbiased `θ̂ₘ = θ + uₘ` with
mean-zero, pairwise uncorrelated errors (`E[uₘ'uⱼ] = 0`, `m ≠ j`) and `E‖uₘ‖² = tr Vₘ`, the
weighted average with `Σwₘ = 1` has `E‖Σwₘθ̂ₘ − θ‖² = Σwₘ² tr Vₘ`. -/
theorem exercise_28_9_mse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : Type*} [Fintype k]
    {M : ℕ} (u : Fin M → Ω → k → ℝ) (θ : k → ℝ) (w : Fin M → ℝ) (hw : ∑ m, w m = 1)
    (tr : Fin M → ℝ) (hint : ∀ m j, Integrable (fun ω => u m ω ⬝ᵥ u j ω) P)
    (hcross : ∀ m j, m ≠ j → ∫ ω, u m ω ⬝ᵥ u j ω ∂P = 0)
    (hvar : ∀ m, ∫ ω, u m ω ⬝ᵥ u m ω ∂P = tr m) :
    ∫ ω, (∑ m, w m • (θ + u m ω) - θ) ⬝ᵥ (∑ m, w m • (θ + u m ω) - θ) ∂P =
      ∑ m, w m ^ 2 * tr m := by
  classical
  have e1 : ∀ ω, ∑ m, w m • (θ + u m ω) - θ = ∑ m, w m • u m ω := by
    intro ω
    simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul,
      add_sub_cancel_left]
  have e2 : ∀ ω, (∑ m, w m • u m ω) ⬝ᵥ (∑ m, w m • u m ω) =
      ∑ m, ∑ j, w m * w j * (u m ω ⬝ᵥ u j ω) := by
    intro ω
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_comm]; ring
  simp_rw [e1, e2]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun j _ =>
    (hint m j).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint m j).const_mul _]
  rw [Finset.sum_eq_single m (fun j _ hj => by rw [integral_const_mul, hcross m j (Ne.symm hj),
    mul_zero]) (fun h => absurd (Finset.mem_univ m) h)]
  rw [integral_const_mul, hvar m]; ring

/-- **Exercise 28.9** (b) (Hansen, p. 920): with `tr Vₘ > 0`, on `Σwₘ = 1` the trace MSE
`Σwₘ² tr Vₘ` is minimised by `wₘ = (1/tr Vₘ)/Σⱼ(1/tr Vⱼ)`, with minimum `1/Σⱼ(1/tr Vⱼ)`. -/
theorem exercise_28_9 {M : ℕ} (tr : Fin M → ℝ) (htr : ∀ m, 0 < tr m) [NeZero M]
    (w : Fin M → ℝ) (hw : ∑ m, w m = 1) :
    (∑ m, ((tr m)⁻¹ / ∑ j, (tr j)⁻¹) ^ 2 * tr m = (∑ j, (tr j)⁻¹)⁻¹) ∧
      (∑ j, (tr j)⁻¹)⁻¹ ≤ ∑ m, w m ^ 2 * tr m := by
  have hS : 0 < ∑ j, (tr j)⁻¹ :=
    Finset.sum_pos (fun j _ => inv_pos.2 (htr j)) ⟨0, Finset.mem_univ _⟩
  set S := ∑ j, (tr j)⁻¹
  constructor
  · have e : ∀ m, ((tr m)⁻¹ / S) ^ 2 * tr m = (tr m)⁻¹ / S ^ 2 := by
      intro m; have := (htr m).ne'; field_simp
    simp_rw [e, ← Finset.sum_div]
    field_simp
    simp [S, one_div]
  · -- Cauchy–Schwarz: 1 = (Σ wₘ)² ≤ (Σ wₘ² trₘ)(Σ 1/trₘ)
    have hcs : (∑ m, w m) ^ 2 ≤ (∑ m, w m ^ 2 * tr m) * S := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m => w m * √(tr m))
        (fun m => (√(tr m))⁻¹)
      have e1 : ∀ m, w m * √(tr m) * (√(tr m))⁻¹ = w m := by
        intro m; have := Real.sqrt_pos.2 (htr m); field_simp
      have e2 : ∀ m, (w m * √(tr m)) ^ 2 = w m ^ 2 * tr m := by
        intro m; rw [mul_pow, Real.sq_sqrt (htr m).le]
      have e3 : ∀ m, ((√(tr m))⁻¹) ^ 2 = (tr m)⁻¹ := by
        intro m; rw [inv_pow, Real.sq_sqrt (htr m).le]
      simp only [e1, e2, e3] at this
      exact this
    rw [hw, one_pow] at hcs
    rw [inv_le_iff_one_le_mul₀ hS]
    linarith [mul_comm S (∑ m, w m ^ 2 * tr m)]

/-- **Exercise 28.9** (a) (Hansen, p. 920): for two estimators the optimal weighted average is
`((1/tr V₁)θ̂₁ + (1/tr V₂)θ̂₂)/(1/tr V₁ + 1/tr V₂)`: the weight on `θ̂₁` is
`(1/tr V₁)/(1/tr V₁ + 1/tr V₂)` and it minimises `w² tr V₁ + (1 − w)² tr V₂`. -/
theorem exercise_28_9_a {v₁ v₂ : ℝ} (h₁ : 0 < v₁) (h₂ : 0 < v₂) (w : ℝ) :
    (v₁⁻¹ / (v₁⁻¹ + v₂⁻¹)) ^ 2 * v₁ + (1 - v₁⁻¹ / (v₁⁻¹ + v₂⁻¹)) ^ 2 * v₂ ≤
      w ^ 2 * v₁ + (1 - w) ^ 2 * v₂ := by
  have hs : 0 < v₁⁻¹ + v₂⁻¹ := by positivity
  have e : 1 - v₁⁻¹ / (v₁⁻¹ + v₂⁻¹) = v₂⁻¹ / (v₁⁻¹ + v₂⁻¹) := by field_simp; ring
  rw [e]
  have key : w ^ 2 * v₁ + (1 - w) ^ 2 * v₂ -
      ((v₁⁻¹ / (v₁⁻¹ + v₂⁻¹)) ^ 2 * v₁ + (v₂⁻¹ / (v₁⁻¹ + v₂⁻¹)) ^ 2 * v₂) =
      (v₁ + v₂) * (w - v₁⁻¹ / (v₁⁻¹ + v₂⁻¹)) ^ 2 := by
    field_simp; ring
  nlinarith [sq_nonneg (w - v₁⁻¹ / (v₁⁻¹ + v₂⁻¹))]

/-- **Exercise 28.10** (a) (Hansen, p. 921): with `êₘ = Y − Ŷₘ` and `Σwₘ = 1`, the Mallows
averaging criterion equals `Σᵢ(Yᵢ − w₁Ŷ₁ᵢ − ⋯ − w_MŶ_Mᵢ)² + 2σ²Σwₘkₘ`. -/
theorem exercise_28_10_a {n : Type*} [Fintype n] {M : ℕ} (w : Fin M → ℝ) (hw : ∑ m, w m = 1)
    (Y : n → ℝ) (Yh : Fin M → n → ℝ) (s2 : ℝ) (km : Fin M → ℝ) :
    (∑ m, w m • (Y - Yh m)) ⬝ᵥ (∑ m, w m • (Y - Yh m)) + 2 * s2 * ∑ m, w m * km m =
      ∑ i, (Y i - ∑ m, w m * Yh m i) ^ 2 + 2 * s2 * ∑ m, w m * km m := by
  rw [← (avg_jma w hw Y Yh).1, (avg_jma w hw Y Yh).2.2]

/-- **Exercise 28.10** (b) (Hansen, p. 921): without the penalty, for nested models (symmetric
idempotent annihilators `Mₘ` with `M_L Mₘ = M_L`, `L` the largest model) the residual sum of
squares of any simplex average is at least that of the largest model, so the minimising weight
vector puts weight one on the largest model. -/
theorem exercise_28_10_b {n : Type*} [Fintype n] {M : ℕ} (Mm : Fin M → Matrix n n ℝ) (L : Fin M)
    (hLs : (Mm L)ᵀ = Mm L) (hnest : ∀ m, Mm L * Mm m = Mm L)
    (Y : n → ℝ) (w : Fin M → ℝ) (hw : ∑ m, w m = 1) :
    (Mm L *ᵥ Y) ⬝ᵥ (Mm L *ᵥ Y) ≤ (∑ m, w m • (Mm m *ᵥ Y)) ⬝ᵥ (∑ m, w m • (Mm m *ᵥ Y)) := by
  set eL := Mm L *ᵥ Y
  set d := ∑ m, w m • (Mm m *ᵥ Y) - eL
  have hd : Mm L *ᵥ d = 0 := by
    simp only [d, mulVec_sub, mulVec_sum, mulVec_smul, mulVec_mulVec, hnest, eL]
    rw [← Finset.sum_smul, hw, one_smul, sub_self]
  have horth : eL ⬝ᵥ d = 0 := by
    simp only [eL]
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hLs, hd, zero_dotProduct]
  have hsplit : ∑ m, w m • (Mm m *ᵥ Y) = eL + d := by simp only [d]; abel
  rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm d eL, horth]
  have : 0 ≤ d ⬝ᵥ d := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

/-- **Exercise 28.11** (Hansen, p. 921): the JMA criterion is
`Σᵢ(Yᵢ − w₁Ỹ₁ᵢ − ⋯ − w_MỸ_Mᵢ)²` (for `Σwₘ = 1`). -/
theorem exercise_28_11 {n : Type*} [Fintype n] {M : ℕ} (w : Fin M → ℝ) (hw : ∑ m, w m = 1)
    (Y : n → ℝ) (Yt : Fin M → n → ℝ) :
    (∑ m, w m • (Y - Yt m)) ⬝ᵥ (∑ m, w m • (Y - Yt m)) = ∑ i, (Y i - ∑ m, w m * Yt m i) ^ 2 := by
  rw [← (avg_jma w hw Y Yt).1, (avg_jma w hw Y Yt).2.2]

end Hansen.ModelSelection
