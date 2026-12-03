/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANPanelData.RandomEffects
import HAYPanelData.GMMInterpretation

/-!
# The between estimator

Hansen, *Econometrics* (2022), §17.14, pp. 617–618.

Individual means `X̄ᵢ = Tᵢ⁻¹Σₜ Xᵢₜ`, `Ȳᵢ` (`btwXbar`, `btwYbar`) satisfy the individual-mean
equation (17.41) `Ȳᵢ = X̄ᵢ'β + uᵢ + ε̄ᵢ` (`eq_17_41`; Basics' `eq_17_20`). Conditioning on `X`
is as in `HANPanelData.RandomEffects`: fixed regressors, a random error `e` with
`var e = diag{1ᵢ1ᵢ'σ_u² + Iᵢσ_ε²}` (Assumption 17.1, `rnd_cov`).

Proved:
* `β̂_be = (ΣX̄ᵢX̄ᵢ')⁻¹ΣX̄ᵢȲᵢ` is least squares on the `N` individual means (`btwBE`,
  `btw_be_eq`); `β̃_be = (ΣTᵢX̄ᵢX̄ᵢ')⁻¹ΣTᵢX̄ᵢȲᵢ` (`btwBEw`) is least squares at the level of
  observations (`btw_obs`) and weighted least squares on the individual means with weights `Tᵢ`
  (`btw_wls`); in balanced panels `β̃_be = β̂_be` (`btw_balanced`);
* under random effects the individual-mean errors `ūᵢ + ε̄ᵢ` are uncorrelated with variances
  `σᵢ² = σ_u² + σ_ε²/Tᵢ` (`btw_var_ebar`), so `β̂_be` is unbiased with
  `V_be = (ΣX̄ᵢX̄ᵢ')⁻¹(ΣX̄ᵢX̄ᵢ'σᵢ²)(ΣX̄ᵢX̄ᵢ')⁻¹` (`btw_var`), which in a balanced panel is
  `(ΣX̄ᵢX̄ᵢ')⁻¹(σ_u² + σ_ε²/T)` (`btw_var_balanced`);
* `σ_b² = N⁻¹Σσᵢ² = σ_u² + σ_ε²/T̄` with `T̄ = N/ΣTᵢ⁻¹` the harmonic mean (`btw_sigma_b`), and
  `T̄ = T` in a balanced panel (`btw_Tbar_balanced`);
* (17.42)–(17.44): `σ̂_b²` (`btwS2b`, `eq_17_42`), `σ̂_u² = σ̂_b² − σ̂_ε²/T̄` (`btwS2u`) and the
  truncated `max(0, ·)` (`btwS2uPos`, `eq_17_44`: nonnegative, equal to (17.43) when that is
  nonnegative); in a balanced panel `σ̂_b²` is unbiased for `σ_b²` (`btw_s2b_unbiased`,
  Hayashi's Proposition 1.2).
-/

namespace Hansen.PanelData

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS
  Hayashi.PanelData

variable {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*} [∀ i, Fintype (τ i)]
  [∀ i, DecidableEq (τ i)] {k : Type*} [Fintype k] [DecidableEq k]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, §17.14, p. 617: the `N × k` matrix of individual means, row `i` is
`X̄ᵢ = Tᵢ⁻¹Σ_{t ∈ Sᵢ} Xᵢₜ`. -/
noncomputable def btwXbar (X : ∀ i, Matrix (τ i) k ℝ) : Matrix N k ℝ :=
  Matrix.of fun i a => (∑ t, X i t a) / Fintype.card (τ i)

/-- Hansen, §17.14, p. 617: the vector of individual means `Ȳᵢ = Tᵢ⁻¹Σ_{t ∈ Sᵢ} Yᵢₜ`. -/
noncomputable def btwYbar (y : ∀ i, τ i → ℝ) : N → ℝ :=
  fun i => (∑ t, y i t) / Fintype.card (τ i)

omit [DecidableEq N] [∀ i, DecidableEq (τ i)] [Fintype N] [DecidableEq k] in
/-- Hansen, **(17.41)**, p. 617: if `Yᵢₜ = Xᵢₜ'β + eᵢₜ`, then `Ȳᵢ = X̄ᵢ'β + ēᵢ` (with
`eᵢₜ = uᵢ + εᵢₜ`, `ēᵢ = uᵢ + ε̄ᵢ`; Basics' `eq_17_20`). -/
theorem eq_17_41 (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (e : (Σ i, τ i) → ℝ) :
    btwYbar (fun i t => X i t ⬝ᵥ β + e ⟨i, t⟩) =
      btwXbar X *ᵥ β + btwYbar (fun i t => e ⟨i, t⟩) := by
  ext i
  simp only [btwYbar, btwXbar, Pi.add_apply, Matrix.mulVec, dotProduct, of_apply,
    Finset.sum_add_distrib, add_div, Finset.sum_div, div_mul_eq_mul_div, Finset.sum_mul]
  rw [Finset.sum_comm]

omit [∀ i, DecidableEq (τ i)] [DecidableEq k] [Fintype k] in
/-- `X̄'diag(w)X̄ = Σᵢ wᵢX̄ᵢX̄ᵢ'`. -/
theorem btw_gram (X : ∀ i, Matrix (τ i) k ℝ) (w : N → ℝ) :
    (btwXbar X)ᵀ * diagonal w * btwXbar X =
      ∑ i, w i • vecMulVec (btwXbar X i) (btwXbar X i) := by
  ext a b
  simp only [Matrix.mul_apply, transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq N] [∀ i, DecidableEq (τ i)] [DecidableEq k] [Fintype k] in
/-- `X̄'X̄ = ΣᵢX̄ᵢX̄ᵢ'`. -/
theorem btw_gram_one (X : ∀ i, Matrix (τ i) k ℝ) :
    (btwXbar X)ᵀ * btwXbar X = ∑ i, vecMulVec (btwXbar X i) (btwXbar X i) := by
  classical
  have h := btw_gram X fun _ => 1
  rwa [diagonal_one, Matrix.mul_one, Finset.sum_congr rfl fun i _ => one_smul ℝ _] at h

omit [∀ i, DecidableEq (τ i)] [DecidableEq k] [Fintype k] in
/-- `X̄'diag(w)Ȳ = ΣᵢwᵢX̄ᵢȲᵢ`. -/
theorem btw_cross (X : ∀ i, Matrix (τ i) k ℝ) (w : N → ℝ) (v : N → ℝ) :
    ((btwXbar X)ᵀ * diagonal w) *ᵥ v = ∑ i, (w i * v i) • btwXbar X i := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, transpose_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Hansen, §17.14, p. 617: the between estimator, least squares on the `N` individual means. -/
noncomputable def btwBE (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) : k → ℝ :=
  olsCoef (btwXbar X) (btwYbar y)

omit [DecidableEq N] [∀ i, DecidableEq (τ i)] in
/-- Hansen, §17.14, p. 617: `β̂_be = (ΣX̄ᵢX̄ᵢ')⁻¹ΣX̄ᵢȲᵢ`. -/
theorem btw_be_eq (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) :
    btwBE X y = (∑ i, vecMulVec (btwXbar X i) (btwXbar X i))⁻¹ *ᵥ
      ∑ i, btwYbar y i • btwXbar X i := by
  classical
  have h := btw_cross X (fun _ => 1) (btwYbar y)
  rw [diagonal_one, Matrix.mul_one] at h
  rw [btwBE, olsCoef, btw_gram_one, h]
  simp only [one_mul]

/-- Hansen, §17.14, p. 617: the observation-level between estimator
`β̃_be = (ΣTᵢX̄ᵢX̄ᵢ')⁻¹ΣTᵢX̄ᵢȲᵢ`. -/
noncomputable def btwBEw (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) : k → ℝ :=
  (∑ i, (Fintype.card (τ i) : ℝ) • vecMulVec (btwXbar X i) (btwXbar X i))⁻¹ *ᵥ
    ∑ i, ((Fintype.card (τ i) : ℝ) * btwYbar y i) • btwXbar X i

omit [DecidableEq N] [∀ i, DecidableEq (τ i)] in
/-- Hansen, §17.14, p. 617: least squares of `Ȳᵢ` on `X̄ᵢ` at the level of observations (each
individual mean repeated `Tᵢ` times, `ΣᵢΣ_{t ∈ Sᵢ}X̄ᵢX̄ᵢ'`) is `β̃_be`. -/
theorem btw_obs (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) :
    olsCoef (pnlStack fun i => (Matrix.of fun (_ : τ i) (a : k) => btwXbar X i a :
      Matrix (τ i) k ℝ))
      (pnlStackV fun i _ => btwYbar y i) = btwBEw X y := by
  have e1 : ∀ i, (Matrix.of fun (_ : τ i) (a : k) => btwXbar X i a : Matrix (τ i) k ℝ)ᵀ *
      (Matrix.of fun (_ : τ i) (a : k) => btwXbar X i a : Matrix (τ i) k ℝ) =
      (Fintype.card (τ i) : ℝ) • vecMulVec (btwXbar X i) (btwXbar X i) := fun i => by
    ext a b
    simp [Matrix.mul_apply, vecMulVec_apply]
  have e2 : ∀ i, (Matrix.of fun (_ : τ i) (a : k) => btwXbar X i a : Matrix (τ i) k ℝ)ᵀ *ᵥ
      (fun _ => btwYbar y i) = ((Fintype.card (τ i) : ℝ) * btwYbar y i) • btwXbar X i :=
    fun i => by
      ext a
      simp only [Matrix.mulVec, dotProduct, transpose_apply, of_apply, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
      ring
  rw [olsCoef, pnl_stack_gram, pnl_stack_mulVec, btwBEw]
  simp only [e1, e2]

omit [∀ i, DecidableEq (τ i)] in
/-- Hansen, §17.14, p. 618: `β̃_be` is weighted least squares on the individual means with
weights `Tᵢ` (Hayashi's GLS with `V = diag(Tᵢ⁻¹)`). -/
theorem btw_wls [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) :
    glsCoef (btwXbar X) (diagonal fun i => (Fintype.card (τ i) : ℝ)⁻¹) (btwYbar y) =
      btwBEw X y := by
  have hinv : (diagonal fun i => (Fintype.card (τ i) : ℝ)⁻¹)⁻¹ =
      diagonal fun i => (Fintype.card (τ i) : ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [glsCoef, hinv, btw_gram, btw_cross, btwBEw]

omit [∀ i, DecidableEq (τ i)] [DecidableEq N] in
/-- Hansen, §17.14, p. 618: in a balanced panel (`Tᵢ = T` for all `i`), `β̃_be = β̂_be`. -/
theorem btw_balanced {T : ℕ} (hT : ∀ i, Fintype.card (τ i) = T) (hT0 : T ≠ 0)
    (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) : btwBEw X y = btwBE X y := by
  have h := gm_inv_smul_mulVec (c := (T : ℝ)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.2 hT0))
    (∑ i, vecMulVec (btwXbar X i) (btwXbar X i)) (∑ i, btwYbar y i • btwXbar X i)
  rw [inv_inv, Finset.smul_sum, Finset.smul_sum] at h
  rw [btw_be_eq, ← h, btwBEw]
  simp only [hT, smul_smul]

/-! ### Variance under random effects -/

/-- The `N × n` averaging matrix `(D'D)⁻¹D'`: `(D̄e)ᵢ = Tᵢ⁻¹Σₜeᵢₜ = ēᵢ`. -/
noncomputable def btwDbar (N : Type*) (τ : N → Type*) [DecidableEq N] [∀ i, Fintype (τ i)] :
    Matrix N (Σ i, τ i) ℝ :=
  Matrix.of fun i c => if c.1 = i then (Fintype.card (τ i) : ℝ)⁻¹ else 0

omit [∀ i, DecidableEq (τ i)] in
/-- `D̄e` is the vector of individual means `ēᵢ`. -/
theorem btw_Dbar_mulVec (e : (Σ i, τ i) → ℝ) :
    btwDbar N τ *ᵥ e = btwYbar (fun i t => e ⟨i, t⟩) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, btwDbar, of_apply, Fintype.sum_sigma, ite_mul,
    zero_mul, btwYbar]
  rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun t _ => by simp [hj])
    (by simp)]
  simp only [↓reduceIte, ← Finset.mul_sum, div_eq_inv_mul]

/-- `D̄ diag{1ᵢ1ᵢ'σ_u² + Iᵢσ_ε²} D̄' = diag(σ_u² + σ_ε²/Tᵢ)`. -/
theorem btw_Dbar_cov [∀ i, Nonempty (τ i)] (σu2 σε2 : ℝ) :
    btwDbar N τ * blockDiagonal' (fun i => σu2 • onesMat (τ i) + σε2 • (1 : Matrix (τ i) _ ℝ)) *
      (btwDbar N τ)ᵀ =
      diagonal fun i => σu2 + σε2 / Fintype.card (τ i) := by
  have hrow : ∀ (i : N) (c : Σ i, τ i), (btwDbar N τ * blockDiagonal'
      (fun i => σu2 • onesMat (τ i) + σε2 • (1 : Matrix (τ i) _ ℝ)) :
        Matrix N (Σ i, τ i) ℝ) i c =
      if c.1 = i then (Fintype.card (τ i) : ℝ)⁻¹ * (σu2 * Fintype.card (τ i) + σε2) else 0 := by
    intro i ⟨j, s⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    simp only [btwDbar, of_apply, ite_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun j' _ hj => Finset.sum_eq_zero fun t _ => by simp [hj])
      (by simp)]
    simp only [↓reduceIte, ← Finset.mul_sum]
    by_cases h : j = i
    · subst h
      simp only [blockDiagonal'_apply_eq, Matrix.add_apply, Matrix.smul_apply, onesMat,
        of_apply, smul_eq_mul, mul_one, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Matrix.one_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    · rw [Finset.sum_eq_zero fun t _ => blockDiagonal'_apply_ne _ t s (Ne.symm h)]
      simp [h]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp only [hrow]
  simp only [transpose_apply, btwDbar, of_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun j' _ hj => Finset.sum_eq_zero fun t _ => by simp [hj])
    (by simp)]
  have hc : (Fintype.card (τ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, diagonal_apply_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · simp [h]

omit [Fintype N] in
/-- Hansen, §17.14, p. 618: under Assumption 17.1 (`var e = diag{1ᵢ1ᵢ'σ_u² + Iᵢσ_ε²}`, as
`rnd_cov` derives from uncorrelated `u`, `ε`), the individual-mean errors `ēᵢ = uᵢ + ε̄ᵢ` are
uncorrelated with variances `σᵢ² = σ_u² + σ_ε²/Tᵢ`. -/
theorem btw_var_ebar [Finite N] [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => e ω c) 2 P) {σu2 σε2 : ℝ}
    (hV : varMat P e = blockDiagonal' fun i => σu2 • onesMat (τ i) + σε2 • 1) :
    varMat P (fun ω => btwYbar (fun i t => e ω ⟨i, t⟩)) =
      diagonal fun i => σu2 + σε2 / Fintype.card (τ i) := by
  have := Fintype.ofFinite N
  have h := moments_varMat_affine hL 0 (btwDbar N τ)
  simp only [zero_add, btw_Dbar_mulVec] at h
  rw [h, hV, btw_Dbar_cov]

omit [Fintype N] [DecidableEq N] [∀ i, DecidableEq (τ i)] in
/-- The individual-mean errors have finite second moments and mean zero. -/
theorem btw_ebar_moments [Finite N] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => e ω c) 2 P)
    (h0 : ∀ c, ∫ ω, e ω c ∂P = 0) :
    (∀ i, MemLp (fun ω => btwYbar (fun i t => e ω ⟨i, t⟩) i) 2 P) ∧
      ∀ i, ∫ ω, btwYbar (fun i t => e ω ⟨i, t⟩) i ∂P = 0 := by
  classical
  have := Fintype.ofFinite N
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [← btw_Dbar_mulVec, Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun d _ => (hL d).const_mul _
  · have h := moments_meanVec_affine (fun d => (hL d).integrable one_le_two) 0 (btwDbar N τ)
    rw [show meanVec P e = 0 from funext h0, Matrix.mulVec_zero, add_zero] at h
    have := congrFun h i
    simpa [meanVec, btw_Dbar_mulVec] using this

/-- Hansen, §17.14, p. 618: under random effects the between estimator is unbiased and
`V_be = var(β̂_be|X) = (ΣX̄ᵢX̄ᵢ')⁻¹(ΣX̄ᵢX̄ᵢ'σᵢ²)(ΣX̄ᵢX̄ᵢ')⁻¹`, `σᵢ² = σ_u² + σ_ε²/Tᵢ`. -/
theorem btw_var [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ) (hX : ((btwXbar X)ᵀ * btwXbar X).det ≠ 0) (β : k → ℝ)
    {e : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => e ω c) 2 P)
    (h0 : ∀ c, ∫ ω, e ω c ∂P = 0) {σu2 σε2 : ℝ}
    (hV : varMat P e = blockDiagonal' fun i => σu2 • onesMat (τ i) + σε2 • 1) :
    meanVec P (fun ω => btwBE X (fun i t => X i t ⬝ᵥ β + e ω ⟨i, t⟩)) = β ∧
    varMat P (fun ω => btwBE X (fun i t => X i t ⬝ᵥ β + e ω ⟨i, t⟩)) =
      (∑ i, vecMulVec (btwXbar X i) (btwXbar X i))⁻¹ *
        (∑ i, (σu2 + σε2 / Fintype.card (τ i)) • vecMulVec (btwXbar X i) (btwXbar X i)) *
        (∑ i, vecMulVec (btwXbar X i) (btwXbar X i))⁻¹ := by
  obtain ⟨hLb, h0b⟩ := btw_ebar_moments hL h0
  have hm : ∀ ω, btwBE X (fun i t => X i t ⬝ᵥ β + e ω ⟨i, t⟩) =
      olsCoef (btwXbar X) (btwXbar X *ᵥ β + btwYbar (fun i t => e ω ⟨i, t⟩)) := fun ω => by
    rw [btwBE, eq_17_41]
  simp only [hm]
  refine ⟨prop_1_1_a _ hX β (fun i => (hLb i).integrable one_le_two) h0b, ?_⟩
  have hG : ((btwXbar X)ᵀ * btwXbar X)⁻¹ᵀ = ((btwXbar X)ᵀ * btwXbar X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [moments_ols_affine _ hX, moments_varMat_affine hLb, btw_var_ebar hL hV, transpose_mul,
    transpose_transpose, hG, ← btw_gram, ← btw_gram_one]
  simp only [Matrix.mul_assoc]

/-- Hansen, §17.14, p. 618: in a balanced panel (`Tᵢ = T`),
`V_be = (ΣX̄ᵢX̄ᵢ')⁻¹(σ_u² + σ_ε²/T)`. -/
theorem btw_var_balanced [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ} (hT : ∀ i, Fintype.card (τ i) = T) (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : ((btwXbar X)ᵀ * btwXbar X).det ≠ 0) (β : k → ℝ) {e : Ω → (Σ i, τ i) → ℝ}
    (hL : ∀ c, MemLp (fun ω => e ω c) 2 P) (h0 : ∀ c, ∫ ω, e ω c ∂P = 0) {σu2 σε2 : ℝ}
    (hV : varMat P e = blockDiagonal' fun i => σu2 • onesMat (τ i) + σε2 • 1) :
    varMat P (fun ω => btwBE X (fun i t => X i t ⬝ᵥ β + e ω ⟨i, t⟩)) =
      (σu2 + σε2 / T) • (∑ i, vecMulVec (btwXbar X i) (btwXbar X i))⁻¹ := by
  rw [(btw_var X hX β hL h0 hV).2]
  simp only [hT, ← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
  rw [← btw_gram_one, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hX), Matrix.one_mul]

/-- Hansen, §17.14, p. 618: the harmonic mean `T̄ = N/ΣᵢTᵢ⁻¹` of the `Tᵢ`. -/
noncomputable def btwTbar (N : Type*) [Fintype N] (τ : N → Type*) [∀ i, Fintype (τ i)] : ℝ :=
  Fintype.card N / ∑ i, (Fintype.card (τ i) : ℝ)⁻¹

omit [DecidableEq N] [∀ i, DecidableEq (τ i)] in
/-- Hansen, §17.14, p. 618: `σ_b² = N⁻¹Σᵢσᵢ² = σ_u² + σ_ε²/T̄`. -/
theorem btw_sigma_b [Nonempty N] (σu2 σε2 : ℝ) :
    (∑ i, (σu2 + σε2 / Fintype.card (τ i))) / Fintype.card N = σu2 + σε2 / btwTbar N τ := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [btwTbar, div_div_eq_mul_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hN]
  simp only [div_eq_mul_inv, ← Finset.mul_sum]

omit [DecidableEq N] [∀ i, DecidableEq (τ i)] in
/-- Hansen, p. 618: in a balanced panel the harmonic mean is `T̄ = T`. -/
theorem btw_Tbar_balanced [Nonempty N] {T : ℕ} (hT : ∀ i, Fintype.card (τ i) = T)
    (hT0 : T ≠ 0) : btwTbar N τ = T := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT0
  simp only [btwTbar, hT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Hansen, **(17.42)**, p. 618: `σ̂_b² = (N − k)⁻¹Σᵢêᵢ²`, `êᵢ = Ȳᵢ − X̄ᵢ'β̂_be`, Hayashi's `s²`
of the between regression. -/
noncomputable def btwS2b (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) : ℝ :=
  olsS2 (btwXbar X) (btwYbar y)

omit [DecidableEq N] [∀ i, DecidableEq (τ i)] in
/-- Hansen, **(17.42)**, p. 618: `σ̂_b² = Σᵢ(Ȳᵢ − X̄ᵢ'β̂_be)²/(N − k)`. -/
theorem eq_17_42 (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) :
    btwS2b X y = (∑ i, (btwYbar y i - btwXbar X i ⬝ᵥ btwBE X y) ^ 2) /
      ((Fintype.card N : ℝ) - Fintype.card k) := by
  simp only [btwS2b, olsS2, olsResid, dotProduct, Pi.sub_apply, sq, btwBE]
  rfl

/-- Hansen, **(17.43)**, p. 618: `σ̂_u² = σ̂_b² − σ̂_ε²/T̄`. -/
noncomputable def btwS2u (s2b s2ε Tbar : ℝ) : ℝ := s2b - s2ε / Tbar

/-- Hansen, **(17.44)**, p. 618: the constrained estimator `σ̂_u² = max[0, σ̂_b² − σ̂_ε²/T̄]`. -/
noncomputable def btwS2uPos (s2b s2ε Tbar : ℝ) : ℝ := max 0 (s2b - s2ε / Tbar)

/-- Hansen, **(17.44)**, p. 618: the constrained estimator is nonnegative, equals (17.43) when
(17.43) is nonnegative and `0` otherwise. -/
theorem eq_17_44 (s2b s2ε Tbar : ℝ) :
    0 ≤ btwS2uPos s2b s2ε Tbar ∧
      (0 ≤ btwS2u s2b s2ε Tbar → btwS2uPos s2b s2ε Tbar = btwS2u s2b s2ε Tbar) ∧
      (btwS2u s2b s2ε Tbar < 0 → btwS2uPos s2b s2ε Tbar = 0) :=
  ⟨le_max_left _ _, fun h => max_eq_right h, fun h => max_eq_left h.le⟩

/-- Hansen, §17.14, p. 618: in a balanced panel under random effects (`σ_ε² > 0`,
`σ_u² ≥ 0`) and `N > k`, `σ̂_b²` (17.42) is unbiased for `σ_b² = σ_u² + σ_ε²/T` (Hayashi's
Proposition 1.2 applied to the between regression). -/
theorem btw_s2b_unbiased [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ} (hT : ∀ i, Fintype.card (τ i) = T) (hT0 : T ≠ 0) (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : ((btwXbar X)ᵀ * btwXbar X).det ≠ 0) (hNk : Fintype.card k < Fintype.card N)
    (β : k → ℝ) {e : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => e ω c) 2 P)
    (h0 : ∀ c, ∫ ω, e ω c ∂P = 0) {σu2 σε2 : ℝ} (hu : 0 ≤ σu2) (hε : 0 < σε2)
    (hV : varMat P e = blockDiagonal' fun i => σu2 • onesMat (τ i) + σε2 • 1) :
    ∫ ω, btwS2b X (fun i t => X i t ⬝ᵥ β + e ω ⟨i, t⟩) ∂P = σu2 + σε2 / T := by
  obtain ⟨hLb, h0b⟩ := btw_ebar_moments hL h0
  have hpos : 0 < σu2 + σε2 / T :=
    add_pos_of_nonneg_of_pos hu (div_pos hε (Nat.cast_pos.2 (Nat.pos_of_ne_zero hT0)))
  have hEM : ErrorMoments N P (fun ω => btwYbar (fun i t => e ω ⟨i, t⟩)) (σu2 + σε2 / T) 1 :=
    { memLp := hLb
      mean_zero := h0b
      var_eq := by
        rw [btw_var_ebar hL hV]
        simp only [hT]
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      σ2_pos := hpos
      posDef := PosDef.one }
  have hm : ∀ ω, btwS2b X (fun i t => X i t ⬝ᵥ β + e ω ⟨i, t⟩) =
      olsS2 (btwXbar X) (btwXbar X *ᵥ β + btwYbar (fun i t => e ω ⟨i, t⟩)) := fun ω => by
    rw [btwS2b, eq_17_41]
  simp only [hm]
  exact prop_1_2 _ hX β hEM hNk

omit [Fintype k] [DecidableEq k] in
/-- Non-vacuity of `btw_var`, `btw_var_balanced`, `btw_s2b_unbiased`: for `σ_u² ≥ 0`,
`σ_ε² > 0` the Gaussian error `e ~ N(0, σ_ε²·diag{Ωᵢ})` (`rnd_instance`) has finite second
moments, mean zero and `var e = diag{1ᵢ1ᵢ'σ_u² + Iᵢσ_ε²}`. -/
theorem btw_instance {σu2 σε2 : ℝ} (hu : 0 ≤ σu2) (hε : 0 < σε2) :
    (∀ c, MemLp (fun x : EuclideanSpace ℝ (Σ i, τ i) => x c) 2
      (multivariateGaussian 0 (σε2 • blockDiagonal' fun i => rndOmega (τ i) (σu2 / σε2)))) ∧
    (∀ c, ∫ x : EuclideanSpace ℝ (Σ i, τ i), x c ∂(multivariateGaussian 0
      (σε2 • blockDiagonal' fun i => rndOmega (τ i) (σu2 / σε2))) = 0) ∧
    varMat (multivariateGaussian 0 (σε2 • blockDiagonal' fun i => rndOmega (τ i) (σu2 / σε2)))
      (fun x : EuclideanSpace ℝ (Σ i, τ i) => fun c => x c) =
      blockDiagonal' fun i => σu2 • onesMat (τ i) + σε2 • 1 := by
  have h := rnd_instance (τ := τ) hε (div_nonneg hu hε.le)
  refine ⟨h.memLp, h.mean_zero, ?_⟩
  rw [h.var_eq, ← blockDiagonal'_smul]
  congr 1
  funext i
  rw [Pi.smul_apply, rndOmega, smul_add, smul_smul, mul_div_cancel₀ _ hε.ne', add_comm]

end Hansen.PanelData
