/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANLeastSquaresRegression.Moments

/-!
# Covariance matrix estimation and standard errors

Hansen, *Econometrics* (2022), §4.13, pp. 112–113 ((4.35)), §4.14, pp. 113–116 (HC0–HC3,
(4.36)–(4.41)) and §4.15, pp. 116–117 (Definition 4.2, (4.42)).

The setting is that of `Moments`: a fixed regressor matrix `X` of full column rank and a random
error vector with `E[e] = 0`, `var[e] = D`. The conditional expectation of a random matrix is the
matrix of entrywise expectations (`expMat`).

Proved:
* the classical estimator `V̂⁰ = (X'X)⁻¹s²` (4.35) is unbiased under homoskedasticity, and
  under heteroskedasticity its expectation is `(X'X)⁻¹tr(MD)/(n − k)`; the exact form of the
  misspecification ratio (p. 113) for `k = 1`, `σᵢ² = Xᵢ²`; the population kurtosis is at
  least one;
* the idealised estimator `V̂^ideal` is unbiased for `V_β̂`;
* HC0–HC3 ((4.36)–(4.39)), with HC2 and HC3 written through the standardized residuals and the
  prediction errors;
* **(4.40) corrected**: `V̂^HC0 ≤ V̂^HC2 ≤ V̂^HC3` in the positive semidefinite order, and the
  printed strict order is false (`eq_4_40_printed_false`: a perfect fit makes all three zero);
* HC0 is biased towards zero under homoskedasticity, strictly (`cov_hc0_bias`);
* (4.41): HC2 is unbiased under homoskedasticity (Exercise 4.11);
* HC3 is conservative for every diagonal `D` (`cov_hc3_conservative`);
* standard errors (Definition 4.2) and (4.42).
-/

namespace Hansen.LeastSquaresRegression

open Matrix MeasureTheory ProbabilityTheory Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
  Hansen.LeastSquaresAlgebra
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- The expectation of a random matrix, entry by entry. -/
noncomputable def expMat {r c : Type*} (P : Measure Ω) (V : Ω → Matrix r c ℝ) : Matrix r c ℝ :=
  Matrix.of fun a b => ∫ ω, V ω a b ∂P

/-- The sandwich `(X'X)⁻¹(Σᵢ wᵢXᵢXᵢ')(X'X)⁻¹` with observation weights `wᵢ`. -/
noncomputable def covSandwich (X : Matrix n k ℝ) (w : n → ℝ) : Matrix k k ℝ :=
  (Xᵀ * X)⁻¹ * (∑ i, w i • vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹

/-- Hansen, (4.35), p. 112: the classical covariance matrix estimator `V̂⁰ = (X'X)⁻¹s²`. -/
noncomputable def covHom (X : Matrix n k ℝ) (y : n → ℝ) : Matrix k k ℝ :=
  olsS2 X y • (Xᵀ * X)⁻¹

/-- Hansen, p. 113: the idealised estimator `V̂^ideal = (X'X)⁻¹(Σ XᵢXᵢ'eᵢ²)(X'X)⁻¹`, computed
from the (unobserved) errors. -/
noncomputable def covIdeal (X : Matrix n k ℝ) (e : n → ℝ) : Matrix k k ℝ :=
  covSandwich X fun i => e i ^ 2

/-- Hansen, (4.36), p. 114: `V̂^HC0 = (X'X)⁻¹(Σ XᵢXᵢ'êᵢ²)(X'X)⁻¹`. -/
noncomputable def covHC0 (X : Matrix n k ℝ) (y : n → ℝ) : Matrix k k ℝ :=
  covSandwich X fun i => olsResid X y i ^ 2

/-- Hansen, (4.37), p. 114: `V̂^HC1 = (n/(n − k))V̂^HC0`. -/
noncomputable def covHC1 (X : Matrix n k ℝ) (y : n → ℝ) : Matrix k k ℝ :=
  ((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - Fintype.card k)) • covHC0 X y

/-- Hansen, (4.38), p. 114: `V̂^HC2 = (X'X)⁻¹(Σ (1 − hᵢᵢ)⁻¹XᵢXᵢ'êᵢ²)(X'X)⁻¹`. -/
noncomputable def covHC2 (X : Matrix n k ℝ) (y : n → ℝ) : Matrix k k ℝ :=
  covSandwich X fun i => (1 - leverage X i)⁻¹ * olsResid X y i ^ 2

/-- Hansen, (4.39), p. 114: `V̂^HC3 = (X'X)⁻¹(Σ (1 − hᵢᵢ)⁻²XᵢXᵢ'êᵢ²)(X'X)⁻¹`. -/
noncomputable def covHC3 (X : Matrix n k ℝ) (y : n → ℝ) : Matrix k k ℝ :=
  covSandwich X fun i => ((1 - leverage X i) ^ 2)⁻¹ * olsResid X y i ^ 2

/-! ### The sandwich algebra -/

omit [DecidableEq n] in
/-- `(X'X)⁻¹` is symmetric. -/
theorem cov_gram_inv_transpose (X : Matrix n k ℝ) : (Xᵀ * X)⁻¹ᵀ = (Xᵀ * X)⁻¹ := by
  rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]

omit [DecidableEq n] [DecidableEq k] in
/-- `x'(Σᵢ cᵢvᵢvᵢ')x = Σᵢ cᵢ(vᵢ'x)²`. -/
theorem cov_meat_quad (v : n → k → ℝ) (c : n → ℝ) (x : k → ℝ) :
    x ⬝ᵥ ((∑ i, c i • vecMulVec (v i) (v i)) *ᵥ x) = ∑ i, c i * (v i ⬝ᵥ x) ^ 2 := by
  simp only [sum_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm x (v i)]
  ring

omit [DecidableEq n] [DecidableEq k] [Fintype k] in
/-- `Σᵢ cᵢvᵢvᵢ' ≥ 0` for nonnegative weights. -/
theorem cov_meat_posSemidef [Finite k] (v : n → k → ℝ) {c : n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (∑ i, c i • vecMulVec (v i) (v i)).PosSemidef := by
  refine posSemidef_sum _ fun i _ => ?_
  have h := posSemidef_vecMulVec_self_star (v i)
  simp only [star_trivial] at h
  exact h.smul (hc i)

omit [DecidableEq n] in
/-- Monotonicity of the sandwich in the weights: if `wᵢ ≤ w'ᵢ` then the sandwich with `w'`
exceeds the sandwich with `w` in the positive semidefinite order. -/
theorem cov_sandwich_mono (X : Matrix n k ℝ) {w w' : n → ℝ} (h : ∀ i, w i ≤ w' i) :
    (covSandwich X w' - covSandwich X w).PosSemidef := by
  have e : covSandwich X w' - covSandwich X w =
      (Xᵀ * X)⁻¹ * (∑ i, (w' i - w i) • vecMulVec (X i) (X i)) * ((Xᵀ * X)⁻¹)ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, cov_gram_inv_transpose, covSandwich, covSandwich,
      ← Matrix.sub_mul, ← Matrix.mul_sub, ← Finset.sum_sub_distrib]
    simp only [sub_smul]
  rw [e]
  exact (cov_meat_posSemidef X fun i => sub_nonneg.mpr (h i)).mul_mul_conjTranspose_same _

omit [DecidableEq n] in
/-- Entries of the sandwich are linear in the weights. -/
theorem cov_sandwich_apply (X : Matrix n k ℝ) (w : n → ℝ) (a b : k) :
    covSandwich X w a b =
      ∑ i, w i * ((Xᵀ * X)⁻¹ * vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) a b := by
  simp only [covSandwich, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

omit [DecidableEq n] [IsProbabilityMeasure P] in
/-- The expectation of a sandwich with integrable random weights is the sandwich of the expected
weights. -/
theorem cov_expMat_sandwich (X : Matrix n k ℝ) {w : Ω → n → ℝ}
    (hw : ∀ i, Integrable (fun ω => w ω i) P) :
    expMat P (fun ω => covSandwich X (w ω)) = covSandwich X (fun i => ∫ ω, w ω i ∂P) := by
  ext a b
  simp only [expMat, of_apply, cov_sandwich_apply]
  rw [integral_finsetSum _ fun i _ => (hw i).mul_const _]
  exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _

/-- The sandwich with the variances `σᵢ²` is `V_β̂` of Theorem 4.2:
`(X'X)⁻¹(Σ σᵢ²XᵢXᵢ')(X'X)⁻¹ = (X'X)⁻¹X'DX(X'X)⁻¹`. -/
theorem cov_sandwich_diag (X : Matrix n k ℝ) (s : n → ℝ) :
    covSandwich X s = (Xᵀ * X)⁻¹ * (Xᵀ * diagonal s * X) * (Xᵀ * X)⁻¹ := by
  rw [covSandwich, mom_XDX_sum]

/-! ### The classical estimator (§4.13) -/

/-- Hansen, p. 112: under homoskedasticity `V̂⁰ = (X'X)⁻¹s²` (4.35) is conditionally unbiased,
`E[V̂⁰ | X] = (X'X)⁻¹E[s² | X] = (X'X)⁻¹σ² = V⁰_β̂`. -/
theorem eq_4_35 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) (hnk : Fintype.card k < Fintype.card n) :
    expMat P (fun ω => covHom X (X *ᵥ β + e ω)) = σ2 • (Xᵀ * X)⁻¹ := by
  ext a b
  simp only [expMat, covHom, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_mul_const, prop_1_2 X hX β he hnk]

/-- Hansen, p. 113: under heteroskedasticity the classical estimator has
`E[V̂⁰ | X] = (X'X)⁻¹tr(MD)/(n − k)`, which in general differs from
`V_β̂ = (X'X)⁻¹X'DX(X'X)⁻¹`. -/
theorem cov_hom_mean (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ}
    (hD : varMat P e = D) :
    expMat P (fun ω => covHom X (X *ᵥ β + e ω)) =
      ((annMat X * D).trace / ((Fintype.card n : ℝ) - Fintype.card k)) • (Xᵀ * X)⁻¹ := by
  ext a b
  simp only [expMat, covHom, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_mul_const]
  congr 1
  have h : ∀ ω, olsS2 X (X *ᵥ β + e ω) = e ω ⬝ᵥ (annMat X *ᵥ e ω) /
      ((Fintype.card n : ℝ) - Fintype.card k) := fun ω => by
    rw [olsS2, ← (eq_1_2_12 X hX β (e ω)).2]
  simp_rw [h]
  rw [integral_div, mom_quadForm hL h0 hD]

omit [DecidableEq n] in
/-- Hansen, p. 113, the misspecification ratio, exact part: with one regressor (`k = 1`) and
`σᵢ² = Xᵢ²`, `V_β̂ = Σ Xᵢ⁴/(Σ Xᵢ²)²`, so `V_β̂/(σ²(Σ Xᵢ²)⁻¹) = Σ Xᵢ⁴/(σ² Σ Xᵢ²)`. (The
approximation of this ratio by the kurtosis `κ = E[X⁴]/(E[X²])²` is asymptotic and not
formalised here.) -/
theorem cov_ratio_k1 (x : n → ℝ) (hx : 0 < ∑ i, x i ^ 2) {σ2 : ℝ} (hσ : σ2 ≠ 0) :
    covSandwich (Matrix.of fun i (_ : Fin 1) => x i) (fun i => x i ^ 2) 0 0 =
        (∑ i, x i ^ 4) / (∑ i, x i ^ 2) ^ 2 ∧
      covSandwich (Matrix.of fun i (_ : Fin 1) => x i) (fun i => x i ^ 2) 0 0 /
        (σ2 * (∑ i, x i ^ 2)⁻¹) = (∑ i, x i ^ 4) / (σ2 * ∑ i, x i ^ 2) := by
  classical
  set X : Matrix n (Fin 1) ℝ := Matrix.of fun i _ => x i with hXd
  have hG : Xᵀ * X = Matrix.of fun _ _ => ∑ i, x i ^ 2 := by
    ext a b
    simp [hXd, mul_apply, sq]
  have hGi : (Xᵀ * X)⁻¹ = Matrix.of fun _ _ => (∑ i, x i ^ 2)⁻¹ := by
    rw [hG]
    apply inv_eq_left_inv
    ext a b
    fin_cases a; fin_cases b
    simp [mul_apply, hx.ne']
  have h1 : covSandwich X (fun i => x i ^ 2) 0 0 = (∑ i, x i ^ 4) / (∑ i, x i ^ 2) ^ 2 := by
    rw [cov_sandwich_apply, hGi]
    simp only [mul_apply, vecMulVec_apply, of_apply, hXd, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  field_simp

/-- Hansen, p. 113: the kurtosis `κ = E[X⁴]/(E[X²])²` is at least one (when `E[X²] > 0`), since
`E[X⁴] − (E[X²])² = var[X²] ≥ 0`. -/
theorem cov_kurtosis_ge_one {x : Ω → ℝ} (hx : MemLp x 4 P) (h2 : 0 < ∫ ω, x ω ^ 2 ∂P) :
    1 ≤ (∫ ω, x ω ^ 4 ∂P) / (∫ ω, x ω ^ 2 ∂P) ^ 2 := by
  have hx2 : MemLp (fun ω => x ω ^ 2) 2 P := by
    have h := hx.norm_rpow_div 2
    have h42 : (4 : ℝ≥0∞) / 2 = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
    rw [h42] at h
    refine h.congr_norm (hx.aestronglyMeasurable.pow 2) (ae_of_all _ fun ω => ?_)
    simp [Real.norm_eq_abs, sq_abs]
  have hv := variance_nonneg (fun ω => x ω ^ 2) P
  rw [variance_eq_sub hx2] at hv
  have e4 : ∀ ω, (x ω ^ 2) ^ 2 = x ω ^ 4 := fun ω => by ring
  simp only [Pi.pow_apply, e4] at hv
  rw [le_div_iff₀ (by positivity), one_mul]
  linarith

omit [DecidableEq n] in
/-- A sandwich with constant weights: `(X'X)⁻¹(Σ c XᵢXᵢ')(X'X)⁻¹ = c(X'X)⁻¹`. -/
theorem cov_sandwich_const (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (c : ℝ) :
    covSandwich X (fun _ => c) = c • (Xᵀ * X)⁻¹ := by
  rw [covSandwich, ← Finset.smul_sum, ← (eq_1_2_6 X 0).1, Matrix.mul_smul, Matrix.smul_mul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), Matrix.one_mul]

/-! ### The idealised and HC estimators (§4.14) -/

/-- Hansen, p. 113: with `D = diag(σᵢ²)`, `D̃ = diag(eᵢ²)` is unbiased for `D` and
`V̂^ideal = (X'X)⁻¹X'D̃X(X'X)⁻¹` is unbiased for `V_β̂ = (X'X)⁻¹X'DX(X'X)⁻¹`. -/
theorem cov_ideal_unbiased (X : Matrix n k ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {s : n → ℝ}
    (hD : varMat P e = diagonal s) :
    expMat P (fun ω => covIdeal X (e ω)) = (Xᵀ * X)⁻¹ * (Xᵀ * diagonal s * X) * (Xᵀ * X)⁻¹ := by
  have hint : ∀ i, Integrable (fun ω => e ω i ^ 2) P := fun i =>
    ((hL i).integrable_mul (hL i)).congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
  have hE : ∀ i, ∫ ω, e ω i ^ 2 ∂P = s i := fun i => by
    rw [← diagonal_apply_eq s i, ← mom_second hL h0 hD i i]
    simp [sq]
  rw [show (fun ω => covIdeal X (e ω)) = fun ω => covSandwich X (fun i => e ω i ^ 2) from rfl,
    cov_expMat_sandwich X hint]
  simp_rw [hE]
  exact cov_sandwich_diag X s

/-- Hansen, (4.38)–(4.39), p. 114, second forms: with every `hᵢᵢ < 1`,
`V̂^HC2 = (X'X)⁻¹(Σ XᵢXᵢ'ēᵢ²)(X'X)⁻¹` (standardized residuals) and
`V̂^HC3 = (X'X)⁻¹(Σ XᵢXᵢ'ẽᵢ²)(X'X)⁻¹` (prediction errors). -/
theorem eq_4_38_4_39 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hlt : ∀ i, leverage X i < 1) :
    covHC2 X y = covSandwich X (fun i => stdResid X y i ^ 2) ∧
      covHC3 X y = covSandwich X (fun i => looResid X y i ^ 2) := by
  constructor
  · rw [covHC2]
    congr 1
    funext i
    rw [stdResid, mul_pow, inv_pow, Real.sq_sqrt (sub_pos.mpr (hlt i)).le]
  · rw [covHC3]
    congr 1
    funext i
    rw [(theorem_3_7 X hX y i (hlt i)).2, mul_pow, inv_pow]

omit [DecidableEq n] in
/-- Hansen, (4.40), p. 114 (Exercise 4.10), **corrected**: with every `hᵢᵢ < 1`,
`V̂^HC0 ≤ V̂^HC2 ≤ V̂^HC3` in the positive semidefinite order, because
`1 ≤ (1 − hᵢᵢ)⁻¹ ≤ (1 − hᵢᵢ)⁻²`. The printed strict order is false
(`eq_4_40_printed_false`). -/
theorem eq_4_40 (X : Matrix n k ℝ) (y : n → ℝ) (hlt : ∀ i, leverage X i < 1)
    (hge : ∀ i, 0 ≤ leverage X i) :
    (covHC2 X y - covHC0 X y).PosSemidef ∧ (covHC3 X y - covHC2 X y).PosSemidef := by
  classical
  have hq : ∀ i, 0 < 1 - leverage X i := fun i => sub_pos.mpr (hlt i)
  have hq1 : ∀ i, 1 - leverage X i ≤ 1 := fun i => by linarith [hge i]
  have h1 : ∀ i, 1 ≤ (1 - leverage X i)⁻¹ := fun i => one_le_inv₀ (hq i) |>.mpr (hq1 i)
  constructor
  · refine cov_sandwich_mono X fun i => ?_
    have := mul_le_mul_of_nonneg_right (h1 i) (sq_nonneg (olsResid X y i))
    simpa using this
  · refine cov_sandwich_mono X fun i => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [sq, mul_inv]
    have := mul_le_mul_of_nonneg_left (h1 i) (inv_nonneg.mpr (hq i).le)
    simpa using this

/-- Hansen, (4.40), p. 114, **printed strict order false**: "`V̂^HC0 < V̂^HC2 < V̂^HC3`" with
`A < B` meaning `B − A` positive definite. For the intercept-only regression on two observations
(`hᵢᵢ = 1/2 < 1`) and `Y = 0`, every residual is zero, so `V̂^HC0 = V̂^HC2 = V̂^HC3 = 0` and the
differences are not positive definite. -/
theorem eq_4_40_printed_false :
    (∀ i, leverage (oneCol (Fin 2)) i = 1 / 2) ∧
      ¬ (covHC2 (oneCol (Fin 2)) 0 - covHC0 (oneCol (Fin 2)) 0).PosDef ∧
      ¬ (covHC3 (oneCol (Fin 2)) 0 - covHC2 (oneCol (Fin 2)) 0).PosDef := by
  have hres : olsResid (oneCol (Fin 2)) 0 = 0 := by
    simp [olsResid, olsCoef]
  have hz : ∀ w : Fin 2 → ℝ, (∀ i, w i = 0) → covSandwich (oneCol (Fin 2)) w = 0 := by
    intro w hw
    simp [covSandwich, hw]
  have h0 : covHC0 (oneCol (Fin 2)) 0 = 0 := hz _ fun i => by simp [hres]
  have h2 : covHC2 (oneCol (Fin 2)) 0 = 0 := hz _ fun i => by simp [hres]
  have h3 : covHC3 (oneCol (Fin 2)) 0 = 0 := hz _ fun i => by simp [hres]
  have hx1 : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun h => by simpa using congrFun h 0
  have hnot : ¬ (0 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := fun h => by
    have := h.dotProduct_mulVec_pos hx1
    simp at this
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [eq_1_2_20, (res_projMat_oneCol (0 : Fin 2 → ℝ)).2]
    simp
  · rw [h2, h0, sub_zero]
    exact hnot
  · rw [h3, h2, sub_zero]
    exact hnot

/-- Hansen, p. 115: under homoskedasticity,
`E[V̂^HC0 | X] = (X'X)⁻¹σ² − (X'X)⁻¹(Σ XᵢXᵢ'hᵢᵢ)(X'X)⁻¹σ²`, and HC0 is biased towards zero:
`V_β̂ − E[V̂^HC0 | X]` is positive definite (strictly, as printed). -/
theorem cov_hc0_bias (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    expMat P (fun ω => covHC0 X (X *ᵥ β + e ω)) =
        σ2 • (Xᵀ * X)⁻¹ - σ2 • ((Xᵀ * X)⁻¹ *
          (∑ i, leverage X i • vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹) ∧
      (σ2 • (Xᵀ * X)⁻¹ - expMat P (fun ω => covHC0 X (X *ᵥ β + e ω))).PosDef := by
  have hint : ∀ i, Integrable (fun ω => olsResid X (X *ᵥ β + e ω) i ^ 2) P := fun i => by
    have e1 : ∀ ω, olsResid X (X *ᵥ β + e ω) i = annMat X i ⬝ᵥ e ω := fun ω => by
      rw [alg_resid_eq_ann_err X hX]
      rfl
    have hm : MemLp (fun ω => annMat X i ⬝ᵥ e ω) 2 P := by
      simp only [dotProduct]
      exact memLp_finsetSum _ fun j _ => (he.memLp j).const_mul _
    simp_rw [e1]
    exact (hm.integrable_mul hm).congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
  have hE : expMat P (fun ω => covHC0 X (X *ᵥ β + e ω)) =
      σ2 • (Xᵀ * X)⁻¹ - σ2 • ((Xᵀ * X)⁻¹ *
        (∑ i, leverage X i • vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹) := by
    rw [show (fun ω => covHC0 X (X *ᵥ β + e ω)) =
        fun ω => covSandwich X (fun i => olsResid X (X *ᵥ β + e ω) i ^ 2) from rfl,
      cov_expMat_sandwich X hint]
    simp_rw [(eq_4_26_4_27 X hX β he).2]
    ext a b
    rw [Matrix.sub_apply, ← cov_sandwich_const X hX σ2, Matrix.smul_apply,
      show (Xᵀ * X)⁻¹ * (∑ i, leverage X i • vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹ =
        covSandwich X (leverage X) from rfl, cov_sandwich_apply, cov_sandwich_apply,
      cov_sandwich_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hE, ?_⟩
  rw [hE, sub_sub_cancel]
  -- `Σ hᵢᵢXᵢXᵢ'` is positive definite
  have hGpd : (Xᵀ * X).PosDef := (alg_gram_posDef_iff X).mpr hX
  have hGi := hGpd.inv
  have hlev : ∀ i, X i ≠ 0 → 0 < leverage X i := fun i hi => by
    have := hGi.dotProduct_mulVec_pos hi
    simpa [leverage] using this
  have hmeat : (∑ i, leverage X i • vecMulVec (X i) (X i)).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · exact (cov_meat_posSemidef X fun i => ((eq_1_2_21 X hX).1 i).1).isHermitian
    · rw [star_trivial, cov_meat_quad X (leverage X) x]
      have hXx : X *ᵥ x ≠ 0 := fun h => hx (alg_mulVec_eq_zero X hX h)
      obtain ⟨i, hi⟩ : ∃ i, (X *ᵥ x) i ≠ 0 := by
        by_contra h
        push Not at h
        exact hXx (funext h)
      have hXi : X i ≠ 0 := fun h => hi (by simp [mulVec, h])
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i =>
        leverage X i * (X i ⬝ᵥ x) ^ 2) (fun j _ => mul_nonneg ((eq_1_2_21 X hX).1 j).1
          (sq_nonneg _)) (Finset.mem_univ i))
      have hsq : 0 < (X i ⬝ᵥ x) ^ 2 := by
        have : X i ⬝ᵥ x ≠ 0 := by simpa [mulVec] using hi
        positivity
      exact mul_pos (hlev i hXi) hsq
  have hinj : Function.Injective (Xᵀ * X)⁻¹.mulVec :=
    (mulVec_injective_iff_isUnit).mpr ((isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hGi.det_pos.ne'))
  have h := (hmeat.conjTranspose_mul_mul_same hinj).smul he.σ2_pos
  rwa [conjTranspose_eq_transpose_of_trivial, cov_gram_inv_transpose] at h

/-- Hansen, (4.41), p. 115 (Exercise 4.11): under homoskedasticity (and every `hᵢᵢ < 1`) HC2 is
conditionally unbiased, `E[V̂^HC2 | X] = (X'X)⁻¹σ²`. -/
theorem eq_4_41 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    expMat P (fun ω => covHC2 X (X *ᵥ β + e ω)) = σ2 • (Xᵀ * X)⁻¹ := by
  have hint : ∀ i, Integrable (fun ω => (1 - leverage X i)⁻¹ *
      olsResid X (X *ᵥ β + e ω) i ^ 2) P := fun i => by
    have e1 : ∀ ω, olsResid X (X *ᵥ β + e ω) i = annMat X i ⬝ᵥ e ω := fun ω => by
      rw [alg_resid_eq_ann_err X hX]
      rfl
    have hm : MemLp (fun ω => annMat X i ⬝ᵥ e ω) 2 P := by
      simp only [dotProduct]
      exact memLp_finsetSum _ fun j _ => (he.memLp j).const_mul _
    simp_rw [e1]
    exact ((hm.integrable_mul hm).const_mul (1 - leverage X i)⁻¹).congr
      (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
  rw [show (fun ω => covHC2 X (X *ᵥ β + e ω)) = fun ω => covSandwich X
      (fun i => (1 - leverage X i)⁻¹ * olsResid X (X *ᵥ β + e ω) i ^ 2) from rfl,
    cov_expMat_sandwich X hint, ← cov_sandwich_const X hX σ2]
  congr 1
  funext i
  rw [integral_const_mul, (eq_4_26_4_27 X hX β he).2 i]
  field_simp [sub_ne_zero.mpr (hlt i).ne']

/-- Hansen, p. 115: HC3 is conservative for every diagonal `D = diag(σᵢ²)` (heteroskedasticity
of any form): `E[ẽᵢ² | X] = σᵢ² + Xᵢ'V_{β̂(−i)}Xᵢ ≥ σᵢ²`, hence `E[V̂^HC3 | X] ≥ V_β̂`. -/
theorem cov_hc3_conservative (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {s : n → ℝ} (hD : varMat P e = diagonal s) :
    (expMat P (fun ω => covHC3 X (X *ᵥ β + e ω)) -
      (Xᵀ * X)⁻¹ * (Xᵀ * diagonal s * X) * (Xᵀ * X)⁻¹).PosSemidef := by
  have e1 : ∀ ω, covHC3 X (X *ᵥ β + e ω) =
      covSandwich X (fun i => looResid X (X *ᵥ β + e ω) i ^ 2) := fun ω =>
    (eq_4_38_4_39 X hX _ hlt).2
  have hint : ∀ i, Integrable (fun ω => looResid X (X *ᵥ β + e ω) i ^ 2) P := fun i => by
    have e2 : ∀ ω, looResid X (X *ᵥ β + e ω) i =
        (1 - leverage X i)⁻¹ * (annMat X i ⬝ᵥ e ω) := fun ω => by
      rw [(theorem_3_7 X hX _ i (hlt i)).2, alg_resid_eq_ann_err X hX]
      rfl
    have hm : MemLp (fun ω => (1 - leverage X i)⁻¹ * (annMat X i ⬝ᵥ e ω)) 2 P := by
      simp only [dotProduct]
      exact (memLp_finsetSum _ fun j _ => (hL j).const_mul _).const_mul _
    simp_rw [e2]
    exact (hm.integrable_mul hm).congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
  simp_rw [e1]
  rw [cov_expMat_sandwich X hint, ← cov_sandwich_diag X s]
  refine cov_sandwich_mono X fun i => ?_
  rw [mom_loo_msfe X hX β hL h0 hD i (hlt i)]
  have hZ : ∀ a, MemLp (fun ω => looCoef X (X *ᵥ β + e ω) i a) 2 P := fun a => by
    set Xs := X.submatrix (fun j : {j // j ≠ i} => j.1) id
    have hXsd : (Xsᵀ * Xs).det ≠ 0 := (lev_loo_rank_iff X hX i).mpr (hlt i)
    have hys : ∀ ω, (fun j : {j // j ≠ i} => (X *ᵥ β + e ω) j.1) =
        Xs *ᵥ β + fun j => e ω j.1 := fun ω => by
      funext j
      simp [Xs, mulVec, dotProduct]
    have hloo : ∀ ω, looCoef X (X *ᵥ β + e ω) i =
        β + ((Xsᵀ * Xs)⁻¹ * Xsᵀ) *ᵥ fun j => e ω j.1 := fun ω => by
      rw [looCoef, hys ω, eq_4_6 Xs hXsd β]
    simp_rw [hloo]
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact MemLp.add (memLp_const _) (memLp_finsetSum _ fun j _ => (hL j.1).const_mul _)
  have hpsd := (cr_varMat_posSemidef hZ).dotProduct_mulVec_nonneg (X i)
  simp only [star_trivial] at hpsd
  linarith

/-! ### Standard errors (§4.15) -/

/-- Hansen, **Definition 4.2** and p. 116: the standard error of `β̂ⱼ` computed from a
covariance matrix estimator `V̂`, `s(β̂ⱼ) = √[V̂]ⱼⱼ`. -/
noncomputable def stdErr (V : Matrix k k ℝ) (j : k) : ℝ := Real.sqrt (V j j)

omit [DecidableEq n] in
/-- Hansen, (4.42), p. 116: with the classical estimator (4.35), `s(β̂ⱼ) = s√[(X'X)⁻¹]ⱼⱼ`
(for `n > k`). -/
theorem eq_4_42 (X : Matrix n k ℝ) (y : n → ℝ) (hnk : Fintype.card k < Fintype.card n)
    (j : k) : stdErr (covHom X y) j = Real.sqrt (olsS2 X y) * Real.sqrt ((Xᵀ * X)⁻¹ j j) := by
  classical
  have hs : 0 ≤ olsS2 X y := by
    refine div_nonneg (alg_dot_self_nonneg _) ?_
    have : (Fintype.card k : ℝ) < Fintype.card n := by exact_mod_cast hnk
    linarith
  rw [stdErr, covHom, Matrix.smul_apply, smul_eq_mul, Real.sqrt_mul hs]

end Hansen.LeastSquaresRegression
