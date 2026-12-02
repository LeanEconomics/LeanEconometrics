/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNormalRegression.NormalDistribution
import HANNormalRegression.Likelihood
import HANLeastSquaresAlgebra.Leverage
import HANLeastSquaresRegression.CovarianceEstimation
import HANLeastSquaresRegression.Moments

/-!
# Exact distributions, confidence intervals and t tests

Hansen, *Econometrics* (2022), §§5.6–5.12, pp. 144–151: the exact sampling distributions of the
least-squares coefficient vector (Theorem 5.4, (5.7)), the residual vector (Theorem 5.6), the
variance estimator (Theorem 5.7) and the t-statistic (Theorem 5.8); the coverage of the
confidence intervals for a coefficient ((5.8)–(5.9), Theorem 5.9) and for the error variance
((5.11)–(5.12), Theorem 5.11); and the t test and its p-value (Theorem 5.12). Exercises 5.5–5.7
and 5.9 are in `Exercises`.

The normal regression model is stated, as in Hayashi's Chapter 1 project, conditionally on a
fixed `n × k` regressor matrix `X` with `X'X` nonsingular: `Y = Xβ + e`, `e ~ N(0, Iₙσ²)` (the
hypothesis `hε`); "`| X`" in Hansen's statements is this conditioning. The model is non-vacuous
(`nr_instance`). The exact laws are corollaries of Hayashi's Propositions 1.3 and the shared F3
layer; the coefficient-interval, variance-interval, t-test and exercise statements are new here.

Not formalised: Theorem 5.10 (`n − k ≥ 61` ⇒ the `±2` standard-error interval has coverage at least
`0.95`), which rests on a certified numerical bound `q_{0.975}(t₆₁) ≤ 2` (the true value is
`≈ 1.9996`) together with monotonicity of `t` quantiles in the degrees of freedom; and Theorem 5.5
(Kinal), deferred by proposal decision 6.
-/

namespace Hansen.NormalRegression

open Matrix MeasureTheory ProbabilityTheory WithLp Hayashi.FiniteSampleOLS
  Hansen.LeastSquaresAlgebra Hansen.LeastSquaresRegression Econometrics.MatrixAlgebra
  Econometrics.SamplingDistributions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- Non-vacuity of the normal regression model: with `n = 2`, `k = 1`, `X = (1, 1)'`, `σ = 1`
and `e` the identity on `(ℝ², N(0, I₂))`, the hypotheses of this module hold (`e ~ N(0, Iₙσ²)`,
`X'X = 2` nonsingular, `n > k`). -/
theorem nr_instance :
    HasLaw (fun x : EuclideanSpace ℝ (Fin 2) => x)
        (multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
        (multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      ((Matrix.of fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ))ᵀ *
        Matrix.of fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ)).det ≠ 0 ∧
      Fintype.card (Fin 1) < Fintype.card (Fin 2) := by
  refine ⟨HasLaw.id, ?_, by simp⟩
  rw [det_fin_one]
  simp [mul_apply]

/-! ### §5.6 The coefficient vector -/

/-- **Theorem 5.4** (Hansen, p. 145): in the normal regression model,
`β̂ | X ~ N(β, σ²(X'X)⁻¹)`. Corollary of Hayashi's `eq_1_4_2` (the law of `β̂ − β`). -/
theorem theorem_5_4 {σ : ℝ} {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) :
    HasLaw (fun ω => toLp 2 (olsCoef X (X *ᵥ β + ofLp (ε ω))))
      (multivariateGaussian (toLp 2 β) (σ ^ 2 • (Xᵀ * X)⁻¹)) P := by
  have hS : (σ ^ 2 • (Xᵀ * X)⁻¹).PosSemidef :=
    ((alg_gram_posDef_iff X).mpr hX).inv.posSemidef.smul (sq_nonneg σ)
  have h := (hasLaw_map (P := multivariateGaussian (0 : EuclideanSpace ℝ k) (σ ^ 2 • (Xᵀ * X)⁻¹))
    (measurable_add_const (toLp 2 β)).aemeasurable).comp (eq_1_4_2 hε X hX β)
  rw [gc_map_add_const 0 (toLp 2 β) hS, zero_add] at h
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp [Function.comp]

/-- Hansen, (5.7), p. 145: each coefficient is normal, `β̂ⱼ | X ~ N(βⱼ, σ²[(X'X)⁻¹]ⱼⱼ)`. -/
theorem eq_5_7 {σ : ℝ} {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (j : k) :
    HasLaw (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)) j)
      (gaussianReal (β j) (σ ^ 2 * (Xᵀ * X)⁻¹ j j).toNNReal) P := by
  have hS : (σ ^ 2 • (Xᵀ * X)⁻¹).PosSemidef :=
    ((alg_gram_posDef_iff X).mpr hX).inv.posSemidef.smul (sq_nonneg σ)
  have h := (measurePreserving_eval_multivariateGaussian hS (i := j)).comp_hasLaw
    (theorem_5_4 hε X hX β)
  convert h using 2
  simp

/-! ### §5.7 The residual vector -/

/-- **Theorem 5.6** (Hansen, p. 146): in the normal regression model, `ê | X ~ N(0, σ²M)` and `ê`
is independent of `β̂`. -/
theorem theorem_5_6 {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) :
    HasLaw (fun ω => toLp 2 (olsResid X (X *ᵥ β + ofLp (ε ω))))
        (multivariateGaussian 0 (σ ^ 2 • annMat X)) P ∧
      IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
        (fun ω => olsResid X (X *ᵥ β + ofLp (ε ω))) P := by
  refine ⟨?_, ?_⟩
  · have h := normal_linear hε (annMat X)
    rw [idem_annMat_transpose, idem_annMat_idempotent X hX] at h
    refine h.congr (ae_of_all _ fun ω => ?_)
    simp only
    rw [alg_resid_eq_ann_err X hX]
  · set A := (Xᵀ * X)⁻¹ * Xᵀ with hA
    have hAM : A * (annMat X)ᵀ = 0 := by
      rw [idem_annMat_transpose, hA, Matrix.mul_assoc, idem_transpose_mul_annMat X hX,
        Matrix.mul_zero]
    have hI := (gq_indepFun_mulVec (gq_standardise hσ hε) A (annMat X) hAM).comp
      (φ := fun u => β + σ • u) (ψ := fun v => σ • v) (by fun_prop) (by fun_prop)
    have e1 : (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω))) =
        (fun u => β + σ • u) ∘ fun ω => A *ᵥ ofLp (σ⁻¹ • ε ω) := by
      funext ω
      simp only [Function.comp, WithLp.ofLp_smul, mulVec_smul, smul_smul,
        mul_inv_cancel₀ hσ.ne', one_smul]
      rw [hA, ← mulVec_mulVec, ← eq_1_2_14 X hX]
      abel
    have e2 : (fun ω => olsResid X (X *ᵥ β + ofLp (ε ω))) =
        (fun v => σ • v) ∘ fun ω => annMat X *ᵥ ofLp (σ⁻¹ • ε ω) := by
      funext ω
      simp only [Function.comp, WithLp.ofLp_smul, mulVec_smul, smul_smul,
        mul_inv_cancel₀ hσ.ne', one_smul]
      rw [alg_resid_eq_ann_err X hX]
    rw [e1, e2]
    exact hI

/-! ### §5.8 The variance estimator -/

/-- **Theorem 5.7** (Hansen, p. 146): in the normal regression model with `n > k`,
`(n − k)s²/σ² ~ χ²_{n−k}` and `s²` is independent of `β̂`. -/
theorem theorem_5_7 {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) :
    HasLaw (fun ω => ((Fintype.card n : ℝ) - Fintype.card k) *
        olsS2 X (X *ᵥ β + ofLp (ε ω)) / σ ^ 2) (chiSq (Fintype.card n - Fintype.card k)) P ∧
      IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
        (fun ω => olsS2 X (X *ᵥ β + ofLp (ε ω))) P := by
  have hd : (Fintype.card n : ℝ) - Fintype.card k ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hnk.ne')
  refine ⟨?_, ?_⟩
  · refine (normal_q_chiSq hσ hε X hX hnk β).congr (ae_of_all _ fun ω => ?_)
    simp only [olsS2]
    field_simp
  · exact (theorem_5_6 hσ hε X hX β).2.comp measurable_id
      (by fun_prop : Measurable fun e : n → ℝ =>
        e ⬝ᵥ e / ((Fintype.card n : ℝ) - Fintype.card k))

/-! ### §5.9 The t-statistic -/

/-- Hansen, p. 147: the t-statistic `T(βⱼ) = (β̂ⱼ − βⱼ)/s(β̂ⱼ)` with the classical standard error
`s(β̂ⱼ)` of (4.42) (the square root of the `j`-th diagonal entry of `V̂⁰ = (X'X)⁻¹s²`). -/
noncomputable def tStat (X : Matrix n k ℝ) (y : n → ℝ) (j : k) (b : ℝ) : ℝ :=
  (olsCoef X y j - b) / stdErr (covHom X y) j

omit [DecidableEq n] in
/-- Hansen's t-statistic is Hayashi's `t`-ratio (1.4.5). -/
theorem dist_tStat_eq (X : Matrix n k ℝ) (y : n → ℝ) (j : k) (b : ℝ) :
    tStat X y j b = tRatio X y j b := by
  simp [tStat, tRatio, stdErr, covHom]

/-- **Theorem 5.8** (Hansen, p. 147): in the normal regression model with `n > k`,
`T = (β̂ⱼ − βⱼ)/s(β̂ⱼ) ~ t_{n−k}`. Corollary of Hayashi's Proposition 1.3 (`prop_1_3`). -/
theorem theorem_5_8 {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k) :
    HasLaw (fun ω => tStat X (X *ᵥ β + ofLp (ε ω)) j (β j))
      (studentT (Fintype.card n - Fintype.card k)) P := by
  simp_rw [dist_tStat_eq]
  exact prop_1_3 hσ hε X hX hnk β j (β j) rfl

/-- The classical standard error is positive almost surely in the normal regression model. -/
theorem dist_stdErr_pos_ae {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k) :
    ∀ᵐ ω ∂P, 0 < stdErr (covHom X (X *ᵥ β + ofLp (ε ω))) j := by
  filter_upwards [lik_resid_pos_ae hσ hε X hX hnk β] with ω hω
  have hd : (0 : ℝ) < (Fintype.card n : ℝ) - Fintype.card k :=
    sub_pos.mpr (by exact_mod_cast hnk)
  simp only [stdErr, covHom, Matrix.smul_apply, smul_eq_mul]
  exact Real.sqrt_pos.mpr (mul_pos (div_pos hω hd) ((alg_gram_posDef_iff X).mpr hX).inv.diag_pos)

/-! ### §5.10 Confidence intervals for regression coefficients -/

/-- For `T ~ t_m` and `c > 0`, `P(−c ≤ T ≤ c) = 2F(c) − 1`, `F` the `t_m` distribution function
(using `F(−c) = 1 − F(c)`, Exercise 5.8). -/
theorem dist_studentT_Icc {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : 0 < c) :
    (studentT m).real (Set.Icc (-c) c) = 2 * cdf (studentT m) c - 1 := by
  have := tf_studentT_isProbabilityMeasure hm
  have hneg := quantile_cdf_neg (studentT m) (tf_studentT_singleton hm) (tf_studentT_map_neg m) c
  have hle : -c ≤ c := by linarith
  rw [← measureReal_congr (Ioc_ae_eq_Icc' (tf_studentT_singleton hm (-c))), measureReal_def,
    ← measure_cdf (μ := studentT m), StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf _ hle)), hneg, measure_cdf]
  ring

/-- Hansen, (5.8)–(5.9), pp. 147–148: for every `c > 0`, the interval
`Ĉ = [β̂ⱼ − c·s(β̂ⱼ), β̂ⱼ + c·s(β̂ⱼ)]` equals `{βⱼ : |T(βⱼ)| ≤ c}` and has coverage
`P[βⱼ ∈ Ĉ] = P[|T| ≤ c] = F(c) − F(−c) = 2F(c) − 1`, `F` the `t_{n−k}` distribution function. -/
theorem eq_5_9 {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k)
    {c : ℝ} (hc : 0 < c) :
    P.real {ω | olsCoef X (X *ᵥ β + ofLp (ε ω)) j -
          c * stdErr (covHom X (X *ᵥ β + ofLp (ε ω))) j ≤ β j ∧
        β j ≤ olsCoef X (X *ᵥ β + ofLp (ε ω)) j +
          c * stdErr (covHom X (X *ᵥ β + ofLp (ε ω))) j} =
      2 * cdf (studentT (Fintype.card n - Fintype.card k)) c - 1 := by
  have hm : 0 < Fintype.card n - Fintype.card k := by omega
  have hT := theorem_5_8 hσ hε X hX hnk β j
  have hset : P.real {ω | olsCoef X (X *ᵥ β + ofLp (ε ω)) j -
          c * stdErr (covHom X (X *ᵥ β + ofLp (ε ω))) j ≤ β j ∧
        β j ≤ olsCoef X (X *ᵥ β + ofLp (ε ω)) j +
          c * stdErr (covHom X (X *ᵥ β + ofLp (ε ω))) j} =
      P.real {ω | tStat X (X *ᵥ β + ofLp (ε ω)) j (β j) ∈ Set.Icc (-c) c} := by
    apply measureReal_congr
    refine Filter.eventuallyEqSet_iff.mpr
      ((dist_stdErr_pos_ae hσ hε X hX hnk β j).mono fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, tStat]
    rw [le_div_iff₀ hω, div_le_iff₀ hω]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset, hT.measureReal_eq (p := fun x => x ∈ Set.Icc (-c) c) measurableSet_Icc,
    Set.ofPred_mem_eq, dist_studentT_Icc hm hc]

/-- **Theorem 5.9** (Hansen, p. 148): in the normal regression model, the interval (5.8) with
`c = F⁻¹(1 − α/2)` (the `1 − α/2` quantile of `t_{n−k}`) has coverage probability exactly
`1 − α`. -/
theorem theorem_5_9 {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | olsCoef X (X *ᵥ β + ofLp (ε ω)) j -
          quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α / 2) *
            stdErr (covHom X (X *ᵥ β + ofLp (ε ω))) j ≤ β j ∧
        β j ≤ olsCoef X (X *ᵥ β + ofLp (ε ω)) j +
          quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α / 2) *
            stdErr (covHom X (X *ᵥ β + ofLp (ε ω))) j} = 1 - α := by
  have hm : 0 < Fintype.card n - Fintype.card k := by omega
  have hc := (cv_studentT_critical hm (HasLaw.id (μ := studentT _)) hα0 hα1).1
  rw [eq_5_9 hσ hε X hX hnk β j hc,
    (cv_studentT_quantile hm (by linarith) (by linarith)).1]
  ring

/-! ### §5.11 Confidence interval for the error variance -/

/-- The `χ²_m` quantiles at levels in `(0, 1)` are positive. -/
theorem dist_chiSq_quantile_pos {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    0 < quantile (cdf (chiSq m)) τ := by
  have := chisq_isProbabilityMeasure hm
  have hc := (cv_chiSq_quantile hm hτ0 hτ1).1
  by_contra hle
  push Not at hle
  rw [cv_cdf_nonpos _ (chisq_ae_pos m) hle] at hc
  linarith

/-- **Theorem 5.11** (Hansen, p. 149), with (5.11)–(5.12): let `c₁ = F⁻¹(α/2)` and
`c₂ = F⁻¹(1 − α/2)` be quantiles of `χ²_{n−k}`. In the normal regression model with `n > k`, the
interval `Ĉ = [(n − k)s²/c₂, (n − k)s²/c₁]` has coverage probability `P[σ² ∈ Ĉ] = 1 − α`. -/
theorem theorem_5_11 {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | ((Fintype.card n : ℝ) - Fintype.card k) * olsS2 X (X *ᵥ β + ofLp (ε ω)) /
          quantile (cdf (chiSq (Fintype.card n - Fintype.card k))) (1 - α / 2) ≤ σ ^ 2 ∧
        σ ^ 2 ≤ ((Fintype.card n : ℝ) - Fintype.card k) * olsS2 X (X *ᵥ β + ofLp (ε ω)) /
          quantile (cdf (chiSq (Fintype.card n - Fintype.card k))) (α / 2)} = 1 - α := by
  set m := Fintype.card n - Fintype.card k with hmdef
  have hm : 0 < m := by omega
  have := chisq_isProbabilityMeasure hm
  set c₁ := quantile (cdf (chiSq m)) (α / 2)
  set c₂ := quantile (cdf (chiSq m)) (1 - α / 2)
  have hc₁ : 0 < c₁ := dist_chiSq_quantile_pos hm (by linarith) (by linarith)
  have hc₂ : 0 < c₂ := dist_chiSq_quantile_pos hm (by linarith) (by linarith)
  have hF₁ := (cv_chiSq_quantile hm (by linarith : 0 < α / 2) (by linarith)).1
  have hF₂ := (cv_chiSq_quantile hm (by linarith : 0 < 1 - α / 2) (by linarith)).1
  have h12 : c₁ ≤ c₂ := by
    by_contra h
    push Not at h
    have := monotone_cdf (chiSq m) h.le
    rw [hF₁, hF₂] at this
    linarith
  have hQ := (theorem_5_7 hσ hε X hX hnk β).1
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hset : P.real {ω | ((Fintype.card n : ℝ) - Fintype.card k) *
          olsS2 X (X *ᵥ β + ofLp (ε ω)) / c₂ ≤ σ ^ 2 ∧
        σ ^ 2 ≤ ((Fintype.card n : ℝ) - Fintype.card k) * olsS2 X (X *ᵥ β + ofLp (ε ω)) / c₁} =
      P.real {ω | ((Fintype.card n : ℝ) - Fintype.card k) * olsS2 X (X *ᵥ β + ofLp (ε ω)) /
        σ ^ 2 ∈ Set.Icc c₁ c₂} := by
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    rw [div_le_iff₀ hc₂, le_div_iff₀ hc₁, le_div_iff₀ hσ2, div_le_iff₀ hσ2]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset, hQ.measureReal_eq (p := fun x => x ∈ Set.Icc c₁ c₂) measurableSet_Icc,
    Set.ofPred_mem_eq, ← measureReal_congr (Ioc_ae_eq_Icc' (chisq_singleton m c₁)), measureReal_def,
    ← measure_cdf (μ := chiSq m), StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf _ h12))]
  change cdf (chiSq m) c₂ - cdf (chiSq m) c₁ = 1 - α
  rw [hF₁, hF₂]
  ring

/-! ### §5.12 The t test -/

/-- **Theorem 5.12** (Hansen, p. 151): in the normal regression model, if `H₀ : βⱼ = β₀` is true
then `T = (β̂ⱼ − β₀)/s(β̂ⱼ) ~ t_{n−k}`, and if `c` is set so that `P[|t_{n−k}| ≥ c] = α` then the
test "reject `H₀` if `|T| > c`" has significance level `α`. -/
theorem theorem_5_12 {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k)
    (β₀ : ℝ) (hH0 : β j = β₀) {c α : ℝ}
    (hc : (studentT (Fintype.card n - Fintype.card k)).real {x | c ≤ |x|} = α) :
    HasLaw (fun ω => tStat X (X *ᵥ β + ofLp (ε ω)) j β₀)
        (studentT (Fintype.card n - Fintype.card k)) P ∧
      P.real {ω | c < |tStat X (X *ᵥ β + ofLp (ε ω)) j β₀|} = α := by
  have hm : 0 < Fintype.card n - Fintype.card k := by omega
  have hT : HasLaw (fun ω => tStat X (X *ᵥ β + ofLp (ε ω)) j β₀)
      (studentT (Fintype.card n - Fintype.card k)) P := by
    rw [← hH0]; exact theorem_5_8 hσ hε X hX hnk β j
  refine ⟨hT, ?_⟩
  rw [hT.measureReal_eq (p := fun x => c < |x|) (measurableSet_lt measurable_const
    continuous_abs.measurable), ← hc]
  apply measureReal_congr
  have hnull : studentT (Fintype.card n - Fintype.card k) {x | |x| = c} = 0 := by
    refine measure_mono_null (t := {c} ∪ {-c}) (fun x hx => ?_)
      (measure_union_null (tf_studentT_singleton hm c) (tf_studentT_singleton hm (-c)))
    simp only [Set.mem_ofPred_eq] at hx
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h] at hx
      simp [hx]
    · rw [abs_of_neg h] at hx
      simp [← hx]
  refine Filter.eventuallyEqSet_iff.mpr ?_
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hnull
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra hne
  exact hx ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h (Ne.symm hne)⟩

/-- Hansen, p. 151: the p-value of the two-sided t test is `p = 2(1 − F_{n−k}(|T|))` (Hayashi's
`pValueT`), and rejecting when `p < α` is the same decision as rejecting when `|T| > c` with
`c = F⁻¹(1 − α/2)`. -/
theorem dist_pvalue_lt_iff {m : ℕ} (hm : 0 < m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    pValueT m x < α ↔ quantile (cdf (studentT m)) (1 - α / 2) < |x| := by
  have hc := (cv_studentT_quantile hm (by linarith : 0 < 1 - α / 2)
    (by linarith : 1 - α / 2 < 1)).1
  rw [pValueT]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := monotone_cdf (studentT m) hle
    linarith
  · intro h
    have := cv_studentT_cdf_lt hm h
    linarith

/-! ### Robust covariance matrices as functions of the residuals -/

omit [DecidableEq n] in
/-- Each entry of a sandwich estimator `(X'X)⁻¹(Σᵢ wᵢêᵢ² XᵢXᵢ')(X'X)⁻¹` is a continuous function of
the residual vector. -/
theorem dist_covSandwich_continuous (X : Matrix n k ℝ) (w : n → ℝ) (a b : k) :
    Continuous fun e : n → ℝ => covSandwich X (fun i => w i * e i ^ 2) a b := by
  simp only [covSandwich, mul_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul]
  fun_prop

/-- Every entry of a sandwich estimator with residual weights `wᵢêᵢ²` is independent of `β̂` in the
normal regression model. -/
theorem dist_covSandwich_indep {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (w : n → ℝ) (a b : k) :
    IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
      (fun ω => covSandwich X (fun i => w i * olsResid X (X *ᵥ β + ofLp (ε ω)) i ^ 2) a b) P :=
  (theorem_5_6 hσ hε X hX β).2.comp measurable_id
    (dist_covSandwich_continuous X w a b).measurable

end Hansen.NormalRegression
