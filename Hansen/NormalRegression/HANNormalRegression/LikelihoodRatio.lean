/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNormalRegression.Distributions
import HANLeastSquaresAlgebra.Partitioned

/-!
# The likelihood ratio test and the F test

Hansen, *Econometrics* (2022), §5.13, pp. 151–152: the partitioned regression (5.15), the
exclusion hypothesis `H₀ : β₂ = 0` (5.16) and the null model (5.17), the likelihood ratio statistic
(5.18), the `F` statistic (5.19), the facts that `M₁ − M = P − P₁` is symmetric idempotent of rank
`q` with `(M₁ − M)M = 0`, and **Theorem 5.13** (`F ~ F_{q,n−k}` under `H₀`, and the size of the
`F` test). Exercise 5.10 (the `LR` and `F` tests make the same decisions) is in `Exercises`,
with its algebra `lr_lr_ge_iff` here.

The regressors are `X = [X₁ X₂]` (`fromCols X₁ X₂`, with column index `k₁ ⊕ q`), conditionally on
which `Y = X₁β₁ + X₂β₂ + e`, `e ~ N(0, Iₙσ²)`. The proof of Theorem 5.13 is Hansen's: Cochran's
theorem for the idempotent quadratic forms `e'(M₁ − M)e` and `e'Me` (F3's `gq_cochran_indep`,
`gq_quadForm_scaled`, `tf_hasLaw_fDist`). The same law also follows from Hayashi's Proposition 1.4
with `R = [0 I_q]`.
-/

namespace Hansen.NormalRegression

open Matrix MeasureTheory ProbabilityTheory WithLp Hayashi.FiniteSampleOLS
  Hansen.LeastSquaresAlgebra Econometrics.MatrixAlgebra Econometrics.SamplingDistributions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {n k₁ q : Type*} [Fintype n] [DecidableEq n] [Fintype k₁] [DecidableEq k₁] [Fintype q]
  [DecidableEq q]

omit [Fintype n] [DecidableEq n] [DecidableEq q] in
/-- `X₁ = [X₁ X₂][I; 0]`. -/
theorem lr_fromCols_mul_sel (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n q ℝ) :
    fromCols X₁ X₂ * fromRows (1 : Matrix k₁ k₁ ℝ) (0 : Matrix q k₁ ℝ) = X₁ := by
  rw [part_fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]

omit [DecidableEq n] in
/-- `PP₁ = P₁` and `P₁P = P₁`: the columns of `X₁` lie in the range of `X = [X₁ X₂]`. -/
theorem lr_proj_mul (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n q ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) :
    projMat (fromCols X₁ X₂) * projMat X₁ = projMat X₁ ∧
      projMat X₁ * projMat (fromCols X₁ X₂) = projMat X₁ := by
  have hPX₁ : projMat (fromCols X₁ X₂) * X₁ = X₁ := by
    have h := (res_projMat_mul_range (fromCols X₁ X₂) hX
      (fromRows (1 : Matrix k₁ k₁ ℝ) (0 : Matrix q k₁ ℝ))).2
    rwa [lr_fromCols_mul_sel] at h
  have h1 : projMat (fromCols X₁ X₂) * projMat X₁ = projMat X₁ := by
    change projMat (fromCols X₁ X₂) * (X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ) = X₁ * (X₁ᵀ * X₁)⁻¹ * X₁ᵀ
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPX₁]
  refine ⟨h1, ?_⟩
  have h2 := congrArg transpose h1
  rwa [transpose_mul, idem_projMat_transpose, idem_projMat_transpose] at h2

/-- Hansen, p. 152: `M₁ − M = P − P₁` is symmetric and idempotent with rank `q`, and
`(M₁ − M)M = 0`. -/
theorem lr_annDiff (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n q ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) :
    annMat X₁ - annMat (fromCols X₁ X₂) = projMat (fromCols X₁ X₂) - projMat X₁ ∧
      (annMat X₁ - annMat (fromCols X₁ X₂)).IsHermitian ∧
      (annMat X₁ - annMat (fromCols X₁ X₂)) * (annMat X₁ - annMat (fromCols X₁ X₂)) =
        annMat X₁ - annMat (fromCols X₁ X₂) ∧
      (annMat X₁ - annMat (fromCols X₁ X₂)).rank = Fintype.card q ∧
      (annMat X₁ - annMat (fromCols X₁ X₂)) * annMat (fromCols X₁ X₂) = 0 := by
  set X := fromCols X₁ X₂
  have h₁ := (prt_gram_blocks X₁ X₂ hX).1
  obtain ⟨hPP₁, hP₁P⟩ := lr_proj_mul X₁ X₂ hX
  have hP := idem_projMat_idempotent X hX
  have hP₁ := idem_projMat_idempotent X₁ h₁
  have hdiff : annMat X₁ - annMat X = projMat X - projMat X₁ := by
    simp only [annMat]; abel
  have hH : (projMat X - projMat X₁).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
      idem_projMat_transpose, idem_projMat_transpose]
  have hI : (projMat X - projMat X₁) * (projMat X - projMat X₁) = projMat X - projMat X₁ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP, hPP₁, hP₁P, hP₁]
    abel
  refine ⟨hdiff, ?_, ?_, ?_, ?_⟩
  · rw [hdiff]; exact hH
  · rw [hdiff]; exact hI
  · rw [hdiff]
    have h := (idem_rank_eq_trace hH hI).1
    rw [trace_sub, idem_trace_projMat X hX, idem_trace_projMat X₁ h₁, Fintype.card_sum] at h
    push_cast at h
    exact_mod_cast (by linarith : ((projMat X - projMat X₁).rank : ℝ) = Fintype.card q)
  · rw [hdiff, annMat, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hP, hP₁P, sub_self]

omit [Fintype n] [DecidableEq n] [DecidableEq k₁] [DecidableEq q] in
/-- Under `H₀ : β₂ = 0`, `X₁β₁ = Xβ` with `β = (β₁', 0')'`. -/
theorem lr_null_mean (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n q ℝ) (β₁ : k₁ → ℝ) :
    X₁ *ᵥ β₁ = fromCols X₁ X₂ *ᵥ Sum.elim β₁ 0 := by
  ext i
  simp [fromCols, mulVec, dotProduct, Fintype.sum_sum_type]

/-- Hansen, (5.18), p. 152: the likelihood ratio statistic `LR = n log(σ̃²/σ̂²)`, with `σ̃²` the
error variance estimate of the null model (5.17) (OLS of `Y` on `X₁`) and `σ̂²` that of the full
model (5.15). -/
noncomputable def lrStat (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n q ℝ) (y : n → ℝ) : ℝ :=
  Fintype.card n * Real.log (sigmaHat2 X₁ y / sigmaHat2 (fromCols X₁ X₂) y)

/-- Hansen, (5.19), p. 152: the `F` statistic `F = ((σ̃² − σ̂²)/q)/(σ̂²/(n − k))`. -/
noncomputable def fStat (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n q ℝ) (y : n → ℝ) : ℝ :=
  ((sigmaHat2 X₁ y - sigmaHat2 (fromCols X₁ X₂) y) / Fintype.card q) /
    (sigmaHat2 (fromCols X₁ X₂) y / ((Fintype.card n : ℝ) - Fintype.card (k₁ ⊕ q)))

omit [DecidableEq n] in
/-- Hansen, (5.18), p. 152: twice the difference of the maximised log-likelihoods (5.6) of the
full and the null model is `LR = n log(σ̃²/σ̂²)`. -/
theorem eq_5_18 [Nonempty n] (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n q ℝ) (y : n → ℝ)
    (hS : 0 < olsResid (fromCols X₁ X₂) y ⬝ᵥ olsResid (fromCols X₁ X₂) y)
    (hS₁ : 0 < olsResid X₁ y ⬝ᵥ olsResid X₁ y) :
    2 * (logLik (fromCols X₁ X₂) y (olsCoef (fromCols X₁ X₂) y) (sigmaHat2 (fromCols X₁ X₂) y) -
        logLik X₁ y (olsCoef X₁ y) (sigmaHat2 X₁ y)) = lrStat X₁ X₂ y := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h1 : 0 < sigmaHat2 (fromCols X₁ X₂) y := by rw [lik_sigmaHat2_eq]; positivity
  have h2 : 0 < sigmaHat2 X₁ y := by rw [lik_sigmaHat2_eq]; positivity
  rw [eq_5_6 _ y hS, eq_5_6 _ y hS₁, lrStat, Real.log_div h2.ne' h1.ne',
    Real.log_mul (by positivity) h1.ne', Real.log_mul (by positivity) h2.ne']
  ring

/-- Hansen, Exercise 5.10, p. 154, the algebra: for `σ̂², σ̃² > 0`, `n, q, n − k > 0`,
`n log(σ̃²/σ̂²) ≥ c₁` exactly when `((σ̃² − σ̂²)/q)/(σ̂²/(n − k)) ≥ (exp(c₁/n) − 1)(n − k)/q`. -/
theorem lr_lr_ge_iff {a b N Q D c₁ : ℝ} (ha : 0 < a) (hb : 0 < b) (hN : 0 < N) (hQ : 0 < Q)
    (hD : 0 < D) :
    c₁ ≤ N * Real.log (a / b) ↔ (Real.exp (c₁ / N) - 1) * D / Q ≤ ((a - b) / Q) / (b / D) := by
  have hF : ((a - b) / Q) / (b / D) = (a / b - 1) * D / Q := by field_simp
  rw [hF, div_le_div_iff_of_pos_right hQ, mul_le_mul_iff_left₀ hD, sub_le_sub_iff_right,
    ← div_le_iff₀' hN, Real.le_log_iff_exp_le (div_pos ha hb)]

/-- **Theorem 5.13** (Hansen, p. 152): in the normal regression model `Y = X₁β₁ + X₂β₂ + e`,
`e ~ N(0, Iₙσ²)`, with `X = [X₁ X₂]` of full column rank `k = k₁ + q < n`, if the null hypothesis
`H₀ : β₂ = 0` (5.16) is true then the `F` statistic (5.19) has the `F_{q,n−k}` law, and if `c`
is set so that `P[F_{q,n−k} ≥ c] = α` then the test "reject `H₀` if `F > c`" has significance
level `α`. -/
theorem theorem_5_13 [Nonempty q] {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X₁ : Matrix n k₁ ℝ)
    (X₂ : Matrix n q ℝ) (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0)
    (hnk : Fintype.card (k₁ ⊕ q) < Fintype.card n) (β₁ : k₁ → ℝ) {c α : ℝ}
    (hc : (fDist (Fintype.card q) (Fintype.card n - Fintype.card (k₁ ⊕ q))).real
      {x | c ≤ x} = α) :
    HasLaw (fun ω => fStat X₁ X₂ (X₁ *ᵥ β₁ + ofLp (ε ω)))
        (fDist (Fintype.card q) (Fintype.card n - Fintype.card (k₁ ⊕ q))) P ∧
      P.real {ω | c < fStat X₁ X₂ (X₁ *ᵥ β₁ + ofLp (ε ω))} = α := by
  set X := fromCols X₁ X₂ with hXdef
  set A := annMat X₁ - annMat X with hAdef
  set m := Fintype.card n - Fintype.card (k₁ ⊕ q) with hmdef
  have h₁ := (prt_gram_blocks X₁ X₂ hX).1
  obtain ⟨-, hAH, hAA, hArank, hAM⟩ := lr_annDiff X₁ X₂ hX
  have hq : 0 < Fintype.card q := Fintype.card_pos
  have hm : 0 < m := by omega
  have hmR : ((m : ℕ) : ℝ) = (Fintype.card n : ℝ) - Fintype.card (k₁ ⊕ q) := by
    rw [hmdef, Nat.cast_sub hnk.le]
  have hnR : (Fintype.card n : ℝ) ≠ 0 := by
    have : 0 < Fintype.card n := by omega
    exact_mod_cast this.ne'
  -- the two quadratic forms
  have hV₁ := gq_quadForm_scaled hσ hε hAH hAA (by rw [hArank]; exact hq)
  rw [hArank] at hV₁
  have hMrank : (annMat X).rank = m := by
    have h := idem_rank_annMat X hX
    rw [← hmR] at h
    exact_mod_cast h
  have hV₂ := gq_quadForm_scaled hσ hε (idem_annMat_isHermitian X) (idem_annMat_idempotent X hX)
    (by rw [hMrank]; exact hm)
  rw [hMrank] at hV₂
  have hind := (gq_cochran_indep (gq_standardise hσ hε) hAH hAA (idem_annMat_isHermitian X)
    (idem_annMat_idempotent X hX) hAM).comp (φ := id) (ψ := id) measurable_id measurable_id
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hZ : ∀ (B : Matrix n n ℝ) (ω : Ω), ofLp (σ⁻¹ • ε ω) ⬝ᵥ (B *ᵥ ofLp (σ⁻¹ • ε ω)) =
      ofLp (ε ω) ⬝ᵥ (B *ᵥ ofLp (ε ω)) / σ ^ 2 := by
    intro B ω
    simp only [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  simp only [Function.id_comp, hZ] at hind
  have hF := tf_hasLaw_fDist hq hV₁ hV₂ hind
  have hlaw : HasLaw (fun ω => fStat X₁ X₂ (X₁ *ᵥ β₁ + ofLp (ε ω)))
      (fDist (Fintype.card q) m) P := by
    refine hF.congr (ae_of_all _ fun ω => ?_)
    simp only
    have e₀ : X₁ *ᵥ β₁ + ofLp (ε ω) = X *ᵥ Sum.elim β₁ 0 + ofLp (ε ω) := by
      rw [lr_null_mean X₁ X₂ β₁]
    have hs : sigmaHat2 X (X₁ *ᵥ β₁ + ofLp (ε ω)) =
        (Fintype.card n : ℝ)⁻¹ * (ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω))) := by
      rw [e₀]; exact eq_3_28 X hX _ _
    have hs₁ : sigmaHat2 X₁ (X₁ *ᵥ β₁ + ofLp (ε ω)) =
        (Fintype.card n : ℝ)⁻¹ * (ofLp (ε ω) ⬝ᵥ (annMat X₁ *ᵥ ofLp (ε ω))) :=
      eq_3_28 X₁ h₁ _ _
    have hA : ofLp (ε ω) ⬝ᵥ (A *ᵥ ofLp (ε ω)) =
        ofLp (ε ω) ⬝ᵥ (annMat X₁ *ᵥ ofLp (ε ω)) - ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) := by
      rw [hAdef, sub_mulVec, dotProduct_sub]
    rw [fStat, ← hXdef, hs, hs₁, ← hmR, hA]
    set a := ofLp (ε ω) ⬝ᵥ (annMat X₁ *ᵥ ofLp (ε ω))
    set b := ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω))
    have hmR0 : ((m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rcases eq_or_ne b 0 with h0 | h0
    · simp [h0]
    · field_simp
  refine ⟨hlaw, ?_⟩
  have := tf_fDist_isProbabilityMeasure hq hm
  rw [hlaw.measureReal_eq (p := fun x => c < x) measurableSet_Ioi, ← hc]
  apply measureReal_congr
  refine Filter.eventuallyEqSet_iff.mpr ?_
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) (tf_fDist_singleton hq hm c)
  simp only [Set.mem_ofPred_eq] at hx
  by_contra hne
  exact hx ⟨fun h => le_of_lt h,
    fun h => lt_of_le_of_ne h (Ne.symm (Set.mem_singleton_iff.not.mp hne))⟩

/-- The critical value of Theorem 5.13 exists: `c = q_{1−α}(F_{q,n−k})` has
`P[F_{q,n−k} ≥ c] = α` for `0 < α < 1`. -/
theorem lr_fDist_critical {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    (fDist m₁ m₂).real {x | quantile (cdf (fDist m₁ m₂)) (1 - α) ≤ x} = α := by
  have := tf_fDist_isProbabilityMeasure h₁ h₂
  set c := quantile (cdf (fDist m₁ m₂)) (1 - α)
  calc (fDist m₁ m₂).real {x | c ≤ x} = (fDist m₁ m₂).real (Set.Ioi c) :=
        measureReal_congr (Ioi_ae_eq_Ici' (tf_fDist_singleton h₁ h₂ c)).symm
    _ = α := quantile_upper_tail (fDist m₁ m₂) (tf_fDist_singleton h₁ h₂) hα0 hα1

/-- Hansen, p. 152: the p-value of the `F` test is `p = 1 − G_{q,n−k}(F)`, and rejecting when
`p < α` is the same decision as rejecting when `F > c` with `c = G⁻¹_{q,n−k}(1 − α)`. -/
theorem lr_pvalue_lt_iff {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (x : ℝ) :
    1 - cdf (fDist m₁ m₂) x < α ↔ quantile (cdf (fDist m₁ m₂)) (1 - α) < x := by
  have := tf_fDist_isProbabilityMeasure h₁ h₂
  have hc := (cv_fDist_quantile h₁ h₂ (by linarith : 0 < 1 - α) (by linarith : 1 - α < 1)).1
  set c := quantile (cdf (fDist m₁ m₂)) (1 - α) with hcdef
  have hcpos : 0 < c := by
    by_contra hle
    push Not at hle
    rw [cv_cdf_nonpos _ (cv_fDist_ae_pos h₁ h₂) hle] at hc
    linarith
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := monotone_cdf (fDist m₁ m₂) hle
    linarith
  · intro h
    have := cv_fDist_cdf_lt h₁ h₂ (hcpos.trans h) h
    linarith

end Hansen.NormalRegression
