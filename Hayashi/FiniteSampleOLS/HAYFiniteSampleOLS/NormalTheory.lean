/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.Moments
import EMFSamplingDistributions.GaussianQuadratic
import EMFSamplingDistributions.StudentF
import EMFSamplingDistributions.CriticalValues

/-!
# Hypothesis testing under normality

Hayashi, *Econometrics* (2000), §1.4, pp. 33–46: Assumption 1.5, (1.4.1)–(1.4.11),
Propositions 1.3–1.4, the decision rules, confidence intervals and `p`-values, and Review
Questions 1.4.4, 1.4.5 and 1.4.7.

As in `Moments`, everything is conditional on a fixed `X` (Assumption 1.5 for a fixed `X` is
`ε ~ N(0, σ²Iₙ)`, (1.4.1)); the laws obtained do not depend on `X`, which is Hayashi's remark that
the statistics are distributed independently of `X` (Review Question 1.4.1). The exact laws are
corollaries of the shared sampling-distribution layer F3 (`gq_affine`,
`gq_quadForm_scaled`, `gq_linear_quad_indep_scaled`, `gq_mahalanobis`, `tf_hasLaw_studentT`,
`tf_hasLaw_fDist`, `cv_studentT_critical`, `cv_fDist_critical`).

Proved:
* (1.4.2) `b − β ~ N(0, σ²(X'X)⁻¹)` (`eq_1_4_2`), (1.4.3) `z_k ~ N(0, 1)` (`eq_1_4_3`);
* `q = e'e/σ² ~ χ²(n − K)` and its independence from `b` (`normal_q_chiSq`, `normal_indep`);
* **Proposition 1.3** (`prop_1_3`): `t_k ~ t(n − K)`; the `t`-test has size `α` and the level
  `1 − α` confidence interval (1.4.6) covers with probability `1 − α` (`normal_t_size`,
  `eq_1_4_6`); the `p`-value rule is equivalent to the critical-value rule and (1.4.7)
  (`normal_pvalue_iff`, `eq_1_4_7`);
* **Proposition 1.4** (`prop_1_4`): `F ~ F(#r, n − K)` and the `F`-test has size `α`
  (`normal_F_size`);
* the one-tailed `t`-test has size `α` (Review Question 1.4.4, `review_1_4_4`),
  `F_α(1, m) = t_{α/2}(m)²` (Review Question 1.4.5, `review_1_4_5`), and
  `Var(s²) = 2σ⁴/(n − K)` (Review Question 1.4.7, `review_1_4_7`).
-/

namespace Hayashi.FiniteSampleOLS

open Matrix MeasureTheory ProbabilityTheory WithLp Econometrics.MatrixAlgebra
  Econometrics.SamplingDistributions

variable {Ω : Type*} [MeasurableSpace Ω]
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

omit [Fintype n] in
/-- `(σ²Iₙ)` is positive semidefinite. -/
theorem normal_cov_psd (σ : ℝ) : (σ ^ 2 • (1 : Matrix n n ℝ)).PosSemidef :=
  PosSemidef.one.smul (sq_nonneg σ)

/-- The law of a linear map of the Gaussian error: if `ε ~ N(0, σ²Iₙ)`, then
`Bε ~ N(0, σ²BB')`. -/
theorem normal_linear {P : Measure Ω} {σ : ℝ} {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) {m : Type*}
    [Fintype m] [DecidableEq m] (B : Matrix m n ℝ) :
    HasLaw (fun ω => toLp 2 (B *ᵥ ofLp (ε ω))) (multivariateGaussian 0 (σ ^ 2 • (B * Bᵀ))) P := by
  have hmap := gq_affine (0 : EuclideanSpace ℝ n) (normal_cov_psd σ) (0 : EuclideanSpace ℝ m) B
  have hf : Measurable (fun x : EuclideanSpace ℝ n => (0 : EuclideanSpace ℝ m) +
      toLp 2 (B *ᵥ ofLp x)) :=
    (WithLp.measurable_toLp 2 _).comp (Continuous.measurable (by fun_prop)) |>.const_add _
  have hlaw := (hasLaw_map (P := multivariateGaussian (0 : EuclideanSpace ℝ n)
    (σ ^ 2 • (1 : Matrix n n ℝ))) hf.aemeasurable).comp hε
  rw [hmap] at hlaw
  simp only [WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero, add_zero, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, zero_add] at hlaw
  exact hlaw

/-- Hayashi, (1.4.2), p. 35: under Assumptions 1.1–1.5 (for a fixed `X` of full column rank and
`ε ~ N(0, σ²Iₙ)`, (1.4.1)), `b − β ~ N(0, σ²(X'X)⁻¹)`. -/
theorem eq_1_4_2 {P : Measure Ω} {σ : ℝ} {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) :
    HasLaw (fun ω => toLp 2 (olsCoef X (X *ᵥ β + ofLp (ε ω)) - β))
      (multivariateGaussian 0 (σ ^ 2 • (Xᵀ * X)⁻¹)) P := by
  have h := normal_linear hε ((Xᵀ * X)⁻¹ * Xᵀ)
  rw [moments_A_At X hX] at h
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only
  rw [eq_1_2_14 X hX, mulVec_mulVec]

omit [DecidableEq n] in
/-- `σ²((X'X)⁻¹)_jj > 0`. -/
theorem normal_var_pos {σ : ℝ} (hσ : 0 < σ) (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (j : k) :
    0 < σ ^ 2 * (Xᵀ * X)⁻¹ j j :=
  mul_pos (pow_pos hσ 2) ((alg_gram_posDef_iff X).mpr hX).inv.diag_pos

/-- Hayashi, (1.4.3), p. 35: under Assumptions 1.1–1.5 and `H₀ : β_j = β̄_j`,
`z_j = (b_j − β̄_j)/√(σ²((X'X)⁻¹)_jj) ~ N(0, 1)`. -/
theorem eq_1_4_3 {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (j : k) :
    HasLaw (fun ω => (olsCoef X (X *ᵥ β + ofLp (ε ω)) j - β j) /
      Real.sqrt (σ ^ 2 * (Xᵀ * X)⁻¹ j j)) (gaussianReal 0 1) P := by
  set v := σ ^ 2 * (Xᵀ * X)⁻¹ j j with hvdef
  have hv : 0 < v := normal_var_pos hσ X hX j
  have hS : (σ ^ 2 • (Xᵀ * X)⁻¹).PosSemidef :=
    ((alg_gram_posDef_iff X).mpr hX).inv.posSemidef.smul (sq_nonneg σ)
  have h1 := (measurePreserving_eval_multivariateGaussian hS (i := j)).comp_hasLaw
    (eq_1_4_2 hε X hX β)
  simp only [PiLp.zero_apply, Matrix.smul_apply, smul_eq_mul] at h1
  have h2 : HasLaw (fun x : ℝ => x / Real.sqrt v) (gaussianReal 0 1)
      (gaussianReal 0 v.toNNReal) := by
    refine ⟨(measurable_id.div_const _).aemeasurable, ?_⟩
    rw [gaussianReal_map_div_const, zero_div]
    congr 1
    ext
    simp [Real.sq_sqrt hv.le, hv.le, hv.ne']
  refine (h2.comp h1).congr (ae_of_all _ fun ω => ?_)
  simp [Function.comp]

/-- Hayashi, p. 36, proof of Proposition 1.3, part (1): `q = e'e/σ² ~ χ²(n − K)` (via
`rank(M) = tr(M) = n − K`). -/
theorem normal_q_chiSq {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) :
    HasLaw (fun ω => olsResid X (X *ᵥ β + ofLp (ε ω)) ⬝ᵥ olsResid X (X *ᵥ β + ofLp (ε ω)) / σ ^ 2)
      (chiSq (Fintype.card n - Fintype.card k)) P := by
  have hrank : (annMat X).rank = Fintype.card n - Fintype.card k := by
    have h := idem_rank_annMat X hX
    rw [← Nat.cast_sub hnk.le] at h
    exact_mod_cast h
  have h := gq_quadForm_scaled hσ hε (idem_annMat_isHermitian X) (idem_annMat_idempotent X hX)
    (by rw [hrank]; omega)
  rw [hrank] at h
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only
  rw [(eq_1_2_12 X hX β _).2]

/-- Hayashi, p. 37, proof of Proposition 1.3, part (2): any linear function `Lε` with `LM = 0`
(such as `b − β = (X'X)⁻¹X'ε`) is independent of `e'e = ε'Mε`. -/
theorem normal_indep {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) {m : Type*} [Finite m] (L : Matrix m n ℝ) (hL : L * annMat X = 0) :
    IndepFun (fun ω => L *ᵥ ofLp (ε ω)) (fun ω => ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω))) P :=
  gq_linear_quad_indep_scaled hσ hε L (idem_annMat_isHermitian X)
    (idem_annMat_idempotent X hX) hL

omit [DecidableEq n] in
/-- `s² = σ²q/(n − K)` with `q = e'e/σ²`. -/
theorem normal_s2_eq {σ : ℝ} (hσ : 0 < σ) (X : Matrix n k ℝ) (y : n → ℝ) :
    olsS2 X y = σ ^ 2 * (olsResid X y ⬝ᵥ olsResid X y / σ ^ 2) /
      ((Fintype.card n : ℝ) - Fintype.card k) := by
  rw [olsS2, mul_div_cancel₀ _ (pow_ne_zero 2 hσ.ne')]

/-- **Proposition 1.3** (Hayashi, p. 36, distribution of the `t`-ratio): under Assumptions
1.1–1.5 (for a fixed `X` of full column rank, `n > K`) and the null hypothesis
`H₀ : β_j = β̄_j`, the `t`-ratio (1.4.5) is distributed as `t(n − K)`. The law does not depend on
`X`. -/
theorem prop_1_3 {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k)
    (βbar : ℝ) (hH0 : β j = βbar) :
    HasLaw (fun ω => tRatio X (X *ᵥ β + ofLp (ε ω)) j βbar)
      (studentT (Fintype.card n - Fintype.card k)) P := by
  set m := Fintype.card n - Fintype.card k with hm
  set v := σ ^ 2 * (Xᵀ * X)⁻¹ j j with hvdef
  have hv : 0 < v := normal_var_pos hσ X hX j
  have hmR : ((m : ℕ) : ℝ) = (Fintype.card n : ℝ) - Fintype.card k := by
    rw [hm, Nat.cast_sub hnk.le]
  set A := (Xᵀ * X)⁻¹ * Xᵀ with hA
  have hAM : A * annMat X = 0 := by
    rw [hA, Matrix.mul_assoc, idem_transpose_mul_annMat X hX, Matrix.mul_zero]
  have hI := (normal_indep hσ hε X hX A hAM).comp (φ := fun u => u j / Real.sqrt v)
    (ψ := fun x => x / σ ^ 2) (by fun_prop) (by fun_prop)
  have hZ : HasLaw (fun ω => (A *ᵥ ofLp (ε ω)) j / Real.sqrt v) (gaussianReal 0 1) P := by
    refine (eq_1_4_3 hσ hε X hX β j).congr (ae_of_all _ fun ω => ?_)
    simp only
    rw [← hvdef, ← Pi.sub_apply, eq_1_2_14 X hX, mulVec_mulVec]
  have hq : HasLaw (fun ω => ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) / σ ^ 2) (chiSq m) P := by
    refine (normal_q_chiSq hσ hε X hX hnk β).congr (ae_of_all _ fun ω => ?_)
    simp only
    rw [(eq_1_2_12 X hX β _).2]
  have ht := tf_hasLaw_studentT hZ hq hI
  refine ht.congr (ae_of_all _ fun ω => ?_)
  simp only
  have hee : olsResid X (X *ᵥ β + ofLp (ε ω)) ⬝ᵥ olsResid X (X *ᵥ β + ofLp (ε ω)) =
      ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) := (eq_1_2_12 X hX β _).2
  have hbj : olsCoef X (X *ᵥ β + ofLp (ε ω)) j - βbar = (A *ᵥ ofLp (ε ω)) j := by
    rw [← hH0, ← Pi.sub_apply, eq_1_2_14 X hX, mulVec_mulVec]
  rw [tRatio, normal_s2_eq hσ, hee, hbj, ← hmR,
    show σ ^ 2 * (ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) / σ ^ 2) / m * (Xᵀ * X)⁻¹ j j =
      v * (ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) / σ ^ 2 / m) by rw [hvdef]; ring,
    Real.sqrt_mul hv.le, div_div, div_div]

/-- Hayashi, p. 37, decision rule for the `t`-test (Steps 1–3): with
`t_{α/2}(n − K) = q_{1−α/2}`, the probability of rejecting a true `H₀` (`|t_j| > t_{α/2}`) is `α`
and the probability of accepting it is `1 − α`. -/
theorem normal_t_size {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α / 2) <
      |tRatio X (X *ᵥ β + ofLp (ε ω)) j (β j)|} = α ∧
    P.real {ω | -quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α / 2) <
        tRatio X (X *ᵥ β + ofLp (ε ω)) j (β j) ∧
      tRatio X (X *ᵥ β + ofLp (ε ω)) j (β j) <
        quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α / 2)} = 1 - α :=
  let h := cv_studentT_critical (by omega) (prop_1_3 hσ hε X hX hnk β j (β j) rfl) hα0 hα1
  ⟨h.2.1, h.2.2⟩

/-- Hayashi, (1.4.6), p. 38: the level `1 − α` confidence interval
`(b_j − SE(b_j)·t_{α/2}(n − K), b_j + SE(b_j)·t_{α/2}(n − K))` contains the true `β_j` with
probability `1 − α`. (Hayashi writes a closed interval while accepting only for
`|t_j| < t_{α/2}`; the boundary has probability zero.) -/
theorem eq_1_4_6 {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | olsCoef X (X *ᵥ β + ofLp (ε ω)) j -
          Real.sqrt (olsS2 X (X *ᵥ β + ofLp (ε ω)) * (Xᵀ * X)⁻¹ j j) *
            quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α / 2) < β j ∧
        β j < olsCoef X (X *ᵥ β + ofLp (ε ω)) j +
          Real.sqrt (olsS2 X (X *ᵥ β + ofLp (ε ω)) * (Xᵀ * X)⁻¹ j j) *
            quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α / 2)} = 1 - α := by
  rw [← (normal_t_size hσ hε X hX hnk β j hα0 hα1).2]
  apply measureReal_congr
  have hpos := (normal_q_chiSq hσ hε X hX hnk β).ae_iff (p := fun x => 0 < x)
    (measurableSet_Ioi.mem)
  have hae : ∀ᵐ ω ∂P, 0 < olsResid X (X *ᵥ β + ofLp (ε ω)) ⬝ᵥ
      olsResid X (X *ᵥ β + ofLp (ε ω)) / σ ^ 2 := hpos.mpr (chisq_ae_pos _)
  refine Filter.eventuallyEqSet_iff.mpr (hae.mono fun ω hω => ?_)
  set c := quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α / 2)
  have hd : (0 : ℝ) < (Fintype.card n : ℝ) - Fintype.card k :=
    sub_pos.mpr (by exact_mod_cast hnk)
  have hSE : 0 < Real.sqrt (olsS2 X (X *ᵥ β + ofLp (ε ω)) * (Xᵀ * X)⁻¹ j j) := by
    apply Real.sqrt_pos.mpr
    rw [normal_s2_eq hσ]
    exact mul_pos (div_pos (mul_pos (pow_pos hσ 2) hω) hd)
      ((alg_gram_posDef_iff X).mpr hX).inv.diag_pos
  simp only [Set.mem_ofPred_eq, tRatio]
  rw [lt_div_iff₀ hSE, div_lt_iff₀ hSE]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `(cW)⁻¹ = c⁻¹W⁻¹` for `c ≠ 0` and `W` nonsingular. -/
theorem normal_inv_smul {m : Type*} [Fintype m] [DecidableEq m] {W : Matrix m m ℝ}
    (hW : W.det ≠ 0) {c : ℝ} (hc : c ≠ 0) : (c • W)⁻¹ = c⁻¹ • W⁻¹ := by
  apply inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hW), smul_smul,
    inv_mul_cancel₀ hc, one_smul]

/-- **Proposition 1.4** (Hayashi, pp. 40–41, distribution of the `F`-ratio): under Assumptions
1.1–1.5 (for a fixed `X` of full column rank, `n > K`) and `H₀ : Rβ = r` with `R` (`#r × K`) of
full row rank, the `F`-ratio (1.4.9) is distributed as `F(#r, n − K)`. -/
theorem prop_1_4 {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q] {P : Measure Ω} {σ : ℝ}
    (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (R : Matrix q k ℝ)
    (hR : R.rank = Fintype.card q) (r : q → ℝ) (β : k → ℝ) (hH0 : R *ᵥ β = r) :
    HasLaw (fun ω => fWald X (X *ᵥ β + ofLp (ε ω)) R r)
      (fDist (Fintype.card q) (Fintype.card n - Fintype.card k)) P := by
  set m := Fintype.card n - Fintype.card k with hm
  have hmR : ((m : ℕ) : ℝ) = (Fintype.card n : ℝ) - Fintype.card k := by
    rw [hm, Nat.cast_sub hnk.le]
  set A := (Xᵀ * X)⁻¹ * Xᵀ with hA
  set W := R * (Xᵀ * X)⁻¹ * Rᵀ with hWdef
  have hWpd : W.PosDef := review_1_4_3 X hX R hR
  have hWd : W.det ≠ 0 := hWpd.det_pos.ne'
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hS : (σ ^ 2 • W).PosDef := hWpd.smul (pow_pos hσ 2)
  have hRA : (R * A) * (R * A)ᵀ = W := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A, moments_A_At X hX, hWdef,
      Matrix.mul_assoc]
  have hv := normal_linear hε (R * A)
  rw [hRA] at hv
  have hw := gq_mahalanobis hS hv
  simp only [sub_zero] at hw
  have hRAM : (R * A) * annMat X = 0 := by
    rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, idem_transpose_mul_annMat X hX, Matrix.mul_zero,
      Matrix.mul_zero]
  have hI := (normal_indep hσ hε X hX (R * A) hRAM).comp
    (φ := fun u => u ⬝ᵥ ((σ ^ 2 • W)⁻¹ *ᵥ u)) (ψ := fun x => x / σ ^ 2) (by fun_prop) (by fun_prop)
  have hq : HasLaw (fun ω => ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) / σ ^ 2) (chiSq m) P := by
    refine (normal_q_chiSq hσ hε X hX hnk β).congr (ae_of_all _ fun ω => ?_)
    simp only
    rw [(eq_1_2_12 X hX β _).2]
  have hw' : HasLaw (fun ω => ((R * A) *ᵥ ofLp (ε ω)) ⬝ᵥ ((σ ^ 2 • W)⁻¹ *ᵥ
      ((R * A) *ᵥ ofLp (ε ω)))) (chiSq (Fintype.card q)) P := by
    refine hw.congr (ae_of_all _ fun ω => ?_)
    simp
  have hF := tf_hasLaw_fDist Fintype.card_pos hw' hq hI
  refine hF.congr (ae_of_all _ fun ω => ?_)
  simp only
  have hee : olsResid X (X *ᵥ β + ofLp (ε ω)) ⬝ᵥ olsResid X (X *ᵥ β + ofLp (ε ω)) =
      ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) := (eq_1_2_12 X hX β _).2
  have hRb : R *ᵥ olsCoef X (X *ᵥ β + ofLp (ε ω)) - r = (R * A) *ᵥ ofLp (ε ω) := by
    rw [← hH0, ← mulVec_sub, eq_1_2_14 X hX, mulVec_mulVec, mulVec_mulVec, hA, Matrix.mul_assoc]
  set Q := ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) with hQ
  set u := (R * A) *ᵥ ofLp (ε ω) with hu
  rw [fWald, hRb, olsS2, hee, ← hmR, normal_inv_smul hWd hσ2, Matrix.mul_smul,
    Matrix.smul_mul]
  rw [show R * (Xᵀ * X)⁻¹ * Rᵀ = W from rfl]
  have hm0 : (m : ℝ) ≠ 0 := by
    rw [hmR]; exact sub_ne_zero.mpr (by exact_mod_cast hnk.ne')
  rcases eq_or_ne Q 0 with h0 | h0
  · simp [h0]
  · rw [normal_inv_smul hWd (div_ne_zero h0 hm0)]
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    field_simp

/-- Hayashi, p. 42, the decision rule of the `F`-test: rejecting `H₀ : Rβ = r` when `F` exceeds
`F_α(#r, n − K) = q_{1−α}` has size `α`. -/
theorem normal_F_size {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (R : Matrix q k ℝ)
    (hR : R.rank = Fintype.card q) (β : k → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | quantile (cdf (fDist (Fintype.card q) (Fintype.card n - Fintype.card k))) (1 - α) <
      fWald X (X *ᵥ β + ofLp (ε ω)) R (R *ᵥ β)} = α :=
  cv_fDist_critical Fintype.card_pos (by omega)
    (prop_1_4 hσ hε X hX hnk R hR (R *ᵥ β) β rfl) hα0 hα1

/-- Hayashi, Review Question 1.4.4, p. 46 (one-tailed `t`-test): rejecting `H₀ : β_j = β̄_j` in
favour of `β_j > β̄_j` when `t_j > t_α(n − K) = q_{1−α}` has size `α`. -/
theorem review_1_4_4 {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α) <
      tRatio X (X *ᵥ β + ofLp (ε ω)) j (β j)} = α := by
  have hm : 0 < Fintype.card n - Fintype.card k := by omega
  have := tf_studentT_isProbabilityMeasure hm
  rw [(prop_1_3 hσ hε X hX hnk β j (β j) rfl).measureReal_eq
    (p := fun x => quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α) < x)
    measurableSet_Ioi]
  exact quantile_upper_tail _ (tf_studentT_singleton hm) hα0 hα1

/-- Hayashi, Review Question 1.4.7, p. 46: under Assumptions 1.1–1.5,
`Var(s²) = 2σ⁴/(n − K)`. -/
theorem review_1_4_7 {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) :
    Var[fun ω => olsS2 X (X *ᵥ β + ofLp (ε ω)); P] =
      2 * σ ^ 4 / ((Fintype.card n : ℝ) - Fintype.card k) := by
  have hm : 0 < Fintype.card n - Fintype.card k := by omega
  have hmR : ((Fintype.card n - Fintype.card k : ℕ) : ℝ) = (Fintype.card n : ℝ) - Fintype.card k :=
    by rw [Nat.cast_sub hnk.le]
  have hd : (Fintype.card n : ℝ) - Fintype.card k ≠ 0 := by rw [← hmR]; exact_mod_cast hm.ne'
  have hq := normal_q_chiSq hσ hε X hX hnk β
  have hs : (fun ω => olsS2 X (X *ᵥ β + ofLp (ε ω))) = fun ω =>
      σ ^ 2 / ((Fintype.card n : ℝ) - Fintype.card k) * (olsResid X (X *ᵥ β + ofLp (ε ω)) ⬝ᵥ
        olsResid X (X *ᵥ β + ofLp (ε ω)) / σ ^ 2) := by
    funext ω; rw [normal_s2_eq hσ]; ring
  rw [hs, variance_const_mul, hq.variance_eq, (chisq_mean_variance hm).2, hmR]
  field_simp

/-- Hayashi, p. 38: the two-sided `p`-value `p = 2·Prob(t > |t_j|)` of a `t(m)` statistic. -/
noncomputable def pValueT (m : ℕ) (x : ℝ) : ℝ := 2 * (1 - cdf (studentT m) |x|)

/-- Hayashi, p. 39, the `p`-value rule: `p > α` exactly when `|t_j| < t_{α/2}(m)`, so the
`p`-value rule (accept iff `p > α`) and the critical-value rule (accept iff
`|t_j| < t_{α/2}`) coincide. -/
theorem normal_pvalue_iff {m : ℕ} (hm : 0 < m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    α < pValueT m x ↔ |x| < quantile (cdf (studentT m)) (1 - α / 2) := by
  have := tf_studentT_isProbabilityMeasure hm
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

/-- Hayashi, (1.4.7), p. 39: for `T ~ t(m)`, `Prob(−|t_j| < T < |t_j|) = 1 − p`. -/
theorem eq_1_4_7 {m : ℕ} (hm : 0 < m) (x : ℝ) :
    (studentT m).real (Set.Ioo (-|x|) |x|) = 1 - pValueT m x := by
  have := tf_studentT_isProbabilityMeasure hm
  have hneg := quantile_cdf_neg (studentT m) (tf_studentT_singleton hm) (tf_studentT_map_neg m) |x|
  have hle : -|x| ≤ |x| := by linarith [abs_nonneg x]
  rw [measureReal_congr (Ioo_ae_eq_Ioc' (tf_studentT_singleton hm |x|)), measureReal_def,
    ← measure_cdf (μ := studentT m), StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf _ hle)), hneg, pValueT]
  ring

/-- Hayashi, Review Question 1.4.5, p. 46: `F_α(1, m) = (t_{α/2}(m))²`, i.e. the upper-`α`
critical value of `F(1, m)` is the square of the two-sided critical value of `t(m)` (from
`t(m)² ~ F(1, m)`, F3's `tf_studentT_sq`). -/
theorem review_1_4_5 {m : ℕ} (hm : 0 < m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    quantile (cdf (fDist 1 m)) (1 - α) = quantile (cdf (studentT m)) (1 - α / 2) ^ 2 := by
  have := tf_studentT_isProbabilityMeasure hm
  have := tf_fDist_isProbabilityMeasure one_pos hm
  set c := quantile (cdf (studentT m)) (1 - α / 2) with hcdef
  have hcrit := cv_studentT_critical hm (HasLaw.id (μ := studentT m)) hα0 hα1
  have hc : 0 < c := hcrit.1
  have hIoo : (studentT m).real (Set.Ioo (-c) c) = 1 - α := hcrit.2.2
  have hcdf : cdf (fDist 1 m) (c ^ 2) = 1 - α := by
    rw [cdf_eq_real, ← tf_studentT_sq m, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    have hpre : (fun x : ℝ => x ^ 2) ⁻¹' Set.Iic (c ^ 2) = Set.Icc (-c) c := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
      rw [sq_le_sq, abs_of_pos hc, abs_le]
    rw [hpre, ← measureReal_congr (Ioo_ae_eq_Icc' (tf_studentT_singleton hm _)
      (tf_studentT_singleton hm _)), hIoo]
  exact ((cv_fDist_quantile one_pos hm (by linarith) (by linarith)).2 _ hcdf).symm

/-- Hayashi, p. 42, the `p`-value form of the `F`-test: with `p = Prob(F(m₁, m₂) > F)`,
`p > α` exactly when `F < F_α(m₁, m₂)`, so the two decision rules coincide. -/
theorem normal_pvalueF_iff {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (x : ℝ) :
    α < 1 - cdf (fDist m₁ m₂) x ↔ x < quantile (cdf (fDist m₁ m₂)) (1 - α) := by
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
    have := cv_fDist_cdf_lt h₁ h₂ hcpos h
    linarith

end Hayashi.FiniteSampleOLS
