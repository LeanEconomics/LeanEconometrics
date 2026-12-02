/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANResampling.CLT
import HANAsymptoticLeastSquares.VarianceEstimation
import EMFInequalities.RademacherVariables

/-!
# Bootstrap regression and the wild bootstrap: exact facts (Hansen §§10.27, 10.29, pp. 293–296)

* (10.32)–(10.33): in the bootstrap universe (the empirical distribution of the pairs
  `(Yᵢ, Xᵢ)`), `E*[X*X*'] = Q̂_XX`, `E*[X*Y*] = Q̂_XY`, so the bootstrap projection coefficient is
  the least squares estimator `β̂` (`eq_10_32`); the bootstrap error of a draw is the least squares
  residual of the drawn observation, and `E*[X*e*] = n⁻¹ Σ Xᵢêᵢ = 0` (`eq_10_33`).
* (10.34): the trimmed bootstrap coefficient (`trimmedBootCoef`, `reg_trimmedBootCoef_cases`).
* Wild bootstrap (§10.29): with `e*ᵢ = êᵢξ*ᵢ`, `E*[e*ᵢ] = 0`, `E*[e*ᵢ²] = êᵢ²`
  (`reg_wild_moments`), and `E*[(β̂* − β̂)(β̂* − β̂)'] = (X'X)⁻¹(Σ XᵢXᵢ'êᵢ²)(X'X)⁻¹`, the HC0
  estimator of Chapter 4 (`reg_wild_variance`).
* The Rademacher law has `Eξ = 0`, `Eξ² = 1`, `Eξ³ = 0`, `Eξ⁴ = 1` (`reg_rademacher_moments`;
  the law is F2's `rademacher`), and Mammen's two-point law has `Eξ = 0`, `Eξ² = 1`, `Eξ³ = 1`
  (`mammen`, `reg_mammen_moments`).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory Hayashi.FiniteSampleOLS
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]

/-! ### The pairs bootstrap universe -/

omit [MeasurableSpace Ω] [Fintype k] [DecidableEq k] in
/-- The sample second-moment matrix of `n + 1` observations, entry by entry. -/
theorem reg_sxx_apply (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (a c : k) :
    sxx x (n + 1) ω a c = ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), x i ω a * x i ω c := by
  simp only [sxx, sampleMeanMat, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply,
    smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => x i ω a * x i ω c) (n + 1)]
  push_cast
  rfl

omit [MeasurableSpace Ω] [DecidableEq k] in
/-- The sample cross moment of `n + 1` observations, entry by entry. -/
theorem reg_sxy_apply (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (a : k) : sxy y x (n + 1) ω a = ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i ω * x i ω a := by
  rw [sxy, ← clt_smean_eq_sampleMean, clt_smean_apply]
  simp [PiLp.smul_apply]

omit [MeasurableSpace Ω] in
/-- **(10.32)** (Hansen, p. 293): in the bootstrap universe `E*[X*X*'] = n⁻¹ Σ XᵢXᵢ'` and
`E*[X*Y*] = n⁻¹ Σ XᵢYᵢ`, so the bootstrap projection coefficient
`(E*[X*X*'])⁻¹E*[X*Y*]` is the least squares estimator `β̂`. -/
theorem eq_10_32 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (j : Fin (n + 1)) :
    (Matrix.of fun a c => ∫ b, x (bootIdx n j b) ω a * x (bootIdx n j b) ω c ∂bootMeasure) =
        sxx x (n + 1) ω ∧
      (WithLp.toLp 2 fun a => ∫ b, y (bootIdx n j b) ω * x (bootIdx n j b) ω a ∂bootMeasure) =
        sxy y x (n + 1) ω ∧
      mulVecE (Matrix.of fun a c => ∫ b, x (bootIdx n j b) ω a * x (bootIdx n j b) ω c
        ∂bootMeasure)⁻¹ (WithLp.toLp 2 fun a => ∫ b, y (bootIdx n j b) ω *
          x (bootIdx n j b) ω a ∂bootMeasure) = olsB y x (n + 1) ω := by
  have h1 : (Matrix.of fun a c => ∫ b, x (bootIdx n j b) ω a * x (bootIdx n j b) ω c
      ∂bootMeasure) = sxx x (n + 1) ω := by
    ext a c
    rw [Matrix.of_apply, reg_sxx_apply,
      boot_integral_comp n j (fun i => x i ω a * x i ω c), smul_eq_mul]
  have h2 : (WithLp.toLp 2 fun a => ∫ b, y (bootIdx n j b) ω * x (bootIdx n j b) ω a
      ∂bootMeasure) = sxy y x (n + 1) ω := by
    ext a
    change (∫ b, y (bootIdx n j b) ω * x (bootIdx n j b) ω a ∂bootMeasure) = _
    rw [reg_sxy_apply, boot_integral_comp n j (fun i => y i ω * x i ω a), smul_eq_mul]
  exact ⟨h1, h2, by rw [h1, h2, olsB]⟩

omit [MeasurableSpace Ω] in
/-- The normal equations: if `Q̂_XX` is invertible then `n⁻¹ Σ Xᵢêᵢ = 0`. -/
theorem reg_normal_equations (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ)
    (ω : Ω) (hdet : (sxx x (n + 1) ω).det ≠ 0) (a : k) :
    ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1),
      x i ω a * (y i ω - inner ℝ (x i ω) (olsB y x (n + 1) ω)) = 0 := by
  set β := olsB y x (n + 1) ω
  have hβ : (sxx x (n + 1) ω).mulVec β.ofLp = (sxy y x (n + 1) ω).ofLp := by
    simp only [β, olsB, mulVecE]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hB : ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), x i ω a * inner ℝ (x i ω) β =
      (sxx x (n + 1) ω).mulVec β.ofLp a := by
    simp only [Matrix.mulVec, dotProduct, reg_sxx_apply, lindv_inner_eq_sum, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hA : ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), x i ω a * y i ω = sxy y x (n + 1) ω a := by
    rw [reg_sxy_apply]
    simp_rw [mul_comm (x _ ω a)]
  calc ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), x i ω a * (y i ω - inner ℝ (x i ω) β)
      = ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), x i ω a * y i ω -
          ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), x i ω a * inner ℝ (x i ω) β := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        simp_rw [mul_sub]
    _ = 0 := by rw [hA, hB, hβ, sub_self]

/-- **(10.34)** (Hansen, p. 293): the trimmed bootstrap coefficient, `β̂*` if the eigenvalue ratio
`λ* = λ_min(X*'X*)/λ_min(X'X)` is at least the tolerance `τ`, and `β̂` otherwise. -/
noncomputable def trimmedBootCoef (βstar βhat : k → ℝ) (lamStar τ : ℝ) : k → ℝ :=
  if τ ≤ lamStar then βstar else βhat

omit [Fintype k] [DecidableEq k] in
/-- Hansen, (10.34), p. 293: the trimmed coefficient is `β̂*` when `λ* ≥ τ` and `β̂` when
`λ* < τ`. -/
theorem reg_trimmedBootCoef_cases (βstar βhat : k → ℝ) (lamStar τ : ℝ) :
    (τ ≤ lamStar → trimmedBootCoef βstar βhat lamStar τ = βstar) ∧
      (lamStar < τ → trimmedBootCoef βstar βhat lamStar τ = βhat) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [trimmedBootCoef, h]
  · simp [trimmedBootCoef, not_le.mpr h]

/-! ### The wild bootstrap -/

variable {m : Type*} [Fintype m]

/-- Least squares on `Xβ + u` is `β + (X'X)⁻¹X'u`. -/
theorem reg_olsCoef_add (X : Matrix m k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (u : m → ℝ) :
    olsCoef X (X *ᵥ β + u) = β + (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ u) := by
  rw [olsCoef, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), Matrix.one_mulVec]

/-- `(X'X)⁻¹X'u = Σᵢ uᵢ(X'X)⁻¹Xᵢ`. -/
theorem reg_mulVec_transpose_sum (X : Matrix m k ℝ) (u : m → ℝ) (a : k) :
    ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ u)) a = ∑ i, u i * ((Xᵀ * X)⁻¹ *ᵥ X i) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring

/-- The HC0 sandwich entry by entry: `V̂^HC0ₐ꜀ = Σᵢ êᵢ² ((X'X)⁻¹Xᵢ)ₐ((X'X)⁻¹Xᵢ)꜀`. -/
theorem reg_covHC0_apply (X : Matrix m k ℝ) (y : m → ℝ) (a c : k) :
    Hansen.LeastSquaresRegression.covHC0 X y a c =
      ∑ i, olsResid X y i ^ 2 * (((Xᵀ * X)⁻¹ *ᵥ X i) a * ((Xᵀ * X)⁻¹ *ᵥ X i) c) := by
  classical
  have hG := Hansen.LeastSquaresRegression.cov_gram_inv_transpose X
  simp only [Hansen.LeastSquaresRegression.covHC0, Hansen.LeastSquaresRegression.covSandwich,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vecMulVec_apply, ← Matrix.mulVec_transpose, hG]

/-- Hansen, §10.29, p. 296: the wild bootstrap errors `e*ᵢ = êᵢξ*ᵢ` (auxiliary `ξ*ᵢ` with mean
zero and variance one) have `E*[e*ᵢ] = 0` and `E*[e*ᵢ²] = êᵢ²`. -/
theorem reg_wild_moments {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    (X : Matrix m k ℝ) (y : m → ℝ) (ξ : m → Ω' → ℝ) (h0 : ∀ i, ∫ ω, ξ i ω ∂Q = 0)
    (h1 : ∀ i, ∫ ω, ξ i ω ^ 2 ∂Q = 1) (i : m) :
    ∫ ω, olsResid X y i * ξ i ω ∂Q = 0 ∧ ∫ ω, (olsResid X y i * ξ i ω) ^ 2 ∂Q =
      olsResid X y i ^ 2 := by
  refine ⟨by rw [integral_const_mul, h0, mul_zero], ?_⟩
  simp_rw [mul_pow]
  rw [integral_const_mul, h1, mul_one]

/-- Hansen, §10.29, p. 296: the wild bootstrap reproduces the White estimator: with
`Y*ᵢ = Xᵢ'β̂ + êᵢξ*ᵢ`, `E ξ*ᵢξ*ⱼ = 1{i = j}`, the bootstrap least squares estimator satisfies
`E*[(β̂* − β̂)(β̂* − β̂)'] = (X'X)⁻¹(Σ XᵢXᵢ'êᵢ²)(X'X)⁻¹ = V̂^HC0` (Chapter 4, (4.36)). -/
theorem reg_wild_variance [DecidableEq m] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    (X : Matrix m k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : m → ℝ) (ξ : m → Ω' → ℝ)
    (hint : ∀ i j, Integrable (fun ω => ξ i ω * ξ j ω) Q)
    (hξ : ∀ i j, ∫ ω, ξ i ω * ξ j ω ∂Q = if i = j then 1 else 0) (a c : k) :
    ∫ ω, (olsCoef X (X *ᵥ olsCoef X y + fun i => olsResid X y i * ξ i ω) - olsCoef X y) a *
        (olsCoef X (X *ᵥ olsCoef X y + fun i => olsResid X y i * ξ i ω) - olsCoef X y) c ∂Q =
      Hansen.LeastSquaresRegression.covHC0 X y a c := by
  set v : m → k → ℝ := fun i => (Xᵀ * X)⁻¹ *ᵥ X i
  set e : m → ℝ := olsResid X y
  have hdiff : ∀ ω (d : k), (olsCoef X (X *ᵥ olsCoef X y + fun i => e i * ξ i ω) -
      olsCoef X y) d = ∑ i, e i * ξ i ω * v i d := fun ω d => by
    rw [reg_olsCoef_add X hX, add_sub_cancel_left, reg_mulVec_transpose_sum]
  simp_rw [hdiff, Finset.sum_mul_sum]
  have hterm : ∀ i j, ∫ ω, e i * ξ i ω * v i a * (e j * ξ j ω * v j c) ∂Q =
      if i = j then e i ^ 2 * (v i a * v i c) else 0 := fun i j => by
    have : (fun ω => e i * ξ i ω * v i a * (e j * ξ j ω * v j c)) =
        fun ω => (e i * v i a * e j * v j c) * (ξ i ω * ξ j ω) := by
      funext ω
      ring
    rw [this, integral_const_mul, hξ]
    split_ifs with hij
    · subst hij
      ring
    · ring
  have hint2 : ∀ i j, Integrable (fun ω => e i * ξ i ω * v i a * (e j * ξ j ω * v j c)) Q :=
    fun i j => ((hint i j).const_mul (e i * v i a * e j * v j c)).congr
      (ae_of_all _ fun ω => by dsimp only; ring)
  have hI : ∫ ω, ∑ i, ∑ j, e i * ξ i ω * v i a * (e j * ξ j ω * v j c) ∂Q =
      ∑ i, ∑ j, ∫ ω, e i * ξ i ω * v i a * (e j * ξ j ω * v j c) ∂Q := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint2 i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint2 i j
  rw [hI]
  simp_rw [hterm, Finset.sum_ite_eq, mem_univ, ite_true]
  rw [reg_covHC0_apply]

/-- Hansen, §10.29, p. 296: Rademacher auxiliary variables (`P[ξ = ±1] = 1/2`, F2's
`rademacher`) have `Eξ = 0`, `Eξ² = 1`, `Eξ³ = 0` and `Eξ⁴ = 1`. -/
theorem reg_rademacher_moments :
    ∫ x, x ∂Econometrics.Inequalities.rademacher = 0 ∧
      ∫ x, x ^ 2 ∂Econometrics.Inequalities.rademacher = 1 ∧
      ∫ x, x ^ 3 ∂Econometrics.Inequalities.rademacher = 0 ∧
      ∫ x, x ^ 4 ∂Econometrics.Inequalities.rademacher = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [Econometrics.Inequalities.rademacher_integral] <;> norm_num

/-- Hansen, §10.29, p. 296: Mammen's (1993) two-point law, `ξ = (1 + √5)/2` with probability
`(√5 − 1)/(2√5)` and `ξ = (1 − √5)/2` with probability `(√5 + 1)/(2√5)`. -/
noncomputable def mammen : Measure ℝ :=
  ENNReal.ofReal ((Real.sqrt 5 - 1) / (2 * Real.sqrt 5)) •
      Measure.dirac ((1 + Real.sqrt 5) / 2) +
    ENNReal.ofReal ((Real.sqrt 5 + 1) / (2 * Real.sqrt 5)) • Measure.dirac ((1 - Real.sqrt 5) / 2)

/-- Integrals against Mammen's law. -/
theorem reg_mammen_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂mammen = (Real.sqrt 5 - 1) / (2 * Real.sqrt 5) * f ((1 + Real.sqrt 5) / 2) +
      (Real.sqrt 5 + 1) / (2 * Real.sqrt 5) * f ((1 - Real.sqrt 5) / 2) := by
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp1 : 0 ≤ (Real.sqrt 5 - 1) / (2 * Real.sqrt 5) := by
    apply div_nonneg <;> linarith
  have hp2 : 0 ≤ (Real.sqrt 5 + 1) / (2 * Real.sqrt 5) := by
    apply div_nonneg <;> linarith
  rw [mammen, integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal hp1, ENNReal.toReal_ofReal hp2, smul_eq_mul,
    smul_eq_mul]
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- Hansen, §10.29, p. 296: Mammen's law is a probability law with `Eξ = 0`, `Eξ² = 1` and
`Eξ³ = 1`. -/
theorem reg_mammen_moments :
    mammen Set.univ = 1 ∧ ∫ x, x ∂mammen = 0 ∧ ∫ x, x ^ 2 ∂mammen = 1 ∧
      ∫ x, x ^ 3 ∂mammen = 1 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5 : (1 : ℝ) < Real.sqrt 5 := by nlinarith
  set r := Real.sqrt 5 with hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mammen, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by apply div_nonneg <;> linarith)
      (by apply div_nonneg <;> linarith), ← add_div,
      show r - 1 + (r + 1) = 2 * r by ring, div_self (by positivity), ENNReal.ofReal_one]
  · rw [reg_mammen_integral]
    field_simp
    ring
  · rw [reg_mammen_integral]
    have h : (r - 1) / (2 * r) * ((1 + r) / 2) ^ 2 + (r + 1) / (2 * r) * ((1 - r) / 2) ^ 2 =
        (r ^ 2 - 1) / 4 := by
      field_simp
      ring
    rw [h, hs]
    norm_num
  · rw [reg_mammen_integral]
    have h : (r - 1) / (2 * r) * ((1 + r) / 2) ^ 3 + (r + 1) / (2 * r) * ((1 - r) / 2) ^ 3 =
        (r ^ 2 - 1) / 4 := by
      field_simp
      ring
    rw [h, hs]
    norm_num

end Hansen.Resampling
