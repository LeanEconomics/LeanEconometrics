import EMFSamplingDistributions.GaussianConditioning
import EMFSamplingDistributions.Noncentral
import EMFSamplingDistributions.StudentF
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import HAYFiniteSampleOLS.MaximumLikelihood
import HAYFiniteSampleOLS.NormalTheory
import HANLeastSquaresAlgebra.Residuals
import HANLeastSquaresAlgebra.Leverage
import HANLeastSquaresRegression.CovarianceEstimation
import HANLeastSquaresRegression.Moments
import HANLeastSquaresAlgebra.Partitioned
import HAYFiniteSampleOLS.CramerRao
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The normal distribution

Hansen, *Econometrics* (2022), §§5.2–5.4, pp. 138–142: the moments of the standard normal
(Theorem 5.1), affine maps of multivariate normals (Theorem 5.2), the properties listed in
Theorem 5.3, and the linear homoskedastic conditional mean of jointly normal variables (§5.4).

Proved here:
* **Theorem 5.1**: all integer moments of `Z ~ N(0, 1)` are finite (`theorem_5_1_1`), odd moments
  vanish (`theorem_5_1_2`), `E Z^{2m} = (2m − 1)!!` (`theorem_5_1_3`) and
  `E|Z|^r = 2^{r/2}Γ((r + 1)/2)/√π` (`theorem_5_1_4`, for every `r > −1`, which contains the
  book's `r > 0`);
* **Theorem 5.2** in the random-variable form `X ~ N(μ, Σ) ⇒ a + BX ~ N(a + Bμ, BΣB')`
  (`theorem_5_2`, from F3's `gq_affine`), and the items of **Theorem 5.3** whose statement form
  differs from the shared F3 theorems (`theorem_5_3_2`, `theorem_5_3_5`, `theorem_5_3_6`);
* **§5.4**: if `(X, Y)` is jointly normal with `Σ_XX` nonsingular, the projection error
  `e = Y − α − BX` is independent of `X` and normal with mean zero, `E[e | X] = 0` and
  `E[e eᵀ | X] = E[e eᵀ]` (a homoskedastic linear conditional mean) (`nd_sec_5_4`), with the
  bivariate instance `nd_sec_5_4_instance`.

The remaining items of Theorem 5.3 are the shared F3 theorems themselves (see the source map).
-/

namespace Hansen.NormalRegression

open MeasureTheory ProbabilityTheory Matrix WithLp Econometrics.SamplingDistributions
open scoped Nat

/-- The standard normal density is a function of `|x|`:
`φ(x) = (2π)^{-1/2} exp(−|x|²/2)`. -/
theorem nd_pdf_abs (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(|x| ^ 2) / 2) := by
  simp [gaussianPDFReal]

/-- The absolute moments of the standard normal as a half-line integral:
`E|Z|^r = 2(2π)^{-1/2} ∫₀^∞ x^r e^{−x²/2} dx`. -/
theorem nd_abs_moment_halfline (r : ℝ) :
    ∫ x, |x| ^ r ∂(gaussianReal 0 1) =
      2 * ((Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ x in Set.Ioi (0 : ℝ), x ^ r * Real.exp (-(1 / 2) * x ^ (2 : ℝ))) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : (fun x : ℝ => gaussianPDFReal 0 1 x • |x| ^ r) = fun x =>
      (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (t ^ r * Real.exp (-(1 / 2) * t ^ (2 : ℝ))))
        |x| := by
    funext x
    simp only [smul_eq_mul, nd_pdf_abs, Real.rpow_two]
    ring_nf
  have habs := integral_comp_abs (f := fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
    (t ^ r * Real.exp (-(1 / 2) * t ^ (2 : ℝ))))
  rw [h, habs, integral_const_mul]

/-- **Theorem 5.1.4** (Hansen, p. 139): for `Z ~ N(0, 1)` and every `r > −1` (in particular every
`r > 0`), `E|Z|^r = 2^{r/2} Γ((r + 1)/2) / √π`. -/
theorem theorem_5_1_4 {r : ℝ} (hr : -1 < r) :
    ∫ x, |x| ^ r ∂(gaussianReal 0 1) =
      2 ^ (r / 2) / Real.sqrt Real.pi * Real.Gamma ((r + 1) / 2) := by
  rw [nd_abs_moment_halfline, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hr (by norm_num)]
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf : ((1 : ℝ) / 2) ^ (-(r + 1) / 2) = 2 ^ (r / 2) * Real.sqrt 2 := by
    rw [one_div, Real.inv_rpow h2.le, ← Real.rpow_neg h2.le, Real.sqrt_eq_rpow,
      ← Real.rpow_add h2]
    ring_nf
  rw [hhalf, Real.sqrt_mul h2.le]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr h2
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  field_simp

/-- **Theorem 5.1.3** (Hansen, p. 139): for `Z ~ N(0, 1)` and every positive integer `m`,
`E Z^{2m} = (2m − 1)!! = (2m − 1)(2m − 3)⋯1` (also true for `m = 0`). -/
theorem theorem_5_1_3 (m : ℕ) :
    ∫ x, x ^ (2 * m) ∂(gaussianReal 0 1) = ((2 * m - 1 : ℕ)‼ : ℝ) := by
  have h : (fun x : ℝ => x ^ (2 * m)) = fun x => |x| ^ ((2 * m : ℕ) : ℝ) := by
    funext x
    rw [Real.rpow_natCast, pow_mul, pow_mul, sq_abs]
  rw [h, theorem_5_1_4 (by have := (Nat.cast_nonneg (2 * m) : (0 : ℝ) ≤ _); linarith)]
  have hG : ((2 * m : ℕ) + 1 : ℝ) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
  have hP : (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) = 2 ^ m := by
    rw [show (((2 * m : ℕ) : ℝ) / 2) = (m : ℕ) by push_cast; ring, Real.rpow_natCast]
  rw [hG, hP, Real.Gamma_nat_add_half]
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

/-- **Theorem 5.1.1** (Hansen, p. 139): all integer moments of `Z ~ N(0, 1)` are finite. -/
theorem theorem_5_1_1 (m : ℕ) : Integrable (fun x : ℝ => x ^ m) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (m : NNReal)).integrable_norm_pow'
  simp only [id] at h
  refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_pow]

/-- **Theorem 5.1.2** (Hansen, p. 139): all odd moments of `Z ~ N(0, 1)` are zero. -/
theorem theorem_5_1_2 (m : ℕ) : ∫ x, x ^ (2 * m + 1) ∂(gaussianReal 0 1) = 0 := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have h := integral_map (μ := gaussianReal 0 1) (f := fun x : ℝ => x ^ (2 * m + 1))
    (measurable_neg (G := ℝ)).aemeasurable (by fun_prop)
  rw [hmap] at h
  have hodd : (fun x : ℝ => (-x) ^ (2 * m + 1)) = fun x => -(x ^ (2 * m + 1)) := by
    funext x; rw [Odd.neg_pow ⟨m, rfl⟩]
  rw [hodd, integral_neg] at h
  linarith

/-- **Theorem 5.1** (Hansen, p. 139) for a random variable `Z ~ N(0, 1)`: integer moments are
finite, odd moments vanish, `E Z^{2m} = (2m − 1)!!`, and `E|Z|^r = 2^{r/2}Γ((r + 1)/2)/√π` for
`r > 0`. -/
theorem theorem_5_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    (∀ m : ℕ, Integrable (fun ω => Z ω ^ m) P) ∧
      (∀ m : ℕ, ∫ ω, Z ω ^ (2 * m + 1) ∂P = 0) ∧
      (∀ m : ℕ, 0 < m → ∫ ω, Z ω ^ (2 * m) ∂P = ((2 * m - 1 : ℕ)‼ : ℝ)) ∧
      ∀ r : ℝ, 0 < r → ∫ ω, |Z ω| ^ r ∂P = 2 ^ (r / 2) / Real.sqrt Real.pi *
        Real.Gamma ((r + 1) / 2) := by
  refine ⟨fun m => ?_, fun m => ?_, fun m _ => ?_, fun r hr => ?_⟩
  · exact hZ.integrable_comp (f := fun x : ℝ => x ^ m) (theorem_5_1_1 m)
  · rw [← theorem_5_1_2 m]
    exact hZ.integral_comp (f := fun x : ℝ => x ^ (2 * m + 1)) (by fun_prop)
  · rw [← theorem_5_1_3 m]
    exact hZ.integral_comp (f := fun x : ℝ => x ^ (2 * m)) (by fun_prop)
  · rw [← theorem_5_1_4 (by linarith)]
    exact hZ.integral_comp (f := fun x : ℝ => |x| ^ r)
      ((continuous_abs.rpow_const fun _ => Or.inr hr.le).aestronglyMeasurable)

/-! ### Theorems 5.2 and 5.3 -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Theorem 5.2** (Hansen, p. 141; = Theorem 5.3.3): if `X ~ N(μ, Σ)` and `Y = a + BX`, then
`Y ~ N(a + Bμ, BΣB')`. The random-variable form of F3's `gq_affine`. -/
theorem theorem_5_2 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian μ S) P) (a : EuclideanSpace ℝ κ) (B : Matrix κ ι ℝ) :
    HasLaw (fun ω => a + toLp 2 (B *ᵥ ofLp (X ω)))
      (multivariateGaussian (a + toLp 2 (B *ᵥ ofLp μ)) (B * S * Bᵀ)) P := by
  have hf : Measurable (fun x : EuclideanSpace ℝ ι => a + toLp 2 (B *ᵥ ofLp x)) :=
    (WithLp.measurable_toLp 2 _).comp (Continuous.measurable (by fun_prop)) |>.const_add _
  have hlaw := (hasLaw_map (P := multivariateGaussian μ S) hf.aemeasurable).comp hX
  rw [gq_affine μ hS a B] at hlaw
  exact hlaw

/-- **Theorem 5.3.2** (Hansen, p. 141): if `(X, Y)` is multivariate normal, `X` and `Y` are
independent if and only if they are uncorrelated (every `cov(Xᵢ, Yⱼ) = 0`). -/
theorem theorem_5_3_2 {ι κ : Type*} [Finite ι] [Finite κ] {X : Ω → EuclideanSpace ℝ ι}
    {Y : Ω → EuclideanSpace ℝ κ} (hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) P) :
    IndepFun X Y P ↔ ∀ i j, cov[fun ω => X ω i, fun ω => Y ω j; P] = 0 := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have := hXY.isProbabilityMeasure
  obtain ⟨hX2, hY2⟩ := gc_memLp hXY
  constructor
  · intro h i j
    exact (h.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i).continuous.measurable
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := κ) j).continuous.measurable).covariance_eq_zero
      (hX2 i) (hY2 j)
  · intro h
    have hq : HasGaussianLaw (fun ω => (fun i => X ω i, fun j => Y ω j)) P :=
      hXY.map_equiv ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℝ).prodCongr
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => ℝ))
    have hI := HasGaussianLaw.indepFun_of_covariance_eval (X := fun i ω => X ω i)
      (Y := fun j ω => Y ω j) hq h
    exact hI.comp (WithLp.measurable_toLp 2 _) (WithLp.measurable_toLp 2 _)

/-- **Theorem 5.3.4** (Hansen, p. 141): if `X ~ N(0, Iₖ)` then `X'X ~ χ²ₖ` (F3's `gq_normSq`, in
the inner-product form). -/
theorem theorem_5_3_4 {ι : Type*} [Fintype ι] [Nonempty ι] {X : Ω → EuclideanSpace ℝ ι}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ ι)) P) :
    HasLaw (fun ω => ofLp (X ω) ⬝ᵥ ofLp (X ω)) (chiSq (Fintype.card ι)) P := by
  refine (gq_normSq hX).congr (ae_of_all _ fun ω => ?_)
  change ofLp (X ω) ⬝ᵥ ofLp (X ω) = ‖X ω‖ ^ 2
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- **Theorem 5.3.5** (Hansen, p. 141): if `X ~ N(0, Σ)` with `Σ > 0` then
`X'Σ⁻¹X ~ χ²ₖ`, `k = dim X` (F3's `gq_mahalanobis` with `μ = 0`). -/
theorem theorem_5_3_5 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hX : HasLaw X (multivariateGaussian 0 S) P) :
    HasLaw (fun ω => ofLp (X ω) ⬝ᵥ (S⁻¹ *ᵥ ofLp (X ω))) (chiSq (Fintype.card ι)) P := by
  refine (gq_mahalanobis hS hX).congr (ae_of_all _ fun ω => ?_)
  simp

/-! ### §5.4 Joint normality and linear regression -/

/-- **Hansen, §5.4** (p. 142), joint normality and linear regression: let `(X, Y)` be jointly
normal with `Σ_XX` nonsingular, `B = Σ_YX Σ_XX⁻¹` and `α = μ_Y − Bμ_X`, and let
`e = Y − α − BX` be the best-linear-predictor error. Then `Y = α + BX + e`, `e` is independent of
`X`, `e ~ N(0, Σ_ee)`, `E[e | X] = 0` and `E[e eᵀ | X] = E[e eᵀ]`: a homoskedastic linear
conditional expectation model with a normal error independent of `X`. -/
theorem nd_sec_5_4 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) P) (hXX : IsUnit (gcCov X X P).det)
    (hXm : Measurable X) (hYm : Measurable Y) :
    (∀ ω, Y ω = (P[Y] - toLp 2 (gcCoef X Y P *ᵥ ofLp P[X])) + toLp 2 (gcCoef X Y P *ᵥ ofLp (X ω))
      + (gcResid X Y P ω - P[gcResid X Y P])) ∧
    IndepFun X (fun ω => gcResid X Y P ω - P[gcResid X Y P]) P ∧
    HasLaw (fun ω => gcResid X Y P ω - P[gcResid X Y P])
      (multivariateGaussian 0 (gcCov (gcResid X Y P) (gcResid X Y P) P)) P ∧
    (∀ j, P[fun ω => (gcResid X Y P ω - P[gcResid X Y P]) j |
      MeasurableSpace.comap X inferInstance] =ᵐ[P] fun _ => 0) ∧
    ∀ j l, P[fun ω => (gcResid X Y P ω - P[gcResid X Y P]) j *
        (gcResid X Y P ω - P[gcResid X Y P]) l | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun _ => ∫ ω, (gcResid X Y P ω - P[gcResid X Y P]) j *
        (gcResid X Y P ω - P[gcResid X Y P]) l ∂P := by
  have := hXY.isProbabilityMeasure
  set R := gcResid X Y P with hRdef
  set m := P[R] with hmdef
  set L := (Matrix.toEuclideanLin (gcCoef X Y P)).toContinuousLinearMap
  have hL : ∀ x, L x = toLp 2 (gcCoef X Y P *ᵥ ofLp x) := fun x => rfl
  have hRm : Measurable R := hYm.sub (L.measurable.comp hXm)
  have hW := (gc_hasGaussianLaw_resid hXY).snd
  have hRi : Integrable R P := hW.integrable
  have hem : Measurable (fun ω => R ω - m) := hRm.sub_const m
  have hind : IndepFun X (fun ω => R ω - m) P :=
    (gc_indep hXY hXX).comp measurable_id (measurable_id.sub_const m)
  have hindep : Indep (MeasurableSpace.comap (fun ω => R ω - m) inferInstance)
      (MeasurableSpace.comap X inferInstance) P := ((IndepFun_iff_Indep _ _ P).1 hind).symm
  have hcond : ∀ g : EuclideanSpace ℝ κ → ℝ, Measurable g →
      P[fun ω => g (R ω - m) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun _ => ∫ ω, g (R ω - m) ∂P := fun g hg =>
    condExp_indep_eq hem.comap_le hXm.comap_le
      ((hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable) hindep
  have hlaw : HasLaw (fun ω => R ω - m) (multivariateGaussian 0 (gcCov R R P)) P := by
    have hS := gc_cov_posSemidef (P := P) (U := R) fun j =>
      (hW.map (EuclideanSpace.proj (𝕜 := ℝ) (ι := κ) j)).memLp_two
    refine ⟨hem.aemeasurable, ?_⟩
    have hcomp : (fun ω => R ω - m) = (fun w => w + (-m)) ∘ R := by
      funext ω; simp [sub_eq_add_neg]
    rw [hcomp, ← Measure.map_map (measurable_add_const _) hRm, gc_resid_law hXY,
      gc_map_add_const _ _ hS, ← hmdef, add_neg_cancel]
  refine ⟨fun ω => ?_, hind, hlaw, fun j => ?_, fun j l => ?_⟩
  · simp only [hmdef, hRdef]
    rw [gc_resid_mean hXY]
    simp only [gcResid]
    abel
  · refine (hcond (fun w => w j)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := κ) j).continuous.measurable).trans
      (ae_of_all _ fun _ => ?_)
    have h1 : ∫ ω, (R ω - m) j ∂P = (∫ ω, (R ω - m) ∂P) j :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := κ) j).integral_comp_comm (hRi.sub (integrable_const m))
    simp only
    rw [h1, integral_sub hRi (integrable_const m), integral_const, probReal_univ, one_smul,
      ← hmdef, sub_self]
    rfl
  · exact hcond (fun w => w j * w l)
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := κ) j).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := κ) l).continuous).measurable)

/-- Non-vacuity of `nd_sec_5_4`: two independent standard normal vectors `(X, Y)` form a jointly
normal pair with `Σ_XX = I` nonsingular. -/
theorem nd_sec_5_4_instance {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] :
    HasGaussianLaw (fun ω : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => (ω.1, ω.2))
        ((multivariateGaussian 0 (1 : Matrix ι ι ℝ)).prod (multivariateGaussian 0 1)) ∧
      gcCov (fun ω : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => ω.1)
        (fun ω => ω.1) ((multivariateGaussian 0 (1 : Matrix ι ι ℝ)).prod
          (multivariateGaussian 0 (1 : Matrix κ κ ℝ))) = 1 ∧
      Measurable (fun ω : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => ω.1) ∧
      Measurable (fun ω : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => ω.2) := by
  refine ⟨IsGaussian.hasGaussianLaw_id, ?_, measurable_fst, measurable_snd⟩
  ext i j
  simp only [gcCov, of_apply]
  have h := covariance_map (μ := (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).prod
      (multivariateGaussian 0 (1 : Matrix κ κ ℝ))) (Z := Prod.fst)
    (X := fun x : EuclideanSpace ℝ ι => x i) (Y := fun x : EuclideanSpace ℝ ι => x j)
    (by fun_prop) (by fun_prop) measurable_fst.aemeasurable
  rw [Measure.map_fst_prod, measure_univ, one_smul,
    covariance_eval_multivariateGaussian PosSemidef.one] at h
  exact h.symm

end Hansen.NormalRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The normal regression model and its likelihood

Hansen, *Econometrics* (2022), §5.5, pp. 142–144: the normal regression model (5.1), its
likelihood and log-likelihood (5.2), the maximum likelihood estimator (5.3), the first-order
conditions (5.4)–(5.5), `β̂_mle = β̂_ols`, `σ̂²_mle = σ̂²`, and the maximised log-likelihood
(5.6). Exercise 5.4 is in `Exercises`.

As in Hayashi's Chapter 1 and Hansen's Chapter 4 projects, the model is stated conditionally on a
fixed regressor matrix `X` (`n × k`, `X'X` nonsingular): `Y = Xβ + e` with `e ~ N(0, Iₙσ²)`.
The log-likelihood is Hayashi's `logLik` (with `γ = σ²`), and the maximisation is Hayashi's
Proposition 1.5 (`prop_1_5`); this module adds the density-product form of `Lₙ` and the
statements in Hansen's notation.

Departure: the maximiser (5.3) exists only when the residual vector is nonzero; with a perfect fit
`ê = 0` the log-likelihood is unbounded above (`lik_unbounded_of_resid_zero`). Under the normal
regression model with `n > k` this happens with probability zero (`lik_resid_pos_ae`).
-/

namespace Hansen.NormalRegression

open Matrix MeasureTheory ProbabilityTheory WithLp Hayashi.FiniteSampleOLS
  Hansen.LeastSquaresAlgebra Econometrics.MatrixAlgebra Econometrics.SamplingDistributions

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

omit [DecidableEq k] in
/-- `SSE(β) = Σᵢ (Yᵢ − Xᵢ'β)²`. -/
theorem lik_ssr_sum (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) :
    ssr X y β = ∑ i, (y i - X i ⬝ᵥ β) ^ 2 := by
  simp only [ssr, dotProduct, Pi.sub_apply, mulVec, sq]

omit [DecidableEq k] in
/-- Hansen, p. 143: the conditional density of `(Y₁, …, Yₙ)` given `(X₁, …, Xₙ)` in the normal
regression model is the product of the `N(Xᵢ'β, σ²)` densities,
`∏ᵢ f(yᵢ | xᵢ) = (2πσ²)^{−n/2} exp(−(2σ²)⁻¹ Σᵢ (yᵢ − xᵢ'β)²) = Lₙ(β, σ²)`. -/
theorem lik_density_product (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) {σ2 : ℝ}
    (hσ : 0 < σ2) :
    ∏ i, gaussianPDFReal (X i ⬝ᵥ β) σ2.toNNReal (y i) =
      (2 * Real.pi * σ2) ^ (-(Fintype.card n : ℝ) / 2) *
        Real.exp (-(∑ i, (y i - X i ⬝ᵥ β) ^ 2) / (2 * σ2)) := by
  have hv : ((σ2.toNNReal : NNReal) : ℝ) = σ2 := Real.coe_toNNReal _ hσ.le
  have hc : 0 < 2 * Real.pi * σ2 := by positivity
  have hfac : ∀ i, gaussianPDFReal (X i ⬝ᵥ β) σ2.toNNReal (y i) =
      (2 * Real.pi * σ2) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(y i - X i ⬝ᵥ β) ^ 2 / (2 * σ2)) := by
    intro i
    rw [gaussianPDFReal, hv, Real.sqrt_eq_rpow, ← Real.rpow_neg hc.le]
    ring_nf
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  congr 1
  · congr 1
    ring
  · rw [← Finset.sum_div, Finset.sum_neg_distrib]

omit [DecidableEq k] in
/-- Hansen, (5.2), p. 143: the log-likelihood
`ℓₙ(β, σ²) = log Lₙ(β, σ²) = −(n/2) log(2πσ²) − (2σ²)⁻¹ Σᵢ (Yᵢ − Xᵢ'β)²`, which is Hayashi's
`logLik` with `γ = σ²`. -/
theorem eq_5_2 (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    Real.log (∏ i, gaussianPDFReal (X i ⬝ᵥ β) σ2.toNNReal (y i)) =
        -(Fintype.card n / 2) * Real.log (2 * Real.pi * σ2) -
          1 / (2 * σ2) * ∑ i, (y i - X i ⬝ᵥ β) ^ 2 ∧
      -(Fintype.card n / 2) * Real.log (2 * Real.pi * σ2) -
          1 / (2 * σ2) * ∑ i, (y i - X i ⬝ᵥ β) ^ 2 = logLik X y β σ2 := by
  have hc : 0 < 2 * Real.pi * σ2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [lik_density_product X y β hσ, Real.log_mul (Real.rpow_pos_of_pos hc _).ne'
      (Real.exp_pos _).ne', Real.log_rpow hc, Real.log_exp]
    ring
  · rw [logLik, lik_ssr_sum, Real.log_mul (by positivity) hσ.ne']
    ring

/-- `σ̂² = ê'ê/n`. -/
theorem lik_sigmaHat2_eq (X : Matrix n k ℝ) (y : n → ℝ) :
    sigmaHat2 X y = olsResid X y ⬝ᵥ olsResid X y / Fintype.card n := by
  rw [sigmaHat2, inv_mul_eq_div]

/-- Hansen, (5.3), p. 143, with the conclusions of p. 143: if the residual vector is nonzero, the
log-likelihood is maximised over `β ∈ ℝᵏ`, `σ² > 0` at `(β̂_mle, σ̂²_mle) = (β̂_ols, σ̂²)`, and this
maximiser is unique; so `β̂_mle = β̂_ols = (X'X)⁻¹X'Y` and `σ̂²_mle = n⁻¹Σ êᵢ² = σ̂²` ((3.26)).
Corollary of Hayashi's `prop_1_5`. -/
theorem eq_5_3 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    (∀ β σ2, 0 < σ2 → logLik X y β σ2 ≤ logLik X y (olsCoef X y) (sigmaHat2 X y)) ∧
      ∀ β σ2, 0 < σ2 → logLik X y β σ2 = logLik X y (olsCoef X y) (sigmaHat2 X y) →
        β = olsCoef X y ∧ σ2 = sigmaHat2 X y := by
  rw [lik_sigmaHat2_eq]
  exact prop_1_5 X hX y hS

/-- Hansen, (5.4)–(5.5), p. 143: the first-order conditions. At `(β̂, σ̂²)` the derivative of
`ℓₙ` in every direction `d` of `β` is `σ̂⁻² Σᵢ (Xᵢ'd)(Yᵢ − Xᵢ'β̂) = 0`, and the derivative in `σ²`
is `−n/(2σ̂²) + (2σ̂⁴)⁻¹ Σᵢ (Yᵢ − Xᵢ'β̂)² = 0` (Hayashi's `eq_1_5_13a`, `eq_1_5_13b`,
`review_1_5_5`). -/
theorem eq_5_4_5_5 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) (d : k → ℝ) :
    HasDerivAt (fun t : ℝ => logLik X y (olsCoef X y + t • d) (sigmaHat2 X y)) 0 0 ∧
      HasDerivAt (fun g : ℝ => logLik X y (olsCoef X y) g) 0 (sigmaHat2 X y) := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < sigmaHat2 X y := by rw [lik_sigmaHat2_eq]; positivity
  obtain ⟨h1, h2⟩ := review_1_5_5 X hX y hS
  rw [← lik_sigmaHat2_eq] at h1 h2
  refine ⟨?_, ?_⟩
  · refine (eq_1_5_13a X y (olsCoef X y) d (sigmaHat2 X y)).congr_deriv ?_
    rw [show y - X *ᵥ olsCoef X y = olsResid X y from rfl, (eq_1_2_3 X hX y).2]
    simp
  · exact (eq_1_5_13b X y (olsCoef X y) hpos).congr_deriv h2

/-- Hansen, (5.6), p. 144: the maximised log-likelihood is
`ℓₙ(β̂_mle, σ̂²_mle) = −(n/2) log(2πσ̂²_mle) − n/2`. -/
theorem eq_5_6 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ)
    (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    logLik X y (olsCoef X y) (sigmaHat2 X y) =
      -(Fintype.card n / 2) * Real.log (2 * Real.pi * sigmaHat2 X y) - Fintype.card n / 2 := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < sigmaHat2 X y := by rw [lik_sigmaHat2_eq]; positivity
  rw [logLik, Real.log_mul (by positivity) hpos.ne', show ssr X y (olsCoef X y) =
    olsResid X y ⬝ᵥ olsResid X y from rfl, lik_sigmaHat2_eq]
  field_simp
  ring

omit [DecidableEq k] in
/-- Departure from (5.3): with a perfect fit (`ê = 0`, `SSE(β̂) = 0`) the log-likelihood is
unbounded above in `σ² > 0`, so no maximiser exists. -/
theorem lik_unbounded_of_resid_zero [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ)
    (h0 : ssr X y β = 0) (M : ℝ) : ∃ σ2, 0 < σ2 ∧ M < logLik X y β σ2 := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set c := -(Fintype.card n / 2 : ℝ) * Real.log (2 * Real.pi)
  refine ⟨Real.exp (-(2 / Fintype.card n) * (|M| + |c| + 1)), Real.exp_pos _, ?_⟩
  rw [logLik, h0, Real.log_exp, zero_div, sub_zero]
  have : -(Fintype.card n / 2 : ℝ) * (-(2 / Fintype.card n) * (|M| + |c| + 1)) =
      |M| + |c| + 1 := by field_simp
  have hM := le_abs_self M
  have hc := neg_abs_le c
  change M < c - (Fintype.card n / 2 : ℝ) * (-(2 / Fintype.card n) * (|M| + |c| + 1))
  linarith

/-- In the normal regression model with `n > k`, the residual vector is nonzero almost surely
(`ê'ê/σ² ~ χ²_{n−k}` has no atom at zero), so the maximiser (5.3) exists almost surely. -/
theorem lik_resid_pos_ae [DecidableEq n] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) :
    ∀ᵐ ω ∂P, 0 < olsResid X (X *ᵥ β + ofLp (ε ω)) ⬝ᵥ olsResid X (X *ᵥ β + ofLp (ε ω)) := by
  have hpos := (normal_q_chiSq hσ hε X hX hnk β).ae_iff (p := fun x => 0 < x)
    (measurableSet_Ioi.mem)
  have hae := hpos.mpr (chisq_ae_pos _)
  filter_upwards [hae] with ω hω
  have h2 : 0 < σ ^ 2 := by positivity
  have := mul_pos hω h2
  rwa [div_mul_cancel₀ _ h2.ne'] at this

end Hansen.NormalRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The information bound for normal regression

Hansen, *Econometrics* (2022), §5.14, p. 153: the likelihood scores, the information matrix
(5.20), the Cramér–Rao lower bound `𝓘⁻¹ = diag(σ²(X'X)⁻¹, 2σ⁴/n)`, and the comparison of
`var[s²] = 2σ⁴/(n − k)` with the bound `2σ⁴/n`.

The scores and the information matrix are Hayashi's (1.5.13) and (1.5.15) (`eq_1_5_13a`,
`eq_1_5_13b`, `eq_1_5_15`), the bound is Hayashi's (1.5.16) (`eq_1_5_16`), and the Cramér–Rao
inequalities themselves are Hayashi's `prop_1_6` (for `β`) and `cr_sigma2_bound` (for `σ²`).
This module states Hansen's forms of the scores and corrects (5.20).

Correction: (5.20) prints the lower-right entry of the information matrix as `2σ⁴/n`; it is
`n/(2σ⁴)` (`eq_5_20`); the printed entry is false whenever `n ≠ 2σ⁴` (`eq_5_20_printed_false`).
The printed inverse `𝓘⁻¹` and the conclusions drawn from it are correct.
-/

namespace Hansen.NormalRegression

open Matrix MeasureTheory ProbabilityTheory WithLp Hayashi.FiniteSampleOLS

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

omit [DecidableEq n] [DecidableEq k] in
/-- Hansen, p. 153, the likelihood scores at the true parameter (`Y = Xβ + e`): in every direction
`d` of `β`, `∂ℓₙ/∂β = σ⁻² Σᵢ Xᵢeᵢ` (as `σ⁻²(X'e)'d`), and
`∂ℓₙ/∂σ² = −n/(2σ²) + (2σ⁴)⁻¹ Σᵢ (Yᵢ − Xᵢ'β)² = (2σ⁴)⁻¹ Σᵢ (eᵢ² − σ²)`. -/
theorem ib_scores (X : Matrix n k ℝ) (β d : k → ℝ) (e : n → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    HasDerivAt (fun t : ℝ => logLik X (X *ᵥ β + e) (β + t • d) σ2)
        (σ2⁻¹ * ((Xᵀ *ᵥ e) ⬝ᵥ d)) 0 ∧
      HasDerivAt (fun g : ℝ => logLik X (X *ᵥ β + e) β g)
        ((2 * σ2 ^ 2)⁻¹ * ∑ i, (e i ^ 2 - σ2)) σ2 := by
  refine ⟨?_, ?_⟩
  · have h := eq_1_5_13a X (X *ᵥ β + e) β d σ2
    rwa [add_sub_cancel_left] at h
  · refine (eq_1_5_13b X (X *ᵥ β + e) β hσ).congr_deriv ?_
    rw [ssr, add_sub_cancel_left, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    simp only [dotProduct, ← sq]
    field_simp
    ring

omit [Fintype k] [DecidableEq k] in
/-- Hansen, (5.20), p. 153 (corrected; Exercise 5.11): in the normal regression model the
scores have mean zero and the information matrix
`𝓘 = var[(∂ℓ/∂β, ∂ℓ/∂σ²) | X]` is `diag(X'X/σ², n/(2σ⁴))`: `E[s_β s_β'] = X'X/σ²`,
`E[s_β s_σ²] = 0`, `E[s_σ²²] = n/(2σ⁴)`. The book prints the lower-right entry as `2σ⁴/n`.
Corollary of Hayashi's (1.5.15) (`eq_1_5_15`). -/
theorem eq_5_20 [Nonempty n] {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ) :
    (∀ j, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j ∂P = 0) ∧ ∫ ω, scoreGamma n σ (ofLp (ε ω)) ∂P = 0 ∧
    (∀ j l, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P =
      ((σ ^ 2)⁻¹ • (Xᵀ * X)) j l) ∧
    (∀ j, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreGamma n σ (ofLp (ε ω)) ∂P = 0) ∧
    ∫ ω, scoreGamma n σ (ofLp (ε ω)) ^ 2 ∂P = Fintype.card n / (2 * σ ^ 4) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := eq_1_5_15 hσ hε X
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [h5]
  ring

/-- Hansen, (5.20), p. 153, as printed, is false: the lower-right entry of the information matrix
is `n/(2σ⁴)`, which differs from the printed `2σ⁴/n` whenever `n ≠ 2σ⁴` (for instance `n = 1`,
`σ = 1`). -/
theorem eq_5_20_printed_false [Nonempty n] {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P)
    (hne : (Fintype.card n : ℝ) ≠ 2 * σ ^ 4) :
    ∫ ω, scoreGamma n σ (ofLp (ε ω)) ^ 2 ∂P ≠ 2 * σ ^ 4 / Fintype.card n := by
  rw [(eq_5_20 hσ hε (0 : Matrix n Unit ℝ)).2.2.2.2]
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hs : 0 < 2 * σ ^ 4 := by positivity
  intro h
  rw [div_eq_div_iff hs.ne' hm.ne'] at h
  have h' : ((Fintype.card n : ℝ) - 2 * σ ^ 4) * ((Fintype.card n : ℝ) + 2 * σ ^ 4) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact hne (by linarith)
  · linarith

/-- The hypotheses of `eq_5_20_printed_false` are satisfiable: with `n = 1` and `σ = 1`,
`n = 1 ≠ 2 = 2σ⁴`, and `e ~ N(0, 1)` is the identity on `(ℝ¹, N(0, 1))`. -/
theorem eq_5_20_printed_false_instance :
    HasLaw (fun x : EuclideanSpace ℝ (Fin 1) => x)
        (multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
      (Fintype.card (Fin 1) : ℝ) ≠ 2 * (1 : ℝ) ^ 4 :=
  ⟨HasLaw.id, by norm_num⟩

end Hansen.NormalRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises

Hansen, *Econometrics* (2022), §5.15, Exercises 5.1–5.12, pp. 153–154. All twelve exercises are
analytic. Exercises 5.1–5.3 and 5.8 are corollaries of the shared F3 layer, 5.11 of (5.20)
(`eq_5_20`), and 5.12 of Hayashi's Review Question 1.4.7 and `cr_s2_not_attained`; the others
are proved here from the chapter's theorems.

Departures: Exercise 5.8 is proved for a law with a density symmetric about zero, as stated, by
reducing it to F3's `quantile_cdf_neg`; Exercise 5.9 holds for strictly increasing `g` and fails as
printed for weakly increasing `g` (`exercise_5_9`, `exercise_5_9_printed_false`); Exercise 5.11 is
the corrected (5.20).
-/

namespace Hansen.NormalRegression

open Matrix MeasureTheory ProbabilityTheory WithLp Hayashi.FiniteSampleOLS
  Hansen.LeastSquaresAlgebra Hansen.LeastSquaresRegression Econometrics.MatrixAlgebra
  Econometrics.SamplingDistributions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
variable {k₁ q : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype q] [DecidableEq q]

/-- Hansen, Exercise 5.1, p. 153: if `Q ~ χ²_r` then `E[Q] = r` and `var[Q] = 2r` (F3's
`chisq_mean_variance`). -/
theorem exercise_5_1 {Q : Ω → ℝ} {r : ℕ} (hr : 0 < r) (hQ : HasLaw Q (chiSq r) P) :
    P[Q] = (r : ℝ) ∧ Var[Q; P] = 2 * r := by
  obtain ⟨h1, h2⟩ := chisq_mean_variance hr
  exact ⟨hQ.integral_eq.trans h1, hQ.variance_eq.trans h2⟩

/-- Hansen, Exercise 5.2, p. 153: if `e ~ N(0, Iₙσ²)` and `H'H = Iₙ` then
`u = H'e ~ N(0, Iₙσ²)` (F3's `gq_orthogonal_scaled`). -/
theorem exercise_5_2 {e : Ω → EuclideanSpace ℝ n} {σ : ℝ}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (H : Matrix n n ℝ)
    (hH : Hᵀ * H = 1) :
    HasLaw (fun ω => toLp 2 (Hᵀ *ᵥ ofLp (e ω)))
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P :=
  gq_orthogonal_scaled he H hH

/-- Hansen, Exercise 5.3, p. 153: if `e ~ N(0, Σ)` and `Σ = AA'` (with `A` invertible) then
`u = A⁻¹e ~ N(0, Iₙ)` (F3's `gq_whitening`). -/
theorem exercise_5_3 {e : Ω → EuclideanSpace ℝ n} {A : Matrix n n ℝ} (hA : IsUnit A.det)
    (he : HasLaw e (multivariateGaussian 0 (A * Aᵀ)) P) :
    HasLaw (fun ω => toLp 2 (A⁻¹ *ᵥ ofLp (e ω))) (multivariateGaussian 0 (1 : Matrix n n ℝ)) P := by
  rw [multivariateGaussian_zero_one]
  exact gq_whitening hA he

/-- Hansen, Exercise 5.4, p. 153: `argmax_{θ ∈ Θ} ℓₙ(θ) = argmax_{θ ∈ Θ} Lₙ(θ)` for a positive
likelihood `Lₙ` and `ℓₙ = log Lₙ` (the logarithm is strictly increasing). -/
theorem exercise_5_4 {Θ : Type*} (L : Θ → ℝ) (hL : ∀ θ, 0 < L θ) :
    {θ | ∀ θ', Real.log (L θ') ≤ Real.log (L θ)} = {θ | ∀ θ', L θ' ≤ L θ} := by
  ext θ
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun θ' => Real.log_le_log_iff (hL θ') (hL θ)

/-- Hansen, Exercise 5.5, p. 153: in the normal regression model the fitted values satisfy
`Ŷᵢ | X ~ N(Xᵢ'β, σ²hᵢᵢ)`, `hᵢᵢ` the leverage (3.40). -/
theorem exercise_5_5 {σ : ℝ} {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (i : n) :
    HasLaw (fun ω => fitted X (X *ᵥ β + ofLp (ε ω)) i)
      (gaussianReal (X i ⬝ᵥ β) (σ ^ 2 * leverage X i).toNNReal) P := by
  have hS : (σ ^ 2 • (Xᵀ * X)⁻¹).PosSemidef :=
    ((alg_gram_posDef_iff X).mpr hX).inv.posSemidef.smul (sq_nonneg σ)
  set B : Matrix Unit k ℝ := Matrix.of fun _ j => X i j
  have hB := theorem_5_2 hS (theorem_5_4 hε X hX β) 0 B
  have hS' : (B * (σ ^ 2 • (Xᵀ * X)⁻¹) * Bᵀ).PosSemidef := hS.mul_mul_conjTranspose_same B
  have h := (measurePreserving_eval_multivariateGaussian hS' (i := ())).comp_hasLaw hB
  have hlaw : gaussianReal ((0 + toLp 2 (B *ᵥ ofLp (toLp 2 β))) ())
      ((B * (σ ^ 2 • (Xᵀ * X)⁻¹) * Bᵀ) () ()).toNNReal =
      gaussianReal (X i ⬝ᵥ β) (σ ^ 2 * leverage X i).toNNReal := by
    have hm : (0 + toLp 2 (B *ᵥ ofLp (toLp 2 β))) () = X i ⬝ᵥ β := by
      simp [B, mulVec, dotProduct]
    have hv : (B * (σ ^ 2 • (Xᵀ * X)⁻¹) * Bᵀ) () () = σ ^ 2 * leverage X i := by
      simp only [B, leverage, mul_apply, transpose_apply, of_apply, Matrix.smul_apply,
        smul_eq_mul, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hm, hv]
  rw [hlaw] at h
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp [Function.comp, fitted, B, mulVec, dotProduct]

/-- Hansen, Exercise 5.6, p. 153: in the normal regression model the leave-one-out prediction
errors `ẽᵢ` and the standardized residuals `ēᵢ` are independent of `β̂` (when every `hᵢᵢ < 1`, so
that `ẽᵢ = (1 − hᵢᵢ)⁻¹êᵢ`, (3.45); `ē` is a function of `ê` by (4.29)). -/
theorem exercise_5_6 {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (hlt : ∀ i, leverage X i < 1) :
    IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
        (fun ω i => looResid X (X *ᵥ β + ofLp (ε ω)) i) P ∧
      IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
        (fun ω i => stdResid X (X *ᵥ β + ofLp (ε ω)) i) P := by
  have hI := (theorem_5_6 hσ hε X hX β).2
  refine ⟨?_, ?_⟩
  · have e1 : (fun ω i => looResid X (X *ᵥ β + ofLp (ε ω)) i) =
        (fun (e : n → ℝ) i => (1 - leverage X i)⁻¹ * e i) ∘
          fun ω => olsResid X (X *ᵥ β + ofLp (ε ω)) := by
      funext ω i
      exact (theorem_3_7 X hX _ i (hlt i)).2
    rw [e1]
    exact hI.comp measurable_id (by fun_prop)
  · exact hI.comp measurable_id
      (by fun_prop : Measurable fun (e : n → ℝ) i => (Real.sqrt (1 - leverage X i))⁻¹ * e i)

/-- Hansen, Exercise 5.7, p. 154: in the normal regression model the robust covariance matrix
estimators `V̂^HC0`, `V̂^HC1`, `V̂^HC2`, `V̂^HC3` are independent of `β̂` (entrywise). -/
theorem exercise_5_7 {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (a b : k) :
    IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
        (fun ω => covHC0 X (X *ᵥ β + ofLp (ε ω)) a b) P ∧
      IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
        (fun ω => covHC1 X (X *ᵥ β + ofLp (ε ω)) a b) P ∧
      IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
        (fun ω => covHC2 X (X *ᵥ β + ofLp (ε ω)) a b) P ∧
      IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))
        (fun ω => covHC3 X (X *ᵥ β + ofLp (ε ω)) a b) P := by
  have h0 := dist_covSandwich_indep hσ hε X hX β (fun _ => 1) a b
  simp only [one_mul] at h0
  refine ⟨h0, ?_, dist_covSandwich_indep hσ hε X hX β _ a b,
    dist_covSandwich_indep hσ hε X hX β _ a b⟩
  exact h0.comp measurable_id (measurable_const_mul
    ((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - Fintype.card k)))

/-- Hansen, Exercise 5.8, p. 154: if `X` has a density `f` symmetric about zero
(`f(−x) = f(x)`), its distribution function satisfies `F(−u) = 1 − F(u)`. (This includes the
standard normal and the student `t`.) -/
theorem exercise_5_8 (f : ℝ → ENNReal) (hf : Measurable f) (hsym : ∀ x, f (-x) = f x)
    [IsProbabilityMeasure (volume.withDensity f)] (u : ℝ) :
    cdf (volume.withDensity f) (-u) = 1 - cdf (volume.withDensity f) u := by
  refine quantile_cdf_neg _ (fun x => withDensity_absolutelyContinuous _ _
    (Real.volume_singleton)) ?_ u
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage hs hf
  simp only [hsym] at h
  exact h

/-- Hansen, Exercise 5.9, p. 154 (corrected): if `g` is strictly increasing then
`θ = g(β) ∈ [g(L), g(U)]` exactly when `β ∈ [L, U]`, so `P[θ ∈ Ĉ_θ] = P[β ∈ Ĉ_β]`. -/
theorem exercise_5_9 {g : ℝ → ℝ} (hg : StrictMono g) (L U : Ω → ℝ) (b : ℝ) :
    P.real {ω | g (L ω) ≤ g b ∧ g b ≤ g (U ω)} = P.real {ω | L ω ≤ b ∧ b ≤ U ω} := by
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, hg.le_iff_le]

/-- Hansen, Exercise 5.9, p. 154, as printed ("`g` monotonically increasing") is false: for the
constant (weakly increasing) `g = 0`, `L = U = 1` and `β = 0`, the transformed interval always
covers `θ` while the original never covers `β`. -/
theorem exercise_5_9_printed_false :
    ∃ g : ℝ → ℝ, Monotone g ∧ ∃ L U b : ℝ,
      (Measure.dirac ()).real {_ω : Unit | g L ≤ g b ∧ g b ≤ g U} ≠
        (Measure.dirac ()).real {_ω : Unit | L ≤ b ∧ b ≤ U} := by
  refine ⟨fun _ => 0, monotone_const, 1, 1, 0, ?_⟩
  norm_num

/-- Hansen, Exercise 5.9, p. 154 (second part): a confidence interval for `σ`. With `c₁`, `c₂`
the `α/2` and `1 − α/2` quantiles of `χ²_{n−k}`, the interval
`[√((n − k)s²/c₂), √((n − k)s²/c₁)]` (the square root of (5.12)) has coverage `1 − α`. -/
theorem exercise_5_9_sigma {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | Real.sqrt (((Fintype.card n : ℝ) - Fintype.card k) *
          olsS2 X (X *ᵥ β + ofLp (ε ω)) /
            quantile (cdf (chiSq (Fintype.card n - Fintype.card k))) (1 - α / 2)) ≤ σ ∧
        σ ≤ Real.sqrt (((Fintype.card n : ℝ) - Fintype.card k) * olsS2 X (X *ᵥ β + ofLp (ε ω)) /
          quantile (cdf (chiSq (Fintype.card n - Fintype.card k))) (α / 2))} = 1 - α := by
  have hm : 0 < Fintype.card n - Fintype.card k := by omega
  have hc₁ := dist_chiSq_quantile_pos hm (τ := α / 2) (by linarith) (by linarith)
  have hd : (0 : ℝ) ≤ (Fintype.card n : ℝ) - Fintype.card k :=
    sub_nonneg.mpr (by exact_mod_cast hnk.le)
  rw [← theorem_5_11 hσ hε X hX hnk β hα0 hα1]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  have hb : 0 ≤ ((Fintype.card n : ℝ) - Fintype.card k) * olsS2 X (X *ᵥ β + ofLp (ε ω)) /
      quantile (cdf (chiSq (Fintype.card n - Fintype.card k))) (α / 2) :=
    div_nonneg (mul_nonneg hd (div_nonneg (alg_dot_self_nonneg _) hd)) hc₁.le
  rw [Real.sqrt_le_left hσ.le, Real.le_sqrt hσ.le hb]

omit [DecidableEq n] in
/-- Hansen, Exercise 5.10, p. 154: the test "reject `H₀` if `LR ≥ c₁`" and the test "reject `H₀`
if `F ≥ c₂`" make the same decision for every sample when `c₂ = (exp(c₁/n) − 1)(n − k)/q`
(whenever both residual vectors are nonzero and `n > k`). Since the two rejection regions
coincide, the two tests are the same test: they have the same size and the same power. -/
theorem exercise_5_10 [Nonempty n] [Nonempty q] (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n q ℝ)
    (y : n → ℝ) (hS : 0 < olsResid (fromCols X₁ X₂) y ⬝ᵥ olsResid (fromCols X₁ X₂) y)
    (hS₁ : 0 < olsResid X₁ y ⬝ᵥ olsResid X₁ y)
    (hnk : Fintype.card (k₁ ⊕ q) < Fintype.card n) (c₁ : ℝ) :
    c₁ ≤ lrStat X₁ X₂ y ↔
      (Real.exp (c₁ / Fintype.card n) - 1) * ((Fintype.card n : ℝ) - Fintype.card (k₁ ⊕ q)) /
        Fintype.card q ≤ fStat X₁ X₂ y := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h1 : 0 < sigmaHat2 (fromCols X₁ X₂) y := by rw [lik_sigmaHat2_eq]; positivity
  have h2 : 0 < sigmaHat2 X₁ y := by rw [lik_sigmaHat2_eq]; positivity
  exact lr_lr_ge_iff h2 h1 hm (by exact_mod_cast Fintype.card_pos)
    (sub_pos.mpr (by exact_mod_cast hnk))

omit [Fintype k] [DecidableEq k] in
/-- Hansen, Exercise 5.11, p. 154: the information matrix (5.20), corrected:
`𝓘 = diag(X'X/σ², n/(2σ⁴))` (the same statement as `eq_5_20`). -/
theorem exercise_5_11 [Nonempty n] {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ) :
    (∀ j l, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P =
      ((σ ^ 2)⁻¹ • (Xᵀ * X)) j l) ∧
    (∀ j, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreGamma n σ (ofLp (ε ω)) ∂P = 0) ∧
    ∫ ω, scoreGamma n σ (ofLp (ε ω)) ^ 2 ∂P = Fintype.card n / (2 * σ ^ 4) :=
  let h := eq_5_20 hσ hε X
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Hansen, Exercise 5.12, p. 154: in the normal regression model (`n > k ≥ 1`) the unbiased
variance estimator `s²` has (a) `var[s²] = 2σ⁴/(n − k)`, which is (b) strictly larger than the
Cramér–Rao lower bound `2σ⁴/n` for `σ²` (Hayashi's `review_1_4_7` and `cr_s2_not_attained`). -/
theorem exercise_5_12 [Nonempty k] {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) :
    Var[fun ω => olsS2 X (X *ᵥ β + ofLp (ε ω)); P] =
        2 * σ ^ 4 / ((Fintype.card n : ℝ) - Fintype.card k) ∧
      2 * σ ^ 4 / Fintype.card n < Var[fun ω => olsS2 X (X *ᵥ β + ofLp (ε ω)); P] := by
  refine ⟨review_1_4_7 hσ hε X hX hnk β, ?_⟩
  have h := cr_s2_not_attained hσ hε X hX hnk β
  rwa [show (σ ^ 2) ^ 2 = σ ^ 4 by ring] at h

end Hansen.NormalRegression

set_option linter.style.longLine false
#print axioms Hansen.NormalRegression.nd_pdf_abs
#print axioms Hansen.NormalRegression.nd_abs_moment_halfline
#print axioms Hansen.NormalRegression.theorem_5_1_4
#print axioms Hansen.NormalRegression.theorem_5_1_3
#print axioms Hansen.NormalRegression.theorem_5_1_1
#print axioms Hansen.NormalRegression.theorem_5_1_2
#print axioms Hansen.NormalRegression.theorem_5_1
#print axioms Hansen.NormalRegression.theorem_5_2
#print axioms Hansen.NormalRegression.theorem_5_3_2
#print axioms Hansen.NormalRegression.theorem_5_3_4
#print axioms Hansen.NormalRegression.theorem_5_3_5
#print axioms Hansen.NormalRegression.nd_sec_5_4
#print axioms Hansen.NormalRegression.nd_sec_5_4_instance
#print axioms Hansen.NormalRegression.lik_ssr_sum
#print axioms Hansen.NormalRegression.lik_density_product
#print axioms Hansen.NormalRegression.eq_5_2
#print axioms Hansen.NormalRegression.lik_sigmaHat2_eq
#print axioms Hansen.NormalRegression.eq_5_3
#print axioms Hansen.NormalRegression.eq_5_4_5_5
#print axioms Hansen.NormalRegression.eq_5_6
#print axioms Hansen.NormalRegression.lik_unbounded_of_resid_zero
#print axioms Hansen.NormalRegression.lik_resid_pos_ae
#print axioms Hansen.NormalRegression.nr_instance
#print axioms Hansen.NormalRegression.theorem_5_4
#print axioms Hansen.NormalRegression.eq_5_7
#print axioms Hansen.NormalRegression.theorem_5_6
#print axioms Hansen.NormalRegression.theorem_5_7
#print axioms Hansen.NormalRegression.tStat
#print axioms Hansen.NormalRegression.dist_tStat_eq
#print axioms Hansen.NormalRegression.theorem_5_8
#print axioms Hansen.NormalRegression.dist_stdErr_pos_ae
#print axioms Hansen.NormalRegression.dist_studentT_Icc
#print axioms Hansen.NormalRegression.eq_5_9
#print axioms Hansen.NormalRegression.theorem_5_9
#print axioms Hansen.NormalRegression.dist_chiSq_quantile_pos
#print axioms Hansen.NormalRegression.theorem_5_11
#print axioms Hansen.NormalRegression.theorem_5_12
#print axioms Hansen.NormalRegression.dist_pvalue_lt_iff
#print axioms Hansen.NormalRegression.dist_covSandwich_continuous
#print axioms Hansen.NormalRegression.dist_covSandwich_indep
#print axioms Hansen.NormalRegression.lr_fromCols_mul_sel
#print axioms Hansen.NormalRegression.lr_proj_mul
#print axioms Hansen.NormalRegression.lr_annDiff
#print axioms Hansen.NormalRegression.lr_null_mean
#print axioms Hansen.NormalRegression.lrStat
#print axioms Hansen.NormalRegression.fStat
#print axioms Hansen.NormalRegression.eq_5_18
#print axioms Hansen.NormalRegression.lr_lr_ge_iff
#print axioms Hansen.NormalRegression.theorem_5_13
#print axioms Hansen.NormalRegression.lr_fDist_critical
#print axioms Hansen.NormalRegression.lr_pvalue_lt_iff
#print axioms Hansen.NormalRegression.ib_scores
#print axioms Hansen.NormalRegression.eq_5_20
#print axioms Hansen.NormalRegression.eq_5_20_printed_false
#print axioms Hansen.NormalRegression.eq_5_20_printed_false_instance
#print axioms Hansen.NormalRegression.exercise_5_1
#print axioms Hansen.NormalRegression.exercise_5_2
#print axioms Hansen.NormalRegression.exercise_5_3
#print axioms Hansen.NormalRegression.exercise_5_4
#print axioms Hansen.NormalRegression.exercise_5_5
#print axioms Hansen.NormalRegression.exercise_5_6
#print axioms Hansen.NormalRegression.exercise_5_7
#print axioms Hansen.NormalRegression.exercise_5_8
#print axioms Hansen.NormalRegression.exercise_5_9
#print axioms Hansen.NormalRegression.exercise_5_9_printed_false
#print axioms Hansen.NormalRegression.exercise_5_9_sigma
#print axioms Hansen.NormalRegression.exercise_5_10
#print axioms Hansen.NormalRegression.exercise_5_11
#print axioms Hansen.NormalRegression.exercise_5_12
