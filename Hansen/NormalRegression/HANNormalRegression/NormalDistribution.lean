/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.GaussianConditioning
import EMFSamplingDistributions.Noncentral
import EMFSamplingDistributions.StudentF
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Data.Nat.Factorial.DoubleFactorial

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
