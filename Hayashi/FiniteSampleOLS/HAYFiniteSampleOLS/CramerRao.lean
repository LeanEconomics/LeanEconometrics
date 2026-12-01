/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.NormalTheory
import HAYFiniteSampleOLS.MaximumLikelihood

/-!
# The Cramér–Rao bound and the information matrix of the normal regression

Hayashi, *Econometrics* (2000), §1.5, pp. 49–53: the Cramér–Rao inequality (stated without proof
on p. 50, citing Amemiya 1985), the score having mean zero (Review Question 1.5.1), the
information matrix (1.5.15) and the information matrix equality for the regression model (Review
Question 1.5.4), the Cramér–Rao bound (1.5.16), **Proposition 1.6** (`b` is the best unbiased
estimator) and the remark that `s²` does not attain the bound `2σ⁴/n`.

The Cramér–Rao inequality is **proved** here, under explicit regularity conditions. Its core is
the covariance inequality `cramer_rao_cov`: if the score `s` has mean zero, `E[ss'] = I(θ)` is
positive definite and `E[θ̂s'] = I_m`, then `Var(θ̂) − I(θ)⁻¹ ≥ 0`. The regularity conditions of
Hayashi's statement are the interchanges of differentiation and integration that produce these
identities; `cramer_rao` states them in likelihood-ratio form (the law at `θ + te_l` has density
`f_l(t, ·)` with respect to the law at `θ`): `t ↦ ∫ f_l(t, ·)` and `t ↦ ∫ θ̂_j f_l(t, ·)` are
differentiable at `0` with derivatives `∫ s_l` and `∫ θ̂_j s_l`. For the normal regression the
regularity condition for `β` is stated directly as the interchange for `t ↦ E[β̂(X(β + te_l) + ε)]`
(`prop_1_6`); `b` satisfies it (`cr_ols_regular`), so the theorem is not vacuous.

Proved:
* covariance matrices are positive semidefinite (`cr_varMat_posSemidef`);
* `cramer_rao_cov`, `cramer_rao`, `review_1_5_1` (the score has mean zero) and a two-point
  instance in which every hypothesis holds and the bound is attained (`cr_instance`);
* for `ε ~ N(0, σ²Iₙ)`: odd functions of `ε` have mean zero (`cr_odd_integral`); the information
  matrix (1.5.15) and the information matrix equality (`eq_1_5_15`, `review_1_5_4`); its inverse
  (1.5.16) (`eq_1_5_16`);
* **Proposition 1.6**: every unbiased estimator of `β` satisfying the regularity condition has
  `Var(β̂) − Var(b) ≥ 0` (`prop_1_6`);
* the bound `2σ⁴/n` for unbiased estimators of `σ²` (`cr_sigma2_bound`, with the instance
  `ε'ε/n`, `cr_sigma2_instance`), and `Var(s²) = 2σ⁴/(n − K) > 2σ⁴/n` (`cr_s2_not_attained`).

The remark (p. 52, citing Rao 1973) that no unbiased estimator of `σ²` has variance below
`2σ⁴/(n − K)` needs completeness of the normal family (Lehmann–Scheffé) and is not formalised.
-/

namespace Hayashi.FiniteSampleOLS

open Matrix MeasureTheory ProbabilityTheory WithLp Econometrics.MatrixAlgebra
  Econometrics.SamplingDistributions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A covariance matrix is positive semidefinite: `a'Var(u)a = Var(a'u) ≥ 0`. -/
theorem cr_varMat_posSemidef {k : Type*} [Finite k] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → k → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P) : (varMat P u).PosSemidef := by
  have := Fintype.ofFinite k
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [conjTranspose_apply, star_trivial, varMat, crossCov, of_apply]
    exact covariance_comm _ _
  · have hS : MemLp (fun ω => ∑ i, x i * u ω i) 2 P :=
      memLp_finsetSum _ fun i _ => (hu i).const_mul (x i)
    have hcov : cov[fun ω => ∑ i, x i * u ω i, fun ω => ∑ i, x i * u ω i; P] =
        ∑ i, ∑ j, x i * (x j * cov[fun ω => u ω i, fun ω => u ω j; P]) := by
      rw [covariance_fun_sum_fun_sum (X := fun i ω => x i * u ω i)
        (Y := fun i ω => x i * u ω i) (fun i => (hu i).const_mul _) (fun i => (hu i).const_mul _)]
      simp only [covariance_const_mul_left, covariance_const_mul_right]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hnn : 0 ≤ cov[fun ω => ∑ i, x i * u ω i, fun ω => ∑ i, x i * u ω i; P] := by
      rw [covariance_self hS.aestronglyMeasurable.aemeasurable]
      exact variance_nonneg _ _
    rw [hcov] at hnn
    simp only [star_trivial, dotProduct, mulVec, varMat, crossCov, of_apply, Finset.mul_sum]
    exact hnn.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

/-- The **Cramér–Rao inequality in covariance form** (the core of Hayashi's p. 50 statement): let
the score `s` and the estimator `θ̂` have finite second moments, with `E(s) = 0`,
`E(θ̂s') = I_m` and information `I(θ) = E(ss')` positive definite. Then
`Var(θ̂) − I(θ)⁻¹` is positive semidefinite. -/
theorem cramer_rao_cov {m : Type*} [Fintype m] [DecidableEq m] {P : Measure Ω}
    [IsProbabilityMeasure P] {T s : Ω → m → ℝ} (hT : ∀ j, MemLp (fun ω => T ω j) 2 P)
    (hs : ∀ j, MemLp (fun ω => s ω j) 2 P) (hs0 : ∀ l, ∫ ω, s ω l ∂P = 0)
    (hTs : ∀ j l, ∫ ω, T ω j * s ω l ∂P = (1 : Matrix m m ℝ) j l)
    (hJ : (Matrix.of fun i j => ∫ ω, s ω i * s ω j ∂P).PosDef) :
    (varMat P T - (Matrix.of fun i j => ∫ ω, s ω i * s ω j ∂P)⁻¹).PosSemidef := by
  set J := Matrix.of fun i j => ∫ ω, s ω i * s ω j ∂P with hJdef
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ.det_pos.ne'
  have hJt : Jᵀ = J := hJ.isHermitian.eq
  have hJit : J⁻¹ᵀ = J⁻¹ := by rw [transpose_nonsing_inv, hJt]
  have hVs : varMat P s = J := by
    ext i j
    simp only [varMat, crossCov, of_apply, hJdef]
    rw [covariance_eq_sub (hs i) (hs j), hs0 i, hs0 j, mul_zero, sub_zero]
    rfl
  have hCTs : crossCov P T s = 1 := by
    ext i j
    simp only [crossCov, of_apply]
    rw [covariance_eq_sub (hT i) (hs j), hs0 j, mul_zero, sub_zero, ← hTs i j]
    rfl
  have hCsT : crossCov P s T = 1 := by
    ext i j
    simp only [crossCov, of_apply]
    rw [covariance_comm]
    exact congrFun (congrFun hCTs j) i |>.trans (by simp [one_apply, eq_comm])
  have hpsd := cr_varMat_posSemidef (u := fun ω => T ω + (-J⁻¹) *ᵥ s ω) (P := P) fun j => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (hT j).add (memLp_finsetSum _ fun i _ => (hs i).const_mul _)
  rw [moments_varMat_add hT hs, hCTs, hCsT, hVs, transpose_neg, hJit] at hpsd
  convert hpsd using 1
  have e : -J⁻¹ * J * -J⁻¹ = J⁻¹ := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, nonsing_inv_mul _ hJu,
      Matrix.one_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, e]
  abel

/-- Hayashi, Review Question 1.5.1, p. 53 (use of regularity conditions): along a direction in
the parameter space, let `f t` be the density of the model at `θ + t·e` (with respect to a fixed
measure `ν`), positive at `t = 0`, differentiable in `t` with derivative `∂f`, integrating to one
for every `t`, and let differentiation and integration be interchangeable at `0`. Then the score
`∂ log f/∂t = ∂f/f` has expectation zero: `∫ (∂f/f)·f dν = 0`. -/
theorem review_1_5_1 {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) (f : ℝ → Z → ℝ)
    (df : Z → ℝ) (hpos : ∀ z, 0 < f 0 z) (hf : ∀ z, HasDerivAt (fun t => f t z) (df z) 0)
    (hdens : ∀ t, ∫ z, f t z ∂ν = 1)
    (hint : HasDerivAt (fun t => ∫ z, f t z ∂ν) (∫ z, df z ∂ν) 0) :
    (∀ z, HasDerivAt (fun t => Real.log (f t z)) (df z / f 0 z) 0) ∧
      ∫ z, df z / f 0 z * f 0 z ∂ν = 0 := by
  refine ⟨fun z => (hf z).log (hpos z).ne', ?_⟩
  have h1 : (fun z => df z / f 0 z * f 0 z) = df := funext fun z => by
    rw [div_mul_cancel₀ _ (hpos z).ne']
  have hc : HasDerivAt (fun t => ∫ z, f t z ∂ν) 0 0 := by
    simp_rw [hdens]; exact hasDerivAt_const _ _
  rw [h1]
  exact hint.unique hc

/-- The **Cramér–Rao inequality** (Hayashi, p. 50, stated there without proof), proved under
explicit regularity conditions. Let `P` be the law of the data at the true parameter `θ ∈ ℝᵐ` and,
for each coordinate direction `l`, let `f l t` be the density (likelihood ratio) of the law at
`θ + t·e_l` with respect to `P`, so `∫ f l t dP = 1`. The score is `s_l = ∂f l t/∂t` at `t = 0`.
Regularity: `t ↦ ∫ f l t dP` and `t ↦ ∫ θ̂_j f l t dP` are differentiable at `0` with
derivatives `∫ s_l dP` and `∫ θ̂_j s_l dP` (interchange of `∂` and `∫`). If `θ̂` is unbiased,
`∫ θ̂_j f l t dP = θ_j + t·δ_jl`, and the information `I(θ) = E(ss')` is positive definite, then
`Var(θ̂) ≥ I(θ)⁻¹`. -/
theorem cramer_rao {m : Type*} [Fintype m] [DecidableEq m] {P : Measure Ω}
    [IsProbabilityMeasure P] (θ : m → ℝ) (T : Ω → m → ℝ) (f : m → ℝ → Ω → ℝ) (s : Ω → m → ℝ)
    (hT : ∀ j, MemLp (fun ω => T ω j) 2 P) (hs : ∀ j, MemLp (fun ω => s ω j) 2 P)
    (hdens : ∀ l t, ∫ ω, f l t ω ∂P = 1)
    (hunb : ∀ j l t, ∫ ω, T ω j * f l t ω ∂P = θ j + t * (1 : Matrix m m ℝ) j l)
    (hreg1 : ∀ l, HasDerivAt (fun t => ∫ ω, f l t ω ∂P) (∫ ω, s ω l ∂P) 0)
    (hreg2 : ∀ j l, HasDerivAt (fun t => ∫ ω, T ω j * f l t ω ∂P) (∫ ω, T ω j * s ω l ∂P) 0)
    (hJ : (Matrix.of fun i j => ∫ ω, s ω i * s ω j ∂P).PosDef) :
    (varMat P T - (Matrix.of fun i j => ∫ ω, s ω i * s ω j ∂P)⁻¹).PosSemidef := by
  refine cramer_rao_cov hT hs (fun l => ?_) (fun j l => ?_) hJ
  · have hc : HasDerivAt (fun t => ∫ ω, f l t ω ∂P) 0 0 := by
      simp_rw [hdens]; exact hasDerivAt_const _ _
    exact (hreg1 l).unique hc
  · have hc : HasDerivAt (fun t => ∫ ω, T ω j * f l t ω ∂P) ((1 : Matrix m m ℝ) j l) 0 := by
      simp_rw [hunb]
      exact ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _ |>.congr_deriv (by simp)
    exact (hreg2 j l).unique hc

/-- The clamp `max (min z 1) (−1)`, equal to `z` at `z = ±1`. -/
noncomputable def crClamp (z : ℝ) : ℝ := max (min z 1) (-1)

/-- The clamp is measurable and bounded by `1`. -/
theorem cr_clamp_props : Measurable crClamp ∧ ∀ z, |crClamp z| ≤ 1 := by
  refine ⟨by unfold crClamp; fun_prop, fun z => ?_⟩
  rw [abs_le]
  unfold crClamp
  constructor
  · exact le_max_right _ _
  · exact max_le (min_le_right _ _) (by norm_num)

/-- Bounded measurable functions are square integrable for the two-point law. -/
theorem cr_twoPoint_memLp {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ z, |g z| ≤ C) :
    MemLp g 2 glsTwoPoint := by
  have := (gls_ex7b_printed_false).1
  exact MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun z => by simpa using hC z)

/-- **Non-vacuity of the Cramér–Rao theorem**: the Bernoulli model `P_θ(Y = 1) = θ` at
`θ = 1/2`, written on the two-point law of `±1` (`Y = 1` at `z = 1`), with likelihood ratios
`f(t, z) = 1 + 2tz`, score `s = 2z`, information `4`, and the unbiased estimator
`θ̂ = (1 + z)/2`, satisfies every hypothesis of `cramer_rao`, and attains the bound:
`Var(θ̂) = 1/4 = I(θ)⁻¹`. The same density family satisfies the hypotheses of Review
Question 1.5.1. -/
theorem cr_instance :
    IsProbabilityMeasure glsTwoPoint ∧
    (∀ t, ∫ z, (1 + t * (2 * crClamp z)) ∂glsTwoPoint = 1) ∧
    (∀ t, ∫ z, (1 + crClamp z) / 2 * (1 + t * (2 * crClamp z)) ∂glsTwoPoint = 1 / 2 + t * 1) ∧
    HasDerivAt (fun t => ∫ z, (1 + t * (2 * crClamp z)) ∂glsTwoPoint)
      (∫ z, 2 * crClamp z ∂glsTwoPoint) 0 ∧
    HasDerivAt (fun t => ∫ z, (1 + crClamp z) / 2 * (1 + t * (2 * crClamp z)) ∂glsTwoPoint)
      (∫ z, (1 + crClamp z) / 2 * (2 * crClamp z) ∂glsTwoPoint) 0 ∧
    ∫ z, (2 * crClamp z) * (2 * crClamp z) ∂glsTwoPoint = 4 ∧
    Var[fun z => (1 + crClamp z) / 2; glsTwoPoint] = 4⁻¹ := by
  have h1 : crClamp 1 = 1 := by norm_num [crClamp]
  have h2 : crClamp (-1) = -1 := by norm_num [crClamp]
  have hd : ∀ t, ∫ z, (1 + t * (2 * crClamp z)) ∂glsTwoPoint = 1 := fun t => by
    rw [gls_twoPoint_integral, h1, h2]; ring
  have hu : ∀ t, ∫ z, (1 + crClamp z) / 2 * (1 + t * (2 * crClamp z)) ∂glsTwoPoint =
      1 / 2 + t * 1 := fun t => by rw [gls_twoPoint_integral, h1, h2]; ring
  refine ⟨(gls_ex7b_printed_false).1, hd, hu, ?_, ?_, ?_, ?_⟩
  · simp_rw [hd]
    rw [gls_twoPoint_integral, h1, h2]
    convert hasDerivAt_const (0 : ℝ) (1 : ℝ) using 1
    norm_num
  · simp_rw [hu]
    rw [gls_twoPoint_integral, h1, h2]
    convert ((hasDerivAt_id (0 : ℝ)).mul_const (1 : ℝ)).const_add (1 / 2 : ℝ) using 1
    all_goals norm_num
  · rw [gls_twoPoint_integral, h1, h2]; norm_num
  · have := (gls_ex7b_printed_false).1
    rw [variance_eq_integral (by unfold crClamp; fun_prop), gls_twoPoint_integral,
      gls_twoPoint_integral, h1, h2]
    norm_num

/-- `cramer_rao` applied to the two-point Bernoulli instance (`m = Unit`): all its hypotheses hold
(so the theorem is not vacuous). -/
theorem cr_instance_apply :
    Matrix.PosSemidef (varMat glsTwoPoint (fun z (_ : Unit) => (1 + crClamp z) / 2) -
      (Matrix.of fun (_ _ : Unit) => ∫ z, (2 * crClamp z) * (2 * crClamp z) ∂glsTwoPoint)⁻¹) := by
  have := (gls_ex7b_printed_false).1
  obtain ⟨hmeas, hbd⟩ := cr_clamp_props
  obtain ⟨-, hd, hu, hr1, hr2, hJ4, -⟩ := cr_instance
  refine cramer_rao (θ := fun _ => 1 / 2) (f := fun _ t z => 1 + t * (2 * crClamp z))
    (s := fun z _ => 2 * crClamp z) _ (fun _ => ?_) (fun _ => ?_) (fun _ t => hd t)
    (fun _ _ t => by simpa [one_apply] using hu t) (fun _ => hr1) (fun _ _ => hr2) ?_
  · exact cr_twoPoint_memLp ((hmeas.const_add 1).div_const 2) 1 fun z => by
      have := hbd z; rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
  · exact cr_twoPoint_memLp (hmeas.const_mul 2) 2 fun z => by
      have := hbd z; rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
  · have : (Matrix.of fun (_ _ : Unit) => ∫ z, (2 * crClamp z) * (2 * crClamp z) ∂glsTwoPoint) =
        (4 : ℝ) • (1 : Matrix Unit Unit ℝ) := by
      ext i j; simp [hJ4]
    rw [this]
    exact PosDef.one.smul (by norm_num)

/-! ### The normal regression model -/

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- Under Assumption 1.5 for a fixed `X` (`ε ~ N(0, σ²Iₙ)`, `σ > 0`), the error satisfies
Assumptions 1.2 and 1.4 (`ErrorMoments` with `V = I`), (1.4.1). -/
theorem cr_errorMoments {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) :
    ErrorMoments n P (fun ω => ofLp (ε ω)) (σ ^ 2) 1 := by
  have hG := moments_gaussian (pow_pos hσ 2) (PosDef.one (n := n))
  refine ⟨fun i => ?_, fun i => ?_, ?_, pow_pos hσ 2, PosDef.one⟩
  · exact hε.memLp_comp (hG.memLp i)
  · have h := hε.integral_comp (f := fun x : EuclideanSpace ℝ n => x i)
      (Continuous.aestronglyMeasurable (by fun_prop))
    rw [← hG.mean_zero i]
    exact h
  · ext i j
    have h := hε.covariance_fun_comp (f := fun x : EuclideanSpace ℝ n => x i)
      (g := fun x : EuclideanSpace ℝ n => x j) (by fun_prop) (by fun_prop)
    have h2 := congrFun (congrFun hG.var_eq i) j
    simp only [varMat, crossCov, of_apply] at h2 ⊢
    rw [← h2]
    exact h

/-- `E[(a'ε)(c'ε)] = σ²·a'c` under Assumptions 1.2 and 1.4. -/
theorem cr_E_dot_dot {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → n → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments n P ε σ2 1) (a c : n → ℝ) :
    ∫ ω, (a ⬝ᵥ ε ω) * (c ⬝ᵥ ε ω) ∂P = σ2 * (a ⬝ᵥ c) := by
  have h := moments_quadForm hε (vecMulVec a c)
  have e : ∀ v : n → ℝ, v ⬝ᵥ (vecMulVec a c *ᵥ v) = (a ⬝ᵥ v) * (c ⬝ᵥ v) := fun v => by
    simp only [dotProduct, mulVec, vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e, Matrix.mul_one, trace, diag, vecMulVec_apply] at h
  rw [h]
  rfl

/-- Odd functions of a centred Gaussian vector have mean zero: if `ε ~ N(0, S)` and
`g(−x) = −g(x)`, then `E g(ε) = 0` (used for the third moments in (1.5.15)). -/
theorem cr_odd_integral {P : Measure Ω} {S : Matrix n n ℝ} (hS : S.PosSemidef)
    {ε : Ω → EuclideanSpace ℝ n} (hε : HasLaw ε (multivariateGaussian 0 S) P)
    {g : EuclideanSpace ℝ n → ℝ} (hg : Measurable g) (hodd : ∀ x, g (-x) = -g x) :
    ∫ ω, g (ε ω) ∂P = 0 := by
  have hsym : (multivariateGaussian 0 S).map (fun x => -x) = multivariateGaussian 0 S := by
    have h := gq_affine (0 : EuclideanSpace ℝ n) hS (0 : EuclideanSpace ℝ n) (-1)
    have hf : (fun x : EuclideanSpace ℝ n => (0 : EuclideanSpace ℝ n) +
        toLp 2 ((-1 : Matrix n n ℝ) *ᵥ ofLp x)) = fun x => -x := by
      funext x; simp [Matrix.neg_mulVec]
    rw [hf] at h
    rw [h]
    simp
  have h1 := hε.integral_comp (f := g) hg.aestronglyMeasurable
  have h2 : ∫ x, g x ∂(multivariateGaussian 0 S) = -∫ x, g x ∂(multivariateGaussian 0 S) := by
    conv_lhs => rw [← hsym]
    rw [integral_map measurable_neg.aemeasurable hg.aestronglyMeasurable]
    simp_rw [hodd]
    exact integral_neg _
  have h3 : ∫ x, g x ∂(multivariateGaussian 0 S) = 0 := by linarith
  rw [← h3]
  exact h1

/-- The first two moments of `χ²(k)`: `E X = k`, `E X² = k(k + 2)`, with integrability. -/
theorem cr_chisq_moments {m : ℕ} (hm : 0 < m) :
    Integrable id (chiSq m) ∧ Integrable (fun x => x ^ 2) (chiSq m) ∧
      ∫ x, x ∂(chiSq m) = m ∧ ∫ x, x ^ 2 ∂(chiSq m) = m * (m + 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := chisq_gamma_moments (a := (m : ℝ) / 2) (r := 1 / 2)
    (by positivity) (by norm_num)
  refine ⟨h1, h2, by rw [chiSq, h3]; ring, by rw [chiSq, h4]; ring⟩

/-- Hayashi, (1.5.13a), p. 51, at the true parameter (`y − Xβ = ε`, `γ = σ²`): the `β`-score
`X'ε/σ²`. -/
noncomputable def scoreBeta (X : Matrix n k ℝ) (σ : ℝ) (e : n → ℝ) : k → ℝ :=
  (σ ^ 2)⁻¹ • (Xᵀ *ᵥ e)

variable (n) in
/-- Hayashi, (1.5.13b), p. 51, at the true parameter: the `σ²`-score
`−n/(2σ²) + ε'ε/(2σ⁴)`. -/
noncomputable def scoreGamma (σ : ℝ) (e : n → ℝ) : ℝ :=
  -(Fintype.card n / (2 * σ ^ 2)) + e ⬝ᵥ e / (2 * (σ ^ 2) ^ 2)

/-- `W = ε'ε/σ² ~ χ²(n)` under Assumption 1.5. -/
theorem cr_W_chiSq [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) :
    HasLaw (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2) (chiSq (Fintype.card n)) P := by
  have h := gq_quadForm_scaled hσ hε (A := 1) isHermitian_one (Matrix.mul_one 1)
    (by rw [rank_one]; exact Fintype.card_pos)
  rw [rank_one] at h
  simpa using h

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, (1.5.15), p. 51: under Assumptions 1.1–1.5 the score has mean zero and the
information matrix is block diagonal, `E(ss') = diag(X'X/σ², n/(2σ⁴))`: `E[s_β s_β'] = X'X/σ²`,
`E[s_β s_γ] = 0` (third moments of the normal vanish), `E[s_γ²] = n/(2σ⁴)`. -/
theorem eq_1_5_15 [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ) :
    (∀ j, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j ∂P = 0) ∧ ∫ ω, scoreGamma n σ (ofLp (ε ω)) ∂P = 0 ∧
    (∀ j l, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P =
      ((σ ^ 2)⁻¹ • (Xᵀ * X)) j l) ∧
    (∀ j, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreGamma n σ (ofLp (ε ω)) ∂P = 0) ∧
    ∫ ω, scoreGamma n σ (ofLp (ε ω)) ^ 2 ∂P = Fintype.card n / (2 * (σ ^ 2) ^ 2) := by
  have hP := hε.isProbabilityMeasure
  have hEM := cr_errorMoments hσ hε
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hcol : ∀ (e : n → ℝ) j, (Xᵀ *ᵥ e) j = (fun a => X a j) ⬝ᵥ e := fun e j => rfl
  have hW := cr_W_chiSq hσ hε
  obtain ⟨hi1, hi2, he1, he2⟩ := cr_chisq_moments (m := Fintype.card n) Fintype.card_pos
  have hg : ∀ e : n → ℝ, scoreGamma n σ e =
      (e ⬝ᵥ e / σ ^ 2 - Fintype.card n) / (2 * σ ^ 2) := fun e => by
    rw [scoreGamma]; field_simp; ring
  have hEW : ∫ ω, ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2 ∂P = Fintype.card n := by
    rw [← he1]; exact hW.integral_comp (f := id) aestronglyMeasurable_id
  have hIW : Integrable (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2) P :=
    hW.integrable_comp (f := id) hi1
  refine ⟨fun j => ?_, ?_, fun j l => ?_, fun j => ?_, ?_⟩
  · simp only [scoreBeta, Pi.smul_apply, smul_eq_mul, hcol]
    rw [integral_const_mul]
    have := congrFun (moments_meanVec_affine (fun i => (hEM.memLp i).integrable one_le_two) 0
      (Matrix.of fun (_ : Unit) a => X a j)) ()
    simp only [meanVec, zero_add] at this
    simp only [mulVec, of_apply] at this
    rw [this, show (meanVec P fun ω => ofLp (ε ω)) = 0 from funext hEM.mean_zero]
    simp
  · simp_rw [hg]
    rw [integral_div, integral_sub hIW (integrable_const _), hEW]
    simp
  · simp only [scoreBeta, Pi.smul_apply, smul_eq_mul, hcol]
    rw [show (fun ω => (σ ^ 2)⁻¹ * ((fun a => X a j) ⬝ᵥ ofLp (ε ω)) *
        ((σ ^ 2)⁻¹ * ((fun a => X a l) ⬝ᵥ ofLp (ε ω)))) = fun ω => ((σ ^ 2)⁻¹ * (σ ^ 2)⁻¹) *
        (((fun a => X a j) ⬝ᵥ ofLp (ε ω)) * ((fun a => X a l) ⬝ᵥ ofLp (ε ω))) by
      funext ω; ring, integral_const_mul, cr_E_dot_dot hEM]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_apply, transpose_apply, dotProduct]
    field_simp
  · have hc1 : Continuous fun x : EuclideanSpace ℝ n => (Xᵀ *ᵥ ofLp x) j := by
      simp only [mulVec, dotProduct, transpose_apply]
      exact continuous_finsetSum _ fun a _ => continuous_const.mul
        ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _))
    have hc2 : Continuous fun x : EuclideanSpace ℝ n => ofLp x ⬝ᵥ ofLp x := by
      simp only [dotProduct]
      exact continuous_finsetSum _ fun a _ =>
        ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).mul
          ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _))
    have hmeas : Measurable fun x : EuclideanSpace ℝ n =>
        scoreBeta X σ (ofLp x) j * scoreGamma n σ (ofLp x) :=
      ((continuous_const.mul hc1).mul (continuous_const.add (hc2.div_const _))).measurable
    have hodd := cr_odd_integral (normal_cov_psd σ) hε
      (g := fun x => scoreBeta X σ (ofLp x) j * scoreGamma n σ (ofLp x)) hmeas (fun x => by
        simp [scoreBeta, scoreGamma, mulVec_neg])
    exact hodd
  · simp_rw [hg]
    have hφ : (fun ω => ((ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2 - Fintype.card n) /
        (2 * σ ^ 2)) ^ 2) = (fun w : ℝ => ((w - Fintype.card n) / (2 * σ ^ 2)) ^ 2) ∘
        (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2) := rfl
    rw [hφ, hW.integral_comp (by fun_prop)]
    have : (fun w : ℝ => ((w - Fintype.card n) / (2 * σ ^ 2)) ^ 2) = fun w : ℝ =>
        ((4 * (σ ^ 2) ^ 2)⁻¹ * w ^ 2 - (2 * Fintype.card n * (4 * (σ ^ 2) ^ 2)⁻¹) * id w) +
          (Fintype.card n) ^ 2 * (4 * (σ ^ 2) ^ 2)⁻¹ := by
      funext w; simp only [id]; field_simp; ring
    have hcp := chisq_isProbabilityMeasure (k := Fintype.card n) Fintype.card_pos
    set c₀ : ℝ := (4 * (σ ^ 2) ^ 2)⁻¹
    have hA : Integrable (fun w : ℝ => c₀ * w ^ 2) (chiSq (Fintype.card n)) := hi2.const_mul _
    have hB : Integrable (fun w : ℝ => 2 * Fintype.card n * c₀ * id w) (chiSq (Fintype.card n)) :=
      hi1.const_mul _
    have hAB : Integrable (fun w : ℝ => c₀ * w ^ 2 - 2 * Fintype.card n * c₀ * id w)
      (chiSq (Fintype.card n)) := hA.sub hB
    rw [this, integral_add hAB (integrable_const _), integral_sub hA hB, integral_const_mul,
      integral_const_mul, he2, show ∫ a, id a ∂chiSq (Fintype.card n) = Fintype.card n from he1,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul, c₀]
    field_simp
    ring

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, Review Question 1.5.4, p. 54 (the **information matrix equality** (1.5.11) for the
regression model): minus the expected Hessian (1.5.14) at the true parameter equals the
information matrix (1.5.15) block by block. -/
theorem review_1_5_4 [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ) :
    (∀ j l, -(-((σ ^ 2)⁻¹ • (Xᵀ * X)) j l) =
      ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P) ∧
    (∀ j, -∫ ω, -(((σ ^ 2) ^ 2)⁻¹ * (Xᵀ *ᵥ ofLp (ε ω)) j) ∂P =
      ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreGamma n σ (ofLp (ε ω)) ∂P) ∧
    -∫ ω, (Fintype.card n / (2 * (σ ^ 2) ^ 2) - ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / (σ ^ 2) ^ 3) ∂P =
      ∫ ω, scoreGamma n σ (ofLp (ε ω)) ^ 2 ∂P := by
  have hP := hε.isProbabilityMeasure
  obtain ⟨hb0, -, hbb, hbg, hgg⟩ := eq_1_5_15 hσ hε X
  have hEM := cr_errorMoments hσ hε
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  refine ⟨fun j l => by rw [hbb]; simp, fun j => ?_, ?_⟩
  · rw [hbg j, integral_neg, neg_neg, integral_const_mul]
    have := hb0 j
    simp only [scoreBeta, Pi.smul_apply, smul_eq_mul] at this
    rw [integral_const_mul] at this
    have h0 : ∫ ω, (Xᵀ *ᵥ ofLp (ε ω)) j ∂P = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (inv_ne_zero hσ2)
      · exact h
    rw [h0, mul_zero]
  · have hEe : ∫ ω, ofLp (ε ω) ⬝ᵥ ofLp (ε ω) ∂P = σ ^ 2 * Fintype.card n := by
      have := moments_quadForm hEM 1
      simpa using this
    have hIe : Integrable (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω)) P := by
      simp only [dotProduct]
      exact integrable_finsetSum _ fun i _ => (hEM.memLp i).integrable_mul (hEM.memLp i)
    rw [hgg, integral_sub (integrable_const _) (hIe.div_const _), integral_const, integral_div,
      hEe]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    field_simp
    ring

omit [DecidableEq n] in
/-- Hayashi, (1.5.16), p. 51: the information matrix `diag(X'X/σ², n/(2σ⁴))` (on the index set
`k ⊕ Fin 1` of `θ = (β', σ²)'`) has inverse — the Cramér–Rao bound —
`diag(σ²(X'X)⁻¹, 2σ⁴/n)`. -/
theorem eq_1_5_16 [Nonempty n] {σ : ℝ} (hσ : 0 < σ) (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (fromBlocks ((σ ^ 2)⁻¹ • (Xᵀ * X)) 0 0 !![(Fintype.card n : ℝ) / (2 * (σ ^ 2) ^ 2)])⁻¹ =
      fromBlocks (σ ^ 2 • (Xᵀ * X)⁻¹) 0 0 !![2 * (σ ^ 2) ^ 2 / Fintype.card n] := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hm : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply inv_eq_left_inv
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), smul_smul,
    mul_inv_cancel₀ hσ2, one_smul, ← fromBlocks_one]
  congr 1
  ext i j; fin_cases i; fin_cases j
  simp [mul_apply]
  field_simp

omit [Fintype k] [DecidableEq k] in
/-- The `β`-information `E[s_β s_β'] = X'X/σ²` as a matrix. -/
theorem cr_info_beta [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ) :
    (Matrix.of fun i j => ∫ ω, scoreBeta X σ (ofLp (ε ω)) i * scoreBeta X σ (ofLp (ε ω)) j ∂P) =
      (σ ^ 2)⁻¹ • (Xᵀ * X) := by
  ext i j
  exact (eq_1_5_15 hσ hε X).2.2.1 i j

/-- **Proposition 1.6** (Hayashi, p. 52, `b` is the best unbiased estimator): under Assumptions
1.1–1.5, let `β̂ = g(y)` be any (not necessarily linear) estimator with finite second moments that
is unbiased, `E[g(Xβ' + ε)] = β'` for every `β'`, and satisfies the regularity condition of the
Cramér–Rao inequality (differentiation of `β' ↦ E[g(Xβ' + ε)]` under the integral sign at `β`).
Then `Var(β̂) − Var(b)` is positive semidefinite: `b` attains the Cramér–Rao bound
`σ²(X'X)⁻¹`. -/
theorem prop_1_6 [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (g : (n → ℝ) → k → ℝ)
    (hg : ∀ j, MemLp (fun ω => g (X *ᵥ β + ofLp (ε ω)) j) 2 P)
    (hunb : ∀ β' j, ∫ ω, g (X *ᵥ β' + ofLp (ε ω)) j ∂P = β' j)
    (hreg : ∀ j l, HasDerivAt (fun t : ℝ => ∫ ω, g (X *ᵥ (β + t • Pi.single l 1) + ofLp (ε ω)) j ∂P)
      (∫ ω, g (X *ᵥ β + ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P) 0) :
    (varMat P (fun ω => g (X *ᵥ β + ofLp (ε ω))) -
      varMat P (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))).PosSemidef := by
  have hP := hε.isProbabilityMeasure
  have hEM := cr_errorMoments hσ hε
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  obtain ⟨hb0, -, -, -, -⟩ := eq_1_5_15 hσ hε X
  have hs : ∀ j, MemLp (fun ω => scoreBeta X σ (ofLp (ε ω)) j) 2 P := fun j => by
    simp only [scoreBeta, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply]
    exact (memLp_finsetSum _ fun a _ => (hEM.memLp a).const_mul _).const_mul _
  have hTs : ∀ j l, ∫ ω, g (X *ᵥ β + ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P =
      (1 : Matrix k k ℝ) j l := fun j l => by
    have hc : HasDerivAt (fun t : ℝ => ∫ ω, g (X *ᵥ (β + t • Pi.single l 1) + ofLp (ε ω)) j ∂P)
        ((1 : Matrix k k ℝ) j l) 0 := by
      simp_rw [hunb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add (β j)).congr_deriv ?_
      simp [Pi.single_apply, one_apply]
    exact (hreg j l).unique hc
  have hJ : (Matrix.of fun i j => ∫ ω, scoreBeta X σ (ofLp (ε ω)) i *
      scoreBeta X σ (ofLp (ε ω)) j ∂P).PosDef := by
    rw [cr_info_beta hσ hε X]
    exact ((alg_gram_posDef_iff X).mpr hX).smul (inv_pos.mpr (pow_pos hσ 2))
  have h := cramer_rao_cov hg hs hb0 hTs hJ
  rw [cr_info_beta hσ hε X, normal_inv_smul hX (inv_ne_zero hσ2), inv_inv] at h
  rw [prop_1_1_b X hX β hEM]
  exact h

/-- Non-vacuity of Proposition 1.6: the OLS estimator itself is unbiased and satisfies the
regularity condition (`E[b(X(β + te_l) + ε)] = β + te_l` and `E[b_j s_l] = δ_jl`). -/
theorem cr_ols_regular [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) :
    (∀ j, MemLp (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)) j) 2 P) ∧
    (∀ β' j, ∫ ω, olsCoef X (X *ᵥ β' + ofLp (ε ω)) j ∂P = β' j) ∧
    (∀ j l, HasDerivAt
      (fun t : ℝ => ∫ ω, olsCoef X (X *ᵥ (β + t • Pi.single l 1) + ofLp (ε ω)) j ∂P)
      (∫ ω, olsCoef X (X *ᵥ β + ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P) 0) := by
  have hP := hε.isProbabilityMeasure
  have hEM := cr_errorMoments hσ hε
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hint := fun i => (hEM.memLp i).integrable one_le_two
  have hunb : ∀ β' j, ∫ ω, olsCoef X (X *ᵥ β' + ofLp (ε ω)) j ∂P = β' j := fun β' j =>
    congrFun (prop_1_1_a X hX β' hint hEM.mean_zero) j
  have hbj : ∀ j ω, olsCoef X (X *ᵥ β + ofLp (ε ω)) j =
      β j + (fun b => ((Xᵀ * X)⁻¹ * Xᵀ) j b) ⬝ᵥ ofLp (ε ω) := fun j ω => by
    have := congrFun (congrFun (moments_ols_affine X hX β (fun ω => ofLp (ε ω))) ω) j
    rw [this]
    rfl
  refine ⟨fun j => ?_, hunb, fun j l => ?_⟩
  · rw [show (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)) j) =
        fun ω => β j + (fun b => ((Xᵀ * X)⁻¹ * Xᵀ) j b) ⬝ᵥ ofLp (ε ω) from funext (hbj j)]
    generalize (Xᵀ * X)⁻¹ * Xᵀ = A
    have h := (memLp_const (β j)).add (memLp_finsetSum Finset.univ fun a _ =>
      (hEM.memLp a).const_mul (A j a))
    refine h.ae_eq (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, dotProduct]
  · have hval : ∫ ω, olsCoef X (X *ᵥ β + ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P =
        (1 : Matrix k k ℝ) j l := by
      set a : n → ℝ := fun b => ((Xᵀ * X)⁻¹ * Xᵀ) j b with ha
      set c : n → ℝ := fun b => X b l with hc
      have hsb : ∀ ω, scoreBeta X σ (ofLp (ε ω)) l = (σ ^ 2)⁻¹ * (c ⬝ᵥ ofLp (ε ω)) :=
        fun ω => rfl
      simp_rw [hbj j, hsb]
      have hI1 : Integrable (fun ω => c ⬝ᵥ ofLp (ε ω)) P := by
        simp only [dotProduct]
        exact integrable_finsetSum _ fun b _ => (hint b).const_mul _
      have hI2 : Integrable (fun ω => (a ⬝ᵥ ofLp (ε ω)) * (c ⬝ᵥ ofLp (ε ω))) P := by
        simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
        exact integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun d _ => by
          have := ((hEM.memLp b).integrable_mul (hEM.memLp d)).const_mul (c b * a d)
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
      have hE0 : ∫ ω, c ⬝ᵥ ofLp (ε ω) ∂P = 0 := by
        simp only [dotProduct]
        rw [integral_finsetSum _ fun b _ => (hint b).const_mul _]
        simp [integral_const_mul, hEM.mean_zero]
      have hsplit : (fun ω => (β j + a ⬝ᵥ ofLp (ε ω)) * ((σ ^ 2)⁻¹ * (c ⬝ᵥ ofLp (ε ω)))) =
          fun ω => (σ ^ 2)⁻¹ * (β j * (c ⬝ᵥ ofLp (ε ω)) +
            (a ⬝ᵥ ofLp (ε ω)) * (c ⬝ᵥ ofLp (ε ω))) := funext fun ω => by ring
      rw [hsplit, integral_const_mul, integral_add (hI1.const_mul _) hI2, integral_const_mul,
        hE0, cr_E_dot_dot hEM, mul_zero, zero_add]
      have hAX : ((Xᵀ * X)⁻¹ * Xᵀ) * X = 1 := by
        rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX)]
      have : a ⬝ᵥ c = (((Xᵀ * X)⁻¹ * Xᵀ) * X) j l := rfl
      rw [this, hAX]
      field_simp
    rw [hval]
    simp_rw [hunb]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add (β j)).congr_deriv ?_
    simp [Pi.single_apply, one_apply]

/-- `prop_1_6` applied to the OLS estimator: its hypotheses hold (non-vacuity). -/
theorem cr_prop_1_6_instance [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) :
    (varMat P (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω))) -
      varMat P (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))).PosSemidef :=
  let h := cr_ols_regular hσ hε X hX β
  prop_1_6 hσ hε X hX β (olsCoef X) h.1 h.2.1 h.2.2

/-- The Cramér–Rao bound for `σ²` (Hayashi, (1.5.16) and p. 52): under Assumptions 1.1–1.5, any
`T` with finite variance satisfying the regularity identity `E[T·s_γ] = 1` (the derivative of
`E_{σ²}(T) = σ²` under the integral sign) has `Var(T) ≥ 2σ⁴/n`. -/
theorem cr_sigma2_bound [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) {T : Ω → ℝ}
    (hT : MemLp T 2 P) (hTs : ∫ ω, T ω * scoreGamma n σ (ofLp (ε ω)) ∂P = 1) :
    2 * (σ ^ 2) ^ 2 / Fintype.card n ≤ Var[T; P] := by
  have hP := hε.isProbabilityMeasure
  obtain ⟨-, hg0, -, -, hgg⟩ := eq_1_5_15 hσ hε (0 : Matrix n Unit ℝ)
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hW := cr_W_chiSq hσ hε
  have hsγ : MemLp (fun ω => scoreGamma n σ (ofLp (ε ω))) 2 P := by
    obtain ⟨-, hi2, -, -⟩ := cr_chisq_moments (m := Fintype.card n) Fintype.card_pos
    have hcp := chisq_isProbabilityMeasure (k := Fintype.card n) Fintype.card_pos
    have hWm : MemLp (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2) 2 P :=
      hW.memLp_comp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hi2)
    refine ((memLp_const (-(Fintype.card n / (2 * σ ^ 2) : ℝ))).add
      (hWm.const_mul (σ ^ 2 / (2 * (σ ^ 2) ^ 2)))).ae_eq (ae_of_all _ fun ω => ?_)
    simp only [scoreGamma, Pi.add_apply]
    field_simp
  have h := cramer_rao_cov (m := Unit) (T := fun ω _ => T ω)
    (s := fun ω _ => scoreGamma n σ (ofLp (ε ω))) (fun _ => hT) (fun _ => hsγ) (fun _ => hg0)
    (fun _ _ => by simpa using hTs) ?_
  · have hJ : (Matrix.of fun (_ _ : Unit) => ∫ ω, scoreGamma n σ (ofLp (ε ω)) *
        scoreGamma n σ (ofLp (ε ω)) ∂P) = (Fintype.card n / (2 * (σ ^ 2) ^ 2) : ℝ) • 1 := by
      ext i j; simp [← sq, hgg]
    rw [hJ, normal_inv_smul (by simp) (by positivity), inv_one] at h
    have := h.diag_nonneg (i := ())
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
      varMat, crossCov, of_apply, inv_div] at this
    rw [covariance_self hT.aestronglyMeasurable.aemeasurable] at this
    linarith
  · have hJ : (Matrix.of fun (_ _ : Unit) => ∫ ω, scoreGamma n σ (ofLp (ε ω)) *
        scoreGamma n σ (ofLp (ε ω)) ∂P) = (Fintype.card n / (2 * (σ ^ 2) ^ 2) : ℝ) • 1 := by
      ext i j; simp [← sq, hgg]
    rw [hJ]
    exact PosDef.one.smul (by positivity)

/-- Non-vacuity of `cr_sigma2_bound`: `T = ε'ε/n` (the unbiased estimator of `σ²` when `ε` is
observed, Review Question 1.3.5) has `E[T·s_γ] = 1`, and it attains the bound `2σ⁴/n`. -/
theorem cr_sigma2_instance [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) :
    MemLp (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / Fintype.card n) 2 P ∧
    ∫ ω, ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / Fintype.card n * scoreGamma n σ (ofLp (ε ω)) ∂P = 1 ∧
    Var[fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / Fintype.card n; P] =
      2 * (σ ^ 2) ^ 2 / Fintype.card n := by
  have hP := hε.isProbabilityMeasure
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hm : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hW := cr_W_chiSq hσ hε
  obtain ⟨hi1, hi2, he1, he2⟩ := cr_chisq_moments (m := Fintype.card n) Fintype.card_pos
  have hcp := chisq_isProbabilityMeasure (k := Fintype.card n) Fintype.card_pos
  have hT : (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / Fintype.card n) =
      (fun w : ℝ => σ ^ 2 / Fintype.card n * w) ∘
        (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2) := by
    funext ω; simp only [Function.comp]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hT]
    exact hW.memLp_comp (((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hi2).const_mul
      _)
  · have hφ : (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / Fintype.card n *
        scoreGamma n σ (ofLp (ε ω))) = (fun w : ℝ => (2 * (Fintype.card n : ℝ))⁻¹ * w ^ 2 -
          (2 * (Fintype.card n : ℝ))⁻¹ * Fintype.card n * id w) ∘
        (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2) := by
      funext ω; simp only [Function.comp, scoreGamma, id]; field_simp; ring
    rw [hφ, hW.integral_comp (by fun_prop), integral_sub (hi2.const_mul _) (hi1.const_mul _),
      integral_const_mul, integral_const_mul, he2,
      show ∫ a, id a ∂chiSq (Fintype.card n) = Fintype.card n from he1]
    field_simp
    ring
  · rw [hT]
    change Var[fun ω => σ ^ 2 / Fintype.card n * (ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2); P] = _
    rw [variance_const_mul, hW.variance_eq, (chisq_mean_variance (k := Fintype.card n)
      Fintype.card_pos).2]
    field_simp

/-- Hayashi, p. 52: under Assumptions 1.1–1.5 with `K ≥ 1` and `n > K`, `s²` is unbiased but does
not attain the Cramér–Rao bound: `Var(s²) = 2σ⁴/(n − K) > 2σ⁴/n`. -/
theorem cr_s2_not_attained [Nonempty k] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) :
    2 * (σ ^ 2) ^ 2 / Fintype.card n < Var[fun ω => olsS2 X (X *ᵥ β + ofLp (ε ω)); P] := by
  rw [review_1_4_7 hσ hε X hX hnk β]
  have hk : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hd : (0 : ℝ) < (Fintype.card n : ℝ) - Fintype.card k :=
    sub_pos.mpr (by exact_mod_cast hnk)
  rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring]
  apply div_lt_div_of_pos_left (by positivity) hd
  linarith

end Hayashi.FiniteSampleOLS
