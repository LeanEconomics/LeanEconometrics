import HANLeastSquaresAlgebra.Moments
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Basic
import HAYFiniteSampleOLS.CramerRao
import Mathlib.Topology.Instances.Matrix
import HANLeastSquaresAlgebra.Leverage
import HANLeastSquaresAlgebra.Exercises
import Mathlib.Order.Filter.AtTopBot.Basic
import EMFSamplingDistributions.CondExpIndep
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Random sampling, the sample mean and the linear regression model

Hansen, *Econometrics* (2022), §§4.2–4.4, pp. 98–100 (Assumptions 4.1–4.3, Definition 4.1, the
sample mean), and §4.7, p. 103 (the dummy-regressor example).

Proved:
* **Assumption 4.1** (i.i.d. sampling, `Assumption41`) with the product-measure instance;
  **Definition 4.1** (`IsUnbiasedEst`);
* §4.3: for i.i.d. observations with mean `μ` and variance `σ²`, `E[Ȳ] = μ` and
  `var[Ȳ] = σ²/n` (`smp_sample_mean`);
* Assumptions 4.2–4.3 are used in the fixed-`X` form of `Moments` (`E[e] = 0`, `var[e] = D`,
  Hayashi's `ErrorMoments` with `V = I` for 4.3), as in Hayashi's Chapter 1; their moment part is
  Hansen's Chapter 2 `Assumption21`;
* §4.7: with a single dummy regressor, `P[Σ Dᵢ = 0] = (1 − p)ⁿ > 0`, so `β̂ = ΣDᵢYᵢ/ΣDᵢ` is
  undefined with positive probability (`smp_dummy_undefined`, with a product Bernoulli instance).
**Theorem 4.3** (Kinal 1980) is deferred under proposal decision 6 (it is cited, not proved, by
Hansen); see `docs/source-map.md`.
-/

namespace Hansen.LeastSquaresRegression

open MeasureTheory ProbabilityTheory Hansen.LeastSquaresAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {n : Type*} [Fintype n]

/-- Hansen, **Assumption 4.1** (p. 98): the observations `Zᵢ = (Yᵢ, Xᵢ)` are independent and
identically distributed, with common law `F` (Hansen's Assumption 3.1 plus independence). -/
def Assumption41 {E : Type*} [MeasurableSpace E] (P : Measure Ω) (Z : n → Ω → E)
    (F : Measure E) : Prop :=
  iIndepFun Z P ∧ Assumption31 P Z F

omit [Fintype n] in
/-- Non-vacuity of Assumption 4.1: the coordinates of the product space `(Eⁿ, Fⁿ)` are i.i.d.
with law `F`. -/
theorem smp_assumption41_instance [Fintype n] {E : Type*} [MeasurableSpace E] (F : Measure E)
    [IsProbabilityMeasure F] :
    Assumption41 (Measure.pi fun _ : n => F) (fun i (ω : n → E) => ω i) F := by
  refine ⟨?_, fun i => ?_⟩
  · simpa using iIndepFun_pi (μ := fun _ : n => F) (X := fun _ (x : E) => x)
      (fun _ => aemeasurable_id)
  · exact (measurePreserving_eval (fun _ : n => F) i).map_eq

/-- Hansen, **Definition 4.1** (p. 99): an estimator `θ̂` of `θ` is unbiased if `E[θ̂] = θ`. -/
def IsUnbiasedEst (P : Measure Ω) (θhat : Ω → ℝ) (θ : ℝ) : Prop :=
  ∫ ω, θhat ω ∂P = θ

/-- Hansen, §4.3, p. 99: for observations with a common mean `μ`, a common variance `σ²` and
pairwise independent (in particular, under Assumption 4.1), the sample mean
`Ȳ = n⁻¹ΣYᵢ` is unbiased for `μ` (Definition 4.1) and `var[Ȳ] = σ²/n`. -/
theorem smp_sample_mean [IsProbabilityMeasure P] [Nonempty n] {Y : n → Ω → ℝ}
    (hL : ∀ i, MemLp (Y i) 2 P) (hind : Pairwise fun i j => IndepFun (Y i) (Y j) P) {μ σ2 : ℝ}
    (hμ : ∀ i, ∫ ω, Y i ω ∂P = μ) (hσ : ∀ i, variance (Y i) P = σ2) :
    IsUnbiasedEst P (fun ω => (∑ i, Y i ω) / Fintype.card n) μ ∧
      variance (fun ω => (∑ i, Y i ω) / Fintype.card n) P = σ2 / Fintype.card n := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · rw [IsUnbiasedEst, integral_div, integral_finsetSum _ fun i _ =>
      (hL i).integrable one_le_two]
    simp only [hμ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · have hsum : variance (∑ i, Y i) P = ∑ i, variance (Y i) P :=
      IndepFun.variance_sum (fun i _ => hL i) fun i _ j _ hij => hind hij
    have e : (fun ω => (∑ i, Y i ω) / Fintype.card n) =
        fun ω => (Fintype.card n : ℝ)⁻¹ * (∑ i, Y i) ω := by
      funext ω
      rw [Finset.sum_apply, div_eq_inv_mul]
    rw [e, variance_const_mul, hsum]
    simp only [hσ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

/-- Hansen, §4.7, p. 103: with a single dummy regressor `Dᵢ ∈ {0, 1}`, `P[Dᵢ = 1] = p < 1`, and
independent observations, `P[Σᵢ Dᵢ = 0] = (1 − p)ⁿ > 0`: the estimator
`β̂ = ΣDᵢYᵢ/ΣDᵢ` is undefined with positive probability, so it has no finite moments. -/
theorem smp_dummy_undefined [IsProbabilityMeasure P] {D : n → Ω → ℝ} (hind : iIndepFun D P)
    (h01 : ∀ i ω, D i ω = 0 ∨ D i ω = 1) {p : ℝ} (hp : p < 1)
    (hlaw : ∀ i, P (D i ⁻¹' {0}) = ENNReal.ofReal (1 - p)) :
    P {ω | ∑ i, D i ω = 0} = ENNReal.ofReal (1 - p) ^ Fintype.card n ∧
      0 < P {ω | ∑ i, D i ω = 0} := by
  classical
  have hset : {ω | ∑ i, D i ω = 0} = ⋂ i ∈ (Finset.univ : Finset n), D i ⁻¹' {0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_univ, forall_const]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => by rcases h01 i ω with h | h <;> simp [h]]
    simp
  have hprod := hind.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => {0})
    (fun _ _ => measurableSet_singleton 0)
  have h1 : P {ω | ∑ i, D i ω = 0} = ENNReal.ofReal (1 - p) ^ Fintype.card n := by
    rw [hset, hprod]
    simp [hlaw]
  refine ⟨h1, ?_⟩
  rw [h1]
  exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by linarith)) _

/-- The Bernoulli law `P[D = 1] = p`, `P[D = 0] = 1 − p` on `ℝ`. -/
noncomputable def smpBernoulli (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0

omit [Fintype n] in
/-- Non-vacuity of `smp_dummy_undefined`: on the product of `n` Bernoulli laws with
`0 ≤ p ≤ 1`, the indicators `Dᵢ = 1{ωᵢ = 1}` are independent, `{0, 1}`-valued, with
`P[Dᵢ = 0] = 1 − p`. -/
theorem smp_dummy_instance [Fintype n] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (smpBernoulli p) ∧
      iIndepFun (fun i (ω : n → ℝ) => if ω i = 1 then (1 : ℝ) else 0)
        (Measure.pi fun _ : n => smpBernoulli p) ∧
      (∀ i (ω : n → ℝ), (if ω i = 1 then (1 : ℝ) else 0) = 0 ∨
        (if ω i = 1 then (1 : ℝ) else 0) = 1) ∧
      ∀ i, (Measure.pi fun _ : n => smpBernoulli p)
        ((fun (ω : n → ℝ) => if ω i = 1 then (1 : ℝ) else 0) ⁻¹' {0}) =
          ENNReal.ofReal (1 - p) := by
  have hB : IsProbabilityMeasure (smpBernoulli p) := by
    constructor
    simp only [smpBernoulli, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    simp
  refine ⟨hB, ?_, fun i ω => by split_ifs <;> simp, fun i => ?_⟩
  · have hmeas : Measurable fun x : ℝ => if x = 1 then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
    exact iIndepFun_pi (μ := fun _ : n => smpBernoulli p)
      (X := fun _ (x : ℝ) => if x = 1 then (1 : ℝ) else 0) fun _ => hmeas.aemeasurable
  · have hpre : (fun (ω : n → ℝ) => if ω i = 1 then (1 : ℝ) else 0) ⁻¹' {0} =
        (fun ω : n → ℝ => ω i) ⁻¹' {1}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
      split_ifs with h <;> simp [h]
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 1).compl,
      (measurePreserving_eval (fun _ : n => smpBernoulli p) i).map_eq]
    simp [smpBernoulli, Measure.dirac_apply']

end Hansen.LeastSquaresRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Hansen's Gauss–Markov and Aitken theorems without linearity

Hansen, *Econometrics* (2022), §4.8, pp. 104–107 (Theorem 4.4), §4.9, pp. 107–108
(Theorem 4.5) and §4.24, pp. 132–134 (the proof).

**Setting.** As in Hayashi's Chapter 1 (`Hayashi.FiniteSampleOLS`, corrections item 10) we
condition on a fixed `n × k` regressor matrix `X` of full column rank. The data `Y ∈ ℝⁿ` have a
law `μ` on `EuclideanSpace ℝ n`; the true law has `E[Y] = Xβ₀` and `var[Y] = σ²Σ`, `Σ > 0`,
which is Hayashi's `ErrorMoments` for the error `Y − Xβ₀` (with `V = Σ`). An estimator is a
function `T : ℝⁿ → ℝᵏ` of the data.

**Unbiasedness.** The theorems say "if `β̃` is an unbiased estimator of `β`". The proof (p. 133)
applies unbiasedness to auxiliary laws `f_β` whose mean is `Xβ` but whose variance is not `σ²Σ`.
The class over which `β̃` must be unbiased is therefore the linear regression model with finite
variances: every law of `Y` with finite second moments and `E[Y] = Xβ` for some `β`
(`IsUnbiasedLR`; corrections, item 2). Linear unbiased estimators, in particular GLS, belong to it
(`gm_gls_isUnbiasedLR`).

**The gap in the printed proof** (p. 132; corrections, item 1). The truncation
`ψ_c(y) = y·1{|X'Σ⁻¹y| ≤ c} − E[…]` truncates `y` only along `X'Σ⁻¹y`, so the claimed bound
`|ψ_c(y)| ≤ 2c` fails when `n > k`, and with it the bound `|ψ_c(y)'Σ_c⁻¹Xβ| < 1` on
`‖β‖ ≤ 1/(2c)`, which also needs `‖Σ_c⁻¹X‖ ≤ 1`. In the discrete law of `gm_printed_bound_false`
the auxiliary "density" `f_β` is negative with probability `1/4` for a `β` in the printed ball.

**The repair** (as the survey proposes). Truncate on the Euclidean norm, `‖y − Xβ₀‖ ≤ c`
(`gmTrunc`), so `|ψ_c| ≤ 2c` coordinatewise, and tilt only along small multiples `t·e_l` of the
coordinate directions, with `t` chosen from the bound on `ψ_c'Σ_c⁻¹X` (`gm_tilt_identity`). The
Cramér–Rao step is replaced by the covariance inequality
`var[T] − K⁻¹ = var[T − K⁻¹S] + K⁻¹(K − var[S])K⁻¹ ≥ 0` for any `K ≥ var[S]` with
`cov(T, S) = I` (`gm_cr_bound`; Hayashi's `cramer_rao_cov` is the case `K = var[S]`). This gives
`var[T] ≥ (X'Σ_c⁻¹X)⁻¹` for every `c` with `Σ_c` nonsingular (`gm_submodel_bound`), with no need
for `I_c > 0`; letting `c → ∞`, `Σ_c → σ²Σ` by dominated convergence and the bound passes to the
limit (`theorem_4_5`).

Proved:
* **Theorem 4.5** (`theorem_4_5`) and **Theorem 4.4** (`theorem_4_4`);
* the bound is attained by GLS, which is unbiased in the class (`gm_gls_isUnbiasedLR`,
  `gm_gls_attains`), and the hypotheses hold for Gaussian data (`gm_theorem_4_5_instance`);
* the counterexample to the printed bound of the proof (`gm_printed_bound_false`, and the pointwise
  failure `gm_printed_psi_unbounded`).
-/

namespace Hansen.LeastSquaresRegression

open Matrix MeasureTheory ProbabilityTheory Filter Topology Hayashi.FiniteSampleOLS
open scoped ENNReal NNReal

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-! ### Covariance algebra -/

omit [DecidableEq n] in
/-- `Cov(u, Aw) = Cov(u, w)A'`. -/
theorem gm_crossCov_mulVec_right {Ω l m : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → l → ℝ} {w : Ω → n → ℝ}
    (hu : ∀ i, MemLp (fun ω => u ω i) 2 P) (hw : ∀ i, MemLp (fun ω => w ω i) 2 P)
    (A : Matrix m n ℝ) :
    crossCov P u (fun ω => A *ᵥ w ω) = crossCov P u w * Aᵀ := by
  ext i j
  simp only [crossCov, of_apply, mulVec, dotProduct, mul_apply, transpose_apply]
  rw [covariance_fun_sum_right (X := fun t ω => A j t * w ω t)
    (fun t => (hw t).const_mul (A j t)) (hu i)]
  exact Finset.sum_congr rfl fun t _ => by rw [covariance_const_mul_right, mul_comm]

/-- `Cov(w, u) = Cov(u, w)'`. -/
theorem gm_crossCov_comm {Ω l m : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (u : Ω → l → ℝ) (w : Ω → m → ℝ) : crossCov P w u = (crossCov P u w)ᵀ := by
  ext i j
  simp only [crossCov, of_apply, transpose_apply]
  exact covariance_comm _ _

omit [Fintype k] [DecidableEq k] in
/-- `Var(u)` is symmetric. -/
theorem gm_varMat_transpose {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (u : Ω → k → ℝ) :
    (varMat P u)ᵀ = varMat P u := (gm_crossCov_comm u u).symm

/-- **The Cramér–Rao step with an upper bound on the information** (the covariance inequality
behind Hansen's (4.62) and the Cramér–Rao bound on p. 134): if `T` and the score `S` have finite
second moments, `Cov(T, S) = I`, and `K` is symmetric, nonsingular and `K ≥ Var(S)`, then
`Var(T) ≥ K⁻¹`. Indeed `Var(T) − K⁻¹ = Var(T − K⁻¹S) + K⁻¹(K − Var(S))K⁻¹`. Hayashi's
`cramer_rao_cov` is the case `K = Var(S) > 0`; here `Var(S)` need not be invertible. -/
theorem gm_cr_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T S : Ω → k → ℝ} (hT : ∀ j, MemLp (fun ω => T ω j) 2 P)
    (hS : ∀ j, MemLp (fun ω => S ω j) 2 P) (hTS : crossCov P T S = 1) {K : Matrix k k ℝ}
    (hK : K.det ≠ 0) (hKt : Kᵀ = K) (hle : (K - varMat P S).PosSemidef) :
    (varMat P T - K⁻¹).PosSemidef := by
  classical
  have hKu : IsUnit K.det := isUnit_iff_ne_zero.mpr hK
  have hKit : K⁻¹ᵀ = K⁻¹ := by rw [transpose_nonsing_inv, hKt]
  have hST : crossCov P S T = 1 := by rw [gm_crossCov_comm, hTS, transpose_one]
  have h1 := cr_varMat_posSemidef (P := P) (u := fun ω => T ω + (-K⁻¹) *ᵥ S ω) fun j => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (hT j).add (memLp_finsetSum _ fun i _ => (hS i).const_mul _)
  rw [moments_varMat_add hT hS, hTS, hST, transpose_neg, hKit] at h1
  have h2 := hle.conjTranspose_mul_mul_same K⁻¹
  rw [conjTranspose_eq_transpose_of_trivial, hKit] at h2
  have e : varMat P T - K⁻¹ = (varMat P T + 1 * -K⁻¹ + -K⁻¹ * 1 + -K⁻¹ * varMat P S * -K⁻¹) +
      K⁻¹ * (K - varMat P S) * K⁻¹ := by
    have e1 : K⁻¹ * K * K⁻¹ = K⁻¹ := by rw [nonsing_inv_mul _ hKu, Matrix.one_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, e1, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel
  rw [e]
  exact h1.add h2

/-! ### Unbiasedness in the linear regression model -/

/-- Hansen, Theorems 4.4–4.5 (pp. 105, 108), "`β̃` is an unbiased estimator of `β`", in the class
the proof on p. 133 requires (corrections, item 2): for **every** law `ν` of `Y` on `ℝⁿ` with
finite second moments and `E[Y] = Xβ`, the estimator `T(Y)` is integrable and `E[T(Y)] = β`. -/
def IsUnbiasedLR (X : Matrix n k ℝ) (T : EuclideanSpace ℝ n → k → ℝ) : Prop :=
  ∀ ν : Measure (EuclideanSpace ℝ n), IsProbabilityMeasure ν → ∀ β : k → ℝ,
    (∀ i, MemLp (fun y : EuclideanSpace ℝ n => y i) 2 ν) →
      (∀ i, ∫ y, y i ∂ν = (X *ᵥ β) i) →
        ∀ j, Integrable (fun y => T y j) ν ∧ ∫ y, T y j ∂ν = β j

omit [DecidableEq n] in
/-- Every linear estimator `T(y) = Ay` with `AX = I` is unbiased in the linear regression model
(the computation `E[A'Y | X] = A'Xβ` of Hansen, p. 105). -/
theorem gm_linear_isUnbiasedLR (X : Matrix n k ℝ) (A : Matrix k n ℝ) (hAX : A * X = 1) :
    IsUnbiasedLR X (fun y => A *ᵥ (fun i => y i)) := by
  intro ν _ β hL hmean j
  have hint : ∀ i, Integrable (fun y : EuclideanSpace ℝ n => A j i * y i) ν :=
    fun i => ((hL i).integrable one_le_two).const_mul _
  refine ⟨?_, ?_⟩
  · simp only [mulVec, dotProduct]
    exact integrable_finsetSum _ fun i _ => hint i
  · simp only [mulVec, dotProduct]
    rw [integral_finsetSum _ fun i _ => hint i]
    simp_rw [integral_const_mul, hmean]
    calc ∑ i, A j i * (X *ᵥ β) i = (A *ᵥ (X *ᵥ β)) j := by simp [mulVec, dotProduct]
      _ = β j := by rw [mulVec_mulVec, hAX, one_mulVec]

/-- The GLS estimator `(X'Σ⁻¹X)⁻¹X'Σ⁻¹Y` (Hansen (4.22); Hayashi's `glsCoef`) is unbiased in the
linear regression model. -/
theorem gm_gls_isUnbiasedLR (X : Matrix n k ℝ) {V : Matrix n n ℝ}
    (hXV : (Xᵀ * V⁻¹ * X).det ≠ 0) :
    IsUnbiasedLR X (fun y => glsCoef X V (fun i => y i)) := by
  have h := gm_linear_isUnbiasedLR X ((Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹))
    (by rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hXV)])
  simpa only [glsCoef, mulVec_mulVec] using h

/-! ### The truncation and the tilted submodel -/

/-- The truncated centred observation `(y − m)·1{‖y − m‖ ≤ c}`, with the Euclidean norm written
out (`‖y − m‖² = Σ(yᵢ − mᵢ)²`). This is the repaired truncation of Hansen's proof (p. 132),
which truncates only on `|X'Σ⁻¹y| ≤ c`. -/
noncomputable def gmTrunc (m : n → ℝ) (c : ℝ) (y : EuclideanSpace ℝ n) : n → ℝ :=
  fun i => if ∑ j, (y j - m j) ^ 2 ≤ c ^ 2 then y i - m i else 0

omit [Fintype n] [Fintype k] [DecidableEq k] [DecidableEq n] in
/-- The coordinates of `y ∈ EuclideanSpace ℝ n` are measurable. -/
theorem gm_coord_measurable [Finite n] (i : n) : Measurable fun y : EuclideanSpace ℝ n => y i := by
  have := Fintype.ofFinite n
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

omit [Fintype k] [DecidableEq k] [DecidableEq n] in
/-- The truncation is measurable, bounded by `c` coordinatewise, and square integrable. -/
theorem gm_trunc_props (m : n → ℝ) {c : ℝ} (hc : 0 ≤ c) (i : n) :
    Measurable (fun y => gmTrunc m c y i) ∧ ∀ y, |gmTrunc m c y i| ≤ c := by
  refine ⟨?_, fun y => ?_⟩
  · refine Measurable.ite (measurableSet_le ?_ measurable_const) ?_ measurable_const
    · exact Finset.measurable_sum _ fun j _ =>
        ((gm_coord_measurable j).sub measurable_const).pow_const 2
    · exact (gm_coord_measurable i).sub measurable_const
  · unfold gmTrunc
    split_ifs with h
    · have h1 : (y i - m i) ^ 2 ≤ c ^ 2 :=
        (Finset.single_le_sum (fun j _ => sq_nonneg (y j - m j)) (Finset.mem_univ i)).trans h
      exact abs_le_of_sq_le_sq' h1 hc |> fun h' => abs_le.mpr h'
    · simpa using hc

omit [Fintype k] [DecidableEq k] [DecidableEq n] in
/-- The truncation is square integrable. -/
theorem gm_trunc_memLp {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    (m : n → ℝ) {c : ℝ} (hc : 0 ≤ c) (i : n) : MemLp (fun y => gmTrunc m c y i) 2 μ :=
  MemLp.of_bound (gm_trunc_props m hc i).1.aestronglyMeasurable c
    (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using (gm_trunc_props m hc i).2 y)

omit [Fintype k] [DecidableEq k] [DecidableEq n] in
/-- `(yᵢ − mᵢ)·trunc_j(y) = trunc_i(y)·trunc_j(y)`. -/
theorem gm_trunc_mul (m : n → ℝ) (c : ℝ) (y : EuclideanSpace ℝ n) (i j : n) :
    (y i - m i) * gmTrunc m c y j = gmTrunc m c y i * gmTrunc m c y j := by
  unfold gmTrunc
  split_ifs <;> simp

omit [Fintype n] [Fintype k] [DecidableEq k] [DecidableEq n] in
/-- Under a law `μ` with `E[Y − m] = 0` and finite second moments, the coordinates of `Y` are
square integrable with `E[Yᵢ] = mᵢ`. -/
theorem gm_coord_moments {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    {m : n → ℝ} (hu : ∀ i, MemLp (fun y : EuclideanSpace ℝ n => y i - m i) 2 μ)
    (hu0 : ∀ i, ∫ y, (y i - m i) ∂μ = 0) (i : n) :
    MemLp (fun y : EuclideanSpace ℝ n => y i) 2 μ ∧ ∫ y, y i ∂μ = m i := by
  have hL : MemLp (fun y : EuclideanSpace ℝ n => y i) 2 μ := by
    convert (hu i).add (memLp_const (m i)) using 1
    funext y
    simp
  refine ⟨hL, ?_⟩
  have h := hu0 i
  rw [integral_sub (hL.integrable one_le_two) (integrable_const _), integral_const] at h
  simp only [probReal_univ, smul_eq_mul, one_mul] at h
  linarith

/-- **The tilted submodel** (the corrected construction of Hansen, pp. 132–133). Let the true law
`μ` have `E[Y] = m = Xβ₀` and finite second moments, let `T` be square integrable and unbiased in
the linear regression model, let `c ≥ 0` and let `Σ_c = Cov(Y − m, trunc_c)` be nonsingular.
For each direction `l` and a small `t > 0`, the law with density
`1 + t·(trunc_c − E trunc_c)'Σ_c⁻¹X e_l` is a probability law with finite second moments and mean
`X(β₀ + t e_l)`, so unbiasedness there yields `Cov(T, trunc_c)·Σ_c⁻¹X = I`. -/
theorem gm_tilt_identity {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    {X : Matrix n k ℝ} {β₀ : k → ℝ}
    (hu : ∀ i, MemLp (fun y : EuclideanSpace ℝ n => y i - (X *ᵥ β₀) i) 2 μ)
    (hu0 : ∀ i, ∫ y, (y i - (X *ᵥ β₀) i) ∂μ = 0)
    {T : EuclideanSpace ℝ n → k → ℝ} (hT : ∀ j, MemLp (fun y => T y j) 2 μ)
    (hunb : IsUnbiasedLR X T) {c : ℝ} (hc : 0 ≤ c)
    (hdet : (crossCov μ (fun y i => y i - (X *ᵥ β₀) i) (gmTrunc (X *ᵥ β₀) c)).det ≠ 0) :
    crossCov μ T (gmTrunc (X *ᵥ β₀) c) *
      ((crossCov μ (fun y i => y i - (X *ᵥ β₀) i) (gmTrunc (X *ᵥ β₀) c))⁻¹ * X) = 1 := by
  set m := X *ᵥ β₀ with hm
  set tr := gmTrunc m c with htr
  set Sc := crossCov μ (fun y i => y i - m i) tr with hSc
  set W := Sc⁻¹ * X with hW
  have htm : ∀ i, Measurable fun y => tr y i := fun i => (gm_trunc_props m hc i).1
  have htb : ∀ i y, |tr y i| ≤ c := fun i => (gm_trunc_props m hc i).2
  have htL : ∀ i, MemLp (fun y => tr y i) 2 μ := fun i => gm_trunc_memLp m hc i
  have hyL : ∀ i, MemLp (fun y : EuclideanSpace ℝ n => y i) 2 μ :=
    fun i => (gm_coord_moments hu hu0 i).1
  have hym : ∀ i, ∫ y, y i ∂μ = m i := fun i => (gm_coord_moments hu hu0 i).2
  set a : n → ℝ := fun i => ∫ y, tr y i ∂μ with ha
  have hab : ∀ i, |a i| ≤ c := fun i => by
    calc |∫ y, tr y i ∂μ| ≤ ∫ y, |tr y i| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, c ∂μ := integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _)
          (integrable_const c) (ae_of_all _ fun y => htb i y)
      _ = c := by simp
  -- `E[(trᵢ − aᵢ)·Z] = Cov(Z, trᵢ)` for square-integrable `Z`
  have hcovZ : ∀ Z : EuclideanSpace ℝ n → ℝ, MemLp Z 2 μ → ∀ i,
      ∫ y, (tr y i - a i) * Z y ∂μ = cov[Z, fun y => tr y i; μ] := by
    intro Z hZ i
    rw [covariance_eq_sub hZ (htL i)]
    have h1 : Integrable (fun y => tr y i * Z y) μ := (htL i).integrable_mul hZ
    have h2 : Integrable (fun y => a i * Z y) μ := (hZ.integrable one_le_two).const_mul _
    simp_rw [sub_mul]
    rw [integral_sub h1 h2, integral_const_mul]
    simp only [Pi.mul_apply, ha]
    rw [show (fun y => Z y * tr y i) = fun y => tr y i * Z y from funext fun y => mul_comm _ _]
    ring
  ext j l
  -- the tilting function `g = (tr − a)'W e_l`
  set g : EuclideanSpace ℝ n → ℝ := fun y => ∑ i, (tr y i - a i) * W i l with hg
  have hgm : Measurable g :=
    Finset.measurable_sum _ fun i _ => ((htm i).sub measurable_const).mul_const _
  set B : ℝ := ∑ i, 2 * c * |W i l| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
  have hgb : ∀ y, |g y| ≤ B := fun y => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |tr y i - a i| ≤ |tr y i| + |a i| := abs_sub _ _
      _ ≤ c + c := add_le_add (htb i y) (hab i)
      _ = 2 * c := by ring
  set t : ℝ := 1 / (2 * (B + 1)) with ht
  have ht0 : 0 < t := by positivity
  have htg : ∀ y, |t * g y| ≤ 1 / 2 := fun y => by
    rw [abs_mul, abs_of_pos ht0, ht]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [hgb y, abs_nonneg (g y)]
  have hgL : MemLp g 2 μ := by
    simp only [hg]
    exact memLp_finsetSum _ fun i _ => ((htL i).sub (memLp_const (a i))).mul_const _
  -- the density
  set f : EuclideanSpace ℝ n → ℝ≥0 := fun y => Real.toNNReal (1 + t * g y) with hf
  have hfv : ∀ y, (f y : ℝ) = 1 + t * g y := fun y =>
    Real.coe_toNNReal _ (by linarith [(abs_le.mp (htg y)).1])
  have hfm : Measurable f := (measurable_const.add (measurable_const.mul hgm)).real_toNNReal
  set ν := μ.withDensity (fun y => (f y : ℝ≥0∞)) with hν
  have hint : ∀ h : EuclideanSpace ℝ n → ℝ, ∫ y, h y ∂ν = ∫ y, (1 + t * g y) * h y ∂μ := by
    intro h
    rw [hν, integral_withDensity_eq_integral_smul hfm]
    simp_rw [NNReal.smul_def, smul_eq_mul, hfv]
  have hg0 : ∫ y, g y ∂μ = 0 := by
    simp only [hg]
    rw [integral_finsetSum _ fun i _ => (show Integrable (fun y => (tr y i - a i) * W i l) μ from
      (((htL i).integrable one_le_two).sub (integrable_const _)).mul_const _)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_mul_const, integral_sub ((htL i).integrable one_le_two) (integrable_const _)]
    simp [ha]
  have hgI : Integrable g μ := hgL.integrable one_le_two
  have hfI : Integrable (fun y => (f y : ℝ)) μ := by
    simp_rw [hfv]
    exact (integrable_const 1).add (hgI.const_mul t)
  have hprob : IsProbabilityMeasure ν := by
    constructor
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_coe_eq_integral _ hfI]
    simp_rw [hfv]
    rw [integral_add (integrable_const 1) (hgI.const_mul t), integral_const_mul, hg0]
    simp
  have hle : ν ≤ (2 : ℝ≥0∞) • μ := by
    rw [← withDensity_const, hν]
    refine withDensity_mono (ae_of_all _ fun y => ?_)
    have h2 : (f y : ℝ) ≤ 2 := by rw [hfv]; linarith [(abs_le.mp (htg y)).2]
    have : f y ≤ 2 := by exact_mod_cast h2
    change (f y : ℝ≥0∞) ≤ (2 : ℝ≥0∞)
    exact_mod_cast this
  have hyLν : ∀ i, MemLp (fun y : EuclideanSpace ℝ n => y i) 2 ν :=
    fun i => (hyL i).of_measure_le_smul (by simp) hle
  -- the mean under the tilted law
  have hmeanν : ∀ p, ∫ y, y p ∂ν = (X *ᵥ (β₀ + t • Pi.single l 1)) p := by
    intro p
    have e1 : ∫ y, g y * y p ∂μ = X p l := by
      have : ∀ i, ∫ y, (tr y i - a i) * W i l * y p ∂μ = Sc p i * W i l := fun i => by
        rw [show (fun y => (tr y i - a i) * W i l * y p) =
            fun y => W i l * ((tr y i - a i) * y p) from funext fun y => by ring,
          integral_const_mul]
        have hcv := hcovZ (fun y => y p - m p) (hu p) i
        have hsplit : ∫ y, (tr y i - a i) * y p ∂μ = ∫ y, (tr y i - a i) * (y p - m p) ∂μ := by
          have hi1 : Integrable (fun y => (tr y i - a i) * y p) μ :=
            ((htL i).sub (memLp_const _)).integrable_mul (hyL p)
          have hi2 : Integrable (fun y => (tr y i - a i) * m p) μ :=
            (((htL i).integrable one_le_two).sub (integrable_const _)).mul_const _
          simp_rw [mul_sub]
          rw [integral_sub hi1 hi2, integral_mul_const,
            integral_sub ((htL i).integrable one_le_two) (integrable_const _)]
          simp [ha]
        rw [hsplit, hcv]
        simp only [hSc, crossCov, of_apply]
        ring
      simp only [hg, Finset.sum_mul]
      rw [integral_finsetSum _ fun i _ =>
        (show Integrable (fun y => (tr y i - a i) * W i l * y p) μ from
          (((htL i).sub (memLp_const _)).mul_const _).integrable_mul (hyL p))]
      simp_rw [this]
      have hSW : Sc * W = X := by
        rw [hW, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mul]
      have := congrFun (congrFun hSW p) l
      rw [mul_apply] at this
      exact this
    rw [hint]
    have hi1 : Integrable (fun y : EuclideanSpace ℝ n => y p) μ := (hyL p).integrable one_le_two
    have hi2 : Integrable (fun y => t * g y * y p) μ := by
      simp_rw [mul_assoc]; exact (hgL.integrable_mul (hyL p)).const_mul t
    simp_rw [add_mul, one_mul]
    rw [integral_add hi1 hi2, hym p]
    simp_rw [mul_assoc]
    rw [integral_const_mul, e1]
    simp only [hm, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_add, Finset.sum_add_distrib]
    simp [mul_ite]
    ring
  -- unbiasedness at `μ` and at the tilted law
  have hμβ := (hunb μ inferInstance β₀ hyL (fun i => hym i) j).2
  have hνβ := (hunb ν hprob (β₀ + t • Pi.single l 1) hyLν hmeanν j).2
  rw [hint] at hνβ
  have hTI : Integrable (fun y => T y j) μ := (hT j).integrable one_le_two
  have hi2 : Integrable (fun y => t * g y * T y j) μ := by
    simp_rw [mul_assoc]; exact (hgL.integrable_mul (hT j)).const_mul t
  simp_rw [add_mul, one_mul] at hνβ
  rw [integral_add hTI hi2, hμβ] at hνβ
  simp_rw [mul_assoc] at hνβ
  rw [integral_const_mul] at hνβ
  have hgT : ∫ y, g y * T y j ∂μ = (Pi.single l (1 : ℝ) : k → ℝ) j := by
    have : t * ∫ y, g y * T y j ∂μ = t * (Pi.single l (1 : ℝ) : k → ℝ) j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hνβ
      linarith
    exact mul_left_cancel₀ ht0.ne' this
  -- `E[g T_j] = Σᵢ Cov(T_j, trᵢ) W_il`
  have hgT' : ∫ y, g y * T y j ∂μ = ∑ i, cov[fun y => T y j, fun y => tr y i; μ] * W i l := by
    simp only [hg, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ =>
      (show Integrable (fun y => (tr y i - a i) * W i l * T y j) μ from
        (((htL i).sub (memLp_const _)).mul_const _).integrable_mul (hT j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun y => (tr y i - a i) * W i l * T y j) =
        fun y => W i l * ((tr y i - a i) * T y j) from funext fun y => by ring,
      integral_const_mul, hcovZ _ (hT j) i, mul_comm]
  rw [mul_apply, one_apply]
  simp only [crossCov, of_apply]
  rw [← hgT', hgT, Pi.single_apply]

/-- **The bound for one submodel** (Hansen, (4.62) and p. 134, repaired): for every `c ≥ 0` with
`Σ_c = Cov(Y − Xβ₀, trunc_c)` and `X'Σ_c⁻¹X` nonsingular, every square-integrable estimator that
is unbiased in the linear regression model has `var[T] ≥ (X'Σ_c⁻¹X)⁻¹`. The score of the tilted
submodel is `S = X'Σ_c⁻¹ trunc_c` (up to centring), with `Cov(T, S) = I`
(`gm_tilt_identity`) and `var[S] = X'Σ_c⁻¹ var[trunc_c] Σ_c⁻¹X ≤ X'Σ_c⁻¹X` because
`Σ_c − var[trunc_c] = E[trunc_c]E[trunc_c]' ≥ 0`; then `gm_cr_bound`. -/
theorem gm_submodel_bound {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    {X : Matrix n k ℝ} {β₀ : k → ℝ}
    (hu : ∀ i, MemLp (fun y : EuclideanSpace ℝ n => y i - (X *ᵥ β₀) i) 2 μ)
    (hu0 : ∀ i, ∫ y, (y i - (X *ᵥ β₀) i) ∂μ = 0)
    {T : EuclideanSpace ℝ n → k → ℝ} (hT : ∀ j, MemLp (fun y => T y j) 2 μ)
    (hunb : IsUnbiasedLR X T) {c : ℝ} (hc : 0 ≤ c)
    (hdet : (crossCov μ (fun y i => y i - (X *ᵥ β₀) i) (gmTrunc (X *ᵥ β₀) c)).det ≠ 0)
    (hKdet : (Xᵀ * (crossCov μ (fun y i => y i - (X *ᵥ β₀) i) (gmTrunc (X *ᵥ β₀) c))⁻¹ *
      X).det ≠ 0) :
    (varMat μ T - (Xᵀ * (crossCov μ (fun y i => y i - (X *ᵥ β₀) i)
      (gmTrunc (X *ᵥ β₀) c))⁻¹ * X)⁻¹).PosSemidef := by
  have hid := gm_tilt_identity hu hu0 hT hunb hc hdet
  set m := X *ᵥ β₀ with hm
  set tr := gmTrunc m c with htr
  set Sc := crossCov μ (fun y i => y i - m i) tr with hSc
  set W := Sc⁻¹ * X with hW
  have htL : ∀ i, MemLp (fun y => tr y i) 2 μ := fun i => gm_trunc_memLp m hc i
  set a : n → ℝ := fun i => ∫ y, tr y i ∂μ with ha
  have hScij : ∀ i j, Sc i j = ∫ y, tr y i * tr y j ∂μ := fun i j => by
    simp only [hSc, crossCov, of_apply]
    rw [covariance_eq_sub (hu i) (htL j), hu0 i, zero_mul, sub_zero]
    exact integral_congr_ae (ae_of_all _ fun y => gm_trunc_mul m c y i j)
  have hScT : Scᵀ = Sc := by
    ext i j
    rw [transpose_apply, hScij, hScij]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  have hSciT : Sc⁻¹ᵀ = Sc⁻¹ := by rw [transpose_nonsing_inv, hScT]
  have hdiff : Sc - varMat μ tr = vecMulVec a a := by
    ext i j
    rw [Matrix.sub_apply, hScij, vecMulVec_apply]
    simp only [varMat, crossCov, of_apply]
    rw [covariance_eq_sub (htL i) (htL j)]
    simp only [Pi.mul_apply, ha]
    ring
  have hSL : ∀ j, MemLp (fun y => (Wᵀ *ᵥ tr y) j) 2 μ := fun j => by
    simp only [mulVec, dotProduct]
    exact memLp_finsetSum _ fun i _ => (htL i).const_mul _
  have hTS : crossCov μ T (fun y => Wᵀ *ᵥ tr y) = 1 := by
    rw [gm_crossCov_mulVec_right hT htL, transpose_transpose]
    exact hid
  have hVS : varMat μ (fun y => Wᵀ *ᵥ tr y) = Wᵀ * varMat μ tr * W := by
    have h := moments_varMat_affine htL 0 Wᵀ
    simp only [zero_add, transpose_transpose] at h
    exact h
  have hK : Xᵀ * Sc⁻¹ * X = Wᵀ * Sc * W := by
    rw [hW, transpose_mul, hSciT, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Sc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul, Matrix.mul_assoc]
  have hKt : (Xᵀ * Sc⁻¹ * X)ᵀ = Xᵀ * Sc⁻¹ * X := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hSciT, Matrix.mul_assoc]
  refine gm_cr_bound hT hSL hTS hKdet hKt ?_
  rw [hK, hVS, ← Matrix.sub_mul, ← Matrix.mul_sub, hdiff]
  have h := (posSemidef_vecMulVec_self_star a).conjTranspose_mul_mul_same W
  simpa [conjTranspose_eq_transpose_of_trivial] using h

omit [DecidableEq n] [Fintype k] [DecidableEq k] in
/-- `Σ_c → var[Y − m]` as `c → ∞` (dominated convergence; Hansen, p. 132, "As `c → ∞`,
`Σ_c → E[YY'] = Σ`"), along `c = N ∈ ℕ`. -/
theorem gm_trunc_tendsto {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    {m : n → ℝ} (hu : ∀ i, MemLp (fun y : EuclideanSpace ℝ n => y i - m i) 2 μ)
    (hu0 : ∀ i, ∫ y, (y i - m i) ∂μ = 0) :
    Tendsto (fun N : ℕ => crossCov μ (fun y i => y i - m i) (gmTrunc m N)) atTop
      (𝓝 (varMat μ (fun (y : EuclideanSpace ℝ n) i => y i - m i))) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have e : ∀ N : ℕ, crossCov μ (fun (y : EuclideanSpace ℝ n) i => y i - m i) (gmTrunc m N) i j =
      ∫ y, (y i - m i) * gmTrunc m N y j ∂μ := fun N => by
    simp only [crossCov, of_apply]
    rw [covariance_eq_sub (hu i) (gm_trunc_memLp m (Nat.cast_nonneg N) j), hu0 i, zero_mul,
      sub_zero]
    rfl
  have e2 : varMat μ (fun (y : EuclideanSpace ℝ n) i => y i - m i) i j =
      ∫ y, (y i - m i) * (y j - m j) ∂μ := by
    simp only [varMat, crossCov, of_apply]
    rw [covariance_eq_sub (hu i) (hu j), hu0 i, zero_mul, sub_zero]
    rfl
  simp_rw [e, e2]
  refine tendsto_integral_of_dominated_convergence (fun y => |(y i - m i) * (y j - m j)|)
    (fun N => ((hu i).integrable_mul (gm_trunc_memLp m (Nat.cast_nonneg N) j)).aestronglyMeasurable)
    ((hu i).integrable_mul (hu j)).abs (fun N => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold gmTrunc
    split_ifs <;> simp
  · obtain ⟨N₀, hN₀⟩ := exists_nat_ge (∑ p, (y p - m p) ^ 2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
    have h2 : (N₀ : ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
    have h3 : ∑ p, (y p - m p) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith
    unfold gmTrunc
    simp only [h3, ↓reduceIte]

/-- `(σ²Σ)⁻¹`-weighted Gram inverse: `(X'(σ²Σ)⁻¹X)⁻¹ = σ²(X'Σ⁻¹X)⁻¹`. -/
theorem gm_inv_scale (X : Matrix n k ℝ) {V : Matrix n n ℝ} (hV : V.det ≠ 0)
    (hXV : (Xᵀ * V⁻¹ * X).det ≠ 0) {σ2 : ℝ} (hσ : σ2 ≠ 0) :
    (Xᵀ * (σ2 • V)⁻¹ * X)⁻¹ = σ2 • (Xᵀ * V⁻¹ * X)⁻¹ := by
  have hinv : (σ2 • V)⁻¹ = σ2⁻¹ • V⁻¹ := by
    apply inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hV), smul_smul,
      inv_mul_cancel₀ hσ, one_smul]
  rw [hinv, Matrix.mul_smul, Matrix.smul_mul]
  apply inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hXV), smul_smul,
    mul_inv_cancel₀ hσ, one_smul]

/-- **Theorem 4.5** (Hansen, p. 108; proof §4.24, pp. 132–134, repaired). Take the linear
regression model (4.17)–(4.19) with `X` of full column rank: the true law `μ` of `Y` has
`E[Y] = Xβ₀` and `var[Y] = σ²Σ`, `σ² > 0`, `Σ > 0`. If `β̃ = T(Y)` is unbiased in the linear
regression model (`IsUnbiasedLR`) and has finite variance, then
`var[β̃] ≥ σ²(X'Σ⁻¹X)⁻¹` in the positive semidefinite order. -/
theorem theorem_4_5 {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β₀ : k → ℝ) {σ2 : ℝ} {V : Matrix n n ℝ}
    (hε : ErrorMoments n μ (fun y i => y i - (X *ᵥ β₀) i) σ2 V)
    {T : EuclideanSpace ℝ n → k → ℝ} (hunb : IsUnbiasedLR X T)
    (hT : ∀ j, MemLp (fun y => T y j) 2 μ) :
    (varMat μ T - σ2 • (Xᵀ * V⁻¹ * X)⁻¹).PosSemidef := by
  set m := X *ᵥ β₀ with hm
  have hu := hε.memLp
  have hu0 := hε.mean_zero
  set Sinf := σ2 • V with hSinf
  have hSpd : Sinf.PosDef := hε.posDef.smul hε.σ2_pos
  set Sc : ℕ → Matrix n n ℝ := fun N =>
    crossCov μ (fun (y : EuclideanSpace ℝ n) i => y i - m i) (gmTrunc m N) with hSc
  have hlim : Tendsto Sc atTop (𝓝 Sinf) := by
    have h := gm_trunc_tendsto hu hu0
    rwa [hε.var_eq] at h
  have hSdet : Sinf.det ≠ 0 := hSpd.det_pos.ne'
  have hinv : Tendsto (fun N => (Sc N)⁻¹) atTop (𝓝 Sinf⁻¹) := by
    refine ((continuousAt_matrix_inv Sinf ?_).tendsto).comp hlim
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hSdet
  set Kinf := Xᵀ * Sinf⁻¹ * X with hKinf
  have hcK : Continuous fun M : Matrix n n ℝ => Xᵀ * M * X :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hKlim : Tendsto (fun N => Xᵀ * (Sc N)⁻¹ * X) atTop (𝓝 Kinf) :=
    (hcK.tendsto Sinf⁻¹).comp hinv
  have hKdet : Kinf.det ≠ 0 := gls_det_ne_zero X hX hSpd
  have hKinv : Tendsto (fun N => (Xᵀ * (Sc N)⁻¹ * X)⁻¹) atTop (𝓝 Kinf⁻¹) := by
    refine ((continuousAt_matrix_inv Kinf ?_).tendsto).comp hKlim
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hKdet
  have hev1 : ∀ᶠ N in atTop, (Sc N).det ≠ 0 :=
    (((continuous_id.matrix_det).tendsto Sinf).comp hlim).eventually_ne hSdet
  have hev2 : ∀ᶠ N in atTop, (Xᵀ * (Sc N)⁻¹ * X).det ≠ 0 :=
    (((continuous_id.matrix_det).tendsto Kinf).comp hKlim).eventually_ne hKdet
  have hb : ∀ᶠ N in atTop, (varMat μ T - (Xᵀ * (Sc N)⁻¹ * X)⁻¹).PosSemidef := by
    filter_upwards [hev1, hev2] with N h1 h2
    exact gm_submodel_bound hu hu0 hT hunb (Nat.cast_nonneg N) h1 h2
  have hid : Kinf⁻¹ = σ2 • (Xᵀ * V⁻¹ * X)⁻¹ :=
    gm_inv_scale X hε.posDef.det_pos.ne' (gls_det_ne_zero X hX hε.posDef) hε.σ2_pos.ne'
  rw [← hid]
  have hSt : Sinf⁻¹ᵀ = Sinf⁻¹ := by
    rw [transpose_nonsing_inv, ← conjTranspose_eq_transpose_of_trivial, hSpd.isHermitian.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, gm_varMat_transpose,
      transpose_nonsing_inv, hKinf, transpose_mul, transpose_mul, transpose_transpose, hSt,
      Matrix.mul_assoc]
  · have hc : Continuous fun M : Matrix k k ℝ => star x ⬝ᵥ ((varMat μ T - M) *ᵥ x) :=
      continuous_const.dotProduct ((continuous_const.sub continuous_id).matrix_mulVec
        continuous_const)
    have hq := (hc.tendsto Kinf⁻¹).comp hKinv
    exact ge_of_tendsto hq (hb.mono fun N hN => hN.dotProduct_mulVec_nonneg x)

/-- **Theorem 4.4** (Hansen, p. 105, Gauss–Markov without linearity): in the homoskedastic linear
regression model (4.11)–(4.13), `E[Y] = Xβ₀`, `var[Y] = σ²Iₙ`, every finite-variance estimator
`β̃` that is unbiased in the linear regression model has `var[β̃] ≥ σ²(X'X)⁻¹`. The case
`Σ = Iₙ` of Theorem 4.5. -/
theorem theorem_4_4 {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β₀ : k → ℝ) {σ2 : ℝ}
    (hε : ErrorMoments n μ (fun y i => y i - (X *ᵥ β₀) i) σ2 1)
    {T : EuclideanSpace ℝ n → k → ℝ} (hunb : IsUnbiasedLR X T)
    (hT : ∀ j, MemLp (fun y => T y j) 2 μ) :
    (varMat μ T - σ2 • (Xᵀ * X)⁻¹).PosSemidef := by
  simpa only [inv_one, Matrix.mul_one] using theorem_4_5 X hX β₀ hε hunb hT

/-- Hansen, (4.23)–(4.24), p. 108, "the lower bound is sharp": under (4.17)–(4.19) the GLS
estimator has finite variance and `var[β̃_gls] = σ²(X'Σ⁻¹X)⁻¹`, the bound of Theorem 4.5
(Hayashi's Proposition 1.7(b), `prop_1_7_b`). With `gm_gls_isUnbiasedLR`, GLS is efficient in the
class of unbiased estimators. -/
theorem gm_gls_attains {μ : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure μ]
    (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β₀ : k → ℝ) {σ2 : ℝ} {V : Matrix n n ℝ}
    (hε : ErrorMoments n μ (fun y i => y i - (X *ᵥ β₀) i) σ2 V) :
    (∀ j, MemLp (fun y : EuclideanSpace ℝ n => glsCoef X V (fun i => y i) j) 2 μ) ∧
      varMat μ (fun y : EuclideanSpace ℝ n => glsCoef X V (fun i => y i)) =
        σ2 • (Xᵀ * V⁻¹ * X)⁻¹ := by
  have hXV := gls_det_ne_zero X hX hε.posDef
  have hy : (fun y : EuclideanSpace ℝ n => glsCoef X V (fun i => y i)) =
      fun y => glsCoef X V (X *ᵥ β₀ + fun i => y i - (X *ᵥ β₀) i) := by
    funext y
    congr 1
    funext i
    simp
  have hA := review_1_6_4 X hXV β₀ (fun (y : EuclideanSpace ℝ n) i => y i - (X *ᵥ β₀) i)
  have hy2 : ∀ y : EuclideanSpace ℝ n, glsCoef X V (fun i => y i) =
      β₀ + ((Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹)) *ᵥ (fun i => y i - (X *ᵥ β₀) i) := fun y => by
    rw [congrFun hy y, congrFun hA y]
  refine ⟨fun j => ?_, ?_⟩
  · simp_rw [hy2]
    change MemLp (fun y : EuclideanSpace ℝ n => β₀ j + ∑ i,
      ((Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹)) j i * (y i - (X *ᵥ β₀) i)) 2 μ
    exact MemLp.add (memLp_const _) (memLp_finsetSum _ fun i _ => (hε.memLp i).const_mul _)
  · rw [hy]
    exact prop_1_7_b X hXV β₀ hε

/-- **Non-vacuity of Theorems 4.4–4.5**: for Gaussian data `Y ~ N(0, σ²Σ)` (`β₀ = 0`) every
hypothesis of `theorem_4_5` holds for the GLS estimator, and the bound is attained. -/
theorem gm_theorem_4_5_instance (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) {σ2 : ℝ}
    (hσ : 0 < σ2) {V : Matrix n n ℝ} (hV : V.PosDef) :
    ErrorMoments n (multivariateGaussian 0 (σ2 • V)) (fun y i => y i - (X *ᵥ 0) i) σ2 V ∧
      IsUnbiasedLR X (fun y => glsCoef X V (fun i => y i)) ∧
      (∀ j, MemLp (fun y : EuclideanSpace ℝ n => glsCoef X V (fun i => y i) j) 2
        (multivariateGaussian 0 (σ2 • V))) ∧
      varMat (multivariateGaussian 0 (σ2 • V))
        (fun y : EuclideanSpace ℝ n => glsCoef X V (fun i => y i)) = σ2 • (Xᵀ * V⁻¹ * X)⁻¹ := by
  have hE : ErrorMoments n (multivariateGaussian 0 (σ2 • V))
      (fun (y : EuclideanSpace ℝ n) i => y i - (X *ᵥ 0) i) σ2 V := by
    simpa only [mulVec_zero, Pi.zero_apply, sub_zero] using moments_gaussian hσ hV
  have h := gm_gls_attains X hX 0 hE
  exact ⟨hE, gm_gls_isUnbiasedLR X (gls_det_ne_zero X hX hV), h.1, h.2⟩

omit [DecidableEq n] in
/-- Hansen, (4.14), p. 105 (the classical Gauss–Markov argument for linear estimators): if
`A'X = I` then `A'A ≥ (X'X)⁻¹`, indeed `A'A − (X'X)⁻¹ = C'C` with `C = A − X(X'X)⁻¹`. The
case `V = I` of Hayashi's `moments_gm_matrix`. -/
theorem eq_4_14 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (A : Matrix n k ℝ)
    (hAX : Aᵀ * X = 1) : (Aᵀ * A - (Xᵀ * X)⁻¹).PosSemidef := by
  classical
  have h := moments_gm_matrix PosDef.one X (by rwa [inv_one, Matrix.mul_one]) Aᵀ hAX
  simpa only [inv_one, Matrix.mul_one, transpose_transpose] using h

/-! ### The printed bound of the proof is false -/

/-- Hansen, p. 132: the printed truncation `ψ_c(y) = y·1{|X'Σ⁻¹y| ≤ c} − E[Y·1{…}]` does not
satisfy `|ψ_c(y)| ≤ 2c` when `n > k`. With `n = 2`, `k = 1`, `X = (1, 0)'`, `Σ = I₂`
(so `X'Σ⁻¹y = y₁`), whatever the law of `Y` (whatever the subtracted mean `a`) and every `c > 0`,
the point `y = (0, 2c + |a₂| + 1)` passes the truncation but `|ψ_c(y)₂| > 2c`. -/
theorem gm_printed_psi_unbounded (a : Fin 2 → ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ y : Fin 2 → ℝ, |y 0| ≤ c ∧ 2 * c < |(if |y 0| ≤ c then y 1 else 0) - a 1| := by
  refine ⟨![0, 2 * c + |a 1| + 1], by simp [hc.le], ?_⟩
  have h0 : |(![0, 2 * c + |a 1| + 1] : Fin 2 → ℝ) 0| ≤ c := by simp [hc.le]
  simp only [h0, ↓reduceIte]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have := neg_abs_le (a 1)
  rw [abs_of_pos (by linarith [abs_nonneg (a 1), le_abs_self (a 1)])]
  linarith [le_abs_self (a 1)]

/-- The support points of the discrete law in `gm_printed_bound_false`. -/
noncomputable def gmCexPt : Fin 6 → Fin 2 → ℝ :=
  ![![0, 1 / 2], ![0, -1 / 2], ![2, 2], ![-2, -2], ![1, -1], ![-1, 1]]

/-- Their probabilities. -/
noncomputable def gmCexWt : Fin 6 → ℝ := ![1 / 4, 1 / 4, 1 / 20, 1 / 20, 1 / 5, 1 / 5]

/-- The discrete law `Σᵣ wᵣ δ_{pᵣ}` on `ℝ²`. -/
noncomputable def gmCexLaw : Measure (Fin 2 → ℝ) :=
  ∑ r, ENNReal.ofReal (gmCexWt r) • Measure.dirac (gmCexPt r)

/-- Expectations under `gmCexLaw` are the weighted sums `Σᵣ wᵣ g(pᵣ)`. -/
theorem gm_cex_integral (g : (Fin 2 → ℝ) → ℝ) :
    ∫ y, g y ∂gmCexLaw = ∑ r, gmCexWt r * g (gmCexPt r) := by
  have hint : ∀ r ∈ (Finset.univ : Finset (Fin 6)),
      Integrable g (ENNReal.ofReal (gmCexWt r) • Measure.dirac (gmCexPt r)) := fun r _ => by
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact (integrable_const (g (gmCexPt r))).congr (ae_eq_dirac g).symm
  rw [gmCexLaw, integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal, smul_eq_mul]
  fin_cases r <;> norm_num [gmCexWt]

/-- Hansen, p. 132–133, **the printed proof fails**: `|ψ_c(y)'Σ_c⁻¹Xβ| < 1` on
`B = {‖β‖ ≤ 1/(2c)}` and the bound `0 < f_β < 2f` of (4.61) are false. Take `n = 2`, `k = 1`,
`X = (1, 0)'` and the discrete law `gmCexLaw` (weights `1/4, 1/4, 1/20, 1/20, 1/5, 1/5` on
`(0, ±1/2)`, `±(2, 2)`, `±(1, −1)`): `E[Y] = 0`, `Σ = E[YY'] = diag(4/5, 37/40) > 0` (so
`σ² = 1`). With `c = 5/4`, the event `|X'Σ⁻¹Y| ≤ c` is `|Y₁| ≤ 1`, `E[Y·1{…}] = 0`,
`Σ_c = E[YY'1{…}] = [2/5, −2/5; −2/5, 21/40] > 0` and `Σ_c⁻¹X = (21/2, 8)'`. For
`β = −2/5 ∈ B`, `f_β(y) = 1 + ψ_c(y)'Σ_c⁻¹Xβ = −3/5 < 0` at `y = (0, 1/2)`, which has
probability `1/4`: `f_β` is not a density. -/
theorem gm_printed_bound_false :
    IsProbabilityMeasure gmCexLaw ∧
      (∀ i, ∫ y, y i ∂gmCexLaw = 0) ∧
      (∀ i j, ∫ y, y i * y j ∂gmCexLaw =
        (!![4 / 5, 0; 0, 37 / 40] : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
      (!![4 / 5, 0; 0, 37 / 40] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![5 / 4, 0; 0, 40 / 37] ∧
      (∀ y : Fin 2 → ℝ, (5 / 4 * y 0 = ((!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *ᵥ
        ((!![4 / 5, 0; 0, 37 / 40] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ y)) 0)) ∧
      (∀ i, ∫ y, (if |5 / 4 * y 0| ≤ 5 / 4 then y i else 0) ∂gmCexLaw = 0) ∧
      (∀ i j, ∫ y, (if |5 / 4 * y 0| ≤ 5 / 4 then y i * y j else 0) ∂gmCexLaw =
        (!![2 / 5, -2 / 5; -2 / 5, 21 / 40] : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
      (!![2 / 5, -2 / 5; -2 / 5, 21 / 40] : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      (!![2 / 5, -2 / 5; -2 / 5, 21 / 40] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
        (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) = !![21 / 2; 8] ∧
      |(-2 / 5 : ℝ)| ≤ 1 / (2 * (5 / 4)) ∧
      1 + (gmCexPt 0 - 0) ⬝ᵥ ((!![21 / 2; 8] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ ![-2 / 5]) < 0 ∧
      ENNReal.ofReal (1 / 4) ≤ gmCexLaw {gmCexPt 0} := by
  have hS : (!![4 / 5, 0; 0, 37 / 40] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![5 / 4, 0; 0, 40 / 37] := by
    apply inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two]
  have hSc : (!![2 / 5, -2 / 5; -2 / 5, 21 / 40] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![21 / 2, 8; 8, 8] := by
    apply inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two]
  refine ⟨⟨?_⟩, fun i => ?_, fun i j => ?_, hS, fun y => ?_, fun i => ?_, fun i j => ?_, ?_, ?_,
    by norm_num, ?_, ?_⟩
  · simp only [gmCexLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => by fin_cases r <;> norm_num [gmCexWt]]
    simp [Fin.sum_univ_succ, gmCexWt]
    norm_num
  · rw [gm_cex_integral]
    fin_cases i
    all_goals simp [Fin.sum_univ_succ, gmCexWt, gmCexPt]
    all_goals norm_num
  · rw [gm_cex_integral]
    fin_cases i <;> fin_cases j
    all_goals simp [Fin.sum_univ_succ, gmCexWt, gmCexPt]
    all_goals norm_num
  · rw [hS]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  · rw [gm_cex_integral]
    fin_cases i <;> simp [Fin.sum_univ_succ, gmCexWt, gmCexPt, abs_le] <;> norm_num
  · rw [gm_cex_integral]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ, gmCexWt, gmCexPt, abs_le] <;>
      norm_num
  · refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one]
      have hq : x 0 * (2 / 5 * x 0 + -2 / 5 * x 1) + x 1 * (-2 / 5 * x 0 + 21 / 40 * x 1) =
          2 / 5 * (x 0 - x 1) ^ 2 + 1 / 8 * x 1 ^ 2 := by ring
      rcases hx' with h | h
      · by_cases h1 : x 1 = 0
        · have : 0 < (x 0 - x 1) ^ 2 := by rw [h1, sub_zero]; positivity
          nlinarith [sq_nonneg (x 1)]
        · have : 0 < x 1 ^ 2 := by positivity
          nlinarith [sq_nonneg (x 0 - x 1)]
      · have : 0 < x 1 ^ 2 := by positivity
        nlinarith [sq_nonneg (x 0 - x 1)]
  · rw [hSc]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two]
  · simp [gmCexPt, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · simp only [gmCexLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul]
    calc ENNReal.ofReal (1 / 4) = ENNReal.ofReal (gmCexWt 0) * Measure.dirac (gmCexPt 0)
          {gmCexPt 0} := by
            rw [Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
            norm_num [gmCexWt]
      _ ≤ ∑ r, ENNReal.ofReal (gmCexWt r) * Measure.dirac (gmCexPt r) {gmCexPt 0} :=
          Finset.single_le_sum (f := fun r => ENNReal.ofReal (gmCexWt r) *
            Measure.dirac (gmCexPt r) {gmCexPt 0}) (fun _ _ => bot_le) (Finset.mem_univ 0)

end Hansen.LeastSquaresRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Finite-sample moments of least squares

Hansen, *Econometrics* (2022), §§4.4–4.6, pp. 100–103 (Theorems 4.1–4.2), §4.9, pp. 107–108
((4.20)–(4.24)), §4.10, pp. 108–109 ((4.25)–(4.29)), §4.11, pp. 110–111 ((4.30)–(4.32)) and
§4.12, pp. 111–112 (Theorem 4.6).

**Conditioning.** As in Hayashi's Chapter 1 (`Hayashi.FiniteSampleOLS`, corrections item 10),
statements conditional on `X` are proved for a fixed regressor matrix `X` of full column rank and
a random error vector `e` on a probability space `(Ω, P)` with finite second moments,
`E[e] = 0` and `var[e] = D` (Hansen's `E[e | X] = 0`, `var[e | X] = D`). Hansen's `D` is the
diagonal matrix (4.8) under independent sampling; every result that does not need diagonality is
stated for a general covariance matrix `D`. The step from i.i.d. sampling to
`E[eᵢ | X₁, …, Xₙ] = E[eᵢ | Xᵢ]`, (4.4), and to the diagonal form (4.8) is `Sampling`.

Proved:
* the moment algebra: `E[eᵢeⱼ] = Dᵢⱼ`, `E[e'Ae] = tr(AD)`, `E[(c'e)²] = c'Dc`
  (`mom_second`, `mom_quadForm`, `mom_sq_linear`);
* (4.6), **Theorem 4.1**, (4.9), **Theorem 4.2** with `X'DX = Σ XᵢXᵢ'σᵢ²`, and its
  homoskedastic form; (4.20)–(4.21); GLS (4.22)–(4.24) and its WLS form (corollaries of Hayashi's
  Proposition 1.7);
* residuals and prediction errors (4.25)–(4.27), their homoskedastic forms, and the standardized
  residuals (4.28)–(4.29);
* `E[σ̂²] = n⁻¹tr(MD) = n⁻¹Σ(1 − hᵢᵢ)σᵢ²` (4.30), `= σ²(n − k)/n`, `s²` (4.31) and `σ̄²`
  (4.32) unbiased;
* **Theorem 4.6** (MSFE) for a new observation independent of the sample, and the identity
  `E[σ̃²] = n⁻¹Σ(σᵢ² + Xᵢ'V_{β̂(−i)}Xᵢ)`, the average leave-one-out MSFE.
-/

namespace Hansen.LeastSquaresRegression

open Matrix MeasureTheory ProbabilityTheory Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
  Hansen.LeastSquaresAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-! ### The moment algebra -/

omit [Fintype n] [DecidableEq n] in
/-- `E[eᵢeⱼ] = Dᵢⱼ` when `E[e] = 0` and `var[e] = D`. -/
theorem mom_second {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ} (hD : varMat P e = D) (i j : n) :
    ∫ ω, e ω i * e ω j ∂P = D i j := by
  have h := covariance_eq_sub (hL i) (hL j) (μ := P)
  rw [h0, h0, mul_zero, sub_zero] at h
  rw [← hD]
  simp only [varMat, crossCov, of_apply, h]
  rfl

omit [DecidableEq n] [Fintype n] [IsProbabilityMeasure P] in
/-- A covariance matrix is symmetric: `Dⱼᵢ = Dᵢⱼ`. -/
theorem mom_D_symm {e : Ω → n → ℝ} {D : Matrix n n ℝ} (hD : varMat P e = D) (i j : n) :
    D j i = D i j := by
  have h := congrFun (congrFun (gm_varMat_transpose (P := P) e) i) j
  rw [transpose_apply] at h
  rw [← hD]
  exact h

omit [DecidableEq n] in
/-- `E[e'Ae] = tr(AD)` (the trace argument of Hansen, (4.30), p. 110). -/
theorem mom_quadForm {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ} (hD : varMat P e = D) (A : Matrix n n ℝ) :
    ∫ ω, e ω ⬝ᵥ (A *ᵥ e ω) ∂P = (A * D).trace := by
  have hint : ∀ i j, Integrable (fun ω => e ω i * (A i j * e ω j)) P := fun i j => by
    simpa [mul_left_comm] using ((hL i).integrable_mul (hL j)).const_mul (A i j)
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [trace, diag, mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (fun ω => e ω i * (A i j * e ω j)) = fun ω => A i j * (e ω i * e ω j) by
    funext ω; ring, integral_const_mul, mom_second hL h0 hD, mom_D_symm hD]

omit [DecidableEq n] in
/-- `E[(c'e)²] = c'Dc` for a fixed vector `c`. -/
theorem mom_sq_linear {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ} (hD : varMat P e = D) (c : n → ℝ) :
    ∫ ω, (c ⬝ᵥ e ω) ^ 2 ∂P = c ⬝ᵥ (D *ᵥ c) := by
  have hint : ∀ i j, Integrable (fun ω => c i * c j * (e ω i * e ω j)) P := fun i j =>
    ((hL i).integrable_mul (hL j)).const_mul _
  have e1 : ∀ ω, (c ⬝ᵥ e ω) ^ 2 = ∑ i, ∑ j, c i * c j * (e ω i * e ω j) := fun ω => by
    simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, mom_second hL h0 hD]
  ring

omit [DecidableEq k] [Fintype k] in
/-- `X'diag(σ²)X = Σᵢ XᵢXᵢ'σᵢ²` (Hansen, p. 103). -/
theorem mom_XDX_sum (X : Matrix n k ℝ) (s : n → ℝ) :
    Xᵀ * diagonal s * X = ∑ i, s i • vecMulVec (X i) (X i) := by
  classical
  ext a b
  simp only [mul_apply, transpose_apply, diagonal_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Expectation and variance of the least squares estimator -/

omit [MeasurableSpace Ω] [DecidableEq n] in
/-- Hansen, (4.6), p. 101: `β̂ = β + (X'X)⁻¹X'e`. -/
theorem eq_4_6 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (e : n → ℝ) :
    olsCoef X (X *ᵥ β + e) = β + ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ e :=
  congrFun (moments_ols_affine X hX β (fun _ : Unit => e)) ()

omit [DecidableEq n] in
/-- **Theorem 4.1** (Hansen, p. 102): in the linear regression model, conditionally on `X` (fixed,
full column rank) `E[β̂ | X] = β`. Corollary of Hayashi's Proposition 1.1(a) (`prop_1_1_a`). -/
theorem theorem_4_1 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hint : ∀ i, Integrable (fun ω => e ω i) P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) :
    meanVec P (fun ω => olsCoef X (X *ᵥ β + e ω)) = β :=
  prop_1_1_a X hX β hint h0

omit [DecidableEq n] [DecidableEq k] in
/-- Hansen, (4.9), p. 103: for a fixed `n × r` matrix `A`, `var[A'Y | X] = var[A'e | X] = A'DA`. -/
theorem eq_4_9 {r : Type*} (X : Matrix n k ℝ) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) {D : Matrix n n ℝ} (hD : varMat P e = D)
    (A : Matrix n r ℝ) :
    varMat P (fun ω => Aᵀ *ᵥ (X *ᵥ β + e ω)) = Aᵀ * D * A ∧
      varMat P (fun ω => Aᵀ *ᵥ e ω) = Aᵀ * D * A := by
  classical
  have h1 := moments_varMat_affine hL (Aᵀ *ᵥ (X *ᵥ β)) Aᵀ
  have h2 := moments_varMat_affine hL 0 Aᵀ
  simp only [zero_add, transpose_transpose, hD] at h1 h2
  refine ⟨?_, h2⟩
  rw [← h1]
  congr 1
  funext ω
  rw [mulVec_add]

omit [DecidableEq n] in
/-- **Theorem 4.2** (Hansen, (4.10), p. 103): conditionally on `X`,
`V_β̂ = var[β̂ | X] = (X'X)⁻¹(X'DX)(X'X)⁻¹`. -/
theorem theorem_4_2 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) {D : Matrix n n ℝ} (hD : varMat P e = D) :
    varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) = (Xᵀ * X)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X)⁻¹ := by
  classical
  rw [moments_ols_affine X hX, moments_varMat_affine hL, hD, transpose_mul, transpose_nonsing_inv,
    transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- **Theorem 4.2**, heteroskedastic sum form (Hansen, p. 103): with `D = diag(σ₁², …, σₙ²)`,
`V_β̂ = (X'X)⁻¹(Σ XᵢXᵢ'σᵢ²)(X'X)⁻¹`. -/
theorem theorem_4_2_sum (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) {s : n → ℝ} (hD : varMat P e = diagonal s) :
    varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) =
      (Xᵀ * X)⁻¹ * (∑ i, s i • vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹ := by
  rw [theorem_4_2 X hX β hL hD, mom_XDX_sum]

/-- **Theorem 4.2**, homoskedastic case (Hansen, p. 103): with `D = Iₙσ²`, `V_β̂ = σ²(X'X)⁻¹`.
Corollary of Hayashi's Proposition 1.1(b) (`prop_1_1_b`). -/
theorem theorem_4_2_homo (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) = σ2 • (Xᵀ * X)⁻¹ :=
  prop_1_1_b X hX β he

omit [DecidableEq n] in
/-- Hansen, (4.20)–(4.21), p. 107 (Exercise 4.5): under `E[e | X] = 0`, `var[e | X] = Σσ²`,
`E[β̂ | X] = β` and `var[β̂ | X] = σ²(X'X)⁻¹(X'ΣX)(X'X)⁻¹`. -/
theorem eq_4_20_4_21 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {σ2 : ℝ}
    {V : Matrix n n ℝ} (hD : varMat P e = σ2 • V) :
    meanVec P (fun ω => olsCoef X (X *ᵥ β + e ω)) = β ∧
      varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) =
        σ2 • ((Xᵀ * X)⁻¹ * (Xᵀ * V * X) * (Xᵀ * X)⁻¹) := by
  classical
  refine ⟨theorem_4_1 X hX β (fun i => (hL i).integrable one_le_two) h0, ?_⟩
  rw [theorem_4_2 X hX β hL hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-! ### Generalized least squares (§4.9) -/

/-- Hansen, (4.22), p. 108: GLS is least squares in the transformed equation `ỹ = X̃β + ẽ` with
`ỹ = CY`, `X̃ = CX`, where `C'C = Σ⁻¹` (Hansen takes `C = Σ^{−1/2}`):
`β̃_gls = (X̃'X̃)⁻¹X̃'ỹ = (X'Σ⁻¹X)⁻¹X'Σ⁻¹Y`. Corollary of Hayashi's (1.6.5) (`eq_1_6_5`). -/
theorem eq_4_22 (X : Matrix n k ℝ) {V C : Matrix n n ℝ} (hC : Cᵀ * C = V⁻¹) (y : n → ℝ) :
    olsCoef (C * X) (C *ᵥ y) = glsCoef X V y :=
  (eq_1_6_5 X hC y).symm

/-- Hansen, (4.23)–(4.24), p. 108: `E[β̃_gls | X] = β` and `var[β̃_gls | X] = σ²(X'Σ⁻¹X)⁻¹`.
Corollary of Hayashi's Proposition 1.7(a)–(b). -/
theorem eq_4_23_4_24 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    {σ2 : ℝ} {V : Matrix n n ℝ} (he : ErrorMoments n P e σ2 V) :
    meanVec P (fun ω => glsCoef X V (X *ᵥ β + e ω)) = β ∧
      varMat P (fun ω => glsCoef X V (X *ᵥ β + e ω)) = σ2 • (Xᵀ * V⁻¹ * X)⁻¹ := by
  have hXV := gls_det_ne_zero X hX he.posDef
  exact ⟨prop_1_7_a X hXV β (fun i => (he.memLp i).integrable one_le_two) he.mean_zero,
    prop_1_7_b X hXV β he⟩

/-- Hansen, p. 108: with independent observations and known variances, `Σ = D = diag(σᵢ²)`,
`β̃_gls = (Σ σᵢ⁻²XᵢXᵢ')⁻¹(Σ σᵢ⁻²XᵢYᵢ)`. -/
theorem mom_gls_diag (X : Matrix n k ℝ) {s : n → ℝ} (hs : ∀ i, s i ≠ 0) (y : n → ℝ) :
    glsCoef X (diagonal s) y =
      (∑ i, (s i)⁻¹ • vecMulVec (X i) (X i))⁻¹ *ᵥ ∑ i, ((s i)⁻¹ * y i) • X i := by
  have hinv : (diagonal s)⁻¹ = diagonal fun i => (s i)⁻¹ := by
    apply inv_eq_left_inv
    rw [diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hs i)
  rw [glsCoef, hinv, mom_XDX_sum]
  congr 1
  ext a
  simp only [mulVec, dotProduct, mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Residuals and prediction errors (§4.10) -/

/-- `Mᵢᵢ = 1 − hᵢᵢ` (Hansen, p. 109; (3.40)). -/
theorem mom_annMat_diag (X : Matrix n k ℝ) (i : n) : annMat X i i = 1 - leverage X i := by
  rw [annMat, Matrix.sub_apply, one_apply_eq, eq_1_2_20]

/-- Hansen, (4.25), p. 108: `ê = Me`, so `E[ê | X] = 0` and `var[ê | X] = MDM`. -/
theorem eq_4_25 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ}
    (hD : varMat P e = D) :
    meanVec P (fun ω => olsResid X (X *ᵥ β + e ω)) = 0 ∧
      varMat P (fun ω => olsResid X (X *ᵥ β + e ω)) = annMat X * D * annMat X := by
  have hr : (fun ω => olsResid X (X *ᵥ β + e ω)) = fun ω => 0 + annMat X *ᵥ e ω := by
    funext ω
    rw [zero_add, alg_resid_eq_ann_err X hX]
  rw [hr, moments_meanVec_affine (fun i => (hL i).integrable one_le_two), moments_varMat_affine hL,
    hD, idem_annMat_transpose, show meanVec P e = 0 from funext h0, mulVec_zero, zero_add]
  exact ⟨rfl, rfl⟩

/-- Hansen, (4.26)–(4.27), p. 109: under homoskedasticity `var[ê | X] = Mσ²` and
`var[êᵢ | X] = E[êᵢ² | X] = (1 − hᵢᵢ)σ²`: the residuals are heteroskedastic, and `êᵢ²` is
biased for `σ²`. -/
theorem eq_4_26_4_27 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    varMat P (fun ω => olsResid X (X *ᵥ β + e ω)) = σ2 • annMat X ∧
      ∀ i, ∫ ω, olsResid X (X *ᵥ β + e ω) i ^ 2 ∂P = (1 - leverage X i) * σ2 := by
  have hD : varMat P e = σ2 • 1 := by rw [he.var_eq]
  refine ⟨?_, fun i => ?_⟩
  · rw [(eq_4_25 X hX β he.memLp he.mean_zero hD).2, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, idem_annMat_idempotent X hX]
  · have h := mom_sq_linear he.memLp he.mean_zero hD (annMat X i)
    have e1 : ∀ ω, olsResid X (X *ᵥ β + e ω) i = annMat X i ⬝ᵥ e ω := fun ω => by
      rw [alg_resid_eq_ann_err X hX]
      rfl
    simp_rw [e1, h]
    have hdot : annMat X i ⬝ᵥ annMat X i = annMat X i i := by
      conv_rhs => rw [← idem_annMat_idempotent X hX]
      rw [mul_apply, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← transpose_apply (annMat X) i j, idem_annMat_transpose]
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hdot, mom_annMat_diag, mul_comm]

/-- Hansen, p. 109: the prediction errors are `ẽ = M*ê = M*Me` with `M* = diag((1 − hᵢᵢ)⁻¹)`
(when every `hᵢᵢ < 1`); hence `E[ẽ | X] = 0`, `var[ẽ | X] = M*MDMM*`, and under
homoskedasticity `var[ẽ | X] = M*MM*σ²` and `var[ẽᵢ | X] = (1 − hᵢᵢ)⁻¹σ²`. -/
theorem mom_loo_moments (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ} (hD : varMat P e = D) :
    (fun ω i => looResid X (X *ᵥ β + e ω) i) =
        (fun ω => (diagonal (fun i => (1 - leverage X i)⁻¹) * annMat X) *ᵥ e ω) ∧
      meanVec P (fun ω i => looResid X (X *ᵥ β + e ω) i) = 0 ∧
      varMat P (fun ω i => looResid X (X *ᵥ β + e ω) i) =
        diagonal (fun i => (1 - leverage X i)⁻¹) * annMat X * D * annMat X *
          diagonal (fun i => (1 - leverage X i)⁻¹) := by
  set Ms := diagonal (fun i => (1 - leverage X i)⁻¹) with hMs
  have hrep : (fun ω i => looResid X (X *ᵥ β + e ω) i) = fun ω => (Ms * annMat X) *ᵥ e ω := by
    funext ω
    rw [(eq_3_45 X hX (X *ᵥ β + e ω) hlt).2, alg_resid_eq_ann_err X hX, mulVec_mulVec]
  have h0' : meanVec P e = 0 := funext h0
  refine ⟨hrep, ?_, ?_⟩
  · rw [hrep]
    have h := moments_meanVec_affine (fun i => (hL i).integrable one_le_two) 0 (Ms * annMat X)
    simp only [zero_add, h0', mulVec_zero] at h
    exact h
  · rw [hrep]
    have h := moments_varMat_affine hL 0 (Ms * annMat X)
    simp only [zero_add] at h
    rw [h, hD, transpose_mul, idem_annMat_transpose, diagonal_transpose]
    simp only [Matrix.mul_assoc]
    rfl

/-- Hansen, p. 109: under homoskedasticity `var[ẽᵢ | X] = E[ẽᵢ² | X] = (1 − hᵢᵢ)⁻¹σ²`. -/
theorem mom_loo_var_homo (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1)
    (i : n) : ∫ ω, looResid X (X *ᵥ β + e ω) i ^ 2 ∂P = (1 - leverage X i)⁻¹ * σ2 := by
  have hq : 1 - leverage X i ≠ 0 := sub_ne_zero.mpr (hlt i).ne'
  have e1 : ∀ ω, looResid X (X *ᵥ β + e ω) i =
      (1 - leverage X i)⁻¹ * olsResid X (X *ᵥ β + e ω) i := fun ω =>
    (theorem_3_7 X hX _ i (hlt i)).2
  simp_rw [e1, mul_pow]
  rw [integral_const_mul, (eq_4_26_4_27 X hX β he).2 i]
  field_simp

/-- Hansen, (4.28), p. 109: the standardized residuals `ēᵢ = (1 − hᵢᵢ)^{−1/2}êᵢ`. -/
noncomputable def stdResid (X : Matrix n k ℝ) (y : n → ℝ) (i : n) : ℝ :=
  (Real.sqrt (1 - leverage X i))⁻¹ * olsResid X y i

/-- Hansen, (4.29), p. 109: `ē = M*^{1/2}Me`; under homoskedasticity
`var[ēᵢ | X] = E[ēᵢ² | X] = σ²`, so the standardized residuals have the bias and variance of the
errors. -/
theorem eq_4_29 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    (∀ ω, (fun i => stdResid X (X *ᵥ β + e ω) i) =
      (diagonal (fun i => (Real.sqrt (1 - leverage X i))⁻¹) * annMat X) *ᵥ e ω) ∧
      ∀ i, ∫ ω, stdResid X (X *ᵥ β + e ω) i ^ 2 ∂P = σ2 := by
  refine ⟨fun ω => ?_, fun i => ?_⟩
  · funext i
    rw [← mulVec_mulVec, mulVec_diagonal, stdResid, alg_resid_eq_ann_err X hX]
  · have hq : 0 < 1 - leverage X i := sub_pos.mpr (hlt i)
    simp_rw [stdResid, mul_pow]
    rw [integral_const_mul, (eq_4_26_4_27 X hX β he).2 i, inv_pow, Real.sq_sqrt hq.le]
    field_simp

/-! ### Estimation of the error variance (§4.11) -/

/-- Hansen, (4.30), p. 110: `E[σ̂² | X] = n⁻¹tr(MD) = n⁻¹Σᵢ(1 − hᵢᵢ)σᵢ²` (the second form for
`D = diag(σᵢ²)`). -/
theorem eq_4_30 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ}
    (hD : varMat P e = D) :
    ∫ ω, sigmaHat2 X (X *ᵥ β + e ω) ∂P = (Fintype.card n : ℝ)⁻¹ * (annMat X * D).trace := by
  simp_rw [eq_3_28 X hX β]
  rw [integral_const_mul, mom_quadForm hL h0 hD]

/-- Hansen, (4.30), p. 110, diagonal case: `E[σ̂² | X] = n⁻¹Σᵢ(1 − hᵢᵢ)σᵢ²`. -/
theorem eq_4_30_diag (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {s : n → ℝ}
    (hD : varMat P e = diagonal s) :
    ∫ ω, sigmaHat2 X (X *ᵥ β + e ω) ∂P =
      (Fintype.card n : ℝ)⁻¹ * ∑ i, (1 - leverage X i) * s i := by
  rw [eq_4_30 X hX β hL h0 hD]
  congr 1
  simp only [trace, diag, mul_diagonal, mom_annMat_diag]

/-- Hansen, p. 110: under homoskedasticity `E[σ̂² | X] = σ²(n − k)/n`; `σ̂²` is biased towards
zero. -/
theorem mom_sigmaHat2_homo (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    ∫ ω, sigmaHat2 X (X *ᵥ β + e ω) ∂P =
      σ2 * (((Fintype.card n : ℝ) - Fintype.card k) / Fintype.card n) := by
  rw [eq_4_30 X hX β he.memLp he.mean_zero he.var_eq, Matrix.mul_smul, Matrix.mul_one,
    trace_smul, idem_trace_annMat X hX, smul_eq_mul]
  ring

/-- Hansen, (4.31), p. 110: `s² = (n − k)⁻¹Σêᵢ²` is unbiased, `E[s² | X] = σ²` (Hayashi's
Proposition 1.2, `prop_1_2`). -/
theorem eq_4_31 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) (hnk : Fintype.card k < Fintype.card n) :
    ∫ ω, olsS2 X (X *ᵥ β + e ω) ∂P = σ2 :=
  prop_1_2 X hX β he hnk

/-- Hansen, p. 111: `σ̄² = n⁻¹Σēᵢ² = n⁻¹Σ(1 − hᵢᵢ)⁻¹êᵢ²`. -/
noncomputable def sigmaBar2 (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * ∑ i, (1 - leverage X i)⁻¹ * olsResid X y i ^ 2

/-- Hansen, (4.32), p. 111 (Exercise 4.9): in the homoskedastic linear regression model,
`E[σ̄² | X] = σ²` (when every `hᵢᵢ < 1`), and `σ̄² = n⁻¹Σēᵢ²`. -/
theorem eq_4_32 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    (∀ y, sigmaBar2 X y = (Fintype.card n : ℝ)⁻¹ * ∑ i, stdResid X y i ^ 2) ∧
      ∫ ω, sigmaBar2 X (X *ᵥ β + e ω) ∂P = σ2 := by
  refine ⟨fun y => ?_, ?_⟩
  · simp only [sigmaBar2, stdResid, mul_pow, inv_pow]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.sq_sqrt (sub_pos.mpr (hlt i)).le]
  · have hint : ∀ i, Integrable (fun ω => (1 - leverage X i)⁻¹ *
        olsResid X (X *ᵥ β + e ω) i ^ 2) P := fun i => by
      refine Integrable.const_mul ?_ _
      have e1 : ∀ ω, olsResid X (X *ᵥ β + e ω) i = annMat X i ⬝ᵥ e ω := fun ω => by
        rw [alg_resid_eq_ann_err X hX]
        rfl
      simp_rw [e1]
      have hm : MemLp (fun ω => annMat X i ⬝ᵥ e ω) 2 P := by
        simp only [dotProduct]
        exact memLp_finsetSum _ fun j _ => (he.memLp j).const_mul _
      exact (hm.integrable_mul hm).congr (ae_of_all _ fun ω => by simp [sq])
    simp only [sigmaBar2]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
    simp_rw [integral_const_mul, (eq_4_26_4_27 X hX β he).2]
    have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have : ∀ i, (1 - leverage X i)⁻¹ * ((1 - leverage X i) * σ2) = σ2 := fun i => by
      field_simp [sub_ne_zero.mpr (hlt i).ne']
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

/-! ### Mean-square forecast error (§4.12) -/

omit [DecidableEq k] in
/-- `E[(x'(Z − E Z))²] = x'var[Z]x` for a square-integrable random vector `Z`. -/
theorem mom_quad_var {Z : Ω → k → ℝ} (hZ : ∀ a, MemLp (fun ω => Z ω a) 2 P) (x : k → ℝ) :
    ∫ ω, (x ⬝ᵥ (Z ω - meanVec P Z)) ^ 2 ∂P = x ⬝ᵥ (varMat P Z *ᵥ x) := by
  classical
  have hW : ∀ a, MemLp (fun ω => (Z ω - meanVec P Z) a) 2 P := fun a => by
    exact (hZ a).sub (memLp_const (meanVec P Z a))
  have hW0 : ∀ a, ∫ ω, (Z ω - meanVec P Z) a ∂P = 0 := fun a => by
    simp only [Pi.sub_apply]
    rw [integral_sub ((hZ a).integrable one_le_two) (integrable_const _), integral_const]
    simp [meanVec]
  have hVW : varMat P (fun ω => Z ω - meanVec P Z) = varMat P Z := by
    have h := moments_varMat_affine hZ (-meanVec P Z) (1 : Matrix k k ℝ)
    simp only [one_mulVec, Matrix.one_mul, transpose_one, Matrix.mul_one] at h
    rw [← h]
    congr 1
    funext ω
    abel
  exact mom_sq_linear hW hW0 hVW x

omit [DecidableEq n] in
/-- **Theorem 4.6** (Hansen, p. 112), first part, conditionally on the sample regressors `X`: let
the out-of-sample observation `(Xₙ₊₁, eₙ₊₁)`, `Yₙ₊₁ = Xₙ₊₁'β + eₙ₊₁`, be independent of the sample
errors `e`, with finite second moments. The forecast error of `Ỹₙ₊₁ = Xₙ₊₁'β̂` is
`ẽₙ₊₁ = eₙ₊₁ − Xₙ₊₁'(β̂ − β)`, and (4.33)–(4.34)
`MSFEₙ = E[ẽₙ₊₁²] = E[eₙ₊₁²] + E[Xₙ₊₁'V_β̂Xₙ₊₁]` with `V_β̂ = var[β̂ | X]`. -/
theorem theorem_4_6 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0)
    {x0 : Ω → k → ℝ} {e0 : Ω → ℝ} (hx0 : ∀ a, MemLp (fun ω => x0 ω a) 2 P) (he0 : MemLp e0 2 P)
    (hind : IndepFun (fun ω => (x0 ω, e0 ω)) e P) :
    ∫ ω, (x0 ω ⬝ᵥ β + e0 ω - x0 ω ⬝ᵥ olsCoef X (X *ᵥ β + e ω)) ^ 2 ∂P =
      ∫ ω, e0 ω ^ 2 ∂P +
        ∫ ω, x0 ω ⬝ᵥ (varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) *ᵥ x0 ω) ∂P := by
  classical
  set A := (Xᵀ * X)⁻¹ * Xᵀ with hA
  set d : Ω → k → ℝ := fun ω => A *ᵥ e ω with hd
  have hdL : ∀ a, MemLp (fun ω => d ω a) 2 P := fun a => by
    simp only [hd, mulVec, dotProduct]
    exact memLp_finsetSum _ fun i _ => (hL i).const_mul _
  have hd0 : ∀ a, ∫ ω, d ω a ∂P = 0 := fun a => by
    have h := moments_meanVec_affine (fun i => (hL i).integrable one_le_two) 0 A
    have h' := congrFun h a
    simp only [zero_add, show meanVec P e = 0 from funext h0, mulVec_zero, Pi.zero_apply] at h'
    exact h'
  have hrep : ∀ ω, x0 ω ⬝ᵥ β + e0 ω - x0 ω ⬝ᵥ olsCoef X (X *ᵥ β + e ω) =
      e0 ω - x0 ω ⬝ᵥ d ω := fun ω => by
    rw [eq_4_6 X hX β (e ω), dotProduct_add]
    ring
  have hV : varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) = varMat P d := by
    rw [moments_ols_affine X hX]
    have h1 := moments_varMat_affine hL β A
    have h2 := moments_varMat_affine hL 0 A
    simp only [zero_add] at h2
    rw [h1, ← h2]
  -- independence of products
  have hind2 : ∀ (φ : (k → ℝ) × ℝ → ℝ) (ψ : (n → ℝ) → ℝ), Measurable φ → Measurable ψ →
      IndepFun (fun ω => φ (x0 ω, e0 ω)) (fun ω => ψ (e ω)) P :=
    fun φ ψ hφ hψ => hind.comp hφ hψ
  have hmd : ∀ a, Measurable fun v : n → ℝ => (A *ᵥ v) a := fun a => by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  -- the three terms
  have hint1 : ∀ a, Integrable (fun ω => e0 ω * x0 ω a * d ω a) P := fun a => by
    have hi := hind2 (fun p => p.2 * p.1 a) (fun v => (A *ᵥ v) a)
      (measurable_snd.mul ((measurable_pi_apply a).comp measurable_fst)) (hmd a)
    exact hi.integrable_mul (he0.integrable_mul (hx0 a)) ((hdL a).integrable one_le_two)
  have hint2 : ∀ a b, Integrable (fun ω => x0 ω a * x0 ω b * (d ω a * d ω b)) P := fun a b => by
    have hi := hind2 (fun p => p.1 a * p.1 b) (fun v => (A *ᵥ v) a * (A *ᵥ v) b)
      (((measurable_pi_apply a).comp measurable_fst).mul
        ((measurable_pi_apply b).comp measurable_fst)) ((hmd a).mul (hmd b))
    exact hi.integrable_mul ((hx0 a).integrable_mul (hx0 b)) ((hdL a).integrable_mul (hdL b))
  have hcross : ∫ ω, e0 ω * (x0 ω ⬝ᵥ d ω) ∂P = 0 := by
    simp only [dotProduct, Finset.mul_sum]
    rw [integral_finsetSum _ fun a _ => by simpa [mul_assoc] using hint1 a]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hi := hind2 (fun p => p.2 * p.1 a) (fun v => (A *ᵥ v) a)
      (measurable_snd.mul ((measurable_pi_apply a).comp measurable_fst)) (hmd a)
    rw [show (fun ω => e0 ω * (x0 ω a * d ω a)) = fun ω => e0 ω * x0 ω a * d ω a from
      funext fun ω => by ring, hi.integral_fun_mul_eq_mul_integral
        (he0.integrable_mul (hx0 a)).aestronglyMeasurable (hdL a).aestronglyMeasurable]
    simp only [hd] at hd0 ⊢
    rw [hd0 a, mul_zero]
  have hsq : ∫ ω, (x0 ω ⬝ᵥ d ω) ^ 2 ∂P = ∫ ω, x0 ω ⬝ᵥ (varMat P d *ᵥ x0 ω) ∂P := by
    have e1 : ∀ ω, (x0 ω ⬝ᵥ d ω) ^ 2 = ∑ a, ∑ b, x0 ω a * x0 ω b * (d ω a * d ω b) := by
      intro ω
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have e2 : ∀ ω, x0 ω ⬝ᵥ (varMat P d *ᵥ x0 ω) =
        ∑ a, ∑ b, varMat P d a b * (x0 ω a * x0 ω b) := by
      intro ω
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [e1, e2]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint2 a b,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        (show Integrable (fun ω => varMat P d a b * (x0 ω a * x0 ω b)) P from
          ((hx0 a).integrable_mul (hx0 b)).const_mul _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hint2 a b,
      integral_finsetSum _ fun b _ =>
        (show Integrable (fun ω => varMat P d a b * (x0 ω a * x0 ω b)) P from
          ((hx0 a).integrable_mul (hx0 b)).const_mul _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hi := hind2 (fun p => p.1 a * p.1 b) (fun v => (A *ᵥ v) a * (A *ᵥ v) b)
      (((measurable_pi_apply a).comp measurable_fst).mul
        ((measurable_pi_apply b).comp measurable_fst)) ((hmd a).mul (hmd b))
    rw [hi.integral_fun_mul_eq_mul_integral ((hx0 a).integrable_mul (hx0 b)).aestronglyMeasurable
      ((hdL a).integrable_mul (hdL b)).aestronglyMeasurable, integral_const_mul]
    have hv : varMat P d a b = ∫ ω, d ω a * d ω b ∂P := by
      simp only [varMat, crossCov, of_apply]
      rw [covariance_eq_sub (hdL a) (hdL b), hd0 a, zero_mul, sub_zero]
      rfl
    rw [hv]
    ring
  simp_rw [hrep]
  have hexp : ∀ ω, (e0 ω - x0 ω ⬝ᵥ d ω) ^ 2 =
      e0 ω ^ 2 - 2 * (e0 ω * (x0 ω ⬝ᵥ d ω)) + (x0 ω ⬝ᵥ d ω) ^ 2 := fun ω => by ring
  have hI1 : Integrable (fun ω => e0 ω ^ 2) P :=
    (he0.integrable_mul he0).congr (ae_of_all _ fun ω => by simp [sq])
  have hI2 : Integrable (fun ω => e0 ω * (x0 ω ⬝ᵥ d ω)) P := by
    simp only [dotProduct, Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => by simpa [mul_assoc] using hint1 a
  have hI3 : Integrable (fun ω => (x0 ω ⬝ᵥ d ω) ^ 2) P := by
    have e1 : (fun ω => (x0 ω ⬝ᵥ d ω) ^ 2) =
        fun ω => ∑ a, ∑ b, x0 ω a * x0 ω b * (d ω a * d ω b) := by
      funext ω
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e1]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint2 a b
  simp_rw [hexp]
  have hI12 : Integrable (fun ω => e0 ω ^ 2 - 2 * (e0 ω * (x0 ω ⬝ᵥ d ω))) P :=
    hI1.sub (hI2.const_mul 2)
  rw [integral_add hI12 hI3, integral_sub hI1 (hI2.const_mul 2),
    integral_const_mul, hcross, hsq, hV]
  ring

/-- Hansen, p. 112, the in-sample analogue of (4.34): for observation `i` with `hᵢᵢ < 1` and
`D = diag(σ₁², …, σₙ²)`, the prediction error `ẽᵢ = eᵢ − Xᵢ'(β̂₍₋ᵢ₎ − β)` has
`E[ẽᵢ² | X] = σᵢ² + Xᵢ'V_{β̂(−i)}Xᵢ` with `V_{β̂(−i)} = var[β̂₍₋ᵢ₎ | X]`: the cross term vanishes
because `β̂₍₋ᵢ₎` does not involve `eᵢ`, which is uncorrelated with the other errors. -/
theorem mom_loo_msfe (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {s : n → ℝ}
    (hD : varMat P e = diagonal s) (i : n) (hi : leverage X i < 1) :
    ∫ ω, looResid X (X *ᵥ β + e ω) i ^ 2 ∂P =
      s i + X i ⬝ᵥ (varMat P (fun ω => looCoef X (X *ᵥ β + e ω) i) *ᵥ X i) := by
  set Xs := X.submatrix (fun j : {j // j ≠ i} => j.1) id with hXs
  have hXsd : (Xsᵀ * Xs).det ≠ 0 := (lev_loo_rank_iff X hX i).mpr hi
  set As := (Xsᵀ * Xs)⁻¹ * Xsᵀ with hAs
  set es : Ω → {j // j ≠ i} → ℝ := fun ω j => e ω j.1 with hes
  have hesL : ∀ j, MemLp (fun ω => es ω j) 2 P := fun j => hL j.1
  have hes0 : ∀ j, ∫ ω, es ω j ∂P = 0 := fun j => h0 j.1
  have hys : ∀ ω, (fun j : {j // j ≠ i} => (X *ᵥ β + e ω) j.1) = Xs *ᵥ β + es ω := fun ω => by
    funext j
    simp [hXs, hes, mulVec, dotProduct]
  have hloo : ∀ ω, looCoef X (X *ᵥ β + e ω) i = β + As *ᵥ es ω := fun ω => by
    rw [looCoef, hys ω, eq_4_6 Xs hXsd β (es ω)]
  set c : {j // j ≠ i} → ℝ := X i ᵥ* As with hc
  have hres : ∀ ω, looResid X (X *ᵥ β + e ω) i = e ω i - ∑ j, c j * es ω j := fun ω => by
    rw [looResid, hloo ω, dotProduct_add, dotProduct_mulVec]
    simp only [Pi.add_apply, dotProduct, mulVec, hc]
    ring
  have hsumL : MemLp (fun ω => ∑ j, c j * es ω j) 2 P :=
    memLp_finsetSum _ fun j _ => (hesL j).const_mul _
  -- the variance term
  have hZ : ∀ a, MemLp (fun ω => looCoef X (X *ᵥ β + e ω) i a) 2 P := fun a => by
    simp_rw [hloo]
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact MemLp.add (memLp_const _) (memLp_finsetSum _ fun j _ => (hesL j).const_mul _)
  have hmean : meanVec P (fun ω => looCoef X (X *ᵥ β + e ω) i) = β := by
    simp_rw [hloo]
    rw [moments_meanVec_affine (fun j => (hesL j).integrable one_le_two),
      show meanVec P es = 0 from funext hes0, mulVec_zero, add_zero]
  have hvar := mom_quad_var hZ (X i)
  rw [hmean] at hvar
  have hvar' : ∫ ω, (∑ j, c j * es ω j) ^ 2 ∂P =
      X i ⬝ᵥ (varMat P (fun ω => looCoef X (X *ᵥ β + e ω) i) *ᵥ X i) := by
    rw [← hvar]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change (∑ j, c j * es ω j) ^ 2 = (X i ⬝ᵥ (looCoef X (X *ᵥ β + e ω) i - β)) ^ 2
    rw [hloo ω, add_sub_cancel_left, dotProduct_mulVec, hc]
    rfl
  -- the cross term
  have hcross : ∫ ω, e ω i * ∑ j, c j * es ω j ∂P = 0 := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => by
      simpa [mul_left_comm] using ((hL i).integrable_mul (hesL j)).const_mul (c j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show (fun ω => e ω i * (c j * es ω j)) = fun ω => c j * (e ω i * e ω j.1) from
      funext fun ω => by simp only [hes]; ring, integral_const_mul, mom_second hL h0 hD,
      diagonal_apply_ne _ (Ne.symm j.2), mul_zero]
  have hI1 : Integrable (fun ω => e ω i ^ 2) P :=
    ((hL i).integrable_mul (hL i)).congr (ae_of_all _ fun ω => by simp [sq])
  have hI2 : Integrable (fun ω => e ω i * ∑ j, c j * es ω j) P := (hL i).integrable_mul hsumL
  have hI3 : Integrable (fun ω => (∑ j, c j * es ω j) ^ 2) P :=
    (hsumL.integrable_mul hsumL).congr (ae_of_all _ fun ω => by simp [sq])
  have hexp : ∀ ω, (e ω i - ∑ j, c j * es ω j) ^ 2 =
      e ω i ^ 2 - 2 * (e ω i * ∑ j, c j * es ω j) + (∑ j, c j * es ω j) ^ 2 := fun ω => by ring
  simp_rw [hres, hexp]
  have hI12 : Integrable (fun ω => e ω i ^ 2 - 2 * (e ω i * ∑ j, c j * es ω j)) P :=
    hI1.sub (hI2.const_mul 2)
  rw [integral_add hI12 hI3, integral_sub hI1 (hI2.const_mul 2), integral_const_mul, hcross,
    hvar']
  have hii : ∫ ω, e ω i ^ 2 ∂P = s i := by
    rw [← diagonal_apply_eq s i, ← mom_second hL h0 hD i i]
    simp [sq]
  rw [hii]
  ring

/-- **Theorem 4.6** (Hansen, p. 112), second part, conditionally on `X` with
`D = diag(σ₁², …, σₙ²)` and every `hᵢᵢ < 1`: the mean squared prediction error
`σ̃² = n⁻¹Σẽᵢ²` (3.46) has `E[σ̃² | X] = n⁻¹Σᵢ(σᵢ² + Xᵢ'V_{β̂(−i)}Xᵢ)`, the average
mean-square forecast error of predicting each observation from the other `n − 1`. Hansen's
`E[σ̃²] = MSFEₙ₋₁` is this identity averaged over i.i.d. draws of the regressors, where every
term has the same expectation. -/
theorem theorem_4_6_loo (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {s : n → ℝ}
    (hD : varMat P e = diagonal s) (hlt : ∀ i, leverage X i < 1) :
    ∫ ω, looSigma2 X (X *ᵥ β + e ω) ∂P = (Fintype.card n : ℝ)⁻¹ *
      ∑ i, (s i + X i ⬝ᵥ (varMat P (fun ω => looCoef X (X *ᵥ β + e ω) i) *ᵥ X i)) := by
  have hint : ∀ i, Integrable (fun ω => looResid X (X *ᵥ β + e ω) i ^ 2) P := fun i => by
    have e1 : ∀ ω, looResid X (X *ᵥ β + e ω) i =
        (1 - leverage X i)⁻¹ * (annMat X i ⬝ᵥ e ω) := fun ω => by
      rw [(theorem_3_7 X hX _ i (hlt i)).2, alg_resid_eq_ann_err X hX]
      rfl
    have hm : MemLp (fun ω => (1 - leverage X i)⁻¹ * (annMat X i ⬝ᵥ e ω)) 2 P := by
      simp only [dotProduct]
      exact (memLp_finsetSum _ fun j _ => (hL j).const_mul _).const_mul _
    simp_rw [e1]
    exact (hm.integrable_mul hm).congr (ae_of_all _ fun ω => by simp [sq])
  simp only [looSigma2]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mom_loo_msfe X hX β hL h0 hD i (hlt i)

end Hansen.LeastSquaresRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sparse dummies, measures of fit and multicollinearity

Hansen, *Econometrics* (2022), §4.16, pp. 117–119 (sparse dummy variables), §4.18, p. 121
(`R²`, `R̄²`, `R̃²`) and §4.20, pp. 123–124 (multicollinearity).

Proved:
* §4.16, the regression `Y = β₁D + β₂ + e` with a dummy equal to one for a single observation
  `i₀` (`n₁ = 1`): `(X'X)⁻¹ = (n − 1)⁻¹[n −1; −1 1]`, `V_β̂₁ = σ²n/(n − 1)`, `hᵢ₀ᵢ₀ = 1`,
  `êᵢ₀ = 0`, `Σ XᵢXᵢ'êᵢ² = [0 0; 0 (n − 2)s²]`, `V̂^HC1 = s²n/(n − 1)²[1 −1; −1 1]`,
  `E[V̂^HC1_β̂₁ | X] = V_β̂₁/(n − 1)`, and the HC1 variance estimate of `β̂₁ + β̂₂` is `0` while its
  variance is `σ²` (`sparse_dummy`);
* §4.18: `R̄² = 1 − s²/σ̃²_Y = 1 − (n − 1)(1 − R²)/(n − k) ≤ R²`; **the second printed form of
  `R̄²` has the degrees of freedom swapped**: it exceeds `R²` whenever `k ≥ 2` and the fit is
  imperfect (`fit_rbarSq_printed_false`, with a concrete regression in
  `fit_rbarSq_printed_instance`); `R̃²` can be negative (`fit_rtildeSq_intercept`: always, in
  the intercept-only model);
* §4.20: with `n⁻¹X'X = [1 ρ; ρ 1]`, `var[β̂ | X] = σ²/(n(1 − ρ²))[1 −ρ; −ρ 1]`, and the variance of
  each coefficient tends to infinity as `ρ → 1` (`eq_4_20_var`, `eq_4_20_tendsto`).
-/

namespace Hansen.LeastSquaresRegression

open Matrix MeasureTheory ProbabilityTheory Filter Topology Hayashi.FiniteSampleOLS
  Econometrics.MatrixAlgebra Hansen.LeastSquaresAlgebra

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-! ### §4.16 Sparse dummy variables -/

/-- Hansen, (4.45), p. 118: the regressors `(Dᵢ, 1)` of the dummy-variable regression with a
dummy equal to one for the single observation `i₀` (`n₁ = 1`). -/
def sparseX (i₀ : n) : Matrix n (Fin 2) ℝ :=
  Matrix.of fun i j => ![if i = i₀ then 1 else 0, 1] j

/-- The sum of `f` over the observations other than `i₀`. -/
theorem sparse_sum_ne (i₀ : n) (f : n → ℝ) :
    ∑ i, f i = f i₀ + ∑ i, (if i = i₀ then 0 else f i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
  simp only [↓reduceIte, add_zero]
  exact Finset.sum_congr rfl fun i hi => by
    simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]

/-- Hansen, p. 118, the sparse dummy regression: `X'X = [1 1; 1 n]` and
`(X'X)⁻¹ = (n − 1)⁻¹[n −1; −1 1]` (for `n ≥ 2`). -/
theorem sparse_gram (i₀ : n) (hn : 2 ≤ Fintype.card n) :
    (sparseX i₀)ᵀ * sparseX i₀ = !![1, 1; 1, (Fintype.card n : ℝ)] ∧
      ((sparseX i₀)ᵀ * sparseX i₀)⁻¹ =
        ((Fintype.card n : ℝ) - 1)⁻¹ • !![(Fintype.card n : ℝ), -1; -1, 1] := by
  have hG : (sparseX i₀)ᵀ * sparseX i₀ = !![1, 1; 1, (Fintype.card n : ℝ)] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sparseX, mul_apply, Finset.sum_ite_eq']
  refine ⟨hG, ?_⟩
  have hn1 : (Fintype.card n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
    linarith
  rw [hG]
  apply inv_eq_left_inv
  ext a b
  fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Hansen, §4.16, pp. 118–119, the sparse dummy regression with `n₁ = 1` under
homoskedasticity (`n ≥ 3`): `V_β̂₁ = σ²n/(n − 1)`; the dummy observation has `hᵢ₀ᵢ₀ = 1` and
`êᵢ₀ = 0`; `Σ XᵢXᵢ'êᵢ² = [0 0; 0 (n − 2)s²]`; `V̂^HC1 = s²n/(n − 1)²[1 −1; −1 1]`, so
`E[V̂^HC1_β̂₁ | X] = σ²n/(n − 1)² = V_β̂₁/(n − 1)`; for `θ̂ = β̂₁ + β̂₂` the HC1 estimate (the
sum of the four entries) is `0`, while `var[θ̂ | X] = σ²`. -/
theorem sparse_dummy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (i₀ : n) (hn : 3 ≤ Fintype.card n) (β : Fin 2 → ℝ) {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) :
    varMat P (fun ω => olsCoef (sparseX i₀) (sparseX i₀ *ᵥ β + e ω)) 0 0 =
        σ2 * ((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1)) ∧
      leverage (sparseX i₀) i₀ = 1 ∧ (∀ y, olsResid (sparseX i₀) y i₀ = 0) ∧
      (∀ y, ∑ i, olsResid (sparseX i₀) y i ^ 2 • vecMulVec (sparseX i₀ i) (sparseX i₀ i) =
        !![0, 0; 0, ((Fintype.card n : ℝ) - 2) * olsS2 (sparseX i₀) y]) ∧
      (∀ y, covHC1 (sparseX i₀) y = (olsS2 (sparseX i₀) y * Fintype.card n /
        ((Fintype.card n : ℝ) - 1) ^ 2) • !![1, -1; -1, 1]) ∧
      ∫ ω, covHC1 (sparseX i₀) (sparseX i₀ *ᵥ β + e ω) 0 0 ∂P =
        σ2 * Fintype.card n / ((Fintype.card n : ℝ) - 1) ^ 2 ∧
      (∀ y, ∑ a, ∑ b, covHC1 (sparseX i₀) y a b = 0) ∧
      ∑ a, ∑ b, varMat P (fun ω => olsCoef (sparseX i₀) (sparseX i₀ *ᵥ β + e ω)) a b = σ2 := by
  set X := sparseX i₀ with hXd
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN3 : (3 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hn
  have hN1 : N - 1 ≠ 0 := by linarith
  have hN2 : N - 2 ≠ 0 := by linarith
  obtain ⟨hG, hGi⟩ := sparse_gram i₀ (by omega)
  rw [← hXd, ← hN] at hG hGi
  have hX : (Xᵀ * X).det ≠ 0 := by
    rw [hG, det_fin_two_of]
    intro h
    apply hN1
    linarith
  have hcol : ∀ l, X l 0 = if l = i₀ then 1 else 0 := fun l => by simp [hXd, sparseX]
  have hdum := fun y => lev_single_dummy X hX i₀ 0 hcol y
  have hV : varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) = σ2 • (Xᵀ * X)⁻¹ :=
    prop_1_1_b X hX β he
  have hmeat : ∀ y, ∑ i, olsResid X y i ^ 2 • vecMulVec (X i) (X i) =
      !![0, 0; 0, (N - 2) * olsS2 X y] := by
    intro y
    have hssr : (N - 2) * olsS2 X y = ∑ i, olsResid X y i ^ 2 := by
      rw [olsS2, Fintype.card_fin, ← hN]
      push_cast
      field_simp
      simp [dotProduct, sq]
    rw [hssr]
    ext a b
    have hX0 : ∀ i, i ≠ i₀ → X i 0 = 0 := fun i hi => by simp [hXd, sparseX, hi]
    have hX1 : ∀ i, X i 1 = 1 := fun i => by simp [hXd, sparseX]
    have hr : olsResid X y i₀ = 0 := (hdum y).2
    have hterm : ∀ i, (olsResid X y i ^ 2 • vecMulVec (X i) (X i)) a b =
        if a = 1 ∧ b = 1 then olsResid X y i ^ 2 else 0 := by
      intro i
      rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      by_cases hi : i = i₀
      · rw [hi, hr]
        simp
      · fin_cases a <;> fin_cases b <;> simp [hX0 i hi, hX1]
    rw [Matrix.sum_apply]
    simp_rw [hterm]
    fin_cases a <;> fin_cases b <;> simp
  have hHC1 : ∀ y, covHC1 X y = (olsS2 X y * N / (N - 1) ^ 2) • !![1, -1; -1, 1] := by
    intro y
    rw [covHC1, covHC0, covSandwich, Fintype.card_fin, ← hN, hmeat y, hGi]
    ext a b
    fin_cases a <;> fin_cases b
    all_goals simp
    all_goals field_simp
  refine ⟨?_, (hdum 0).1, fun y => (hdum y).2, hmeat, hHC1, ?_, fun y => ?_, ?_⟩
  · rw [hV, hGi]
    simp only [Matrix.smul_apply, smul_eq_mul, of_apply, cons_val', cons_val_zero, empty_val',
      cons_val_fin_one]
    field_simp
  · simp_rw [hHC1]
    simp only [Matrix.smul_apply, smul_eq_mul, of_apply, cons_val', cons_val_zero, empty_val',
      cons_val_fin_one, mul_one]
    rw [integral_div, integral_mul_const, prop_1_2 X hX β he (by simp; omega)]
  · rw [hHC1]
    simp [Fin.sum_univ_two]
  · rw [hV, hGi]
    simp [Fin.sum_univ_two]
    field_simp
    ring

/-! ### §4.18 Measures of fit -/

/-- Hansen, p. 121: `R̄² = 1 − s²/σ̃²_Y` with `σ̃²_Y = (n − 1)⁻¹Σ(Yᵢ − Ȳ)²` (the first, correct,
form of the display). -/
noncomputable def rbarSq (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  1 - olsS2 X y / (tss y / ((Fintype.card n : ℝ) - 1))

/-- Hansen, p. 121: the second printed form of `R̄²`,
`1 − (n − 1)⁻¹Σêᵢ² / ((n − k)⁻¹Σ(Yᵢ − Ȳ)²)`, with the degrees of freedom swapped. -/
noncomputable def rbarSqPrinted (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  1 - ((Fintype.card n : ℝ) - 1)⁻¹ * (olsResid X y ⬝ᵥ olsResid X y) /
    (((Fintype.card n : ℝ) - Fintype.card k)⁻¹ * tss y)

/-- Hansen, p. 121: `R̃² = 1 − Σẽᵢ²/Σ(Yᵢ − Ȳ)² = 1 − σ̃²/σ̂²_Y`, with the prediction errors. -/
noncomputable def rtildeSq (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  1 - (∑ i, looResid X y i ^ 2) / tss y

omit [DecidableEq n] in
/-- Hansen, p. 121: `R̄² = 1 − s²/σ̃²_Y = 1 − ((n − 1)/(n − k))(1 − R²)`, and with at least one
regressor and `n > k`, `R̄² ≤ R²`. -/
theorem fit_rbarSq (X : Matrix n k ℝ) (y : n → ℝ) (hnk : Fintype.card k < Fintype.card n)
    (h1 : 1 < Fintype.card n) (ht : 0 < tss y) :
    rbarSq X y = 1 - ((Fintype.card n : ℝ) - 1) / ((Fintype.card n : ℝ) - Fintype.card k) *
        (1 - rsq X y) ∧
      (1 ≤ Fintype.card k → rbarSq X y ≤ rsq X y) := by
  have hn1 : (0 : ℝ) < (Fintype.card n : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card n := by exact_mod_cast h1
    linarith
  have hnk' : (0 : ℝ) < (Fintype.card n : ℝ) - Fintype.card k := by
    have : (Fintype.card k : ℝ) < Fintype.card n := by exact_mod_cast hnk
    linarith
  have he : rbarSq X y = 1 - ((Fintype.card n : ℝ) - 1) / ((Fintype.card n : ℝ) - Fintype.card k) *
      (1 - rsq X y) := by
    rw [rbarSq, rsq, olsS2]
    field_simp
    ring
  refine ⟨he, fun hk => ?_⟩
  rw [he]
  have hk' : (1 : ℝ) ≤ Fintype.card k := by exact_mod_cast hk
  have hr : 0 ≤ 1 - rsq X y := by
    rw [rsq, sub_sub_cancel]
    exact div_nonneg (alg_dot_self_nonneg _) ht.le
  have hq : 1 ≤ ((Fintype.card n : ℝ) - 1) / ((Fintype.card n : ℝ) - Fintype.card k) := by
    rw [le_div_iff₀ hnk']
    linarith
  nlinarith

omit [DecidableEq n] in
/-- Hansen, p. 121, **the printed second form of `R̄²` is false**: it equals
`1 − ((n − k)/(n − 1))(1 − R²)`, which with `k ≥ 2` regressors and an imperfect fit
(`Σêᵢ² > 0`) is strictly larger than `R²`, whereas `R̄² = 1 − s²/σ̃²_Y` is strictly smaller. -/
theorem fit_rbarSq_printed_false (X : Matrix n k ℝ) (y : n → ℝ)
    (hnk : Fintype.card k < Fintype.card n) (hk : 2 ≤ Fintype.card k) (ht : 0 < tss y)
    (hs : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    rbarSqPrinted X y = 1 - ((Fintype.card n : ℝ) - Fintype.card k) /
        ((Fintype.card n : ℝ) - 1) * (1 - rsq X y) ∧
      rsq X y < rbarSqPrinted X y ∧ rbarSq X y < rsq X y := by
  have hk' : (2 : ℝ) ≤ Fintype.card k := by exact_mod_cast hk
  have hnk' : (Fintype.card k : ℝ) < Fintype.card n := by exact_mod_cast hnk
  have hn1 : (0 : ℝ) < (Fintype.card n : ℝ) - 1 := by linarith
  have hnk0 : (0 : ℝ) < (Fintype.card n : ℝ) - Fintype.card k := by linarith
  have hr : 0 < 1 - rsq X y := by
    rw [rsq, sub_sub_cancel]
    exact div_pos hs ht
  have hp : rbarSqPrinted X y = 1 - ((Fintype.card n : ℝ) - Fintype.card k) /
      ((Fintype.card n : ℝ) - 1) * (1 - rsq X y) := by
    rw [rbarSqPrinted, rsq]
    field_simp
    ring
  refine ⟨hp, ?_, ?_⟩
  · rw [hp]
    have hq : ((Fintype.card n : ℝ) - Fintype.card k) / ((Fintype.card n : ℝ) - 1) < 1 := by
      rw [div_lt_one hn1]
      linarith
    nlinarith
  · rw [(fit_rbarSq X y hnk (by omega) ht).1]
    have hq : 1 < ((Fintype.card n : ℝ) - 1) / ((Fintype.card n : ℝ) - Fintype.card k) := by
      rw [one_lt_div hnk0]
      linarith
    nlinarith

/-- A concrete regression for `fit_rbarSq_printed_false`: an intercept and `x = (−1, 0, 1)'`
(`n = 3`, `k = 2`, `X'X = diag(3, 2)`), `Y = (1, −2, 1)'`. Then `β̂ = 0`, `ê = Y`,
`Σêᵢ² = Σ(Yᵢ − Ȳ)² = 6`, `R² = 0`, while the printed formula gives `1/2` and `R̄² = −1`. -/
theorem fit_rbarSq_printed_instance :
    ((!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ *
      (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ)).det ≠ 0 ∧
      rsq (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) ![1, -2, 1] = 0 ∧
      rbarSqPrinted (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) ![1, -2, 1] = 1 / 2 ∧
      rbarSq (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) ![1, -2, 1] = -1 := by
  have hres : olsResid (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) ![1, -2, 1] =
      ![1, -2, 1] := by
    have hXy : (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ *ᵥ ![1, -2, 1] = 0 := by
      ext j
      fin_cases j
      all_goals simp [mulVec, dotProduct, Fin.sum_univ_three]
      all_goals norm_num
    simp [olsResid, olsCoef, hXy]
  have htss : tss (![1, -2, 1] : Fin 3 → ℝ) = 6 := by
    simp [tss, sampleMean, Fin.sum_univ_three]
    norm_num
  have hssr : olsResid (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) ![1, -2, 1] ⬝ᵥ
      olsResid (!![1, -1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) ![1, -2, 1] = 6 := by
    rw [hres]
    simp [dotProduct, Fin.sum_univ_three]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [det_fin_two]
    simp [mul_apply, Fin.sum_univ_three]
    norm_num
  · rw [rsq, hssr, htss]
    norm_num
  · rw [rbarSqPrinted, hssr, htss]
    simp
    norm_num
  · rw [rbarSq, olsS2, hssr, htss]
    simp
    norm_num

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 121: "`R̃²` can even be negative". In the intercept-only model (`n ≥ 2`,
`Σ(Yᵢ − Ȳ)² > 0`), `ẽᵢ = (n/(n − 1))(Yᵢ − Ȳ)` (Exercise 3.19), so
`R̃² = 1 − (n/(n − 1))² < 0`. -/
theorem fit_rtildeSq_intercept (y : n → ℝ) (hn : 2 ≤ Fintype.card n) (ht : 0 < tss y) :
    rtildeSq (oneCol n) y = 1 - ((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1)) ^ 2 ∧
      rtildeSq (oneCol n) y < 0 := by
  have hN : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
  have hsum : ∑ i, looResid (oneCol n) y i ^ 2 =
      ((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1)) ^ 2 * tss y := by
    rw [tss, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [exercise_3_19 y (by omega) i, mul_pow]
  have h1 : rtildeSq (oneCol n) y =
      1 - ((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1)) ^ 2 := by
    rw [rtildeSq, hsum, mul_div_assoc, div_self ht.ne', mul_one]
  refine ⟨h1, ?_⟩
  rw [h1, sub_neg]
  have hpos : (0 : ℝ) < (Fintype.card n : ℝ) - 1 := by linarith
  have : 1 < (Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1) := by
    rw [one_lt_div hpos]
    linarith
  nlinarith

/-! ### §4.20 Multicollinearity -/

omit [DecidableEq n] in
/-- Hansen, §4.20, p. 123: if `n⁻¹X'X = [1 ρ; ρ 1]` with `|ρ| < 1`, then in the homoskedastic
model `var[β̂ | X] = σ²(X'X)⁻¹ = σ²/(n(1 − ρ²))[1 −ρ; −ρ 1]`. -/
theorem eq_4_20_var (X : Matrix n (Fin 2) ℝ) {ρ : ℝ} (hρ : |ρ| < 1)
    (hXX : Xᵀ * X = (Fintype.card n : ℝ) • !![1, ρ; ρ, 1]) (hn : 0 < Fintype.card n) (σ2 : ℝ) :
    σ2 • (Xᵀ * X)⁻¹ =
      (σ2 / ((Fintype.card n : ℝ) * (1 - ρ ^ 2))) • !![1, -ρ; -ρ, 1] := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast hn
  have hρ2 : 0 < 1 - ρ ^ 2 := by
    have := sq_lt_one_iff_abs_lt_one ρ |>.mpr hρ
    linarith
  have hinv : (Xᵀ * X)⁻¹ = (1 / ((Fintype.card n : ℝ) * (1 - ρ ^ 2))) • !![1, -ρ; -ρ, 1] := by
    rw [hXX]
    apply inv_eq_left_inv
    ext a b
    fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  rw [hinv, smul_smul]
  congr 1
  field_simp

/-- Hansen, §4.20, p. 123: the variance `σ²[n(1 − ρ²)]⁻¹` of each coefficient tends to infinity
as `ρ → 1`. -/
theorem eq_4_20_tendsto {N σ2 : ℝ} (hN : 0 < N) (hσ : 0 < σ2) :
    Tendsto (fun ρ : ℝ => σ2 / (N * (1 - ρ ^ 2))) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝 1) (𝓝 (1 - 1 ^ 2)) :=
        (continuous_const.sub (continuous_pow 2)).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
      simp only [Set.mem_Ioi]
      nlinarith [hρ.1, hρ.2]
  have h2 := (h1.inv_tendsto_nhdsGT_zero).const_mul_atTop (div_pos hσ hN)
  refine h2.congr fun ρ => ?_
  simp only [Pi.inv_apply, div_eq_mul_inv, mul_inv]
  ring

end Hansen.LeastSquaresRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Clustered sampling

Hansen, *Econometrics* (2022), §4.21, pp. 124–130: the clustered regression model (4.48),
Assumption 4.4, Theorem 4.7, the covariance matrix (4.51)–(4.52), the Moulton factor (4.53),
Arellano's estimator (4.54)–(4.56), and the cluster leave-one-out formulas (4.57)–(4.58).

Observations `i ∈ n` are grouped by a cluster map `cl : n → G`; `X_g`, `e_g` are the rows of
cluster `g`. As in `Moments`, `X` is fixed and the errors have `E[e] = 0`, `var[e] = D`;
independence across clusters (Assumption 4.4) with `E[e_g | X_g] = 0` makes `D` block diagonal,
`Dᵢⱼ = 0` whenever `cl i ≠ cl j`, with blocks `Σ_g = E[e_ge_g' | X_g]`.

Proved:
* (4.49) `X'X = Σ_g X_g'X_g`, `X'Y = Σ_g X_g'Y_g`;
* **Theorem 4.7** (unbiasedness) and (4.51)–(4.52): `Ω_n = Σ_g X_g'Σ_gX_g = X'DX` for block
  diagonal `D`, `V_β̂ = (X'X)⁻¹Ω_n(X'X)⁻¹`; the infeasible `Ω̃_n = Σ_g X_g'e_ge_g'X_g` is unbiased;
* **(4.53), the Moulton factor**: equal cluster sizes `N`, equicorrelated errors and regressors
  constant within clusters give `V_β̂ = (X'X)⁻¹σ²(1 + ρ(N − 1))` (`eq_4_53`);
* (4.54): the three forms of Arellano's `Ω̂_n`; (4.55)–(4.56): `a_n` reduces to `n/(n − k)`
  (HC1) when every cluster is a single observation;
* (4.57)–(4.58): `β̂₍₋g₎ = β̂ − (X'X)⁻¹X_g'ẽ_g` and `ẽ_g = (I − X_g(X'X)⁻¹X_g')⁻¹ê_g`.
-/

namespace Hansen.LeastSquaresRegression

open Matrix MeasureTheory ProbabilityTheory Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
  Hansen.LeastSquaresAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n k G : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable [Fintype G] [DecidableEq G]

/-- The rows of cluster `g`: `X_g` (Hansen, p. 125). -/
def clRows {c : Type*} (cl : n → G) (X : Matrix n c ℝ) (g : G) : Matrix {i // cl i = g} c ℝ :=
  X.submatrix (fun i => i.1) id

/-- The entries of cluster `g` of a vector: `Y_g`, `e_g`, `ê_g`. -/
def clVec (cl : n → G) (v : n → ℝ) (g : G) : {i // cl i = g} → ℝ := fun i => v i.1

omit [DecidableEq n] [DecidableEq k] [Fintype k] in
/-- Hansen, (4.49), p. 125: `X'X = Σ_g X_g'X_g` and `X'Y = Σ_g X_g'Y_g`. -/
theorem eq_4_49 (cl : n → G) (X : Matrix n k ℝ) (y : n → ℝ) :
    Xᵀ * X = ∑ g, (clRows cl X g)ᵀ * clRows cl X g ∧
      Xᵀ *ᵥ y = ∑ g, (clRows cl X g)ᵀ *ᵥ clVec cl y g := by
  classical
  constructor
  · ext a b
    simp only [mul_apply, transpose_apply, Matrix.sum_apply, clRows, submatrix_apply, id]
    exact (Fintype.sum_fiberwise cl (fun i => X i a * X i b)).symm
  · ext a
    simp only [mulVec, dotProduct, transpose_apply, Finset.sum_apply, clRows, clVec,
      submatrix_apply, id]
    exact (Fintype.sum_fiberwise cl (fun i => X i a * y i)).symm

omit [DecidableEq n] in
/-- **Theorem 4.7** (Hansen, p. 126): in the clustered linear regression model (Assumption 4.4
and (4.50)), `E[β̂ | X] = β`; the clustering does not affect unbiasedness (Theorem 4.1). -/
theorem theorem_4_7 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hint : ∀ i, Integrable (fun ω => e ω i) P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) :
    meanVec P (fun ω => olsCoef X (X *ᵥ β + e ω)) = β :=
  theorem_4_1 X hX β hint h0

omit [DecidableEq n] [DecidableEq k] [Fintype k] in
/-- Hansen, (4.51), p. 126: for a block-diagonal `D` (`Dᵢⱼ = 0` when `cl i ≠ cl j`),
`Ω_n = Σ_g X_g'Σ_gX_g = X'DX`, where `Σ_g` is the `g`-th diagonal block. -/
theorem eq_4_51 (cl : n → G) (X : Matrix n k ℝ) {D : Matrix n n ℝ}
    (hD : ∀ i j, cl i ≠ cl j → D i j = 0) :
    ∑ g, (clRows cl X g)ᵀ * D.submatrix (fun i : {i // cl i = g} => i.1)
        (fun i : {i // cl i = g} => i.1) * clRows cl X g = Xᵀ * D * X := by
  ext a b
  simp only [Matrix.sum_apply, mul_apply, transpose_apply, clRows, submatrix_apply, id,
    Finset.sum_mul]
  rw [← Fintype.sum_fiberwise cl (fun j => ∑ i, X i a * D i j * X j b)]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => cl i = g)
    (fun i => X i a * D i j.1 * X j.1 b)]
  have hz : ∑ i : {i // ¬ cl i = g}, X i.1 a * D i.1 j.1 * X j.1 b = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [hD i.1 j.1 (fun h => i.2 (h.trans j.2)), mul_zero, zero_mul]
  rw [hz, add_zero]

omit [DecidableEq n] in
/-- Hansen, (4.52), p. 127: `V_β̂ = (X'X)⁻¹Ω_n(X'X)⁻¹` with `Ω_n = X'DX` (Theorem 4.2 for block
diagonal `D`). -/
theorem eq_4_52 (cl : n → G) (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) {D : Matrix n n ℝ}
    (hD : varMat P e = D) (hblk : ∀ i j, cl i ≠ cl j → D i j = 0) :
    varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) = (Xᵀ * X)⁻¹ *
      (∑ g, (clRows cl X g)ᵀ * D.submatrix (fun i : {i // cl i = g} => i.1)
        (fun i : {i // cl i = g} => i.1) * clRows cl X g) * (Xᵀ * X)⁻¹ := by
  classical
  rw [eq_4_51 cl X hblk, theorem_4_2 X hX β hL hD]

omit [Fintype G] in
/-- **(4.53), the Moulton factor** (Hansen, p. 127): if every cluster has `N` observations,
`E[eᵢ² | X] = σ²`, `E[eᵢeₗ | X] = σ²ρ` for `i ≠ l` in the same cluster (and `0` across
clusters), and the regressors do not vary within a cluster (`Xᵢ = x_{cl(i)}`), then
`X'DX = σ²(1 + ρ(N − 1))X'X`, so `V_β̂ = (X'X)⁻¹σ²(1 + ρ(N − 1))`. -/
theorem eq_4_53 (cl : n → G) (x : G → k → ℝ) {N : ℕ}
    (hN : ∀ g, Fintype.card {i // cl i = g} = N) (σ2 ρ : ℝ)
    (hX : ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ *
      (Matrix.of fun i => x (cl i))).det ≠ 0) :
    (Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ *
        (Matrix.of fun i j => if i = j then σ2 else if cl i = cl j then σ2 * ρ else 0) *
        (Matrix.of fun i => x (cl i)) =
      (σ2 * (1 + ρ * ((N : ℝ) - 1))) •
        ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ * (Matrix.of fun i => x (cl i))) ∧
      ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ * (Matrix.of fun i => x (cl i)))⁻¹ *
        ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ *
          (Matrix.of fun i j => if i = j then σ2 else if cl i = cl j then σ2 * ρ else 0) *
          (Matrix.of fun i => x (cl i))) *
        ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ * (Matrix.of fun i => x (cl i)))⁻¹ =
      (σ2 * (1 + ρ * ((N : ℝ) - 1))) •
        ((Matrix.of fun i => x (cl i) : Matrix n k ℝ)ᵀ * (Matrix.of fun i => x (cl i)))⁻¹ := by
  classical
  set X : Matrix n k ℝ := Matrix.of fun i => x (cl i) with hXd
  set D : Matrix n n ℝ :=
    Matrix.of fun i j => if i = j then σ2 else if cl i = cl j then σ2 * ρ else 0 with hDd
  -- the row sums of `D` within a cluster
  have hrow : ∀ i, ∑ j, D j i * (if cl j = cl i then 1 else 0) =
      σ2 * (1 + ρ * ((N : ℝ) - 1)) := by
    intro i
    have hcard : ((Finset.univ.filter fun j => cl j = cl i).card : ℝ) = N := by
      rw [← hN (cl i), Fintype.card_subtype]
    have hsplit : ∀ j, D j i * (if cl j = cl i then 1 else 0) =
        (if j = i then σ2 * (1 - ρ) else 0) + (if cl j = cl i then σ2 * ρ else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp [hDd]
        ring
      · by_cases hc : cl j = cl i
        · simp [hDd, hji, hc]
        · simp [hDd, hji, hc]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  have hmain : Xᵀ * D * X = (σ2 * (1 + ρ * ((N : ℝ) - 1))) • (Xᵀ * X) := by
    ext a b
    simp only [mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hXj : ∀ j, X j a = (if cl j = cl i then X i a else 0) +
        (if cl j = cl i then 0 else X j a) := fun j => by
      by_cases hc : cl j = cl i
      · simp [hc, hXd]
      · simp [hc]
    have hz : ∀ j, (if cl j = cl i then 0 else X j a) * D j i * X i b = 0 := fun j => by
      by_cases hc : cl j = cl i
      · simp [hc]
      · simp [hDd, hc, show j ≠ i from fun h => hc (h ▸ rfl)]
    calc ∑ j, X j a * D j i * X i b
        = ∑ j, (X i a * X i b) * (D j i * (if cl j = cl i then 1 else 0)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hXj j, add_mul, add_mul, hz j, add_zero]
          by_cases hc : cl j = cl i
          · simp only [hc, ↓reduceIte, mul_one]
            ring
          · simp [hc]
      _ = (X i a * X i b) * (σ2 * (1 + ρ * ((N : ℝ) - 1))) := by rw [← Finset.mul_sum, hrow i]
      _ = σ2 * (1 + ρ * ((N : ℝ) - 1)) * (X i a * X i b) := by ring
  refine ⟨hmain, ?_⟩
  rw [hmain, Matrix.mul_smul, Matrix.smul_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX),
    Matrix.one_mul]

omit [DecidableEq n] [DecidableEq k] [Fintype k] in
/-- Hansen, (4.54), p. 127: the three equal forms of Arellano's
`Ω̂_n = Σ_g X_g'ê_gê_g'X_g = Σ_g Σᵢ Σₗ XᵢgXₗg'êᵢgêₗg = Σ_g (Σᵢ Xᵢgêᵢg)(Σₗ Xₗgêₗg)'`
(valid for any vector in place of `ê`). -/
theorem eq_4_54 (cl : n → G) (X : Matrix n k ℝ) (r : n → ℝ) :
    ∑ g, (clRows cl X g)ᵀ * vecMulVec (clVec cl r g) (clVec cl r g) * clRows cl X g =
        ∑ g, ∑ i : {i // cl i = g}, ∑ l : {i // cl i = g},
          (r i * r l) • vecMulVec (X i) (X l) ∧
      ∑ g, ∑ i : {i // cl i = g}, ∑ l : {i // cl i = g}, (r i * r l) • vecMulVec (X i) (X l) =
        ∑ g, vecMulVec (∑ i : {i // cl i = g}, r i • X i) (∑ l : {i // cl i = g}, r l • X l) := by
  constructor
  · ext a b
    simp only [Matrix.sum_apply, mul_apply, transpose_apply, vecMulVec_apply, clRows, clVec,
      submatrix_apply, id, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring)
  · ext a b
    simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring).trans
      Finset.sum_comm

omit [DecidableEq n] [DecidableEq k] [Fintype k] in
/-- Hansen, p. 127: the infeasible `Ω̃_n = Σ_g X_g'e_ge_g'X_g` is unbiased for `Ω_n = X'DX`. -/
theorem cl_omegaTilde_unbiased (cl : n → G) (X : Matrix n k ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ}
    (hD : varMat P e = D) (hblk : ∀ i j, cl i ≠ cl j → D i j = 0) :
    expMat P (fun ω => ∑ g, (clRows cl X g)ᵀ * vecMulVec (clVec cl (e ω) g) (clVec cl (e ω) g) *
      clRows cl X g) = Xᵀ * D * X := by
  rw [← eq_4_51 cl X hblk]
  ext a b
  simp only [expMat, of_apply, (eq_4_54 cl X _).1]
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_apply,
    transpose_apply, clRows, submatrix_apply, id, Finset.sum_mul]
  have hint : ∀ i j, Integrable (fun ω => e ω i * e ω j * (X i a * X j b)) P := fun i j =>
    ((hL i).integrable_mul (hL j)).mul_const _
  rw [integral_finsetSum _ fun g _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun l _ => hint i.1 l.1]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => hint i.1 l.1]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun l _ => hint i.1 l.1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const, mom_second hL h0 hD]
  ring

/-- Hansen, (4.56), p. 127: the Stata adjustment `a_n = ((n − 1)/(n − k))(G/(G − 1))`. -/
noncomputable def clusterAdj (n k G : ℕ) : ℝ :=
  ((n : ℝ) - 1) / ((n : ℝ) - k) * ((G : ℝ) / ((G : ℝ) - 1))

/-- Hansen, p. 127: with every cluster a single observation (`G = n`, `n ≥ 2`),
`a_n = n/(n − k)`, the HC1 adjustment (4.37). -/
theorem cl_adj_singletons {n k : ℕ} (hn : 2 ≤ n) : clusterAdj n k n = (n : ℝ) / ((n : ℝ) - k) := by
  have : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [clusterAdj]
  field_simp

/-- Hansen, p. 127: the least squares estimator `β̂₍₋g₎` omitting cluster `g`. -/
noncomputable def clLooCoef (cl : n → G) (X : Matrix n k ℝ) (y : n → ℝ) (g : G) : k → ℝ :=
  olsCoef (X.submatrix (fun j : {j // cl j ≠ g} => j.1) id) (fun j => y j.1)

/-- Hansen, p. 127: the cluster-level prediction errors `ẽ_g = Y_g − X_gβ̂₍₋g₎`. -/
noncomputable def clLooResid (cl : n → G) (X : Matrix n k ℝ) (y : n → ℝ) (g : G) :
    {i // cl i = g} → ℝ :=
  clVec cl y g - clRows cl X g *ᵥ clLooCoef cl X y g

omit [Fintype G] in
/-- Hansen, (4.57)–(4.58), pp. 127–128: if `X` and `X₍₋g₎` have full column rank, then
`β̂₍₋g₎ = β̂ − (X'X)⁻¹X_g'ẽ_g` and `ẽ_g = (I − X_g(X'X)⁻¹X_g')⁻¹ê_g`, the inverse existing. -/
theorem eq_4_57_4_58 (cl : n → G) (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (g : G) (hXg : ((X.submatrix (fun j : {j // cl j ≠ g} => j.1) id)ᵀ *
      X.submatrix (fun j : {j // cl j ≠ g} => j.1) id).det ≠ 0) :
    clLooCoef cl X y g = olsCoef X y - (Xᵀ * X)⁻¹ *ᵥ ((clRows cl X g)ᵀ *ᵥ clLooResid cl X y g) ∧
      (1 - clRows cl X g * (Xᵀ * X)⁻¹ * (clRows cl X g)ᵀ).det ≠ 0 ∧
      clLooResid cl X y g =
        (1 - clRows cl X g * (Xᵀ * X)⁻¹ * (clRows cl X g)ᵀ)⁻¹ *ᵥ clVec cl (olsResid X y) g := by
  set A := Xᵀ * X with hA
  set Xm := X.submatrix (fun j : {j // cl j ≠ g} => j.1) id with hXm
  set Xg := clRows cl X g with hXg'
  set b := clLooCoef cl X y g with hb
  set et := clLooResid cl X y g with het
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hX
  -- the moments without cluster `g`
  have hsplitA : Xmᵀ * Xm = A - Xgᵀ * Xg := by
    rw [eq_sub_iff_add_eq]
    ext a c
    simp only [Matrix.add_apply, mul_apply, transpose_apply, hXm, hXg', clRows, submatrix_apply,
      id, hA]
    exact (add_comm _ _).trans (Fintype.sum_subtype_add_sum_subtype (fun j => cl j = g)
      (fun j => X j a * X j c))
  have hsplitY : Xmᵀ *ᵥ (fun j => y j.1) = Xᵀ *ᵥ y - Xgᵀ *ᵥ clVec cl y g := by
    rw [eq_sub_iff_add_eq]
    ext a
    simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, hXm, hXg', clRows, clVec,
      submatrix_apply, id]
    exact (add_comm _ _).trans (Fintype.sum_subtype_add_sum_subtype (fun j => cl j = g)
      (fun j => X j a * y j))
  -- the normal equations
  have hnb : (A - Xgᵀ * Xg) *ᵥ b = Xᵀ *ᵥ y - Xgᵀ *ᵥ clVec cl y g := by
    rw [← hsplitA, ← hsplitY, hb, clLooCoef, olsCoef, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hXg), one_mulVec]
  have hnB : A *ᵥ olsCoef X y = Xᵀ *ᵥ y := by
    rw [olsCoef, mulVec_mulVec, hA, mul_nonsing_inv _ hAu, one_mulVec]
  have hdiff : A *ᵥ (olsCoef X y - b) = Xgᵀ *ᵥ et := by
    rw [mulVec_sub, hnB, het, clLooResid, mulVec_sub, mulVec_mulVec]
    rw [Matrix.sub_mulVec, sub_eq_iff_eq_add] at hnb
    rw [hnb]
    abel
  have h58 : b = olsCoef X y - A⁻¹ *ᵥ (Xgᵀ *ᵥ et) := by
    rw [← hdiff, mulVec_mulVec, nonsing_inv_mul _ hAu, one_mulVec, sub_sub_cancel]
  -- `ê_g = (I − H_g)ẽ_g`
  have hres : clVec cl (olsResid X y) g = (1 - Xg * A⁻¹ * Xgᵀ) *ᵥ et := by
    have e1 : clVec cl (olsResid X y) g = clVec cl y g - Xg *ᵥ olsCoef X y := by
      funext i
      simp [clVec, olsResid, hXg', clRows, mulVec, dotProduct]
    have het' : et = clVec cl y g - Xg *ᵥ b := rfl
    have hb2 : olsCoef X y = b + A⁻¹ *ᵥ (Xgᵀ *ᵥ et) := by rw [h58]; abel
    rw [e1, Matrix.sub_mulVec, one_mulVec,
      show (Xg * A⁻¹ * Xgᵀ) *ᵥ et = Xg *ᵥ (A⁻¹ *ᵥ (Xgᵀ *ᵥ et)) by
        simp only [mulVec_mulVec, Matrix.mul_assoc], hb2, mulVec_add,
      show clVec cl y g = et + Xg *ᵥ b by rw [het']; abel]
    abel
  have hdet : (1 - Xg * A⁻¹ * Xgᵀ).det ≠ 0 := by
    rw [Matrix.mul_assoc, det_one_sub_mul_comm, show 1 - A⁻¹ * Xgᵀ * Xg = A⁻¹ * (A - Xgᵀ * Xg) by
      rw [Matrix.mul_sub, nonsing_inv_mul _ hAu, Matrix.mul_assoc], det_mul, ← hsplitA]
    exact mul_ne_zero (by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hX) hXg
  refine ⟨h58, hdet, ?_⟩
  rw [hres, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]

end Hansen.LeastSquaresRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Chapter 4

Hansen, *Econometrics* (2022), §4.25, pp. 134–137, Exercises 4.1–4.26: the analytic parts.
Exercise 4.3 (an explanation) and Exercises 4.24–4.26 (empirical) have no analytic claim. The
conditioning convention is that of `Moments` (fixed `X`).
-/

namespace Hansen.LeastSquaresRegression

open Matrix MeasureTheory ProbabilityTheory Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
  Hansen.LeastSquaresAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- The regressor `X = (1, 2)'` of the counterexample to Exercise 4.4. -/
def ex44X : Matrix (Fin 2) (Fin 1) ℝ := !![1; 2]

/-- Hansen, Exercise 4.4, p. 134 — **false**: "`Σ Xᵢ²êᵢ = 0`". With one regressor, `X = (1, 2)'`
and `Y = (1, 0)'`, `β̂ = 1/5`, `ê = (4/5, −2/5)'` and `Σ Xᵢ²êᵢ = −4/5`. (Only `Σ Xᵢêᵢ = 0` holds,
by the normal equations.) -/
theorem exercise_4_4 :
    olsResid ex44X ![1, 0] = ![4 / 5, -2 / 5] ∧
      ∑ i, ex44X i 0 ^ 2 *
        olsResid ex44X ![1, 0] i = -4 / 5 := by
  have hG : (ex44Xᵀ * ex44X)⁻¹ = !![1 / 5] := by
    apply inv_eq_left_inv
    ext a b
    fin_cases a; fin_cases b
    simp [ex44X, mul_apply, Fin.sum_univ_two]
    norm_num
  have hr : olsResid ex44X ![1, 0] = ![4 / 5, -2 / 5] := by
    rw [olsResid, olsCoef, hG]
    ext i
    fin_cases i
    all_goals norm_num [ex44X, mulVec, vecMul, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
  refine ⟨hr, ?_⟩
  rw [hr]
  simp [ex44X, Fin.sum_univ_two]
  norm_num

omit [DecidableEq n] in
/-- Hansen, Exercise 4.5, p. 134: (4.20) and (4.21) (`eq_4_20_4_21`). -/
theorem exercise_4_5 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {σ2 : ℝ}
    {V : Matrix n n ℝ} (hD : varMat P e = σ2 • V) :
    meanVec P (fun ω => olsCoef X (X *ᵥ β + e ω)) = β ∧
      varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) =
        σ2 • ((Xᵀ * X)⁻¹ * (Xᵀ * V * X) * (Xᵀ * X)⁻¹) :=
  eq_4_20_4_21 X hX β hL h0 hD

/-- Hansen, Exercise 4.6, p. 134: Theorem 4.5 for linear estimators `β̃ = A'Y` (unbiased for
every `β`): `var[β̃ | X] ≥ var[β̃_gls | X] = σ²(X'Σ⁻¹X)⁻¹`. Hayashi's Proposition 1.7(c)
(`prop_1_7_c`). -/
theorem exercise_4_6 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) {V : Matrix n n ℝ}
    {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 V) (C : Matrix k n ℝ)
    (hunb : ∀ β, meanVec P (fun ω => C *ᵥ (X *ᵥ β + e ω)) = β) (β : k → ℝ) :
    (varMat P (fun ω => C *ᵥ (X *ᵥ β + e ω)) - σ2 • (Xᵀ * V⁻¹ * X)⁻¹).PosSemidef := by
  have h := prop_1_7_c X hX he C hunb β
  rwa [(eq_4_23_4_24 X hX β he).2] at h

/-- Hansen, Exercise 4.7(a)–(b), p. 134: (4.23)–(4.24) (`eq_4_23_4_24`). -/
theorem exercise_4_7_ab (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    {e : Ω → n → ℝ} {σ2 : ℝ} {V : Matrix n n ℝ} (he : ErrorMoments n P e σ2 V) :
    meanVec P (fun ω => glsCoef X V (X *ᵥ β + e ω)) = β ∧
      varMat P (fun ω => glsCoef X V (X *ᵥ β + e ω)) = σ2 • (Xᵀ * V⁻¹ * X)⁻¹ :=
  eq_4_23_4_24 X hX β he

omit [DecidableEq k] in
/-- Hansen, Exercise 4.7(c)–(d), p. 134: the GLS residual is `ẽ = Y − Xβ̃ = M₁e` with
`M₁ = I − X(X'Σ⁻¹X)⁻¹X'Σ⁻¹`, and `M₁'Σ⁻¹M₁ = Σ⁻¹ − Σ⁻¹X(X'Σ⁻¹X)⁻¹X'Σ⁻¹`. -/
theorem exercise_4_7_cd [DecidableEq k] (X : Matrix n k ℝ) {V : Matrix n n ℝ} (hV : V.PosDef)
    (hXV : (Xᵀ * V⁻¹ * X).det ≠ 0) (β : k → ℝ) (e : n → ℝ) :
    X *ᵥ β + e - X *ᵥ glsCoef X V (X *ᵥ β + e) =
        (1 - X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹) *ᵥ e ∧
      (1 - X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹)ᵀ * V⁻¹ * (1 - X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹) =
        V⁻¹ - V⁻¹ * X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹ := by
  set G := Xᵀ * V⁻¹ * X with hG
  have hVt : Vᵀ = V := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hV.isHermitian.eq
  have hVit : V⁻¹ᵀ = V⁻¹ := by rw [transpose_nonsing_inv, hVt]
  have hGit : G⁻¹ᵀ = G⁻¹ := by
    rw [transpose_nonsing_inv, hG, transpose_mul, transpose_mul, transpose_transpose, hVit,
      Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · have h := congrFun (review_1_6_4 X hXV β (fun _ : Unit => e)) ()
    rw [h, mulVec_add, Matrix.sub_mulVec, one_mulVec, mulVec_mulVec]
    have e2 : X * (G⁻¹ * (Xᵀ * V⁻¹)) = X * G⁻¹ * Xᵀ * V⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [e2]
    abel
  · have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hXV
    rw [transpose_sub, transpose_one]
    simp only [transpose_mul, hVit, hGit, transpose_transpose]
    have e1 : G⁻¹ * (Xᵀ * (V⁻¹ * (X * (G⁻¹ * (Xᵀ * V⁻¹))))) = G⁻¹ * (Xᵀ * V⁻¹) := by
      rw [show Xᵀ * (V⁻¹ * (X * (G⁻¹ * (Xᵀ * V⁻¹)))) = G * (G⁻¹ * (Xᵀ * V⁻¹)) by
        rw [hG]; simp only [Matrix.mul_assoc], ← Matrix.mul_assoc, nonsing_inv_mul _ hGu,
        Matrix.one_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      e1]
    abel

/-- Hansen, Exercise 4.7(e)–(f), p. 135: `σ̃² = (n − k)⁻¹ẽ'Σ⁻¹ẽ` has `E[σ̃² | X] = σ²`: it is
unbiased, hence a reasonable estimator of `σ²`. -/
theorem exercise_4_7_e (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    {σ2 : ℝ} {V : Matrix n n ℝ} (he : ErrorMoments n P e σ2 V)
    (hnk : Fintype.card k < Fintype.card n) :
    ∫ ω, (X *ᵥ β + e ω - X *ᵥ glsCoef X V (X *ᵥ β + e ω)) ⬝ᵥ
        (V⁻¹ *ᵥ (X *ᵥ β + e ω - X *ᵥ glsCoef X V (X *ᵥ β + e ω))) /
        ((Fintype.card n : ℝ) - Fintype.card k) ∂P = σ2 := by
  have hXV := gls_det_ne_zero X hX he.posDef
  have h1 := fun v => (exercise_4_7_cd X he.posDef hXV β v).1
  have h2 := (exercise_4_7_cd X he.posDef hXV β 0).2
  set M := 1 - X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹ with hM
  have hq : ∀ ω, (X *ᵥ β + e ω - X *ᵥ glsCoef X V (X *ᵥ β + e ω)) ⬝ᵥ
      (V⁻¹ *ᵥ (X *ᵥ β + e ω - X *ᵥ glsCoef X V (X *ᵥ β + e ω))) =
        e ω ⬝ᵥ ((Mᵀ * V⁻¹ * M) *ᵥ e ω) := fun ω => by
    rw [h1 (e ω)]
    symm
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp_rw [hq]
  have hnk' : (Fintype.card n : ℝ) - Fintype.card k ≠ 0 := by
    have : (Fintype.card k : ℝ) < Fintype.card n := by exact_mod_cast hnk
    linarith
  rw [integral_div, mom_quadForm he.memLp he.mean_zero he.var_eq, h2]
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.mpr he.posDef.det_pos.ne'
  have htr : ((V⁻¹ - V⁻¹ * X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹) * (σ2 • V)).trace =
      σ2 * ((Fintype.card n : ℝ) - Fintype.card k) := by
    rw [Matrix.mul_smul, trace_smul, Matrix.sub_mul, trace_sub, nonsing_inv_mul _ hVu, trace_one,
      smul_eq_mul]
    congr 1
    congr 1
    rw [show V⁻¹ * X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹ * V = V⁻¹ * X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ by
        rw [Matrix.mul_assoc, nonsing_inv_mul _ hVu, Matrix.mul_one],
      Matrix.mul_assoc, trace_mul_comm, show (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * (V⁻¹ * X) =
        (Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹ * X) by simp only [Matrix.mul_assoc],
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hXV), trace_one]
  rw [htr]
  field_simp

/-- Hansen, Exercise 4.9, p. 135: (4.32) in the homoskedastic model (`eq_4_32`). -/
theorem exercise_4_9 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    ∫ ω, sigmaBar2 X (X *ᵥ β + e ω) ∂P = σ2 :=
  (eq_4_32 X hX β hlt he).2

omit [DecidableEq n] in
/-- Hansen, Exercise 4.10, p. 135: (4.40), in the corrected (positive semidefinite) form
(`eq_4_40`; the strict form is false, `eq_4_40_printed_false`). -/
theorem exercise_4_10 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hlt : ∀ i, leverage X i < 1) :
    (covHC2 X y - covHC0 X y).PosSemidef ∧ (covHC3 X y - covHC2 X y).PosSemidef :=
  eq_4_40 X y hlt fun i => ((eq_1_2_21 X hX).1 i).1

/-- Hansen, Exercise 4.11, p. 135: (4.41) in the homoskedastic model (`eq_4_41`). -/
theorem exercise_4_11 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    expMat P (fun ω => covHC2 X (X *ᵥ β + e ω)) = σ2 • (Xᵀ * X)⁻¹ :=
  eq_4_41 X hX β hlt he

/-- Hansen, Exercise 4.14, p. 135: (a) `E[β̂ⱼ² | X] = βⱼ² + V_β̂ⱼⱼ`, so `θ̂ = β̂ⱼ²` is biased for
`θ = βⱼ²` (by `V_β̂ⱼⱼ ≥ 0`); (b)–(c) `θ̂* = β̂ⱼ² − V̂ⱼⱼ` is unbiased exactly when `V̂ⱼⱼ` is; under
homoskedasticity HC2 is unbiased (4.41), so `θ̂* = β̂ⱼ² − V̂^HC2ⱼⱼ` is unbiased. -/
theorem exercise_4_14 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1)
    (j : k) :
    ∫ ω, olsCoef X (X *ᵥ β + e ω) j ^ 2 ∂P = β j ^ 2 + σ2 * (Xᵀ * X)⁻¹ j j ∧
      ∫ ω, (olsCoef X (X *ᵥ β + e ω) j ^ 2 - covHC2 X (X *ᵥ β + e ω) j j) ∂P = β j ^ 2 := by
  have hb : ∀ ω, olsCoef X (X *ᵥ β + e ω) = β + ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ e ω :=
    fun ω => eq_4_6 X hX β (e ω)
  have hL : MemLp (fun ω => olsCoef X (X *ᵥ β + e ω) j) 2 P := by
    simp_rw [hb]
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact MemLp.add (memLp_const _) (memLp_finsetSum _ fun i _ => (he.memLp i).const_mul _)
  have hm := congrFun (theorem_4_1 X hX β (fun i => (he.memLp i).integrable one_le_two)
    he.mean_zero) j
  have hv := congrFun (congrFun (theorem_4_2_homo X hX β he) j) j
  simp only [meanVec] at hm
  simp only [varMat, crossCov, of_apply, Matrix.smul_apply, smul_eq_mul] at hv
  rw [covariance_eq_sub hL hL, hm] at hv
  have h1 : ∫ ω, olsCoef X (X *ᵥ β + e ω) j ^ 2 ∂P = β j ^ 2 + σ2 * (Xᵀ * X)⁻¹ j j := by
    have e1 : ∫ ω, olsCoef X (X *ᵥ β + e ω) j ^ 2 ∂P =
        ∫ ω, (fun ω => olsCoef X (X *ᵥ β + e ω) j) ω * (fun ω => olsCoef X (X *ᵥ β + e ω) j) ω
          ∂P := by simp [sq]
    rw [e1]
    have := hv
    simp only [Pi.mul_apply] at this
    linarith
  refine ⟨h1, ?_⟩
  have hI2 : Integrable (fun ω => covHC2 X (X *ᵥ β + e ω) j j) P := by
    simp only [covHC2, cov_sandwich_apply]
    refine integrable_finsetSum _ fun i _ => Integrable.mul_const ?_ _
    have e1 : ∀ ω, olsResid X (X *ᵥ β + e ω) i = annMat X i ⬝ᵥ e ω := fun ω => by
      rw [alg_resid_eq_ann_err X hX]
      rfl
    have hm2 : MemLp (fun ω => annMat X i ⬝ᵥ e ω) 2 P := by
      simp only [dotProduct]
      exact memLp_finsetSum _ fun j _ => (he.memLp j).const_mul _
    simp_rw [e1]
    exact ((hm2.integrable_mul hm2).const_mul (1 - leverage X i)⁻¹).congr
      (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
  have hI1 : Integrable (fun ω => olsCoef X (X *ᵥ β + e ω) j ^ 2) P :=
    (hL.integrable_mul hL).congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
  rw [integral_sub hI1 hI2, h1]
  have h2 := congrFun (congrFun (eq_4_41 X hX β hlt he) j) j
  simp only [expMat, of_apply, Matrix.smul_apply, smul_eq_mul] at h2
  rw [h2]
  ring

/-- Hansen, Exercise 4.15, p. 135: with orthonormal regressors `n⁻¹X'X = I_k`,
(a) `V_β̂ = n⁻²X'DX`; (c) under homoskedasticity `V_β̂ = (σ²/n)I_k`, so the `β̂ⱼ` are
uncorrelated. -/
theorem exercise_4_15_ac (X : Matrix n k ℝ) (hXX : Xᵀ * X = (Fintype.card n : ℝ) • 1)
    [Nonempty n] (β : k → ℝ) {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    {D : Matrix n n ℝ} (hD : varMat P e = D) :
    varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) =
        ((Fintype.card n : ℝ) ^ 2)⁻¹ • (Xᵀ * D * X) ∧
      (∀ σ2 : ℝ, D = σ2 • 1 → ∀ j l, j ≠ l →
        varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) j l = 0) := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hX : (Xᵀ * X).det ≠ 0 := by
    rw [hXX, det_smul, det_one, mul_one]
    exact pow_ne_zero _ hN
  have hinv : (Xᵀ * X)⁻¹ = (Fintype.card n : ℝ)⁻¹ • 1 := by
    rw [hXX]
    apply inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hN,
      one_smul]
  have hV : varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) =
      ((Fintype.card n : ℝ) ^ 2)⁻¹ • (Xᵀ * D * X) := by
    rw [theorem_4_2 X hX β hL hD, hinv, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, sq, mul_inv]
  refine ⟨hV, fun σ2 hσ j l hjl => ?_⟩
  rw [hV, hσ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hXX]
  simp [one_apply_ne hjl]

/-- Hansen, Exercise 4.15(b), p. 135: in general the `β̂ⱼ` are correlated. With
`X = [1 1; 1 −1]` (`n⁻¹X'X = I₂`) and `D = diag(1, 2)`, `V_β̂ = n⁻²X'DX` has off-diagonal
entry `−1/4 ≠ 0`. -/
theorem exercise_4_15_b :
    ((!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![1, 1; 1, -1] = (2 : ℝ) • 1) ∧
      ((((2 : ℝ) ^ 2)⁻¹ • ((!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * diagonal ![1, 2] *
        !![1, 1; 1, -1])) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -1 / 4 := by
  constructor
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_two] <;> norm_num
  · simp [mul_apply, Fin.sum_univ_two, diagonal_apply]
    norm_num

/-- Hansen, Exercise 4.16, p. 135: measurement error in the dependent variable. If `Y = Y* + u`
with `Y* = X'β + e`, `e` homoskedastic (`var[e | X] = σ²I`), `u` with `E[u | X] = 0`,
`var[u | X] = diag(σ_u²(Xᵢ))`, and `e`, `u` uncorrelated, then the error of `Y` on `X` is `e + u`
with `E[e + u | X] = 0` and `var[e + u | X] = σ²I + diag(σ_u²)`, heteroskedastic: OLS stays
unbiased, while its covariance matrix is the sandwich (4.10) with this `D` (so robust standard
errors are needed). -/
theorem exercise_4_16 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e u : Ω → n → ℝ}
    (he : ∀ i, MemLp (fun ω => e ω i) 2 P) (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (he0 : ∀ i, ∫ ω, e ω i ∂P = 0) (hu0 : ∀ i, ∫ ω, u ω i ∂P = 0) {σ2 : ℝ} {s : n → ℝ}
    (hve : varMat P e = σ2 • 1) (hvu : varMat P u = diagonal s) (hc : crossCov P e u = 0) :
    varMat P (fun ω => e ω + u ω) = σ2 • 1 + diagonal s ∧
      meanVec P (fun ω => olsCoef X (X *ᵥ β + (e ω + u ω))) = β ∧
      varMat P (fun ω => olsCoef X (X *ᵥ β + (e ω + u ω))) =
        (Xᵀ * X)⁻¹ * (Xᵀ * (σ2 • 1 + diagonal s) * X) * (Xᵀ * X)⁻¹ := by
  have hvar : varMat P (fun ω => e ω + u ω) = σ2 • 1 + diagonal s := by
    have h := moments_varMat_add he hu 1
    simp only [one_mulVec, Matrix.one_mul, Matrix.mul_one, transpose_one] at h
    rw [h, hc, gm_crossCov_comm, hc, transpose_zero, hve, hvu, add_zero, add_zero]
  have hL : ∀ i, MemLp (fun ω => (e ω + u ω) i) 2 P := fun i => (he i).add (hu i)
  have h0 : ∀ i, ∫ ω, (e ω + u ω) i ∂P = 0 := fun i => by
    simp only [Pi.add_apply]
    rw [integral_add ((he i).integrable one_le_two) ((hu i).integrable one_le_two), he0, hu0,
      add_zero]
  exact ⟨hvar, theorem_4_1 X hX β (fun i => (hL i).integrable one_le_two) h0,
    theorem_4_2 X hX β hL hvar⟩

/-- Hansen, Exercise 4.18, p. 136: in the homoskedastic model `Y = X₁β₁ + X₂β₂ + e`, the
short regression of `Y` on `X₁` alone has
`E[s² | X] = σ² + β₂'X₂'M₁X₂β₂/(n − k₁)`, `s² = (n − k₁)⁻¹Σêᵢ²`. -/
theorem exercise_4_18 {k₂ : Type*} [Fintype k₂] (X₁ : Matrix n k ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : (X₁ᵀ * X₁).det ≠ 0) (β₁ : k → ℝ) (β₂ : k₂ → ℝ) {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (hnk : Fintype.card k < Fintype.card n) :
    ∫ ω, olsS2 X₁ (X₁ *ᵥ β₁ + (X₂ *ᵥ β₂ + e ω)) ∂P =
      σ2 + (X₂ *ᵥ β₂) ⬝ᵥ (annMat X₁ *ᵥ (X₂ *ᵥ β₂)) /
        ((Fintype.card n : ℝ) - Fintype.card k) := by
  set c := X₂ *ᵥ β₂ with hc
  set M := annMat X₁ with hM
  have hnk' : (Fintype.card n : ℝ) - Fintype.card k ≠ 0 := by
    have : (Fintype.card k : ℝ) < Fintype.card n := by exact_mod_cast hnk
    linarith
  have hMt : Mᵀ = M := idem_annMat_transpose X₁
  have hq : ∀ ω, olsS2 X₁ (X₁ *ᵥ β₁ + (c + e ω)) =
      (c ⬝ᵥ (M *ᵥ c) + 2 * (c ⬝ᵥ (M *ᵥ e ω)) + e ω ⬝ᵥ (M *ᵥ e ω)) /
        ((Fintype.card n : ℝ) - Fintype.card k) := fun ω => by
    rw [olsS2, (eq_1_2_12 X₁ hX β₁ (c + e ω)).2]
    congr 1
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    have hsym : e ω ⬝ᵥ (M *ᵥ c) = c ⬝ᵥ (M *ᵥ e ω) := by
      rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, hMt]
    rw [hsym]
    ring
  simp_rw [hq]
  have hI1 : Integrable (fun ω => c ⬝ᵥ (M *ᵥ e ω)) P := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (((he.memLp j).integrable one_le_two).const_mul _).const_mul _
  have hI2 : Integrable (fun ω => e ω ⬝ᵥ (M *ᵥ e ω)) P := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
      simpa [mul_left_comm] using ((he.memLp i).integrable_mul (he.memLp j)).const_mul (M i j)
  have h0 : ∫ ω, c ⬝ᵥ (M *ᵥ e ω) ∂P = 0 := by
    have h := moments_meanVec_affine (fun i => (he.memLp i).integrable one_le_two) 0 (M)
    simp only [zero_add, show meanVec P e = 0 from funext he.mean_zero, mulVec_zero] at h
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => ((by simpa [mulVec, dotProduct] using
      (integrable_finsetSum _ fun j _ => ((he.memLp j).integrable one_le_two).const_mul (M i j)) :
        Integrable (fun ω => (M *ᵥ e ω) i) P).const_mul (c i))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul]
    have := congrFun h i
    simp only [meanVec, Pi.zero_apply] at this
    rw [this, mul_zero]
  have hI0 : Integrable (fun ω => c ⬝ᵥ (M *ᵥ c) + 2 * (c ⬝ᵥ (M *ᵥ e ω))) P :=
    (integrable_const _).add (hI1.const_mul 2)
  rw [integral_div, integral_add hI0 hI2,
    integral_add (integrable_const _) (hI1.const_mul 2), integral_const_mul, h0,
    mom_quadForm he.memLp he.mean_zero he.var_eq, Matrix.mul_smul, Matrix.mul_one, trace_smul,
    idem_trace_annMat X₁ hX]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero]
  field_simp
  ring

omit [DecidableEq n] in
/-- Hansen, Exercise 4.19, p. 136: for `X* = XC` with `C` nonsingular, every sandwich covariance
estimator transforms as `V̂* = C⁻¹V̂C⁻¹'`; in particular the classical (4.35) and HC0 (4.36)
estimators (the residuals, hence `s²`, are unchanged: Hansen's Exercise 3.2). -/
theorem exercise_4_19 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (C : Matrix k k ℝ)
    (hC : C.det ≠ 0) :
    (∀ w, covSandwich (X * C) w = C⁻¹ * covSandwich X w * C⁻¹ᵀ) ∧
      (∀ y, covHC0 (X * C) y = C⁻¹ * covHC0 X y * C⁻¹ᵀ) ∧
      (∀ y, covHom (X * C) y = C⁻¹ * covHom X y * C⁻¹ᵀ) := by
  classical
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  have hCtu : IsUnit Cᵀ.det := by rw [det_transpose]; exact hCu
  have hG : (X * C)ᵀ * (X * C) = Cᵀ * (Xᵀ * X) * C := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  have hGi : ((X * C)ᵀ * (X * C))⁻¹ = C⁻¹ * (Xᵀ * X)⁻¹ * C⁻¹ᵀ := by
    rw [hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv, Matrix.mul_assoc]
  have hS : ∀ w, covSandwich (X * C) w = C⁻¹ * covSandwich X w * C⁻¹ᵀ := by
    intro w
    rw [cov_sandwich_diag, cov_sandwich_diag, hGi, transpose_mul]
    have e1 : ∀ M : Matrix k k ℝ, C⁻¹ᵀ * (Cᵀ * M) = M := fun M => by
      rw [← Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv _ hCu, transpose_one,
        Matrix.one_mul]
    have e2 : ∀ M : Matrix k k ℝ, C * (C⁻¹ * M) = M := fun M => by
      rw [← Matrix.mul_assoc, mul_nonsing_inv _ hCu, Matrix.one_mul]
    simp only [Matrix.mul_assoc, e1, e2]
  refine ⟨hS, fun y => ?_, fun y => ?_⟩
  · rw [covHC0, covHC0, ← hS, (exercise_3_2 X hX C hC y).2.1]
  · have hs2 : olsS2 (X * C) y = olsS2 X y := by
      rw [olsS2, olsS2, (exercise_3_2 X hX C hC y).2.1]
    rw [covHom, covHom, hs2, hGi, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Hansen, Exercise 4.20, pp. 136–137: with `E[ee' | X] = Σ > 0`, the OLS and GLS
estimators have `cov(β̂, β̃ | X) = (X'Σ⁻¹X)⁻¹ = var[β̃ | X]`, and
`var[β̂ − β̃ | X] = V_OLS − V_GLS`. The printed display `E[(β̂ − β̃)(β̂ − β)' | X]`
(corrections) has the same value `V_OLS − V_GLS`. -/
theorem exercise_4_20 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) {V : Matrix n n ℝ} (hV : V.PosDef)
    (hD : varMat P e = V) :
    crossCov P (fun ω => olsCoef X (X *ᵥ β + e ω)) (fun ω => glsCoef X V (X *ᵥ β + e ω)) =
        (Xᵀ * V⁻¹ * X)⁻¹ ∧
      varMat P (fun ω => olsCoef X (X *ᵥ β + e ω) - glsCoef X V (X *ᵥ β + e ω)) =
        (Xᵀ * X)⁻¹ * (Xᵀ * V * X) * (Xᵀ * X)⁻¹ - (Xᵀ * V⁻¹ * X)⁻¹ ∧
      crossCov P (fun ω => olsCoef X (X *ᵥ β + e ω) - glsCoef X V (X *ᵥ β + e ω))
        (fun ω => olsCoef X (X *ᵥ β + e ω)) =
        (Xᵀ * X)⁻¹ * (Xᵀ * V * X) * (Xᵀ * X)⁻¹ - (Xᵀ * V⁻¹ * X)⁻¹ := by
  have hXV := gls_det_ne_zero X hX hV
  set A := (Xᵀ * X)⁻¹ * Xᵀ with hA
  set B := (Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹) with hB
  have hols : (fun ω => olsCoef X (X *ᵥ β + e ω)) = fun ω => β + A *ᵥ e ω :=
    moments_ols_affine X hX β e
  have hgls : (fun ω => glsCoef X V (X *ᵥ β + e ω)) = fun ω => β + B *ᵥ e ω :=
    review_1_6_4 X hXV β e
  have hdiff : (fun ω => olsCoef X (X *ᵥ β + e ω) - glsCoef X V (X *ᵥ β + e ω)) =
      fun ω => 0 + (A - B) *ᵥ e ω := by
    funext ω
    rw [congrFun hols ω, congrFun hgls ω, Matrix.sub_mulVec]
    abel
  have hVt : Vᵀ = V := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hV.isHermitian.eq
  have hVit : V⁻¹ᵀ = V⁻¹ := by rw [transpose_nonsing_inv, hVt]
  have hHit : (Xᵀ * V⁻¹ * X)⁻¹ᵀ = (Xᵀ * V⁻¹ * X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hVit,
      Matrix.mul_assoc]
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  have hAVB : A * V * Bᵀ = (Xᵀ * V⁻¹ * X)⁻¹ := by
    rw [hA, hB, transpose_mul, transpose_mul, hVit, hHit, transpose_transpose]
    have e1 : (Xᵀ * X)⁻¹ * Xᵀ * V * (V⁻¹ * X * (Xᵀ * V⁻¹ * X)⁻¹) =
        (Xᵀ * X)⁻¹ * (Xᵀ * X) * (Xᵀ * V⁻¹ * X)⁻¹ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V V⁻¹, mul_nonsing_inv _ hVu, Matrix.one_mul]
    rw [e1, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), Matrix.one_mul]
  have hBVA : B * V * Aᵀ = (Xᵀ * V⁻¹ * X)⁻¹ := by
    rw [hA, hB, transpose_mul, transpose_transpose, cov_gram_inv_transpose]
    have e1 : (Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹) * V * (X * (Xᵀ * X)⁻¹) =
        (Xᵀ * V⁻¹ * X)⁻¹ * ((Xᵀ * X) * (Xᵀ * X)⁻¹) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V⁻¹ V, nonsing_inv_mul _ hVu, Matrix.one_mul]
    rw [e1, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX), Matrix.mul_one]
  have hBVB : B * V * Bᵀ = (Xᵀ * V⁻¹ * X)⁻¹ := gls_AVAt X hV hXV
  have hAVA : A * V * Aᵀ = (Xᵀ * X)⁻¹ * (Xᵀ * V * X) * (Xᵀ * X)⁻¹ := by
    rw [hA, transpose_mul, transpose_transpose, cov_gram_inv_transpose]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hols, hgls, moments_crossCov_affine hL, hD, hAVB]
  · rw [hdiff, moments_varMat_affine hL, hD, transpose_sub]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hAVA, hAVB, hBVA, hBVB]
    abel
  · rw [hdiff, hols, show (fun ω => β + A *ᵥ e ω) = fun ω => β + A *ᵥ e ω from rfl,
      moments_crossCov_affine hL, hD, Matrix.sub_mul, Matrix.sub_mul, hAVA, hBVA]

omit [DecidableEq n] [DecidableEq k] in
/-- `Σ(Yᵢ − Ȳ)² ≤ Σ Yᵢ²`. -/
theorem ex_tss_le (y : n → ℝ) : tss y ≤ y ⬝ᵥ y := by
  by_cases hn : (Fintype.card n : ℝ) = 0
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hn)
    simp [tss, dotProduct]
  have hsum : ∑ i, y i = (Fintype.card n : ℝ) * sampleMean y := by
    rw [sampleMean]
    field_simp
  have e : tss y = y ⬝ᵥ y - (Fintype.card n : ℝ) * sampleMean y ^ 2 := by
    have h2 : ∀ i, (y i - sampleMean y) ^ 2 =
        y i * y i - 2 * sampleMean y * y i + sampleMean y ^ 2 := fun i => by ring
    simp only [tss, dotProduct, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]
    ring
  rw [e]
  have : 0 ≤ (Fintype.card n : ℝ) * sampleMean y ^ 2 := by positivity
  linarith

omit [DecidableEq n] in
/-- Hansen, Exercise 4.21, p. 137: OLS minimises the sum of squared residuals, so for the GLS
coefficient (indeed any `β̃`) `ê'ê ≤ ẽ'ẽ`. With the printed (inconsistent) denominators —
`Y'Y` for OLS, `Y*'Y* = Σ(Yᵢ − Ȳ)²` for GLS (corrections) — still `R̃² ≤ R̂²`, because
`Y*'Y* ≤ Y'Y`; so the GLS-residual `R²` is the smaller. -/
theorem exercise_4_21 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (b : k → ℝ)
    (hy : 0 < tss y) :
    olsResid X y ⬝ᵥ olsResid X y ≤ (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) ∧
      1 - (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) / tss y ≤
        1 - olsResid X y ⬝ᵥ olsResid X y / (y ⬝ᵥ y) := by
  classical
  have h1 : olsResid X y ⬝ᵥ olsResid X y ≤ (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) :=
    (eq_1_2_1 X hX y b).2
  refine ⟨h1, ?_⟩
  have hyy : tss y ≤ y ⬝ᵥ y := ex_tss_le y
  have hpos : 0 < y ⬝ᵥ y := lt_of_lt_of_le hy hyy
  have h0 : 0 ≤ olsResid X y ⬝ᵥ olsResid X y := alg_dot_self_nonneg _
  have h2 : olsResid X y ⬝ᵥ olsResid X y / (y ⬝ᵥ y) ≤
      olsResid X y ⬝ᵥ olsResid X y / tss y := div_le_div_of_nonneg_left h0 hy hyy
  have h3 : olsResid X y ⬝ᵥ olsResid X y / tss y ≤ (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) / tss y :=
    div_le_div_of_nonneg_right h1 hy.le
  linarith

omit [DecidableEq n] in
/-- Hansen, Exercise 4.23, p. 137: the ridge estimator `β̂ = (X'X + λI)⁻¹X'Y` (`λ > 0`) has
`E[β̂ | X] = (X'X + λI)⁻¹X'Xβ`, which equals `β` only if `β = 0`: ridge is biased. -/
theorem exercise_4_23 (X : Matrix n k ℝ) {lam : ℝ} (hlam : 0 < lam) (β : k → ℝ)
    {e : Ω → n → ℝ} (hint : ∀ i, Integrable (fun ω => e ω i) P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) :
    meanVec P (fun ω => (Xᵀ * X + lam • 1)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ β + e ω))) =
        (Xᵀ * X + lam • 1)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ β) ∧
      ((Xᵀ * X + lam • 1)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ β) = β ↔ β = 0) := by
  have hpd : (Xᵀ * X + lam • 1).PosDef := by
    have h1 : (Xᵀ * X).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self X
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    exact Matrix.PosDef.posSemidef_add h1 (PosDef.one.smul hlam)
  have hu : IsUnit (Xᵀ * X + lam • 1).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  refine ⟨?_, ?_⟩
  · have e1 : (fun ω => (Xᵀ * X + lam • 1)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ β + e ω))) =
        fun ω => (Xᵀ * X + lam • 1)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ β) +
          ((Xᵀ * X + lam • 1)⁻¹ * Xᵀ) *ᵥ e ω := by
      funext ω
      simp only [mulVec_add, mulVec_mulVec]
    rw [e1, moments_meanVec_affine hint, show meanVec P e = 0 from funext h0, mulVec_zero,
      add_zero]
  · constructor
    · intro h
      have h2 : (Xᵀ * X) *ᵥ β = (Xᵀ * X + lam • 1) *ᵥ β := by
        conv_rhs => rw [← h]
        rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
      rw [add_mulVec, smul_mulVec, one_mulVec] at h2
      have h3 : lam • β = 0 := by
        have := congrArg (· - (Xᵀ * X) *ᵥ β) h2
        simpa using this.symm
      exact (smul_eq_zero.mp h3).resolve_left hlam.ne'
    · rintro rfl
      simp

/-! ### Third moments (Exercises 4.2, 4.12, 4.13) -/

omit [Fintype n] [DecidableEq n] in
/-- A triple product `e_a e_b e_c` with `(e_a, e_b)` independent of the mean-zero `e_c` is
integrable with expectation `0`. -/
theorem ex_triple_zero {e : n → Ω → ℝ} (hL : ∀ i, MemLp (e i) 2 P)
    (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) (a b c : n)
    (hind : IndepFun (fun ω => (e a ω, e b ω)) (e c) P) :
    Integrable (fun ω => e a ω * e b ω * e c ω) P ∧ ∫ ω, e a ω * e b ω * e c ω ∂P = 0 := by
  have h2 : IndepFun (fun ω => e a ω * e b ω) (e c) P :=
    hind.comp (φ := fun p : ℝ × ℝ => p.1 * p.2) (ψ := id) (measurable_fst.mul measurable_snd)
      measurable_id
  have hab : Integrable (fun ω => e a ω * e b ω) P := (hL a).integrable_mul (hL b)
  exact ⟨h2.integrable_mul hab ((hL c).integrable one_le_two),
    by rw [h2.integral_fun_mul_eq_mul_integral hab.aestronglyMeasurable
      (hL c).aestronglyMeasurable, h0, mul_zero]⟩

omit [DecidableEq n] in
/-- `E[(Σᵢ cᵢeᵢ)³] = Σᵢ cᵢ³E[eᵢ³]` for independent, mean-zero `eᵢ` with finite third moments:
every cross term `E[eᵢeⱼeₗ]` with not all indices equal vanishes. -/
theorem ex_third_moment {e : n → Ω → ℝ} (hind : iIndepFun e P) (hL : ∀ i, MemLp (e i) 3 P)
    (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) (c : n → ℝ) :
    ∫ ω, (∑ i, c i * e i ω) ^ 3 ∂P = ∑ i, c i ^ 3 * ∫ ω, e i ω ^ 3 ∂P := by
  classical
  have hL2 : ∀ i, MemLp (e i) 2 P := fun i => (hL i).mono_exponent (by norm_num)
  have hae : ∀ i, AEMeasurable (e i) P := fun i => (hL i).aestronglyMeasurable.aemeasurable
  have h3 : ∀ i, Integrable (fun ω => e i ω ^ 3) P := fun i =>
    ((hL i).integrable_norm_pow (p := 3) (by norm_num)).mono'
      ((hae i).pow_const 3).aestronglyMeasurable (ae_of_all _ fun ω => by simp [norm_pow])
  have key : ∀ i j l, Integrable (fun ω => e i ω * e j ω * e l ω) P ∧
      ∫ ω, e i ω * e j ω * e l ω ∂P = if i = j ∧ j = l then ∫ ω, e i ω ^ 3 ∂P else 0 := by
    intro i j l
    by_cases hij : i = j
    · by_cases hil : i = l
      · subst hij; subst hil
        have e1 : (fun ω => e i ω * e i ω * e i ω) = fun ω => e i ω ^ 3 := funext fun ω => by ring
        rw [e1]
        exact ⟨h3 i, by simp⟩
      · subst hij
        have h := ex_triple_zero hL2 h0 i i l (hind.indepFun_prodMk₀ hae i i l hil hil)
        refine ⟨h.1, ?_⟩
        rw [h.2]
        simp [hil]
    · by_cases hil : i = l
      · subst hil
        have h := ex_triple_zero hL2 h0 i i j (hind.indepFun_prodMk₀ hae i i j hij hij)
        have e1 : (fun ω => e i ω * e j ω * e i ω) = fun ω => e i ω * e i ω * e j ω :=
          funext fun ω => by ring
        rw [e1]
        refine ⟨h.1, ?_⟩
        rw [h.2]
        simp [hij]
      · have h := ex_triple_zero hL2 h0 j l i
          (hind.indepFun_prodMk₀ hae j l i (Ne.symm hij) (Ne.symm hil))
        have e1 : (fun ω => e i ω * e j ω * e l ω) = fun ω => e j ω * e l ω * e i ω :=
          funext fun ω => by ring
        rw [e1]
        refine ⟨h.1, ?_⟩
        rw [h.2]
        simp [hij]
  have hcube : ∀ ω, (∑ i, c i * e i ω) ^ 3 =
      ∑ i, ∑ j, ∑ l, c i * c j * c l * (e i ω * e j ω * e l ω) := fun ω => by
    simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hcube]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun l _ => (key i j l).1.const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    (key i j l).1.const_mul _]
  simp_rw [integral_finsetSum _ fun l _ => (key i _ l).1.const_mul _, integral_const_mul,
    fun j l => (key i j l).2]
  simp only [mul_ite, mul_zero, ite_and]
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [↓reduceIte]
  ring

omit [DecidableEq n] in
/-- Hansen, Exercises 4.2 and 4.12, pp. 134–135: for an i.i.d. sample with mean `μ` and
`μ₃ = E[(Y − μ)³]`, `E[(Ȳ − μ)³] = μ₃/n²`; it is zero if and only if `μ₃ = 0`. -/
theorem exercise_4_2 [Nonempty n] {Y : n → Ω → ℝ} (hind : iIndepFun Y P)
    (hL : ∀ i, MemLp (Y i) 3 P) {μ μ3 : ℝ} (hμ : ∀ i, ∫ ω, Y i ω ∂P = μ)
    (hμ3 : ∀ i, ∫ ω, (Y i ω - μ) ^ 3 ∂P = μ3) :
    ∫ ω, ((∑ i, Y i ω) / Fintype.card n - μ) ^ 3 ∂P = μ3 / (Fintype.card n : ℝ) ^ 2 ∧
      (∫ ω, ((∑ i, Y i ω) / Fintype.card n - μ) ^ 3 ∂P = 0 ↔ μ3 = 0) := by
  classical
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set e : n → Ω → ℝ := fun i ω => Y i ω - μ with he
  have hind' : iIndepFun e P := hind.comp (fun _ y => y - μ) fun _ => measurable_id.sub_const μ
  have heL : ∀ i, MemLp (e i) 3 P := fun i => (hL i).sub (memLp_const μ)
  have he0 : ∀ i, ∫ ω, e i ω ∂P = 0 := fun i => by
    simp only [he]
    rw [integral_sub ((hL i).integrable (by norm_num)) (integrable_const μ), hμ]
    simp
  have hrep : ∀ ω, (∑ i, Y i ω) / Fintype.card n - μ =
      ∑ i, (Fintype.card n : ℝ)⁻¹ * e i ω := fun ω => by
    simp only [he, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
  have h : ∫ ω, ((∑ i, Y i ω) / Fintype.card n - μ) ^ 3 ∂P = μ3 / (Fintype.card n : ℝ) ^ 2 := by
    simp_rw [hrep]
    rw [ex_third_moment hind' heL he0]
    simp only [he, hμ3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  refine ⟨h, ?_⟩
  rw [h, div_eq_zero_iff]
  simp [hN]

omit [DecidableEq n] in
/-- Hansen, Exercise 4.13, p. 135: in the simple regression `Y = Xβ + e` with independent errors,
`E[eᵢ | X] = 0` and `μ₃ᵢ = E[eᵢ³ | X]` (conditioning on a fixed `X` with `Σ Xᵢ² > 0`),
`E[(β̂ − β)³ | X] = Σ Xᵢ³μ₃ᵢ/(Σ Xᵢ²)³`. -/
theorem exercise_4_13 (x : n → ℝ) (hx : 0 < ∑ i, x i ^ 2) (β : ℝ) {e : n → Ω → ℝ}
    (hind : iIndepFun e P) (hL : ∀ i, MemLp (e i) 3 P) (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) :
    ∫ ω, (olsCoef (Matrix.of fun i (_ : Fin 1) => x i)
        ((Matrix.of fun i (_ : Fin 1) => x i) *ᵥ (fun _ => β) + fun i => e i ω) 0 - β) ^ 3 ∂P =
      (∑ i, x i ^ 3 * ∫ ω, e i ω ^ 3 ∂P) / (∑ i, x i ^ 2) ^ 3 := by
  classical
  set X : Matrix n (Fin 1) ℝ := Matrix.of fun i _ => x i with hXd
  have hG : (Xᵀ * X)⁻¹ = Matrix.of fun _ _ => (∑ i, x i ^ 2)⁻¹ := by
    apply inv_eq_left_inv
    ext a b
    fin_cases a; fin_cases b
    simp [hXd, mul_apply, sq]
    field_simp
  have hX : (Xᵀ * X).det ≠ 0 := by
    rw [Matrix.det_unique]
    simpa [hXd, mul_apply, sq] using hx.ne'
  have hrep : ∀ ω, olsCoef X (X *ᵥ (fun _ => β) + fun i => e i ω) 0 - β =
      ∑ i, (x i / ∑ j, x j ^ 2) * e i ω := fun ω => by
    rw [eq_4_6 X hX, Pi.add_apply, add_sub_cancel_left, hG]
    simp only [mulVec, dotProduct, mul_apply, transpose_apply, of_apply, hXd,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hrep]
  rw [ex_third_moment hind hL h0, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow]
  ring

omit [DecidableEq n] in
/-- Hansen, Exercise 4.1, p. 134: for an i.i.d. sample and an integer `m`, the moment estimator
`μ̂ₘ = n⁻¹Σ Yᵢᵐ` is unbiased for `μₘ = E[Yᵐ]`, and, when `E[Y²ᵐ] < ∞` (the assumption needed),
`var[μ̂ₘ] = (μ₂ₘ − μₘ²)/n`. -/
theorem exercise_4_1 [Nonempty n] {Y : n → Ω → ℝ} (hind : iIndepFun Y P) (m : ℕ)
    (hL : ∀ i, MemLp (fun ω => Y i ω ^ m) 2 P) {μm μ2m : ℝ}
    (h1 : ∀ i, ∫ ω, Y i ω ^ m ∂P = μm) (h2 : ∀ i, ∫ ω, Y i ω ^ (2 * m) ∂P = μ2m) :
    IsUnbiasedEst P (fun ω => (∑ i, Y i ω ^ m) / Fintype.card n) μm ∧
      variance (fun ω => (∑ i, Y i ω ^ m) / Fintype.card n) P =
        (μ2m - μm ^ 2) / Fintype.card n := by
  classical
  have hind' : iIndepFun (fun i ω => Y i ω ^ m) P :=
    hind.comp (fun _ y => y ^ m) fun _ => measurable_id.pow_const m
  have hvar : ∀ i, variance (fun ω => Y i ω ^ m) P = μ2m - μm ^ 2 := fun i => by
    rw [variance_eq_sub (hL i)]
    simp only [Pi.pow_apply, ← pow_mul, mul_comm m 2, h2 i, h1 i]
  exact smp_sample_mean hL (fun i j hij => hind'.indepFun hij) h1 hvar

/-- Hansen, Exercise 4.17, p. 136, at a given value `X = x` (with `γ + θx ≥ 0`): (a) with
`u = Y − (γ + θx)^{1/2}`, `E[u | X] = 0` follows from (4.64); (b)
`E[Y² | X] = γ + θx + E[u² | X]`, so the regression (4.65) of `Y²` on `X` is linear only if
`E[u² | X]` is linear in `x`; (c) under homoskedasticity `E[u² | X] = σ²` the intercept is
`γ + σ²`: `θ` is recovered, `γ` only together with `σ²`. -/
theorem exercise_4_17 {Y : Ω → ℝ} (hY : MemLp Y 2 P) {γ θ x : ℝ} (hpos : 0 ≤ γ + θ * x)
    (hmean : ∫ ω, Y ω ∂P = Real.sqrt (γ + θ * x)) :
    ∫ ω, (Y ω - Real.sqrt (γ + θ * x)) ∂P = 0 ∧
      ∫ ω, Y ω ^ 2 ∂P = γ + θ * x + ∫ ω, (Y ω - Real.sqrt (γ + θ * x)) ^ 2 ∂P := by
  set r := Real.sqrt (γ + θ * x) with hr
  have hYI : Integrable Y P := hY.integrable one_le_two
  have hY2 : Integrable (fun ω => Y ω ^ 2) P :=
    (hY.integrable_mul hY).congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
  have h0 : ∫ ω, (Y ω - r) ∂P = 0 := by
    rw [integral_sub hYI (integrable_const r), hmean]
    simp
  refine ⟨h0, ?_⟩
  have hexp : ∀ ω, (Y ω - r) ^ 2 = Y ω ^ 2 - 2 * r * Y ω + r ^ 2 := fun ω => by ring
  simp_rw [hexp]
  have hI : Integrable (fun ω => Y ω ^ 2 - 2 * r * Y ω) P := hY2.sub (hYI.const_mul _)
  rw [integral_add hI (integrable_const _), integral_sub hY2 (hYI.const_mul _),
    integral_const_mul, hmean]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hr2 : r ^ 2 = γ + θ * x := Real.sq_sqrt hpos
  linear_combination hr2

/-- The uniform law on `{0, 1} × {0, 1}` used in Exercise 4.22. -/
noncomputable def ex422Law : Measure (Fin 2 × Fin 2) :=
  ∑ r, ENNReal.ofReal (1 / 4) • Measure.dirac r

/-- Expectations under `ex422Law` are averages over the four points. -/
theorem ex422_integral (g : Fin 2 × Fin 2 → ℝ) :
    ∫ r, g r ∂ex422Law = ∑ r, (1 / 4) * g r := by
  have hint : ∀ r ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
      Integrable g (ENNReal.ofReal (1 / 4) • Measure.dirac r) := fun r _ =>
    ((integrable_const (g r)).congr (ae_eq_dirac g).symm).smul_measure ENNReal.ofReal_ne_top
  rw [ex422Law, integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]

omit [DecidableEq n] in
/-- Hansen, Exercise 4.22, p. 137: i.i.d. sampling does not imply homoskedasticity. Let
`X ∈ {1, 2}` and `e = X·S` with an independent sign `S = ±1`, each of the four points with
probability `1/4`. Then `E[e | X] = 0` but `E[e² | X = 1] = 1 ≠ 4 = E[e² | X = 2]`; and `n`
independent draws of `(X, e)` satisfy Assumption 4.1. -/
theorem exercise_4_22 :
    IsProbabilityMeasure ex422Law ∧
      (∀ a : Fin 2, ∫ r, (if r.1 = a then ((r.1 : ℝ) + 1) * (if r.2 = 0 then 1 else -1) else 0)
        ∂ex422Law = 0) ∧
      (∀ a : Fin 2, ∫ r, (if r.1 = a then (1 : ℝ) else 0) ∂ex422Law = 1 / 2) ∧
      ∫ r, (if r.1 = 0 then (((r.1 : ℝ) + 1) * (if r.2 = 0 then 1 else -1)) ^ 2 else 0)
        ∂ex422Law = 1 / 2 * 1 ∧
      ∫ r, (if r.1 = 1 then (((r.1 : ℝ) + 1) * (if r.2 = 0 then 1 else -1)) ^ 2 else 0)
        ∂ex422Law = 1 / 2 * 4 ∧
      Assumption41 (Measure.pi fun _ : n => ex422Law) (fun i ω => ω i) ex422Law := by
  have hP : IsProbabilityMeasure ex422Law := by
    constructor
    simp only [ex422Law, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_prod, Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (by norm_num)]
    norm_num
  refine ⟨hP, fun a => ?_, fun a => ?_, ?_, ?_, smp_assumption41_instance ex422Law⟩
  · rw [ex422_integral]
    fin_cases a
    all_goals simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    all_goals norm_num
  · rw [ex422_integral]
    fin_cases a
    all_goals simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    all_goals norm_num
  · rw [ex422_integral]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  · rw [ex422_integral]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

end Hansen.LeastSquaresRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Conditioning on the regressors of a random sample

Hansen, *Econometrics* (2022), §4.5, (4.4), p. 100, and §4.6, the derivation of (4.8), p. 102.

Under Assumption 4.1 the observations `(Yᵢ, Xᵢ)` are independent (identical distribution is not
needed here), and conditioning on `X` is conditioning on `σ(X₁, …, Xₙ)`:

* (4.4): `E[Yᵢ | X₁, …, Xₙ] = E[Yᵢ | Xᵢ] = Xᵢ'β` under the linear conditional mean (4.2)
  (`eq_4_4`);
* p. 102: for `i ≠ j`, `E[eᵢeⱼ | X] = E[eᵢ | Xᵢ]E[eⱼ | Xⱼ] = 0`, and `E[eᵢ² | X] = E[eᵢ² | Xᵢ] =
  σᵢ²`, so `D = E[ee' | X] = diag(σ₁², …, σₙ²)` (`eq_4_8`).

The proofs are F3's conditional independence lemma (`cei_condExp_sample`,
`cei_condExp_mul_sample`, `cei_sample_errors`). The fixed-design results of this project take
`D` as given (corrections, item 9); `eq_4_8` derives its diagonal form.
-/

namespace Hansen.LeastSquaresRegression

open MeasureTheory ProbabilityTheory Econometrics.SamplingDistributions

/-- Hansen, **(4.4)**, p. 100: for independent observations `(Yᵢ, Xᵢ)` with the linear
conditional mean `E[Yᵢ | Xᵢ] = Xᵢ'β` ((4.2)), `E[Yᵢ | X₁, …, Xₙ] = E[Yᵢ | Xᵢ] = Xᵢ'β`
almost surely. -/
theorem eq_4_4 {Ω ι k : Type*} [Fintype k] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {X : ι → Ω → k → ℝ} (hY : ∀ i, Measurable (Y i))
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun (fun i ω => (Y i ω, X i ω)) μ)
    (hYi : ∀ i, Integrable (Y i) μ) (β : k → ℝ)
    (hlin : ∀ i, μ[Y i | MeasurableSpace.comap (X i) inferInstance] =ᵐ[μ]
      fun ω => ∑ j, X i ω j * β j) (i : ι) :
    μ[Y i | ⨆ l, MeasurableSpace.comap (X l) inferInstance] =ᵐ[μ]
        μ[Y i | MeasurableSpace.comap (X i) inferInstance] ∧
      μ[Y i | ⨆ l, MeasurableSpace.comap (X l) inferInstance] =ᵐ[μ]
        fun ω => ∑ j, X i ω j * β j := by
  have hD : ∀ l, Measurable fun ω => (Y l ω, X l ω) := fun l => (hY l).prodMk (hX l)
  have hXD : ∀ l, MeasurableSpace.comap (X l) inferInstance ≤
      MeasurableSpace.comap (fun ω => (Y l ω, X l ω)) inferInstance := fun l =>
    Measurable.comap_le (measurable_snd.comp (Measurable.of_comap_le le_rfl) :
      Measurable[MeasurableSpace.comap (fun ω => (Y l ω, X l ω)) inferInstance] (X l))
  have hm : Measurable[MeasurableSpace.comap (fun ω => (Y i ω, X i ω)) inferInstance] (Y i) :=
    measurable_fst.comp (Measurable.of_comap_le le_rfl)
  have h := cei_condExp_sample hD hind hXD i hm.stronglyMeasurable (hYi i)
  exact ⟨h, h.trans (hlin i)⟩

/-- Hansen, **(4.8)**, p. 102: for independent observations `(Yᵢ, Xᵢ)`, errors
`eᵢ = Yᵢ − Xᵢ'β` with `E[eᵢ | Xᵢ] = 0` ((4.2)) and `eᵢ²` integrable, the conditional covariance
matrix `D = E[ee' | X]` is diagonal with `i`th diagonal element `σᵢ² = E[eᵢ² | Xᵢ]`: entry
`(i, j)` is `σᵢ²` if `i = j` and `0` otherwise. For `i ≠ j` the entry is Hansen's
`E[eᵢ | Xᵢ]E[eⱼ | Xⱼ]` (`cei_condExp_mul_sample`). -/
theorem eq_4_8 {Ω ι k : Type*} [Fintype k] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {X : ι → Ω → k → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun (fun i ω => (Y i ω, X i ω)) μ) (β : k → ℝ)
    (hei : ∀ i, Integrable (fun ω => Y i ω - ∑ j, X i ω j * β j) μ)
    (he2 : ∀ i, Integrable ((fun ω => Y i ω - ∑ j, X i ω j * β j) *
      (fun ω => Y i ω - ∑ j, X i ω j * β j)) μ)
    (hmean : ∀ i, μ[fun ω => Y i ω - ∑ j, X i ω j * β j |
      MeasurableSpace.comap (X i) inferInstance] =ᵐ[μ] 0) (i i' : ι) :
    μ[(fun ω => Y i ω - ∑ j, X i ω j * β j) * (fun ω => Y i' ω - ∑ j, X i' ω j * β j) |
        ⨆ l, MeasurableSpace.comap (X l) inferInstance] =ᵐ[μ]
      if i = i' then μ[(fun ω => Y i ω - ∑ j, X i ω j * β j) *
        (fun ω => Y i ω - ∑ j, X i ω j * β j) | MeasurableSpace.comap (X i) inferInstance]
      else 0 := by
  have hD : ∀ l, Measurable fun ω => (Y l ω, X l ω) := fun l => (hY l).prodMk (hX l)
  have hXD : ∀ l, MeasurableSpace.comap (X l) inferInstance ≤
      MeasurableSpace.comap (fun ω => (Y l ω, X l ω)) inferInstance := fun l =>
    Measurable.comap_le (measurable_snd.comp (Measurable.of_comap_le le_rfl) :
      Measurable[MeasurableSpace.comap (fun ω => (Y l ω, X l ω)) inferInstance] (X l))
  have hg : Measurable fun p : ℝ × (k → ℝ) => p.1 - ∑ j, p.2 j * β j := by fun_prop
  obtain ⟨-, h2, h3⟩ := cei_sample_errors (ε := fun i ω => Y i ω - ∑ j, X i ω j * β j) hD hind
    hXD (fun l => (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable) hei he2 hmean
  by_cases hii : i = i'
  · subst hii
    simpa using h3 i
  · simpa [hii] using h2 i i' hii

end Hansen.LeastSquaresRegression

set_option linter.style.longLine false
#print axioms Hansen.LeastSquaresRegression.Assumption41
#print axioms Hansen.LeastSquaresRegression.smp_assumption41_instance
#print axioms Hansen.LeastSquaresRegression.IsUnbiasedEst
#print axioms Hansen.LeastSquaresRegression.smp_sample_mean
#print axioms Hansen.LeastSquaresRegression.smp_dummy_undefined
#print axioms Hansen.LeastSquaresRegression.smpBernoulli
#print axioms Hansen.LeastSquaresRegression.smp_dummy_instance
#print axioms Hansen.LeastSquaresRegression.gm_crossCov_mulVec_right
#print axioms Hansen.LeastSquaresRegression.gm_crossCov_comm
#print axioms Hansen.LeastSquaresRegression.gm_varMat_transpose
#print axioms Hansen.LeastSquaresRegression.gm_cr_bound
#print axioms Hansen.LeastSquaresRegression.IsUnbiasedLR
#print axioms Hansen.LeastSquaresRegression.gm_linear_isUnbiasedLR
#print axioms Hansen.LeastSquaresRegression.gm_gls_isUnbiasedLR
#print axioms Hansen.LeastSquaresRegression.gmTrunc
#print axioms Hansen.LeastSquaresRegression.gm_coord_measurable
#print axioms Hansen.LeastSquaresRegression.gm_trunc_props
#print axioms Hansen.LeastSquaresRegression.gm_trunc_memLp
#print axioms Hansen.LeastSquaresRegression.gm_trunc_mul
#print axioms Hansen.LeastSquaresRegression.gm_coord_moments
#print axioms Hansen.LeastSquaresRegression.gm_tilt_identity
#print axioms Hansen.LeastSquaresRegression.gm_submodel_bound
#print axioms Hansen.LeastSquaresRegression.gm_trunc_tendsto
#print axioms Hansen.LeastSquaresRegression.gm_inv_scale
#print axioms Hansen.LeastSquaresRegression.theorem_4_5
#print axioms Hansen.LeastSquaresRegression.theorem_4_4
#print axioms Hansen.LeastSquaresRegression.gm_gls_attains
#print axioms Hansen.LeastSquaresRegression.gm_theorem_4_5_instance
#print axioms Hansen.LeastSquaresRegression.eq_4_14
#print axioms Hansen.LeastSquaresRegression.gm_printed_psi_unbounded
#print axioms Hansen.LeastSquaresRegression.gmCexPt
#print axioms Hansen.LeastSquaresRegression.gmCexWt
#print axioms Hansen.LeastSquaresRegression.gmCexLaw
#print axioms Hansen.LeastSquaresRegression.gm_cex_integral
#print axioms Hansen.LeastSquaresRegression.gm_printed_bound_false
#print axioms Hansen.LeastSquaresRegression.mom_second
#print axioms Hansen.LeastSquaresRegression.mom_D_symm
#print axioms Hansen.LeastSquaresRegression.mom_quadForm
#print axioms Hansen.LeastSquaresRegression.mom_sq_linear
#print axioms Hansen.LeastSquaresRegression.mom_XDX_sum
#print axioms Hansen.LeastSquaresRegression.eq_4_6
#print axioms Hansen.LeastSquaresRegression.theorem_4_1
#print axioms Hansen.LeastSquaresRegression.eq_4_9
#print axioms Hansen.LeastSquaresRegression.theorem_4_2
#print axioms Hansen.LeastSquaresRegression.theorem_4_2_sum
#print axioms Hansen.LeastSquaresRegression.theorem_4_2_homo
#print axioms Hansen.LeastSquaresRegression.eq_4_20_4_21
#print axioms Hansen.LeastSquaresRegression.eq_4_22
#print axioms Hansen.LeastSquaresRegression.eq_4_23_4_24
#print axioms Hansen.LeastSquaresRegression.mom_gls_diag
#print axioms Hansen.LeastSquaresRegression.mom_annMat_diag
#print axioms Hansen.LeastSquaresRegression.eq_4_25
#print axioms Hansen.LeastSquaresRegression.eq_4_26_4_27
#print axioms Hansen.LeastSquaresRegression.mom_loo_moments
#print axioms Hansen.LeastSquaresRegression.mom_loo_var_homo
#print axioms Hansen.LeastSquaresRegression.stdResid
#print axioms Hansen.LeastSquaresRegression.eq_4_29
#print axioms Hansen.LeastSquaresRegression.eq_4_30
#print axioms Hansen.LeastSquaresRegression.eq_4_30_diag
#print axioms Hansen.LeastSquaresRegression.mom_sigmaHat2_homo
#print axioms Hansen.LeastSquaresRegression.eq_4_31
#print axioms Hansen.LeastSquaresRegression.sigmaBar2
#print axioms Hansen.LeastSquaresRegression.eq_4_32
#print axioms Hansen.LeastSquaresRegression.mom_quad_var
#print axioms Hansen.LeastSquaresRegression.theorem_4_6
#print axioms Hansen.LeastSquaresRegression.mom_loo_msfe
#print axioms Hansen.LeastSquaresRegression.theorem_4_6_loo
#print axioms Hansen.LeastSquaresRegression.expMat
#print axioms Hansen.LeastSquaresRegression.covSandwich
#print axioms Hansen.LeastSquaresRegression.covHom
#print axioms Hansen.LeastSquaresRegression.covIdeal
#print axioms Hansen.LeastSquaresRegression.covHC0
#print axioms Hansen.LeastSquaresRegression.covHC1
#print axioms Hansen.LeastSquaresRegression.covHC2
#print axioms Hansen.LeastSquaresRegression.covHC3
#print axioms Hansen.LeastSquaresRegression.cov_gram_inv_transpose
#print axioms Hansen.LeastSquaresRegression.cov_meat_quad
#print axioms Hansen.LeastSquaresRegression.cov_meat_posSemidef
#print axioms Hansen.LeastSquaresRegression.cov_sandwich_mono
#print axioms Hansen.LeastSquaresRegression.cov_sandwich_apply
#print axioms Hansen.LeastSquaresRegression.cov_expMat_sandwich
#print axioms Hansen.LeastSquaresRegression.cov_sandwich_diag
#print axioms Hansen.LeastSquaresRegression.eq_4_35
#print axioms Hansen.LeastSquaresRegression.cov_hom_mean
#print axioms Hansen.LeastSquaresRegression.cov_ratio_k1
#print axioms Hansen.LeastSquaresRegression.cov_kurtosis_ge_one
#print axioms Hansen.LeastSquaresRegression.cov_sandwich_const
#print axioms Hansen.LeastSquaresRegression.cov_ideal_unbiased
#print axioms Hansen.LeastSquaresRegression.eq_4_38_4_39
#print axioms Hansen.LeastSquaresRegression.eq_4_40
#print axioms Hansen.LeastSquaresRegression.eq_4_40_printed_false
#print axioms Hansen.LeastSquaresRegression.cov_hc0_bias
#print axioms Hansen.LeastSquaresRegression.eq_4_41
#print axioms Hansen.LeastSquaresRegression.cov_hc3_conservative
#print axioms Hansen.LeastSquaresRegression.stdErr
#print axioms Hansen.LeastSquaresRegression.eq_4_42
#print axioms Hansen.LeastSquaresRegression.sparseX
#print axioms Hansen.LeastSquaresRegression.sparse_sum_ne
#print axioms Hansen.LeastSquaresRegression.sparse_gram
#print axioms Hansen.LeastSquaresRegression.sparse_dummy
#print axioms Hansen.LeastSquaresRegression.rbarSq
#print axioms Hansen.LeastSquaresRegression.rbarSqPrinted
#print axioms Hansen.LeastSquaresRegression.rtildeSq
#print axioms Hansen.LeastSquaresRegression.fit_rbarSq
#print axioms Hansen.LeastSquaresRegression.fit_rbarSq_printed_false
#print axioms Hansen.LeastSquaresRegression.fit_rbarSq_printed_instance
#print axioms Hansen.LeastSquaresRegression.fit_rtildeSq_intercept
#print axioms Hansen.LeastSquaresRegression.eq_4_20_var
#print axioms Hansen.LeastSquaresRegression.eq_4_20_tendsto
#print axioms Hansen.LeastSquaresRegression.clRows
#print axioms Hansen.LeastSquaresRegression.clVec
#print axioms Hansen.LeastSquaresRegression.eq_4_49
#print axioms Hansen.LeastSquaresRegression.theorem_4_7
#print axioms Hansen.LeastSquaresRegression.eq_4_51
#print axioms Hansen.LeastSquaresRegression.eq_4_52
#print axioms Hansen.LeastSquaresRegression.eq_4_53
#print axioms Hansen.LeastSquaresRegression.eq_4_54
#print axioms Hansen.LeastSquaresRegression.cl_omegaTilde_unbiased
#print axioms Hansen.LeastSquaresRegression.clusterAdj
#print axioms Hansen.LeastSquaresRegression.cl_adj_singletons
#print axioms Hansen.LeastSquaresRegression.clLooCoef
#print axioms Hansen.LeastSquaresRegression.clLooResid
#print axioms Hansen.LeastSquaresRegression.eq_4_57_4_58
#print axioms Hansen.LeastSquaresRegression.ex44X
#print axioms Hansen.LeastSquaresRegression.exercise_4_4
#print axioms Hansen.LeastSquaresRegression.exercise_4_5
#print axioms Hansen.LeastSquaresRegression.exercise_4_6
#print axioms Hansen.LeastSquaresRegression.exercise_4_7_ab
#print axioms Hansen.LeastSquaresRegression.exercise_4_7_cd
#print axioms Hansen.LeastSquaresRegression.exercise_4_7_e
#print axioms Hansen.LeastSquaresRegression.exercise_4_9
#print axioms Hansen.LeastSquaresRegression.exercise_4_10
#print axioms Hansen.LeastSquaresRegression.exercise_4_11
#print axioms Hansen.LeastSquaresRegression.exercise_4_14
#print axioms Hansen.LeastSquaresRegression.exercise_4_15_ac
#print axioms Hansen.LeastSquaresRegression.exercise_4_15_b
#print axioms Hansen.LeastSquaresRegression.exercise_4_16
#print axioms Hansen.LeastSquaresRegression.exercise_4_18
#print axioms Hansen.LeastSquaresRegression.exercise_4_19
#print axioms Hansen.LeastSquaresRegression.exercise_4_20
#print axioms Hansen.LeastSquaresRegression.ex_tss_le
#print axioms Hansen.LeastSquaresRegression.exercise_4_21
#print axioms Hansen.LeastSquaresRegression.exercise_4_23
#print axioms Hansen.LeastSquaresRegression.ex_triple_zero
#print axioms Hansen.LeastSquaresRegression.ex_third_moment
#print axioms Hansen.LeastSquaresRegression.exercise_4_2
#print axioms Hansen.LeastSquaresRegression.exercise_4_13
#print axioms Hansen.LeastSquaresRegression.exercise_4_1
#print axioms Hansen.LeastSquaresRegression.exercise_4_17
#print axioms Hansen.LeastSquaresRegression.ex422Law
#print axioms Hansen.LeastSquaresRegression.ex422_integral
#print axioms Hansen.LeastSquaresRegression.exercise_4_22
#print axioms Hansen.LeastSquaresRegression.eq_4_4
#print axioms Hansen.LeastSquaresRegression.eq_4_8
