import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Variance
import HANLeastSquaresAlgebra.Leverage
import HANLeastSquaresRegression.CovarianceEstimation
import EMFAsymptotics.LindebergVector
import EMFAsymptotics.MaxBound
import EMFAsymptotics.CLT
import HANAsymptoticLeastSquares.VarianceEstimation
import EMFInequalities.RademacherVariables
import EMFSamplingDistributions.NormalCdf
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import EMFAsymptotics.DeltaMethod
import EMFAsymptotics.StochasticOrder
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import HANAsymptoticLeastSquares.Inference
import EMFAsymptotics.CDF
import EMFAsymptotics.Slutsky
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The bootstrap draw and bootstrap convergence (Hansen §§10.9–10.12, pp. 268–274)

Hansen's bootstrap probability `P*` and expectation `E*` are conditional on the sample. We
represent the bootstrap draw concretely, independently of the sample, on one product space:

* `BootSpace` has one coordinate for every pair `(n, k)`, `k ∈ Fin (n + 1)`, and
  `bootMeasure` makes all coordinates independent and uniform; the index of the `k`-th draw of
  the bootstrap sample of size `n + 1` is `bootIdx n k b = b ⟨n, k⟩`. (Sample sizes are written
  `n + 1`, so that the uniform law on `{1, …, n + 1}` is a probability measure for every `n`.)
* A sample is a random element of a space `Ω` with law `P`; the joint law of sample and bootstrap
  draw is `P ⊗ bootMeasure`, under which the draw is independent of the sample. A bootstrap
  statistic is a function `Z n ω b` of both. Its conditional law given the sample `ω` is the law
  of `b ↦ Z n ω b` under `bootMeasure`, so `P*[Z* ∈ A] = bootMeasure {b | Z n ω b ∈ A}` and
  `E* f(Z*) = ∫ f (Z n ω b) ∂bootMeasure` are explicit functions of the sample
  (`boot_prod_apply` records the conditioning identity).

Proved here:

* the bootstrap observations of one bootstrap sample are i.i.d. uniform draws from the sample
  (`boot_map_bootIdx`, `boot_iIndepFun`), so `E* f(Y*ₖ) = n⁻¹ Σ f(Yᵢ)`
  (`boot_integral_comp`) and `E* f(Y*ₖ)g(Y*ₗ) = E* f(Y*ₖ) E* g(Y*ₗ)` for `k ≠ l`
  (`boot_integral_mul`);
* **Definition 10.1** (`BootTendstoInProb`) and **Definition 10.2**: Hansen's distribution-function
  form for real statistics (`BootTendstoInDistrCdf`) and the form used for vectors,
  convergence in probability of `E* f(Z*ₙ)` for every bounded continuous `f`
  (`BootTendstoInDistr`);
* the *subsequence principle* (`boot_tendstoInDistr_of_control`, `boot_tendstoInProb_of_control`):
  if a sample statistic `cₙ` converges in probability and, along every subsequence on which
  `cₙ(ω)` converges, the conditional laws of `Z*` converge, then `Z*` converges in bootstrap
  distribution (probability);
* **Theorem 10.1** (`theorem_10_1`).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### The bootstrap draw -/

/-- The uniform law on `Fin (n + 1)`: Hansen's `P*[Y* = Yᵢ] = 1/n` (p. 269). -/
noncomputable abbrev unifFin (n : ℕ) : Measure (Fin (n + 1)) :=
  (PMF.uniformOfFintype (Fin (n + 1))).toMeasure

/-- The index set of all bootstrap draws: draw `k` of the bootstrap sample of size `n + 1`. -/
abbrev BootIndex := Σ n : ℕ, Fin (n + 1)

/-- The bootstrap space: one index in `Fin (n + 1)` for every draw `(n, k)`. -/
abbrev BootSpace := (p : BootIndex) → Fin (p.1 + 1)

/-- The bootstrap probability: all draws independent and uniform. -/
noncomputable abbrev bootMeasure : Measure BootSpace :=
  Measure.infinitePi fun p : BootIndex => unifFin p.1

/-- The index of the `k`-th bootstrap observation in a bootstrap sample of size `n + 1`: the
`k`-th bootstrap observation is `Y*ₖ = Y_{bootIdx n k b}` (Hansen, §10.6, p. 264). -/
def bootIdx (n : ℕ) (k : Fin (n + 1)) (b : BootSpace) : Fin (n + 1) := b ⟨n, k⟩

/-- The sample mean `n⁻¹ Σ Yᵢ` of a sample of size `n + 1`. -/
noncomputable def smean {E : Type*} [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (y : Fin (n + 1) → E) : E :=
  ((n : ℝ) + 1)⁻¹ • ∑ i, y i

/-- Hansen, §10.11, p. 270: the bootstrap sample mean `Ȳ* = n⁻¹ Σ Y*ₖ`. -/
noncomputable def bmean {E : Type*} [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (y : Fin (n + 1) → E) (b : BootSpace) : E :=
  ((n : ℝ) + 1)⁻¹ • ∑ k, y (bootIdx n k b)

/-- The bootstrap index is a measurable function of the draw. -/
theorem boot_measurable_bootIdx (n : ℕ) (k : Fin (n + 1)) : Measurable (bootIdx n k) :=
  measurable_pi_apply _

/-- Hansen, §10.10, p. 269: each bootstrap index is uniform on the sample. -/
theorem boot_map_bootIdx (n : ℕ) (k : Fin (n + 1)) :
    bootMeasure.map (bootIdx n k) = unifFin n :=
  (measurePreserving_eval_infinitePi (fun p : BootIndex => unifFin p.1) ⟨n, k⟩).map_eq

/-- Hansen, §10.6, p. 264: the draws of one bootstrap sample are independent ("i.i.d. sampling
with replacement"). -/
theorem boot_iIndepFun (n : ℕ) :
    iIndepFun (fun k : Fin (n + 1) => bootIdx n k) bootMeasure := by
  have h := iIndepFun_infinitePi (P := fun p : BootIndex => unifFin p.1)
    (X := fun p (x : Fin (p.1 + 1)) => x) fun _ => measurable_id
  exact h.precomp (g := fun k : Fin (n + 1) => (⟨n, k⟩ : BootIndex))
    fun a b hab => eq_of_heq (Sigma.mk.inj hab).2

/-- `(n + 1 : ℝ≥0∞).toReal = n + 1`. -/
theorem boot_toReal_succ (n : ℕ) : ((n : ℝ≥0∞) + 1).toReal = (n : ℝ) + 1 := by
  rw [ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top]
  simp

/-- `E f(U) = n⁻¹ Σ f(i)` for `U` uniform on `Fin (n + 1)`. -/
theorem boot_integral_unifFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ)
    (f : Fin (n + 1) → E) : ∫ x, f x ∂unifFin n = ((n : ℝ) + 1)⁻¹ • ∑ i, f i := by
  rw [integral_fintype (μ := unifFin n) (f := f) Integrable.of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp [Measure.real, PMF.uniformOfFintype_apply, boot_toReal_succ]

/-- Hansen, (10.10), p. 269: `E* f(Y*ₖ) = n⁻¹ Σᵢ f(Yᵢ)` for any function `f` of the
observation index. -/
theorem boot_integral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ)
    (k : Fin (n + 1)) (f : Fin (n + 1) → E) :
    ∫ b, f (bootIdx n k b) ∂bootMeasure = ((n : ℝ) + 1)⁻¹ • ∑ i, f i := by
  rw [← integral_map (boot_measurable_bootIdx n k).aemeasurable
    (StronglyMeasurable.of_discrete (f := f)).aestronglyMeasurable, boot_map_bootIdx,
    boot_integral_unifFin]

/-- Any function of one bootstrap index is measurable. -/
theorem boot_measurable_comp {E : Type*} [MeasurableSpace E] (n : ℕ) (k : Fin (n + 1))
    (f : Fin (n + 1) → E) : Measurable fun b => f (bootIdx n k b) :=
  (Measurable.of_discrete (f := f)).comp (boot_measurable_bootIdx n k)

/-- Hansen, (10.13), p. 270 (the independence step): for two different draws,
`E* f(Y*ₖ)g(Y*ₗ) = E* f(Y*ₖ) E* g(Y*ₗ)`. -/
theorem boot_integral_mul (n : ℕ) {k l : Fin (n + 1)} (hkl : k ≠ l) (f g : Fin (n + 1) → ℝ) :
    ∫ b, f (bootIdx n k b) * g (bootIdx n l b) ∂bootMeasure =
      (((n : ℝ) + 1)⁻¹ * ∑ i, f i) * (((n : ℝ) + 1)⁻¹ * ∑ i, g i) := by
  have hind := ((boot_iIndepFun n).indepFun hkl).comp (φ := f) (ψ := g)
    Measurable.of_discrete Measurable.of_discrete
  have h := hind.integral_mul_eq_mul_integral
    (boot_measurable_comp n k f).aestronglyMeasurable
    (boot_measurable_comp n l g).aestronglyMeasurable
  simp only [Pi.mul_apply, Function.comp_apply] at h
  rw [h, boot_integral_comp, boot_integral_comp, smul_eq_mul, smul_eq_mul]

/-- The bootstrap probability that a given draw falls in a set of observations:
`P*[Y*ₖ ∈ {Yᵢ : i ∈ s}] = |s|/n`. -/
theorem boot_real_draw_mem (n : ℕ) (k : Fin (n + 1)) (s : Finset (Fin (n + 1))) :
    bootMeasure.real {b | bootIdx n k b ∈ s} = (s.card : ℝ) / ((n : ℝ) + 1) := by
  have hm : MeasurableSet {b : BootSpace | bootIdx n k b ∈ s} :=
    boot_measurable_bootIdx n k (Set.toFinite _).measurableSet
  have h := congrArg (fun μ : Measure (Fin (n + 1)) => μ.real (s : Set (Fin (n + 1))))
    (boot_map_bootIdx n k)
  rw [map_measureReal_apply (boot_measurable_bootIdx n k) (Set.toFinite _).measurableSet] at h
  change bootMeasure.real (bootIdx n k ⁻¹' (s : Set (Fin (n + 1)))) = _
  rw [h, Measure.real,
    PMF.toMeasure_uniformOfFintype_apply _ (Set.toFinite _).measurableSet]
  simp only [ENNReal.toReal_div, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
    ENNReal.toReal_natCast, boot_toReal_succ]
  congr 2
  convert Fintype.card_coe s

/-- A statistic of the sample and of one bootstrap sample is jointly measurable in
`(sample, draw)`. -/
theorem boot_measurable_uncurry {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G] (n : ℕ)
    {F : Ω → (Fin (n + 1) → Fin (n + 1)) → G} (hF : ∀ J, Measurable fun ω => F ω J) :
    Measurable fun p : Ω × BootSpace => F p.1 fun k => bootIdx n k p.2 := by
  have h1 : Measurable fun q : Ω × (Fin (n + 1) → Fin (n + 1)) => F q.1 q.2 :=
    measurable_from_prod_countable_left hF
  refine h1.comp (measurable_fst.prodMk ?_)
  exact measurable_pi_iff.mpr fun k => (boot_measurable_bootIdx n k).comp measurable_snd

/-- Hansen, §10.10, p. 269 (the meaning of `P*`): under the joint law `P ⊗ P*` of the sample
and the draw, `P[sample ∈ B, Z* ∈ A] = ∫_B P*[Z* ∈ A] dP`; the bootstrap probability is the
conditional probability given the sample. -/
theorem boot_prod_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    {S : Set (Ω × BootSpace)} (hS : MeasurableSet S) :
    (P.prod bootMeasure) S = ∫⁻ ω, bootMeasure (Prod.mk ω ⁻¹' S) ∂P :=
  Measure.prod_apply hS

/-! ### Convergence in bootstrap probability and distribution -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Definition 10.1** (Hansen, p. 271): `Z*ₙ →p* Z` if `P*[‖Z*ₙ − Z‖ > ε] →p 0` for every
`ε > 0`. The bootstrap statistic `Z n ω b` depends on the sample `ω` and the draw `b`; the limit
`Z₀` may depend on the sample. -/
def BootTendstoInProb {F : Type*} [PseudoMetricSpace F] (P : Measure Ω)
    (Z : ℕ → Ω → BootSpace → F) (Z₀ : Ω → F) : Prop :=
  ∀ ε > 0, TendstoInMeasure P (fun n ω => bootMeasure.real {b | ε < dist (Z n ω b) (Z₀ ω)})
    atTop (fun _ => 0)

/-- **Definition 10.2** (Hansen, p. 272), as printed for a real statistic: `Z*ₙ →d* Z` if
`G*ₙ(x) = P*[Z*ₙ ≤ x] →p G(x) = P[Z ≤ x]` at every continuity point `x` of `G` (that is,
every `x` with `P[Z = x] = 0`). -/
def BootTendstoInDistrCdf (P : Measure Ω) (Z : ℕ → Ω → BootSpace → ℝ) (ν : Measure ℝ) :
    Prop :=
  ∀ x : ℝ, ν {x} = 0 → TendstoInMeasure P (fun n ω => bootMeasure.real {b | Z n ω b ≤ x})
    atTop (fun _ => ν.real (Set.Iic x))

/-- **Definition 10.2** (Hansen, p. 272), the form used for vectors ("convergence in
distribution, in probability"): `E* f(Z*ₙ) →p E f(Z)` for every bounded continuous `f`, the
standard multivariate form of Hansen's distribution-function definition. -/
def BootTendstoInDistr {F : Type*} [TopologicalSpace F] [MeasurableSpace F] (P : Measure Ω)
    (Z : ℕ → Ω → BootSpace → F) (ν : Measure F) : Prop :=
  ∀ f : BoundedContinuousFunction F ℝ, TendstoInMeasure P
    (fun n ω => ∫ b, f (Z n ω b) ∂bootMeasure) atTop (fun _ => ∫ x, f x ∂ν)

/-- A conditional bootstrap expectation `ω ↦ E* f(Z*)` is measurable in the sample. -/
theorem boot_stronglyMeasurable_integral {F : Type*} [TopologicalSpace F] [MeasurableSpace F]
    [OpensMeasurableSpace F] {Z : Ω → BootSpace → F} (hZ : Measurable (Function.uncurry Z))
    (f : BoundedContinuousFunction F ℝ) :
    StronglyMeasurable fun ω => ∫ b, f (Z ω b) ∂bootMeasure := by
  have h : StronglyMeasurable fun p : Ω × BootSpace => f (Z p.1 p.2) :=
    (f.continuous.measurable.comp hZ).stronglyMeasurable
  exact h.integral_prod_right'

/-- A conditional bootstrap probability `ω ↦ P*[(ω, b) ∈ S]` is measurable in the sample. -/
theorem boot_measurable_real {S : Set (Ω × BootSpace)} (hS : MeasurableSet S) :
    Measurable fun ω => bootMeasure.real (Prod.mk ω ⁻¹' S) :=
  (measurable_measure_prodMk_left hS).ennreal_toReal

/-- **The subsequence principle for bootstrap distributions.** Let `cₙ` be a sample statistic
(with values in any metric space) with `cₙ →p c₀`. If, for almost every sample `ω` and every
subsequence along which `cₙ(ω) → c₀`, the conditional laws of `Z*` converge weakly to `ν`, then
`Z*ₙ →d* ν`. -/
theorem boot_tendstoInDistr_of_control {F C : Type*} [TopologicalSpace F] [MeasurableSpace F]
    [OpensMeasurableSpace F] [PseudoMetricSpace C] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → BootSpace → F} (hZ : ∀ n, Measurable (Function.uncurry (Z n)))
    {ν : Measure F} [IsProbabilityMeasure ν] {c : ℕ → Ω → C} {c₀ : C}
    (hc : TendstoInMeasure P c atTop fun _ => c₀)
    (hcore : ∀ᵐ ω ∂P, ∀ s : ℕ → ℕ, StrictMono s → Tendsto (fun m => c (s m) ω) atTop (𝓝 c₀) →
      TendstoInDistribution (fun m b => Z (s m) ω b) atTop id (fun _ => bootMeasure) ν) :
    BootTendstoInDistr P Z ν := by
  intro f
  rw [exists_seq_tendstoInMeasure_atTop_iff fun n =>
    (boot_stronglyMeasurable_integral (hZ n) f).aestronglyMeasurable]
  intro ns hns
  obtain ⟨ns', hns', hae⟩ := (hc.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  filter_upwards [hae, hcore] with ω hω hcω
  have hd := hcω (ns ∘ ns') (hns.comp hns') hω
  have hm : ∀ m, AEMeasurable (fun b => Z ((ns ∘ ns') m) ω b) bootMeasure := fun m =>
    ((hZ _).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hm
    aemeasurable_id).1 hd f
  simpa only [id, Function.comp_apply] using h

/-- **The subsequence principle for bootstrap probability**: as
`boot_tendstoInDistr_of_control`, for `Z*ₙ →p* Z₀`. -/
theorem boot_tendstoInProb_of_control {F C : Type*} [PseudoMetricSpace F] [MeasurableSpace F]
    [OpensMeasurableSpace F] [SecondCountableTopology F] [PseudoMetricSpace C]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → BootSpace → F} {Z₀ : Ω → F}
    (hZ : ∀ n, Measurable (Function.uncurry (Z n))) (hZ₀ : Measurable Z₀)
    {c : ℕ → Ω → C} {c₀ : C} (hc : TendstoInMeasure P c atTop fun _ => c₀)
    (hcore : ∀ᵐ ω ∂P, ∀ s : ℕ → ℕ, StrictMono s → Tendsto (fun m => c (s m) ω) atTop (𝓝 c₀) →
      ∀ ε > 0, Tendsto (fun m => bootMeasure.real {b | ε < dist (Z (s m) ω b) (Z₀ ω)}) atTop
        (𝓝 0)) :
    BootTendstoInProb P Z Z₀ := by
  intro ε hε
  have hmeas : ∀ n, Measurable fun ω => bootMeasure.real {b | ε < dist (Z n ω b) (Z₀ ω)} :=
    fun n => boot_measurable_real (S := {p : Ω × BootSpace | ε < dist (Z n p.1 p.2) (Z₀ p.1)})
      (measurableSet_lt measurable_const ((hZ n).dist (hZ₀.comp measurable_fst)))
  rw [exists_seq_tendstoInMeasure_atTop_iff fun n => (hmeas n).aestronglyMeasurable]
  intro ns hns
  obtain ⟨ns', hns', hae⟩ := (hc.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  filter_upwards [hae, hcore] with ω hω hcω
  exact hcω (ns ∘ ns') (hns.comp hns') hω ε hε

/-- **Theorem 10.1** (Hansen, p. 271): if `Zₙ →p Z` then `Zₙ →p* Z` (a statistic of the sample
alone, viewed as a bootstrap statistic). -/
theorem theorem_10_1 {F : Type*} [PseudoMetricSpace F] {P : Measure Ω} {Zn : ℕ → Ω → F}
    {Z : Ω → F} (h : TendstoInMeasure P Zn atTop Z) :
    BootTendstoInProb P (fun n ω _ => Zn n ω) Z := by
  intro ε hε
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun n => bot_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs] at hω ⊢
  by_contra hlt
  replace hlt := not_le.mp hlt
  have h0 : {b : BootSpace | ε < dist (Zn n ω) (Z ω)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun b hb => (lt_irrefl _ (hb.trans hlt))
  rw [h0, measureReal_empty, abs_zero] at hω
  exact (lt_irrefl _ (hδ.trans_le hω))

end Hansen.Resampling

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exact moments of the bootstrap (Hansen §§10.6, 10.10–10.11, 10.25, 10.27, pp. 263–271, 291–293)

The bootstrap distribution is computed exactly, for a fixed sample of size `n + 1`
(Hansen's `n`); `E*` is the integral over `bootMeasure`.

* (10.6): `P*[observation i is in the bootstrap sample] = 1 − (1 − 1/n)ⁿ` (`eq_10_6`), its limit
  `1 − e⁻¹ ≈ 0.632` (`mom_eq_10_6_tendsto`, `mom_one_sub_exp_neg_one_bounds`) and the value `0.641`
  at `n = 20` (`mom_eq_10_6_n20`).
* (10.10)–(10.11): `E*Y* = Ȳ` (`eq_10_10`), `var*Y* = Σ̂` (`eq_10_11`), and every raw and central
  moment and cumulant of `Y*` is the corresponding sample quantity (`mom_raw_moment`,
  `mom_central_moment`, `mom_cumulant`).
* (10.12)–(10.13): `E*Ȳ* = Ȳ` (`eq_10_12`) and `var*Ȳ* = n⁻¹Σ̂` (`eq_10_13`, `eq_10_13_matrix`).
* (10.14): the third to sixth moments of `Z*ₙ = √n(Ȳ* − Ȳ)` in terms of the sample cumulants
  (`eq_10_14`), from the exact moments of sums of i.i.d. mean-zero draws
  (`mom_sum_pow_moments`).
* §10.27: the probability that a bootstrap sample repeats one observation `n` times is
  `n^{−(n−1)}` (`mom_prob_all_same`), and a dummy with 3 treated of 20 observations is never
  drawn treated with probability `(17/20)²⁰ ≈ 4%` (`mom_dummy_example`).
* §10.25: a simulated bootstrap p-value has variance `p(1 − p)/B ≤ 1/(4B)` (`mom_pstar_var`),
  `≤ 0.005²` for `B = 10,000` (`mom_pstar_se_10000`).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology Finset

/-! ### The bootstrap sample as a function of the draw -/

/-- The indices of the bootstrap sample of size `n + 1`. -/
abbrev bootRow (n : ℕ) (b : BootSpace) : Fin (n + 1) → Fin (n + 1) := fun k => bootIdx n k b

/-- The bootstrap sample is a measurable function of the draw. -/
theorem boot_measurable_bootRow (n : ℕ) : Measurable (bootRow n) :=
  measurable_pi_iff.mpr fun k => boot_measurable_bootIdx n k

/-- Every real function of one bootstrap sample is integrable (it takes finitely many values). -/
theorem boot_integrable_row (n : ℕ) (F : (Fin (n + 1) → Fin (n + 1)) → ℝ) :
    Integrable (fun b => F (bootRow n b)) bootMeasure :=
  Integrable.of_bound
    ((measurable_of_countable F).comp (boot_measurable_bootRow n)).aestronglyMeasurable
    (∑ J, ‖F J‖) (ae_of_all _ fun _ =>
      Finset.single_le_sum (f := fun J => ‖F J‖) (fun _ _ => norm_nonneg _) (mem_univ _))

/-! ### Sample moments -/

/-- The `r`-th raw sample moment `μ̂'ᵣ = n⁻¹ Σ Yᵢʳ`. -/
noncomputable def rmom (n : ℕ) (y : Fin (n + 1) → ℝ) (r : ℕ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ∑ i, y i ^ r

/-- The `r`-th central sample moment `μ̂ᵣ = n⁻¹ Σ (Yᵢ − Ȳ)ʳ`. -/
noncomputable def cmom (n : ℕ) (y : Fin (n + 1) → ℝ) (r : ℕ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ∑ i, (y i - smean n y) ^ r

/-- The cumulants `κ₂, …, κ₆` of a law in terms of its central moments `m₂, …, m₆`:
`κ₂ = m₂`, `κ₃ = m₃`, `κ₄ = m₄ − 3m₂²`, `κ₅ = m₅ − 10m₃m₂`,
`κ₆ = m₆ − 15m₄m₂ − 10m₃² + 30m₂³`. Applied to the sample central moments these are the sample
cumulants `κ̂ᵣ`. -/
noncomputable def cumulantOf (m : ℕ → ℝ) : ℕ → ℝ
  | 2 => m 2
  | 3 => m 3
  | 4 => m 4 - 3 * m 2 ^ 2
  | 5 => m 5 - 10 * m 3 * m 2
  | 6 => m 6 - 15 * m 4 * m 2 - 10 * m 3 ^ 2 + 30 * m 2 ^ 3
  | _ => 0

/-- The real sample mean is `n⁻¹ Σ Yᵢ`. -/
theorem mom_smean_real (n : ℕ) (y : Fin (n + 1) → ℝ) :
    smean n y = ((n : ℝ) + 1)⁻¹ * ∑ i, y i := rfl

/-- Deviations from the sample mean sum to zero. -/
theorem mom_sum_sub_smean (n : ℕ) (y : Fin (n + 1) → ℝ) : ∑ i, (y i - smean n y) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, mom_smean_real,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **(10.10)** (Hansen, p. 269): `E*Y* = Σ Yᵢ P*[Y* = Yᵢ] = Ȳ`. -/
theorem eq_10_10 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (k : Fin (n + 1)) (y : Fin (n + 1) → E) :
    ∫ b, y (bootIdx n k b) ∂bootMeasure = smean n y :=
  boot_integral_comp n k y

/-- Hansen, p. 270: the `r`-th moment of `Y*` is the `r`-th sample moment,
`E*Y*ʳ = n⁻¹ Σ Yᵢʳ = μ̂'ᵣ`. -/
theorem mom_raw_moment (n : ℕ) (k : Fin (n + 1)) (y : Fin (n + 1) → ℝ) (r : ℕ) :
    ∫ b, y (bootIdx n k b) ^ r ∂bootMeasure = rmom n y r := by
  rw [boot_integral_comp n k (fun i => y i ^ r), smul_eq_mul, rmom]

/-- Hansen, p. 270: the `r`-th central moment of `Y*` is the `r`-th central sample moment,
`E*(Y* − Ȳ)ʳ = μ̂ᵣ`. -/
theorem mom_central_moment (n : ℕ) (k : Fin (n + 1)) (y : Fin (n + 1) → ℝ) (r : ℕ) :
    ∫ b, (y (bootIdx n k b) - ∫ b', y (bootIdx n k b') ∂bootMeasure) ^ r ∂bootMeasure =
      cmom n y r := by
  rw [eq_10_10, boot_integral_comp n k (fun i => (y i - smean n y) ^ r), smul_eq_mul, cmom]

/-- Hansen, p. 270: the cumulants of `Y*` are the sample cumulants, `κ*ᵣ = κ̂ᵣ`
(`r = 2, …, 6`). -/
theorem mom_cumulant (n : ℕ) (k : Fin (n + 1)) (y : Fin (n + 1) → ℝ) (r : ℕ) :
    cumulantOf (fun j => ∫ b, (y (bootIdx n k b) - ∫ b', y (bootIdx n k b') ∂bootMeasure) ^ j
      ∂bootMeasure) r = cumulantOf (cmom n y) r := by
  simp only [mom_central_moment]

/-- **(10.11)** (Hansen, p. 270): `var*Y* = E*(Y* − Ȳ)(Y* − Ȳ)' = Σ̂`, entry by entry, with
`Σ̂ = n⁻¹ Σ (Yᵢ − Ȳ)(Yᵢ − Ȳ)'`; equivalently `n⁻¹ Σ YᵢYᵢ' − ȲȲ'`. -/
theorem eq_10_11 {κ : Type*} (n : ℕ) (k : Fin (n + 1)) (y : Fin (n + 1) → κ → ℝ) (a c : κ) :
    ∫ b, (y (bootIdx n k b) a - smean n (fun i => y i a)) *
        (y (bootIdx n k b) c - smean n (fun i => y i c)) ∂bootMeasure =
      ((n : ℝ) + 1)⁻¹ * ∑ i, (y i a - smean n (fun i => y i a)) *
        (y i c - smean n (fun i => y i c)) ∧
    ((n : ℝ) + 1)⁻¹ * ∑ i, (y i a - smean n (fun i => y i a)) *
        (y i c - smean n (fun i => y i c)) =
      ((n : ℝ) + 1)⁻¹ * ∑ i, y i a * y i c -
        smean n (fun i => y i a) * smean n (fun i => y i c) := by
  refine ⟨?_, ?_⟩
  · rw [boot_integral_comp n k (fun i => (y i a - smean n (fun i => y i a)) *
      (y i c - smean n (fun i => y i c))), smul_eq_mul]
  · simp only [mom_smean_real, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring

/-- **(10.12)** (Hansen, p. 270): `E*Ȳ* = n⁻¹ Σ E*Y*ᵢ = Ȳ`. -/
theorem eq_10_12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (y : Fin (n + 1) → E) : ∫ b, bmean n y b ∂bootMeasure = smean n y := by
  have hint : ∀ k, Integrable (fun b => y (bootIdx n k b)) bootMeasure := fun k =>
    Integrable.of_bound ((StronglyMeasurable.of_discrete (f := y)).comp_measurable
      (boot_measurable_bootIdx n k)).aestronglyMeasurable (∑ i, ‖y i‖)
      (ae_of_all _ fun _ => Finset.single_le_sum (f := fun i => ‖y i‖)
        (fun _ _ => norm_nonneg _) (mem_univ _))
  simp only [bmean]
  rw [integral_smul, integral_finsetSum _ fun k _ => hint k]
  simp only [eq_10_10, Finset.sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ (by positivity), one_smul]

/-- **(10.13)** (Hansen, p. 270), the scalar form for two coordinates:
`E*[(f̄* − f̄)(ḡ* − ḡ)] = n⁻¹ · n⁻¹ Σ (fᵢ − f̄)(gᵢ − ḡ)`. -/
theorem eq_10_13 (n : ℕ) (f g : Fin (n + 1) → ℝ) :
    ∫ b, (bmean n f b - smean n f) * (bmean n g b - smean n g) ∂bootMeasure =
      ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i, (f i - smean n f) * (g i - smean n g)) := by
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN0 : N ≠ 0 := by positivity
  set u : Fin (n + 1) → ℝ := fun i => f i - smean n f
  set v : Fin (n + 1) → ℝ := fun i => g i - smean n g
  have hf : ∀ b, bmean n f b - smean n f = N⁻¹ * ∑ k, u (bootIdx n k b) := fun b => by
    simp only [bmean, smul_eq_mul, u, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sub, ← hN]
    push_cast
    field_simp
    rw [hN]
    ring
  have hg : ∀ b, bmean n g b - smean n g = N⁻¹ * ∑ k, v (bootIdx n k b) := fun b => by
    simp only [bmean, smul_eq_mul, v, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sub, ← hN]
    push_cast
    field_simp
    rw [hN]
    ring
  have hu0 : ∑ i, u i = 0 := mom_sum_sub_smean n f
  have hterm : ∀ k l : Fin (n + 1), ∫ b, u (bootIdx n k b) * v (bootIdx n l b) ∂bootMeasure =
      if k = l then N⁻¹ * ∑ i, u i * v i else 0 := fun k l => by
    split_ifs with hkl
    · subst hkl
      rw [boot_integral_comp n k (fun i => u i * v i), smul_eq_mul]
    · rw [boot_integral_mul n hkl, hu0, mul_zero, zero_mul]
  have hprod : ∀ b, (bmean n f b - smean n f) * (bmean n g b - smean n g) =
      N⁻¹ * N⁻¹ * ∑ k, ∑ l, u (bootIdx n k b) * v (bootIdx n l b) := fun b => by
    rw [hf, hg, mul_mul_mul_comm, Finset.sum_mul_sum]
  have hint : ∀ k l, Integrable (fun b => u (bootIdx n k b) * v (bootIdx n l b)) bootMeasure :=
    fun k l => boot_integrable_row n (fun J => u (J k) * v (J l))
  have hI : ∫ b, ∑ k, ∑ l, u (bootIdx n k b) * v (bootIdx n l b) ∂bootMeasure =
      ∑ k, ∑ l, ∫ b, u (bootIdx n k b) * v (bootIdx n l b) ∂bootMeasure := by
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
    exact Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => hint k l
  simp_rw [hprod]
  rw [integral_const_mul, hI]
  simp_rw [hterm, Finset.sum_ite_eq, mem_univ, ite_true, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  simp only [hN, u, v]

/-- **(10.13)** (Hansen, p. 270): `var*Ȳ* = n⁻¹Σ̂`, entry by entry, for vector data. -/
theorem eq_10_13_matrix {κ : Type*} (n : ℕ) (y : Fin (n + 1) → κ → ℝ) (a c : κ) :
    ∫ b, (bmean n (fun i => y i a) b - smean n (fun i => y i a)) *
        (bmean n (fun i => y i c) b - smean n (fun i => y i c)) ∂bootMeasure =
      ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i, (y i a - smean n (fun i => y i a)) *
        (y i c - smean n (fun i => y i c))) :=
  eq_10_13 n _ _

/-! ### Moments of sums of bootstrap draws -/

/-- The exact moments `E*(Σ_{k∈s} uₖ*)ʳ`, `r ≤ 6`, of a sum of `c = |s|` bootstrap draws of a
centred sample `u` (`Σ uᵢ = 0`), in terms of the sample moments `mⱼ = n⁻¹ Σ uᵢʲ`:
`c m₂`, `c m₃`, `c m₄ + 3c(c−1)m₂²`, `c m₅ + 10c(c−1)m₃m₂`,
`c m₆ + 15c(c−1)m₄m₂ + 10c(c−1)m₃² + 15c(c−1)(c−2)m₂³`. -/
theorem mom_sum_pow_moments (n : ℕ) (u : Fin (n + 1) → ℝ) (hu : ∑ i, u i = 0)
    (s : Finset (Fin (n + 1))) :
    let m : ℕ → ℝ := fun j => ((n : ℝ) + 1)⁻¹ * ∑ i, u i ^ j
    let c : ℝ := s.card
    let M : ℕ → ℝ := fun r => ∫ b, (∑ k ∈ s, u (bootIdx n k b)) ^ r ∂bootMeasure
    M 0 = 1 ∧ M 1 = 0 ∧ M 2 = c * m 2 ∧ M 3 = c * m 3 ∧
      M 4 = c * m 4 + 3 * c * (c - 1) * m 2 ^ 2 ∧
      M 5 = c * m 5 + 10 * c * (c - 1) * m 3 * m 2 ∧
      M 6 = c * m 6 + 15 * c * (c - 1) * m 4 * m 2 + 10 * c * (c - 1) * m 3 ^ 2 +
        15 * c * (c - 1) * (c - 2) * m 2 ^ 3 := by
  intro m c M
  have hm0 : m 0 = 1 := by
    simp only [m, pow_zero, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    push_cast
    field_simp
  have hm1 : m 1 = 0 := by simp only [m, pow_one, hu, mul_zero]
  -- the draws as a family of independent random variables
  set X : Fin (n + 1) → BootSpace → ℝ := fun k b => u (bootIdx n k b) with hX
  have hXm : ∀ k, Measurable (X k) := fun k => boot_measurable_comp n k u
  have hind : iIndepFun X bootMeasure :=
    (boot_iIndepFun n).comp (fun _ i => u i) fun _ => measurable_of_countable _
  induction s using Finset.induction_on with
  | empty =>
    simp only [M, c, Finset.sum_empty, card_empty, Nat.cast_zero, zero_mul, zero_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | insert a s has ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := ih
    -- the key product rule `E*[Sʲ uₐʳ] = E*[Sʲ] mᵣ`
    have hS : ∀ b, ∑ k ∈ s, u (bootIdx n k b) = (∑ k ∈ s, X k) b := fun b => by
      simp [hX, Finset.sum_apply]
    have hindS : IndepFun (∑ k ∈ s, X k) (X a) bootMeasure :=
      hind.indepFun_finsetSum_of_notMem hXm has
    have hprod : ∀ j r : ℕ, ∫ b, (∑ k ∈ s, u (bootIdx n k b)) ^ j * u (bootIdx n a b) ^ r
        ∂bootMeasure = (∫ b, (∑ k ∈ s, u (bootIdx n k b)) ^ j ∂bootMeasure) * m r := by
      intro j r
      have hj := hindS.comp (φ := fun x => x ^ j) (ψ := fun x => x ^ r)
        (measurable_id.pow_const j) (measurable_id.pow_const r)
      have hmS : Measurable (∑ k ∈ s, X k) := by
        rw [Finset.sum_fn]
        exact Finset.measurable_sum _ fun k _ => hXm k
      have h := hj.integral_mul_eq_mul_integral
        ((hmS.pow_const j).aestronglyMeasurable) (((hXm a).pow_const r).aestronglyMeasurable)
      simp only [Pi.mul_apply, Function.comp_apply] at h
      simp_rw [hS]
      rw [h]
      congr 1
      rw [boot_integral_comp n a (fun i => u i ^ r), smul_eq_mul]
    have hexp : ∀ r : ℕ, ∫ b, (∑ k ∈ insert a s, u (bootIdx n k b)) ^ r ∂bootMeasure =
        ∑ j ∈ Finset.range (r + 1), (∫ b, (∑ k ∈ s, u (bootIdx n k b)) ^ j ∂bootMeasure) *
          m (r - j) * (r.choose j : ℝ) := by
      intro r
      simp_rw [Finset.sum_insert has, add_comm (u _) _, add_pow]
      rw [integral_finsetSum _ fun j _ => (boot_integrable_row n
        (fun J => (∑ k ∈ s, u (J k)) ^ j * u (J a) ^ (r - j) * (r.choose j : ℝ)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_const, hprod]
    simp only [M, c] at h0 h1 h2 h3 h4 h5 h6 ⊢
    rw [card_insert_of_notMem has]
    push_cast
    simp only [hexp, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6,
      hm0, hm1, Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero]
    norm_num [Nat.choose]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **(10.14)** (Hansen, p. 271): the third to sixth bootstrap moments of the normalised bootstrap
mean `Z*ₙ = √n(Ȳ* − Ȳ)` are exact functions of the sample cumulants `κ̂ᵣ`:
`E*Z*³ = κ̂₃/n^{1/2}`, `E*Z*⁴ = κ̂₄/n + 3κ̂₂²`, `E*Z*⁵ = κ̂₅/n^{3/2} + 10κ̂₃κ̂₂/n^{1/2}`,
`E*Z*⁶ = κ̂₆/n² + (15κ̂₄κ̂₂ + 10κ̂₃²)/n + 15κ̂₂³` (the printed `κ₂` in the last line is `κ̂₂`). -/
theorem eq_10_14 (n : ℕ) (y : Fin (n + 1) → ℝ) :
    let N : ℝ := (n : ℝ) + 1
    let Z : BootSpace → ℝ := fun b => Real.sqrt N * (bmean n y b - smean n y)
    let κ : ℕ → ℝ := cumulantOf (cmom n y)
    ∫ b, Z b ^ 3 ∂bootMeasure = κ 3 / Real.sqrt N ∧
      ∫ b, Z b ^ 4 ∂bootMeasure = κ 4 / N + 3 * κ 2 ^ 2 ∧
      ∫ b, Z b ^ 5 ∂bootMeasure = κ 5 / (N * Real.sqrt N) + 10 * κ 3 * κ 2 / Real.sqrt N ∧
      ∫ b, Z b ^ 6 ∂bootMeasure = κ 6 / N ^ 2 + (15 * κ 4 * κ 2 + 10 * κ 3 ^ 2) / N +
        15 * κ 2 ^ 3 := by
  intro N Z κ
  set u : Fin (n + 1) → ℝ := fun i => y i - smean n y with hu
  have hu0 : ∑ i, u i = 0 := mom_sum_sub_smean n y
  obtain ⟨-, -, -, h3, h4, h5, h6⟩ := mom_sum_pow_moments n u hu0 Finset.univ
  set s : ℝ := Real.sqrt N with hs
  have hN : 0 < N := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.mpr hN
  have hss : s ^ 2 = N := Real.sq_sqrt hN.le
  have hZ : ∀ b, Z b = s⁻¹ * ∑ k, u (bootIdx n k b) := fun b => by
    simp only [Z, bmean, smul_eq_mul, hu, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← hs]
    have : (((n + 1 : ℕ) : ℝ)) = N := by push_cast; rfl
    rw [this]
    field_simp
    rw [hss]
    simp only [N]
    ring
  have hpow : ∀ r : ℕ, ∫ b, Z b ^ r ∂bootMeasure =
      (s⁻¹) ^ r * ∫ b, (∑ k, u (bootIdx n k b)) ^ r ∂bootMeasure := fun r => by
    simp_rw [hZ, mul_pow]
    rw [integral_const_mul]
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).card : ℝ) = N := by
    simp [N]
  simp only [hcard] at h3 h4 h5 h6
  have hm : ∀ j, ((n : ℝ) + 1)⁻¹ * ∑ i, u i ^ j = cmom n y j := fun j => rfl
  simp only [hm] at h3 h4 h5 h6
  simp only [κ, cumulantOf]
  rw [hpow, hpow, hpow, hpow, h3, h4, h5, h6, ← hss]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-! ### Probabilities of bootstrap events -/

/-- Hansen, §10.27, p. 293: `P*[every draw lies in s] = (|s|/n)ⁿ`. -/
theorem mom_prob_all_in (n : ℕ) (s : Finset (Fin (n + 1))) :
    bootMeasure.real {b | ∀ k, bootIdx n k b ∈ s} = ((s.card : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) := by
  have h := (boot_iIndepFun n).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun _ => (s : Set (Fin (n + 1)))) fun _ _ => (Set.toFinite _).measurableSet
  have hset : {b | ∀ k, bootIdx n k b ∈ s} = ⋂ k ∈ Finset.univ, bootIdx n k ⁻¹' (s : Set _) := by
    ext b
    simp
  rw [measureReal_def, hset, h, ENNReal.toReal_prod]
  have hk : ∀ k : Fin (n + 1), (bootMeasure (bootIdx n k ⁻¹' (s : Set _))).toReal =
      (s.card : ℝ) / ((n : ℝ) + 1) := fun k => boot_real_draw_mem n k s
  rw [Finset.prod_congr rfl fun k _ => hk k, Finset.prod_const, card_univ, Fintype.card_fin]

/-- **(10.6)** (Hansen, p. 264): the probability that observation `i` appears in the bootstrap
sample is `1 − (1 − 1/n)ⁿ`. -/
theorem eq_10_6 (n : ℕ) (i : Fin (n + 1)) :
    bootMeasure.real {b | ∃ k, bootIdx n k b = i} = 1 - (1 - 1 / ((n : ℝ) + 1)) ^ (n + 1) := by
  have hc : {b | ∃ k, bootIdx n k b = i} = {b | ∀ k, bootIdx n k b ∈ univ.erase i}ᶜ := by
    ext b
    simp
  have hm : MeasurableSet {b : BootSpace | ∀ k, bootIdx n k b ∈ univ.erase i} := by
    have : {b : BootSpace | ∀ k, bootIdx n k b ∈ univ.erase i} =
        ⋂ k, bootIdx n k ⁻¹' ((univ.erase i : Finset _) : Set (Fin (n + 1))) := by
      ext b
      simp
    rw [this]
    exact MeasurableSet.iInter fun k => boot_measurable_bootIdx n k (Set.toFinite _).measurableSet
  rw [hc, measureReal_compl hm, mom_prob_all_in, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, probReal_univ, Nat.add_sub_cancel]
  congr 2
  field_simp
  ring

/-- Hansen, (10.6), p. 264: `1 − (1 − 1/n)ⁿ → 1 − e⁻¹` as `n → ∞`. -/
theorem mom_eq_10_6_tendsto :
    Tendsto (fun n : ℕ => 1 - (1 - 1 / ((n : ℝ) + 1)) ^ (n + 1)) atTop
      (𝓝 (1 - Real.exp (-1))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-1)).comp (tendsto_add_atTop_nat 1)
  refine (tendsto_const_nhds.sub h).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  congr 2
  ring

/-- Hansen, (10.6), p. 264: `1 − e⁻¹ ≃ 0.632` (`0.632 < 1 − e⁻¹ < 0.633`). -/
theorem mom_one_sub_exp_neg_one_bounds :
    0.632 < 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) < 0.633 := by
  rw [Real.exp_neg]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', inv_lt_comm₀ hpos (by norm_num)]
    exact lt_trans (by norm_num) h1
  · rw [sub_lt_comm, lt_inv_comm₀ (by norm_num) hpos]
    exact lt_trans h2 (by norm_num)

/-- Hansen, (10.6), p. 264: at `n = 20` the probability is `0.641` (to three decimals). -/
theorem mom_eq_10_6_n20 :
    0.641 < 1 - (1 - 1 / ((19 : ℕ) + 1 : ℝ)) ^ (19 + 1) ∧
      1 - (1 - 1 / ((19 : ℕ) + 1 : ℝ)) ^ (19 + 1) < 0.642 := by
  norm_num

/-- Hansen, §10.27, p. 293: the probability that the bootstrap sample consists of one
observation repeated `n` times is `n · n⁻ⁿ = n^{−(n−1)}`. -/
theorem mom_prob_all_same (n : ℕ) :
    bootMeasure.real {b | ∃ i, ∀ k, bootIdx n k b = i} = (((n : ℝ) + 1)⁻¹) ^ n := by
  have hset : {b | ∃ i, ∀ k, bootIdx n k b = i} =
      ⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), {b | ∀ k, bootIdx n k b ∈ ({i} : Finset _)} := by
    ext b
    simp
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      MeasurableSet {b : BootSpace | ∀ k, bootIdx n k b ∈ ({i} : Finset _)} := fun i _ => by
    have : {b : BootSpace | ∀ k, bootIdx n k b ∈ ({i} : Finset _)} =
        ⋂ k, bootIdx n k ⁻¹' (({i} : Finset _) : Set (Fin (n + 1))) := by
      ext b
      simp
    rw [this]
    exact MeasurableSet.iInter fun k => boot_measurable_bootIdx n k (Set.toFinite _).measurableSet
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1))))
      fun i => {b : BootSpace | ∀ k, bootIdx n k b ∈ ({i} : Finset _)} := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun b hbi hbj => hij ?_
    have h1 := hbi 0
    have h2 := hbj 0
    simp only [Finset.mem_singleton] at h1 h2
    rw [← h1, h2]
  rw [hset, measureReal_biUnion_finset hdisj hmeas]
  simp only [mom_prob_all_in, card_singleton, Nat.cast_one, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  simp only [one_div, inv_pow, pow_succ]
  field_simp

/-- Hansen, §10.27, p. 293: with `n = 20` observations of which three are treated, the
probability that a bootstrap sample contains no treated observation is `(17/20)²⁰`, about 4%
(`0.038 < (17/20)²⁰ < 0.039`). -/
theorem mom_dummy_example (s : Finset (Fin 20)) (hs : s.card = 17) :
    bootMeasure.real {b | ∀ k, bootIdx 19 k b ∈ s} = (17 / 20 : ℝ) ^ 20 ∧
      0.038 < (17 / 20 : ℝ) ^ 20 ∧ (17 / 20 : ℝ) ^ 20 < 0.039 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [mom_prob_all_in, hs]
  norm_num

/-- Hansen, §10.25, p. 292: the simulation estimator `p* = B⁻¹ Σ 1{T*(b) > T}` of a bootstrap
p-value, an average of `B` independent Bernoulli(`p`) draws, has variance `p(1 − p)/B ≤ 1/(4B)`. -/
theorem mom_pstar_var {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {B : ℕ} (hB : 0 < B) {X : Fin B → Ω' → ℝ} (hXm : ∀ j, Measurable (X j))
    (h01 : ∀ j ω, X j ω = 0 ∨ X j ω = 1) (hind : Pairwise fun i j => X i ⟂ᵢ[Q] X j)
    {p : ℝ} (hp : ∀ j, ∫ ω, X j ω ∂Q = p) :
    variance (fun ω => (B : ℝ)⁻¹ * ∑ j, X j ω) Q = p * (1 - p) / B ∧
      p * (1 - p) / B ≤ 1 / (4 * B) := by
  have hL : ∀ j, MemLp (X j) 2 Q := fun j =>
    MemLp.of_bound (hXm j).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rcases h01 j ω with h | h <;> simp [h])
  have hsq : ∀ j, (fun ω => X j ω ^ 2) = X j := fun j => funext fun ω => by
    rcases h01 j ω with h | h <;> simp [h]
  have hvar : ∀ j, variance (X j) Q = p * (1 - p) := fun j => by
    rw [variance_eq_sub (hL j)]
    have h2 : X j ^ 2 = X j := funext fun ω => by
      simp only [Pi.pow_apply]
      exact congrFun (hsq j) ω
    rw [h2, hp j]
    ring
  have hsum : variance (∑ j, X j) Q = B * (p * (1 - p)) := by
    rw [IndepFun.variance_sum (fun j _ => hL j) fun i _ j _ hij => hind hij]
    simp [hvar]
  have hfun : (fun ω => (B : ℝ)⁻¹ * ∑ j, X j ω) = fun ω => (B : ℝ)⁻¹ * (∑ j, X j) ω := by
    funext ω
    rw [Finset.sum_apply]
  have hB0 : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  refine ⟨?_, ?_⟩
  · rw [hfun, variance_const_mul, hsum]
    field_simp
  · rw [div_le_div_iff₀ hB0 (by positivity)]
    nlinarith [sq_nonneg (p - 1 / 2)]

/-- Hansen, §10.25, p. 292: with `B = 10,000` replications the standard error of `p*` is at most
`(1/(4B))^{1/2} = 0.005`. -/
theorem mom_pstar_se_10000 : Real.sqrt (1 / (4 * 10000)) = 0.005 := by
  rw [show (1 / (4 * 10000) : ℝ) = 0.005 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end Hansen.Resampling

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The jackknife (Hansen §§10.3, 10.5, pp. 258–263)

For a sample of size `n + 1` (Hansen's `n`, so his `n − 1` is our `n`):

* (10.1): Tukey's jackknife variance `V̂^jack = ((n − 1)/n) Σ (θ̂₍₋ᵢ₎ − θ̄)(θ̂₍₋ᵢ₎ − θ̄)'`
  (`jackVar`, with `jackMean` the mean of the leave-one-out estimators).
* (10.2)–(10.3): for the sample mean, `Ȳ₍₋ᵢ₎ = (n/(n − 1))Ȳ − Yᵢ/(n − 1)` (`eq_10_2`), the
  leave-one-out estimators average to `Ȳ` and `Ȳ₍₋ᵢ₎ − Ȳ = (Ȳ − Yᵢ)/(n − 1)` (`jack_mean_looMean`,
  `jack_looMean_sub`), and the jackknife variance is the conventional estimator
  `(n(n − 1))⁻¹ Σ (Ȳ − Yᵢ)(Ȳ − Yᵢ)'` (`eq_10_3`).
* (10.4)–(10.5): for least squares, with the leave-one-out formula (10.4) of Chapter 3
  (`theorem_3_7`), `V̂^jack_β = ((n − 1)/n)V̂^HC3 − (n − 1)(X'X)⁻¹μ̃μ̃'(X'X)⁻¹`, `μ̃ = n⁻¹ Σ Xᵢẽᵢ`,
  exactly (`eq_10_5`; HC3 is Chapter 4's `covHC3`).
* The delete-cluster jackknife (§10.5) is the same formula over clusters (`jackVar` with the
  delete-cluster estimators); its asymptotic equivalence with the cluster-robust estimator is
  asserted, not proved, in the book.
-/

namespace Hansen.Resampling

open Matrix Finset Hayashi.FiniteSampleOLS Hansen.LeastSquaresAlgebra
  Hansen.LeastSquaresRegression

variable {k : Type*} [Fintype k]

/-- The mean `θ̄ = n⁻¹ Σ θ̂₍₋ᵢ₎` of `n + 1` leave-one-out estimators. -/
noncomputable def jackMean (n : ℕ) (θ : Fin (n + 1) → k → ℝ) : k → ℝ :=
  ((n : ℝ) + 1)⁻¹ • ∑ i, θ i

/-- **(10.1)** (Hansen, p. 258): Tukey's jackknife estimator of variance
`V̂^jack = ((n − 1)/n) Σ (θ̂₍₋ᵢ₎ − θ̄)(θ̂₍₋ᵢ₎ − θ̄)'` (sample size `n + 1`). -/
noncomputable def jackVar (n : ℕ) (θ : Fin (n + 1) → k → ℝ) : Matrix k k ℝ :=
  ((n : ℝ) / ((n : ℝ) + 1)) • ∑ i, vecMulVec (θ i - jackMean n θ) (θ i - jackMean n θ)

/-- The leave-one-out sample mean `Ȳ₍₋ᵢ₎ = (n − 1)⁻¹ Σ_{j ≠ i} Yⱼ`. -/
noncomputable def looMean (n : ℕ) (y : Fin (n + 1) → k → ℝ) (i : Fin (n + 1)) : k → ℝ :=
  (n : ℝ)⁻¹ • ∑ j ∈ univ.erase i, y j

omit [Fintype k] in
/-- **(10.2)** (Hansen, p. 259): `Ȳ₍₋ᵢ₎ = (n/(n − 1))Ȳ − Yᵢ/(n − 1)`. -/
theorem eq_10_2 {n : ℕ} (hn : n ≠ 0) (y : Fin (n + 1) → k → ℝ) (i : Fin (n + 1)) :
    looMean n y i = (((n : ℝ) + 1) / n) • jackMean n y - (n : ℝ)⁻¹ • y i := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [looMean, jackMean, Finset.sum_erase_eq_sub (mem_univ i), smul_sub, smul_smul]
  congr 1
  field_simp

omit [Fintype k] in
/-- Hansen, p. 259: the leave-one-out means average to `Ȳ`. -/
theorem jack_mean_looMean {n : ℕ} (hn : n ≠ 0) (y : Fin (n + 1) → k → ℝ) :
    jackMean n (looMean n y) = jackMean n y := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [jackMean, looMean, Finset.sum_erase_eq_sub (mem_univ _), ← Finset.smul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, smul_smul,
    smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← sub_smul]
  congr 1
  push_cast
  field_simp
  ring

omit [Fintype k] in
/-- Hansen, p. 259: `Ȳ₍₋ᵢ₎ − Ȳ = (Ȳ − Yᵢ)/(n − 1)`. -/
theorem jack_looMean_sub {n : ℕ} (hn : n ≠ 0) (y : Fin (n + 1) → k → ℝ) (i : Fin (n + 1)) :
    looMean n y i - jackMean n (looMean n y) = (n : ℝ)⁻¹ • (jackMean n y - y i) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ((n : ℝ) + 1) / n - 1 = (n : ℝ)⁻¹ := by
    field_simp
    ring
  rw [jack_mean_looMean hn, eq_10_2 hn, smul_sub, sub_right_comm]
  congr 1
  rw [← h1, sub_smul, one_smul]

omit [Fintype k] in
/-- `(cv)(cw)' = c²vw'`. -/
theorem jack_vecMulVec_smul (c : ℝ) (v w : k → ℝ) :
    vecMulVec (c • v) (c • w) = (c * c) • vecMulVec v w := by
  ext p q
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

omit [Fintype k] in
/-- **(10.3)** (Hansen, p. 259): the jackknife variance of the sample mean is the conventional
estimator `(n(n − 1))⁻¹ Σ (Ȳ − Yᵢ)(Ȳ − Yᵢ)'`. -/
theorem eq_10_3 {n : ℕ} (hn : n ≠ 0) (y : Fin (n + 1) → k → ℝ) :
    jackVar n (looMean n y) = (((n : ℝ) + 1) * n)⁻¹ •
      ∑ i, vecMulVec (jackMean n y - y i) (jackMean n y - y i) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [jackVar, jack_looMean_sub hn, jack_vecMulVec_smul, ← Finset.smul_sum, smul_smul]
  congr 1
  field_simp

omit [Fintype k] in
/-- `Σ (ā − aᵢ)(ā − aᵢ)' = Σ aᵢaᵢ' − n āā'`. -/
theorem jack_centered_sum (n : ℕ) (a : Fin (n + 1) → k → ℝ) :
    ∑ i, vecMulVec (jackMean n a - a i) (jackMean n a - a i) =
      ∑ i, vecMulVec (a i) (a i) - ((n : ℝ) + 1) • vecMulVec (jackMean n a) (jackMean n a) := by
  have hs : ∀ p, ∑ i, a i p = ((n : ℝ) + 1) * jackMean n a p := fun p => by
    simp only [jackMean, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    field_simp
  ext p q
  simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply,
    smul_eq_mul, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs,
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

variable [DecidableEq k]

omit [DecidableEq k] in
/-- `(Gv)(Gv)' = Gvv'G` for symmetric `G`. -/
theorem jack_vecMulVec_mulVec {G : Matrix k k ℝ} (hG : Gᵀ = G) (v : k → ℝ) :
    vecMulVec (G *ᵥ v) (G *ᵥ v) = G * vecMulVec v v * G := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hG]

/-- **(10.5)** (Hansen, p. 259): the jackknife variance of the least squares estimator is
exactly `((n − 1)/n)V̂^HC3 − (n − 1)(X'X)⁻¹μ̃μ̃'(X'X)⁻¹`, `μ̃ = n⁻¹ Σ Xᵢẽᵢ` (sample size `n + 1`;
every leverage below one, so that (10.4), Chapter 3's `theorem_3_7`, applies). -/
theorem eq_10_5 {n : ℕ} (X : Matrix (Fin (n + 1)) k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : Fin (n + 1) → ℝ) (hlt : ∀ i, leverage X i < 1) :
    jackVar n (looCoef X y) = ((n : ℝ) / ((n : ℝ) + 1)) • covHC3 X y -
      (n : ℝ) • ((Xᵀ * X)⁻¹ * vecMulVec (jackMean n fun i => looResid X y i • X i)
        (jackMean n fun i => looResid X y i • X i) * (Xᵀ * X)⁻¹) := by
  set G := (Xᵀ * X)⁻¹ with hGdef
  have hG : Gᵀ = G := cov_gram_inv_transpose X
  set μ := jackMean n fun i => looResid X y i • X i with hμ
  set a : Fin (n + 1) → k → ℝ := fun i => G *ᵥ (looResid X y i • X i) with ha
  have hN : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hθ : ∀ i, looCoef X y i = olsCoef X y - a i := fun i => by
    rw [(theorem_3_7 X hX y i (hlt i)).1, ha]
    simp only [Matrix.mulVec_smul, hGdef]
  have ham : jackMean n a = G *ᵥ μ := by
    simp only [jackMean, ha, hμ, Matrix.mulVec_smul, Matrix.mulVec_sum]
  have hmean : jackMean n (looCoef X y) = olsCoef X y - jackMean n a := by
    simp only [jackMean, hθ, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
      Fintype.card_fin, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ hN, one_smul]
  have hdiff : ∀ i, looCoef X y i - jackMean n (looCoef X y) = jackMean n a - a i := fun i => by
    rw [hθ, hmean]
    abel
  have hsq : ∑ i, vecMulVec (a i) (a i) = covHC3 X y := by
    rw [(eq_4_38_4_39 X hX y hlt).2, covSandwich, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change vecMulVec (G *ᵥ (looResid X y i • X i)) (G *ᵥ (looResid X y i • X i)) =
      G * (looResid X y i ^ 2 • vecMulVec (X i) (X i)) * G
    rw [Matrix.mulVec_smul, jack_vecMulVec_smul, jack_vecMulVec_mulVec hG, Matrix.mul_smul,
      Matrix.smul_mul, sq]
  simp only [jackVar, hdiff]
  rw [jack_centered_sum, hsq, ham, jack_vecMulVec_mulVec hG, smul_sub, smul_smul]
  congr 2
  field_simp

end Hansen.Resampling

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The bootstrap central limit theorem (Hansen §10.12, Theorem 10.4, pp. 272, 299)

Conditionally on the sample, the bootstrap observations are i.i.d. draws from the empirical
distribution, a law that changes with `n`; Hansen therefore proves the bootstrap CLT with the
Lindeberg CLT (his Theorem 6.4), applied conditionally. We do exactly this.

* `clt_core` (the conditional Lindeberg step, deterministic): let `w` be a triangular array of
  vectors, with sample covariance matrices `Σ̂ₘ → V` and `maxᵢ ‖wᵢ − w̄‖ = o(√n)`. Then, under the
  bootstrap probability alone, `√n(w̄* − w̄) →d N(0, V)` — F4's multivariate Lindeberg–Feller CLT
  `lindeberg_clt_vector_quad` applied to the row `n^{−1/2}(w*ₖ − w̄)` of i.i.d. bootstrap draws.
  The sample sizes may run along any sequence `sₘ → ∞`.
* **Theorem 10.4** (`theorem_10_4`): for an i.i.d. sample with `E‖Y‖² < ∞`,
  `√n(Ȳ* − Ȳ) →d* N(0, Σ)`. The sample covariance converges almost surely (Mathlib's strong law),
  and `max ‖Yᵢ‖ = o_p(n^{1/2})` (F4 `theorem_6_15_randomSample`); the subsequence principle
  `boot_tendstoInDistr_of_control` turns the conditional statement into convergence in bootstrap
  distribution. Hansen also assumes `Σ > 0`; it is not needed (`Σ` may be singular).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open Econometrics.Asymptotics
open scoped ENNReal

variable {κ : Type*} [Fintype κ]

/-- The sample covariance matrix `Σ̂ = n⁻¹ Σ (wᵢ − w̄)(wᵢ − w̄)'` of vectors `w₁, …, wₙ`. -/
noncomputable def scov (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) : Matrix κ κ ℝ :=
  Matrix.of fun a c => ((n : ℝ) + 1)⁻¹ * ∑ i, (w i a - smean n w a) * (w i c - smean n w c)

omit [Fintype κ] in
/-- Coordinates of the sample mean are sample means of the coordinates. -/
theorem clt_smean_apply (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) (a : κ) :
    smean n w a = ((n : ℝ) + 1)⁻¹ * ∑ i, w i a := by
  simp [smean, PiLp.smul_apply]

omit [Fintype κ] in
/-- Deviations from the sample mean sum to zero. -/
theorem clt_sum_sub_smean (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) :
    ∑ i, (w i - smean n w) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, smean,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [mul_inv_cancel₀ (by positivity), one_smul, sub_self]

omit [Fintype κ] in
/-- `Σ̂ = Σᵢ n⁻¹(wᵢ − w̄)(wᵢ − w̄)'`. -/
theorem clt_scov_eq_sum (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) :
    scov n w = ∑ i, ((n : ℝ) + 1)⁻¹ • vecMulVec (w i - smean n w).ofLp (w i - smean n w).ofLp := by
  ext a c
  simp [scov, Matrix.sum_apply, vecMulVec_apply, Finset.mul_sum]

/-- `t'Σ̂t = n⁻¹ Σ ⟪wᵢ − w̄, t⟫²` (Hansen Chapter 4 `cov_meat_quad`). -/
theorem clt_scov_quad (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) (t : EuclideanSpace ℝ κ) :
    t.ofLp ⬝ᵥ (scov n w).mulVec t.ofLp =
      ((n : ℝ) + 1)⁻¹ * ∑ i, inner ℝ (w i - smean n w) t ^ 2 := by
  rw [clt_scov_eq_sum, Hansen.LeastSquaresRegression.cov_meat_quad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [lindv_inner_eq_sum, dotProduct]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

omit [Fintype κ] in
/-- The sample covariance matrix is positive semidefinite. -/
theorem clt_scov_posSemidef [Finite κ] (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) :
    (scov n w).PosSemidef := by
  have := Fintype.ofFinite κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · refine Matrix.IsHermitian.ext fun a c => ?_
    simp only [scov, Matrix.of_apply, star_trivial]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · have h := clt_scov_quad n w (WithLp.toLp 2 t)
    simp only [star_trivial] at h ⊢
    rw [h]
    positivity

omit [Fintype κ] in
/-- The normalised bootstrap mean as a sum over the draws:
`√n(w̄* − w̄) = Σₖ n^{−1/2}(w*ₖ − w̄)`. -/
theorem clt_sqrt_smul_bmean (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) (b : BootSpace) :
    Real.sqrt ((n : ℝ) + 1) • (bmean n w b - smean n w) =
      ∑ k, (Real.sqrt ((n : ℝ) + 1))⁻¹ • (w (bootIdx n k b) - smean n w) := by
  set r := Real.sqrt ((n : ℝ) + 1) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrr : r ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, bmean, smul_sub, smul_sub, smul_smul, smul_smul]
  push_cast
  rw [← hrr]
  congr 2
  · field_simp
  · field_simp

variable [DecidableEq κ]

/-- **The conditional Lindeberg step** (Hansen, proof of Theorem 10.4, p. 299). Let `wₘ` be a
sample of size `sₘ + 1` (`sₘ → ∞`) with sample covariance `Σ̂ₘ → V` and
`maxᵢ ‖wₘᵢ − w̄ₘ‖ = o(√(sₘ + 1))`. Then under the bootstrap probability
`√n(w̄*ₘ − w̄ₘ) →d N(0, V)`. -/
theorem clt_core {s : ℕ → ℕ} (w : (m : ℕ) → Fin (s m + 1) → EuclideanSpace ℝ κ)
    {V : Matrix κ κ ℝ} (hV : Tendsto (fun m => scov (s m) (w m)) atTop (𝓝 V))
    (hmax : ∀ ε > 0, ∀ᶠ m in atTop, ∀ i, ‖w m i - smean (s m) (w m)‖ <
      ε * Real.sqrt ((s m : ℝ) + 1)) :
    TendstoInDistribution (fun m b => Real.sqrt ((s m : ℝ) + 1) •
        (bmean (s m) (w m) b - smean (s m) (w m))) atTop id (fun _ => bootMeasure)
      (multivariateGaussian 0 V) := by
  set r : ℕ → ℝ := fun m => Real.sqrt ((s m : ℝ) + 1) with hr
  have hr0 : ∀ m, 0 < r m := fun m => Real.sqrt_pos.mpr (by positivity)
  set d : (m : ℕ) → Fin (s m + 1) → EuclideanSpace ℝ κ := fun m i => w m i - smean (s m) (w m)
  set Y : (m : ℕ) → Fin (s m + 1) → BootSpace → EuclideanSpace ℝ κ :=
    fun m k b => (r m)⁻¹ • d m (bootIdx (s m) k b) with hY
  have hYm : ∀ m k, Measurable (Y m k) := fun m k =>
    boot_measurable_comp (s m) k (fun i => (r m)⁻¹ • d m i)
  have hind : ∀ m, iIndepFun (Y m) bootMeasure := fun m =>
    (boot_iIndepFun (s m)).comp (fun _ i => (r m)⁻¹ • d m i) fun _ => measurable_of_countable _
  have hL2 : ∀ m k, MemLp (Y m k) 2 bootMeasure := fun m k =>
    MemLp.of_bound (hYm m k).aestronglyMeasurable (∑ i, ‖(r m)⁻¹ • d m i‖)
      (ae_of_all _ fun b => Finset.single_le_sum (f := fun i => ‖(r m)⁻¹ • d m i‖)
        (fun _ _ => norm_nonneg _) (mem_univ _))
  have h0 : ∀ m k, ∫ b, Y m k b ∂bootMeasure = 0 := fun m k => by
    simp only [Y]
    rw [boot_integral_comp (s m) k (fun i => (r m)⁻¹ • d m i), ← Finset.smul_sum,
      clt_sum_sub_smean, smul_zero, smul_zero]
  have hpsd : V.PosSemidef :=
    lindv_posSemidef_of_tendsto (fun m => clt_scov_posSemidef (s m) (w m)) hV
  have hvar : ∀ t : EuclideanSpace ℝ κ, Tendsto (fun m => ∑ k, ∫ b, inner ℝ (Y m k b) t ^ 2
      ∂bootMeasure) atTop (𝓝 (t.ofLp ⬝ᵥ V.mulVec t.ofLp)) := fun t => by
    have hc : Continuous fun A : Matrix κ κ ℝ => t.ofLp ⬝ᵥ A.mulVec t.ofLp :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    refine ((hc.tendsto V).comp hV).congr fun m => ?_
    simp only [Function.comp_apply, clt_scov_quad, Y]
    simp_rw [inner_smul_left, boot_integral_comp (s m) _
      (fun i => ((starRingEnd ℝ) (r m)⁻¹ * inner ℝ (d m i) t) ^ 2)]
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    simp only [conj_trivial, mul_pow, inv_pow, ← Finset.mul_sum]
    have hrr : r m ^ 2 = (s m : ℝ) + 1 := Real.sq_sqrt (by positivity)
    rw [hrr]
    push_cast
    field_simp
    rfl
  have hlin : ∀ ε > 0, Tendsto (fun m => ∑ k, ∫ b, {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}.indicator
      (fun z => ‖z‖ ^ 2) (Y m k b) ∂bootMeasure) atTop (𝓝 0) := fun ε hε => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmax ε hε] with m hm
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    refine integral_eq_zero_of_ae (ae_of_all _ fun b => ?_)
    refine Set.indicator_of_notMem ?_ _
    simp only [Set.mem_ofPred_eq, not_le, Y, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (hr0 m)]
    rw [inv_mul_lt_iff₀ (hr0 m), mul_comm]
    exact hm _
  have h := lindeberg_clt_vector_quad hYm hind hL2 h0 hpsd hvar hlin
  have heq : (fun m b => Real.sqrt ((s m : ℝ) + 1) • (bmean (s m) (w m) b - smean (s m) (w m))) =
      fun m b => ∑ k, Y m k b := by
    funext m b
    exact clt_sqrt_smul_bmean (s m) (w m) b
  rw [heq]
  exact h

/-! ### Theorem 10.4 -/

variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] in
/-- The sample mean of `Y₀, …, Yₙ` is F4's `sampleMean` of size `n + 1`. -/
theorem clt_smean_eq_sampleMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    smean n (fun i : Fin (n + 1) => Y i ω) = sampleMean Y (n + 1) ω := by
  rw [smean, sampleMean, Fin.sum_univ_eq_sum_range (fun i => Y i ω) (n + 1)]
  push_cast
  rfl

omit [Fintype κ] [DecidableEq κ] in
/-- The strong law of large numbers for the sample mean of `Y₀, …, Yₙ` (F4 `lln_slln`). -/
theorem clt_ae_smean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → E} (hY : RandomSample P Y) (hint : Integrable (Y 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => smean n (fun i : Fin (n + 1) => Y i ω)) atTop
      (𝓝 (∫ ω, Y 0 ω ∂P)) := by
  filter_upwards [lln_slln hY hint] with ω hω
  simp_rw [clt_smean_eq_sampleMean]
  exact hω.comp (tendsto_add_atTop_nat 1)

omit [Fintype κ] [DecidableEq κ] in
/-- `Σ̂ₐ꜀ = n⁻¹ Σ wᵢₐwᵢ꜀ − w̄ₐw̄꜀`. -/
theorem clt_scov_apply (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) (a c : κ) :
    scov n w a c = smean n (fun i => w i a * w i c) -
      smean n (fun i => w i a) * smean n (fun i => w i c) := by
  have h := (eq_10_11 n 0 (fun i => (w i).ofLp) a c).2
  simp only [scov, Matrix.of_apply, clt_smean_apply, ← mom_smean_real]
  exact h

omit [DecidableEq κ] in
/-- `Σ = E[YY'] − μμ'`, entry by entry. -/
theorem clt_covMat_apply {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ κ}
    (hL : MemLp Y 2 P) (a c : κ) :
    covMat P Y a c = ∫ ω, Y ω a * Y ω c ∂P - (∫ ω, Y ω a ∂P) * ∫ ω, Y ω c ∂P := by
  have ha := lln_memLp_two_coord hL a
  have hc := lln_memLp_two_coord hL c
  have hia := ha.integrable one_le_two
  have hic := hc.integrable one_le_two
  have hp : Integrable (fun ω => Y ω a * Y ω c) P := ha.integrable_mul hc
  set ma := ∫ ω, Y ω a ∂P
  set mc := ∫ ω, Y ω c ∂P
  simp only [covMat, Matrix.of_apply]
  have heq : (fun ω => (Y ω a - ma) * (Y ω c - mc)) =
      fun ω => Y ω a * Y ω c - (mc * Y ω a + (ma * Y ω c - ma * mc)) := by
    funext ω
    ring
  have hI3 : Integrable (fun ω => ma * Y ω c - ma * mc) P :=
    (hic.const_mul ma).sub (integrable_const _)
  have hI2 : Integrable (fun ω => mc * Y ω a + (ma * Y ω c - ma * mc)) P :=
    (hia.const_mul mc).add hI3
  rw [heq, integral_sub hp hI2, integral_add (hia.const_mul mc) hI3,
    integral_sub (hic.const_mul ma) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  ring

omit [Fintype κ] [DecidableEq κ] in
/-- Entrywise convergence of matrices is convergence of matrices. -/
theorem clt_tendsto_matrix_of_entries {M : ℕ → Matrix κ κ ℝ} {V : Matrix κ κ ℝ}
    (h : ∀ a c, Tendsto (fun n => M n a c) atTop (𝓝 (V a c))) : Tendsto M atTop (𝓝 V) :=
  tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun c => h a c

omit [DecidableEq κ] in
/-- The sample covariance matrix of an i.i.d. sample converges almost surely to `Σ = var[Y]`. -/
theorem clt_ae_scov {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → EuclideanSpace ℝ κ}
    (hY : RandomSample P Y) (hL : MemLp (Y 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => scov n (fun i : Fin (n + 1) => Y i ω)) atTop
      (𝓝 (covMat P (Y 0))) := by
  classical
  have hcoord : ∀ a, Measurable fun y : EuclideanSpace ℝ κ => y a := fun a =>
    ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hmean : ∀ a, ∀ᵐ ω ∂P, Tendsto (fun n => smean n (fun i : Fin (n + 1) => Y i ω a)) atTop
      (𝓝 (∫ ω, Y 0 ω a ∂P)) := fun a =>
    clt_ae_smean (Y := fun i ω => Y i ω a) (hY.comp (hcoord a))
      ((lln_memLp_two_coord hL a).integrable one_le_two)
  have hprod : ∀ a c, ∀ᵐ ω ∂P, Tendsto (fun n => smean n
      (fun i : Fin (n + 1) => Y i ω a * Y i ω c)) atTop (𝓝 (∫ ω, Y 0 ω a * Y 0 ω c ∂P)) :=
    fun a c => clt_ae_smean (Y := fun i ω => Y i ω a * Y i ω c)
      (hY.comp ((hcoord a).mul (hcoord c)))
      ((lln_memLp_two_coord hL a).integrable_mul (lln_memLp_two_coord hL c))
  have hm := ae_all_iff.2 hmean
  have hp := ae_all_iff.2 fun a => ae_all_iff.2 (hprod a)
  filter_upwards [hm, hp] with ω hmω hpω
  refine clt_tendsto_matrix_of_entries fun a c => ?_
  simp only [clt_scov_apply]
  rw [clt_covMat_apply hL a c]
  exact (hpω a c).sub ((hmω a).mul (hmω c))

/-- **Theorem 10.4** (Bootstrap CLT; Hansen, p. 272, proof p. 299): if `Yᵢ` are i.i.d. with
`E‖Y‖² < ∞`, then `√n(Ȳ* − Ȳ) →d* N(0, Σ)`, `Σ = var[Y]`. (Hansen also assumes `Σ > 0`; it is
not needed.) -/
theorem theorem_10_4 {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ κ} (hY : RandomSample P Y) (hL : MemLp (Y 0) 2 P) :
    BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
        (bmean n (fun i : Fin (n + 1) => Y i ω) b - smean n (fun i : Fin (n + 1) => Y i ω)))
      (multivariateGaussian 0 (covMat P (Y 0))) := by
  have hint : Integrable (Y 0) P := hL.integrable one_le_two
  have hYm := hY.measurable
  have hn2 : Integrable (fun ω => ‖Y 0 ω‖ ^ (2 : ℝ)) P := by
    have h := hL.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using h
  have hmax := (theorem_6_15_randomSample hY two_pos hn2).comp (tendsto_add_atTop_nat 1)
  have hc : TendstoInMeasure P
      (fun (n : ℕ) ω => (Real.sqrt ((n : ℝ) + 1))⁻¹ * maxNorm Y (n + 1) ω)
      atTop (fun _ => 0) := by
    refine hmax.congr_left fun n => ae_of_all _ fun ω => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    norm_num
  refine boot_tendstoInDistr_of_control (c := fun (n : ℕ) ω =>
    (Real.sqrt ((n : ℝ) + 1))⁻¹ * maxNorm Y (n + 1) ω) (fun n => ?_) hc ?_
  · exact boot_measurable_uncurry n (F := fun ω J => Real.sqrt ((n : ℝ) + 1) •
      (((n : ℝ) + 1)⁻¹ • ∑ k, Y (J k) ω - smean n (fun i : Fin (n + 1) => Y i ω)))
      fun J => by simp only [smean]; fun_prop
  filter_upwards [clt_ae_scov hY hL, clt_ae_smean hY hint] with ω hV hmean
  intro s hs hcs
  refine clt_core (s := s) (fun m i => Y i ω) (hV.comp hs.tendsto_atTop) fun ε hε => ?_
  set μ := ∫ ω, Y 0 ω ∂P
  have hsq : Tendsto (fun m => Real.sqrt ((s m : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop))
  have h1 : ∀ᶠ m in atTop, (Real.sqrt ((s m : ℝ) + 1))⁻¹ * maxNorm Y (s m + 1) ω < ε / 2 :=
    (tendsto_order.1 hcs).2 _ (half_pos hε)
  have h2 : ∀ᶠ m in atTop, ‖smean (s m) (fun i : Fin (s m + 1) => Y i ω)‖ < ‖μ‖ + 1 :=
    (tendsto_order.1 ((hmean.comp hs.tendsto_atTop).norm)).2 _ (lt_add_one _)
  have h3 : ∀ᶠ m in atTop, 2 * (‖μ‖ + 1) / ε < Real.sqrt ((s m : ℝ) + 1) :=
    hsq.eventually_gt_atTop _
  filter_upwards [h1, h2, h3] with m hm1 hm2 hm3 i
  have hr : 0 < Real.sqrt ((s m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hYi : ‖Y i ω‖ ≤ maxNorm Y (s m + 1) ω := maxbound_norm_le_maxNorm Y i.2 ω
  rw [inv_mul_lt_iff₀ hr] at hm1
  rw [div_lt_iff₀ hε] at hm3
  calc ‖Y i ω - smean (s m) (fun i : Fin (s m + 1) => Y i ω)‖
      ≤ ‖Y i ω‖ + ‖smean (s m) (fun i : Fin (s m + 1) => Y i ω)‖ := norm_sub_le _ _
    _ < ε * Real.sqrt ((s m : ℝ) + 1) := by nlinarith

end Hansen.Resampling

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The pairs bootstrap for least squares (Hansen §10.28, Theorem 10.18, pp. 294–295)

The bootstrap least squares estimator `β̂* = (Σ X*ₖX*ₖ')⁻¹ Σ X*ₖY*ₖ` (10.32) of a bootstrap
sample of pairs. Hansen's argument: `√n(β̂* − β̂) = Q̂*⁻¹ n^{−1/2} Σ X*ₖe*ₖ` with `e*ₖ` the least
squares residual of the drawn observation (10.33); `Q̂* →p* Q` by the bootstrap WLLN and
`n^{−1/2} Σ X*ₖe*ₖ →d* N(0, Ω)` by the bootstrap CLT.

* `pb_wlln_core`: the deterministic bootstrap WLLN, by Chebyshev's inequality and (10.13).
* `pb_identity`: `β̂* − β̂ = Q̂*⁻¹(w̄* − w̄)` for the scores `wᵢ = Xᵢêᵢ` whenever `Q̂*` and `Q̂` are
  invertible (`w̄ = 0` by the normal equations).
* `pb_core`: conditionally on a sample along which `Q̂ → Q`, `Ω̂ → Ω`, `max‖Xᵢeᵢ‖ = o(√n)`,
  `max‖Xᵢ‖ = o(n^{1/4})` and `β̂` converges, `√n(β̂* − β̂) →d N(0, Q⁻¹ΩQ⁻¹)` under the bootstrap
  probability (`clt_core`, the WLLN, the inverse by continuity and Slutsky's theorem).
* **Theorem 10.18**, first statement (`theorem_10_18`): under Assumption 7.2,
  `√n(β̂* − β̂) →d* N(0, V_β)`. As printed the display reads `√n(θ̂* − θ̂)`; the statement is for
  `β̂*` (corrections). The inputs are Chapter 7's `Q̂ →p Q`, `Ω̂ →p Ω` (`theorem_7_6`), `β̂ →p β`
  (`eq_7_2`) and F4's maximum bound, combined by the subsequence principle.
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares
open scoped ENNReal

/-! ### The bootstrap weak law, deterministic form -/

/-- `n⁻¹ Σ (vᵢ − v̄)² ≤ n⁻¹ Σ vᵢ²`. -/
theorem pb_var_le (n : ℕ) (v : Fin (n + 1) → ℝ) :
    ((n : ℝ) + 1)⁻¹ * ∑ i, (v i - smean n v) * (v i - smean n v) ≤
      ((n : ℝ) + 1)⁻¹ * ∑ i, v i ^ 2 := by
  have h := (eq_10_11 n 0 (fun i _ => v i) () ()).2
  rw [h]
  have : 0 ≤ smean n v * smean n v := mul_self_nonneg _
  simp only [sq]
  linarith

/-- **The bootstrap weak law**, deterministic form (Hansen, proof of Theorem 10.2, p. 299): if
the samples `vₘ` (of size `sₘ + 1`) have `v̄ₘ → c` and `n⁻² Σ vᵢ² → 0`, then `v̄*ₘ → c` in
bootstrap probability. -/
theorem pb_wlln_core {s : ℕ → ℕ} (v : (m : ℕ) → Fin (s m + 1) → ℝ) {c : ℝ}
    (hmean : Tendsto (fun m => smean (s m) (v m)) atTop (𝓝 c))
    (hsq : Tendsto (fun m => ((s m : ℝ) + 1)⁻¹ * (((s m : ℝ) + 1)⁻¹ * ∑ i, v m i ^ 2)) atTop
      (𝓝 0)) :
    TendstoInMeasure bootMeasure (fun m b => bmean (s m) (v m) b) atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hlim : Tendsto (fun m => ((s m : ℝ) + 1)⁻¹ * (((s m : ℝ) + 1)⁻¹ * ∑ i, v m i ^ 2) /
      (ε / 2) ^ 2) atTop (𝓝 0) := by
    simpa using hsq.div_const ((ε / 2) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun m => measureReal_nonneg) ?_
  filter_upwards [(tendsto_order.1 (tendsto_iff_dist_tendsto_zero.1 hmean)).2 _ hε2] with m hm
  set N : ℝ := (s m : ℝ) + 1
  set d : BootSpace → ℝ := fun b => bmean (s m) (v m) b - smean (s m) (v m)
  have hsub : {b | ε ≤ dist (bmean (s m) (v m) b) c} ⊆ {b | (ε / 2) ^ 2 ≤ d b ^ 2} := by
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    have h1 : dist (bmean (s m) (v m) b) c ≤ |d b| + dist (smean (s m) (v m)) c := by
      rw [Real.dist_eq, Real.dist_eq]
      calc |bmean (s m) (v m) b - c| = |d b + (smean (s m) (v m) - c)| := by
            simp only [d]
            ring_nf
        _ ≤ |d b| + |smean (s m) (v m) - c| := abs_add_le _ _
    have h2 : ε / 2 ≤ |d b| := by linarith
    calc (ε / 2) ^ 2 ≤ |d b| ^ 2 := pow_le_pow_left₀ hε2.le h2 2
      _ = d b ^ 2 := sq_abs _
  have hint : Integrable (fun b => d b ^ 2) bootMeasure :=
    boot_integrable_row (s m) (fun J => (((s m : ℝ) + 1)⁻¹ * ∑ k, v m (J k) -
      smean (s m) (v m)) ^ 2)
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun b => sq_nonneg (d b))
    hint ((ε / 2) ^ 2)
  have hvar : ∫ b, d b ^ 2 ∂bootMeasure =
      N⁻¹ * (N⁻¹ * ∑ i, (v m i - smean (s m) (v m)) * (v m i - smean (s m) (v m))) := by
    rw [← eq_10_13]
    simp only [d, sq]
  rw [hvar] at hmk
  have hle := pb_var_le (s m) (v m)
  have hN : 0 < N := by positivity
  rw [le_div_iff₀ (by positivity)]
  calc bootMeasure.real {b | ε ≤ dist (bmean (s m) (v m) b) c} * (ε / 2) ^ 2
      ≤ bootMeasure.real {b | (ε / 2) ^ 2 ≤ d b ^ 2} * (ε / 2) ^ 2 := by
        exact mul_le_mul_of_nonneg_right (measureReal_mono hsub) (by positivity)
    _ ≤ N⁻¹ * (N⁻¹ * ∑ i, (v m i - smean (s m) (v m)) * (v m i - smean (s m) (v m))) := by
        rw [mul_comm]
        exact hmk
    _ ≤ N⁻¹ * (N⁻¹ * ∑ i, v m i ^ 2) := by gcongr

/-! ### The bootstrap least squares estimator -/

variable {Ω : Type*} [MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]

/-- A function of one bootstrap sample is measurable. -/
theorem boot_measurable_of_row {E : Type*} [MeasurableSpace E] (n : ℕ) {f : BootSpace → E}
    (F : (Fin (n + 1) → Fin (n + 1)) → E) (h : ∀ b, f b = F (bootRow n b)) : Measurable f := by
  have : f = F ∘ bootRow n := funext h
  rw [this]
  exact (measurable_of_countable F).comp (boot_measurable_bootRow n)

omit [Fintype k] [DecidableEq k] [MeasurableSpace Ω] in
/-- Coordinates of the bootstrap mean are bootstrap means of the coordinates. -/
theorem pb_bmean_apply (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ k) (b : BootSpace) (a : k) :
    bmean n w b a = bmean n (fun i => w i a) b := by
  simp [bmean, PiLp.smul_apply]

/-- Hansen, (10.32), p. 293: the bootstrap moment matrix `Q̂* = n⁻¹ Σ X*ₖX*ₖ'`. -/
noncomputable def bootSxx (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (b : BootSpace) :
    Matrix k k ℝ :=
  Matrix.of fun a c => bmean n (fun i : Fin (n + 1) => x i ω a * x i ω c) b

/-- Hansen, (10.32), p. 293: the bootstrap cross moment `n⁻¹ Σ X*ₖY*ₖ`. -/
noncomputable def bootSxy (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (b : BootSpace) : EuclideanSpace ℝ k :=
  bmean n (fun i : Fin (n + 1) => y i ω • x i ω) b

/-- **(10.32)** (Hansen, p. 293): the bootstrap least squares estimator
`β̂* = (Σ X*ₖX*ₖ')⁻¹(Σ X*ₖY*ₖ)` (the value is `0` if `Q̂*` is singular, Mathlib's convention). -/
noncomputable def bootOls (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (b : BootSpace) : EuclideanSpace ℝ k :=
  mulVecE (bootSxx x n ω b)⁻¹ (bootSxy y x n ω b)

/-- The least squares scores `wᵢ = Xᵢêᵢ` of a sample of size `n + 1`. -/
noncomputable def olsScore (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (i : Fin (n + 1)) : EuclideanSpace ℝ k :=
  (y i ω - inner ℝ (x i ω) (olsB y x (n + 1) ω)) • x i ω

omit [MeasurableSpace Ω] in
/-- Hansen, (10.33), p. 293: the scores average to zero, `n⁻¹ Σ Xᵢêᵢ = 0`, when `Q̂` is
invertible. -/
theorem pb_smean_score (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (hdet : (sxx x (n + 1) ω).det ≠ 0) : smean n (olsScore y x n ω) = 0 := by
  ext a
  rw [clt_smean_apply]
  have h := reg_normal_equations y x n ω hdet a
  simp only [olsScore, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  rw [← h]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [MeasurableSpace Ω] in
/-- Hansen, p. 294: `β̂* − β̂ = Q̂*⁻¹(w̄* − w̄)` for the scores `wᵢ = Xᵢêᵢ`, whenever `Q̂*` and
`Q̂` are invertible. -/
theorem pb_identity (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (b : BootSpace) (hS : (bootSxx x n ω b).det ≠ 0) (hdet : (sxx x (n + 1) ω).det ≠ 0) :
    bootOls y x n ω b - olsB y x (n + 1) ω = mulVecE (bootSxx x n ω b)⁻¹
      (bmean n (olsScore y x n ω) b - smean n (olsScore y x n ω)) := by
  set β := olsB y x (n + 1) ω
  have hb : (bmean n (olsScore y x n ω) b).ofLp =
      (bootSxy y x n ω b).ofLp - (bootSxx x n ω b).mulVec β.ofLp := by
    funext a
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, bootSxx, Matrix.of_apply]
    rw [pb_bmean_apply, bootSxy, pb_bmean_apply]
    simp only [olsScore, PiLp.smul_apply, smul_eq_mul, bmean, lindv_inner_eq_sum, sub_mul,
      Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
  rw [pb_smean_score y x n ω hdet, sub_zero]
  ext a
  simp only [bootOls, mulVecE, PiLp.sub_apply, hb, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS), Matrix.one_mulVec, Pi.sub_apply]

omit [DecidableEq k] in
/-- `A(cv) = c(Av)`. -/
theorem pb_mulVecE_smul (A : Matrix k k ℝ) (c : ℝ) (v : EuclideanSpace ℝ k) :
    mulVecE A (c • v) = c • mulVecE A v := by
  ext a
  simp [mulVecE, Matrix.mulVec_smul]

omit [DecidableEq k] in
/-- `(z, A) ↦ Az` is continuous (matrices as `k → k → ℝ`). -/
theorem pb_continuous_mulVecE :
    Continuous fun p : EuclideanSpace ℝ k × (k → k → ℝ) => mulVecE (Matrix.of p.2) p.1 := by
  have h : (fun p : EuclideanSpace ℝ k × (k → k → ℝ) => mulVecE (Matrix.of p.2) p.1) =
      fun p => WithLp.toLp 2 fun a => ∑ c, p.2 a c * p.1 c := by
    funext p
    rfl
  rw [h]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
  refine continuous_finsetSum _ fun c _ => ?_
  exact ((continuous_apply c).comp ((continuous_apply a).comp continuous_snd)).mul
    ((continuous_apply c).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst))

omit [MeasurableSpace Ω] [DecidableEq k] in
/-- The bootstrap moment matrix converges to `Q` in bootstrap probability, entry by entry, along a
sample with `Q̂ → Q` and `n⁻¹ max‖Xᵢ‖⁴ → 0` (the bootstrap weak law). -/
theorem pb_sxx_plim (x : ℕ → Ω → EuclideanSpace ℝ k) (ω : Ω) {s : ℕ → ℕ} {Q : Matrix k k ℝ}
    (hQ : Tendsto (fun m => sxx x (s m + 1) ω) atTop (𝓝 Q))
    (hx : Tendsto (fun m => ((s m : ℝ) + 1)⁻¹ * maxNorm x (s m + 1) ω ^ 4) atTop (𝓝 0)) :
    PlimMat bootMeasure (fun m b => bootSxx x (s m) ω b) Q := by
  intro a c
  refine pb_wlln_core (s := s) (fun m i => x i ω a * x i ω c) ?_ ?_
  · have h1 : Tendsto (fun m => sxx x (s m + 1) ω a c) atTop (𝓝 (Q a c)) :=
      ((continuous_id.matrix_elem a c).tendsto Q).comp hQ
    refine h1.congr fun m => ?_
    rw [reg_sxx_apply, mom_smean_real]
  · refine squeeze_zero (fun m => by positivity) (fun m => ?_) hx
    set M := maxNorm x (s m + 1) ω
    have hN : 0 < (s m : ℝ) + 1 := by positivity
    have hM : ∀ i : Fin (s m + 1), (x i ω a * x i ω c) ^ 2 ≤ M ^ 4 := fun i => by
      have hxi := maxbound_norm_le_maxNorm x i.2 ω
      have ha : |x i ω a| ≤ M := by
        have := PiLp.norm_apply_le (x i ω) a
        rw [Real.norm_eq_abs] at this
        linarith
      have hc : |x i ω c| ≤ M := by
        have := PiLp.norm_apply_le (x i ω) c
        rw [Real.norm_eq_abs] at this
        linarith
      calc (x i ω a * x i ω c) ^ 2 = |x i ω a| ^ 2 * |x i ω c| ^ 2 := by
            rw [mul_pow, sq_abs, sq_abs]
        _ ≤ M ^ 2 * M ^ 2 := by gcongr
        _ = M ^ 4 := by ring
    have hsum : ∑ i : Fin (s m + 1), (x i ω a * x i ω c) ^ 2 ≤ ((s m : ℝ) + 1) * M ^ 4 := by
      calc ∑ i : Fin (s m + 1), (x i ω a * x i ω c) ^ 2 ≤ ∑ _i : Fin (s m + 1), M ^ 4 :=
            Finset.sum_le_sum fun i _ => hM i
        _ = ((s m : ℝ) + 1) * M ^ 4 := by simp
    calc ((s m : ℝ) + 1)⁻¹ * (((s m : ℝ) + 1)⁻¹ * ∑ i : Fin (s m + 1), (x i ω a * x i ω c) ^ 2)
        ≤ ((s m : ℝ) + 1)⁻¹ * (((s m : ℝ) + 1)⁻¹ * (((s m : ℝ) + 1) * M ^ 4)) := by gcongr
      _ = ((s m : ℝ) + 1)⁻¹ * M ^ 4 := by field_simp

omit [MeasurableSpace Ω] in
/-- **The pairs bootstrap, conditionally on the sample** (Hansen, p. 294). Along a sample with
`Q̂ → Q` (invertible, symmetric), sample covariance of the scores `Xᵢêᵢ` tending to `Ω`,
`max‖Xᵢêᵢ‖ = o(√n)` and `n⁻¹ max‖Xᵢ‖⁴ → 0`, the bootstrap law of `√n(β̂* − β̂)` converges to
`N(0, Q⁻¹ΩQ⁻¹)`. -/
theorem pb_core (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (ω : Ω) {s : ℕ → ℕ}
    {Q Ωs : Matrix k k ℝ} (hQ : Tendsto (fun m => sxx x (s m + 1) ω) atTop (𝓝 Q))
    (hQdet : Q.det ≠ 0) (hQt : Qᵀ = Q)
    (hΩ : Tendsto (fun m => scov (s m) (olsScore y x (s m) ω)) atTop (𝓝 Ωs))
    (hmax : ∀ ε > 0, ∀ᶠ m in atTop, ∀ i, ‖olsScore y x (s m) ω i -
      smean (s m) (olsScore y x (s m) ω)‖ < ε * Real.sqrt ((s m : ℝ) + 1))
    (hx : Tendsto (fun m => ((s m : ℝ) + 1)⁻¹ * maxNorm x (s m + 1) ω ^ 4) atTop (𝓝 0)) :
    TendstoInDistribution (fun m b => Real.sqrt ((s m : ℝ) + 1) •
        (bootOls y x (s m) ω b - olsB y x (s m + 1) ω)) atTop id (fun _ => bootMeasure)
      (multivariateGaussian 0 (Q⁻¹ * Ωs * Q⁻¹)) := by
  set G : EuclideanSpace ℝ k × (k → k → ℝ) → EuclideanSpace ℝ k :=
    fun p => mulVecE (Matrix.of p.2) p.1 with hGdef
  have hG : Continuous G := pb_continuous_mulVecE
  -- the bootstrap moment matrix and its inverse
  have hplim := pb_sxx_plim x ω hQ hx
  have hinv := cmt_plimMat_inv hplim hQdet
  have hY : TendstoInMeasure bootMeasure
      (fun m b => (Matrix.of.symm ((bootSxx x (s m) ω b)⁻¹) : k → k → ℝ)) atTop
      (fun _ => Matrix.of.symm Q⁻¹) :=
    (modes_tendstoInMeasure_matrix_iff (A' := fun _ => Q⁻¹)).2 hinv
  have hYm : ∀ m, AEMeasurable (fun b => (Matrix.of.symm ((bootSxx x (s m) ω b)⁻¹) :
      k → k → ℝ)) bootMeasure := fun m =>
    (boot_measurable_of_row (s m) (fun J => (Matrix.of.symm ((Matrix.of fun a c =>
      ((s m : ℝ) + 1)⁻¹ • ∑ j, x (J j) ω a * x (J j) ω c)⁻¹) : k → k → ℝ))
      fun b => rfl).aemeasurable
  -- the bootstrap CLT for the scores
  have hX := clt_core (s := s) (fun m => olsScore y x (s m) ω) hΩ hmax
  have hS := hX.continuous_comp_prodMk_of_tendstoInMeasure_const hG hY hYm
  -- the limit law
  have hΩpsd : Ωs.PosSemidef :=
    lindv_posSemidef_of_tendsto (fun m => clt_scov_posSemidef (s m) _) hΩ
  have hGQ : (fun z => G (id z, Matrix.of.symm Q⁻¹)) = mulVecE Q⁻¹ := by
    funext z
    simp [G]
  have hlaw : (multivariateGaussian 0 Ωs).map (fun z => G (id z, Matrix.of.symm Q⁻¹)) =
      multivariateGaussian 0 (Q⁻¹ * Ωs * Q⁻¹) := by
    rw [hGQ, slutsky_map_multivariateGaussian_mulVecE Q⁻¹ hΩpsd, Matrix.transpose_nonsing_inv,
      hQt]
  have hS' : TendstoInDistribution (fun m b => G ((fun m b => Real.sqrt ((s m : ℝ) + 1) •
      (bmean (s m) (olsScore y x (s m) ω) b - smean (s m) (olsScore y x (s m) ω))) m b,
        (Matrix.of.symm ((bootSxx x (s m) ω b)⁻¹) : k → k → ℝ))) atTop id
      (fun _ => bootMeasure) (multivariateGaussian 0 (Q⁻¹ * Ωs * Q⁻¹)) := by
    rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hS.forall_aemeasurable
      aemeasurable_id]
    intro f
    have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hS.forall_aemeasurable
      hS.aemeasurable_limit).1 hS f
    convert h using 2
    rw [← hlaw]
    simp only [id]
    rw [integral_map (φ := fun z => G (z, Matrix.of.symm Q⁻¹))
      (hG.comp (continuous_id.prodMk continuous_const)).aemeasurable
      f.continuous.aestronglyMeasurable]
  -- the difference vanishes when `Q̂*` is invertible
  have hdet : TendstoInMeasure bootMeasure (fun m b => (bootSxx x (s m) ω b).det) atTop
      (fun _ => Q.det) := by
    have hpi : TendstoInMeasure bootMeasure
        (fun m b => (Matrix.of.symm (bootSxx x (s m) ω b) : k → k → ℝ)) atTop
        (fun _ => Matrix.of.symm Q) :=
      (modes_tendstoInMeasure_matrix_iff (A' := fun _ => Q)).2 hplim
    have hc : Continuous fun A : k → k → ℝ => (Matrix.of A).det :=
      Continuous.matrix_det continuous_id
    exact theorem_6_6 hpi hc.continuousAt
  have hsxx : ∀ᶠ m in atTop, (sxx x (s m + 1) ω).det ≠ 0 :=
    ((Continuous.matrix_det continuous_id).tendsto Q |>.comp hQ).eventually_ne hQdet
  have hdiff : TendstoInMeasure bootMeasure ((fun m b => Real.sqrt ((s m : ℝ) + 1) •
      (bootOls y x (s m) ω b - olsB y x (s m + 1) ω)) - fun m b =>
        G ((fun m b => Real.sqrt ((s m : ℝ) + 1) •
          (bmean (s m) (olsScore y x (s m) ω) b - smean (s m) (olsScore y x (s m) ω))) m b,
          (Matrix.of.symm ((bootSxx x (s m) ω b)⁻¹) : k → k → ℝ))) atTop 0 := by
    intro ε hε
    have hd := hdet (ENNReal.ofReal |Q.det|) (by simpa using hQdet)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
      (Eventually.of_forall fun m => zero_le) ?_
    filter_upwards [hsxx] with m hm
    refine measure_mono fun b hb => ?_
    simp only [Set.mem_ofPred_eq] at hb ⊢
    by_contra hcon
    have hS0 : (bootSxx x (s m) ω b).det ≠ 0 := by
      intro h0
      apply hcon
      rw [h0, edist_dist, Real.dist_eq, zero_sub, abs_neg]
    have heq := pb_identity y x (s m) ω b hS0 hm
    simp only [Pi.sub_apply, G, Matrix.of.apply_symm_apply, heq, pb_mulVecE_smul, sub_self,
      Pi.zero_apply, edist_self] at hb
    exact absurd hb (not_le.mpr hε)
  have hmeas : ∀ m, AEMeasurable (fun b => Real.sqrt ((s m : ℝ) + 1) •
      (bootOls y x (s m) ω b - olsB y x (s m + 1) ω)) bootMeasure := fun m =>
    (boot_measurable_of_row (s m) (fun J => Real.sqrt ((s m : ℝ) + 1) •
      (mulVecE (Matrix.of fun a c => ((s m : ℝ) + 1)⁻¹ • ∑ j, x (J j) ω a * x (J j) ω c)⁻¹
        (((s m : ℝ) + 1)⁻¹ • ∑ j, y (J j) ω • x (J j) ω) - olsB y x (s m + 1) ω))
      fun b => rfl).aemeasurable
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ id hS' hdiff hmeas

/-! ### Theorem 10.18 -/

omit [Fintype k] [DecidableEq k] in
/-- Convergence in probability of a pair. -/
theorem pb_tendstoInMeasure_prodMk {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {P : Measure Ω} {f : ℕ → Ω → E} {g : ℕ → Ω → F} {f₀ : E} {g₀ : F}
    (hf : TendstoInMeasure P f atTop fun _ => f₀) (hg : TendstoInMeasure P g atTop fun _ => g₀) :
    TendstoInMeasure P (fun n ω => (f n ω, g n ω)) atTop fun _ => (f₀, g₀) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  have h := (hf ε hε).add (hg ε hε)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Prod.dist_eq, le_max_iff] at hω ⊢
  exact hω

/-- `(t^{−1/4})⁴ = t⁻¹` and `(t^{−1/4})² = t^{−1/2}`. -/
theorem pb_rpow_quarter {t : ℝ} (ht : 0 < t) :
    (t ^ (-(4 : ℝ)⁻¹)) ^ 4 = t⁻¹ ∧ (t ^ (-(4 : ℝ)⁻¹)) ^ 2 = (Real.sqrt t)⁻¹ := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
    exact Real.rpow_neg_one t
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]
    norm_num

omit [MeasurableSpace Ω] in
/-- `‖Xᵢêᵢ‖ ≤ ‖Xᵢeᵢ‖ + ‖Xᵢ‖²‖β̂ − β‖`. -/
theorem pb_norm_score_le (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (β : EuclideanSpace ℝ k) (i : Fin (n + 1)) :
    ‖olsScore y x n ω i‖ ≤ ‖olsG y x β i ω‖ + ‖x i ω‖ ^ 2 * ‖olsB y x (n + 1) ω - β‖ := by
  have h : olsScore y x n ω i =
      olsG y x β i ω - inner ℝ (x i ω) (olsB y x (n + 1) ω - β) • x i ω := by
    simp only [olsScore, olsG, olsErr, inner_sub_right]
    rw [← sub_smul]
    congr 1
    ring
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  gcongr
  rw [norm_smul, Real.norm_eq_abs]
  calc |inner ℝ (x i ω) (olsB y x (n + 1) ω - β)| * ‖x i ω‖
      ≤ (‖x i ω‖ * ‖olsB y x (n + 1) ω - β‖) * ‖x i ω‖ := by
        gcongr
        exact abs_real_inner_le_norm _ _
    _ = ‖x i ω‖ ^ 2 * ‖olsB y x (n + 1) ω - β‖ := by ring

omit [MeasurableSpace Ω] in
/-- The sample covariance of the scores is the HC0 middle matrix `Ω̂ = n⁻¹ Σ XᵢXᵢ'êᵢ²` (Chapter
7's `omegaHat`) when `Q̂` is invertible. -/
theorem pb_scov_score (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (hdet : (sxx x (n + 1) ω).det ≠ 0) :
    scov n (olsScore y x n ω) = omegaHat y x (n + 1) ω := by
  have h0 := pb_smean_score y x n ω hdet
  ext a c
  have ha : smean n (fun i => olsScore y x n ω i a) = 0 := by
    rw [mom_smean_real, ← clt_smean_apply, h0]
    rfl
  rw [clt_scov_apply, ha, zero_mul, sub_zero, mom_smean_real, omegaHat, sHat, Matrix.of_apply,
    Finset.sum_range]
  simp only [olsScore, PiLp.smul_apply, smul_eq_mul]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

omit [MeasurableSpace Ω] in
/-- Theorem 10.18, the conditional step: along a sample on which `Q̂ → Q > 0`, `Ω̂ → Ω`,
`n^{−1/2} max‖Xᵢeᵢ‖ → 0`, `n^{−1/4} max‖Xᵢ‖ → 0` and `β̂ → β`, the conclusion of `pb_core`
holds. -/
theorem pb_core_of_limits (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (ω : Ω)
    {s : ℕ → ℕ} {Q Ωs : Matrix k k ℝ} {β : EuclideanSpace ℝ k} (hQdet : Q.det ≠ 0)
    (hQt : Qᵀ = Q) (hQs : Tendsto (fun m => sxx x (s m + 1) ω) atTop (𝓝 Q))
    (hΩs : Tendsto (fun m => omegaHat y x (s m + 1) ω) atTop (𝓝 Ωs))
    (hgs : Tendsto (fun m => (Real.sqrt ((s m : ℝ) + 1))⁻¹ *
      maxNorm (olsG y x β) (s m + 1) ω) atTop (𝓝 0))
    (hxs : Tendsto (fun m => ((s m : ℝ) + 1) ^ (-(4 : ℝ)⁻¹) * maxNorm x (s m + 1) ω) atTop
      (𝓝 0))
    (hbs : Tendsto (fun m => olsB y x (s m + 1) ω) atTop (𝓝 β)) :
    TendstoInDistribution (fun m b => Real.sqrt ((s m : ℝ) + 1) •
        (bootOls y x (s m) ω b - olsB y x (s m + 1) ω)) atTop id (fun _ => bootMeasure)
      (multivariateGaussian 0 (Q⁻¹ * Ωs * Q⁻¹)) := by
  have hdet : ∀ᶠ m in atTop, (sxx x (s m + 1) ω).det ≠ 0 :=
    ((Continuous.matrix_det continuous_id).tendsto _ |>.comp hQs).eventually_ne hQdet
  have hΩ' : Tendsto (fun m => scov (s m) (olsScore y x (s m) ω)) atTop (𝓝 Ωs) :=
    hΩs.congr' (hdet.mono fun m hm => (pb_scov_score y x (s m) ω hm).symm)
  have hq : ∀ m, (((s m : ℝ) + 1) ^ (-(4 : ℝ)⁻¹) * maxNorm x (s m + 1) ω) ^ 4 =
      ((s m : ℝ) + 1)⁻¹ * maxNorm x (s m + 1) ω ^ 4 := fun m => by
    rw [mul_pow, (pb_rpow_quarter (by positivity : (0 : ℝ) < (s m : ℝ) + 1)).1]
  have hx' : Tendsto (fun m => ((s m : ℝ) + 1)⁻¹ * maxNorm x (s m + 1) ω ^ 4) atTop (𝓝 0) := by
    have := hxs.pow 4
    rw [zero_pow (by norm_num)] at this
    exact this.congr hq
  have hmax : ∀ ε > 0, ∀ᶠ m in atTop, ∀ i, ‖olsScore y x (s m) ω i -
      smean (s m) (olsScore y x (s m) ω)‖ < ε * Real.sqrt ((s m : ℝ) + 1) := by
    intro ε hε
    have hnb : Tendsto (fun m => ‖olsB y x (s m + 1) ω - β‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hbs
    have hprod : Tendsto (fun m => (((s m : ℝ) + 1) ^ (-(4 : ℝ)⁻¹) * maxNorm x (s m + 1) ω) ^ 2 *
        ‖olsB y x (s m + 1) ω - β‖) atTop (𝓝 0) := by
      have := (hxs.pow 2).mul hnb
      rwa [zero_pow (by norm_num), zero_mul] at this
    filter_upwards [hdet, (tendsto_order.1 hgs).2 _ (half_pos hε),
      (tendsto_order.1 hprod).2 _ (half_pos hε)] with m hm hm1 hm2 i
    have hr : 0 < Real.sqrt ((s m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [pb_smean_score y x (s m) ω hm, sub_zero]
    have hb := pb_norm_score_le y x (s m) ω β i
    have hgi : ‖olsG y x β i ω‖ ≤ maxNorm (olsG y x β) (s m + 1) ω :=
      maxbound_norm_le_maxNorm (olsG y x β) i.2 ω
    have hxi : ‖x i ω‖ ≤ maxNorm x (s m + 1) ω := maxbound_norm_le_maxNorm x i.2 ω
    have hsq := (pb_rpow_quarter (by positivity : (0 : ℝ) < (s m : ℝ) + 1)).2
    rw [mul_pow, hsq] at hm2
    rw [inv_mul_lt_iff₀ hr] at hm1
    set M := maxNorm x (s m + 1) ω
    set d := ‖olsB y x (s m + 1) ω - β‖
    have hd : 0 ≤ d := norm_nonneg _
    have hm2' : M ^ 2 * d < ε / 2 * Real.sqrt ((s m : ℝ) + 1) := by
      have h3 : (Real.sqrt ((s m : ℝ) + 1))⁻¹ * M ^ 2 * d * Real.sqrt ((s m : ℝ) + 1) =
          M ^ 2 * d := by
        field_simp
      have := mul_lt_mul_of_pos_right hm2 hr
      rwa [h3] at this
    have hx2 : ‖x i ω‖ ^ 2 * d ≤ M ^ 2 * d := by
      gcongr
    linarith
  exact pb_core y x ω hQs hQdet hQt hΩ' hmax hx'

omit [DecidableEq k] in
/-- The normalised bootstrap estimator is jointly measurable in (sample, draw). -/
theorem pb_measurable [DecidableEq k] {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t)) (n : ℕ) :
    Measurable (Function.uncurry fun ω b => Real.sqrt ((n : ℝ) + 1) •
      (bootOls y x n ω b - olsB y x (n + 1) ω)) := by
  refine boot_measurable_uncurry n (F := fun ω J => Real.sqrt ((n : ℝ) + 1) •
    (mulVecE (Matrix.of fun a c => ((n : ℝ) + 1)⁻¹ • ∑ j, x (J j) ω a * x (J j) ω c)⁻¹
      (((n : ℝ) + 1)⁻¹ • ∑ j, y (J j) ω • x (J j) ω) - olsB y x (n + 1) ω)) fun J => ?_
  have hM : Measurable fun ω => (Matrix.of fun a c => ((n : ℝ) + 1)⁻¹ •
      ∑ j, x (J j) ω a * x (J j) ω c : Matrix k k ℝ) := by
    refine Measurable.of_eval_matrix _ fun a c => ?_
    have hc : ∀ j, Measurable fun ω => x (J j) ω a * x (J j) ω c := fun j =>
      (((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).measurable.comp (hx _)).mul
        (((continuous_apply c).comp (PiLp.continuous_ofLp 2 _)).measurable.comp (hx _))
    exact measurable_const.smul (Finset.measurable_sum _ fun j _ => hc j)
  have hv : Measurable fun ω => ((n : ℝ) + 1)⁻¹ • ∑ j, y (J j) ω • x (J j) ω := by
    have h0 : Measurable fun ω => ∑ j, y (J j) ω • x (J j) ω :=
      Finset.measurable_sum (f := fun j ω => y (J j) ω • x (J j) ω) _
        fun j _ => (hy _).smul (hx _)
    exact h0.const_smul ((n : ℝ) + 1)⁻¹
  exact (((setup_measurable_mulVecE.comp ((setup_measurable_inv.comp hM).prodMk hv)).sub
    (setup_measurable_olsB hy hx (n + 1))).const_smul (Real.sqrt ((n : ℝ) + 1)))

/-- The controls of Theorem 10.18 converge in probability under Assumption 7.2 (Chapter 7's
`theorem_7_1`, `theorem_7_6`, `eq_7_2` and F4's `theorem_6_15_randomSample`). -/
theorem pb_controls {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (h : Assumption72 P y x) :
    TendstoInMeasure P (fun (n : ℕ) ω => ((fun a c => sxx x (n + 1) ω a c : k → k → ℝ),
      ((fun a c => omegaHat y x (n + 1) ω a c : k → k → ℝ),
      ((Real.sqrt ((n : ℝ) + 1))⁻¹ * maxNorm (olsG y x (projCoef P y x)) (n + 1) ω,
      (((n : ℝ) + 1) ^ (-(4 : ℝ)⁻¹) * maxNorm x (n + 1) ω, olsB y x (n + 1) ω))))) atTop
      (fun _ => ((fun a c => sigmaXX P x a c : k → k → ℝ),
        ((fun a c => smat P y x (projCoef P y x) a c : k → k → ℝ),
        ((0 : ℝ), ((0 : ℝ), projCoef P y x))))) := by
  set β := projCoef P y x
  have h1 := h.toAssumption71
  have cQ : TendstoInMeasure P (fun (n : ℕ) ω => (fun a c => sxx x (n + 1) ω a c :
      k → k → ℝ)) atTop (fun _ => fun a c => sigmaXX P x a c) :=
    modes_tendstoInMeasure_pi_iff.2 fun a => modes_tendstoInMeasure_pi_iff.2 fun c =>
      ((theorem_7_1 h1).1 a c).comp (tendsto_add_atTop_nat 1)
  have cΩ : TendstoInMeasure P (fun (n : ℕ) ω => (fun a c => omegaHat y x (n + 1) ω a c :
      k → k → ℝ)) atTop (fun _ => fun a c => smat P y x β a c) :=
    modes_tendstoInMeasure_pi_iff.2 fun a => modes_tendstoInMeasure_pi_iff.2 fun c =>
      ((theorem_7_6 h).1 a c).comp (tendsto_add_atTop_nat 1)
  have hgm : Measurable fun p : ℝ × EuclideanSpace ℝ k => (p.1 - inner ℝ p.2 β) • p.2 :=
    (measurable_fst.sub ((continuous_snd.inner continuous_const).measurable)).smul measurable_snd
  have hgS : RandomSample P (olsG y x β) := h.sample.comp hgm
  have hg2 : Integrable (fun ω => ‖olsG y x β 0 ω‖ ^ (2 : ℝ)) P := by
    have := (setup_g_memLp_two h β).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using this
  have cg : TendstoInMeasure P (fun (n : ℕ) ω => (Real.sqrt ((n : ℝ) + 1))⁻¹ *
      maxNorm (olsG y x β) (n + 1) ω) atTop (fun _ => 0) := by
    refine ((theorem_6_15_randomSample hgS two_pos hg2).comp
      (tendsto_add_atTop_nat 1)).congr_left fun n => ae_of_all _ fun ω => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    norm_num
  have hxS : RandomSample P x := h.sample.comp (f := Prod.snd) measurable_snd
  have hx4 : Integrable (fun ω => ‖x 0 ω‖ ^ (4 : ℝ)) P := by
    have := h.x_four.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using this
  have cx : TendstoInMeasure P (fun (n : ℕ) ω => ((n : ℝ) + 1) ^ (-(4 : ℝ)⁻¹) *
      maxNorm x (n + 1) ω) atTop (fun _ => 0) := by
    refine ((theorem_6_15_randomSample hxS (by norm_num : (0 : ℝ) < 4) hx4).comp
      (tendsto_add_atTop_nat 1)).congr_left fun n => ae_of_all _ fun ω => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have cb : TendstoInMeasure P (fun (n : ℕ) ω => olsB y x (n + 1) ω) atTop (fun _ => β) :=
    (eq_7_2 h1).comp (tendsto_add_atTop_nat 1)
  exact pb_tendstoInMeasure_prodMk cQ (pb_tendstoInMeasure_prodMk cΩ
    (pb_tendstoInMeasure_prodMk cg (pb_tendstoInMeasure_prodMk cx cb)))

omit [Fintype k] [DecidableEq k] in
/-- Convergence of matrices viewed as `k → k → ℝ`. -/
theorem pb_tendsto_matrix_of_pi {M : ℕ → Matrix k k ℝ} {Q : Matrix k k ℝ}
    (h : Tendsto (fun m => (fun a c => M m a c : k → k → ℝ)) atTop (𝓝 fun a c => Q a c)) :
    Tendsto M atTop (𝓝 Q) :=
  clt_tendsto_matrix_of_entries fun a c => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h a) c

/-- **Theorem 10.18** (Hansen, p. 294), first statement: under Assumption 7.2 the pairs bootstrap
least squares estimator satisfies `√n(β̂* − β̂) →d* N(0, V_β)`, `V_β = Q⁻¹ΩQ⁻¹`. (The display
prints `θ̂*`, `θ̂`; corrections.) -/
theorem theorem_10_18 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (h : Assumption72 P y x) :
    BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
        (bootOls y x n ω b - olsB y x (n + 1) ω))
      (multivariateGaussian 0 (avar P y x (projCoef P y x))) := by
  have hc := pb_controls h
  have hm := pb_measurable (k := k) h.toAssumption71.meas_y h.toAssumption71.meas_x
  refine boot_tendstoInDistr_of_control hm hc (Eventually.of_forall fun ω s _ hcs => ?_)
  have hQs : Tendsto (fun m => sxx x (s m + 1) ω) atTop (𝓝 (sigmaXX P x)) :=
    pb_tendsto_matrix_of_pi hcs.fst_nhds
  have h2 := hcs.snd_nhds
  have hΩs : Tendsto (fun m => omegaHat y x (s m + 1) ω) atTop
      (𝓝 (smat P y x (projCoef P y x))) := pb_tendsto_matrix_of_pi h2.fst_nhds
  have h3 := h2.snd_nhds
  have h4 := h3.snd_nhds
  exact pb_core_of_limits y x ω h.posDef.det_pos.ne' (ols_sigmaXX_transpose P x) hQs hΩs
    h3.fst_nhds h4.fst_nhds h4.snd_nhds

end Hansen.Resampling

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Bootstrap consistency (Hansen §§10.12, 10.31, Theorems 10.2, 10.3, 10.20, pp. 271–272, 298–299)

* **Theorem 10.20** (Marcinkiewicz WLLN, `theorem_10_20`): if `uᵢ` are uniformly integrable then
  `n⁻ʳ Σ |uᵢ|ʳ →p 0` for every `r > 1`. Hansen assumes independence as well; the proof (the event
  `maxᵢ |uᵢ| ≥ εn` has probability at most `ε⁻¹ supᵢ E[|uᵢ|1{|uᵢ| ≥ εn}]`, and on its complement
  `n⁻ʳ Σ |uᵢ|ʳ ≤ εʳ⁻¹ n⁻¹ Σ |uᵢ|`) does not use it.
* **Theorem 10.3** (bootstrap CMT, `theorem_10_3`): `Z*ₙ →p* c` and `g` continuous at `c` give
  `g(Z*ₙ) →p* g(c)`.
* **Theorem 10.2** (bootstrap WLLN, `theorem_10_2`): if `‖Yᵢ‖` are uniformly integrable then
  `Ȳ* − Ȳ →p* 0`, by Markov's inequality, (10.13) and Theorem 10.20 with `r = 2`
  (`cons_boot_mse`).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.Asymptotics
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Domination: if `0 ≤ fₙ ≤ gₙ` and `gₙ →p 0` then `fₙ →p 0`. -/
theorem cons_tendstoInMeasure_of_le {P : Measure Ω} {f g : ℕ → Ω → ℝ}
    (hf : ∀ n ω, 0 ≤ f n ω) (hle : ∀ n ω, f n ω ≤ g n ω)
    (hg : TendstoInMeasure P g atTop fun _ => 0) : TendstoInMeasure P f atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_dist] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg ε hε) (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  rw [abs_of_nonneg (hf n ω)] at hω
  exact hω.trans ((hle n ω).trans (le_abs_self _))

/-- **Theorem 10.3** (Bootstrap continuous mapping theorem; Hansen, p. 272): if `Z*ₙ →p* c` and
`g` is continuous at `c`, then `g(Z*ₙ) →p* g(c)`. -/
theorem theorem_10_3 {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {P : Measure Ω}
    {Z : ℕ → Ω → BootSpace → E} {c : E} (hZ : BootTendstoInProb P Z fun _ => c) {g : E → F}
    (hg : ContinuousAt g c) : BootTendstoInProb P (fun n ω b => g (Z n ω b)) fun _ => g c := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hg ε hε
  refine cons_tendstoInMeasure_of_le (fun n ω => measureReal_nonneg) (fun n ω => ?_)
    (hZ (δ / 2) (half_pos hδ))
  refine measureReal_mono (fun b hb => ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hb ⊢
  by_contra hcon
  have h1 : dist (Z n ω b) c < δ := lt_of_le_of_lt (not_lt.mp hcon) (half_lt_self hδ)
  exact absurd (hδε h1) (not_lt.mpr hb.le)

/-- Uniform integrability bounds the first absolute moments. -/
theorem cons_integral_abs_le {P : Measure Ω} [IsProbabilityMeasure P] {u : Ω → ℝ}
    (hm : Measurable u) (hint : Integrable u P) {M : ℝ}
    (hM : ∫ ω, {ω | M < |u ω|}.indicator (fun ω => |u ω|) ω ∂P ≤ 1) :
    ∫ ω, |u ω| ∂P ≤ |M| + 1 := by
  have hind : Integrable (fun ω => {ω | M < |u ω|}.indicator (fun ω => |u ω|) ω) P :=
    hint.abs.indicator (measurableSet_lt measurable_const (continuous_abs.measurable.comp hm))
  calc ∫ ω, |u ω| ∂P ≤ ∫ ω, (|M| + {ω | M < |u ω|}.indicator (fun ω => |u ω|) ω) ∂P := by
        refine integral_mono hint.abs ((integrable_const _).add hind) fun ω => ?_
        by_cases h : M < |u ω|
        · simp [Set.indicator_of_mem (show ω ∈ {ω | M < |u ω|} from h)]
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | M < |u ω|} from h)]
          linarith [le_abs_self M, not_lt.mp h]
    _ = |M| + ∫ ω, {ω | M < |u ω|}.indicator (fun ω => |u ω|) ω ∂P := by
        rw [integral_add (integrable_const _) hind, integral_const, probReal_univ, one_smul]
    _ ≤ |M| + 1 := by linarith

/-- **Theorem 10.20** (Marcinkiewicz WLLN; Hansen, p. 298): if the `uᵢ` are uniformly integrable
(`supᵢ E[|uᵢ|1{|uᵢ| > M}] → 0`), then `n⁻ʳ Σᵢ₌₁ⁿ |uᵢ|ʳ →p 0` for every `r > 1`. (Independence,
assumed in the book, is not needed.) -/
theorem theorem_10_20 {P : Measure Ω} [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (u i)) (hint : ∀ i, Integrable (u i) P)
    (hUI : ∀ ε > 0, ∃ M, ∀ i, ∫ ω, {ω | M < |u i ω|}.indicator (fun ω => |u i ω|) ω ∂P ≤ ε)
    {r : ℝ} (hr : 1 < r) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) ^ (-r) * ∑ i ∈ range n, |u i ω| ^ r) atTop
      (fun _ => 0) := by
  obtain ⟨M1, hM1⟩ := hUI 1 one_pos
  set C := |M1| + 1 with hCdef
  have hC0 : 0 < C := by positivity
  have hC : ∀ i, ∫ ω, |u i ω| ∂P ≤ C := fun i => cons_integral_abs_le (hm i) (hint i) (hM1 i)
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro δ hδ
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha measureReal_nonneg, fun η hη => ?_⟩
  set K := 4 * C / η + 1 with hK
  have hK0 : 0 < K := by positivity
  have hr1 : 0 < r - 1 := by linarith
  set ε := (δ / (2 * K)) ^ (r - 1)⁻¹ with hεdef
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hεr : ε ^ (r - 1) = δ / (2 * K) := Real.rpow_inv_rpow (by positivity) hr1.ne'
  obtain ⟨M, hM⟩ := hUI (ε * η / 4) (by positivity)
  have hev : ∀ᶠ n : ℕ in atTop, max M 0 < ε * n ∧ 1 ≤ n := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt (max M 0 / ε)
    filter_upwards [eventually_ge_atTop (max N0 1)] with n hn
    refine ⟨?_, le_of_max_le_right hn⟩
    have h1 : (N0 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
    rw [div_lt_iff₀ hε0] at hN0
    nlinarith
  filter_upwards [hev] with n ⟨hnM, hn1⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set B : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, |u i ω| with hBdef
  have hsub : {ω | δ ≤ dist ((n : ℝ) ^ (-r) * ∑ i ∈ range n, |u i ω| ^ r) 0} ⊆
      {ω | K ≤ B ω} ∪ ⋃ i ∈ range n, {ω | ε * n ≤ |u i ω|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists,
      not_le] at hcon
    obtain ⟨hB, hu⟩ := hcon
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
    have hterm : ∀ i ∈ range n, |u i ω| ^ r ≤ (ε * n) ^ (r - 1) * |u i ω| := fun i hi => by
      have h0 : 0 ≤ |u i ω| := abs_nonneg _
      have h2 : |u i ω| ^ (r - 1) ≤ (ε * n) ^ (r - 1) :=
        Real.rpow_le_rpow h0 (hu i hi).le hr1.le
      calc |u i ω| ^ r = |u i ω| ^ (r - 1) * |u i ω| := by
            conv_lhs => rw [show r = (r - 1) + 1 by ring]
            rw [Real.rpow_add' h0 (by linarith), Real.rpow_one]
        _ ≤ (ε * n) ^ (r - 1) * |u i ω| := mul_le_mul_of_nonneg_right h2 h0
    have hsum : ∑ i ∈ range n, |u i ω| ^ r ≤ (ε * n) ^ (r - 1) * ∑ i ∈ range n, |u i ω| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hpow : (n : ℝ) ^ (-r) * (ε * n) ^ (r - 1) = ε ^ (r - 1) * (n : ℝ)⁻¹ := by
      rw [Real.mul_rpow hε0.le hnpos.le, mul_left_comm, ← Real.rpow_add hnpos,
        show -r + (r - 1) = -1 by ring, Real.rpow_neg_one]
    have hT : (n : ℝ) ^ (-r) * ∑ i ∈ range n, |u i ω| ^ r ≤ ε ^ (r - 1) * B ω := by
      calc (n : ℝ) ^ (-r) * ∑ i ∈ range n, |u i ω| ^ r
          ≤ (n : ℝ) ^ (-r) * ((ε * n) ^ (r - 1) * ∑ i ∈ range n, |u i ω|) := by
            gcongr
        _ = ε ^ (r - 1) * B ω := by
            rw [← mul_assoc, hpow, hBdef]
            ring
    have hpos : 0 ≤ (n : ℝ) ^ (-r) * ∑ i ∈ range n, |u i ω| ^ r := by positivity
    rw [abs_of_nonneg hpos] at hω
    have hB0 : 0 ≤ B ω := by positivity
    have hlt : ε ^ (r - 1) * B ω < δ := by
      rw [hεr]
      calc δ / (2 * K) * B ω ≤ δ / (2 * K) * K := by gcongr
        _ < δ := by field_simp; linarith
    linarith
  have hBint : Integrable B P :=
    (integrable_finsetSum _ fun i _ => (hint i).abs).const_mul _
  have hB : P.real {ω | K ≤ B ω} ≤ C / K := by
    rw [le_div_iff₀ hK0, mul_comm]
    have h := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => by positivity) hBint K
    refine h.trans ?_
    rw [hBdef, integral_const_mul, integral_finsetSum _ fun i _ => (hint i).abs]
    calc (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, |u i ω| ∂P ≤ (n : ℝ)⁻¹ * ∑ _i ∈ range n, C := by
          gcongr with i
          exact hC i
      _ = C := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul]
          field_simp
  have hU : ∀ i, P.real {ω | ε * n ≤ |u i ω|} ≤ η / (4 * n) := fun i => by
    set f : Ω → ℝ := fun ω => {ω | M < |u i ω|}.indicator (fun ω => |u i ω|) ω with hf
    have hfint : Integrable f P :=
      (hint i).abs.indicator
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm i)))
    have h := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => abs_nonneg _) ω) hfint
      (ε * n)
    have hss : {ω | ε * n ≤ |u i ω|} ⊆ {ω | ε * n ≤ f ω} := fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hMl : M < |u i ω| := lt_of_le_of_lt (le_max_left M 0) (lt_of_lt_of_le hnM hω)
      simp only [hf, Set.indicator_of_mem (show ω ∈ {ω | M < |u i ω|} from hMl)]
      exact hω
    have hεn : 0 < ε * n := by positivity
    rw [le_div_iff₀ (by positivity)]
    have h2 : ε * n * P.real {ω | ε * n ≤ |u i ω|} ≤ ε * η / 4 :=
      calc ε * n * P.real {ω | ε * n ≤ |u i ω|} ≤ ε * n * P.real {ω | ε * n ≤ f ω} := by
            exact mul_le_mul_of_nonneg_left (measureReal_mono hss (measure_ne_top _ _)) hεn.le
        _ ≤ ∫ ω, f ω ∂P := h
        _ ≤ ε * η / 4 := hM i
    have h3 : P.real {ω | ε * n ≤ |u i ω|} * (4 * n) * ε ≤ η * ε := by nlinarith
    exact le_of_mul_le_mul_right h3 hε0
  calc P.real {ω | δ ≤ dist ((n : ℝ) ^ (-r) * ∑ i ∈ range n, |u i ω| ^ r) 0}
      ≤ P.real ({ω | K ≤ B ω} ∪ ⋃ i ∈ range n, {ω | ε * n ≤ |u i ω|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ P.real {ω | K ≤ B ω} + ∑ i ∈ range n, P.real {ω | ε * n ≤ |u i ω|} :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))
    _ ≤ C / K + ∑ _i ∈ range n, η / (4 * n) := by
        gcongr with i
        exact hU i
    _ = C / K + η / 4 := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]
        field_simp
    _ < η := by
        have : C / K < η / 4 := by
          rw [div_lt_iff₀ hK0, hK]
          field_simp
          linarith
        linarith

/-- The bootstrap mean square error: `E*‖Ȳ* − Ȳ‖² ≤ n⁻² Σ ‖Yᵢ‖²` (from (10.13)). -/
theorem cons_boot_mse {κ : Type*} [Fintype κ] (n : ℕ) (y : Fin (n + 1) → EuclideanSpace ℝ κ) :
    ∫ b, ‖bmean n y b - smean n y‖ ^ 2 ∂bootMeasure ≤
      ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i, ‖y i‖ ^ 2) := by
  have hcoord : ∀ b a, (bmean n y b - smean n y) a =
      bmean n (fun i => y i a) b - smean n (fun i => y i a) := fun b a => by
    rw [PiLp.sub_apply, pb_bmean_apply, clt_smean_apply, mom_smean_real]
  have hint : ∀ a, Integrable (fun b => (bmean n (fun i => y i a) b -
      smean n (fun i => y i a)) ^ 2) bootMeasure := fun a =>
    boot_integrable_row n (fun J => (((n : ℝ) + 1)⁻¹ • ∑ k, y (J k) a -
      smean n (fun i => y i a)) ^ 2)
  simp_rw [EuclideanSpace.real_norm_sq_eq, hcoord]
  rw [integral_finsetSum _ fun a _ => hint a]
  have h1 : ∀ a, ∫ b, (bmean n (fun i => y i a) b - smean n (fun i => y i a)) ^ 2 ∂bootMeasure
      ≤ ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i, y i a ^ 2) := fun a => by
    have h := eq_10_13 n (fun i => y i a) (fun i => y i a)
    simp only [← sq] at h
    rw [h]
    have hv := pb_var_le n (fun i => y i a)
    simp only [← sq] at hv
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  calc ∑ a, ∫ b, (bmean n (fun i => y i a) b - smean n (fun i => y i a)) ^ 2 ∂bootMeasure
      ≤ ∑ a, ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i, y i a ^ 2) :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i, ∑ a, y i a ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]

/-- **Theorem 10.2** (Bootstrap WLLN; Hansen, p. 272, proof p. 299): if the `‖Yᵢ‖` are uniformly
integrable, then `Ȳ* − Ȳ →p* 0`. (Independence, assumed in the book, is not needed.) -/
theorem theorem_10_2 {κ : Type*} [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ κ} (hm : ∀ i, Measurable (Y i)) (hint : ∀ i, Integrable (Y i) P)
    (hUI : ∀ ε > 0, ∃ M, ∀ i, ∫ ω, {ω | M < ‖Y i ω‖}.indicator (fun ω => ‖Y i ω‖) ω ∂P ≤ ε) :
    BootTendstoInProb P (fun n ω b => bmean n (fun i : Fin (n + 1) => Y i ω) b -
      smean n (fun i : Fin (n + 1) => Y i ω)) fun _ => 0 := by
  intro ε hε
  have hM := theorem_10_20 (u := fun i ω => ‖Y i ω‖) (fun i => (hm i).norm)
    (fun i => (hint i).norm) (fun δ hδ => by simpa using hUI δ hδ) (r := 2) one_lt_two
  have hM' : TendstoInMeasure P (fun (n : ℕ) ω => (ε ^ 2)⁻¹ * (((n : ℝ) + 1)⁻¹ *
      (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), ‖Y i ω‖ ^ 2))) atTop fun _ => 0 := by
    have h1 := hM.comp (tendsto_add_atTop_nat 1)
    rw [tendstoInMeasure_iff_dist] at h1 ⊢
    intro δ hδ
    refine (h1 (ε ^ 2 * δ) (by positivity)).congr fun n => ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, Nat.cast_add, Nat.cast_one,
      Function.comp_apply]
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have heq : ((n : ℝ) + 1) ^ (-(2 : ℝ)) * ∑ i ∈ range (n + 1), |‖Y i ω‖| ^ (2 : ℝ) =
        ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), ‖Y i ω‖ ^ 2) := by
      rw [Real.rpow_neg hN.le, ← mul_assoc, ← mul_inv, Real.rpow_two, ← sq]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i => ‖Y i ω‖ ^ 2) (n + 1)]
      exact Finset.sum_congr rfl fun i _ => by rw [abs_norm, Real.rpow_two]
    set A := ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), ‖Y i ω‖ ^ 2) with hA
    have hA0 : 0 ≤ A := by positivity
    rw [heq, abs_of_nonneg hA0, abs_of_nonneg (mul_nonneg (by positivity) hA0),
      show (ε ^ 2)⁻¹ * A = A / ε ^ 2 by ring, le_div_iff₀ (by positivity : (0 : ℝ) < ε ^ 2),
      mul_comm δ]
  refine cons_tendstoInMeasure_of_le (fun n ω => measureReal_nonneg) (fun n ω => ?_) hM'
  set d : BootSpace → EuclideanSpace ℝ κ := fun b =>
    bmean n (fun i : Fin (n + 1) => Y i ω) b - smean n (fun i : Fin (n + 1) => Y i ω)
  have hdint : Integrable (fun b => ‖d b‖ ^ 2) bootMeasure :=
    boot_integrable_row n (fun J => ‖((n : ℝ) + 1)⁻¹ • ∑ k, Y (J k) ω -
      smean n (fun i : Fin (n + 1) => Y i ω)‖ ^ 2)
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun b => sq_nonneg ‖d b‖) hdint (ε ^ 2)
  have hsub : {b | ε < dist (d b) 0} ⊆ {b | ε ^ 2 ≤ ‖d b‖ ^ 2} := fun b hb => by
    simp only [Set.mem_ofPred_eq, dist_zero_right] at hb ⊢
    exact pow_le_pow_left₀ hε.le hb.le 2
  have hmse := cons_boot_mse n (fun i : Fin (n + 1) => Y i ω)
  rw [le_inv_mul_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)]
  calc ε ^ 2 * bootMeasure.real {b | ε < dist (d b) 0}
      ≤ ε ^ 2 * bootMeasure.real {b | ε ^ 2 ≤ ‖d b‖ ^ 2} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) (by positivity)
    _ ≤ ∫ b, ‖d b‖ ^ 2 ∂bootMeasure := hmk
    _ ≤ _ := hmse

end Hansen.Resampling

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exact coverage of percentile-type intervals (Hansen §§10.16–10.18, pp. 279–283)

Efron's transformation models: an unknown strictly increasing transformation `ψ` (an order
isomorphism of `ℝ`) makes the estimator pivotal.

* Percentile interval (p. 279): if `ψ(θ̂) − ψ(θ)` has a continuous law `H` symmetric about
  zero with quantiles `q_{α/2}`, `q_{1−α/2} = −q_{α/2}`, the interval
  `[ψ⁻¹(ψ(θ̂) + q_{α/2}), ψ⁻¹(ψ(θ̂) + q_{1−α/2})]` (the percentile interval, by quantile
  equivariance) has coverage exactly `1 − α` (`int_percentile_exact`).
* BC interval (10.21)–(10.27): the bootstrap law `G*(u) = Φ(ψ(u) − ψ(θ̂) + z₀)` has
  `G*(θ̂) = Φ(z₀)` (`int_bc_z0`, (10.27)) and `x(α)`-quantile `ψ⁻¹(ψ(θ̂) + z₀ + z_α)`
  (`int_bc_quantile`); under (10.21) the BC interval has coverage exactly `1 − α`
  (`int_bc_exact`).
* BCa interval (10.28)–(10.29): the `x(α)`-quantile of the bootstrap law is
  `ψ⁻¹((ψ(θ̂) + z_α + z₀)/(1 − a(z_α + z₀)))` (`int_bca_quantile`); under (10.28), the
  well-definedness condition `a(z_α + z₀) < 1` and `1 + aψ(θ) > 0`, the BCa interval has coverage
  exactly `1 − α` (`int_bca_exact`). The last condition is not stated in the book and is needed:
  if `1 + aψ(θ) < 0` the interval never covers `θ` (`int_bca_printed_false`,
  `int_bca_printed_false_instance`; corrections).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Econometrics.SamplingDistributions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `θ ∈ [ψ⁻¹(L), ψ⁻¹(U)]` iff `ψ(θ) ∈ [L, U]`. -/
theorem int_mem_iff (ψ : ℝ ≃o ℝ) (L U θ : ℝ) :
    (ψ.symm L ≤ θ ∧ θ ≤ ψ.symm U) ↔ (L ≤ ψ θ ∧ ψ θ ≤ U) := by
  rw [ψ.symm_apply_le, ψ.le_symm_apply]

/-- For an atomless probability law on `ℝ`, `μ[a, b] = μ(−∞, b] − μ(−∞, a]`. -/
theorem int_Icc_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hatom : ∀ x, μ {x} = 0) {a b : ℝ}
    (hab : a ≤ b) : μ.real (Set.Icc a b) = μ.real (Set.Iic b) - μ.real (Set.Iic a) := by
  have h1 : Set.Iic b = Set.Iio a ∪ Set.Icc a b := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    constructor
    · intro hx
      by_cases h : x < a
      · exact Or.inl h
      · exact Or.inr ⟨not_lt.mp h, hx⟩
    · rintro (h | h)
      · linarith
      · exact h.2
  have h2 : μ.real (Set.Iio a) = μ.real (Set.Iic a) := by
    rw [← Set.Iio_union_right, measureReal_union (by simp) (measurableSet_singleton a)]
    simp [Measure.real, hatom]
  have h3 : μ.real (Set.Iio a ∪ Set.Icc a b) = μ.real (Set.Iio a) + μ.real (Set.Icc a b) :=
    measureReal_union (Set.disjoint_left.mpr fun x hx hx' => absurd hx'.1 (not_le.mpr hx))
      measurableSet_Icc
  rw [← h1, h2] at h3
  linarith

/-- The standard normal probability of `[a, b]` is `Φ(b) − Φ(a)`. -/
theorem int_gauss_Icc {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Icc a b) = normCDF b - normCDF a := by
  rw [int_Icc_eq ncdf_singleton hab, normCDF, normCDF, cdf_eq_real, cdf_eq_real]

/-- The general exactness step: if `Z = ψ(θ̂) − ψ(θ) + c` then
`P[θ ∈ [ψ⁻¹(ψ(θ̂) + c + a), ψ⁻¹(ψ(θ̂) + c + b)]] = P[−b ≤ Z ≤ −a]`. -/
theorem int_coverage_eq {P : Measure Ω} (ψ : ℝ ≃o ℝ) (θhat : Ω → ℝ) (θ c a b : ℝ) :
    P.real {ω | ψ.symm (ψ (θhat ω) + c + a) ≤ θ ∧ θ ≤ ψ.symm (ψ (θhat ω) + c + b)} =
      P.real ((fun ω => ψ (θhat ω) - ψ θ + c) ⁻¹' Set.Icc (-b) (-a)) := by
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, int_mem_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Hansen, §10.16, p. 279: under a symmetric pivotal transformation model the percentile
interval has exact coverage. If the law `H` of `ψ(θ̂) − ψ(θ)` has no atoms and is symmetric
(`H(−x) = 1 − H(x)`), and `q = q_{α/2} ≤ 0` is its `α/2` quantile (so `q_{1−α/2} = −q`), then
`P[θ ∈ [ψ⁻¹(ψ(θ̂) + q_{α/2}), ψ⁻¹(ψ(θ̂) + q_{1−α/2})]] = 1 − α`. -/
theorem int_percentile_exact {P : Measure Ω} [IsProbabilityMeasure P] (ψ : ℝ ≃o ℝ)
    {θhat : Ω → ℝ} (hm : Measurable θhat) (θ : ℝ) {q α : ℝ} (hq : q ≤ 0)
    (hatom : ∀ x, (P.map fun ω => ψ (θhat ω) - ψ θ + 0) {x} = 0)
    (hsymm : ∀ x, (P.map fun ω => ψ (θhat ω) - ψ θ + 0).real (Set.Iic (-x)) =
      1 - (P.map fun ω => ψ (θhat ω) - ψ θ + 0).real (Set.Iic x))
    (hH : (P.map fun ω => ψ (θhat ω) - ψ θ + 0).real (Set.Iic q) = α / 2) :
    P.real {ω | ψ.symm (ψ (θhat ω) + 0 + q) ≤ θ ∧ θ ≤ ψ.symm (ψ (θhat ω) + 0 + -q)} =
      1 - α := by
  have hZ : Measurable fun ω => ψ (θhat ω) - ψ θ + 0 :=
    ((ψ.monotone.measurable.comp hm).sub measurable_const).add measurable_const
  rw [int_coverage_eq, neg_neg, ← map_measureReal_apply hZ measurableSet_Icc,
    int_Icc_eq hatom (by linarith), hsymm, hH]
  ring

/-- **(10.27)** (Hansen, p. 280): under (10.26) the bootstrap distribution function is
`G*(u) = Φ(ψ(u) − ψ(θ̂) + z₀)`, so `P*[θ̂* ≤ θ̂] = Φ(z₀)` and `z₀ = Φ⁻¹(P*[θ̂* ≤ θ̂])`. -/
theorem int_bc_z0 (ψ : ℝ ≃o ℝ) (θhat z₀ : ℝ) :
    normCDF (ψ θhat - ψ θhat + z₀) = normCDF z₀ := by
  rw [sub_self, zero_add]

/-- Hansen, p. 280: under (10.26) the point `ψ⁻¹(ψ(θ̂) + z₀ + z_α)` is the `x(α)` bootstrap
quantile, `x(α) = Φ(z_α + 2z₀)` (10.24), and it is the only point where `G*` equals `x(α)`. -/
theorem int_bc_quantile (ψ : ℝ ≃o ℝ) (θhat z₀ zα u : ℝ) :
    (normCDF (ψ (ψ.symm (ψ θhat + z₀ + zα)) - ψ θhat + z₀) = normCDF (zα + 2 * z₀)) ∧
      (normCDF (ψ u - ψ θhat + z₀) = normCDF (zα + 2 * z₀) ↔
        u = ψ.symm (ψ θhat + z₀ + zα)) := by
  refine ⟨by rw [OrderIso.apply_symm_apply]; ring_nf, ?_⟩
  rw [ncdf_strictMono.injective.eq_iff, ψ.eq_symm_apply]
  constructor <;> intro h <;> linarith

/-- **The BC interval is exact** (Hansen, (10.21)–(10.27), pp. 280–281): if
`Z = ψ(θ̂) − ψ(θ) + z₀ ∼ N(0, 1)` and `Φ(z_{α/2}) = α/2`, `Φ(z_{1−α/2}) = 1 − α/2`, then
`C^bc = [ψ⁻¹(ψ(θ̂) + z₀ + z_{α/2}), ψ⁻¹(ψ(θ̂) + z₀ + z_{1−α/2})]` covers `θ` with probability
exactly `1 − α`. -/
theorem int_bc_exact {P : Measure Ω} [IsProbabilityMeasure P] (ψ : ℝ ≃o ℝ) {θhat : Ω → ℝ}
    (hm : Measurable θhat) (θ z₀ : ℝ)
    (hZ : P.map (fun ω => ψ (θhat ω) - ψ θ + z₀) = gaussianReal 0 1) {α zl zu : ℝ}
    (hlu : zl ≤ zu) (hl : normCDF zl = α / 2) (hu : normCDF zu = 1 - α / 2) :
    P.real {ω | ψ.symm (ψ (θhat ω) + z₀ + zl) ≤ θ ∧ θ ≤ ψ.symm (ψ (θhat ω) + z₀ + zu)} =
      1 - α := by
  have hZm : Measurable fun ω => ψ (θhat ω) - ψ θ + z₀ :=
    ((ψ.monotone.measurable.comp hm).sub measurable_const).add measurable_const
  rw [int_coverage_eq, ← map_measureReal_apply hZm measurableSet_Icc, hZ,
    int_gauss_Icc (by linarith), ncdf_neg, ncdf_neg, hl, hu]
  ring

/-- The BCa adjustment `x(α) = Φ(z₀ + (z_α + z₀)/(1 − a(z_α + z₀)))` (Hansen, p. 282). -/
noncomputable def bcaLevel (a z₀ zα : ℝ) : ℝ := normCDF (z₀ + (zα + z₀) / (1 - a * (zα + z₀)))

/-- **(10.29)** (Hansen, p. 282): under (10.28) the bootstrap distribution function is
`G*(u) = Φ((ψ(u) − ψ(θ̂))/(1 + aψ(θ̂)) + z₀)`, and `ψ⁻¹((ψ(θ̂) + z_α + z₀)/(1 − a(z_α + z₀)))` is
its `x(α)` quantile (when `1 + aψ(θ̂) ≠ 0` and the BCa condition `a(z_α + z₀) ≠ 1` hold). -/
theorem int_bca_quantile (ψ : ℝ ≃o ℝ) (θhat a z₀ zα : ℝ) (h1 : 1 + a * ψ θhat ≠ 0)
    (hD : 1 - a * (zα + z₀) ≠ 0) :
    normCDF ((ψ (ψ.symm ((ψ θhat + zα + z₀) / (1 - a * (zα + z₀)))) - ψ θhat) /
      (1 + a * ψ θhat) + z₀) = bcaLevel a z₀ zα := by
  have h1' : 1 + ψ θhat * a ≠ 0 := by rwa [mul_comm] at h1
  have hD' : 1 - a * zα - a * z₀ ≠ 0 := by rwa [mul_add, ← sub_sub] at hD
  rw [OrderIso.apply_symm_apply, bcaLevel]
  congr 1
  have key : ((ψ θhat + zα + z₀) / (1 - a * (zα + z₀)) - ψ θhat) / (1 + a * ψ θhat) =
      (zα + z₀) / (1 - a * (zα + z₀)) := by
    rw [div_eq_div_iff h1 hD, sub_mul, div_mul_cancel₀ _ hD]
    ring
  rw [key, add_comm]

/-- The BCa event in terms of `Z = (ψ(θ̂) − ψ(θ))/(1 + aψ(θ)) + z₀`: when `1 + aψ(θ) > 0` and
both BCa denominators are positive, `θ ∈ C^bca` iff `−z_{1−α/2} ≤ Z ≤ −z_{α/2}`. -/
theorem int_bca_mem_iff (ψ : ℝ ≃o ℝ) (θhat θ a z₀ zl zu : ℝ) (hθ : 0 < 1 + a * ψ θ)
    (hl : 0 < 1 - a * (zl + z₀)) (hu : 0 < 1 - a * (zu + z₀)) :
    (ψ.symm ((ψ θhat + zl + z₀) / (1 - a * (zl + z₀))) ≤ θ ∧
        θ ≤ ψ.symm ((ψ θhat + zu + z₀) / (1 - a * (zu + z₀)))) ↔
      (-zu ≤ (ψ θhat - ψ θ) / (1 + a * ψ θ) + z₀ ∧
        (ψ θhat - ψ θ) / (1 + a * ψ θ) + z₀ ≤ -zl) := by
  have e1 : ψ.symm ((ψ θhat + zl + z₀) / (1 - a * (zl + z₀))) ≤ θ ↔
      (ψ θhat - ψ θ) / (1 + a * ψ θ) + z₀ ≤ -zl := by
    rw [ψ.symm_apply_le, div_le_iff₀ hl, ← sub_nonneg,
      show ψ θ * (1 - a * (zl + z₀)) - (ψ θhat + zl + z₀) =
        (-zl - z₀) * (1 + a * ψ θ) - (ψ θhat - ψ θ) by ring, sub_nonneg, ← div_le_iff₀ hθ]
    constructor <;> intro h <;> linarith
  have e2 : θ ≤ ψ.symm ((ψ θhat + zu + z₀) / (1 - a * (zu + z₀))) ↔
      -zu ≤ (ψ θhat - ψ θ) / (1 + a * ψ θ) + z₀ := by
    rw [ψ.le_symm_apply, le_div_iff₀ hu, ← sub_nonneg,
      show ψ θhat + zu + z₀ - ψ θ * (1 - a * (zu + z₀)) =
        (ψ θhat - ψ θ) - (-zu - z₀) * (1 + a * ψ θ) by ring, sub_nonneg, ← le_div_iff₀ hθ]
    constructor <;> intro h <;> linarith
  rw [e1, e2, and_comm]

/-- **The BCa interval is exact** (Hansen, (10.28)–(10.29), pp. 282–283), corrected: if
`Z = (ψ(θ̂) − ψ(θ))/(1 + aψ(θ)) + z₀ ∼ N(0, 1)` with `a` known, `1 + aψ(θ) > 0`, the BCa
condition `a(z_α + z₀) < 1` holds at `α/2` and `1 − α/2`, and `Φ(z_{α/2}) = α/2`,
`Φ(z_{1−α/2}) = 1 − α/2`, then the BCa interval has coverage exactly `1 − α`. -/
theorem int_bca_exact {P : Measure Ω} [IsProbabilityMeasure P] (ψ : ℝ ≃o ℝ) {θhat : Ω → ℝ}
    (hm : Measurable θhat) (θ a z₀ : ℝ) (hθ : 0 < 1 + a * ψ θ)
    (hZ : P.map (fun ω => (ψ (θhat ω) - ψ θ) / (1 + a * ψ θ) + z₀) = gaussianReal 0 1)
    {α zl zu : ℝ} (hlu : zl ≤ zu) (hDl : 0 < 1 - a * (zl + z₀)) (hDu : 0 < 1 - a * (zu + z₀))
    (hl : normCDF zl = α / 2) (hu : normCDF zu = 1 - α / 2) :
    P.real {ω | ψ.symm ((ψ (θhat ω) + zl + z₀) / (1 - a * (zl + z₀))) ≤ θ ∧
      θ ≤ ψ.symm ((ψ (θhat ω) + zu + z₀) / (1 - a * (zu + z₀)))} = 1 - α := by
  have hZm : Measurable fun ω => (ψ (θhat ω) - ψ θ) / (1 + a * ψ θ) + z₀ :=
    (((ψ.monotone.measurable.comp hm).sub measurable_const).div_const _).add measurable_const
  have hset : {ω | ψ.symm ((ψ (θhat ω) + zl + z₀) / (1 - a * (zl + z₀))) ≤ θ ∧
      θ ≤ ψ.symm ((ψ (θhat ω) + zu + z₀) / (1 - a * (zu + z₀)))} =
      (fun ω => (ψ (θhat ω) - ψ θ) / (1 + a * ψ θ) + z₀) ⁻¹' Set.Icc (-zu) (-zl) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    exact int_bca_mem_iff ψ (θhat ω) θ a z₀ zl zu hθ hDl hDu
  rw [hset, ← map_measureReal_apply hZm measurableSet_Icc, hZ, int_gauss_Icc (by linarith),
    ncdf_neg, ncdf_neg, hl, hu]
  ring

/-- The BCa exactness claim fails without `1 + aψ(θ) > 0` (Hansen, p. 282, as printed): if
`1 + aψ(θ) < 0` (with the BCa denominators positive and `z_{α/2} < z_{1−α/2}`), the BCa interval
never contains `θ`, whatever the value of `θ̂`. -/
theorem int_bca_printed_false (ψ : ℝ ≃o ℝ) (θhat θ a z₀ zl zu : ℝ) (hθ : 1 + a * ψ θ < 0)
    (hl : 0 < 1 - a * (zl + z₀)) (hu : 0 < 1 - a * (zu + z₀)) (hlu : zl < zu) :
    ¬ (ψ.symm ((ψ θhat + zl + z₀) / (1 - a * (zl + z₀))) ≤ θ ∧
        θ ≤ ψ.symm ((ψ θhat + zu + z₀) / (1 - a * (zu + z₀)))) := by
  rw [int_mem_iff, div_le_iff₀ hl, le_div_iff₀ hu]
  rintro ⟨h1, h2⟩
  nlinarith

/-- An instance of `int_bca_printed_false` (`ψ = id`, `a = −1`, `θ = 2`, `z₀ = 2`,
`z_{α/2} = −2 < z_{1−α/2} = 2`): the BCa conditions hold, the printed coverage
`Φ(2) − Φ(−2)` is positive, and the interval never covers `θ`. -/
theorem int_bca_printed_false_instance (θhat : ℝ) :
    0 < 1 - (-1) * ((-2 : ℝ) + 2) ∧ 0 < 1 - (-1) * ((2 : ℝ) + 2) ∧
      1 + (-1) * (OrderIso.refl ℝ) 2 < 0 ∧ 0 < normCDF 2 - normCDF (-2) ∧
      ¬ ((OrderIso.refl ℝ).symm (((OrderIso.refl ℝ) θhat + -2 + 2) / (1 - (-1) * (-2 + 2))) ≤ 2 ∧
        (2 : ℝ) ≤ (OrderIso.refl ℝ).symm (((OrderIso.refl ℝ) θhat + 2 + 2) /
          (1 - (-1) * (2 + 2)))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, sub_pos.mpr (ncdf_strictMono (by norm_num)),
    int_bca_printed_false _ θhat 2 (-1) 2 (-2) 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

end Hansen.Resampling

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Chapter 10 and the simulation estimators (Hansen §§10.7–10.8, 10.32, pp. 265–304)

* (10.7): the simulation bootstrap variance `V̂^boot = (B − 1)⁻¹ Σ (θ̂*_b − θ̄*)(θ̂*_b − θ̄*)'`
  (`bootVar`); sample quantiles of the `B` bootstrap draws (`IsSampleQuantile`), their
  equivariance under increasing transformations (`ex_quantile_strictMono`), hence the percentile
  interval (10.8) is transformation-respecting (p. 267).
* Exercise 10.1 (`exercise_10_1`), 10.2 (`exercise_10_2`), 10.4 (`exercise_10_4`), 10.5
  (`exercise_10_5`; as printed false for `c < 0`: `exercise_10_5_printed_false`), 10.6
  (`exercise_10_6`), 10.11 (`exercise_10_11`), 10.12 (`exercise_10_12`), 10.13
  (`exercise_10_13`, which also shows that the percentile-t interval is translation preserving,
  contrary to p. 284).
-/

namespace Hansen.Resampling

open Matrix Finset Hayashi.FiniteSampleOLS

variable {k : Type*} [Fintype k]

/-! ### Jackknife and bootstrap variances of linear functions -/

omit [Fintype k] in
/-- Hansen, Exercise 10.1, p. 301: the jackknife variance of the `r`-th sample moment
`μ̂ᵣ = n⁻¹ Σ Yᵢʳ` is `(n(n − 1))⁻¹ Σ (μ̂ᵣ − Yᵢʳ)²` (it is the jackknife of a sample mean,
(10.3)). -/
theorem exercise_10_1 {n : ℕ} (hn : n ≠ 0) (Y : Fin (n + 1) → ℝ) (r : ℕ) :
    jackVar n (looMean n fun i (_ : Unit) => Y i ^ r) () () =
      (((n : ℝ) + 1) * n)⁻¹ * ∑ i, (((n : ℝ) + 1)⁻¹ * ∑ j, Y j ^ r - Y i ^ r) ^ 2 := by
  rw [eq_10_3 hn]
  simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, Pi.sub_apply, jackMean,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sq]

/-- `(Cv)(Cw)' = C(vw')C'`. -/
theorem ex_vecMulVec_mulVec {q : Type*} (C : Matrix q k ℝ) (v w : k → ℝ) :
    vecMulVec (C *ᵥ v) (C *ᵥ w) = C * vecMulVec v w * Cᵀ := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- Hansen, Exercise 10.2, p. 301: the jackknife variance of `θ̂ = a + Cβ̂` is
`C V̂^jack_β C'`. -/
theorem exercise_10_2 {q : Type*} (n : ℕ) (β : Fin (n + 1) → k → ℝ)
    (a : q → ℝ) (C : Matrix q k ℝ) :
    jackVar n (fun i => a + C *ᵥ β i) = C * jackVar n β * Cᵀ := by
  have hmean : jackMean n (fun i => a + C *ᵥ β i) = a + C *ᵥ jackMean n β := by
    simp only [jackMean, Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
      smul_add, ← Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), one_smul]
  simp only [jackVar, hmean, add_sub_add_left_eq_sub, ← Matrix.mulVec_sub, ex_vecMulVec_mulVec]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]

/-- **(10.7)** (Hansen, p. 265): the bootstrap estimator of variance from `B` bootstrap draws,
`V̂^boot = (B − 1)⁻¹ Σ_b (θ̂*(b) − θ̄*)(θ̂*(b) − θ̄*)'`, `θ̄* = B⁻¹ Σ_b θ̂*(b)`. -/
noncomputable def bootVar {B : Type*} [Fintype B] (θ : B → k → ℝ) : Matrix k k ℝ :=
  ((Fintype.card B : ℝ) - 1)⁻¹ • ∑ b, vecMulVec (θ b - (Fintype.card B : ℝ)⁻¹ • ∑ c, θ c)
    (θ b - (Fintype.card B : ℝ)⁻¹ • ∑ c, θ c)

/-- Hansen, Exercise 10.4, p. 301: the bootstrap variance of `θ̂ = a + Cβ̂` is
`C V̂^boot_β C'`. -/
theorem exercise_10_4 {q B : Type*} [Fintype B] (β : B → k → ℝ)
    (a : q → ℝ) (C : Matrix q k ℝ) :
    bootVar (fun b => a + C *ᵥ β b) = C * bootVar β * Cᵀ := by
  by_cases hB : (Fintype.card B : ℝ) = 0
  · have : IsEmpty B := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hB)
    simp [bootVar]
  have hmean : (Fintype.card B : ℝ)⁻¹ • ∑ c, (a + C *ᵥ β c) =
      a + C *ᵥ ((Fintype.card B : ℝ)⁻¹ • ∑ c, β c) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, smul_add,
      ← Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hB, one_smul]
  simp only [bootVar, hmean, add_sub_add_left_eq_sub, ← Matrix.mulVec_sub, ex_vecMulVec_mulVec]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]

/-! ### Sample quantiles and the percentile interval -/

/-- A sample `α`-quantile of the `B` bootstrap draws `x_b`: at least `αB` draws are `≤ q` and at
most `αB` draws are `< q` (Hansen, p. 267, "the number such that `nα` bootstrap estimates are
smaller than `q*_α`"). -/
def IsSampleQuantile {B : Type*} [Fintype B] (x : B → ℝ) (α q : ℝ) : Prop :=
  α * Fintype.card B ≤ (univ.filter fun b => x b ≤ q).card ∧
    ((univ.filter fun b => x b < q).card : ℝ) ≤ α * Fintype.card B

/-- Hansen, p. 267 (quantile equivariance): for a strictly increasing `g`, `g(q)` is an
`α`-quantile of `g(x_b)` whenever `q` is an `α`-quantile of `x_b`; hence the percentile interval
is transformation-respecting. -/
theorem ex_quantile_strictMono {B : Type*} [Fintype B] {x : B → ℝ} {α q : ℝ}
    (h : IsSampleQuantile x α q) {g : ℝ → ℝ} (hg : StrictMono g) :
    IsSampleQuantile (fun b => g (x b)) α (g q) := by
  simp only [IsSampleQuantile, hg.le_iff_le, hg.lt_iff_lt]
  exact h

/-- Hansen, Exercise 10.5, p. 301: if the percentile interval for `β` is `[L, U]` (sample
quantiles of the draws `β̂*_b`), then for `c > 0` the percentile interval for `a + cβ` is
`[a + cL, a + cU]`. -/
theorem exercise_10_5 {B : Type*} [Fintype B] {x : B → ℝ} {α L U : ℝ}
    (hL : IsSampleQuantile x (α / 2) L) (hU : IsSampleQuantile x (1 - α / 2) U) (a : ℝ) {c : ℝ}
    (hc : 0 < c) :
    IsSampleQuantile (fun b => a + c * x b) (α / 2) (a + c * L) ∧
      IsSampleQuantile (fun b => a + c * x b) (1 - α / 2) (a + c * U) := by
  have hg : StrictMono fun t : ℝ => a + c * t := fun s t hst => by
    simp only
    nlinarith
  exact ⟨ex_quantile_strictMono hL hg, ex_quantile_strictMono hU hg⟩

/-- Hansen, Exercises 10.5 and 10.13, as printed, fail for `c < 0`: then `[a + cL, a + cU]` is
empty whenever `L < U` (the endpoints swap). -/
theorem exercise_10_5_printed_false {a c L U : ℝ} (hc : c < 0) (hLU : L < U) :
    Set.Icc (a + c * L) (a + c * U) = ∅ :=
  Set.Icc_eq_empty (not_le.mpr (by nlinarith))

/-- Hansen, Exercise 10.6, p. 301: with `T* = (θ̂* − θ̂)/s(θ̂)` (the original standard error
`s > 0`), the interval `[θ̂ + s q*_{α/2}(T*), θ̂ + s q*_{1−α/2}(T*)]` is the percentile interval:
`q` is an `α`-quantile of the `T*_b` iff `θ̂ + sq` is an `α`-quantile of the `θ̂*_b`. -/
theorem exercise_10_6 {B : Type*} [Fintype B] (θstar : B → ℝ) (θhat : ℝ) {s : ℝ} (hs : 0 < s)
    (α q : ℝ) :
    IsSampleQuantile (fun b => (θstar b - θhat) / s) α q ↔
      IsSampleQuantile θstar α (θhat + s * q) := by
  have hg : StrictMono fun t : ℝ => θhat + s * t := fun u v huv => by
    simp only
    nlinarith
  constructor
  · intro h
    have h2 := ex_quantile_strictMono h hg
    simp only [mul_div_cancel₀ _ hs.ne', add_sub_cancel] at h2
    exact h2
  · intro h
    have hg' : StrictMono fun t : ℝ => (t - θhat) / s := fun u v huv => by
      simp only
      exact div_lt_div_of_pos_right (by linarith) hs
    have h2 := ex_quantile_strictMono h hg'
    simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne'] at h2
    exact h2

/-- Hansen, Exercise 10.11, p. 302: the bootstrap that draws pairs `(Xᵢ, êᵢ)` and sets
`Y* = X*'β̂ + e*` reproduces the drawn observation's `Yᵢ`, because `Xᵢ'β̂ + êᵢ = Yᵢ`; it is the
nonparametric (pairs) bootstrap. -/
theorem exercise_10_11 [DecidableEq k] {m : Type*} [Fintype m] (X : Matrix m k ℝ) (y : m → ℝ)
    (i : m) :
    (X *ᵥ olsCoef X y) i + olsResid X y i = y i := by
  simp [olsResid]

/-- Hansen, Exercise 10.12, p. 302: `p* = B⁻¹ Σ 1{θ̂*_b ≤ θ̂}` (10.22) is invariant under a strictly
increasing transformation `g`, and so is `z₀ = Φ⁻¹(p*)` (10.23), a function of `p*`. -/
theorem exercise_10_12 {B : Type*} [Fintype B] (θstar : B → ℝ) (θhat : ℝ) {g : ℝ → ℝ}
    (hg : StrictMono g) (Φinv : ℝ → ℝ) :
    ((univ.filter fun b => g (θstar b) ≤ g θhat).card : ℝ) / Fintype.card B =
        ((univ.filter fun b => θstar b ≤ θhat).card : ℝ) / Fintype.card B ∧
      Φinv (((univ.filter fun b => g (θstar b) ≤ g θhat).card : ℝ) / Fintype.card B) =
        Φinv (((univ.filter fun b => θstar b ≤ θhat).card : ℝ) / Fintype.card B) := by
  simp only [hg.le_iff_le, and_self]

/-- Hansen, Exercise 10.13, p. 302 (corrected: for `c > 0`; printed `a + bL`): the
percentile-t interval `[θ̂ − s q*_{1−α/2}, θ̂ − s q*_{α/2}]` for `a + cβ` is `[a + cL, a + cU]`:
the bootstrap t-ratios are unchanged (`T* = (cβ̂* − cβ̂)/(c s*)`) and the standard error scales
by `c`. In particular the percentile-t interval is translation preserving (`c = 1`), contrary to
Hansen, p. 284. -/
theorem exercise_10_13 (βhat βstar sstar s qlo qhi a : ℝ) {c : ℝ} (hc : 0 < c) :
    ((a + c * βstar) - (a + c * βhat)) / (c * sstar) = (βstar - βhat) / sstar ∧
      (a + c * βhat) - (c * s) * qhi = a + c * (βhat - s * qhi) ∧
      (a + c * βhat) - (c * s) * qlo = a + c * (βhat - s * qlo) := by
  refine ⟨?_, by ring, by ring⟩
  rw [add_sub_add_left_eq_sub, ← mul_sub, mul_div_mul_left _ _ hc.ne']

end Hansen.Resampling

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Bootstrap continuous mapping, Slutsky and the distribution-function form (Hansen §10.12)

Convergence in bootstrap distribution (`BootTendstoInDistr`, Definition 10.2) asks
`E* f(Z*ₙ) →p E f(Z)` for bounded continuous `f`. This module extends it to bounded measurable
test functions that are continuous almost everywhere under the limit law, which gives the
bootstrap continuous mapping theorem and the distribution-function form of Definition 10.2.

* `pmLower`, `pmUpper`: the Lipschitz lower and upper envelopes (inf- and sup-convolutions)
  `inf_y (h(y) + k·d(x, y))` of a bounded function; they are `k`-Lipschitz and converge to `h`
  at every continuity point of `h`.
* `pm_tendstoInMeasure_of_lipschitz` (the portmanteau step "in probability"): if
  `E* f(W*ₙ) →p ∫ f dν` for every bounded Lipschitz `f`, then the same holds for every bounded
  measurable `h` continuous `ν`-almost everywhere. The proof sandwiches `h` between the two
  envelopes and uses dominated convergence under `ν`.
* **Theorem 10.5** (`theorem_10_5`): `Z*ₙ →d* ν` and `ν(D_g) = 0` imply `g(Z*ₙ) →d* g(Z)`.
  (The book prints the null condition as `P*[Z* ∈ D_g] = 0`; it is a condition on the limit.)
* **Definition 10.2** as printed (`pm_cdf_of_bootTendstoInDistr`): for a real statistic,
  `Z*ₙ →d* ν` in the bounded-continuous form implies `P*[Z*ₙ ≤ x] →p ν(−∞, x]` at every `x`
  with `ν{x} = 0`.
* The bootstrap Slutsky theorem (`pm_slutsky`): if `Z*ₙ →d* ν` and `d(W*ₙ, Z*ₙ) →p* 0` then
  `W*ₙ →d* ν`; and tightness in probability (`pm_tight`).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ### Lipschitz envelopes -/

/-- The Lipschitz lower envelope (inf-convolution) `φₖ(x) = inf_y (h(y) + k·d(x, y))`. -/
noncomputable def pmLower {E : Type*} [PseudoMetricSpace E] (h : E → ℝ) (k : ℕ) (x : E) : ℝ :=
  ⨅ y, (h y + k * dist x y)

/-- The Lipschitz upper envelope `ψₖ(x) = sup_y (h(y) − k·d(x, y))`. -/
noncomputable def pmUpper {E : Type*} [PseudoMetricSpace E] (h : E → ℝ) (k : ℕ) (x : E) : ℝ :=
  -pmLower (fun y => -h y) k x

variable {E : Type*} [PseudoMetricSpace E]

/-- The infimum defining `φₖ` is bounded below when `h` is bounded. -/
theorem pm_bddBelow {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) (x : E) :
    BddBelow (Set.range fun y => h y + k * dist x y) := by
  refine ⟨-M, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 := (abs_le.1 (hb y)).1
  have h2 : (0 : ℝ) ≤ k * dist x y := by positivity
  linarith

/-- `φₖ ≤ h`. -/
theorem pm_lower_le {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) (x : E) :
    pmLower h k x ≤ h x :=
  (ciInf_le (pm_bddBelow hb k x) x).trans (by simp)

/-- `−M ≤ φₖ`. -/
theorem pm_neg_le_lower {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) (x : E) :
    -M ≤ pmLower h k x := by
  have : Nonempty E := ⟨x⟩
  refine le_ciInf fun y => ?_
  have h1 := (abs_le.1 (hb y)).1
  have h2 : (0 : ℝ) ≤ k * dist x y := by positivity
  linarith

/-- `|φₖ| ≤ M`. -/
theorem pm_abs_lower_le {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) (x : E) :
    |pmLower h k x| ≤ M :=
  abs_le.2 ⟨pm_neg_le_lower hb k x, (pm_lower_le hb k x).trans (abs_le.1 (hb x)).2⟩

/-- `φₖ(x) ≤ φₖ(x') + k·d(x, x')`. -/
theorem pm_lower_le_add {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) (x x' : E) :
    pmLower h k x ≤ pmLower h k x' + k * dist x x' := by
  have : Nonempty E := ⟨x⟩
  have key : pmLower h k x - k * dist x x' ≤ pmLower h k x' := by
    refine le_ciInf fun y => ?_
    have h1 := ciInf_le (pm_bddBelow hb k x) y
    have h2 : (k : ℝ) * dist x y ≤ k * dist x x' + k * dist x' y := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (dist_triangle x x' y) (Nat.cast_nonneg k)
    change pmLower h k x ≤ h y + k * dist x y at h1
    linarith
  linarith

/-- `φₖ` is `k`-Lipschitz. -/
theorem pm_lower_lipschitz {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) :
    LipschitzWith (k : ℝ≥0) (pmLower h k) :=
  LipschitzWith.of_le_add_mul _ fun x x' => by
    have := pm_lower_le_add hb k x x'
    push_cast
    exact this

/-- At a continuity point `x` of `h`, `φₖ(x) → h(x)`. -/
theorem pm_lower_tendsto {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) {x : E}
    (hx : ContinuousAt h x) : Tendsto (fun k : ℕ => pmLower h k x) atTop (𝓝 (h x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun k => (pm_lower_le hb k x).trans_lt ha⟩
  obtain ⟨δ, hδ, hδh⟩ := Metric.continuousAt_iff.1 hx ((h x - a) / 2) (by linarith)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb x)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2 * M + 1) / δ)] with k hk
  have : Nonempty E := ⟨x⟩
  have hk' : 2 * M + 1 ≤ k * δ := by rwa [div_le_iff₀ hδ] at hk
  have key : (a + h x) / 2 ≤ pmLower h k x := by
    refine le_ciInf fun y => ?_
    have h0 : (0 : ℝ) ≤ k * dist x y := by positivity
    by_cases hy : dist y x < δ
    · have h1 := hδh hy
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    · have h1 : (k : ℝ) * δ ≤ k * dist x y := by
        rw [dist_comm]
        exact mul_le_mul_of_nonneg_left (not_lt.1 hy) (Nat.cast_nonneg k)
      have h2 := (abs_le.1 (hb y)).1
      have h3 := (abs_le.1 (hb x)).2
      linarith
  linarith

/-- `h ≤ ψₖ`. -/
theorem pm_le_upper {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) (x : E) :
    h x ≤ pmUpper h k x := by
  have hb' : ∀ x, |-h x| ≤ M := fun x => by rw [abs_neg]; exact hb x
  have := pm_lower_le hb' k x
  simp only [pmUpper]
  linarith

/-- `|ψₖ| ≤ M`. -/
theorem pm_abs_upper_le {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) (x : E) :
    |pmUpper h k x| ≤ M := by
  have hb' : ∀ x, |-h x| ≤ M := fun x => by rw [abs_neg]; exact hb x
  simp only [pmUpper, abs_neg]
  exact pm_abs_lower_le hb' k x

/-- `ψₖ` is `k`-Lipschitz. -/
theorem pm_upper_lipschitz {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) (k : ℕ) :
    LipschitzWith (k : ℝ≥0) (pmUpper h k) := by
  have hb' : ∀ x, |-h x| ≤ M := fun x => by rw [abs_neg]; exact hb x
  refine LipschitzWith.of_le_add_mul _ fun x x' => ?_
  have := pm_lower_le_add hb' k x' x
  simp only [pmUpper]
  push_cast
  rw [dist_comm] at this
  linarith

/-- At a continuity point `x` of `h`, `ψₖ(x) → h(x)`. -/
theorem pm_upper_tendsto {h : E → ℝ} {M : ℝ} (hb : ∀ x, |h x| ≤ M) {x : E}
    (hx : ContinuousAt h x) : Tendsto (fun k : ℕ => pmUpper h k x) atTop (𝓝 (h x)) := by
  have hb' : ∀ x, |-h x| ≤ M := fun x => by rw [abs_neg]; exact hb x
  have := (pm_lower_tendsto hb' hx.neg).neg
  simp only [neg_neg] at this
  exact this

/-! ### The portmanteau step in bootstrap probability -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `Z*ₙ` satisfies the Lipschitz form of bootstrap convergence: `E* f(Z*ₙ) →p ∫ f dν` for every
bounded Lipschitz `f`. -/
def BootLipConv (P : Measure Ω) (W : ℕ → Ω → BootSpace → E) [MeasurableSpace E]
    (ν : Measure E) : Prop :=
  ∀ (f : E → ℝ) (K : ℝ≥0) (C : ℝ), LipschitzWith K f → (∀ x, |f x| ≤ C) →
    TendstoInMeasure P (fun n ω => ∫ b, f (W n ω b) ∂bootMeasure) atTop
      (fun _ => ∫ x, f x ∂ν)

omit [PseudoMetricSpace E] in
/-- A bounded function of a bootstrap statistic is integrable under `P*`. -/
theorem pm_integrable [MeasurableSpace E] {W : BootSpace → E} (hW : Measurable W) {f : E → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun b => f (W b)) bootMeasure :=
  Integrable.of_bound (hf.comp hW).aestronglyMeasurable C
    (ae_of_all _ fun b => by rw [Real.norm_eq_abs]; exact hC _)

/-- **The portmanteau step in bootstrap probability.** If `E* f(W*ₙ) →p ∫ f dν` for every
bounded Lipschitz `f`, then `E* h(W*ₙ) →p ∫ h dν` for every bounded measurable `h` which is
continuous `ν`-almost everywhere. -/
theorem pm_tendstoInMeasure_of_lipschitz [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {W : ℕ → Ω → BootSpace → E} (hW : ∀ n ω, Measurable (W n ω))
    {ν : Measure E} [IsProbabilityMeasure ν] (hlip : BootLipConv P W ν) {h : E → ℝ}
    (hm : Measurable h) {M : ℝ} (hb : ∀ x, |h x| ≤ M) (hc : ∀ᵐ x ∂ν, ContinuousAt h x) :
    TendstoInMeasure P (fun n ω => ∫ b, h (W n ω b) ∂bootMeasure) atTop
      (fun _ => ∫ x, h x ∂ν) := by
  have hlo : Tendsto (fun k : ℕ => ∫ x, pmLower h k x ∂ν) atTop (𝓝 (∫ x, h x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => (pm_lower_lipschitz hb k).continuous.aestronglyMeasurable)
      (integrable_const M)
      (fun k => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact pm_abs_lower_le hb k x)
      (hc.mono fun x hx => pm_lower_tendsto hb hx)
  have hhi : Tendsto (fun k : ℕ => ∫ x, pmUpper h k x ∂ν) atTop (𝓝 (∫ x, h x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => (pm_upper_lipschitz hb k).continuous.aestronglyMeasurable)
      (integrable_const M)
      (fun k => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact pm_abs_upper_le hb k x)
      (hc.mono fun x hx => pm_upper_tendsto hb hx)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨k, hk1, hk2⟩ := ((hlo.eventually (Metric.ball_mem_nhds _ hε3)).and
    (hhi.eventually (Metric.ball_mem_nhds _ hε3))).exists
  simp only [Real.dist_eq, abs_lt] at hk1 hk2
  have h1 := tendstoInMeasure_iff_dist.1 (hlip (pmLower h k) k M (pm_lower_lipschitz hb k)
    (pm_abs_lower_le hb k)) (ε / 3) hε3
  have h2 := tendstoInMeasure_iff_dist.1 (hlip (pmUpper h k) k M (pm_upper_lipschitz hb k)
    (pm_abs_upper_le hb k)) (ε / 3) hε3
  have h12 := h1.add h2
  rw [add_zero] at h12
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h12 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
  have hlo' : ∫ b, pmLower h k (W n ω b) ∂bootMeasure ≤ ∫ b, h (W n ω b) ∂bootMeasure :=
    integral_mono (pm_integrable (hW n ω) (pm_lower_lipschitz hb k).continuous.measurable
      (pm_abs_lower_le hb k)) (pm_integrable (hW n ω) hm hb) fun b => pm_lower_le hb k _
  have hhi' : ∫ b, h (W n ω b) ∂bootMeasure ≤ ∫ b, pmUpper h k (W n ω b) ∂bootMeasure :=
    integral_mono (pm_integrable (hW n ω) hm hb) (pm_integrable (hW n ω)
      (pm_upper_lipschitz hb k).continuous.measurable (pm_abs_upper_le hb k))
      fun b => pm_le_upper hb k _
  by_contra hcon
  rw [not_or, not_le, not_le, abs_lt, abs_lt] at hcon
  rw [le_abs] at hω
  rcases hω with hω | hω <;> linarith [hcon.1.1, hcon.1.2, hcon.2.1, hcon.2.2]

/-- Bounded continuous convergence implies the Lipschitz form. -/
theorem pm_lipConv [MeasurableSpace E] {P : Measure Ω} {W : ℕ → Ω → BootSpace → E}
    {ν : Measure E} (h : BootTendstoInDistr P W ν) : BootLipConv P W ν := by
  intro f K C hf hC
  set F : BoundedContinuousFunction E ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨f, hf.continuous⟩ (2 * C) fun x y => by
      change dist (f x) (f y) ≤ 2 * C
      rw [Real.dist_eq]
      have h1 := abs_le.1 (hC x)
      have h2 := abs_le.1 (hC y)
      exact abs_le.2 ⟨by linarith, by linarith⟩ with hF
  have hFf : ∀ x, F x = f x := fun _ => rfl
  have := h F
  simp only [hFf] at this
  exact this

/-- Bootstrap convergence in distribution extends to bounded measurable test functions that are
continuous almost everywhere under the limit law. -/
theorem pm_tendstoInMeasure_ae_continuous [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {W : ℕ → Ω → BootSpace → E} (hW : ∀ n ω, Measurable (W n ω))
    {ν : Measure E} [IsProbabilityMeasure ν] (h : BootTendstoInDistr P W ν) {f : E → ℝ}
    (hm : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) (hc : ∀ᵐ x ∂ν, ContinuousAt f x) :
    TendstoInMeasure P (fun n ω => ∫ b, f (W n ω b) ∂bootMeasure) atTop
      (fun _ => ∫ x, f x ∂ν) :=
  pm_tendstoInMeasure_of_lipschitz hW (pm_lipConv h) hm hb hc

/-- **Theorem 10.5** (Bootstrap continuous mapping theorem; Hansen, p. 273): if `Z*ₙ →d* Z`
(law `ν`) and the set `D_g` of discontinuity points of the measurable map `g` has
`P[Z ∈ D_g] = 0`, then `g(Z*ₙ) →d* g(Z)`. (The book prints the null condition as
`P*[Z* ∈ D_g] = 0`; it concerns the limit; corrections.) -/
theorem theorem_10_5 {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure Ω}
    {Z : ℕ → Ω → BootSpace → E} (hZ : ∀ n ω, Measurable (Z n ω)) {ν : Measure E}
    [IsProbabilityMeasure ν] (h : BootTendstoInDistr P Z ν) {g : E → F} (hg : Measurable g)
    (hD : ν {x | ¬ContinuousAt g x} = 0) :
    BootTendstoInDistr P (fun n ω b => g (Z n ω b)) (ν.map g) := by
  intro f
  rw [integral_map hg.aemeasurable f.continuous.aestronglyMeasurable]
  refine pm_tendstoInMeasure_ae_continuous (f := fun x => f (g x)) hZ h
    (f.continuous.measurable.comp hg) (M := ‖f‖)
    (fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hD] with x hx
  simp only [not_not] at hx
  exact f.continuous.continuousAt.comp hx

/-- The bootstrap continuous mapping theorem for a continuous map (Theorem 10.5 with
`D_g = ∅`; no measurability is needed). -/
theorem pm_continuous_map {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure Ω}
    {Z : ℕ → Ω → BootSpace → E} {ν : Measure E} (h : BootTendstoInDistr P Z ν) {g : E → F}
    (hg : Continuous g) : BootTendstoInDistr P (fun n ω b => g (Z n ω b)) (ν.map g) := by
  intro f
  rw [integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact h (f.compContinuous ⟨g, hg⟩)

omit [PseudoMetricSpace E] in
/-- **Definition 10.2** (Hansen, p. 272): for a real bootstrap statistic, convergence in the
bounded-continuous form (`BootTendstoInDistr`) implies the distribution-function form as printed
(`BootTendstoInDistrCdf`): `P*[Z*ₙ ≤ x] →p P[Z ≤ x]` at every continuity point `x` of the limit
distribution function. -/
theorem pm_cdf_of_bootTendstoInDistr {P : Measure Ω} {Z : ℕ → Ω → BootSpace → ℝ}
    (hZ : ∀ n ω, Measurable (Z n ω)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : BootTendstoInDistr P Z ν) : BootTendstoInDistrCdf P Z ν := by
  intro x hx
  have hb : ∀ y, |(Set.Iic x).indicator (1 : ℝ → ℝ) y| ≤ 1 := fun y => by
    by_cases hy : y ∈ Set.Iic x <;> simp [hy]
  have hc : ∀ᵐ y ∂ν, ContinuousAt ((Set.Iic x).indicator (1 : ℝ → ℝ)) y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hx] with y hy
    rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.1 hy) with hlt | hgt
    · have he : (Set.Iic x).indicator (1 : ℝ → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds hlt] with z hz
        exact Set.indicator_of_mem (Set.mem_Iic.2 (Set.mem_Iio.1 hz).le) _
      exact continuousAt_const.congr he.symm
    · have he : (Set.Iic x).indicator (1 : ℝ → ℝ) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hgt] with z hz
        exact Set.indicator_of_notMem (fun h' => (not_le.2 (Set.mem_Ioi.1 hz)) h') (1 : ℝ → ℝ)
      exact continuousAt_const.congr he.symm
  have key := pm_tendstoInMeasure_ae_continuous hZ h
    (measurable_one.indicator measurableSet_Iic) hb hc
  rw [integral_indicator_one measurableSet_Iic] at key
  refine key.congr_left fun n => ae_of_all _ fun ω => ?_
  have he : (fun b => (Set.Iic x).indicator (1 : ℝ → ℝ) (Z n ω b)) =
      (Z n ω ⁻¹' Set.Iic x).indicator 1 := by
    funext b
    by_cases hb' : Z n ω b ≤ x <;> simp [hb']
  simp only [he]
  exact integral_indicator_one ((hZ n ω) measurableSet_Iic)

/-- The bootstrap Slutsky theorem: if `Z*ₙ →d* ν` and `d(W*ₙ, Z*ₙ) →p* 0` then `W*ₙ →d* ν`. -/
theorem pm_slutsky [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {P : Measure Ω} {Z W : ℕ → Ω → BootSpace → E} (hZ : ∀ n ω, Measurable (Z n ω))
    (hW : ∀ n ω, Measurable (W n ω)) {ν : Measure E} [IsProbabilityMeasure ν]
    (h : BootTendstoInDistr P Z ν)
    (hd : BootTendstoInProb P (fun n ω b => dist (W n ω b) (Z n ω b)) fun _ => 0) :
    BootTendstoInDistr P W ν := by
  intro f
  refine pm_tendstoInMeasure_of_lipschitz hW ?_ f.continuous.measurable (M := ‖f‖)
    (fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _)
    (ae_of_all _ fun x => f.continuous.continuousAt)
  intro g K C' hg hC'
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  set C := |C'| with hCdef
  have hC : ∀ x, |g x| ≤ C := fun x => (hC' x).trans (le_abs_self _)
  have hC0 : 0 ≤ C := abs_nonneg _
  set η : ℝ := ε / (4 * (K + 1)) with hη
  have hK : (0 : ℝ) ≤ K := K.2
  have hη0 : 0 < η := by positivity
  have hA := tendstoInMeasure_iff_dist.1 (pm_lipConv h g K C hg hC) (ε / 2) (by positivity)
  have hB := tendstoInMeasure_iff_dist.1 (hd η hη0) (ε / (8 * (C + 1))) (by positivity)
  have hAB := hA.add hB
  rw [add_zero] at hAB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAB (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  set S : Set BootSpace := {b | η < dist (W n ω b) (Z n ω b)} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const ((hW n ω).dist (hZ n ω))
  have hgm : Measurable g := hg.continuous.measurable
  have hiW := pm_integrable (hW n ω) hgm hC
  have hiZ := pm_integrable (hZ n ω) hgm hC
  have hpt : ∀ b, |g (W n ω b) - g (Z n ω b)| ≤ K * η + 2 * C * S.indicator 1 b := fun b => by
    by_cases hb : b ∈ S
    · rw [Set.indicator_of_mem hb, Pi.one_apply, mul_one]
      have h1 := abs_le.1 (hC (W n ω b))
      have h2 := abs_le.1 (hC (Z n ω b))
      have h3 : (0 : ℝ) ≤ K * η := by positivity
      rw [abs_le]
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hb, mul_zero, add_zero]
      have h1 := hg.dist_le_mul (W n ω b) (Z n ω b)
      rw [Real.dist_eq] at h1
      simp only [hS, Set.mem_ofPred_eq, not_lt] at hb
      exact h1.trans (mul_le_mul_of_nonneg_left hb hK)
  have hint : ∫ b, (K * η + 2 * C * S.indicator 1 b) ∂bootMeasure =
      K * η + 2 * C * bootMeasure.real S := by
    have hI : Integrable (S.indicator (1 : BootSpace → ℝ)) bootMeasure :=
      (integrable_const (1 : ℝ)).indicator hSm
    rw [integral_add (integrable_const _) (hI.const_mul _),
      integral_const, integral_const_mul, integral_indicator_one hSm]
    simp
  have hdiff : |∫ b, g (W n ω b) ∂bootMeasure - ∫ b, g (Z n ω b) ∂bootMeasure| ≤
      K * η + 2 * C * bootMeasure.real S := by
    rw [← integral_sub hiW hiZ, ← hint]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hiW.sub hiZ).abs ?_ hpt)
    have hI : Integrable (S.indicator (1 : BootSpace → ℝ)) bootMeasure :=
      (integrable_const (1 : ℝ)).indicator hSm
    exact (integrable_const _).add (hI.const_mul _)
  have hKη : (K : ℝ) * η ≤ ε / 4 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq, sub_zero, abs_dist] at hω ⊢
  rw [abs_of_nonneg measureReal_nonneg]
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  have hp : 2 * C * bootMeasure.real S ≤ ε / 4 := by
    have h1 : 2 * C * bootMeasure.real S ≤ 2 * (C + 1) * bootMeasure.real S :=
      mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
    have h2 : 2 * (C + 1) * bootMeasure.real S ≤ 2 * (C + 1) * (ε / (8 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hcon.2.le (by positivity)
    have h3 : 2 * (C + 1) * (ε / (8 * (C + 1))) = ε / 4 := by field_simp; ring
    linarith
  have := abs_sub_lt_iff.1 hcon.1
  rw [abs_le] at hdiff
  rw [le_abs] at hω
  rcases hω with hω | hω <;> linarith [hdiff.1, hdiff.2, this.1, this.2]

/-- Tightness in bootstrap probability: if `Z*ₙ →d* ν` then for every `γ > 0` there is `K` with
`P[P*[‖Z*ₙ‖ > K] ≥ γ] → 0`. -/
theorem pm_tight {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [OpensMeasurableSpace V]
    {P : Measure Ω} {Z : ℕ → Ω → BootSpace → V} (hZ : ∀ n ω, Measurable (Z n ω))
    {ν : Measure V} [IsProbabilityMeasure ν] (h : BootTendstoInDistr P Z ν) {γ : ℝ}
    (hγ : 0 < γ) : ∃ K : ℝ, 0 ≤ K ∧
      Tendsto (fun n => P {ω | γ ≤ bootMeasure.real {b | K < ‖Z n ω b‖}}) atTop (𝓝 0) := by
  set f : ℕ → V → ℝ := fun j z => min 1 (max 0 (‖z‖ - j)) with hf
  have hf01 : ∀ j z, 0 ≤ f j z ∧ f j z ≤ 1 := fun j z =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hfb : ∀ j z, |f j z| ≤ 1 := fun j z =>
    abs_le.2 ⟨by linarith [(hf01 j z).1], (hf01 j z).2⟩
  have hflip : ∀ j, LipschitzWith 1 (f j) := fun j => LipschitzWith.of_le_add_mul _ fun z w => by
    have h1 := abs_min_sub_min_le_max (1 : ℝ) (max 0 (‖z‖ - j)) 1 (max 0 (‖w‖ - j))
    have h2 := (abs_max_sub_max_le_max (0 : ℝ) (‖z‖ - j) 0 (‖w‖ - j)).trans
      (max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _) le_rfl)
    have h3 := abs_norm_sub_norm_le z w
    have h1' := h1.trans (max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _) le_rfl)
    rw [sub_sub_sub_cancel_right] at h2
    rw [dist_eq_norm]
    simp only [hf, NNReal.coe_one, one_mul]
    linarith [(abs_le.1 (h1'.trans (h2.trans h3))).2]
  have hdct : Tendsto (fun j : ℕ => ∫ z, f j z ∂ν) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun j z => f j z)
      (f := fun _ => (0 : ℝ)) (fun _ => 1)
      (fun j => (hflip j).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun j => ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hfb j z)
      (ae_of_all _ fun z => tendsto_const_nhds.congr' ?_)
    · simpa using this
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖z‖] with j hj
    simp only [hf]
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  obtain ⟨j, hj⟩ := (hdct.eventually (gt_mem_nhds (half_pos hγ))).exists
  refine ⟨j + 1, by positivity, ?_⟩
  have hA := tendstoInMeasure_iff_dist.1
    (pm_lipConv h (f j) 1 1 (hflip j) (hfb j)) (γ / 2) (half_pos hγ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  have hint := pm_integrable (hZ n ω) (hflip j).continuous.measurable (hfb j)
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun b => (hf01 j (Z n ω b)).1) hint 1
  rw [one_mul] at hmk
  have hsub : {b | (j : ℝ) + 1 < ‖Z n ω b‖} ⊆ {b | 1 ≤ f j (Z n ω b)} := fun b hb => by
    simp only [Set.mem_ofPred_eq] at hb ⊢
    simp only [hf]
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have := measureReal_mono hsub (μ := bootMeasure)
  rw [le_abs]
  left
  linarith

end Hansen.Resampling

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The bootstrap weak law, delta method and smooth function model (Hansen §10.12, pp. 272–274)

* **Theorem 10.2**, second statement (`theorem_10_2_mean`): for an i.i.d. sample with
  `E‖Y‖ < ∞`, `Ȳ* →p* μ = E Y`; and the scalar form `dm_wlln_real`. An i.i.d. integrable
  sample is uniformly integrable (`dm_ui_of_randomSample`).
* `dm_core`: the bootstrap delta method with an abstract remainder bound, by the bootstrap
  continuous mapping theorem, tightness and the bootstrap Slutsky theorem (`Portmanteau`).
* **Theorem 10.6** (`theorem_10_6`, `theorem_10_6_gaussian`): if `μ̂ →p μ`,
  `√n(μ̂* − μ̂) →d* ξ` and `g` is continuously differentiable near `μ` (strictly differentiable
  at `μ` suffices), then `√n(g(μ̂*) − g(μ̂)) →d* G'ξ`.
* **Theorem 10.7** (`theorem_10_7`): the smooth function model,
  `√n(θ̂* − θ̂) →d* N(0, G'VG)`.
* `dm_root_n_remainder`: the remainder bound when `g` is only differentiable at `μ` and `μ̂` is
  `√n`-consistent (used for Theorem 10.18).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open Econometrics.Asymptotics
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Bookkeeping for convergence in probability -/

/-- Domination by a sum: if `0 ≤ fₙ ≤ gₙ + hₙ` and `gₙ, hₙ →p 0`, then `fₙ →p 0`. -/
theorem dm_tendstoInMeasure_of_le_add {P : Measure Ω} {f g h : ℕ → Ω → ℝ}
    (hf : ∀ n ω, 0 ≤ f n ω) (hle : ∀ n ω, f n ω ≤ g n ω + h n ω)
    (hg : TendstoInMeasure P g atTop fun _ => 0) (hh : TendstoInMeasure P h atTop fun _ => 0) :
    TendstoInMeasure P f atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_dist] at hg hh ⊢
  intro ε hε
  have h2 := (hg (ε / 2) (half_pos hε)).add (hh (ε / 2) (half_pos hε))
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq, sub_zero] at hω ⊢
  rw [abs_of_nonneg (hf n ω)] at hω
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  have h1 := (le_abs_self (g n ω)).trans_lt hcon.1
  have h3 := (le_abs_self (h n ω)).trans_lt hcon.2
  linarith [hle n ω]

/-- If `A* − B* →p* 0` and `B* →p* c` then `A* →p* c`. -/
theorem dm_prob_of_sub {E : Type*} [SeminormedAddCommGroup E] {P : Measure Ω}
    {A B : ℕ → Ω → BootSpace → E} {c : Ω → E}
    (hAB : BootTendstoInProb P (fun n ω b => A n ω b - B n ω b) fun _ => 0)
    (hB : BootTendstoInProb P B c) : BootTendstoInProb P A c := by
  intro ε hε
  refine dm_tendstoInMeasure_of_le_add (fun n ω => measureReal_nonneg) (fun n ω => ?_)
    (hAB (ε / 2) (half_pos hε)) (hB (ε / 2) (half_pos hε))
  refine (measureReal_mono (fun b hb => ?_) (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, dist_zero_right] at hb ⊢
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  have h1 := dist_triangle (A n ω b) (B n ω b) (c ω)
  rw [dist_eq_norm (A n ω b) (B n ω b)] at h1
  linarith

/-- Joint convergence in bootstrap probability of a pair. -/
theorem dm_prob_prod {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {P : Measure Ω}
    {A : ℕ → Ω → BootSpace → E} {B : ℕ → Ω → BootSpace → F} {a : Ω → E} {c : Ω → F}
    (hA : BootTendstoInProb P A a) (hB : BootTendstoInProb P B c) :
    BootTendstoInProb P (fun n ω b => (A n ω b, B n ω b)) fun ω => (a ω, c ω) := by
  intro ε hε
  refine dm_tendstoInMeasure_of_le_add (fun n ω => measureReal_nonneg) (fun n ω => ?_)
    (hA ε hε) (hB ε hε)
  refine (measureReal_mono (fun b hb => ?_) (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Prod.dist_eq, lt_max_iff] at hb ⊢
  exact hb

/-! ### Theorem 10.2, second statement -/

/-- An i.i.d. integrable sample is uniformly integrable:
`supᵢ E[‖Yᵢ‖1{‖Yᵢ‖ > M}] ≤ ε` for large `M`. -/
theorem dm_ui_of_randomSample {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → E}
    (hY : RandomSample P Y) (hint : Integrable (Y 0) P) :
    ∀ ε > 0, ∃ M, ∀ i, ∫ ω, {ω | M < ‖Y i ω‖}.indicator (fun ω => ‖Y i ω‖) ω ∂P ≤ ε := by
  set φ : ℝ → E → ℝ := fun M => {y : E | M < ‖y‖}.indicator fun y => ‖y‖ with hφ
  have hφm : ∀ M, Measurable (φ M) := fun M =>
    measurable_norm.indicator (measurableSet_lt measurable_const measurable_norm)
  have heq : ∀ M i ω, {ω | M < ‖Y i ω‖}.indicator (fun ω => ‖Y i ω‖) ω = φ M (Y i ω) := by
    intro M i ω
    simp only [hφ, Set.indicator, Set.mem_ofPred_eq]
  have hid : ∀ M i, ∫ ω, φ M (Y i ω) ∂P = ∫ ω, φ M (Y 0 ω) ∂P := fun M i =>
    ((hY.identDistrib i).comp (hφm M)).integral_eq
  have hdct : Tendsto (fun j : ℕ => ∫ ω, φ j (Y 0 ω) ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun ω => ‖Y 0 ω‖)
      (F := fun (j : ℕ) ω => φ j (Y 0 ω)) (f := fun _ => (0 : ℝ))
      (fun j => ((hφm j).comp (hY.measurable 0)).aestronglyMeasurable) hint.norm
      (fun j => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => tendsto_const_nhds.congr' ?_)
    · simpa using this
    · by_cases hj : (j : ℝ) < ‖Y 0 ω‖ <;> simp [hφ, hj]
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖Y 0 ω‖] with j hj
      have hj' : ¬ ((j : ℝ) < ‖Y 0 ω‖) := not_lt.2 hj
      simp [hφ, hj']
  intro ε hε
  obtain ⟨j, hj⟩ := (hdct.eventually (ge_mem_nhds hε)).exists
  refine ⟨j, fun i => ?_⟩
  rw [integral_congr_ae (ae_of_all _ (heq j i)), hid]
  exact hj

/-- **Theorem 10.2** (Bootstrap WLLN; Hansen, p. 272), second statement: if the `Yᵢ` are i.i.d.
with `E‖Y‖ < ∞` then `Ȳ* →p* μ = E[Y]` (the first statement `Ȳ* − Ȳ →p* 0` is
`theorem_10_2`; the identically distributed case is the one in which `μ = E[Y]` is defined). -/
theorem theorem_10_2_mean {κ : Type*} [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ κ} (hY : RandomSample P Y) (hint : Integrable (Y 0) P) :
    BootTendstoInProb P (fun n ω b => bmean n (fun i : Fin (n + 1) => Y i ω) b)
      fun _ => ∫ ω, Y 0 ω ∂P := by
  have h1 := theorem_10_2 hY.measurable (fun i => ((hY.identDistrib i).integrable_iff).2 hint)
    (dm_ui_of_randomSample hY hint)
  have h2 : TendstoInMeasure P (fun (n : ℕ) ω => smean n (fun i : Fin (n + 1) => Y i ω)) atTop
      fun _ => ∫ ω, Y 0 ω ∂P := by
    refine ((theorem_6_1 hY hint).comp (tendsto_add_atTop_nat 1)).congr_left
      fun n => ae_of_all _ fun ω => ?_
    simp only [Function.comp_apply, clt_smean_eq_sampleMean]
  exact dm_prob_of_sub h1 (theorem_10_1 h2)

/-- The bootstrap WLLN for a real i.i.d. sample with `E|v| < ∞`: `v̄* →p* E v`
(Theorem 10.2 for `κ` a point). -/
theorem dm_wlln_real {P : Measure Ω} [IsProbabilityMeasure P] {v : ℕ → Ω → ℝ}
    (hv : RandomSample P v) (hint : Integrable (v 0) P) :
    BootTendstoInProb P (fun n ω b => bmean n (fun i : Fin (n + 1) => v i ω) b)
      fun _ => ∫ ω, v 0 ω ∂P := by
  set e : ℝ → EuclideanSpace ℝ Unit := fun t => WithLp.toLp 2 fun _ => t with he
  have hec : Continuous e := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)
  have hYs : RandomSample P (fun i ω => e (v i ω)) := hv.comp hec.measurable
  have hYi : Integrable (fun ω => e (v 0 ω)) P := Integrable.of_eval_piLp fun _ => hint
  have h := theorem_10_2_mean hYs hYi
  have hint' : (∫ ω, e (v 0 ω) ∂P) () = ∫ ω, v 0 ω ∂P :=
    eval_integral_piLp (f := fun ω => e (v 0 ω)) (fun _ => hint) ()
  have hd : ∀ n ω b, dist (bmean n (fun i : Fin (n + 1) => e (v i ω)) b) (∫ ω, e (v 0 ω) ∂P) =
      dist (bmean n (fun i : Fin (n + 1) => v i ω) b) (∫ ω, v 0 ω ∂P) := by
    intro n ω b
    rw [EuclideanSpace.dist_eq, Fintype.sum_unique, pb_bmean_apply, hint',
      Real.sqrt_sq dist_nonneg]
  intro ε hε
  refine (h ε hε).congr_left fun n => ae_of_all _ fun ω => ?_
  simp only [hd]

/-! ### The bootstrap delta method -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- `√(n + 1) → ∞`. -/
theorem dm_tendsto_sqrt : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

omit [SecondCountableTopology E] in
/-- **The bootstrap delta method, core form.** Let `μ̂ →p μ`, `√n(μ̂* − μ̂) →d* ν`, and let `g`
have derivative `G` at `μ` in the sense that for every `η > 0` there is `δ > 0` with
`‖g(a) − g(a') − G(a − a')‖ ≤ η(‖a − a'‖ + c‖a' − μ‖)` on the `δ`-ball, where
`√n·c‖μ̂ − μ‖ = O_p(1)`. Then `√n(g(μ̂*) − g(μ̂)) →d* G(ν)`. -/
theorem dm_core {P : Measure Ω} [IsProbabilityMeasure P] {μhat : ℕ → Ω → E} {μ : E}
    (hμ : TendstoInMeasure P μhat atTop fun _ => μ) {c : ℝ}
    (hS : IsOpOne P fun n ω => Real.sqrt ((n : ℝ) + 1) * (c * ‖μhat n ω - μ‖))
    {μstar : ℕ → Ω → BootSpace → E} (hstar : ∀ n ω, Measurable (μstar n ω))
    {ν : Measure E} [IsProbabilityMeasure ν]
    (hZ : BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
      (μstar n ω b - μhat n ω)) ν)
    {g : E → F} (hgm : Measurable g) {G : E →L[ℝ] F}
    (hrem : ∀ η > 0, ∃ δ > 0, ∀ a a', ‖a - μ‖ < δ → ‖a' - μ‖ < δ →
      ‖g a - g a' - G (a - a')‖ ≤ η * (‖a - a'‖ + c * ‖a' - μ‖)) :
    BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
      (g (μstar n ω b) - g (μhat n ω))) (ν.map G) := by
  set r : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ) + 1) with hr
  have hr0 : ∀ n, 0 < r n := fun n => Real.sqrt_pos.2 (by positivity)
  set Z : ℕ → Ω → BootSpace → E := fun n ω b => r n • (μstar n ω b - μhat n ω) with hZdef
  have hZm : ∀ n ω, Measurable (Z n ω) := fun n ω => ((hstar n ω).sub_const _).const_smul _
  have hGZ := pm_continuous_map hZ G.continuous
  refine pm_slutsky (Z := fun n ω b => G (Z n ω b))
    (W := fun n ω b => r n • (g (μstar n ω b) - g (μhat n ω)))
    (fun n ω => G.continuous.measurable.comp (hZm n ω))
    (fun n ω => ((hgm.comp (hstar n ω)).sub_const _).const_smul _) hGZ ?_
  intro ε hε
  rw [tendstoInMeasure_iff_dist]
  intro γ hγ
  rw [ENNReal.tendsto_nhds_zero]
  intro γ' hγ'
  have hγ3 : 0 < γ' / 3 := ENNReal.div_pos hγ'.ne' (by norm_num)
  obtain ⟨K, hK0, hKt⟩ := pm_tight hZm hZ (half_pos hγ)
  obtain ⟨K', hK'⟩ := hS (γ' / 3) hγ3
  set K₁ := max K' 0 with hK₁
  have hK₁0 : 0 ≤ K₁ := le_max_right _ _
  set η := ε / (K + K₁ + 1) with hη
  have hη0 : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hrem'⟩ := hrem η hη0
  have hμ' := tendstoInMeasure_iff_dist.1 hμ (δ / 2) (half_pos hδ)
  have hlarge : ∀ᶠ n : ℕ in atTop, K < r n * (δ / 2) :=
    (dm_tendsto_sqrt.atTop_mul_const (half_pos hδ)).eventually_gt_atTop K
  filter_upwards [hlarge, (ENNReal.tendsto_nhds_zero.1 hKt) _ hγ3, hK',
    (ENNReal.tendsto_nhds_zero.1 hμ') _ hγ3] with n hn h1 h2 h3
  refine le_trans (measure_mono ?_) (le_trans ((measure_union_le _ _).trans
    (add_le_add_left (measure_union_le _ _) _)) (le_trans (add_le_add (add_le_add h1 h2) h3)
    (ENNReal.add_thirds γ').le))
  intro ω hω
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_contra hcon
  rw [not_or, not_or, not_le, not_lt, not_le] at hcon
  obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_dist,
    abs_of_nonneg measureReal_nonneg] at hω c1
  rw [Real.norm_eq_abs] at c2
  rw [dist_eq_norm] at c3
  have hsub : {b | ε < dist (r n • (g (μstar n ω b) - g (μhat n ω))) (G (Z n ω b))} ⊆
      {b | K < ‖Z n ω b‖} := by
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    by_contra hZb
    rw [not_lt] at hZb
    have hZn : ‖Z n ω b‖ = r n * ‖μstar n ω b - μhat n ω‖ := by
      simp only [hZdef, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 n)]
    have e1 : ‖μstar n ω b - μhat n ω‖ < δ / 2 := by
      by_contra hc
      rw [not_lt] at hc
      have := mul_le_mul_of_nonneg_left hc (hr0 n).le
      linarith
    have e3 : ‖μstar n ω b - μ‖ < δ := by
      have := dist_triangle (μstar n ω b) (μhat n ω) μ
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at this
      linarith
    have hb' := hrem' (μstar n ω b) (μhat n ω) e3 (by linarith)
    have hdist : dist (r n • (g (μstar n ω b) - g (μhat n ω))) (G (Z n ω b)) =
        r n * ‖g (μstar n ω b) - g (μhat n ω) - G (μstar n ω b - μhat n ω)‖ := by
      rw [dist_eq_norm, hZdef, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hr0 n)]
    have hc2 : r n * (c * ‖μhat n ω - μ‖) ≤ K₁ := (le_abs_self _).trans (c2.trans (le_max_left _ _))
    have hbound : r n * ‖g (μstar n ω b) - g (μhat n ω) - G (μstar n ω b - μhat n ω)‖ ≤
        η * (K + K₁) := by
      calc r n * ‖g (μstar n ω b) - g (μhat n ω) - G (μstar n ω b - μhat n ω)‖
          ≤ r n * (η * (‖μstar n ω b - μhat n ω‖ + c * ‖μhat n ω - μ‖)) :=
            mul_le_mul_of_nonneg_left hb' (hr0 n).le
        _ = η * (‖Z n ω b‖ + r n * (c * ‖μhat n ω - μ‖)) := by rw [hZn]; ring
        _ ≤ η * (K + K₁) := mul_le_mul_of_nonneg_left (add_le_add hZb hc2) hη0.le
    have hlt : η * (K + K₁) < ε := by
      rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith [hdist ▸ hb]
  have := measureReal_mono hsub (μ := bootMeasure)
  linarith

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F] in
/-- The remainder bound of `dm_core` from strict differentiability at `μ` (`c = 0`). -/
theorem dm_strict_remainder {g : E → F} {G : E →L[ℝ] F} {μ : E} (hg : HasStrictFDerivAt g G μ) :
    ∀ η > 0, ∃ δ > 0, ∀ a a', ‖a - μ‖ < δ → ‖a' - μ‖ < δ →
      ‖g a - g a' - G (a - a')‖ ≤ η * (‖a - a'‖ + 0 * ‖a' - μ‖) := by
  intro η hη
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hg.isLittleO.def hη)
  refine ⟨δ, hδ, fun a a' ha ha' => ?_⟩
  have h := @hball (a, a') (by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨ha, ha'⟩)
  simpa using h

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F] in
/-- The remainder bound of `dm_core` from differentiability at `μ` alone (`c = 2`):
`g(a) − g(a') − G(a − a') = ρ(a) − ρ(a')` with `ρ(a) = g(a) − g(μ) − G(a − μ) = o(‖a − μ‖)`. -/
theorem dm_root_n_remainder {g : E → F} {G : E →L[ℝ] F} {μ : E} (hg : HasFDerivAt g G μ) :
    ∀ η > 0, ∃ δ > 0, ∀ a a', ‖a - μ‖ < δ → ‖a' - μ‖ < δ →
      ‖g a - g a' - G (a - a')‖ ≤ η * (‖a - a'‖ + 2 * ‖a' - μ‖) := by
  intro η hη
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hg.isLittleO.def hη)
  refine ⟨δ, hδ, fun a a' ha ha' => ?_⟩
  have h1 := @hball a (by rw [dist_eq_norm]; exact ha)
  have h2 := @hball a' (by rw [dist_eq_norm]; exact ha')
  have he : g a - g a' - G (a - a') =
      (g a - g μ - G (a - μ)) - (g a' - g μ - G (a' - μ)) := by
    rw [show a - a' = (a - μ) - (a' - μ) by abel, map_sub]
    abel
  have ht : ‖a - μ‖ ≤ ‖a - a'‖ + ‖a' - μ‖ := by
    have := dist_triangle a a' μ
    rwa [dist_eq_norm, dist_eq_norm, dist_eq_norm] at this
  rw [he]
  calc ‖(g a - g μ - G (a - μ)) - (g a' - g μ - G (a' - μ))‖
      ≤ ‖g a - g μ - G (a - μ)‖ + ‖g a' - g μ - G (a' - μ)‖ := norm_sub_le _ _
    _ ≤ η * ‖a - μ‖ + η * ‖a' - μ‖ := add_le_add h1 h2
    _ ≤ η * (‖a - a'‖ + 2 * ‖a' - μ‖) := by nlinarith

omit [SecondCountableTopology E] in
/-- **Theorem 10.6** (Bootstrap delta method; Hansen, p. 273): if `μ̂ →p μ`,
`√n(μ̂* − μ̂) →d* ξ ~ ν` and `g` is continuously differentiable in a neighbourhood of `μ`, then
`√n(g(μ̂*) − g(μ̂)) →d* G'ξ`, `G' = Dg(μ)`. (Exercise 10.7.) -/
theorem theorem_10_6 {P : Measure Ω} [IsProbabilityMeasure P] {μhat : ℕ → Ω → E} {μ : E}
    (hμ : TendstoInMeasure P μhat atTop fun _ => μ)
    {μstar : ℕ → Ω → BootSpace → E} (hstar : ∀ n ω, Measurable (μstar n ω))
    {ν : Measure E} [IsProbabilityMeasure ν]
    (hZ : BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
      (μstar n ω b - μhat n ω)) ν)
    {g : E → F} (hgm : Measurable g) (hg : ContDiffAt ℝ 1 g μ) :
    BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
      (g (μstar n ω b) - g (μhat n ω))) (ν.map (fderiv ℝ g μ)) := by
  have hS : IsOpOne P fun n ω => Real.sqrt ((n : ℝ) + 1) * (0 * ‖μhat n ω - μ‖) :=
    fun ε _ => ⟨0, Eventually.of_forall fun n => by simp⟩
  exact dm_core hμ hS hstar hZ hgm
    (dm_strict_remainder (hg.hasStrictFDerivAt one_ne_zero))

/-- **Theorem 10.6**, the normal case (Hansen, p. 273): if `ξ ~ N(0, V)` then
`√n(g(μ̂*) − g(μ̂)) →d* N(0, G'VG)`, for `g` between Euclidean spaces with derivative matrix
`G'` (`Gt`). -/
theorem theorem_10_6_gaussian {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μhat : ℕ → Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι}
    (hμ : TendstoInMeasure P μhat atTop fun _ => μ)
    {μstar : ℕ → Ω → BootSpace → EuclideanSpace ℝ ι} (hstar : ∀ n ω, Measurable (μstar n ω))
    {V : Matrix ι ι ℝ} (hV : V.PosSemidef)
    (hZ : BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
      (μstar n ω b - μhat n ω)) (multivariateGaussian 0 V))
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hgm : Measurable g)
    (hg : ContDiffAt ℝ 1 g μ) {Gt : Matrix κ ι ℝ} (hG : ∀ v, fderiv ℝ g μ v = mulVecE Gt v) :
    BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
      (g (μstar n ω b) - g (μhat n ω))) (multivariateGaussian 0 (Gt * V * Gt.transpose)) := by
  have h := theorem_10_6 hμ hstar hZ hgm hg
  have he : ⇑(fderiv ℝ g μ) = mulVecE Gt := funext hG
  rw [he, slutsky_map_multivariateGaussian_mulVecE Gt hV] at h
  exact h

/-- A bootstrap mean of a function of the sample is measurable in the draw. -/
theorem dm_measurable_bmean {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] (n : ℕ) (y : Fin (n + 1) → G) :
    Measurable (bmean n y) :=
  boot_measurable_of_row n (fun J => ((n : ℝ) + 1)⁻¹ • ∑ k, y (J k)) fun _ => rfl

/-- **Theorem 10.7** (Hansen, p. 273): the smooth function model. If the `Yᵢ` are i.i.d.,
`E‖h(Y)‖² < ∞`, `μ = E h(Y)` and `g` is continuously differentiable near `μ` with derivative
matrix `G'` at `μ`, then for `θ̂ = g(μ̂)` and `θ̂* = g(μ̂*)`, `√n(θ̂* − θ̂) →d* N(0, G'VG)`,
`V = var[h(Y)]`. (Exercise 10.8.) -/
theorem theorem_10_7 {T : Type*} [MeasurableSpace T] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → T}
    (hY : RandomSample P Y) {h : T → EuclideanSpace ℝ ι} (hh : Measurable h)
    (hL : MemLp (fun ω => h (Y 0 ω)) 2 P) {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hgm : Measurable g) (hg : ContDiffAt ℝ 1 g (∫ ω, h (Y 0 ω) ∂P)) {Gt : Matrix κ ι ℝ}
    (hG : ∀ v, fderiv ℝ g (∫ ω, h (Y 0 ω) ∂P) v = mulVecE Gt v) :
    BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
        (g (bmean n (fun i : Fin (n + 1) => h (Y i ω)) b) -
          g (smean n (fun i : Fin (n + 1) => h (Y i ω)))))
      (multivariateGaussian 0 (Gt * covMat P (fun ω => h (Y 0 ω)) * Gt.transpose)) := by
  classical
  have hY' := hY.comp hh
  have hclt := theorem_10_4 hY' hL
  have hμ : TendstoInMeasure P (fun (n : ℕ) ω => smean n (fun i : Fin (n + 1) => h (Y i ω)))
      atTop fun _ => ∫ ω, h (Y 0 ω) ∂P := by
    refine ((theorem_6_1 hY' (hL.integrable one_le_two)).comp
      (tendsto_add_atTop_nat 1)).congr_left fun n => ae_of_all _ fun ω => ?_
    simp only [Function.comp_apply]
    exact (clt_smean_eq_sampleMean (fun i ω => h (Y i ω)) n ω).symm
  exact theorem_10_6_gaussian hμ (fun n ω => dm_measurable_bmean n _)
    (clt_covMat_posSemidef hL) hclt hgm hg hG

/-! ### Theorem 10.8 -/

/-- A finite sum of nonnegative sequences converging in probability to `0` converges to `0`. -/
theorem dm_tendstoInMeasure_sum {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → ℕ → Ω → ℝ} (h0 : ∀ i n ω, 0 ≤ f i n ω)
    (h : ∀ i ∈ s, TendstoInMeasure P (f i) atTop fun _ => 0) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, f i n ω) atTop fun _ => 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simp [not_le.2 hε]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact dm_tendstoInMeasure_of_le_add
      (fun n ω => add_nonneg (h0 a n ω) (Finset.sum_nonneg fun i _ => h0 i n ω))
      (fun n ω => le_rfl) (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Convergence in bootstrap probability of a finite family is coordinatewise convergence. -/
theorem dm_prob_pi {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, PseudoMetricSpace (β i)]
    {P : Measure Ω} {A : ℕ → Ω → BootSpace → ∀ i, β i} {a : Ω → ∀ i, β i}
    (h : ∀ i, BootTendstoInProb P (fun n ω b => A n ω b i) fun ω => a ω i) :
    BootTendstoInProb P A a := by
  intro ε hε
  refine cons_tendstoInMeasure_of_le (fun n ω => measureReal_nonneg) (fun n ω => ?_)
    (dm_tendstoInMeasure_sum Finset.univ (fun i n ω => measureReal_nonneg)
      fun i _ => h i ε hε)
  refine (measureReal_mono (fun b hb => ?_) (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le Finset.univ _)
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hb ⊢
  by_contra hcon
  push Not at hcon
  exact absurd ((dist_pi_le_iff hε.le).2 hcon) (not_le.2 hb)

/-- **Theorem 10.8** (Hansen, p. 274): in the smooth function model, the bootstrap plug-in
variance `V̂*_θ = Ĝ*'V̂*Ĝ*`, `Ĝ* = G(μ̂*)`, `V̂* = n⁻¹ Σ (h(Y*ᵢ) − μ̂*)(h(Y*ᵢ) − μ̂*)'`, satisfies
`V̂*_θ →p* V_θ = G'VG`. Only continuity of the derivative matrix `G(·)` (`Gt`) at `μ` and
`E‖h(Y)‖² < ∞` are used. (Exercise 10.9.) -/
theorem theorem_10_8 {T : Type*} [MeasurableSpace T] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → T} (hY : RandomSample P Y)
    {h : T → EuclideanSpace ℝ ι} (hh : Measurable h) (hL : MemLp (fun ω => h (Y 0 ω)) 2 P)
    {Gt : EuclideanSpace ℝ ι → Matrix κ ι ℝ}
    (hG : ∀ a i, ContinuousAt (fun z => Gt z a i) (∫ ω, h (Y 0 ω) ∂P)) :
    BootTendstoInProb P (fun n ω b => (fun a c =>
        (Gt (bmean n (fun i : Fin (n + 1) => h (Y i ω)) b) *
          scov n (fun k => h (Y (bootIdx n k b) ω)) *
          (Gt (bmean n (fun i : Fin (n + 1) => h (Y i ω)) b)).transpose) a c : κ → κ → ℝ))
      fun _ => fun a c => (Gt (∫ ω, h (Y 0 ω) ∂P) * covMat P (fun ω => h (Y 0 ω)) *
        (Gt (∫ ω, h (Y 0 ω) ∂P)).transpose) a c := by
  set μ := ∫ ω, h (Y 0 ω) ∂P with hμdef
  have hY' := hY.comp hh
  have hcoord : ∀ a, Measurable fun y : EuclideanSpace ℝ ι => y a := fun a =>
    ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hm1 := theorem_10_2_mean hY' (hL.integrable one_le_two)
  have hm2 : BootTendstoInProb P (fun n ω b => (fun a c =>
      bmean n (fun i : Fin (n + 1) => h (Y i ω) a * h (Y i ω) c) b : ι → ι → ℝ))
      fun _ => fun a c => ∫ ω, h (Y 0 ω) a * h (Y 0 ω) c ∂P :=
    dm_prob_pi fun a => dm_prob_pi fun c =>
      dm_wlln_real (v := fun i ω => h (Y i ω) a * h (Y i ω) c)
        (hY'.comp ((hcoord a).mul (hcoord c)))
        ((lln_memLp_two_coord hL a).integrable_mul (lln_memLp_two_coord hL c))
  have hpair := dm_prob_prod hm1 hm2
  set Φ : EuclideanSpace ℝ ι × (ι → ι → ℝ) → (κ → κ → ℝ) := fun p => fun a c =>
    (Gt p.1 * Matrix.of (fun i j => p.2 i j - p.1 i * p.1 j) * (Gt p.1).transpose) a c
    with hΦ
  have hcoordc : ∀ i, Continuous fun z : EuclideanSpace ℝ ι => z i := fun i =>
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have hΦc : ContinuousAt Φ (μ, fun a c => ∫ ω, h (Y 0 ω) a * h (Y 0 ω) c ∂P) := by
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun c => ?_
    simp only [hΦ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hGa : ∀ a i, ContinuousAt (fun p : EuclideanSpace ℝ ι × (ι → ι → ℝ) => Gt p.1 a i)
        (μ, fun a c => ∫ ω, h (Y 0 ω) a * h (Y 0 ω) c ∂P) := fun a i =>
      (hG a i).comp_of_eq continuousAt_fst rfl
    refine tendsto_finsetSum _ fun j _ => ((tendsto_finsetSum _ fun i _ => ?_).mul
      (hGa c j))
    refine (hGa a i).mul ?_
    have h1 : Continuous fun p : EuclideanSpace ℝ ι × (ι → ι → ℝ) => p.2 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    have h2 : Continuous fun p : EuclideanSpace ℝ ι × (ι → ι → ℝ) => p.1 i * p.1 j :=
      ((hcoordc i).comp continuous_fst).mul ((hcoordc j).comp continuous_fst)
    exact (h1.sub h2).continuousAt
  have key := theorem_10_3 hpair hΦc
  have hlim : Φ (μ, fun a c => ∫ ω, h (Y 0 ω) a * h (Y 0 ω) c ∂P) =
      fun a c => (Gt μ * covMat P (fun ω => h (Y 0 ω)) * (Gt μ).transpose) a c := by
    have hcov : covMat P (fun ω => h (Y 0 ω)) =
        Matrix.of (fun i j => (∫ ω, h (Y 0 ω) i * h (Y 0 ω) j ∂P) - μ i * μ j) := by
      ext i j
      have hint : ∀ l, Integrable (fun ω => h (Y 0 ω) l) P := fun l =>
        (lln_memLp_two_coord hL l).integrable one_le_two
      rw [clt_covMat_apply hL i j, Matrix.of_apply, hμdef,
        eval_integral_piLp (f := fun ω => h (Y 0 ω)) hint i,
        eval_integral_piLp (f := fun ω => h (Y 0 ω)) hint j]
    rw [hcov]
  rw [hlim] at key
  have hs : ∀ n ω b, Matrix.of (fun i j =>
      bmean n (fun l : Fin (n + 1) => h (Y l ω) i * h (Y l ω) j) b -
        bmean n (fun l : Fin (n + 1) => h (Y l ω)) b i *
          bmean n (fun l : Fin (n + 1) => h (Y l ω)) b j) =
      scov n (fun k => h (Y (bootIdx n k b) ω)) := by
    intro n ω b
    ext i j
    rw [Matrix.of_apply, clt_scov_apply, pb_bmean_apply, pb_bmean_apply]
    rfl
  simp only [hΦ, hs] at key
  exact key

end Hansen.Resampling

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Functions of the pairs bootstrap estimator and the bootstrap t-ratio (Hansen §10.28, p. 294)

* **Theorem 10.18**, second statement (`theorem_10_18_theta`): under Assumptions 7.2 and 7.3,
  `θ̂* = r(β̂*)` satisfies `√n(θ̂* − θ̂) →d* N(0, V_θ)`, `V_θ = R'V_βR`. Assumption 7.3 gives
  differentiability of `r` at `β` only; the delta method is applied in the form for a
  `√n`-consistent centre (`dm_root_n_remainder`, `pbi_isOpOne`).
* **Theorem 10.18**, third statement (`theorem_10_18_t`): under Assumptions 7.2–7.4 the bootstrap
  t-ratio `T* = (θ̂*ⱼ − θ̂ⱼ)/s(θ̂*ⱼ)`, `s(θ̂*ⱼ) = √(n⁻¹[R̂*'V̂*_βR̂*]ⱼⱼ)`, satisfies
  `T* →d* N(0, 1)` for any bootstrap variance estimator with `V̂*_β →p* V_β`; with the sample
  HC0 estimator this is `theorem_10_18_t_hc0` (the bootstrap consistency of the HC0 estimator
  recomputed on each bootstrap sample is not formalised; corrections).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {q : Type*} [Fintype q] [DecidableEq q]

omit [MeasurableSpace Ω] in
/-- The bootstrap least squares estimator is measurable in the draw. -/
theorem pbi_measurable_bootOls (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : Measurable (bootOls y x n ω) :=
  boot_measurable_of_row n (fun J => mulVecE (Matrix.of fun a c =>
    ((n : ℝ) + 1)⁻¹ • ∑ j, x (J j) ω a * x (J j) ω c)⁻¹
    (((n : ℝ) + 1)⁻¹ • ∑ j, y (J j) ω • x (J j) ω)) fun _ => rfl

/-- Under Assumption 7.2, `√n‖β̂ − β‖ = O_p(1)` (Theorem 7.3 and tightness). -/
theorem pbi_isOpOne {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (h : Assumption72 P y x) :
    IsOpOne P fun n ω => Real.sqrt ((n : ℝ) + 1) * (2 * ‖olsB y x (n + 1) ω - projCoef P y x‖) := by
  have h0 := stochorder_isOpOne_of_tendstoInDistribution (theorem_7_3 h)
  intro ε hε
  obtain ⟨M, hM⟩ := h0 ε hε
  refine ⟨2 * M, ((tendsto_add_atTop_nat 1).eventually hM).mono fun n hn =>
    le_trans (measure_mono fun ω hω => ?_) hn⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hω
  push_cast
  linarith

/-- **Theorem 10.18** (Hansen, p. 294), second statement: under Assumptions 7.2 and 7.3,
`θ̂* = r(β̂*)` satisfies `√n(θ̂* − θ̂) →d* N(0, V_θ)`, `V_θ = R'V_βR`. -/
theorem theorem_10_18_theta {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x)) :
    BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
        (r (bootOls y x n ω b) - r (olsB y x (n + 1) ω)))
      (multivariateGaussian 0 (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
        (Rf (projCoef P y x)).transpose)) := by
  obtain ⟨G, hG, hGR⟩ := h3.deriv
  have hμ : TendstoInMeasure P (fun (n : ℕ) ω => olsB y x (n + 1) ω) atTop
      fun _ => projCoef P y x := (eq_7_2 h.toAssumption71).comp (tendsto_add_atTop_nat 1)
  have hcore := dm_core hμ (pbi_isOpOne h) (pbi_measurable_bootOls y x) (theorem_10_18 h)
    h3.meas (dm_root_n_remainder hG)
  have he : ⇑G = mulVecE (Rf (projCoef P y x)) := funext hGR
  rw [he, slutsky_map_multivariateGaussian_mulVecE _ (normal_avar_posSemidef h)] at hcore
  exact hcore

/-! ### The bootstrap t-ratio -/

/-- If `√n(μ̂* − μ̂) →d* ν` then `μ̂* − μ̂ →p* 0`. -/
theorem pbi_prob_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {P : Measure Ω} {μstar : ℕ → Ω → BootSpace → E}
    {μhat : ℕ → Ω → E} (hm : ∀ n ω, Measurable (μstar n ω)) {ν : Measure E}
    [IsProbabilityMeasure ν]
    (hZ : BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
      (μstar n ω b - μhat n ω)) ν) :
    BootTendstoInProb P (fun n ω b => μstar n ω b - μhat n ω) fun _ => 0 := by
  intro ε hε
  rw [tendstoInMeasure_iff_dist]
  intro γ hγ
  obtain ⟨K, hK0, hK⟩ := pm_tight (Z := fun n ω b => Real.sqrt ((n : ℝ) + 1) •
    (μstar n ω b - μhat n ω)) (fun n ω => ((hm n ω).sub_const _).const_smul _) hZ hγ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [dm_tendsto_sqrt.eventually_gt_atTop (K / ε)] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg measureReal_nonneg] at hω ⊢
  refine hω.trans (measureReal_mono (fun b hb => ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq, dist_zero_right] at hb ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_lt_iff₀ hε] at hn
  have : Real.sqrt ((n : ℝ) + 1) * ε < Real.sqrt ((n : ℝ) + 1) * ‖μstar n ω b - μhat n ω‖ :=
    mul_lt_mul_of_pos_left hb (Real.sqrt_pos.2 (by positivity))
  linarith

/-- If `W* →d* ν` and `U* →p* 0` (real) then `W*U* →p* 0`. -/
theorem pbi_prob_mul {P : Measure Ω} {W U : ℕ → Ω → BootSpace → ℝ}
    (hW : ∀ n ω, Measurable (W n ω)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hWd : BootTendstoInDistr P W ν) (hU : BootTendstoInProb P U fun _ => 0) :
    BootTendstoInProb P (fun n ω b => W n ω b * U n ω b) fun _ => 0 := by
  intro ε hε
  rw [tendstoInMeasure_iff_dist]
  intro γ hγ
  obtain ⟨K, hK0, hK⟩ := pm_tight hW hWd (half_pos hγ)
  have hU' := tendstoInMeasure_iff_dist.1 (hU (ε / (K + 1)) (by positivity)) (γ / 2)
    (half_pos hγ)
  have hs := hK.add hU'
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq, sub_zero,
    abs_of_nonneg measureReal_nonneg] at hω ⊢
  have hsub : {b | ε < |W n ω b * U n ω b|} ⊆
      {b | K < ‖W n ω b‖} ∪ {b | ε / (K + 1) < |U n ω b|} := by
    intro b hb
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs] at hb ⊢
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    rw [abs_mul] at hb
    have h1 : |W n ω b| * |U n ω b| ≤ K * (ε / (K + 1)) :=
      mul_le_mul hcon.1 hcon.2 (abs_nonneg _) hK0
    have h2 : K * (ε / (K + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have := (measureReal_mono hsub (μ := bootMeasure)).trans (measureReal_union_le _ _)
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  linarith

omit [DecidableEq q] in
/-- **Theorem 10.18** (Hansen, p. 294), third statement: under Assumptions 7.2, 7.3 and 7.4
(`V_θ > 0`), the bootstrap t-ratio `T* = (θ̂*ⱼ − θ̂ⱼ)/s(θ̂*ⱼ)` with
`s(θ̂*ⱼ) = √(n⁻¹[R(β̂*)'V̂*_βR(β̂*)]ⱼⱼ)` satisfies `T* →d* N(0, 1)` for any bootstrap variance
estimator `V̂*_β →p* V_β` (measurable in the draw). -/
theorem theorem_10_18_t {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vstar : ℕ → Ω → BootSpace → Matrix k k ℝ} (hVm : ∀ n ω, Measurable (Vstar n ω))
    (hV : BootTendstoInProb P (fun n ω b => (fun a c => Vstar n ω b a c : k → k → ℝ))
      fun _ => fun a c => avar P y x (projCoef P y x) a c) (j : q) :
    BootTendstoInDistr P (fun n ω b => (r (bootOls y x n ω b) j - r (olsB y x (n + 1) ω) j) /
        Real.sqrt (((n : ℝ) + 1)⁻¹ * (Rf (bootOls y x n ω b) * Vstar n ω b *
          (Rf (bootOls y x n ω b)).transpose) j j)) (gaussianReal 0 1) := by
  classical
  set β := projCoef P y x with hβ
  set D := (Rf β * avar P y x β * (Rf β).transpose) j j with hDdef
  have hD : 0 < D := h4.diag_pos
  have hcoord : Measurable fun z : EuclideanSpace ℝ q => z j :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable
  set W : ℕ → Ω → BootSpace → ℝ := fun n ω b => Real.sqrt ((n : ℝ) + 1) *
    (r (bootOls y x n ω b) j - r (olsB y x (n + 1) ω) j) with hWdef
  have hWm : ∀ n ω, Measurable (W n ω) := fun n ω =>
    ((hcoord.comp (h3.meas.comp (pbi_measurable_bootOls y x n ω))).sub_const _).const_mul _
  have hW : BootTendstoInDistr P W (gaussianReal 0 D.toNNReal) := by
    have h1 := pm_continuous_map (theorem_10_18_theta h h3)
      (g := fun z => inner ℝ z (EuclideanSpace.single j (1 : ℝ)))
      (continuous_id.inner continuous_const)
    have hl := test_inner_gaussian h4.posSemidef (EuclideanSpace.single j (1 : ℝ))
    rw [test_single_quad] at hl
    rw [hl.map_eq] at h1
    have hfun : ∀ (n : ℕ) ω b, inner ℝ (Real.sqrt ((n : ℝ) + 1) •
        (r (bootOls y x n ω b) - r (olsB y x (n + 1) ω))) (EuclideanSpace.single j (1 : ℝ)) =
        W n ω b := by
      intro n ω b
      simp [hWdef, EuclideanSpace.inner_single_right]
    simp only [hfun] at h1
    exact h1
  have hβstar : BootTendstoInProb P (fun n ω b => bootOls y x n ω b) fun _ => β :=
    dm_prob_of_sub (pbi_prob_sub (pbi_measurable_bootOls y x) (theorem_10_18 h))
      (theorem_10_1 ((eq_7_2 h.toAssumption71).comp (tendsto_add_atTop_nat 1)))
  have hpair := dm_prob_prod hβstar hV
  set Ψ : EuclideanSpace ℝ k × (k → k → ℝ) → ℝ := fun p =>
    (Rf p.1 * Matrix.of p.2 * (Rf p.1).transpose) j j with hΨ
  have hΨc : ContinuousAt Ψ (β, fun a c => avar P y x β a c) := by
    simp only [hΨ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hR : ∀ a i, ContinuousAt (fun p : EuclideanSpace ℝ k × (k → k → ℝ) => Rf p.1 a i)
        (β, fun a c => avar P y x β a c) := fun a i =>
      (h3.cont a i).comp_of_eq continuousAt_fst rfl
    refine tendsto_finsetSum _ fun l _ => ((tendsto_finsetSum _ fun i _ => ?_).mul (hR j l))
    refine (hR j i).mul ?_
    have h1 : Continuous fun p : EuclideanSpace ℝ k × (k → k → ℝ) => p.2 i l :=
      (continuous_apply l).comp ((continuous_apply i).comp continuous_snd)
    exact h1.continuousAt
  have hDstar := theorem_10_3 hpair hΨc
  have hΨβ : Ψ (β, fun a c => avar P y x β a c) = D := rfl
  rw [hΨβ] at hDstar
  have hinvc : ContinuousAt (fun z : ℝ => (Real.sqrt z)⁻¹) D :=
    (Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_ne_zero'.2 hD)
  have hinv := theorem_10_3 hDstar hinvc
  have hU : BootTendstoInProb P (fun n ω b =>
      (Real.sqrt (Ψ (bootOls y x n ω b, fun a c => Vstar n ω b a c)))⁻¹ - (Real.sqrt D)⁻¹)
      fun _ => 0 := by
    intro ε hε
    simpa only [Real.dist_eq, sub_zero] using hinv ε hε
  have hprod := pbi_prob_mul hWm hW hU
  have hscaled : BootTendstoInDistr P (fun n ω b => W n ω b * (Real.sqrt D)⁻¹)
      (gaussianReal 0 1) := by
    have h1 := pm_continuous_map hW (g := fun w => w * (Real.sqrt D)⁻¹)
      (continuous_id.mul continuous_const)
    have hmap : (gaussianReal 0 D.toNNReal).map (fun w => w * (Real.sqrt D)⁻¹) =
        gaussianReal 0 1 := by
      rw [gaussianReal_map_mul_const, mul_zero]
      congr 1
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hD.le, NNReal.coe_one,
        inv_pow, Real.sq_sqrt hD.le]
      exact inv_mul_cancel₀ hD.ne'
    rw [hmap] at h1
    exact h1
  have hTeq : ∀ n ω b, (r (bootOls y x n ω b) j - r (olsB y x (n + 1) ω) j) /
      Real.sqrt (((n : ℝ) + 1)⁻¹ * (Rf (bootOls y x n ω b) * Vstar n ω b *
        (Rf (bootOls y x n ω b)).transpose) j j) =
      W n ω b * (Real.sqrt (Ψ (bootOls y x n ω b, fun a c => Vstar n ω b a c)))⁻¹ := by
    intro n ω b
    have := inf_div_sqrt_eq (r (bootOls y x n ω b) j - r (olsB y x (n + 1) ω) j)
      ((Rf (bootOls y x n ω b) * Vstar n ω b * (Rf (bootOls y x n ω b)).transpose) j j)
      (Nat.succ_pos n)
    push_cast at this
    rw [this, div_eq_mul_inv]
    rfl
  have hTm : ∀ n ω, Measurable fun b =>
      W n ω b * (Real.sqrt (Ψ (bootOls y x n ω b, fun a c => Vstar n ω b a c)))⁻¹ := by
    intro n ω
    have hR : Measurable fun b => Rf (bootOls y x n ω b) :=
      h3.measR.comp (pbi_measurable_bootOls y x n ω)
    have hRt : Measurable fun b => (Rf (bootOls y x n ω b)).transpose :=
      Measurable.of_eval_matrix _ fun i l => hR.eval_matrix
    have hM : Measurable fun b => Rf (bootOls y x n ω b) * Vstar n ω b *
        (Rf (bootOls y x n ω b)).transpose :=
      setup_measurable_matMul (setup_measurable_matMul hR (hVm n ω)) hRt
    have hMj : Measurable fun b => (Rf (bootOls y x n ω b) * Vstar n ω b *
        (Rf (bootOls y x n ω b)).transpose) j j := hM.eval_matrix
    exact (hWm n ω).mul (Real.continuous_sqrt.measurable.comp hMj).inv
  have hfinal := pm_slutsky (Z := fun n ω b => W n ω b * (Real.sqrt D)⁻¹)
    (W := fun n ω b => W n ω b *
      (Real.sqrt (Ψ (bootOls y x n ω b, fun a c => Vstar n ω b a c)))⁻¹)
    (fun n ω => (hWm n ω).mul_const _) hTm hscaled ?_
  · simp only [← hTeq] at hfinal
    exact hfinal
  intro ε hε
  refine (hprod ε hε).congr_left fun n => ae_of_all _ fun ω => ?_
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_abs, mul_sub]

omit [DecidableEq q] in
/-- **Theorem 10.18**, third statement, with the sample HC0 variance estimator `V̂_β` (an
instance of the hypothesis `V̂*_β →p* V_β` of `theorem_10_18_t`, by Theorem 7.6 and
Theorem 10.1). -/
theorem theorem_10_18_t_hc0 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef) (j : q) :
    BootTendstoInDistr P (fun n ω b => (r (bootOls y x n ω b) j - r (olsB y x (n + 1) ω) j) /
        Real.sqrt (((n : ℝ) + 1)⁻¹ * (Rf (bootOls y x n ω b) * vHC0 y x (n + 1) ω *
          (Rf (bootOls y x n ω b)).transpose) j j)) (gaussianReal 0 1) := by
  classical
  have hV : TendstoInMeasure P (fun (n : ℕ) ω => (fun a c => vHC0 y x (n + 1) ω a c :
      k → k → ℝ)) atTop (fun _ => fun a c => avar P y x (projCoef P y x) a c) :=
    modes_tendstoInMeasure_pi_iff.2 fun a => modes_tendstoInMeasure_pi_iff.2 fun c =>
      ((theorem_7_6 h).2 a c).comp (tendsto_add_atTop_nat 1)
  exact theorem_10_18_t h h3 h4 (Vstar := fun n ω _ => vHC0 y x (n + 1) ω)
    (fun _ _ => measurable_const) (theorem_10_1 hV) j

end Hansen.Resampling

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic validity of percentile intervals and bootstrap tests (Hansen §§10.16, 10.19, 10.21)

The bootstrap quantile `q*_α` of a bootstrap statistic is the `α`-quantile of its conditional
law, `q*_α = inf {x : P*[S* ≤ x] ≥ α}` (`bootQuantile`, the ideal bootstrap `B = ∞`).

* `qt_continuous_cdf`, `qt_exists_cdf_eq`: a continuously distributed (atomless) limit has a
  continuous distribution function taking every value in `(0, 1)`.
* `qt_concentration`: if `Z*ₙ →d* ξ` (distribution-function form) then any `α`-quantile `Qₙ` of
  the conditional law of `Z*ₙ` lies, with probability tending to one, between any `a`, `b` with
  `H(a) < α < H(b)` (`H` the cdf of `ξ`): Hansen's "the quantiles of `T*` converge in probability
  to those of `ξ`", in the form that needs no uniqueness of the quantile.
* `qt_two_sided`, `qt_one_sided_gt`: if `Tₙ →d ξ` and `Lₙ`, `Uₙ` concentrate at the levels
  `α_L ≤ α_U` then `P[Lₙ ≤ Tₙ ≤ Uₙ] → α_U − α_L`, and `P[Uₙ < Tₙ] → 1 − α_U`.
* **Theorem 10.13** (`theorem_10_13`): the percentile interval has asymptotic coverage `1 − α`
  when `ξ` is continuously distributed and symmetric.
* **Theorem 10.14** (`theorem_10_14`): the percentile-t interval has asymptotic coverage `1 − α`
  when `ξ` is continuously distributed.
* **Theorem 10.16** (`theorem_10_16`, `theorem_10_16_quantile`): the bootstrap t-test has
  asymptotic size `α`; the bootstrap critical value converges to the `1 − α` quantile of `|ξ|`
  when that quantile is unique (as printed the uniqueness is not stated; corrections).

The sample-side hypotheses are convergence in distribution (Mathlib's `TendstoInDistribution`,
equivalent to Hansen's distribution-function definition by F4 `cdf_tendstoInDistribution_iff`),
the bootstrap-side ones `BootTendstoInDistr` (converted by `pm_cdf_of_bootTendstoInDistr`).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics
open scoped ENNReal

/-! ### Continuous limit distributions -/

/-- An atomless law on `ℝ` has a continuous distribution function. -/
theorem qt_continuous_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Continuous (cdf ν) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hm : Monotone (cdf ν) := (cdf ν).mono
  rw [hm.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have hs := StieltjesFunction.measure_singleton (cdf ν) x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at hs
  exact le_antisymm (hm.leftLim_le le_rfl) hs

/-- A continuous distribution function takes every value in `(0, 1)`. -/
theorem qt_exists_cdf_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ∃ x, cdf ν x = t := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds h1)).exists
  exact intermediate_value_univ a b (qt_continuous_cdf ν) ⟨ha.le, hb.le⟩

/-- `P[Tₙ ≤ x] → F(x)` for all `x`, with `F` continuous, implies `P[Tₙ < x] → F(x)`. -/
theorem qt_tendsto_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℕ → Ω → ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    (hT : ∀ x, Tendsto (fun n => P.real {ω | T n ω ≤ x}) atTop (𝓝 (F x))) (x : ℝ) :
    Tendsto (fun n => P.real {ω | T n ω < x}) atTop (𝓝 (F x)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hF.continuousAt (x := x)) (F x - c)
      (by linarith)
    have h1 : c < F (x - δ / 2) := by
      have := @hball (x - δ / 2) (by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith)
      rw [Real.dist_eq, abs_lt] at this
      linarith
    filter_upwards [(tendsto_order.1 (hT (x - δ / 2))).1 c h1] with n hn
    refine hn.trans_le (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  · filter_upwards [(tendsto_order.1 (hT x)).2 c hc] with n hn
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans_lt hn
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.le

/-- A law `ν` with `ν ∘ (−·)⁻¹ = ν` (symmetric about zero) and no atoms has
`H(−x) = 1 − H(x)`. -/
theorem qt_cdf_neg (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hsymm : ν.map (fun x => -x) = ν) (x : ℝ) : cdf ν (-x) = 1 - cdf ν x := by
  rw [cdf_eq_real, cdf_eq_real]
  conv_lhs => rw [← hsymm]
  rw [map_measureReal_apply measurable_neg measurableSet_Iic]
  have hpre : (fun y : ℝ => -y) ⁻¹' Set.Iic (-x) = (Set.Iio x)ᶜ := by
    ext y
    simp
  rw [hpre, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_congr Iio_ae_eq_Iic]

/-! ### Coverage of random intervals -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `P(Sₙ) → 0` in `ℝ≥0∞` implies `P.real(Sₙ) → 0`. -/
theorem qt_real_tendsto_zero {P : Measure Ω} [IsFiniteMeasure P] {S : ℕ → Set Ω}
    (h : Tendsto (fun n => P (S n)) atTop (𝓝 0)) :
    Tendsto (fun n => P.real (S n)) atTop (𝓝 0) := by
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [Function.comp_def, measureReal_def] using this

/-- **Two-sided coverage.** If `P[Tₙ ≤ x] → H(x)` for a continuous `H` (the cdf of an atomless
`ν`) and the random endpoints `Lₙ`, `Uₙ` concentrate at the levels `0 < α_L ≤ α_U < 1` (for
`H(a) < α < H(b)`, `P[a ≤ Lₙ ≤ b] → 1`), then `P[Lₙ ≤ Tₙ ≤ Uₙ] → α_U − α_L`. -/
theorem qt_two_sided {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ}
    (hTm : ∀ n, Measurable (T n)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hT : ∀ x, Tendsto (fun n => P.real {ω | T n ω ≤ x}) atTop
      (𝓝 (cdf ν x)))
    {L U : ℕ → Ω → ℝ} {αL αU : ℝ} (hL0 : 0 < αL) (hLU : αL ≤ αU) (hU1 : αU < 1)
    (hL : ∀ a b, cdf ν a < αL → αL < cdf ν b →
      Tendsto (fun n => P {ω | ¬(a ≤ L n ω ∧ L n ω ≤ b)}) atTop (𝓝 0))
    (hU : ∀ a b, cdf ν a < αU → αU < cdf ν b →
      Tendsto (fun n => P {ω | ¬(a ≤ U n ω ∧ U n ω ≤ b)}) atTop (𝓝 0)) :
    Tendsto (fun n => P.real {ω | L n ω ≤ T n ω ∧ T n ω ≤ U n ω}) atTop (𝓝 (αU - αL)) := by
  have hFc := qt_continuous_cdf ν
  have hlt := qt_tendsto_lt hFc hT
  have hmono : Monotone (cdf ν) := (cdf ν).mono
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · set η := min (min ((αU - αL - c) / 4) ((1 - αU) / 2)) (αL / 2) with hη
    have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have hη1 : η ≤ (αU - αL - c) / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hη2 : η ≤ (1 - αU) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hη3 : η ≤ αL / 2 := min_le_right _ _
    obtain ⟨bL, hbL⟩ := qt_exists_cdf_eq ν (t := αL + η) (by linarith) (by linarith)
    obtain ⟨aU, haU⟩ := qt_exists_cdf_eq ν (t := αU - η) (by linarith) (by linarith)
    obtain ⟨a', ha'⟩ := qt_exists_cdf_eq ν (t := αL / 2) (by linarith) (by linarith)
    obtain ⟨b', hb'⟩ := qt_exists_cdf_eq ν (t := (αU + 1) / 2) (by linarith) (by linarith)
    have hbadL := qt_real_tendsto_zero (hL a' bL (by linarith) (by linarith))
    have hbadU := qt_real_tendsto_zero (hU aU b' (by linarith) (by linarith))
    have hlim := (((hT aU).sub (hT bL)).sub hbadL).sub hbadU
    rw [haU, hbL, sub_zero, sub_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).1 c (by linarith)] with n hn
    refine hn.trans_le ?_
    have hsub : {ω | T n ω ≤ aU} ⊆ (({ω | L n ω ≤ T n ω ∧ T n ω ≤ U n ω} ∪
        {ω | T n ω ≤ bL}) ∪ {ω | ¬(a' ≤ L n ω ∧ L n ω ≤ bL)}) ∪
        {ω | ¬(aU ≤ U n ω ∧ U n ω ≤ b')} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_cases hl : a' ≤ L n ω ∧ L n ω ≤ bL
      · by_cases hu : aU ≤ U n ω ∧ U n ω ≤ b'
        · by_cases ht : T n ω ≤ bL
          · exact Or.inl (Or.inl (Or.inr ht))
          · exact Or.inl (Or.inl (Or.inl ⟨by linarith [hl.2], by linarith [hu.1]⟩))
        · exact Or.inr hu
      · exact Or.inl (Or.inr hl)
    have := (measureReal_mono hsub (μ := P)).trans ((measureReal_union_le _ _).trans
      (add_le_add_left ((measureReal_union_le _ _).trans
        (add_le_add_left (measureReal_union_le _ _) _)) _))
    linarith
  · set η := min (min ((c - (αU - αL)) / 4) ((1 - αU) / 2)) (αL / 2) with hη
    have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have hη1 : η ≤ (c - (αU - αL)) / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hη2 : η ≤ (1 - αU) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hη3 : η ≤ αL / 2 := min_le_right _ _
    obtain ⟨aL, haL⟩ := qt_exists_cdf_eq ν (t := αL - η) (by linarith) (by linarith)
    obtain ⟨bU, hbU⟩ := qt_exists_cdf_eq ν (t := αU + η) (by linarith) (by linarith)
    obtain ⟨b'', hb''⟩ := qt_exists_cdf_eq ν (t := (αL + 1) / 2) (by linarith) (by linarith)
    obtain ⟨a'', ha''⟩ := qt_exists_cdf_eq ν (t := αU / 2) (by linarith) (by linarith)
    have hab : aL < bU := hmono.reflect_lt (by linarith)
    have hbadL := qt_real_tendsto_zero (hL aL b'' (by linarith) (by linarith))
    have hbadU := qt_real_tendsto_zero (hU a'' bU (by linarith) (by linarith))
    have hlim := (((hT bU).sub (hlt aL)).add hbadL).add hbadU
    rw [haL, hbU, add_zero, add_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).2 c (by linarith)] with n hn
    refine lt_of_le_of_lt ?_ hn
    have hsub : {ω | L n ω ≤ T n ω ∧ T n ω ≤ U n ω} ⊆
        (({ω | T n ω ≤ bU} \ {ω | T n ω < aL}) ∪ {ω | ¬(aL ≤ L n ω ∧ L n ω ≤ b'')}) ∪
          {ω | ¬(a'' ≤ U n ω ∧ U n ω ≤ bU)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff] at hω ⊢
      by_cases hl : aL ≤ L n ω ∧ L n ω ≤ b''
      · by_cases hu : a'' ≤ U n ω ∧ U n ω ≤ bU
        · exact Or.inl (Or.inl ⟨by linarith [hω.2, hu.2], not_lt.2 (by linarith [hω.1, hl.1])⟩)
        · exact Or.inr hu
      · exact Or.inl (Or.inr hl)
    have hdiff : P.real ({ω | T n ω ≤ bU} \ {ω | T n ω < aL}) =
        P.real {ω | T n ω ≤ bU} - P.real {ω | T n ω < aL} :=
      measureReal_sdiff (fun ω (hω : T n ω < aL) => (hω.trans hab).le)
        (measurableSet_lt (hTm n) measurable_const)
    have := (measureReal_mono hsub (μ := P)).trans ((measureReal_union_le _ _).trans
      (add_le_add_left (measureReal_union_le _ _) _))
    linarith

/-- **One-sided rejection probability.** Under the hypotheses of `qt_two_sided` for `Uₙ` at level
`0 < α_U < 1`, `P[Uₙ < Tₙ] → 1 − α_U`. -/
theorem qt_one_sided_gt {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ}
    (hTm : ∀ n, Measurable (T n)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hT : ∀ x, Tendsto (fun n => P.real {ω | T n ω ≤ x}) atTop
      (𝓝 (cdf ν x)))
    {U : ℕ → Ω → ℝ} {αU : ℝ} (hU0 : 0 < αU) (hU1 : αU < 1)
    (hU : ∀ a b, cdf ν a < αU → αU < cdf ν b →
      Tendsto (fun n => P {ω | ¬(a ≤ U n ω ∧ U n ω ≤ b)}) atTop (𝓝 0)) :
    Tendsto (fun n => P.real {ω | U n ω < T n ω}) atTop (𝓝 (1 - αU)) := by
  have hgt : ∀ x n, P.real {ω | x < T n ω} = 1 - P.real {ω | T n ω ≤ x} := fun x n => by
    have h := probReal_compl_eq_one_sub (μ := P) (measurableSet_le (hTm n) measurable_const)
      (s := {ω | T n ω ≤ x})
    rw [← h]
    congr 1
    ext ω
    simp
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · set η := min ((1 - αU - c) / 2) ((1 - αU) / 2) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have hη1 : η ≤ (1 - αU - c) / 2 := min_le_left _ _
    have hη2 : η ≤ (1 - αU) / 2 := min_le_right _ _
    obtain ⟨b, hb⟩ := qt_exists_cdf_eq ν (t := αU + η) (by linarith) (by linarith)
    obtain ⟨a', ha'⟩ := qt_exists_cdf_eq ν (t := αU / 2) (by linarith) (by linarith)
    have hbad := qt_real_tendsto_zero (hU a' b (by linarith) (by linarith))
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hT b)).sub hbad
    rw [hb, sub_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).1 c (by linarith)] with n hn
    refine hn.trans_le ?_
    rw [← hgt]
    have hsub : {ω | b < T n ω} ⊆ {ω | U n ω < T n ω} ∪ {ω | ¬(a' ≤ U n ω ∧ U n ω ≤ b)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_cases hu : a' ≤ U n ω ∧ U n ω ≤ b
      · exact Or.inl (by linarith [hu.2])
      · exact Or.inr hu
    have := (measureReal_mono hsub (μ := P)).trans (measureReal_union_le _ _)
    linarith
  · set η := min ((c - (1 - αU)) / 2) (αU / 2) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have hη1 : η ≤ (c - (1 - αU)) / 2 := min_le_left _ _
    have hη2 : η ≤ αU / 2 := min_le_right _ _
    obtain ⟨a, ha⟩ := qt_exists_cdf_eq ν (t := αU - η) (by linarith) (by linarith)
    obtain ⟨b', hb'⟩ := qt_exists_cdf_eq ν (t := (αU + 1) / 2) (by linarith) (by linarith)
    have hbad := qt_real_tendsto_zero (hU a b' (by linarith) (by linarith))
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hT a)).add hbad
    rw [ha, add_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).2 c (by linarith)] with n hn
    refine lt_of_le_of_lt ?_ hn
    rw [← hgt]
    have hsub : {ω | U n ω < T n ω} ⊆ {ω | a < T n ω} ∪ {ω | ¬(a ≤ U n ω ∧ U n ω ≤ b')} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_cases hu : a ≤ U n ω ∧ U n ω ≤ b'
      · exact Or.inl (by linarith [hu.1])
      · exact Or.inr hu
    have := (measureReal_mono hsub (μ := P)).trans (measureReal_union_le _ _)
    linarith

/-! ### Bootstrap quantiles -/

/-- The `α`-quantile `q*_α = inf {x : P*[S* ≤ x] ≥ α}` of a bootstrap statistic (Hansen,
(10.8), p. 267, with `B = ∞`). -/
noncomputable def bootQuantile (S : BootSpace → ℝ) (α : ℝ) : ℝ :=
  sInf {x | α ≤ bootMeasure.real {b | S b ≤ x}}

/-- The defining property of the bootstrap quantile, `0 < α < 1`: `P*[S* ≤ x] < α` implies
`x ≤ q*_α`, and `P*[S* ≤ x] ≥ α` implies `q*_α ≤ x`. -/
theorem qt_quantile_spec {S : BootSpace → ℝ} (hS : Measurable S) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) (x : ℝ) :
    (bootMeasure.real {b | S b ≤ x} < α → x ≤ bootQuantile S α) ∧
      (α ≤ bootMeasure.real {b | S b ≤ x} → bootQuantile S α ≤ x) := by
  have hG : ∀ y, bootMeasure.real {b | S b ≤ y} = cdf (bootMeasure.map S) y := fun y =>
    (cdf_map_eq hS.aemeasurable y).symm
  have hmono : Monotone (cdf (bootMeasure.map S)) := (cdf _).mono
  obtain ⟨y₁, hy₁⟩ := ((tendsto_cdf_atTop (bootMeasure.map S)).eventually
    (lt_mem_nhds h1)).exists
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atBot.1 ((tendsto_cdf_atBot (bootMeasure.map S)).eventually
    (gt_mem_nhds h0))
  have hne : {y | α ≤ bootMeasure.real {b | S b ≤ y}}.Nonempty := ⟨y₁, by
    simp only [Set.mem_ofPred_eq, hG]
    exact hy₁.le⟩
  have hbdd : BddBelow {y | α ≤ bootMeasure.real {b | S b ≤ y}} := ⟨y₀, fun y hy => by
    simp only [Set.mem_ofPred_eq, hG] at hy
    by_contra hc
    exact absurd hy (not_le.2 (hy₀ y (not_le.1 hc).le))⟩
  refine ⟨fun hx => le_csInf hne fun y hy => ?_, fun hx => csInf_le hbdd hx⟩
  simp only [Set.mem_ofPred_eq, hG] at hy hx
  by_contra hc
  exact absurd (hmono (not_le.1 hc).le) (not_le.2 (hx.trans_le hy))

/-- The quantile of an affine image: the `α`-quantile of `c(S* − t)`, `c > 0`, is
`c(q*_α − t)` in the sense of `qt_quantile_spec` (quantile equivariance, p. 278). -/
theorem qt_quantile_affine {S : BootSpace → ℝ} (hS : Measurable S) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {c t : ℝ} (hc : 0 < c) (x : ℝ) :
    (bootMeasure.real {b | c * (S b - t) ≤ x} < α → x ≤ c * (bootQuantile S α - t)) ∧
      (α ≤ bootMeasure.real {b | c * (S b - t) ≤ x} → c * (bootQuantile S α - t) ≤ x) := by
  have hset : {b | c * (S b - t) ≤ x} = {b | S b ≤ t + x / c} := by
    ext b
    simp only [Set.mem_ofPred_eq]
    rw [← le_div_iff₀' hc]
    constructor <;> intro h <;> linarith
  have hspec := qt_quantile_spec hS h0 h1 (t + x / c)
  rw [hset]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hspec.1 h
    rw [← div_le_iff₀' hc]
    linarith
  · have := hspec.2 h
    rw [← le_div_iff₀' hc]
    linarith

/-- **Concentration of bootstrap quantiles.** If `Z*ₙ →d* ξ` in the distribution-function form
and `Qₙ` is an `α`-quantile of the conditional law of `Z*ₙ`, then `P[a ≤ Qₙ ≤ b] → 1` whenever
`H(a) < α < H(b)`. -/
theorem qt_concentration {P : Measure Ω} {Z : ℕ → Ω → BootSpace → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [NullSingletonClass ν] (hZ : BootTendstoInDistrCdf P Z ν)
    {α : ℝ} {Q : ℕ → Ω → ℝ}
    (hQ : ∀ n ω x, (bootMeasure.real {b | Z n ω b ≤ x} < α → x ≤ Q n ω) ∧
      (α ≤ bootMeasure.real {b | Z n ω b ≤ x} → Q n ω ≤ x))
    {a b : ℝ} (ha : cdf ν a < α) (hb : α < cdf ν b) :
    Tendsto (fun n => P {ω | ¬(a ≤ Q n ω ∧ Q n ω ≤ b)}) atTop (𝓝 0) := by
  have h1 := tendstoInMeasure_iff_dist.1 (hZ a (measure_singleton a)) (α - cdf ν a)
    (by linarith)
  have h2 := tendstoInMeasure_iff_dist.1 (hZ b (measure_singleton b)) (cdf ν b - α)
    (by linarith)
  have h12 := h1.add h2
  rw [add_zero] at h12
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h12 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq, ← cdf_eq_real] at hω ⊢
  rw [not_and_or, not_le, not_le] at hω
  rcases hω with hω | hω
  · left
    have : α ≤ bootMeasure.real {b | Z n ω b ≤ a} := by
      by_contra hc
      exact absurd ((hQ n ω a).1 (not_le.1 hc)) (not_le.2 hω)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · right
    have : bootMeasure.real {b' | Z n ω b' ≤ b} < α := by
      by_contra hc
      exact absurd ((hQ n ω b).2 (not_lt.1 hc)) (not_le.2 hω)
    rw [abs_of_neg (by linarith)]
    linarith

/-- Convergence in distribution to an atomless law, in the distribution-function form
(F4 `cdf_tendstoInDistribution_iff`). -/
theorem qt_cdf_of_tendstoInDistribution {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} (hTm : ∀ n, Measurable (T n)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (h : TendstoInDistribution T atTop id (fun _ => P) ν) (x : ℝ) :
    Tendsto (fun n => P.real {ω | T n ω ≤ x}) atTop (𝓝 (cdf ν x)) := by
  have hiff := (cdf_tendstoInDistribution_iff (P := fun _ => P) (P' := ν) (Z := id)
    (fun n => (hTm n).aemeasurable) aemeasurable_id).1 h x
  have hF : (fun v => ν.real {ω | id ω ≤ v}) = cdf ν := funext fun v => (cdf_eq_real ν v).symm
  rw [hF] at hiff
  have := hiff ((qt_continuous_cdf ν).continuousAt)
  have he : ν.real {ω | id ω ≤ x} = cdf ν x := by
    rw [cdf_eq_real]
    rfl
  rwa [he] at this

/-! ### Theorems 10.13, 10.14 and 10.16 -/

/-- **Theorem 10.13** (Hansen, p. 278): if `aₙ(θ̂ − θ) →d ξ` (10.18) and
`aₙ(θ̂* − θ̂) →d* ξ` (10.19), with `ξ` continuously distributed and symmetric about zero, the
percentile interval `C^pc = [q*_{α/2}, q*_{1−α/2}]` satisfies `P[θ ∈ C^pc] → 1 − α`. (No
uniqueness of the quantiles of `ξ` is needed.) -/
theorem theorem_10_13 {P : Measure Ω} [IsProbabilityMeasure P] {θhat : ℕ → Ω → ℝ}
    (hθm : ∀ n, Measurable (θhat n)) {θ : ℝ} {θstar : ℕ → Ω → BootSpace → ℝ}
    (hθs : ∀ n ω, Measurable (θstar n ω)) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hsymm : ν.map (fun x => -x) = ν)
    (h18 : TendstoInDistribution (fun n ω => a n * (θhat n ω - θ)) atTop id (fun _ => P) ν)
    (h19 : BootTendstoInDistr P (fun n ω b => a n * (θstar n ω b - θhat n ω)) ν)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | bootQuantile (θstar n ω) (α / 2) ≤ θ ∧
      θ ≤ bootQuantile (θstar n ω) (1 - α / 2)}) atTop (𝓝 (1 - α)) := by
  have hTm : ∀ n, Measurable fun ω => a n * (θhat n ω - θ) := fun n =>
    ((hθm n).sub_const θ).const_mul (a n)
  have hT := qt_cdf_of_tendstoInDistribution hTm h18
  have hZ := pm_cdf_of_bootTendstoInDistr
    (fun n ω => ((hθs n ω).sub_const _).const_mul _) h19
  set Q : ℝ → ℕ → Ω → ℝ := fun β n ω => a n * (bootQuantile (θstar n ω) β - θhat n ω)
    with hQ
  have hconc : ∀ β, 0 < β → β < 1 → ∀ c d, cdf ν c < β → β < cdf ν d →
      Tendsto (fun n => P {ω | ¬(c ≤ Q β n ω ∧ Q β n ω ≤ d)}) atTop (𝓝 0) :=
    fun β h0 h1 c d hc hd => qt_concentration hZ
      (fun n ω x => qt_quantile_affine (hθs n ω) h0 h1 (ha n) x) hc hd
  have hneg := qt_cdf_neg ν hsymm
  have hflip : ∀ β, 0 < β → β < 1 → ∀ c d, cdf ν c < 1 - β → 1 - β < cdf ν d →
      Tendsto (fun n => P {ω | ¬(c ≤ -Q β n ω ∧ -Q β n ω ≤ d)}) atTop (𝓝 0) := by
    intro β h0 h1 c d hc hd
    have := hconc β h0 h1 (-d) (-c) (by rw [hneg]; linarith) (by rw [hneg]; linarith)
    refine this.congr fun n => ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, neg_le, le_neg]
    tauto
  have hL : ∀ c d, cdf ν c < α / 2 → α / 2 < cdf ν d →
      Tendsto (fun n => P {ω | ¬(c ≤ -Q (1 - α / 2) n ω ∧ -Q (1 - α / 2) n ω ≤ d)}) atTop
        (𝓝 0) := fun c d hc hd =>
    hflip (1 - α / 2) (by linarith) (by linarith) c d (by linarith) (by linarith)
  have hU : ∀ c d, cdf ν c < 1 - α / 2 → 1 - α / 2 < cdf ν d →
      Tendsto (fun n => P {ω | ¬(c ≤ -Q (α / 2) n ω ∧ -Q (α / 2) n ω ≤ d)}) atTop
        (𝓝 0) := fun c d hc hd => hflip (α / 2) (by linarith) (by linarith) c d hc hd
  have h := qt_two_sided hTm hT (L := fun n ω => -Q (1 - α / 2) n ω)
    (U := fun n ω => -Q (α / 2) n ω) (by linarith) (by linarith) (by linarith) hL hU
  rw [show 1 - α / 2 - α / 2 = 1 - α by ring] at h
  refine h.congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, hQ]
  have key : ∀ u v, a n * u ≤ a n * v ↔ u ≤ v := fun u v => mul_le_mul_iff_right₀ (ha n)
  have e1 : -(a n * (bootQuantile (θstar n ω) (1 - α / 2) - θhat n ω)) ≤
      a n * (θhat n ω - θ) ↔ θ ≤ bootQuantile (θstar n ω) (1 - α / 2) := by
    rw [show -(a n * (bootQuantile (θstar n ω) (1 - α / 2) - θhat n ω)) =
      a n * (θhat n ω - bootQuantile (θstar n ω) (1 - α / 2)) by ring, key]
    constructor <;> intro h <;> linarith
  have e2 : a n * (θhat n ω - θ) ≤ -(a n * (bootQuantile (θstar n ω) (α / 2) - θhat n ω)) ↔
      bootQuantile (θstar n ω) (α / 2) ≤ θ := by
    rw [show -(a n * (bootQuantile (θstar n ω) (α / 2) - θhat n ω)) =
      a n * (θhat n ω - bootQuantile (θstar n ω) (α / 2)) by ring, key]
    constructor <;> intro h <;> linarith
  rw [e1, e2]
  exact and_comm

/-- **Theorem 10.14** (Hansen, p. 285): if `T = (θ̂ − θ)/s(θ̂) →d ξ` (10.30) and the bootstrap
t-ratio `T* →d* ξ` (10.31) with `ξ` continuously distributed, the percentile-t interval
`C^pt = [θ̂ − s(θ̂)q*_{1−α/2}, θ̂ − s(θ̂)q*_{α/2}]` (`q*` the quantiles of `T*`) satisfies
`P[θ ∈ C^pt] → 1 − α`. -/
theorem theorem_10_14 {P : Measure Ω} [IsProbabilityMeasure P] {θhat s : ℕ → Ω → ℝ}
    (hθm : ∀ n, Measurable (θhat n)) (hsm : ∀ n, Measurable (s n)) (hs : ∀ n ω, 0 < s n ω)
    {θ : ℝ} {Tstar : ℕ → Ω → BootSpace → ℝ} (hTs : ∀ n ω, Measurable (Tstar n ω))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (h30 : TendstoInDistribution (fun n ω => (θhat n ω - θ) / s n ω) atTop id (fun _ => P) ν)
    (h31 : BootTendstoInDistr P Tstar ν) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | θhat n ω - s n ω * bootQuantile (Tstar n ω) (1 - α / 2) ≤ θ ∧
      θ ≤ θhat n ω - s n ω * bootQuantile (Tstar n ω) (α / 2)}) atTop (𝓝 (1 - α)) := by
  have hTm : ∀ n, Measurable fun ω => (θhat n ω - θ) / s n ω := fun n =>
    ((hθm n).sub_const θ).div (hsm n)
  have hT := qt_cdf_of_tendstoInDistribution hTm h30
  have hZ := pm_cdf_of_bootTendstoInDistr hTs h31
  have hconc : ∀ β, 0 < β → β < 1 → ∀ c d, cdf ν c < β → β < cdf ν d →
      Tendsto (fun n => P {ω | ¬(c ≤ bootQuantile (Tstar n ω) β ∧
        bootQuantile (Tstar n ω) β ≤ d)}) atTop (𝓝 0) :=
    fun β h0 h1 c d hc hd => qt_concentration hZ
      (fun n ω x => qt_quantile_spec (hTs n ω) h0 h1 x) hc hd
  have h := qt_two_sided hTm hT (L := fun n ω => bootQuantile (Tstar n ω) (α / 2))
    (U := fun n ω => bootQuantile (Tstar n ω) (1 - α / 2)) (by linarith) (by linarith)
    (by linarith) (hconc (α / 2) (by linarith) (by linarith))
    (hconc (1 - α / 2) (by linarith) (by linarith))
  rw [show 1 - α / 2 - α / 2 = 1 - α by ring] at h
  refine h.congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  have e1 : bootQuantile (Tstar n ω) (α / 2) ≤ (θhat n ω - θ) / s n ω ↔
      θ ≤ θhat n ω - s n ω * bootQuantile (Tstar n ω) (α / 2) := by
    rw [le_div_iff₀ (hs n ω)]
    constructor <;> intro h <;> linarith
  have e2 : (θhat n ω - θ) / s n ω ≤ bootQuantile (Tstar n ω) (1 - α / 2) ↔
      θhat n ω - s n ω * bootQuantile (Tstar n ω) (1 - α / 2) ≤ θ := by
    rw [div_le_iff₀ (hs n ω)]
    constructor <;> intro h <;> linarith
  rw [e1, e2]
  exact and_comm

/-- The law of `|ξ|` has no atoms when `ξ` has none. -/
theorem qt_nullSingleton_abs (ν : Measure ℝ) [NullSingletonClass ν] :
    NullSingletonClass (ν.map fun x => |x|) := by
  refine ⟨fun x => ?_⟩
  rw [Measure.map_apply continuous_abs.measurable (measurableSet_singleton x)]
  refine measure_mono_null (t := {x} ∪ {-x}) (fun y hy => ?_)
    (measure_union_null (measure_singleton x) (measure_singleton (-x)))
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union] at hy ⊢
  exact eq_or_eq_neg_of_abs_eq hy

/-- **Theorem 10.16** (Hansen, p. 287), the size statement: if `T →d ξ` (10.30) and
`T* →d* ξ` (10.31) with `ξ` continuously distributed, the bootstrap test "reject if
`|T| > q*_{1−α}`", `q*_{1−α}` the `1 − α` quantile of `|T*|`, has `P[|T| > q*_{1−α}] → α`. -/
theorem theorem_10_16 {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ}
    (hTm : ∀ n, Measurable (T n)) {Tstar : ℕ → Ω → BootSpace → ℝ}
    (hTs : ∀ n ω, Measurable (Tstar n ω)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (h30 : TendstoInDistribution T atTop id (fun _ => P) ν)
    (h31 : BootTendstoInDistr P Tstar ν) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | bootQuantile (fun b => |Tstar n ω b|) (1 - α) < |T n ω|})
      atTop (𝓝 α) := by
  set ν₁ := ν.map fun x => |x| with hν₁
  have : NullSingletonClass ν₁ := qt_nullSingleton_abs ν
  have hTm' : ∀ n, Measurable fun ω => |T n ω| := fun n => continuous_abs.measurable.comp (hTm n)
  have h30' : TendstoInDistribution (fun n ω => |T n ω|) atTop id (fun _ => P) ν₁ :=
    slutsky_tendstoInDistribution_id_of_hasLaw (h30.continuous_comp continuous_abs)
      ⟨continuous_abs.measurable.aemeasurable, rfl⟩
  have hT := qt_cdf_of_tendstoInDistribution hTm' h30'
  have hZ := pm_cdf_of_bootTendstoInDistr (fun n ω => continuous_abs.measurable.comp (hTs n ω))
    (pm_continuous_map h31 continuous_abs)
  have h := qt_one_sided_gt hTm' hT
    (U := fun n ω => bootQuantile (fun b => |Tstar n ω b|) (1 - α)) (by linarith)
    (by linarith) fun c d hc hd => qt_concentration hZ (fun n ω x =>
      qt_quantile_spec (continuous_abs.measurable.comp (hTs n ω)) (by linarith) (by linarith)
        x) hc hd
  rwa [sub_sub_cancel] at h

/-- **Theorem 10.16** (Hansen, p. 287), the critical value: under the hypotheses of
`theorem_10_16`, if the `1 − α` quantile `q` of `|ξ|` is unique
(`P[|ξ| ≤ q − ε] < 1 − α < P[|ξ| ≤ q + ε]` for all `ε > 0`), then `q*_{1−α} →p q`. (As printed
the uniqueness is not assumed; without it the bootstrap critical value need not converge,
while the size statement `theorem_10_16` still holds.) -/
theorem theorem_10_16_quantile {P : Measure Ω} {Tstar : ℕ → Ω → BootSpace → ℝ}
    (hTs : ∀ n ω, Measurable (Tstar n ω)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (h31 : BootTendstoInDistr P Tstar ν) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {q : ℝ}
    (hq : ∀ ε > 0, ν.real {x | |x| ≤ q - ε} < 1 - α ∧ 1 - α < ν.real {x | |x| ≤ q + ε}) :
    TendstoInMeasure P (fun n ω => bootQuantile (fun b => |Tstar n ω b|) (1 - α)) atTop
      fun _ => q := by
  set ν₁ := ν.map fun x => |x| with hν₁
  have : NullSingletonClass ν₁ := qt_nullSingleton_abs ν
  have hcdf : ∀ y, cdf ν₁ y = ν.real {x | |x| ≤ y} := fun y =>
    cdf_map_eq continuous_abs.measurable.aemeasurable y
  have hZ := pm_cdf_of_bootTendstoInDistr (fun n ω => continuous_abs.measurable.comp (hTs n ω))
    (pm_continuous_map h31 continuous_abs)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hc := qt_concentration hZ (Q := fun n ω => bootQuantile (fun b => |Tstar n ω b|) (1 - α))
    (fun n ω x => qt_quantile_spec (continuous_abs.measurable.comp (hTs n ω)) (by linarith)
      (by linarith) x) (a := q - ε / 2) (b := q + ε / 2)
    (by rw [hcdf]; exact (hq (ε / 2) (half_pos hε)).1)
    (by rw [hcdf]; exact (hq (ε / 2) (half_pos hε)).2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  intro hab
  have h1 : |bootQuantile (fun b => |Tstar n ω b|) (1 - α) - q| ≤ ε / 2 :=
    abs_le.2 ⟨by linarith [hab.1], by linarith [hab.2]⟩
  linarith

end Hansen.Resampling

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency of the bootstrap estimate of variance (Hansen §§10.13–10.14, pp. 274–276)

* `BootUnifSqIntegrable`: `‖Z*ₙ‖²` is uniformly integrable in bootstrap probability,
  `P[E*[‖Z*ₙ‖²1{‖Z*ₙ‖² > M}] ≥ ε] → 0` for large `M`; bounded statistics satisfy it
  (`var_unifSq_of_bounded`).
* `var_moment`: if `Z*ₙ →d* ξ`, `‖Z*ₙ‖²` is uniformly integrable and `E‖ξ‖² < ∞`, then
  `E* φ(Z*ₙ) →p E φ(ξ)` for every continuous `φ` with `|φ(z)| ≤ C(1 + ‖z‖²)` (truncation and
  Definition 10.2).
* **Theorem 10.9** (`theorem_10_9`): `var*[Z*ₙ] →p var[ξ]`; and, as `B → ∞`, the sample
  variance of `B` independent bootstrap replications converges to `var*[Z*ₙ]`
  (`theorem_10_9_B`, divisor `B` for Hansen's `B − 1`).
* **Theorem 10.11** (`theorem_10_11`): the same for the trimmed statistic, which is bounded.
* `var_instance`: the hypotheses of Theorem 10.9 are jointly satisfiable.
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, Theorem 10.9, p. 275: `‖Z*ₙ‖²` is *uniformly integrable* (in bootstrap probability):
for every `ε > 0` there is `M` with `P[E*[‖Z*ₙ‖²1{‖Z*ₙ‖² > M}] ≥ ε] → 0`. -/
def BootUnifSqIntegrable {E : Type*} [NormedAddCommGroup E] (P : Measure Ω)
    (Z : ℕ → Ω → BootSpace → E) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, Tendsto (fun n => P {ω | ε ≤ ∫ b, {b | M < ‖Z n ω b‖ ^ 2}.indicator
    (fun b => ‖Z n ω b‖ ^ 2) b ∂bootMeasure}) atTop (𝓝 0)

/-- A bounded bootstrap statistic is uniformly square integrable. -/
theorem var_unifSq_of_bounded {E : Type*} [NormedAddCommGroup E] {P : Measure Ω}
    {Z : ℕ → Ω → BootSpace → E} {C : ℝ} (hC : ∀ n ω b, ‖Z n ω b‖ ≤ C) :
    BootUnifSqIntegrable P Z := by
  intro ε hε
  refine ⟨C ^ 2, tendsto_const_nhds.congr fun n => ?_⟩
  symm
  convert measure_empty (μ := P)
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  have h0 : ∀ b, {b | C ^ 2 < ‖Z n ω b‖ ^ 2}.indicator (fun b => ‖Z n ω b‖ ^ 2) b = 0 := by
    intro b
    refine Set.indicator_of_notMem (fun hb => ?_) _
    simp only [Set.mem_ofPred_eq] at hb
    have h1 := hC n ω b
    have h2 : 0 ≤ ‖Z n ω b‖ := norm_nonneg _
    nlinarith
  simp only [h0, integral_zero]
  exact hε

/-- Clamping to `[−T, T]` moves a number by at most its absolute value. -/
theorem var_abs_sub_clamp {T t : ℝ} (hT : 0 ≤ T) : |t - max (-T) (min T t)| ≤ |t| := by
  rcases le_or_gt t T with h1 | h1
  · rw [min_eq_right h1]
    rcases le_or_gt (-T) t with h2 | h2
    · rw [max_eq_right h2, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left h2.le, abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
  · rw [min_eq_left h1.le, max_eq_right (by linarith), abs_of_pos (by linarith),
      abs_of_pos (by linarith)]
    linarith

/-- **Moment convergence under uniform square integrability.** If `Z*ₙ →d* ν`, `‖Z*ₙ‖²` is
uniformly integrable, `E‖ξ‖² < ∞`, and `φ` is continuous with `|φ(z)| ≤ C(1 + ‖z‖²)`, then
`E* φ(Z*ₙ) →p ∫ φ dν`. -/
theorem var_moment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure Ω} {Z : ℕ → Ω → BootSpace → E}
    (hZm : ∀ n ω, Measurable (Z n ω))
    (hZi : ∀ n ω, Integrable (fun b => ‖Z n ω b‖ ^ 2) bootMeasure) {ν : Measure E}
    [IsProbabilityMeasure ν] (hν : Integrable (fun x => ‖x‖ ^ 2) ν)
    (hZ : BootTendstoInDistr P Z ν) (hUI : BootUnifSqIntegrable P Z) {φ : E → ℝ}
    (hφ : Continuous φ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, |φ z| ≤ C * (1 + ‖z‖ ^ 2)) :
    TendstoInMeasure P (fun n ω => ∫ b, φ (Z n ω b) ∂bootMeasure) atTop
      (fun _ => ∫ x, φ x ∂ν) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  set ε' := ε / (8 * (C + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨M₁, hM₁⟩ := hUI ε' hε'0
  have hsq : Measurable fun x : E => ‖x‖ ^ 2 := (continuous_norm.pow 2).measurable
  have htail : Tendsto (fun j : ℕ => ∫ x, {x : E | (j : ℝ) < ‖x‖ ^ 2}.indicator
      (fun x => ‖x‖ ^ 2) x ∂ν) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun x : E => ‖x‖ ^ 2)
      (F := fun (j : ℕ) x => {x : E | (j : ℝ) < ‖x‖ ^ 2}.indicator (fun x => ‖x‖ ^ 2) x)
      (f := fun _ => (0 : ℝ))
      (fun j => (hsq.indicator (measurableSet_lt measurable_const hsq)).aestronglyMeasurable)
      hν (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => tendsto_const_nhds.congr' ?_)
    · simpa using this
    · by_cases hj : (j : ℝ) < ‖x‖ ^ 2 <;> simp [hj]
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (‖x‖ ^ 2)] with j hj
      have hj' : ¬ ((j : ℝ) < ‖x‖ ^ 2) := not_lt.2 hj
      simp [hj']
  obtain ⟨j, hj⟩ := (htail.eventually (ge_mem_nhds hε'0)).exists
  set K := max (max M₁ j) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKM : M₁ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKj : (j : ℝ) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  set T := C * (1 + K) with hT
  have hT0 : 0 ≤ T := by positivity
  set F : BoundedContinuousFunction E ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun z => max (-T) (min T (φ z)),
      continuous_const.max (continuous_const.min hφ)⟩ (2 * T) fun x y => by
        change dist (max (-T) (min T (φ x))) (max (-T) (min T (φ y))) ≤ 2 * T
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [le_max_left (-T) (min T (φ x)), le_max_left (-T) (min T (φ y)),
          max_le (neg_le_self hT0) (min_le_left T (φ x)),
          max_le (neg_le_self hT0) (min_le_left T (φ y))] with hF
  have hFz : ∀ z, F z = max (-T) (min T (φ z)) := fun z => rfl
  have hpt : ∀ z, |φ z - F z| ≤ 2 * C * {z : E | K < ‖z‖ ^ 2}.indicator (fun z => ‖z‖ ^ 2) z := by
    intro z
    rw [hFz]
    have hbz := abs_le.1 (hb z)
    by_cases hz : K < ‖z‖ ^ 2
    · rw [Set.indicator_of_mem (show z ∈ {z : E | K < ‖z‖ ^ 2} from hz)]
      have hcz : C * (1 + ‖z‖ ^ 2) ≤ 2 * C * ‖z‖ ^ 2 := by nlinarith
      exact (var_abs_sub_clamp hT0).trans ((hb z).trans hcz)
    · rw [Set.indicator_of_notMem (show z ∉ {z : E | K < ‖z‖ ^ 2} from hz), mul_zero]
      have hle : |φ z| ≤ T :=
        (hb z).trans (mul_le_mul_of_nonneg_left (by linarith [not_lt.1 hz]) hC)
      rw [min_eq_right (abs_le.1 hle).2, max_eq_right (abs_le.1 hle).1, sub_self, abs_zero]
  have hFb : ∀ z, |F z| ≤ T := fun z => by
    rw [hFz, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_le_self hT0) (min_le_left _ _)⟩
  -- the limit side
  have hgν : Integrable (fun x => C * (1 + ‖x‖ ^ 2)) ν :=
    ((integrable_const C).add (hν.const_mul C)).congr
      (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
  have hφν : Integrable φ ν :=
    Integrable.mono' hgν hφ.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hFν : Integrable F ν := Integrable.of_bound F.continuous.aestronglyMeasurable T
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hFb x)
  have hIν : ∀ L : ℝ, Integrable ({x : E | L < ‖x‖ ^ 2}.indicator fun x => ‖x‖ ^ 2) ν := fun L =>
    hν.indicator (measurableSet_lt measurable_const hsq)
  have hν1 : |∫ x, φ x ∂ν - ∫ x, F x ∂ν| ≤ 2 * C * ε' := by
    rw [← integral_sub hφν hFν]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ x, |φ x - F x| ∂ν
        ≤ ∫ x, 2 * C * {z : E | K < ‖z‖ ^ 2}.indicator (fun z => ‖z‖ ^ 2) x ∂ν :=
          integral_mono (hφν.sub hFν).abs ((hIν K).const_mul _) hpt
      _ = 2 * C * ∫ x, {z : E | K < ‖z‖ ^ 2}.indicator (fun z => ‖z‖ ^ 2) x ∂ν :=
          integral_const_mul _ _
      _ ≤ 2 * C * ε' := by
          refine mul_le_mul_of_nonneg_left ((integral_mono (hIν K) (hIν j) fun x => ?_).trans hj)
            (by positivity)
          by_cases hx : K < ‖x‖ ^ 2
          · rw [Set.indicator_of_mem (show x ∈ {z : E | K < ‖z‖ ^ 2} from hx),
              Set.indicator_of_mem (show x ∈ {z : E | (j : ℝ) < ‖z‖ ^ 2} by
                simp only [Set.mem_ofPred_eq]; linarith)]
          · rw [Set.indicator_of_notMem (show x ∉ {z : E | K < ‖z‖ ^ 2} from hx)]
            exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hCε : 2 * C * ε' ≤ ε / 4 := by
    rw [hε', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hA := tendstoInMeasure_iff_dist.1 (hZ F) (ε / 2) (half_pos hε)
  have hAB := hA.add hM₁
  rw [add_zero] at hAB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAB (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
  have hIb : ∀ L : ℝ, Integrable (fun b => {b | L < ‖Z n ω b‖ ^ 2}.indicator
      (fun b => ‖Z n ω b‖ ^ 2) b) bootMeasure := fun L =>
    (hZi n ω).indicator (measurableSet_lt measurable_const (hsq.comp (hZm n ω)))
  have hgb : Integrable (fun b => C * (1 + ‖Z n ω b‖ ^ 2)) bootMeasure :=
    ((integrable_const C).add ((hZi n ω).const_mul C)).congr
      (ae_of_all _ fun b => by simp only [Pi.add_apply]; ring)
  have hφb : Integrable (fun b => φ (Z n ω b)) bootMeasure :=
    Integrable.mono' hgb (hφ.measurable.comp (hZm n ω)).aestronglyMeasurable
      (ae_of_all _ fun b => by rw [Real.norm_eq_abs]; exact hb _)
  have hFb' : Integrable (fun b => F (Z n ω b)) bootMeasure :=
    pm_integrable (hZm n ω) F.continuous.measurable hFb
  have hboot : |∫ b, φ (Z n ω b) ∂bootMeasure - ∫ b, F (Z n ω b) ∂bootMeasure| ≤
      2 * C * ∫ b, {b | M₁ < ‖Z n ω b‖ ^ 2}.indicator (fun b => ‖Z n ω b‖ ^ 2) b
        ∂bootMeasure := by
    rw [← integral_sub hφb hFb', ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hφb.sub hFb').abs
      ((hIb M₁).const_mul _) fun b => (hpt (Z n ω b)).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hx : K < ‖Z n ω b‖ ^ 2
    · rw [Set.indicator_of_mem (show Z n ω b ∈ {z : E | K < ‖z‖ ^ 2} from hx),
        Set.indicator_of_mem (show b ∈ {b | M₁ < ‖Z n ω b‖ ^ 2} by
          simp only [Set.mem_ofPred_eq]; linarith)]
    · rw [Set.indicator_of_notMem (show Z n ω b ∉ {z : E | K < ‖z‖ ^ 2} from hx)]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  set I := ∫ b, {b | M₁ < ‖Z n ω b‖ ^ 2}.indicator (fun b => ‖Z n ω b‖ ^ 2) b ∂bootMeasure
  have hI0 : 0 ≤ I := integral_nonneg fun b => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  have h1 : 2 * C * I < ε / 4 := by
    have : 2 * C * I ≤ 2 * (C + 1) * I := mul_le_mul_of_nonneg_right (by linarith) hI0
    have h2 : 2 * (C + 1) * I < 2 * (C + 1) * ε' :=
      mul_lt_mul_of_pos_left hcon.2 (by positivity)
    have h3 : 2 * (C + 1) * ε' = ε / 4 := by rw [hε']; field_simp; ring
    linarith
  rw [abs_le] at hboot hν1
  rw [abs_lt] at hcon
  rw [le_abs] at hω
  rcases hω with hω | hω <;>
    linarith [hboot.1, hboot.2, hν1.1, hν1.2, hcon.1.1, hcon.1.2]

/-- **Theorem 10.9** (Hansen, p. 275), `n → ∞`: if `Z*ₙ →d* ξ` (10.16), `‖Z*ₙ‖²` is uniformly
integrable and `E‖ξ‖² < ∞`, then the bootstrap variance `var*[Z*ₙ] = E*[Z*Z*'] − E*Z* E*Z*'`
converges in probability to `V = var[ξ]`. (Since `var*[Z*ₙ]` is a statistic of the sample,
`→p*` is `→p`, Theorem 10.1.) -/
theorem theorem_10_9 {κ : Type*} [Fintype κ] {P : Measure Ω}
    {Z : ℕ → Ω → BootSpace → EuclideanSpace ℝ κ} (hZm : ∀ n ω, Measurable (Z n ω))
    (hZi : ∀ n ω, Integrable (fun b => ‖Z n ω b‖ ^ 2) bootMeasure)
    {ν : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure ν]
    (hν : Integrable (fun x => ‖x‖ ^ 2) ν) (hZ : BootTendstoInDistr P Z ν)
    (hUI : BootUnifSqIntegrable P Z) :
    TendstoInMeasure P (fun n ω => (fun a c => (∫ b, Z n ω b a * Z n ω b c ∂bootMeasure) -
        (∫ b, Z n ω b a ∂bootMeasure) * ∫ b, Z n ω b c ∂bootMeasure : κ → κ → ℝ)) atTop
      (fun _ => fun a c => (∫ x, x a * x c ∂ν) - (∫ x, x a ∂ν) * ∫ x, x c ∂ν) := by
  have hcoord : ∀ a, Continuous fun z : EuclideanSpace ℝ κ => z a := fun a =>
    (continuous_apply a).comp (PiLp.continuous_ofLp 2 _)
  have hca : ∀ a (z : EuclideanSpace ℝ κ), |z a| ≤ 1 * (1 + ‖z‖ ^ 2) := fun a z => by
    have h1 : |z a| ≤ ‖z‖ := by
      have := PiLp.norm_apply_le z a
      rwa [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg z]
  have hcac : ∀ a c (z : EuclideanSpace ℝ κ), |z a * z c| ≤ 1 * (1 + ‖z‖ ^ 2) := fun a c z => by
    have h1 : |z a| ≤ ‖z‖ := by
      have := PiLp.norm_apply_le z a
      rwa [Real.norm_eq_abs] at this
    have h2 : |z c| ≤ ‖z‖ := by
      have := PiLp.norm_apply_le z c
      rwa [Real.norm_eq_abs] at this
    rw [abs_mul]
    nlinarith [abs_nonneg (z a), abs_nonneg (z c)]
  have hm1 : ∀ a, TendstoInMeasure P (fun n ω => ∫ b, Z n ω b a ∂bootMeasure) atTop
      (fun _ => ∫ x, x a ∂ν) := fun a =>
    var_moment (φ := fun z : EuclideanSpace ℝ κ => z a) hZm hZi hν hZ hUI (hcoord a) zero_le_one
      (hca a)
  have hm2 : ∀ a c, TendstoInMeasure P (fun n ω => ∫ b, Z n ω b a * Z n ω b c ∂bootMeasure)
      atTop (fun _ => ∫ x, x a * x c ∂ν) := fun a c =>
    var_moment (φ := fun z : EuclideanSpace ℝ κ => z a * z c) hZm hZi hν hZ hUI
      ((hcoord a).mul (hcoord c)) zero_le_one (hcac a c)
  refine modes_tendstoInMeasure_pi_iff.2 fun a => modes_tendstoInMeasure_pi_iff.2 fun c => ?_
  have hg : Continuous fun p : ℝ × ℝ × ℝ => p.1 - p.2.1 * p.2.2 :=
    continuous_fst.sub ((continuous_fst.comp continuous_snd).mul
      (continuous_snd.comp continuous_snd))
  have hp := pb_tendstoInMeasure_prodMk (hm1 a) (hm1 c)
  have key : TendstoInMeasure P (fun n ω => (∫ b, Z n ω b a * Z n ω b c ∂bootMeasure) -
      (∫ b, Z n ω b a ∂bootMeasure) * ∫ b, Z n ω b c ∂bootMeasure) atTop
      (fun _ => (∫ x, x a * x c ∂ν) - (∫ x, x a ∂ν) * ∫ x, x c ∂ν) :=
    theorem_6_6_pair (g := fun p : ℝ × ℝ × ℝ => p.1 - p.2.1 * p.2.2) (hm2 a c) hp
      hg.continuousAt
  exact key

/-- **Theorem 10.9** (Hansen, p. 275), `B → ∞`: if `Z*(1), Z*(2), …` are independent draws from
the bootstrap distribution of `Z*ₙ` (any i.i.d. sample with finite second moments), the sample
variance of the first `B` draws converges to `var*[Z*ₙ]` (almost surely, hence in probability;
the divisor `B` replaces Hansen's `B − 1`, an asymptotically negligible change). -/
theorem theorem_10_9_B {κ : Type*} [Fintype κ] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {W : ℕ → Ω' → EuclideanSpace ℝ κ}
    (hW : RandomSample Q W) (hL : MemLp (W 0) 2 Q) :
    (∀ᵐ ω ∂Q, Tendsto (fun B => scov B (fun i : Fin (B + 1) => W i ω)) atTop
      (𝓝 (covMat Q (W 0)))) ∧
      ∀ a c, TendstoInMeasure Q (fun B ω => scov B (fun i : Fin (B + 1) => W i ω) a c) atTop
        (fun _ => covMat Q (W 0) a c) := by
  have h := clt_ae_scov hW hL
  refine ⟨h, fun a c => tendstoInMeasure_of_tendsto_ae (fun B => ?_) ?_⟩
  · have hc1 : ∀ (d : κ) (i : Fin (B + 1)),
        Continuous fun w : Fin (B + 1) → EuclideanSpace ℝ κ => w i d := fun d i =>
      ((continuous_apply d).comp (PiLp.continuous_ofLp 2 _)).comp (continuous_apply i)
    have hcont : Continuous fun w : Fin (B + 1) → EuclideanSpace ℝ κ => scov B w a c := by
      simp only [clt_scov_apply, smean, smul_eq_mul]
      exact (continuous_const.mul (continuous_finsetSum _ fun i _ => (hc1 a i).mul (hc1 c i))).sub
        ((continuous_const.mul (continuous_finsetSum _ fun i _ => hc1 a i)).mul
          (continuous_const.mul (continuous_finsetSum _ fun i _ => hc1 c i)))
    exact (hcont.measurable.comp (measurable_pi_iff.2 fun i =>
      hW.measurable i)).aestronglyMeasurable
  · filter_upwards [h] with ω hω
    exact (continuous_apply c |>.comp (continuous_apply a)).continuousAt.tendsto.comp hω

/-- **Theorem 10.11** (Hansen, p. 276): the trimmed bootstrap statistic
`Z** = Z*1{‖Z*‖ ≤ τ}` is bounded, so the sample variance of `B` independent trimmed bootstrap
replications converges to `var*[Z**ₙ]` as `B → ∞`. -/
theorem theorem_10_11 {κ : Type*} [Fintype κ] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {V : ℕ → Ω' → EuclideanSpace ℝ κ}
    (hV : RandomSample Q V) (τ : ℝ) :
    ∀ᵐ ω ∂Q, Tendsto (fun B => scov B (fun i : Fin (B + 1) =>
        {y : EuclideanSpace ℝ κ | ‖y‖ ≤ τ}.indicator id (V i ω))) atTop
      (𝓝 (covMat Q (fun ω => {y : EuclideanSpace ℝ κ | ‖y‖ ≤ τ}.indicator id (V 0 ω)))) := by
  set t : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ := {y | ‖y‖ ≤ τ}.indicator id with ht
  have htm : Measurable t :=
    measurable_id.indicator (measurableSet_le measurable_norm measurable_const)
  have hW := hV.comp htm
  have hb : ∀ y, ‖t y‖ ≤ max τ 0 := fun y => by
    by_cases hy : y ∈ {y : EuclideanSpace ℝ κ | ‖y‖ ≤ τ}
    · rw [ht, Set.indicator_of_mem hy]
      exact hy.trans (le_max_left _ _)
    · rw [ht, Set.indicator_of_notMem hy, norm_zero]
      exact le_max_right _ _
  have hL : MemLp (fun ω => t (V 0 ω)) 2 Q :=
    MemLp.of_bound (htm.comp (hV.measurable 0)).aestronglyMeasurable (max τ 0)
      (ae_of_all _ fun ω => hb _)
  exact (theorem_10_9_B hW hL).1

/-- The hypotheses of Theorem 10.9 are jointly satisfiable: the degenerate statistic `Z* = 0`
converges in bootstrap distribution to `δ₀`, is uniformly square integrable, and `δ₀` has a
finite second moment. -/
theorem var_instance {κ : Type*} [Fintype κ] (P : Measure Ω) :
    BootTendstoInDistr P (fun _ _ _ => (0 : EuclideanSpace ℝ κ)) (Measure.dirac 0) ∧
      BootUnifSqIntegrable P (fun _ _ _ => (0 : EuclideanSpace ℝ κ)) ∧
      Integrable (fun x : EuclideanSpace ℝ κ => ‖x‖ ^ 2) (Measure.dirac 0) := by
  refine ⟨fun f => ?_, var_unifSq_of_bounded (C := 0) fun _ _ _ => by simp,
    integrable_dirac (by simp)⟩
  simp only [integral_const, probReal_univ, one_smul, integral_dirac]
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  simp [not_le.2 hε]

end Hansen.Resampling

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 10.10 and 10.16 (Hansen §10.32, pp. 302–303)

* **Exercise 10.10** (a)–(b) (`exercise_10_10`): for a positive estimator `μ̂` of `μ = E μ̂ > 0`,
  `θ̂ = μ̂⁻¹` has `E θ̂ ≥ μ⁻¹ = θ` (Jensen's inequality via the tangent line of `x ↦ 1/x`), with
  equality only if `μ̂ = μ` almost surely: `θ̂` is biased upward. (Part (c) is discursive.)
* **Exercise 10.16** (b) (`exercise_10_16_b`, `exb_bootCoef`): in the normal regression model the
  parametric bootstrap draws `Y* = Xβ̂ + e*`, `e* ~ N(0, σ̂²I)` (part (a), by construction); the
  bootstrap least squares estimator is `β̂* = β̂ + (X'X)⁻¹X'e*`, so
  `β̂* − β̂ ~ N(0, σ̂²(X'X)⁻¹)`. Part (c) (`T* ~ t_{n−k}`) is the finite-sample normal regression
  theory of Chapter 5 applied in the bootstrap universe; not formalised here.

Exercises 10.7–10.9 ask for the proofs of Theorems 10.6–10.8: `theorem_10_6`, `theorem_10_7`,
`theorem_10_8` (module `Delta`).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Matrix
open Econometrics.Asymptotics

/-- The tangent-line identity behind Exercise 10.10: for `x, μ > 0`,
`1/x − 2/μ + x/μ² = (x − μ)²/(xμ²) ≥ 0`. -/
theorem exb_tangent {x μ : ℝ} (hx : 0 < x) (hμ : 0 < μ) :
    x⁻¹ - 2 / μ + x / μ ^ 2 = (x - μ) ^ 2 / (x * μ ^ 2) := by
  field_simp
  ring

/-- Hansen, **Exercise 10.10** (a)–(b), p. 302: if `μ̂ > 0` with `E μ̂ = μ > 0` and `E μ̂⁻¹`
finite, then `θ̂ = μ̂⁻¹` satisfies `E θ̂ ≥ θ = μ⁻¹`, with equality only if `μ̂ = μ` almost surely;
so `θ̂` is biased, upward, unless `μ̂` is degenerate. -/
theorem exercise_10_10 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hX : Integrable X P)
    (hXi : Integrable (fun ω => (X ω)⁻¹) P) (hμ : 0 < ∫ ω, X ω ∂P) :
    (∫ ω, X ω ∂P)⁻¹ ≤ ∫ ω, (X ω)⁻¹ ∂P ∧
      (∫ ω, (X ω)⁻¹ ∂P = (∫ ω, X ω ∂P)⁻¹ → ∀ᵐ ω ∂P, X ω = ∫ ω, X ω ∂P) := by
  set μ := ∫ ω, X ω ∂P with hμdef
  set D : Ω → ℝ := fun ω => (X ω)⁻¹ - 2 / μ + X ω / μ ^ 2 with hD
  have h1 : Integrable (fun ω => (X ω)⁻¹ - 2 / μ) P := hXi.sub (integrable_const _)
  have h2 : Integrable (fun ω => X ω / μ ^ 2) P := hX.div_const _
  have hDi : Integrable D P := h1.add h2
  have hDint : ∫ ω, D ω ∂P = ∫ ω, (X ω)⁻¹ ∂P - μ⁻¹ := by
    rw [hD]
    simp only []
    rw [integral_add h1 h2, integral_sub hXi (integrable_const _), integral_const, integral_div,
      ← hμdef]
    simp only [probReal_univ, one_smul]
    field_simp
    ring
  have hD0 : 0 ≤ᵐ[P] D := by
    filter_upwards [hpos] with ω hω
    simp only [Pi.zero_apply, hD]
    rw [exb_tangent hω hμ]
    positivity
  have hpos' : 0 ≤ ∫ ω, D ω ∂P := integral_nonneg_of_ae hD0
  refine ⟨by linarith, fun heq => ?_⟩
  have hz : ∫ ω, D ω ∂P = 0 := by rw [hDint, heq, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hD0 hDi).1 hz
  filter_upwards [hae, hpos] with ω hω hpω
  simp only [Pi.zero_apply, hD] at hω
  rw [exb_tangent hpω hμ, div_eq_zero_iff] at hω
  rcases hω with h | h
  · nlinarith [sq_nonneg (X ω - μ), pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h]
  · exact absurd h (by positivity)

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

omit [DecidableEq m] in
/-- Hansen, Exercise 10.16 (b), p. 303: in the parametric bootstrap `Y* = Xβ̂ + e*`, the bootstrap
least squares estimator is `β̂* = (X'X)⁻¹X'Y* = β̂ + (X'X)⁻¹X'e*` when `X'X` is invertible. -/
theorem exb_bootCoef (X : Matrix m k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : EuclideanSpace ℝ k)
    (e : EuclideanSpace ℝ m) :
    mulVecE ((Xᵀ * X)⁻¹ * Xᵀ) (mulVecE X β + e) = β + mulVecE ((Xᵀ * X)⁻¹ * Xᵀ) e := by
  ext a
  simp only [mulVecE, PiLp.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_add, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Pi.add_apply]
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), Matrix.one_mulVec]

/-- Hansen, **Exercise 10.16** (b), p. 303: if `e* ~ N(0, σ̂²I)` then
`β̂* − β̂ = (X'X)⁻¹X'e* ~ N(0, σ̂²(X'X)⁻¹)`. -/
theorem exercise_10_16_b (X : Matrix m k ℝ) (hX : (Xᵀ * X).det ≠ 0) {s2 : ℝ} (hs2 : 0 ≤ s2) :
    (multivariateGaussian 0 (s2 • (1 : Matrix m m ℝ))).map (mulVecE ((Xᵀ * X)⁻¹ * Xᵀ)) =
      multivariateGaussian 0 (s2 • (Xᵀ * X)⁻¹) := by
  have hS : (s2 • (1 : Matrix m m ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hs2
  rw [slutsky_map_multivariateGaussian_mulVecE _ hS]
  congr 1
  have hsym : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hsym, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX), Matrix.mul_one]

end Hansen.Resampling

set_option linter.style.longLine false
#print axioms Hansen.Resampling.unifFin
#print axioms Hansen.Resampling.BootIndex
#print axioms Hansen.Resampling.BootSpace
#print axioms Hansen.Resampling.bootMeasure
#print axioms Hansen.Resampling.bootIdx
#print axioms Hansen.Resampling.smean
#print axioms Hansen.Resampling.bmean
#print axioms Hansen.Resampling.boot_measurable_bootIdx
#print axioms Hansen.Resampling.boot_map_bootIdx
#print axioms Hansen.Resampling.boot_iIndepFun
#print axioms Hansen.Resampling.boot_toReal_succ
#print axioms Hansen.Resampling.boot_integral_unifFin
#print axioms Hansen.Resampling.boot_integral_comp
#print axioms Hansen.Resampling.boot_measurable_comp
#print axioms Hansen.Resampling.boot_integral_mul
#print axioms Hansen.Resampling.boot_real_draw_mem
#print axioms Hansen.Resampling.boot_measurable_uncurry
#print axioms Hansen.Resampling.boot_prod_apply
#print axioms Hansen.Resampling.BootTendstoInProb
#print axioms Hansen.Resampling.BootTendstoInDistrCdf
#print axioms Hansen.Resampling.BootTendstoInDistr
#print axioms Hansen.Resampling.boot_stronglyMeasurable_integral
#print axioms Hansen.Resampling.boot_measurable_real
#print axioms Hansen.Resampling.boot_tendstoInDistr_of_control
#print axioms Hansen.Resampling.boot_tendstoInProb_of_control
#print axioms Hansen.Resampling.theorem_10_1
#print axioms Hansen.Resampling.bootRow
#print axioms Hansen.Resampling.boot_measurable_bootRow
#print axioms Hansen.Resampling.boot_integrable_row
#print axioms Hansen.Resampling.rmom
#print axioms Hansen.Resampling.cmom
#print axioms Hansen.Resampling.cumulantOf
#print axioms Hansen.Resampling.mom_smean_real
#print axioms Hansen.Resampling.mom_sum_sub_smean
#print axioms Hansen.Resampling.eq_10_10
#print axioms Hansen.Resampling.mom_raw_moment
#print axioms Hansen.Resampling.mom_central_moment
#print axioms Hansen.Resampling.mom_cumulant
#print axioms Hansen.Resampling.eq_10_11
#print axioms Hansen.Resampling.eq_10_12
#print axioms Hansen.Resampling.eq_10_13
#print axioms Hansen.Resampling.eq_10_13_matrix
#print axioms Hansen.Resampling.mom_sum_pow_moments
#print axioms Hansen.Resampling.eq_10_14
#print axioms Hansen.Resampling.mom_prob_all_in
#print axioms Hansen.Resampling.eq_10_6
#print axioms Hansen.Resampling.mom_eq_10_6_tendsto
#print axioms Hansen.Resampling.mom_one_sub_exp_neg_one_bounds
#print axioms Hansen.Resampling.mom_eq_10_6_n20
#print axioms Hansen.Resampling.mom_prob_all_same
#print axioms Hansen.Resampling.mom_dummy_example
#print axioms Hansen.Resampling.mom_pstar_var
#print axioms Hansen.Resampling.mom_pstar_se_10000
#print axioms Hansen.Resampling.jackMean
#print axioms Hansen.Resampling.jackVar
#print axioms Hansen.Resampling.looMean
#print axioms Hansen.Resampling.eq_10_2
#print axioms Hansen.Resampling.jack_mean_looMean
#print axioms Hansen.Resampling.jack_looMean_sub
#print axioms Hansen.Resampling.jack_vecMulVec_smul
#print axioms Hansen.Resampling.eq_10_3
#print axioms Hansen.Resampling.jack_centered_sum
#print axioms Hansen.Resampling.jack_vecMulVec_mulVec
#print axioms Hansen.Resampling.eq_10_5
#print axioms Hansen.Resampling.scov
#print axioms Hansen.Resampling.clt_smean_apply
#print axioms Hansen.Resampling.clt_sum_sub_smean
#print axioms Hansen.Resampling.clt_scov_eq_sum
#print axioms Hansen.Resampling.clt_scov_quad
#print axioms Hansen.Resampling.clt_scov_posSemidef
#print axioms Hansen.Resampling.clt_sqrt_smul_bmean
#print axioms Hansen.Resampling.clt_core
#print axioms Hansen.Resampling.clt_smean_eq_sampleMean
#print axioms Hansen.Resampling.clt_ae_smean
#print axioms Hansen.Resampling.clt_scov_apply
#print axioms Hansen.Resampling.clt_covMat_apply
#print axioms Hansen.Resampling.clt_tendsto_matrix_of_entries
#print axioms Hansen.Resampling.clt_ae_scov
#print axioms Hansen.Resampling.theorem_10_4
#print axioms Hansen.Resampling.reg_sxx_apply
#print axioms Hansen.Resampling.reg_sxy_apply
#print axioms Hansen.Resampling.eq_10_32
#print axioms Hansen.Resampling.reg_normal_equations
#print axioms Hansen.Resampling.trimmedBootCoef
#print axioms Hansen.Resampling.reg_trimmedBootCoef_cases
#print axioms Hansen.Resampling.reg_olsCoef_add
#print axioms Hansen.Resampling.reg_mulVec_transpose_sum
#print axioms Hansen.Resampling.reg_covHC0_apply
#print axioms Hansen.Resampling.reg_wild_moments
#print axioms Hansen.Resampling.reg_wild_variance
#print axioms Hansen.Resampling.reg_rademacher_moments
#print axioms Hansen.Resampling.mammen
#print axioms Hansen.Resampling.reg_mammen_integral
#print axioms Hansen.Resampling.reg_mammen_moments
#print axioms Hansen.Resampling.pb_var_le
#print axioms Hansen.Resampling.pb_wlln_core
#print axioms Hansen.Resampling.boot_measurable_of_row
#print axioms Hansen.Resampling.pb_bmean_apply
#print axioms Hansen.Resampling.bootSxx
#print axioms Hansen.Resampling.bootSxy
#print axioms Hansen.Resampling.bootOls
#print axioms Hansen.Resampling.olsScore
#print axioms Hansen.Resampling.pb_smean_score
#print axioms Hansen.Resampling.pb_identity
#print axioms Hansen.Resampling.pb_mulVecE_smul
#print axioms Hansen.Resampling.pb_continuous_mulVecE
#print axioms Hansen.Resampling.pb_sxx_plim
#print axioms Hansen.Resampling.pb_core
#print axioms Hansen.Resampling.pb_tendstoInMeasure_prodMk
#print axioms Hansen.Resampling.pb_rpow_quarter
#print axioms Hansen.Resampling.pb_norm_score_le
#print axioms Hansen.Resampling.pb_scov_score
#print axioms Hansen.Resampling.pb_core_of_limits
#print axioms Hansen.Resampling.pb_measurable
#print axioms Hansen.Resampling.pb_controls
#print axioms Hansen.Resampling.pb_tendsto_matrix_of_pi
#print axioms Hansen.Resampling.theorem_10_18
#print axioms Hansen.Resampling.cons_tendstoInMeasure_of_le
#print axioms Hansen.Resampling.theorem_10_3
#print axioms Hansen.Resampling.cons_integral_abs_le
#print axioms Hansen.Resampling.theorem_10_20
#print axioms Hansen.Resampling.cons_boot_mse
#print axioms Hansen.Resampling.theorem_10_2
#print axioms Hansen.Resampling.int_mem_iff
#print axioms Hansen.Resampling.int_Icc_eq
#print axioms Hansen.Resampling.int_gauss_Icc
#print axioms Hansen.Resampling.int_coverage_eq
#print axioms Hansen.Resampling.int_percentile_exact
#print axioms Hansen.Resampling.int_bc_z0
#print axioms Hansen.Resampling.int_bc_quantile
#print axioms Hansen.Resampling.int_bc_exact
#print axioms Hansen.Resampling.bcaLevel
#print axioms Hansen.Resampling.int_bca_quantile
#print axioms Hansen.Resampling.int_bca_mem_iff
#print axioms Hansen.Resampling.int_bca_exact
#print axioms Hansen.Resampling.int_bca_printed_false
#print axioms Hansen.Resampling.int_bca_printed_false_instance
#print axioms Hansen.Resampling.exercise_10_1
#print axioms Hansen.Resampling.ex_vecMulVec_mulVec
#print axioms Hansen.Resampling.exercise_10_2
#print axioms Hansen.Resampling.bootVar
#print axioms Hansen.Resampling.exercise_10_4
#print axioms Hansen.Resampling.IsSampleQuantile
#print axioms Hansen.Resampling.ex_quantile_strictMono
#print axioms Hansen.Resampling.exercise_10_5
#print axioms Hansen.Resampling.exercise_10_5_printed_false
#print axioms Hansen.Resampling.exercise_10_6
#print axioms Hansen.Resampling.exercise_10_11
#print axioms Hansen.Resampling.exercise_10_12
#print axioms Hansen.Resampling.exercise_10_13
#print axioms Hansen.Resampling.pmLower
#print axioms Hansen.Resampling.pmUpper
#print axioms Hansen.Resampling.pm_bddBelow
#print axioms Hansen.Resampling.pm_lower_le
#print axioms Hansen.Resampling.pm_neg_le_lower
#print axioms Hansen.Resampling.pm_abs_lower_le
#print axioms Hansen.Resampling.pm_lower_le_add
#print axioms Hansen.Resampling.pm_lower_lipschitz
#print axioms Hansen.Resampling.pm_lower_tendsto
#print axioms Hansen.Resampling.pm_le_upper
#print axioms Hansen.Resampling.pm_abs_upper_le
#print axioms Hansen.Resampling.pm_upper_lipschitz
#print axioms Hansen.Resampling.pm_upper_tendsto
#print axioms Hansen.Resampling.BootLipConv
#print axioms Hansen.Resampling.pm_integrable
#print axioms Hansen.Resampling.pm_tendstoInMeasure_of_lipschitz
#print axioms Hansen.Resampling.pm_lipConv
#print axioms Hansen.Resampling.pm_tendstoInMeasure_ae_continuous
#print axioms Hansen.Resampling.theorem_10_5
#print axioms Hansen.Resampling.pm_continuous_map
#print axioms Hansen.Resampling.pm_cdf_of_bootTendstoInDistr
#print axioms Hansen.Resampling.pm_slutsky
#print axioms Hansen.Resampling.pm_tight
#print axioms Hansen.Resampling.dm_tendstoInMeasure_of_le_add
#print axioms Hansen.Resampling.dm_prob_of_sub
#print axioms Hansen.Resampling.dm_prob_prod
#print axioms Hansen.Resampling.dm_ui_of_randomSample
#print axioms Hansen.Resampling.theorem_10_2_mean
#print axioms Hansen.Resampling.dm_wlln_real
#print axioms Hansen.Resampling.dm_tendsto_sqrt
#print axioms Hansen.Resampling.dm_core
#print axioms Hansen.Resampling.dm_strict_remainder
#print axioms Hansen.Resampling.dm_root_n_remainder
#print axioms Hansen.Resampling.theorem_10_6
#print axioms Hansen.Resampling.theorem_10_6_gaussian
#print axioms Hansen.Resampling.dm_measurable_bmean
#print axioms Hansen.Resampling.theorem_10_7
#print axioms Hansen.Resampling.dm_tendstoInMeasure_sum
#print axioms Hansen.Resampling.dm_prob_pi
#print axioms Hansen.Resampling.theorem_10_8
#print axioms Hansen.Resampling.pbi_measurable_bootOls
#print axioms Hansen.Resampling.pbi_isOpOne
#print axioms Hansen.Resampling.theorem_10_18_theta
#print axioms Hansen.Resampling.pbi_prob_sub
#print axioms Hansen.Resampling.pbi_prob_mul
#print axioms Hansen.Resampling.theorem_10_18_t
#print axioms Hansen.Resampling.theorem_10_18_t_hc0
#print axioms Hansen.Resampling.qt_continuous_cdf
#print axioms Hansen.Resampling.qt_exists_cdf_eq
#print axioms Hansen.Resampling.qt_tendsto_lt
#print axioms Hansen.Resampling.qt_cdf_neg
#print axioms Hansen.Resampling.qt_real_tendsto_zero
#print axioms Hansen.Resampling.qt_two_sided
#print axioms Hansen.Resampling.qt_one_sided_gt
#print axioms Hansen.Resampling.bootQuantile
#print axioms Hansen.Resampling.qt_quantile_spec
#print axioms Hansen.Resampling.qt_quantile_affine
#print axioms Hansen.Resampling.qt_concentration
#print axioms Hansen.Resampling.qt_cdf_of_tendstoInDistribution
#print axioms Hansen.Resampling.theorem_10_13
#print axioms Hansen.Resampling.theorem_10_14
#print axioms Hansen.Resampling.qt_nullSingleton_abs
#print axioms Hansen.Resampling.theorem_10_16
#print axioms Hansen.Resampling.theorem_10_16_quantile
#print axioms Hansen.Resampling.BootUnifSqIntegrable
#print axioms Hansen.Resampling.var_unifSq_of_bounded
#print axioms Hansen.Resampling.var_abs_sub_clamp
#print axioms Hansen.Resampling.var_moment
#print axioms Hansen.Resampling.theorem_10_9
#print axioms Hansen.Resampling.theorem_10_9_B
#print axioms Hansen.Resampling.theorem_10_11
#print axioms Hansen.Resampling.var_instance
#print axioms Hansen.Resampling.exb_tangent
#print axioms Hansen.Resampling.exercise_10_10
#print axioms Hansen.Resampling.exb_bootCoef
#print axioms Hansen.Resampling.exercise_10_16_b
