/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.Prod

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
