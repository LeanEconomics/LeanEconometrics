/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.CovarianceStationary
import LimitTheorems.MartingaleCLT
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Moments.Variance

/-!
# Martingales and martingale difference sequences (Hayashi §2.2, pp. 102–106; Hansen
§§14.9–14.10, pp. 453–456)

Time is `ℕ`. A filtration `ℱ` is read as "information sets before each date": `ℱ k` is the
information available before observation `k` (Hansen's `ℱ_{t−1}`, Hayashi's
`(g_{i−1}, …, g_1)`), so an observation `g k` is `ℱ (k+1)`-measurable. This is the convention of
Meyn–Tweedie's `martingale_clt`, which the CLT module applies.

* `IsMDS`: Hansen's **Definition 14.4** (p. 455): `g k` is adapted (`ℱ (k+1)`-measurable),
  integrable, and `E[g k | ℱ k] = 0`. `IsMDSVec`: a vector m.d.s. (Hayashi (2.2.9), p. 104),
  coordinatewise.
* `pastFiltration`: the information in the own past `σ(g_0, …, g_{k−1})`; an m.d.s. "with respect
  to its own past" (Hayashi (2.2.9)) is `IsMDS P (pastFiltration g hg) g`. `mds_of_le`: an m.d.s.
  with respect to a larger filtration is one with respect to a smaller one (Hansen p. 455), in
  particular with respect to its own past (`mds_own_past`).
* `mds_integral_eq_zero`: an m.d.s. has mean zero (Hansen p. 455; Hayashi p. 104).
* **Theorem 14.10** (`theorem_14_10`, Hansen p. 456) and Hayashi p. 104: a square-integrable
  m.d.s. is serially uncorrelated; `mds_vec_uncorrelated`: `E(g_i g_{i−j}') = 0` for vectors.
* `mds_of_indep_mul`: `g_k = h_k ε_k` with `h_k` known before date `k` and `ε_k` independent of
  the past with mean zero is an m.d.s.; this is Hayashi's ARCH argument (2.2.11)–(2.2.12), Review
  Question 2.2.7 (`g_i = ε_i ε_{i−1}`, `mds_review_2_2_7`) and Hansen's example (14.11). The
  conditional second moment is `h_k² E ε_k²` (`mds_condExp_sq_indep_mul`, Hayashi (2.2.13),
  Hansen p. 456). `mds_of_iid`: an i.i.d. mean-zero sequence is an m.d.s. (Hansen p. 455).
* ARCH(1) (Hayashi (2.2.10)–(2.2.14)): `mds_arch_condExp`, `mds_arch_condExp_sq`,
  `mds_arch_second_moment`.
* Homoskedastic m.d.s. (Hansen **Definition 14.5**, p. 456): `IsHomoskedasticMDS`,
  `mds_homoskedastic_of_iid`.
* Martingales (Hayashi (2.2.4)–(2.2.8); Hansen p. 455): partial sums of an m.d.s. form a martingale
  (`mds_partialSum_martingale`); the first differences of a martingale are an m.d.s.
  (`mds_of_martingale`, Review Question 2.2.6); no anticipated changes (`mds_review_2_2_3`,
  Review Question 2.2.3); revisions of expectations are an m.d.s. (`mds_review_2_2_8`, Review
  Question 2.2.8).
* Random walks (Hayashi (2.2.6)–(2.2.8), Review Question 2.2.5; Hansen Example 14.9):
  `randomWalk`, `mds_randomWalk_martingale`, `mds_randomWalk_variance` (`Var z_n = n σ²`) and
  `mds_randomWalk_not_stationary`.
* The hierarchy (2.2.15) (Hayashi p. 106): an i.i.d. mean-zero finite-variance sequence is a
  stationary m.d.s. (`mds_of_iid`), and a stationary m.d.s. with finite variance is white noise
  (`mds_whiteNoise`).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]

/-! ### Definitions -/

/-- Hansen, **Definition 14.4** (p. 455): `(g, ℱ)` is a martingale difference sequence if
`g k` is adapted (measurable with respect to `ℱ (k+1)`, the information including date `k`), has
`E|g k| < ∞`, and `E[g k | ℱ k] = 0`, where `ℱ k` is the information before date `k`. -/
def IsMDS (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (g : ℕ → Ω → ℝ) : Prop :=
  (∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧ (∀ k, Integrable (g k) P) ∧
    ∀ k, P[g k | ℱ k] =ᵐ[P] 0

/-- Hayashi, (2.2.9), p. 104: a vector process is a martingale difference sequence if each of
its coordinates is one (`E(g_i | g_{i−1}, …, g_1) = 0` element by element). -/
def IsMDSVec {ι : Type*} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (g : ℕ → Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ a, IsMDS P ℱ (fun k ω => g k ω a)

/-- The information in the own past, `ℱ k = σ(g_0, …, g_{k−1})` (Hayashi p. 102, Hansen p. 455:
"the natural filtration"). -/
noncomputable def pastFiltration (g : ℕ → Ω → E) (hg : ∀ k, Measurable (g k)) :
    Filtration ℕ mΩ where
  seq k := ⨆ j ∈ Set.Iio k, MeasurableSpace.comap (g j) mE
  mono' := by
    intro i k hik
    exact iSup₂_le fun j hj => le_iSup₂ (f := fun j (_ : j ∈ Set.Iio k) =>
      MeasurableSpace.comap (g j) mE) j (Set.mem_Iio.2 (lt_of_lt_of_le (Set.mem_Iio.1 hj) hik))
  le' := fun _ => iSup₂_le fun j _ => (hg j).comap_le

/-- `g k` is measurable with respect to its own past up to and including date `k`. -/
theorem mds_measurable_pastFiltration {g : ℕ → Ω → E} (hg : ∀ k, Measurable (g k)) (k : ℕ) :
    Measurable[pastFiltration g hg (k + 1)] (g k) := by
  rw [measurable_iff_comap_le]
  exact le_iSup₂ (f := fun j (_ : j ∈ Set.Iio (k + 1)) => MeasurableSpace.comap (g j) mE) k
    (Set.mem_Iio.2 (Nat.lt_succ_self k))

/-- `g j` is measurable with respect to the information before any later date `k > j`. -/
theorem mds_measurable_pastFiltration_lt {g : ℕ → Ω → E} (hg : ∀ k, Measurable (g k))
    {j k : ℕ} (hjk : j < k) : Measurable[pastFiltration g hg k] (g j) :=
  (mds_measurable_pastFiltration hg j).mono ((pastFiltration g hg).mono hjk) le_rfl

/-- Hansen, **Definition 14.5** (p. 456): a homoskedastic m.d.s. has constant conditional
variance, `E[g_k² | ℱ k] = σ²`. -/
def IsHomoskedasticMDS (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (g : ℕ → Ω → ℝ) (σ2 : ℝ) :
    Prop :=
  IsMDS P ℱ g ∧ ∀ k, P[fun ω => g k ω ^ 2 | ℱ k] =ᵐ[P] fun _ => σ2

/-! ### Basic facts -/

/-- Hansen, p. 455, and Hayashi, (2.2.9), p. 104: an m.d.s. has mean zero,
`E g_k = E[E[g_k | ℱ k]] = 0`. -/
theorem mds_integral_eq_zero {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) (k : ℕ) : ∫ ω, g k ω ∂P = 0 := by
  rw [← integral_condExp (ℱ.le k), integral_congr_ae (h.2.2 k)]
  simp

/-- Hansen, p. 455, Hayashi, Review Question 2.2.7 hint: an m.d.s. with respect to `ℱ` is an
m.d.s. with respect to any smaller filtration `𝒢 ≤ ℱ` to which it is adapted (by the law of
iterated expectations). -/
theorem mds_of_le {P : Measure Ω} [IsFiniteMeasure P] {ℱ 𝒢 : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) (hle : ∀ k, 𝒢 k ≤ ℱ k)
    (hg : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (g k)) : IsMDS P 𝒢 g := by
  refine ⟨hg, h.2.1, fun k => ?_⟩
  have h1 : P[P[g k | ℱ k] | 𝒢 k] =ᵐ[P] P[g k | 𝒢 k] := condExp_condExp_of_le (hle k) (ℱ.le k)
  refine h1.symm.trans ?_
  refine (condExp_congr_ae (h.2.2 k)).trans ?_
  rw [condExp_zero]

/-- Hansen, p. 455 ("when no explicit definition is given it is standard to assume that `ℱ_t`
is the natural filtration"): an m.d.s. with respect to any filtration is an m.d.s. with respect
to its own past (Hayashi's (2.2.9)). -/
theorem mds_own_past {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) (hgm : ∀ k, Measurable (g k)) :
    IsMDS P (pastFiltration g hgm) g := by
  refine mds_of_le h (fun k => iSup₂_le fun j hj => ?_)
    (fun k => (mds_measurable_pastFiltration hgm k).stronglyMeasurable)
  have hj' : j + 1 ≤ k := Set.mem_Iio.1 hj
  exact (measurable_iff_comap_le.1 ((h.1 j).measurable)).trans (ℱ.mono hj')

/-- Hansen, **Theorem 14.10** (p. 456), and Hayashi, p. 104: a square-integrable m.d.s. is
serially uncorrelated, `E[g_j g_k] = 0` for `j < k`. -/
theorem theorem_14_10 {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) (hL : ∀ k, MemLp (g k) 2 P) {j k : ℕ} (hjk : j < k) :
    ∫ ω, g j ω * g k ω ∂P = 0 :=
  MeynTweedie.LimitTheorems.integral_mul_eq_zero_of_condExp (ℱ.le k)
    ((h.1 j).mono (ℱ.mono (Nat.succ_le_of_lt hjk))) ((hL j).integrable_mul (hL k))
    (h.2.1 k) (h.2.2 k)

/-- Hansen, Theorem 14.10 (p. 456), covariance form: `Cov(g_j, g_k) = 0` for `j ≠ k`. -/
theorem mds_covariance_eq_zero {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) (hL : ∀ k, MemLp (g k) 2 P) {j k : ℕ} (hjk : j ≠ k) :
    cov[g j, g k; P] = 0 := by
  rw [covariance_eq_sub (hL j) (hL k)]
  simp only [mds_integral_eq_zero h, mul_zero, sub_zero]
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact theorem_14_10 h hL hlt
  · have := theorem_14_10 h hL hgt
    simp only [Pi.mul_apply]
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

/-- Hayashi, p. 104 (proof that an m.d.s. has no serial correlation), vector form:
`E(g_i g_{i−j}') = 0` for `j ≥ 1`, element by element. -/
theorem mds_vec_uncorrelated {ι : Type*} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {g : ℕ → Ω → EuclideanSpace ℝ ι} (h : IsMDSVec P ℱ g)
    (hL : ∀ k a, MemLp (fun ω => g k ω a) 2 P) {j k : ℕ} (hjk : j < k) (a b : ι) :
    ∫ ω, g k ω a * g j ω b ∂P = 0 := by
  have h0 := MeynTweedie.LimitTheorems.integral_mul_eq_zero_of_condExp (ℱ.le k)
    (((h b).1 j).mono (ℱ.mono (Nat.succ_le_of_lt hjk))) ((hL j b).integrable_mul (hL k a))
    ((h a).2.1 k) ((h a).2.2 k)
  rw [← h0]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

/-- Hansen, **Exercise 14.2** (p. 508): if `(e_t, ℱ_t)` is an m.d.s. and `X_{t−1}` is known at
date `t − 1`, then `u_t = X_{t−1} e_t` is an m.d.s. The book omits the integrability of `u_t`,
which the definition of an m.d.s. requires; it is assumed here. -/
theorem mds_mul_predictable {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {e h : ℕ → Ω → ℝ} (he : IsMDS P ℱ e) (hh : ∀ k, StronglyMeasurable[ℱ k] (h k))
    (hint : ∀ k, Integrable (fun ω => h k ω * e k ω) P) :
    IsMDS P ℱ (fun k ω => h k ω * e k ω) := by
  refine ⟨fun k => ((hh k).mono (ℱ.mono (Nat.le_succ k))).mul (he.1 k), hint, fun k => ?_⟩
  have h1 : P[h k * e k | ℱ k] =ᵐ[P] h k * P[e k | ℱ k] :=
    condExp_mul_of_stronglyMeasurable_left (hh k) (hint k) (he.2.1 k)
  change P[h k * e k | ℱ k] =ᵐ[P] 0
  filter_upwards [h1, he.2.2 k] with ω hω1 hω2
  rw [hω1, Pi.mul_apply, hω2, Pi.zero_apply, mul_zero]

/-- Hansen, **Exercise 14.3** (p. 508): with `σ_t² = E[e_t² | ℱ_{t−1}]`, `u_t = e_t² − σ_t²` is an
m.d.s. (for any adapted `e` with `E e_t² < ∞`). -/
theorem mds_sq_sub_condExp {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {e : ℕ → Ω → ℝ} (he : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e k))
    (hL : ∀ k, MemLp (e k) 2 P) :
    IsMDS P ℱ (fun k => (fun ω => e k ω ^ 2) - P[fun ω => e k ω ^ 2 | ℱ k]) := by
  refine ⟨fun k => ((he k).pow 2).sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k))),
    fun k => (hL k).integrable_sq.sub integrable_condExp, fun k => ?_⟩
  have h1 := condExp_sub (hL k).integrable_sq
    (integrable_condExp (μ := P) (m := ℱ k) (f := fun ω => e k ω ^ 2)) (ℱ k)
  have h3 : P[P[fun ω => e k ω ^ 2 | ℱ k] | ℱ k] = P[fun ω => e k ω ^ 2 | ℱ k] :=
    condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
  filter_upwards [h1] with ω hω1
  rw [hω1, Pi.sub_apply, h3, sub_self]
  rfl

/-! ### Products with independent innovations -/

/-- Hayashi, (2.2.11)–(2.2.12), p. 105, and Hansen, (14.11), p. 455: if `h_k` is known before
date `k` and `ε_k` is independent of the information before date `k` with `E ε_k = 0`, then
`g_k = h_k ε_k` is an m.d.s.: `E[h_k ε_k | ℱ k] = h_k E[ε_k] = 0`. -/
theorem mds_of_indep_mul {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {h ε : ℕ → Ω → ℝ} (hh : ∀ k, StronglyMeasurable[ℱ k] (h k))
    (hε : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ε k)) (hεi : ∀ k, Integrable (ε k) P)
    (hprod : ∀ k, Integrable (fun ω => h k ω * ε k ω) P)
    (hind : ∀ k, Indep (MeasurableSpace.comap (ε k) inferInstance) (ℱ k) P)
    (h0 : ∀ k, ∫ ω, ε k ω ∂P = 0) : IsMDS P ℱ (fun k ω => h k ω * ε k ω) := by
  refine ⟨fun k => ((hh k).mono (ℱ.mono (Nat.le_succ k))).mul (hε k), hprod, fun k => ?_⟩
  have hεm : Measurable (ε k) := (hε k).measurable.mono (ℱ.le (k + 1)) le_rfl
  have h1 : P[h k * ε k | ℱ k] =ᵐ[P] h k * P[ε k | ℱ k] :=
    condExp_mul_of_stronglyMeasurable_left (hh k) (hprod k) (hεi k)
  have h2 : P[ε k | ℱ k] =ᵐ[P] fun _ => ∫ ω, ε k ω ∂P :=
    condExp_indep_eq hεm.comap_le (ℱ.le k) (comap_measurable (ε k)).stronglyMeasurable (hind k)
  change P[h k * ε k | ℱ k] =ᵐ[P] 0
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1, Pi.mul_apply, hω2, h0 k, mul_zero]
  rfl

/-- Hayashi, (2.2.13), p. 105, and Hansen, p. 456: for `g_k = h_k ε_k` as in `mds_of_indep_mul`,
the conditional second moment is `E[g_k² | ℱ k] = h_k² E[ε_k²]`. -/
theorem mds_condExp_sq_indep_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {h ε : Ω → ℝ} {k : ℕ} (hh : StronglyMeasurable[ℱ k] h)
    (hεm : Measurable ε) (hε2 : Integrable (fun ω => ε ω ^ 2) P)
    (hprod : Integrable (fun ω => (h ω * ε ω) ^ 2) P)
    (hind : Indep (MeasurableSpace.comap ε inferInstance) (ℱ k) P) :
    P[fun ω => (h ω * ε ω) ^ 2 | ℱ k] =ᵐ[P] fun ω => h ω ^ 2 * ∫ ω, ε ω ^ 2 ∂P := by
  have e : (fun ω => (h ω * ε ω) ^ 2) = (fun ω => h ω ^ 2) * fun ω => ε ω ^ 2 := by
    funext ω
    simp only [Pi.mul_apply]
    ring
  have hprod' : Integrable ((fun ω => h ω ^ 2) * fun ω => ε ω ^ 2) P := by
    rw [← e]
    exact hprod
  have h1 := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := ℱ k)
    (f := fun ω => h ω ^ 2) (hh.pow 2) hprod' hε2
  have hsq : StronglyMeasurable[MeasurableSpace.comap ε inferInstance] fun ω => ε ω ^ 2 :=
    ((comap_measurable ε).pow_const 2).stronglyMeasurable
  have h2 : P[fun ω => ε ω ^ 2 | ℱ k] =ᵐ[P] fun _ => ∫ ω, ε ω ^ 2 ∂P :=
    condExp_indep_eq hεm.comap_le (ℱ.le k) hsq hind
  rw [e]
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1, Pi.mul_apply, hω2]

/-- Hansen, p. 455: an i.i.d. sequence with mean zero is an m.d.s. with respect to its own past
(the first formulation in Hayashi's hierarchy (2.2.15)). -/
theorem mds_of_iid {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : Econometrics.Asymptotics.RandomSample P X) (hint : Integrable (X 0) P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) : IsMDS P (pastFiltration X hX.measurable) X := by
  have hint' : ∀ k, Integrable (X k) P := fun k => (hX.identDistrib k).integrable_iff.2 hint
  refine ⟨fun k => (mds_measurable_pastFiltration hX.measurable k).stronglyMeasurable,
    hint', fun k => ?_⟩
  have hind : Indep (MeasurableSpace.comap (X k) inferInstance)
      (pastFiltration X hX.measurable k) P := by
    have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (X i) inferInstance)
      (fun i => (hX.measurable i).comap_le) ((iIndepFun_iff_iIndep _ X P).1 hX.indep)
      (S := {k}) (T := Set.Iio k) (Set.disjoint_singleton_left.2 (by simp))
    rwa [iSup_singleton] at h
  have h2 := condExp_indep_eq (hX.measurable k).comap_le ((pastFiltration X hX.measurable).le k)
    (comap_measurable (X k)).stronglyMeasurable hind
  rw [(hX.identDistrib k).integral_eq, h0] at h2
  exact h2

/-- Hansen, p. 456: a square-integrable i.i.d. sequence with mean zero is a homoskedastic m.d.s.
with respect to its own past, `E[g_k² | ℱ k] = E g_0²`. -/
theorem mds_homoskedastic_of_iid {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : Econometrics.Asymptotics.RandomSample P X) (hL : MemLp (X 0) 2 P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) :
    IsHomoskedasticMDS P (pastFiltration X hX.measurable) X (∫ ω, X 0 ω ^ 2 ∂P) := by
  refine ⟨mds_of_iid hX (hL.integrable one_le_two) h0, fun k => ?_⟩
  have hind : Indep (MeasurableSpace.comap (X k) inferInstance)
      (pastFiltration X hX.measurable k) P := by
    have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (X i) inferInstance)
      (fun i => (hX.measurable i).comap_le) ((iIndepFun_iff_iIndep _ X P).1 hX.indep)
      (S := {k}) (T := Set.Iio k) (Set.disjoint_singleton_left.2 (by simp))
    rwa [iSup_singleton] at h
  have hsq : StronglyMeasurable[MeasurableSpace.comap (X k) inferInstance] fun ω => X k ω ^ 2 :=
    ((comap_measurable (X k)).pow_const 2).stronglyMeasurable
  have h2 := condExp_indep_eq (hX.measurable k).comap_le ((pastFiltration X hX.measurable).le k)
    hsq hind
  have hE : ∫ ω, X k ω ^ 2 ∂P = ∫ ω, X 0 ω ^ 2 ∂P :=
    ((hX.identDistrib k).comp (measurable_id.pow_const 2)).integral_eq
  rw [hE] at h2
  exact h2

/-- The filtration shifted by one date, `ℱ' k = ℱ (k+1)`. -/
def mdsNextFiltration (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq k := ℱ (k + 1)
  mono' := fun _ _ hik => ℱ.mono (Nat.succ_le_succ hik)
  le' := fun k => ℱ.le (k + 1)

/-- Hayashi, **Review Question 2.2.7** (p. 108), and Hansen, (14.11), p. 455: for an independent
white noise process `ε` (i.i.d., mean zero), `g_i = ε_i ε_{i−1}` is an m.d.s., with respect to
`σ(ε_0, …, ε_i)` and, by the hint (iterated expectations), with respect to its own past. -/
theorem mds_review_2_2_7 {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hε : Econometrics.Asymptotics.RandomSample P ε) (hint : Integrable (ε 0) P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) :
    IsMDS P (mdsNextFiltration (pastFiltration ε hε.measurable))
      (fun k ω => ε k ω * ε (k + 1) ω) ∧
    IsMDS P (pastFiltration (fun k ω => ε k ω * ε (k + 1) ω)
      (fun k => (hε.measurable k).mul (hε.measurable (k + 1))))
      (fun k ω => ε k ω * ε (k + 1) ω) := by
  set ℱ := pastFiltration ε hε.measurable
  have hint' : ∀ k, Integrable (ε k) P := fun k => (hε.identDistrib k).integrable_iff.2 hint
  have hind : ∀ k, Indep (MeasurableSpace.comap (ε (k + 1)) inferInstance)
      (mdsNextFiltration ℱ k) P := by
    intro k
    have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (ε i) inferInstance)
      (fun i => (hε.measurable i).comap_le) ((iIndepFun_iff_iIndep _ ε P).1 hε.indep)
      (S := {k + 1}) (T := Set.Iio (k + 1)) (Set.disjoint_singleton_left.2 (by simp))
    rwa [iSup_singleton] at h
  have h1 : IsMDS P (mdsNextFiltration ℱ) (fun k ω => ε k ω * ε (k + 1) ω) := by
    refine mds_of_indep_mul (h := ε) (ε := fun k => ε (k + 1))
      (fun k => (mds_measurable_pastFiltration hε.measurable k).stronglyMeasurable)
      (fun k => (mds_measurable_pastFiltration hε.measurable (k + 1)).stronglyMeasurable)
      (fun k => hint' (k + 1)) (fun k => ?_) hind
      (fun k => by rw [(hε.identDistrib (k + 1)).integral_eq, h0])
    exact (hε.indep.indepFun (Nat.ne_of_lt (Nat.lt_succ_self k))).integrable_mul
      (hint' k) (hint' (k + 1))
  refine ⟨h1, mds_own_past h1 _⟩

/-! ### ARCH(1) (Hayashi (2.2.10)–(2.2.14)) -/

/-- Hayashi, (2.2.10)–(2.2.12), p. 105: in an ARCH(1) process
`g_{k+1} = √(ζ + α g_k²) ε_{k+1}`, with `ε_{k+1}` independent of the information before date
`k+1` and `E ε = 0`, `E[g_{k+1} | ℱ (k+1)] = 0`. -/
theorem mds_arch_condExp {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {g ε : ℕ → Ω → ℝ} {ζ α : ℝ} (hg : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hε : ∀ k, Measurable (ε k))
    (hind : ∀ k, Indep (MeasurableSpace.comap (ε (k + 1)) inferInstance) (ℱ (k + 1)) P)
    (hεi : ∀ k, Integrable (ε k) P) (hε0 : ∀ k, ∫ ω, ε k ω ∂P = 0)
    (hgi : ∀ k, Integrable (g k) P)
    (hrec : ∀ k ω, g (k + 1) ω = Real.sqrt (ζ + α * g k ω ^ 2) * ε (k + 1) ω) (k : ℕ) :
    P[g (k + 1) | ℱ (k + 1)] =ᵐ[P] 0 := by
  have hh : StronglyMeasurable[ℱ (k + 1)] fun ω => Real.sqrt (ζ + α * g k ω ^ 2) :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.add
      (measurable_const.mul ((hg k).measurable.pow_const 2)))).stronglyMeasurable
  have e : g (k + 1) = (fun ω => Real.sqrt (ζ + α * g k ω ^ 2)) * ε (k + 1) := by
    funext ω
    exact hrec k ω
  have hprod : Integrable ((fun ω => Real.sqrt (ζ + α * g k ω ^ 2)) * ε (k + 1)) P := by
    rw [← e]
    exact hgi (k + 1)
  have h1 := condExp_mul_of_stronglyMeasurable_left hh hprod (hεi (k + 1))
  have h2 : P[ε (k + 1) | ℱ (k + 1)] =ᵐ[P] fun _ => ∫ ω, ε (k + 1) ω ∂P :=
    condExp_indep_eq (hε (k + 1)).comap_le (ℱ.le (k + 1))
      (comap_measurable (ε (k + 1))).stronglyMeasurable (hind k)
  rw [e]
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1, Pi.mul_apply, hω2, hε0, mul_zero]
  rfl

/-- Hayashi, (2.2.13), p. 105: in an ARCH(1) process with `ζ ≥ 0`, `α ≥ 0` and `E ε² = 1`, the
conditional second moment is `E[g_{k+1}² | ℱ (k+1)] = ζ + α g_k²` (own conditional
heteroskedasticity). -/
theorem mds_arch_condExp_sq {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {g ε : ℕ → Ω → ℝ} {ζ α : ℝ} (hζ : 0 ≤ ζ) (hα : 0 ≤ α)
    (hg : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hε : ∀ k, Measurable (ε k))
    (hind : ∀ k, Indep (MeasurableSpace.comap (ε (k + 1)) inferInstance) (ℱ (k + 1)) P)
    (hεL : ∀ k, MemLp (ε k) 2 P) (hε2 : ∀ k, ∫ ω, ε k ω ^ 2 ∂P = 1)
    (hgL : ∀ k, MemLp (g k) 2 P)
    (hrec : ∀ k ω, g (k + 1) ω = Real.sqrt (ζ + α * g k ω ^ 2) * ε (k + 1) ω) (k : ℕ) :
    P[fun ω => g (k + 1) ω ^ 2 | ℱ (k + 1)] =ᵐ[P] fun ω => ζ + α * g k ω ^ 2 := by
  have hh : StronglyMeasurable[ℱ (k + 1)] fun ω => Real.sqrt (ζ + α * g k ω ^ 2) :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.add
      (measurable_const.mul ((hg k).measurable.pow_const 2)))).stronglyMeasurable
  have e : (fun ω => g (k + 1) ω ^ 2) =
      fun ω => (Real.sqrt (ζ + α * g k ω ^ 2) * ε (k + 1) ω) ^ 2 := by
    funext ω
    rw [hrec k ω]
  have hprod : Integrable (fun ω => (Real.sqrt (ζ + α * g k ω ^ 2) * ε (k + 1) ω) ^ 2) P := by
    rw [← e]
    exact (hgL (k + 1)).integrable_sq
  have h := mds_condExp_sq_indep_mul (k := k + 1) hh (hε (k + 1)) (hεL (k + 1)).integrable_sq
    hprod (hind k)
  rw [e]
  filter_upwards [h] with ω hω
  rw [hω, hε2, mul_one, Real.sq_sqrt (add_nonneg hζ (mul_nonneg hα (sq_nonneg _)))]

/-- Hayashi, (2.2.14), p. 105: in a stationary ARCH(1) process (`E g_{k+1}² = E g_k²`) with
`α ≠ 1`, the unconditional second moment is `E g² = ζ / (1 − α)`. The book states the
stationarity condition as `|α| < 1`; the model needs `α ≥ 0` (so that `ζ + α g² ≥ 0`), and
the formula needs only `α ≠ 1`. -/
theorem mds_arch_second_moment {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {g ε : ℕ → Ω → ℝ} {ζ α : ℝ} (hζ : 0 ≤ ζ) (hα : 0 ≤ α)
    (hα1 : α ≠ 1) (hg : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hε : ∀ k, Measurable (ε k))
    (hind : ∀ k, Indep (MeasurableSpace.comap (ε (k + 1)) inferInstance) (ℱ (k + 1)) P)
    (hεL : ∀ k, MemLp (ε k) 2 P) (hε2 : ∀ k, ∫ ω, ε k ω ^ 2 ∂P = 1)
    (hgL : ∀ k, MemLp (g k) 2 P)
    (hrec : ∀ k ω, g (k + 1) ω = Real.sqrt (ζ + α * g k ω ^ 2) * ε (k + 1) ω) (k : ℕ)
    (hstat : ∫ ω, g (k + 1) ω ^ 2 ∂P = ∫ ω, g k ω ^ 2 ∂P) :
    ∫ ω, g k ω ^ 2 ∂P = ζ / (1 - α) := by
  have h := mds_arch_condExp_sq hζ hα hg hε hind hεL hε2 hgL hrec k
  have hE : ∫ ω, g (k + 1) ω ^ 2 ∂P = ζ + α * ∫ ω, g k ω ^ 2 ∂P := by
    rw [← integral_condExp (ℱ.le (k + 1)), integral_congr_ae h,
      integral_add (integrable_const _) ((hgL k).integrable_sq.const_mul α), integral_const,
      integral_const_mul]
    simp
  have h1 : (1 - α) ≠ 0 := sub_ne_zero.2 (Ne.symm hα1)
  rw [eq_div_iff h1]
  linarith

/-- Non-vacuity of the ARCH(1) results: for an i.i.d. sequence `ε` with mean `0` and unit
variance and any `ζ ≥ 0`, `g_k = √ζ ε_k` is an ARCH(1) process with `α = 0` with respect to the
own past of `ε`, so all hypotheses of `mds_arch_condExp_sq` hold. -/
theorem mds_arch_instance {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hε : Econometrics.Asymptotics.RandomSample P ε) (hL : MemLp (ε 0) 2 P) (ζ : ℝ) :
    (∀ k, StronglyMeasurable[pastFiltration ε hε.measurable (k + 1)]
      (fun ω => Real.sqrt ζ * ε k ω)) ∧
    (∀ k, Indep (MeasurableSpace.comap (ε (k + 1)) inferInstance)
      (pastFiltration ε hε.measurable (k + 1)) P) ∧
    (∀ k, MemLp (fun ω => Real.sqrt ζ * ε k ω) 2 P) ∧
    ∀ k ω, Real.sqrt ζ * ε (k + 1) ω =
      Real.sqrt (ζ + 0 * (Real.sqrt ζ * ε k ω) ^ 2) * ε (k + 1) ω := by
  refine ⟨fun k => (measurable_const.mul
    (mds_measurable_pastFiltration hε.measurable k)).stronglyMeasurable, fun k => ?_,
    fun k => ((hε.identDistrib k).memLp_iff.2 hL).const_mul _, fun k ω => by simp⟩
  have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (ε i) inferInstance)
    (fun i => (hε.measurable i).comap_le) ((iIndepFun_iff_iIndep _ ε P).1 hε.indep)
    (S := {k + 1}) (T := Set.Iio (k + 1)) (Set.disjoint_singleton_left.2 (by simp))
  rwa [iSup_singleton] at h

/-! ### Martingales -/

/-- Hayashi, p. 104 ("the cumulative sum created from a martingale difference sequence is a
martingale"), Hansen, p. 455: the partial sums `S_n = Σ_{k<n} g_k` of an m.d.s. form a
martingale. -/
theorem mds_partialSum_martingale {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) :
    Martingale (fun n ω => ∑ k ∈ Finset.range n, g k ω) ℱ P := by
  refine martingale_of_condExp_sub_eq_zero_nat (fun n => ?_)
    (fun n => integrable_finsetSum _ fun k _ => h.2.1 k) (fun n => ?_)
  · refine Finset.stronglyMeasurable_fun_sum _ fun k hk => ?_
    exact (h.1 k).mono (ℱ.mono (Finset.mem_range.1 hk))
  · have e : ((fun ω => ∑ k ∈ Finset.range (n + 1), g k ω) -
        fun ω => ∑ k ∈ Finset.range n, g k ω) = g n := by
      funext ω
      simp [Finset.sum_range_succ]
    rw [e]
    exact h.2.2 n

/-- Hayashi, **Review Question 2.2.6** (p. 108), and p. 104: the first differences
`g_k = z_{k+1} − z_k` of a martingale form an m.d.s. -/
theorem mds_of_martingale {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {z : ℕ → Ω → ℝ} (hz : Martingale z ℱ P) :
    IsMDS P ℱ (fun k => z (k + 1) - z k) := by
  refine ⟨fun k => (hz.stronglyAdapted (k + 1)).sub
      ((hz.stronglyAdapted k).mono (ℱ.mono (Nat.le_succ k))),
    fun k => (hz.integrable (k + 1)).sub (hz.integrable k), fun k => ?_⟩
  have h1 := condExp_sub (hz.integrable (k + 1)) (hz.integrable k) (ℱ k)
  have h2 := hz.condExp_ae_eq (Nat.le_succ k)
  have h3 : P[z k | ℱ k] = z k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hz.stronglyAdapted k) (hz.integrable k)
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1, Pi.sub_apply, hω2, h3, sub_self]
  rfl

/-- Hayashi, **Review Question 2.2.3** (p. 108), no anticipated changes in martingales: for a
martingale `x` with respect to `ℱ`, `E(x_{i+j} | ℱ i) = x_i` and
`E(x_{i+j+1} − x_{i+j} | ℱ i) = 0` for all `j ≥ 0`. -/
theorem mds_review_2_2_3 {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {x : ℕ → Ω → ℝ} (hx : Martingale x ℱ P) (i j : ℕ) :
    P[x (i + j) | ℱ i] =ᵐ[P] x i ∧ P[x (i + j + 1) - x (i + j) | ℱ i] =ᵐ[P] 0 := by
  refine ⟨hx.condExp_ae_eq (Nat.le_add_right i j), ?_⟩
  have h1 := condExp_sub (hx.integrable (i + j + 1)) (hx.integrable (i + j)) (ℱ i)
  have h2 := hx.condExp_ae_eq (show i ≤ i + j + 1 by omega)
  have h3 := hx.condExp_ae_eq (Nat.le_add_right i j)
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  rw [hω1, Pi.sub_apply, hω2, hω3, sub_self]
  rfl

/-- Hayashi, **Review Question 2.2.8** (p. 108), revision of expectations: for integrable `y_k`,
the revisions `r_k = E(y_{k+1} | ℱ (k+1)) − E(y_{k+1} | ℱ k)` (the change in the forecast of
`y_{k+1}` when one more observation is added to the information set) form an m.d.s. With
`ℱ = pastFiltration y` these are Hayashi's `r_{i1}`. -/
theorem mds_review_2_2_8 {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {y : ℕ → Ω → ℝ} :
    IsMDS P ℱ (fun k => P[y (k + 1) | ℱ (k + 1)] - P[y (k + 1) | ℱ k]) := by
  refine ⟨fun k => stronglyMeasurable_condExp.sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k))),
    fun k => integrable_condExp.sub integrable_condExp, fun k => ?_⟩
  have h1 := condExp_sub (integrable_condExp (μ := P) (m := ℱ (k + 1)) (f := y (k + 1)))
    (integrable_condExp (μ := P) (m := ℱ k) (f := y (k + 1))) (ℱ k)
  have h2 : P[P[y (k + 1) | ℱ (k + 1)] | ℱ k] =ᵐ[P] P[y (k + 1) | ℱ k] :=
    condExp_condExp_of_le (ℱ.mono (Nat.le_succ k)) (ℱ.le (k + 1))
  have h3 : P[P[y (k + 1) | ℱ k] | ℱ k] = P[y (k + 1) | ℱ k] :=
    condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1, Pi.sub_apply, hω2, h3, sub_self]
  rfl

/-! ### Random walks -/

/-- Hayashi, (2.2.6), p. 103, and Hansen, Example 14.9 (p. 449): the random walk
`z_n = g_0 + ⋯ + g_{n−1}` (with `z_0 = 0`). -/
def randomWalk (g : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range n, g k ω

/-- Hayashi, (2.2.8), p. 103: a random walk built from an independent white noise process is a
martingale (with respect to the own past of the increments). -/
theorem mds_randomWalk_martingale {P : Measure Ω} [IsProbabilityMeasure P] {g : ℕ → Ω → ℝ}
    (hg : Econometrics.Asymptotics.RandomSample P g) (hint : Integrable (g 0) P)
    (h0 : ∫ ω, g 0 ω ∂P = 0) :
    Martingale (randomWalk g) (pastFiltration g hg.measurable) P :=
  mds_partialSum_martingale (mds_of_iid hg hint h0)

/-- Hayashi, Review Question 2.2.5 (p. 108), and Hansen, Example 14.9: the variance of a random
walk grows linearly, `Var(z_n) = n σ²`. -/
theorem mds_randomWalk_variance {P : Measure Ω} [IsProbabilityMeasure P] {g : ℕ → Ω → ℝ}
    (hg : Econometrics.Asymptotics.RandomSample P g) (hL : MemLp (g 0) 2 P) (n : ℕ) :
    Var[randomWalk g n; P] = n * Var[g 0; P] := by
  have hL' : ∀ k, MemLp (g k) 2 P := fun k => (hg.identDistrib k).memLp_iff.2 hL
  have e : randomWalk g n = ∑ k ∈ Finset.range n, g k := by
    funext ω
    simp [randomWalk]
  rw [e, IndepFun.variance_sum (fun k _ => hL' k)
    (fun i _ j _ hij => hg.indep.indepFun hij)]
  simp [(hg.identDistrib _).variance_eq]

/-- Hayashi, **Review Question 2.2.5** (p. 108): a random walk with non-degenerate increments
(`Var g > 0`) is not stationary, neither covariance stationary nor strictly stationary. -/
theorem mds_randomWalk_not_stationary {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Ω → ℝ} (hg : Econometrics.Asymptotics.RandomSample P g) (hL : MemLp (g 0) 2 P)
    (hσ : Var[g 0; P] ≠ 0) :
    ¬ IsCovStationary P (randomWalk g) ∧ ¬ IsStrictlyStationary P (randomWalk g) := by
  have hL' : ∀ k, MemLp (g k) 2 P := fun k => (hg.identDistrib k).memLp_iff.2 hL
  have hzm : ∀ n, Measurable (randomWalk g n) := fun n =>
    Finset.measurable_fun_sum _ fun k _ => hg.measurable k
  have hzL : ∀ n, MemLp (randomWalk g n) 2 P := by
    intro n
    have e : randomWalk g n = ∑ k ∈ Finset.range n, g k := by
      funext ω
      simp [randomWalk]
    rw [e]
    exact memLp_finsetSum' _ fun k _ => hL' k
  have hcs : ¬ IsCovStationary P (randomWalk g) := by
    intro h
    have h1 := h.2.2 1 0
    rw [covariance_self (hzm 1).aemeasurable,
      covariance_self (hzm 0).aemeasurable, mds_randomWalk_variance hg hL,
      mds_randomWalk_variance hg hL] at h1
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul] at h1
    exact hσ h1
  exact ⟨hcs, fun h => hcs (covstat_of_stationary hzm h (hzL 0))⟩

/-! ### The hierarchy (2.2.15) -/

/-- Hayashi, (2.2.15), p. 106, "(2) ⇒ (3)", and Hansen p. 474 ("a MDS is white noise"): a
strictly stationary m.d.s. with finite variance is white noise. -/
theorem mds_whiteNoise {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (h : IsMDS P ℱ g) (hgm : ∀ k, Measurable (g k))
    (hst : IsStrictlyStationary P g) (hL : MemLp (g 0) 2 P) : IsWhiteNoise P g := by
  have hcs := covstat_of_stationary hgm hst hL
  exact ⟨hcs, mds_integral_eq_zero h, fun j hj => mds_covariance_eq_zero h hcs.1 hj⟩

/-- Hayashi, (2.2.15), p. 106, "(1) ⇒ (2)": an independent white noise process (i.i.d., mean
zero, finite variance) is a stationary m.d.s. with finite variance. -/
theorem mds_stationary_of_iid {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : Econometrics.Asymptotics.RandomSample P X) (hL : MemLp (X 0) 2 P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) :
    IsStrictlyStationary P X ∧ IsMDS P (pastFiltration X hX.measurable) X :=
  ⟨stat_randomSample hX, mds_of_iid hX (hL.integrable one_le_two) h0⟩

end Econometrics.ErgodicStationary
