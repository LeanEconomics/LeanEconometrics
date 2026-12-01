import EMFAsymptotics.RandomSample
import StructuralEstimation.GMBasic
import StructuralEstimation.MLLikelihood
import Mathlib.Order.Filter.Extr
import StructuralEstimation.GMULLN
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import StructuralEstimation.GMConsistency
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import EMFAsymptotics.ContinuousMapping
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Calculus.Deriv.Pow
import EMFErgodicStationary.ErgodicTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import EMFAsymptotics.DeltaMethod
import StructuralEstimation.GMNormality
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import StructuralEstimation.GMLemma1211
import EMFSamplingDistributions.GaussianQuadratic
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Extremum estimators (Hayashi §7.1, pp. 445–456; Hansen §§22.1–22.3, pp. 761–762)

Random objective functions and the estimators that optimise them, in both orientations.

* A *random objective* is `Q : ℕ → Ω → T → ℝ`, `Q n ω θ = Qₙ(θ)` evaluated at the data `ω`
  (Hayashi's `Qₙ(θ)` "depends not only on `θ` but also on the sample", p. 446). The parameter
  space `Θ` is any set in a type `T` (later a metric space, or `ℝ^p` as `Fin p → ℝ`).
* `IsExtremumEstimator Q Θ θh` (Hayashi (7.1.1)): `θ̂ₙ(ω) ∈ Θ` maximises `Qₙ` over `Θ`;
  `IsMEstimatorMin S Θ θh` (Hansen §22.1): `θ̂ₙ(ω) ∈ Θ` minimises `Sₙ` over `Θ`. Minimising `Sₙ` is
  maximising `−Sₙ` (`isMEstimatorMin_iff`).
* M-estimators (Hayashi (7.1.2); Hansen §22.1): `mObjective m X n ω θ = (1/n) Σ_{t<n} m(w_t; θ)`,
  which is F4's `sampleMean` of `m(w_t; θ)` (`mObjective_eq_sampleMean`).
* GMM (Hayashi (7.1.3)): `gmmObjective X g Wh n ω θ = −½ gₙ(θ)' Ŵ gₙ(θ)` with Miao's sample
  moment `gₙ` (`gm_sampleMoment`); maximising it is minimising Miao's `Q_T = gₙ'Ŵgₙ`
  (`gmmObjective_isMaxOn_iff`), and Hansen's `J(β) = n gₙ'Ŵgₙ` (§13.25) has the same minimisers
  for `n ≥ 1` (`hansenJ_isMinOn_iff`).
* Maximum likelihood (Hayashi (7.1.4)–(7.1.6)): the average log likelihood is the M-estimator
  objective with `m = log f` and is `(1/n)` times Miao's log likelihood (`eq_7_1_6`); maximising
  the likelihood and the average log likelihood is the same problem (`eq_7_1_5`).
* Conditional ML (Hayashi (7.1.9)–(7.1.11), pp. 450–451): with a joint density
  `f(y|x;θ) f(x;ψ)` and `θ`, `ψ` unrelated, the conditional and the joint ML estimators of `θ`
  coincide (`condML_eq_jointML`).
* Invariance (Hayashi (7.1.16)–(7.1.17), p. 452): if `Q̃ₙ(τ(θ)) = Qₙ(θ)` on `Θ`, then `θ̂` maximises
  `Qₙ` on `Θ` iff `τ(θ̂)` maximises `Q̃ₙ` on `τ(Θ)` (`eq_7_1_17`); ML is invariant
  (`ml_invariant`).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory Finset

variable {Ω T E : Type*}

/-! ### Extremum estimators and m-estimators -/

/-- Hayashi, (7.1.1), p. 446: `θ̂ₙ(ω)` *maximises `Qₙ(θ)` subject to `θ ∈ Θ`*, for every sample
size `n` and every data point `ω`. -/
def IsExtremumEstimator (Q : ℕ → Ω → T → ℝ) (Θ : Set T) (θh : ℕ → Ω → T) : Prop :=
  ∀ n ω, θh n ω ∈ Θ ∧ IsMaxOn (Q n ω) Θ (θh n ω)

/-- Hansen, §22.1, p. 761: an *m-estimator* `θ̂ = argmin_{θ∈Θ} Sₙ(θ)` (the minimisation
orientation; Hansen's criteria are minimised). -/
def IsMEstimatorMin (S : ℕ → Ω → T → ℝ) (Θ : Set T) (θh : ℕ → Ω → T) : Prop :=
  ∀ n ω, θh n ω ∈ Θ ∧ IsMinOn (S n ω) Θ (θh n ω)

/-- Minimising `f` is maximising `−f`. -/
theorem ext_isMinOn_iff_neg (f : T → ℝ) (Θ : Set T) (a : T) :
    IsMinOn f Θ a ↔ IsMaxOn (fun θ => -f θ) Θ a := by
  simp only [isMinOn_iff, isMaxOn_iff, neg_le_neg_iff]

/-- Hansen, §22.1 vs Hayashi, (7.1.1): `θ̂` minimises `Sₙ` iff it maximises `Qₙ = −Sₙ`. -/
theorem isMEstimatorMin_iff (S : ℕ → Ω → T → ℝ) (Θ : Set T) (θh : ℕ → Ω → T) :
    IsMEstimatorMin S Θ θh ↔ IsExtremumEstimator (fun n ω θ => -S n ω θ) Θ θh := by
  simp only [IsMEstimatorMin, IsExtremumEstimator, ext_isMinOn_iff_neg]

/-- Hayashi, (7.1.2), p. 447 (Hansen, §22.1, p. 761, `Sₙ(θ)`): the M-estimator objective
`Qₙ(θ) = (1/n) Σ_{t<n} m(w_t; θ)` (the observations `w_1, …, w_n` are `X 0, …, X (n−1)`). -/
noncomputable def mObjective (m : E → T → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) (θ : T) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ range n, m (X t ω) θ

/-- Hayashi, (7.1.2): the M-estimator objective at `θ` is the sample mean of `m(w_t; θ)`. -/
theorem mObjective_eq_sampleMean (m : E → T → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) (θ : T) :
    mObjective m X n ω θ = Econometrics.Asymptotics.sampleMean (fun t ω => m (X t ω) θ) n ω := by
  simp [mObjective, Econometrics.Asymptotics.sampleMean]

/-- Hansen, §22.1: minimising `(1/n) Σ ρ(Yᵢ, Xᵢ, θ)` is maximising `(1/n) Σ (−ρ)`. -/
theorem mObjective_neg (m : E → T → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) (θ : T) :
    mObjective (fun w θ => -m w θ) X n ω θ = -mObjective m X n ω θ := by
  simp [mObjective, Finset.sum_neg_distrib]

/-! ### GMM -/

/-- Hayashi, (7.1.3), p. 447: the GMM objective `Qₙ(θ) = −½ gₙ(θ)' Ŵ gₙ(θ)` with
`gₙ(θ) = (1/n) Σ_{t<n} g(w_t; θ)` (Miao's `gm_sampleMoment`). -/
noncomputable def gmmObjective {p K : ℕ} (X : ℕ → Ω → E) (g : E → (Fin p → ℝ) → Fin K → ℝ)
    (Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ) (n : ℕ) (ω : Ω) (θ : Fin p → ℝ) : ℝ :=
  -(1 / 2) * Miao.StructuralEstimation.gm_quadForm (Wh n ω)
    (Miao.StructuralEstimation.gm_sampleMoment X g n ω θ)

/-- Hayashi, (7.1.3), p. 447: "maximizing this objective function is equivalent to minimizing
the distance `gₙ(θ)'Ŵgₙ(θ)`": `θ̂` maximises Hayashi's `Qₙ` iff it minimises Miao's GMM
objective `gm_objective`. -/
theorem gmmObjective_isMaxOn_iff {p K : ℕ} (X : ℕ → Ω → E) (g : E → (Fin p → ℝ) → Fin K → ℝ)
    (Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ) (n : ℕ) (ω : Ω) (Θ : Set (Fin p → ℝ))
    (θ : Fin p → ℝ) :
    IsMaxOn (gmmObjective X g Wh n ω) Θ θ ↔
      IsMinOn (Miao.StructuralEstimation.gm_objective X g Wh n ω) Θ θ := by
  simp only [isMaxOn_iff, isMinOn_iff, gmmObjective, Miao.StructuralEstimation.gm_objective]
  refine forall₂_congr fun x _ => ?_
  constructor <;> intro h <;> linarith

/-- Hansen, §13.25, p. 432: the nonlinear GMM criterion `J(β) = n gₙ(β)' Ŵ gₙ(β)`. -/
noncomputable def hansenJ {p K : ℕ} (X : ℕ → Ω → E) (g : E → (Fin p → ℝ) → Fin K → ℝ)
    (Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ) (n : ℕ) (ω : Ω) (β : Fin p → ℝ) : ℝ :=
  n * Miao.StructuralEstimation.gm_objective X g Wh n ω β

/-- Hansen, §13.25: for `n ≥ 1`, `β̂` minimises `J(β) = n gₙ'Ŵgₙ` iff it maximises Hayashi's
`−½ gₙ'Ŵgₙ`. -/
theorem hansenJ_isMinOn_iff {p K : ℕ} (X : ℕ → Ω → E) (g : E → (Fin p → ℝ) → Fin K → ℝ)
    (Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (Θ : Set (Fin p → ℝ))
    (β : Fin p → ℝ) :
    IsMinOn (hansenJ X g Wh n ω) Θ β ↔ IsMaxOn (gmmObjective X g Wh n ω) Θ β := by
  rw [gmmObjective_isMaxOn_iff]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [isMinOn_iff, hansenJ]
  exact forall₂_congr fun x _ => mul_le_mul_iff_right₀ hn'

/-! ### Maximum likelihood -/

/-- Hayashi, (7.1.6), p. 449: the average log likelihood
`Qₙ(θ) = (1/n) Σ_{t<n} log f(w_t; θ)` is the M-estimator objective with `m = log f`, and it is
`1/n` times the log likelihood (7.1.5) (Miao's `ml_logLikelihood` of the sample
`(w_1, …, w_n)`). -/
theorem eq_7_1_6 (f : E → T → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) (θ : T) :
    mObjective (fun w θ => Real.log (f w θ)) X n ω θ =
      (n : ℝ)⁻¹ * Miao.StructuralEstimation.ml_logLikelihood f (fun t : Fin n => X t ω) θ := by
  simp only [mObjective, Miao.StructuralEstimation.ml_logLikelihood]
  rw [Finset.sum_range (fun t => Real.log (f (X t ω) θ))]

/-- Hayashi, (7.1.4)–(7.1.6), pp. 448–449: for a positive density and `n ≥ 1`, maximising the
likelihood `Π_{t<n} f(w_t; θ)` over `Θ` is maximising the average log likelihood (the ML
estimator is an M-estimator). -/
theorem eq_7_1_5 (f : E → T → ℝ) (X : ℕ → Ω → E) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (Θ : Set T)
    (θh : T) (hpos : ∀ θ t, 0 < f (X t ω) θ) :
    IsMaxOn (Miao.StructuralEstimation.ml_likelihood f (fun t : Fin n => X t ω)) Θ θh ↔
      IsMaxOn (mObjective (fun w θ => Real.log (f w θ)) X n ω) Θ θh := by
  rw [Miao.StructuralEstimation.ml_isMaxOn_likelihood_iff f _ Θ θh fun θ t => hpos θ t]
  have hn' : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hn)
  simp only [isMaxOn_iff, eq_7_1_6]
  exact forall₂_congr fun x _ => (mul_le_mul_iff_right₀ hn').symm

/-- Hayashi, (7.1.10)–(7.1.11), pp. 450–451: with joint density `f(y|x;θ) f(x;ψ)` and `θ`, `ψ`
not functionally related, the average joint log likelihood is the average conditional log
likelihood plus a term free of `θ`; so for every `ψ` the conditional ML estimator of `θ` is
numerically the joint ML estimator. -/
theorem condML_eq_jointML {Y Xr Ψ : Type*} (fc : Y × Xr → T → ℝ) (fm : Xr → Ψ → ℝ)
    (W : ℕ → Ω → Y × Xr) (n : ℕ) (ω : Ω) (Θ : Set T) (θh : T) (ψ : Ψ)
    (hc : ∀ θ t, 0 < fc (W t ω) θ) (hm : ∀ t, 0 < fm (W t ω).2 ψ) :
    IsMaxOn (fun θ => mObjective (fun w θ => Real.log (fc w θ * fm w.2 ψ)) W n ω θ) Θ θh ↔
      IsMaxOn (mObjective (fun w θ => Real.log (fc w θ)) W n ω) Θ θh := by
  have e : ∀ θ, mObjective (fun w θ => Real.log (fc w θ * fm w.2 ψ)) W n ω θ =
      mObjective (fun w θ => Real.log (fc w θ)) W n ω θ +
        (n : ℝ)⁻¹ * ∑ t ∈ range n, Real.log (fm (W t ω).2 ψ) := by
    intro θ
    simp only [mObjective]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    exact Real.log_mul (hc θ t).ne' (hm t).ne'
  simp only [isMaxOn_iff, e, add_le_add_iff_right]

/-! ### Invariance -/

/-- Hayashi, (7.1.16)–(7.1.17), p. 452: if the reparameterised objective satisfies
`Q̃(τ(θ)) = Q(θ)` on `Θ` (that is, `Q̃(λ) = Q(τ⁻¹(λ))` on `Λ = τ(Θ)`), then `θ̂` maximises `Q`
on `Θ` iff `τ(θ̂)` maximises `Q̃` on `τ(Θ)`: the extremum estimator is invariant. -/
theorem eq_7_1_17 {L : Type*} (Q : T → ℝ) (Qt : L → ℝ) (τ : T → L) (Θ : Set T)
    (hQ : ∀ θ ∈ Θ, Qt (τ θ) = Q θ) {θh : T} (hθh : θh ∈ Θ) :
    IsMaxOn Q Θ θh ↔ IsMaxOn Qt (τ '' Θ) (τ θh) := by
  simp only [isMaxOn_iff, Set.forall_mem_image]
  rw [hQ θh hθh]
  exact forall₂_congr fun θ hθ => by rw [hQ θ hθ]

/-- Hayashi, p. 453: ML (joint or conditional) is invariant to reparameterisation: for a
one-to-one `τ`, the likelihood after reparameterisation is `f(·; τ⁻¹(λ))`, so the ML estimator
of `λ = τ(θ)` is `τ(θ̂)`. -/
theorem ml_invariant {L : Type*} [Nonempty T] (f : E → T → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω)
    (Θ : Set T) (τ : T → L) (hτ : Set.InjOn τ Θ) {θh : T} (hθh : θh ∈ Θ) :
    IsMaxOn (mObjective (fun w θ => Real.log (f w θ)) X n ω) Θ θh ↔
      IsMaxOn (mObjective (fun w lam => Real.log (f w (Function.invFunOn τ Θ lam))) X n ω)
        (τ '' Θ) (τ θh) := by
  refine eq_7_1_17 _ _ τ Θ (fun θ hθ => ?_) hθh
  simp only [mObjective, hτ.leftInvOn_invFunOn hθ]

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Measurable maximisers: Lemma 7.1 (Hayashi §7.1, pp. 446–447)

Hayashi's **Lemma 7.1** (existence of extremum estimators), which the book cites to Gouriéroux
and Monfort (1995, Property 24.1): if the parameter space `Θ` is compact, `Qₙ(θ)` is continuous
in `θ` for every data point and measurable in the data for every `θ ∈ Θ`, then a *measurable*
maximiser exists. It is proved here for a compact nonempty `Θ` in any metric space `T` with its
Borel σ-algebra (Hayashi's `Θ ⊆ ℝ^p` is a special case).

The proof is a Kuratowski–Ryll-Nardzewski-type selection built by hand.

* `marg_measurableSet`: for closed `K`, the event "some maximiser of `Q(ω, ·)` over `Θ` lies in
  `K`" is measurable. With `D` countable dense in `Θ` and `C` countable dense in `Θ ∩ K`, it is
  `⋂_{d ∈ D} {Q(ω, d) ≤ sup_{c ∈ C} Q(ω, c)}`, because a continuous function on the compact set
  `Θ ∩ K` attains its maximum there and its supremum is the supremum over `C`.
* With a dense sequence `(d_j)` in `Θ` and radii `R/2^k`, the index `J_{k+1}(ω)` is the least `j`
  such that some maximiser lies within `R/2^{k+1}` of `d_j` and within `R/2^k` of `d_{J_k(ω)}`
  (`margIdx`). Each `J_k` is measurable (`marg_measurable_idx`, by Mathlib's `measurable_find`),
  `d_{J_k(ω)}` is Cauchy and stays within `R/2^k` of the argmax set (`marg_invariant`), so its
  limit is a maximiser, measurable as a pointwise limit of measurable maps (`lemma_7_1`).
* `lemma_7_1_min`: the minimisation orientation (Hansen's m-estimators).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory Filter Topology Metric

variable {Ω T : Type*} [MeasurableSpace Ω] [MetricSpace T]

/-- The event that some maximiser of `Q(ω, ·)` over a compact `Θ` lies in a closed set `K` is
measurable, when `Q(ω, ·)` is continuous on `Θ` and `Q(·, θ)` is measurable for `θ ∈ Θ`. -/
theorem marg_measurableSet {Q : Ω → T → ℝ} {Θ K : Set T} (hΘ : IsCompact Θ) (hK : IsClosed K)
    (hc : ∀ ω, ContinuousOn (Q ω) Θ) (hm : ∀ θ ∈ Θ, Measurable fun ω => Q ω θ) :
    MeasurableSet {ω | ∃ θ ∈ Θ ∩ K, ∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ} := by
  obtain ⟨D, hDΘ, hDc, hΘD⟩ := hΘ.isSeparable.exists_countable_dense_subset
  by_cases hne : (Θ ∩ K).Nonempty
  swap
  · have : {ω | ∃ θ ∈ Θ ∩ K, ∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun θ hθ _ => hne ⟨θ, hθ⟩
    rw [this]
    exact MeasurableSet.empty
  have hΘK : IsCompact (Θ ∩ K) := hΘ.inter_right hK
  obtain ⟨C, hCΘK, hCc, hΘKC⟩ := hΘK.isSeparable.exists_countable_dense_subset
  have hCΘ : C ⊆ Θ := hCΘK.trans Set.inter_subset_left
  have hCne : C.Nonempty := by
    obtain ⟨θ, hθ⟩ := hne
    exact (mem_closure_iff_nhds.1 (hΘKC hθ) Set.univ Filter.univ_mem).imp fun _ h => h.2
  have : Countable ↥C := hCc.to_subtype
  have : Nonempty ↥C := hCne.to_subtype
  have heq : {ω | ∃ θ ∈ Θ ∩ K, ∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ} =
      ⋂ d ∈ D, {ω | Q ω d ≤ ⨆ c : ↥C, Q ω c} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨θ, hθ, hmax⟩ d hd
      have hbdd : BddAbove (Set.range fun c : ↥C => Q ω c) := by
        refine ⟨Q ω θ, ?_⟩
        rintro _ ⟨c, rfl⟩
        exact hmax c (hCΘ c.2)
      refine (hmax d (hDΘ hd)).trans ?_
      exact Miao.StructuralEstimation.gm_le_of_mem_closure hCΘK
        ((hc ω).mono Set.inter_subset_left) hθ (hΘKC hθ) fun c hc =>
          le_ciSup (f := fun c : ↥C => Q ω c) hbdd ⟨c, hc⟩
    · intro H
      obtain ⟨θs, hθs, hmaxs⟩ := hΘK.exists_isMaxOn hne ((hc ω).mono Set.inter_subset_left)
      have hsup : (⨆ c : ↥C, Q ω c) ≤ Q ω θs :=
        ciSup_le fun c => isMaxOn_iff.1 hmaxs c (hCΘK c.2)
      refine ⟨θs, hθs, fun θ' hθ' => ?_⟩
      exact Miao.StructuralEstimation.gm_le_of_mem_closure hDΘ (hc ω) hθ' (hΘD hθ')
        fun d hd => (H d hd).trans hsup
  rw [heq]
  refine MeasurableSet.biInter hDc fun d hd => measurableSet_le (hm d (hDΘ hd)) ?_
  exact Measurable.iSup fun c => hm c (hCΘ c.2)

/-- The selection condition: some maximiser of `Q(ω, ·)` over `Θ` lies within `R/2^{k+1}` of
`d_j` and within `R/2^k` of `d_i`. -/
def margGood (Q : Ω → T → ℝ) (Θ : Set T) (d : ℕ → T) (R : ℝ) (ω : Ω) (i k j : ℕ) : Prop :=
  ∃ θ ∈ Θ ∩ (closedBall (d j) (R / 2 ^ (k + 1)) ∩ closedBall (d i) (R / 2 ^ k)),
    ∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ

omit [MeasurableSpace Ω] in
/-- The search predicate is satisfiable: an index satisfying `margGood`, or any index if there
is none. -/
theorem marg_exists (Q : Ω → T → ℝ) (Θ : Set T) (d : ℕ → T) (R : ℝ) (ω : Ω) (i k : ℕ) :
    ∃ j, margGood Q Θ d R ω i k j ∨ ¬ ∃ j', margGood Q Θ d R ω i k j' := by
  by_cases h : ∃ j', margGood Q Θ d R ω i k j'
  · exact ⟨h.choose, Or.inl h.choose_spec⟩
  · exact ⟨0, Or.inr h⟩

open Classical in
/-- The next index of the selection: the least `j` with `margGood`. -/
noncomputable def margNext (Q : Ω → T → ℝ) (Θ : Set T) (d : ℕ → T) (R : ℝ) (ω : Ω)
    (i k : ℕ) : ℕ :=
  Nat.find (marg_exists Q Θ d R ω i k)

/-- The indices `J_k(ω)` of the selection: `J_0 = 0`, `J_{k+1} = margNext (J_k)`. -/
noncomputable def margIdx (Q : Ω → T → ℝ) (Θ : Set T) (d : ℕ → T) (R : ℝ) : ℕ → Ω → ℕ
  | 0, _ => 0
  | k + 1, ω => margNext Q Θ d R ω (margIdx Q Θ d R k ω) k

/-- Each selection index `J_k` is a measurable function of the data. -/
theorem marg_measurable_idx {Q : Ω → T → ℝ} {Θ : Set T} (hΘ : IsCompact Θ)
    (hc : ∀ ω, ContinuousOn (Q ω) Θ) (hm : ∀ θ ∈ Θ, Measurable fun ω => Q ω θ) (d : ℕ → T)
    (R : ℝ) (k : ℕ) : Measurable (margIdx Q Θ d R k) := by
  classical
  have hgood : ∀ i k j, MeasurableSet {ω | margGood Q Θ d R ω i k j} := fun i k j =>
    marg_measurableSet hΘ (isClosed_closedBall.inter isClosed_closedBall) hc hm
  have hnext : ∀ i k, Measurable fun ω => margNext Q Θ d R ω i k := by
    intro i k
    have h := measurable_find (p := fun ω j => margGood Q Θ d R ω i k j ∨
      ¬ ∃ j', margGood Q Θ d R ω i k j') (fun ω => marg_exists Q Θ d R ω i k)
      (fun j => by
        convert (hgood i k j).union (MeasurableSet.iUnion fun j' => hgood i k j').compl using 1
        ext ω
        simp)
    convert h using 2 with ω
    unfold margNext
    congr
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    refine measurable_to_countable' fun j => ?_
    have heq : margIdx Q Θ d R (k + 1) ⁻¹' {j} =
        ⋃ i, (margIdx Q Θ d R k ⁻¹' {i}) ∩ {ω | margNext Q Θ d R ω i k = j} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq, margIdx]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨i, hi, h⟩ => hi ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun i =>
      (ih (measurableSet_singleton i)).inter (hnext i k (measurableSet_singleton j))

omit [MeasurableSpace Ω] in
/-- The selection invariant: if `Θ ⊆ closedBall (d 0) R`, `(d_j)` is dense in `Θ` and the argmax
is nonempty, then some maximiser lies within `R/2^k` of `d_{J_k(ω)}`, and
`dist(d_{J_{k+1}}, d_{J_k}) ≤ R/2^{k+1} + R/2^k`. -/
theorem marg_invariant {Q : Ω → T → ℝ} {Θ : Set T} {d : ℕ → T} {R : ℝ} (hR0 : 0 < R)
    (hR : Θ ⊆ closedBall (d 0) R) (hdense : Θ ⊆ closure (Set.range d)) (ω : Ω)
    (hex : ∃ θ ∈ Θ, ∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ) (k : ℕ) :
    (∃ θ ∈ Θ, (∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ) ∧ dist θ (d (margIdx Q Θ d R k ω)) ≤ R / 2 ^ k) ∧
      dist (d (margIdx Q Θ d R (k + 1) ω)) (d (margIdx Q Θ d R k ω)) ≤
        R / 2 ^ (k + 1) + R / 2 ^ k := by
  classical
  have hstep : ∀ k, (∃ θ ∈ Θ, (∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ) ∧
      dist θ (d (margIdx Q Θ d R k ω)) ≤ R / 2 ^ k) →
      margGood Q Θ d R ω (margIdx Q Θ d R k ω) k (margIdx Q Θ d R (k + 1) ω) := by
    intro k ⟨θ, hθ, hmax, hdist⟩
    have hgood : ∃ j, margGood Q Θ d R ω (margIdx Q Θ d R k ω) k j := by
      have hpos : (0 : ℝ) < R / 2 ^ (k + 1) := by positivity
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.1 (hdense hθ) _ hpos
      exact ⟨j, θ, ⟨hθ, mem_closedBall.2 hj.le, hdist⟩, hmax⟩
    have hspec := Nat.find_spec (marg_exists Q Θ d R ω (margIdx Q Θ d R k ω) k)
    have hgood' : margGood Q Θ d R ω (margIdx Q Θ d R k ω) k (margIdx Q Θ d R (k + 1) ω) := by
      rcases hspec with h | h
      · exact h
      · exact absurd hgood h
    exact hgood'
  have hinv : ∀ k, ∃ θ ∈ Θ, (∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ) ∧
      dist θ (d (margIdx Q Θ d R k ω)) ≤ R / 2 ^ k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨θ, hθ, hmax⟩ := hex
      exact ⟨θ, hθ, hmax, by simpa [margIdx] using hR hθ⟩
    | succ k ih =>
      obtain ⟨θ, ⟨hθ, h1, -⟩, hmax⟩ := hstep k ih
      exact ⟨θ, hθ, hmax, mem_closedBall.1 h1⟩
  refine ⟨hinv k, ?_⟩
  obtain ⟨θ, ⟨-, h1, h2⟩, -⟩ := hstep k (hinv k)
  calc dist (d (margIdx Q Θ d R (k + 1) ω)) (d (margIdx Q Θ d R k ω))
      ≤ dist (d (margIdx Q Θ d R (k + 1) ω)) θ + dist θ (d (margIdx Q Θ d R k ω)) :=
        dist_triangle _ _ _
    _ ≤ R / 2 ^ (k + 1) + R / 2 ^ k := by
        rw [dist_comm]
        exact add_le_add (mem_closedBall.1 h1) (mem_closedBall.1 h2)

/-- **Lemma 7.1** (existence of extremum estimators; Hayashi, p. 446). Suppose that (i) the
parameter space `Θ` is compact (and nonempty), (ii) `Q(ω, θ)` is continuous in `θ` on `Θ` for any
data `ω`, and (iii) `Q(ω, θ)` is a measurable function of the data for every `θ ∈ Θ`. Then there
is a measurable function `θ̂` of the data with `θ̂(ω) ∈ Θ` maximising `Q(ω, ·)` over `Θ`. Here `Θ`
is a compact subset of any metric space with its Borel σ-algebra (Hayashi: `Θ ⊆ ℝ^p`); the book
cites Gouriéroux and Monfort (1995, Property 24.1). -/
theorem lemma_7_1 [MeasurableSpace T] [BorelSpace T] {Q : Ω → T → ℝ} {Θ : Set T}
    (hΘ : IsCompact Θ) (hne : Θ.Nonempty) (hc : ∀ ω, ContinuousOn (Q ω) Θ)
    (hm : ∀ θ ∈ Θ, Measurable fun ω => Q ω θ) :
    ∃ θh : Ω → T, Measurable θh ∧ ∀ ω, θh ω ∈ Θ ∧ IsMaxOn (Q ω) Θ (θh ω) := by
  obtain ⟨D, hDΘ, hDc, hΘD⟩ := hΘ.isSeparable.exists_countable_dense_subset
  have hDne : D.Nonempty := by
    obtain ⟨θ, hθ⟩ := hne
    exact (mem_closure_iff_nhds.1 (hΘD hθ) Set.univ Filter.univ_mem).imp fun _ h => h.2
  obtain ⟨d, rfl⟩ := hDc.exists_eq_range hDne
  obtain ⟨r, hr⟩ := hΘ.isBounded.subset_closedBall (d 0)
  set R := max r 1 with hRdef
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR : Θ ⊆ closedBall (d 0) R := hr.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hex : ∀ ω, ∃ θ ∈ Θ, ∀ θ' ∈ Θ, Q ω θ' ≤ Q ω θ := fun ω => by
    obtain ⟨θ, hθ, hmax⟩ := hΘ.exists_isMaxOn hne (hc ω)
    exact ⟨θ, hθ, fun θ' hθ' => isMaxOn_iff.1 hmax θ' hθ'⟩
  set f : ℕ → Ω → T := fun k ω => d (margIdx Q Θ d R k ω) with hf
  have hfΘ : ∀ k ω, f k ω ∈ Θ := fun k ω => hDΘ ⟨_, rfl⟩
  have hcauchy : ∀ ω, CauchySeq fun k => f k ω := by
    intro ω
    refine cauchySeq_of_le_geometric_two (C := 4 * R) fun k => ?_
    have h := (marg_invariant hR0 hR hΘD ω (hex ω) k).2
    have e1 : R / 2 ^ (k + 1) = R / 2 ^ k / 2 := by rw [pow_succ, div_div]
    have e2 : 4 * R / 2 / 2 ^ k = 2 * (R / 2 ^ k) := by ring
    have hp : 0 ≤ R / 2 ^ k := by positivity
    rw [e1] at h
    rw [e2, dist_comm]
    simp only [hf]
    linarith
  have hlim : ∀ ω, ∃ a ∈ Θ, Tendsto (fun k => f k ω) atTop (𝓝 a) := fun ω =>
    cauchySeq_tendsto_of_isComplete hΘ.isComplete (fun k => hfΘ k ω) (hcauchy ω)
  choose θh hθhΘ hθh using hlim
  refine ⟨θh, ?_, fun ω => ⟨hθhΘ ω, ?_⟩⟩
  · exact measurable_of_tendsto_metrizable
      (fun k => measurable_from_nat.comp (marg_measurable_idx hΘ hc hm d R k))
      (tendsto_pi_nhds.2 hθh)
  · rw [isMaxOn_iff]
    intro θ' hθ'
    have hS : IsClosed (Θ ∩ Q ω ⁻¹' Set.Ici (Q ω θ')) :=
      (hc ω).preimage_isClosed_of_isClosed hΘ.isClosed isClosed_Ici
    have hmem : θh ω ∈ closure (Θ ∩ Q ω ⁻¹' Set.Ici (Q ω θ')) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have h1 : Tendsto (fun k : ℕ => R * (1 / 2) ^ k) atTop (𝓝 (R * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul R
      rw [mul_zero] at h1
      obtain ⟨k, hk1, hk2⟩ := ((h1.eventually (gt_mem_nhds (half_pos hε))).and
        (Metric.tendsto_nhds.1 (hθh ω) _ (half_pos hε))).exists
      obtain ⟨θ, hθ, hmax, hdist⟩ := (marg_invariant hR0 hR hΘD ω (hex ω) k).1
      refine ⟨θ, ⟨hθ, hmax θ' hθ'⟩, ?_⟩
      have e : R * (1 / 2) ^ k = R / 2 ^ k := by rw [one_div_pow, mul_one_div]
      rw [e] at hk1
      calc dist (θh ω) θ ≤ dist (θh ω) (f k ω) + dist (f k ω) θ := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          refine add_lt_add_of_lt_of_le (by rwa [dist_comm] at hk2) ?_
          rw [dist_comm]
          exact hdist.trans hk1.le
        _ = ε := add_halves ε
    exact (hS.closure_eq ▸ hmem).2

/-- Hayashi, Lemma 7.1 (p. 446), minimisation orientation (Hansen's m-estimators, §22.1): under
the same conditions a measurable minimiser exists. -/
theorem lemma_7_1_min [MeasurableSpace T] [BorelSpace T] {S : Ω → T → ℝ} {Θ : Set T}
    (hΘ : IsCompact Θ) (hne : Θ.Nonempty) (hc : ∀ ω, ContinuousOn (S ω) Θ)
    (hm : ∀ θ ∈ Θ, Measurable fun ω => S ω θ) :
    ∃ θh : Ω → T, Measurable θh ∧ ∀ ω, θh ω ∈ Θ ∧ IsMinOn (S ω) Θ (θh ω) := by
  obtain ⟨θh, hmeas, h⟩ := lemma_7_1 (Q := fun ω θ => -S ω θ) hΘ hne (fun ω => (hc ω).neg)
    fun θ hθ => (hm θ hθ).neg
  exact ⟨θh, hmeas, fun ω => ⟨(h ω).1, (ext_isMinOn_iff_neg _ _ _).2 (h ω).2⟩⟩

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency under uniform convergence (Hayashi §7.2, pp. 456–457; Hansen §22.4, pp. 762–764)

The first consistency theorem for extremum estimators.

* `UnifTendstoInProb P Q Q₀ Θ` (Hayashi (7.2.1)–(7.2.2), Hansen **Definition 22.1**):
  `sup_{θ∈Θ} d(Qₙ(θ), Q₀(θ)) →p 0`, stated as `P{∃ θ ∈ Θ, ε ≤ d(Qₙ(θ), Q₀(θ))} → 0` for every
  `ε > 0` with Mathlib's outer measure, so no measurability of the supremum is needed. When the
  suprema are finite it is convergence in probability of the supremum (`unif_iff_sup`); for
  vector functions it is uniform convergence of each element (`unif_vec_iff`, Hayashi p. 457).
* Well-separated extrema (Hansen Theorem 22.1, condition 2): `IsWellSeparatedMax`,
  `IsWellSeparatedMin`; on a compact `Θ` a unique extremum of a continuous function is well
  separated (`wellSeparatedMax_of_compact`).
* `unif_continuousOn_limit`: a uniform-in-probability limit of continuous random functions is
  continuous (so Hayashi's Proposition 7.1 needs no continuity of `Q₀`).
* `theorem_22_1_step1` (Hansen's proof, p. 768): `S(θ̂) →p S(θ₀)`, from
  `0 ≤ S(θ̂) − S(θ₀) ≤ 2 sup_Θ |Sₙ − S|`; `theorem_22_1` (**Theorem 22.1**, p. 764): `θ̂ →p θ₀`
  under uniform convergence and a well-separated minimum; `theorem_22_1_max` for maximisers.
* `prop_7_1` (**Proposition 7.1**, Hayashi p. 457): with `Θ` compact, `Qₙ(θ)` continuous in `θ`
  and measurable in the data, `Q₀` uniquely maximised at `θ₀` and `Qₙ → Q₀` uniformly in
  probability, a measurable extremum estimator exists (Lemma 7.1) and every extremum estimator is
  consistent. The book cites Amemiya (1985, Theorem 4.1.1); `prop_7_1_min` is Hansen's
  orientation.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {Ω T F : Type*} [MeasurableSpace Ω] [MetricSpace T] [PseudoMetricSpace F]

/-! ### Uniform convergence in probability -/

/-- Hayashi, (7.2.1)–(7.2.2), p. 457, and Hansen, **Definition 22.1** (p. 763): `Qₙ(·)`
converges *uniformly in probability* to the nonrandom `Q₀(·)` over `Θ`:
`sup_{θ∈Θ} d(Qₙ(θ), Q₀(θ)) →p 0`, in the form
`P{∃ θ ∈ Θ, ε ≤ d(Qₙ(θ), Q₀(θ))} → 0` for every `ε > 0` (outer measure). -/
def UnifTendstoInProb (P : Measure Ω) (Q : ℕ → Ω → T → F) (Q₀ : T → F) (Θ : Set T) : Prop :=
  ∀ ε > 0, Tendsto (fun n => P {ω | ∃ θ ∈ Θ, ε ≤ dist (Q n ω θ) (Q₀ θ)}) atTop (𝓝 0)

omit [MetricSpace T] in
/-- Uniform convergence of almost every path gives uniform convergence in probability, when
the bad events are contained in measurable ones `M n ε` with the same property. -/
theorem unif_of_subset_measurable {P : Measure Ω} [IsFiniteMeasure P]
    {Q : ℕ → Ω → T → F} {Q₀ : T → F} {Θ : Set T} {M : ℝ → ℕ → Set Ω}
    (hM : ∀ ε n, MeasurableSet (M ε n))
    (hsub : ∀ ε > 0, ∀ n, {ω | ∃ θ ∈ Θ, ε ≤ dist (Q n ω θ) (Q₀ θ)} ⊆ M ε n)
    (hae : ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ M ε n) : UnifTendstoInProb P Q Q₀ Θ := by
  intro ε hε
  have h := Miao.StructuralEstimation.gm_tendsto_measure_of_ae_eventually (hM ε) (hae ε hε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => measure_mono (hsub ε hε n)

omit [MetricSpace T] in
/-- Hayashi, (7.2.1), p. 457: when every `θ ↦ |Qₙ(θ) − Q₀(θ)|` is bounded on the nonempty `Θ`,
uniform convergence in probability is convergence in probability of
`sup_{θ∈Θ} |Qₙ(θ) − Q₀(θ)|` to `0`. -/
theorem unif_iff_sup {P : Measure Ω} {Q : ℕ → Ω → T → ℝ} {Q₀ : T → ℝ} {Θ : Set T}
    (hne : Θ.Nonempty) (hbdd : ∀ n ω, BddAbove ((fun θ => |Q n ω θ - Q₀ θ|) '' Θ)) :
    UnifTendstoInProb P Q Q₀ Θ ↔
      TendstoInMeasure P (fun n ω => sSup ((fun θ => |Q n ω θ - Q₀ θ|) '' Θ)) atTop
        (fun _ => 0) := by
  have hsub1 : ∀ ε n, {ω | ∃ θ ∈ Θ, ε ≤ dist (Q n ω θ) (Q₀ θ)} ⊆
      {ω | ε ≤ dist (sSup ((fun θ => |Q n ω θ - Q₀ θ|) '' Θ)) 0} := by
    rintro ε n ω ⟨θ, hθ, h⟩
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at h ⊢
    refine h.trans ((le_csSup (hbdd n ω) ⟨θ, hθ, rfl⟩).trans (le_abs_self _))
  have hsub2 : ∀ ε > 0, ∀ n, {ω | ε ≤ dist (sSup ((fun θ => |Q n ω θ - Q₀ θ|) '' Θ)) 0} ⊆
      {ω | ∃ θ ∈ Θ, ε / 2 ≤ dist (Q n ω θ) (Q₀ θ)} := by
    intro ε hε n ω h
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at h ⊢
    have hnn : 0 ≤ sSup ((fun θ => |Q n ω θ - Q₀ θ|) '' Θ) := by
      obtain ⟨θ, hθ⟩ := hne
      exact (abs_nonneg _).trans (le_csSup (hbdd n ω) ⟨θ, hθ, rfl⟩)
    rw [abs_of_nonneg hnn] at h
    obtain ⟨_, ⟨θ, hθ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne.image _)
      (show ε / 2 < sSup ((fun θ => |Q n ω θ - Q₀ θ|) '' Θ) by linarith)
    exact ⟨θ, hθ, hlt.le⟩
  rw [tendstoInMeasure_iff_dist]
  constructor
  · intro h ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (half_pos hε))
      (fun _ => zero_le) fun n => measure_mono (hsub2 ε hε n)
  · intro h ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => zero_le) fun n => measure_mono (hsub1 ε n)

omit [MetricSpace T] in
/-- Hayashi, p. 457: a sequence of vector random functions converges uniformly in probability
iff each element does (with the sup norm on `ℝ^q`; Hayashi uses the Euclidean norm, which is
equivalent). -/
theorem unif_vec_iff {P : Measure Ω} {q : ℕ} {h : ℕ → Ω → T → Fin q → ℝ}
    {h₀ : T → Fin q → ℝ} {Θ : Set T} :
    UnifTendstoInProb P h h₀ Θ ↔
      ∀ i, UnifTendstoInProb P (fun n ω θ => h n ω θ i) (fun θ => h₀ θ i) Θ := by
  constructor
  · intro H i ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H ε hε)
      (fun _ => zero_le) fun n => measure_mono fun ω ⟨θ, hθ, hle⟩ =>
        ⟨θ, hθ, hle.trans (dist_le_pi_dist _ _ i)⟩
  · intro H ε hε
    have hsum := tendsto_finsetSum Finset.univ fun i _ => H i ε hε
    simp only [Finset.sum_const_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le P _)
    obtain ⟨θ, hθ, hle⟩ := hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hcon
    exact absurd hle (not_le.2 ((dist_pi_lt_iff hε).2 fun i => hcon i θ hθ))

/-- A uniform-in-probability limit of random functions that are continuous on `Θ` for every
data point is continuous on `Θ` (some data point is uniformly close, for every tolerance). -/
theorem unif_continuousOn_limit {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : ℕ → Ω → T → F} {Q₀ : T → F} {Θ : Set T} (hunif : UnifTendstoInProb P Q Q₀ Θ)
    (hc : ∀ n ω, ContinuousOn (Q n ω) Θ) : ContinuousOn Q₀ Θ := by
  have hex : ∀ m : ℕ, ∃ n ω, ∀ θ ∈ Θ, dist (Q n ω θ) (Q₀ θ) < 1 / ((m : ℝ) + 1) := by
    intro m
    have h := hunif (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))).exists
    have hne : {ω | ∃ θ ∈ Θ, 1 / ((m : ℝ) + 1) ≤ dist (Q n ω θ) (Q₀ θ)} ≠ Set.univ := by
      intro he
      rw [he, measure_univ] at hn
      exact lt_irrefl _ hn
    obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
    exact ⟨n, ω, hω⟩
  choose n ω hω using hex
  have hU : TendstoUniformlyOn (fun m => Q (n m) (ω m)) Q₀ atTop Θ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop M] with m hm θ hθ
    rw [dist_comm]
    refine (hω m θ hθ).trans (lt_of_le_of_lt ?_ hM)
    have : (M : ℝ) ≤ m := by exact_mod_cast hm
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hU.continuousOn (Eventually.of_forall fun m => hc (n m) (ω m)).frequently

/-! ### Well-separated extrema -/

/-- Hansen, Theorem 22.1, condition 2 (p. 764), maximisation orientation: `θ₀ ∈ Θ` is a
*well-separated* maximiser of `Q₀`: for every `ε > 0` there is `η > 0` with
`Q₀(θ) + η ≤ Q₀(θ₀)` whenever `θ ∈ Θ` and `‖θ − θ₀‖ ≥ ε` (that is,
`sup_{‖θ−θ₀‖≥ε} Q₀(θ) < Q₀(θ₀)`). -/
def IsWellSeparatedMax (Q₀ : T → ℝ) (Θ : Set T) (θ₀ : T) : Prop :=
  θ₀ ∈ Θ ∧ ∀ ε > 0, ∃ η > 0, ∀ θ ∈ Θ, ε ≤ dist θ θ₀ → Q₀ θ + η ≤ Q₀ θ₀

/-- Hansen, Theorem 22.1, condition 2 (p. 764): `θ₀` uniquely minimises `S` in the sense that
`inf_{θ:‖θ−θ₀‖≥ε} S(θ) > S(θ₀)` for all `ε > 0`, stated with an explicit gap `η > 0` (so that
the empty or unbounded cases carry no junk value of `sInf`). -/
def IsWellSeparatedMin (S : T → ℝ) (Θ : Set T) (θ₀ : T) : Prop :=
  θ₀ ∈ Θ ∧ ∀ ε > 0, ∃ η > 0, ∀ θ ∈ Θ, ε ≤ dist θ θ₀ → S θ₀ + η ≤ S θ

omit [MetricSpace T] in
/-- A well-separated minimum of `S` is a well-separated maximum of `−S`. -/
theorem wellSeparatedMin_iff [MetricSpace T] (S : T → ℝ) (Θ : Set T) (θ₀ : T) :
    IsWellSeparatedMin S Θ θ₀ ↔ IsWellSeparatedMax (fun θ => -S θ) Θ θ₀ := by
  unfold IsWellSeparatedMin IsWellSeparatedMax
  refine and_congr_right fun _ => forall₂_congr fun ε _ => exists_congr fun η =>
    and_congr_right fun _ => forall₂_congr fun θ _ => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

/-- Hansen, p. 764 (and Theorem 22.3): on a compact `Θ`, a continuous `Q₀` with a unique
maximiser `θ₀ ∈ Θ` has a well-separated maximum. -/
theorem wellSeparatedMax_of_compact {Q₀ : T → ℝ} {Θ : Set T} (hΘ : IsCompact Θ)
    (hc : ContinuousOn Q₀ Θ) {θ₀ : T} (hθ₀ : θ₀ ∈ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀) : IsWellSeparatedMax Q₀ Θ θ₀ := by
  refine ⟨hθ₀, fun ε hε => ?_⟩
  set K := Θ ∩ {θ | ε ≤ dist θ θ₀} with hKdef
  have hK : IsCompact K :=
    hΘ.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun θ hθ hd => ?_⟩
    have hmem : θ ∈ K := ⟨hθ, hd⟩
    rw [hKe] at hmem
    exact absurd hmem (Set.notMem_empty θ)
  · obtain ⟨θm, hθm, hmax⟩ := hK.exists_isMaxOn hKne (hc.mono Set.inter_subset_left)
    have hne : θm ≠ θ₀ := by
      intro he
      have hd : ε ≤ dist θm θ₀ := hθm.2
      rw [he, dist_self] at hd
      linarith
    refine ⟨Q₀ θ₀ - Q₀ θm, sub_pos.2 (huniq θm hθm.1 hne), fun θ hθ hd => ?_⟩
    have := isMaxOn_iff.1 hmax θ ⟨hθ, hd⟩
    linarith

/-- Hansen, p. 764: on a compact `Θ`, a continuous `S` with a unique minimiser `θ₀ ∈ Θ` has a
well-separated minimum. -/
theorem wellSeparatedMin_of_compact {S : T → ℝ} {Θ : Set T} (hΘ : IsCompact Θ)
    (hc : ContinuousOn S Θ) {θ₀ : T} (hθ₀ : θ₀ ∈ Θ)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → S θ₀ < S θ) : IsWellSeparatedMin S Θ θ₀ :=
  (wellSeparatedMin_iff S Θ θ₀).2 (wellSeparatedMax_of_compact hΘ hc.neg hθ₀
    fun θ hθ hne => neg_lt_neg (huniq θ hθ hne))

/-! ### Hansen's Theorem 22.1 -/

omit [MetricSpace T] in
/-- Hansen, proof of Theorem 22.1, first step (p. 768): if `θ̂` minimises `Sₙ` over `Θ`, `θ₀ ∈ Θ`
minimises `S` and `Sₙ → S` uniformly in probability, then `S(θ̂) →p S(θ₀)`, because
`0 ≤ S(θ̂) − S(θ₀) ≤ 2 sup_{θ∈Θ} |Sₙ(θ) − S(θ)|`. -/
theorem theorem_22_1_step1 {P : Measure Ω} {S : ℕ → Ω → T → ℝ} {S₀ : T → ℝ} {Θ : Set T}
    {θ₀ : T} (hθ₀ : θ₀ ∈ Θ) (hmin₀ : IsMinOn S₀ Θ θ₀) (hunif : UnifTendstoInProb P S S₀ Θ)
    {θh : ℕ → Ω → T} (hθh : IsMEstimatorMin S Θ θh) :
    TendstoInMeasure P (fun n ω => S₀ (θh n ω)) atTop (fun _ => S₀ θ₀) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hunif (ε / 2) (half_pos hε)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  obtain ⟨hmem, hmin⟩ := hθh n ω
  have h1 : S₀ θ₀ ≤ S₀ (θh n ω) := isMinOn_iff.1 hmin₀ _ hmem
  have h2 : S n ω (θh n ω) ≤ S n ω θ₀ := isMinOn_iff.1 hmin θ₀ hθ₀
  rw [abs_of_nonneg (sub_nonneg.2 h1)] at hω
  by_contra hcon
  push Not at hcon
  have a1 := (abs_lt.1 (hcon _ hmem)).1
  have a2 := (abs_lt.1 (hcon _ hθ₀)).2
  linarith

/-- **Theorem 22.1** (Hansen, p. 764). If (1) `Sₙ(θ)` converges in probability to `S(θ)`
uniformly over `θ ∈ Θ`, and (2) `θ₀` uniquely minimises `S(θ)` in the well-separated sense, then
every m-estimator `θ̂ ∈ argmin_Θ Sₙ` satisfies `θ̂ →p θ₀`. The proof is Hansen's (p. 768): by
`theorem_22_1_step1`, `S(θ̂) →p S(θ₀)`, and `‖θ̂ − θ₀‖ ≥ ε` forces `S(θ̂) − S(θ₀) ≥ η`. No
measurability of `θ̂` is needed (outer measure). -/
theorem theorem_22_1 {P : Measure Ω} {S : ℕ → Ω → T → ℝ} {S₀ : T → ℝ} {Θ : Set T} {θ₀ : T}
    (hunif : UnifTendstoInProb P S S₀ Θ) (hsep : IsWellSeparatedMin S₀ Θ θ₀)
    {θh : ℕ → Ω → T} (hθh : IsMEstimatorMin S Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  obtain ⟨hθ₀, hgap⟩ := hsep
  have hmin₀ : IsMinOn S₀ Θ θ₀ := by
    rw [isMinOn_iff]
    intro θ hθ
    by_cases hd : θ = θ₀
    · rw [hd]
    · obtain ⟨η, hη, h⟩ := hgap (dist θ θ₀) (dist_pos.2 hd)
      linarith [h θ hθ le_rfl]
  have h1 := tendstoInMeasure_iff_dist.1 (theorem_22_1_step1 hθ₀ hmin₀ hunif hθh)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨η, hη, hgapε⟩ := hgap ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 η hη)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  have := hgapε _ (hθh n ω).1 hω
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Hansen, Theorem 22.1 (p. 764), maximisation orientation (Hayashi's extremum estimators):
uniform convergence in probability and a well-separated maximum give `θ̂ →p θ₀`. -/
theorem theorem_22_1_max {P : Measure Ω} {Q : ℕ → Ω → T → ℝ} {Q₀ : T → ℝ} {Θ : Set T}
    {θ₀ : T} (hunif : UnifTendstoInProb P Q Q₀ Θ) (hsep : IsWellSeparatedMax Q₀ Θ θ₀)
    {θh : ℕ → Ω → T} (hθh : IsExtremumEstimator Q Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  refine theorem_22_1 (S := fun n ω θ => -Q n ω θ) (S₀ := fun θ => -Q₀ θ) (Θ := Θ) (θ₀ := θ₀)
    ?_ ?_ ?_
  · intro ε hε
    simpa only [dist_neg_neg] using hunif ε hε
  · rw [wellSeparatedMin_iff]
    simpa only [neg_neg] using hsep
  · rw [isMEstimatorMin_iff]
    simpa only [neg_neg] using hθh

/-- Consistency is a property of the tail: an estimator that is an extremum estimator for all
large `n` is consistent under the conditions of Theorem 22.1. -/
theorem cons_eventually {P : Measure Ω} {Q : ℕ → Ω → T → ℝ} {Q₀ : T → ℝ} {Θ : Set T}
    {θ₀ : T} (hunif : UnifTendstoInProb P Q Q₀ Θ) (hsep : IsWellSeparatedMax Q₀ Θ θ₀)
    {θh : ℕ → Ω → T} {N : ℕ}
    (hθh : ∀ n ≥ N, ∀ ω, θh n ω ∈ Θ ∧ IsMaxOn (Q n ω) Θ (θh n ω)) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  classical
  set θ' : ℕ → Ω → T := fun n ω => if N ≤ n then θh n ω else θ₀ with hθ'
  have hθ'est : IsExtremumEstimator (fun n ω θ => if N ≤ n then Q n ω θ else 0) Θ θ' := by
    intro n ω
    by_cases hn : N ≤ n
    · simp only [hθ', hn, ↓reduceIte]
      exact hθh n hn ω
    · simp only [hθ', hn, ↓reduceIte]
      exact ⟨hsep.1, isMaxOn_const⟩
  have hunif' : UnifTendstoInProb P (fun n ω θ => if N ≤ n then Q n ω θ else 0) Q₀ Θ := by
    intro ε hε
    refine (tendsto_congr' ?_).1 (hunif ε hε)
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [hn, ↓reduceIte]
  have h := tendstoInMeasure_iff_dist.1 (theorem_22_1_max hunif' hsep hθ'est)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine (tendsto_congr' ?_).1 (h ε hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [hθ', hn, ↓reduceIte]

/-! ### Hayashi's Proposition 7.1 -/

/-- **Proposition 7.1** (consistency with compact parameter space; Hayashi, p. 457). Suppose that
(i) `Θ` is compact, (ii) `Qₙ(θ)` is continuous in `θ` for any data, and (iii) `Qₙ(θ)` is a
measurable function of the data for all `θ ∈ Θ`. If there is a function `Q₀` such that
(a) (identification) `Q₀` is uniquely maximised on `Θ` at `θ₀ ∈ Θ`, and (b) (uniform
convergence) `Qₙ(·)` converges uniformly in probability to `Q₀(·)`, then a measurable extremum
estimator exists (Lemma 7.1) and every extremum estimator satisfies `θ̂ →p θ₀`. The continuity of
`Q₀` is not assumed: it follows from (ii) and (b) (`unif_continuousOn_limit`). -/
theorem prop_7_1 [MeasurableSpace T] [BorelSpace T] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : ℕ → Ω → T → ℝ} {Q₀ : T → ℝ} {Θ : Set T} {θ₀ : T} (hΘ : IsCompact Θ)
    (hc : ∀ n ω, ContinuousOn (Q n ω) Θ) (hm : ∀ n, ∀ θ ∈ Θ, Measurable fun ω => Q n ω θ)
    (hθ₀ : θ₀ ∈ Θ) (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hunif : UnifTendstoInProb P Q Q₀ Θ) :
    (∃ θh : ℕ → Ω → T, (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator Q Θ θh) ∧
      ∀ θh : ℕ → Ω → T, IsExtremumEstimator Q Θ θh →
        TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  refine ⟨?_, fun θh hθh => theorem_22_1_max hunif ?_ hθh⟩
  · have h := fun n => lemma_7_1 hΘ ⟨θ₀, hθ₀⟩ (hc n) (hm n)
    choose θh hmeas hmax using h
    exact ⟨θh, hmeas, hmax⟩
  · exact wellSeparatedMax_of_compact hΘ (unif_continuousOn_limit hunif hc) hθ₀ hid

/-- Hayashi, Proposition 7.1 (p. 457), minimisation orientation (Hansen's m-estimators): with
`Θ` compact, `Sₙ` continuous in `θ` and measurable in the data, `S₀` uniquely minimised at `θ₀`
and `Sₙ → S₀` uniformly in probability, a measurable minimiser exists and every minimiser is
consistent. -/
theorem prop_7_1_min [MeasurableSpace T] [BorelSpace T] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → T → ℝ} {S₀ : T → ℝ} {Θ : Set T} {θ₀ : T} (hΘ : IsCompact Θ)
    (hc : ∀ n ω, ContinuousOn (S n ω) Θ) (hm : ∀ n, ∀ θ ∈ Θ, Measurable fun ω => S n ω θ)
    (hθ₀ : θ₀ ∈ Θ) (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → S₀ θ₀ < S₀ θ)
    (hunif : UnifTendstoInProb P S S₀ Θ) :
    (∃ θh : ℕ → Ω → T, (∀ n, Measurable (θh n)) ∧ IsMEstimatorMin S Θ θh) ∧
      ∀ θh : ℕ → Ω → T, IsMEstimatorMin S Θ θh →
        TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  have hunif' : UnifTendstoInProb P (fun n ω θ => -S n ω θ) (fun θ => -S₀ θ) Θ := by
    intro ε hε
    simpa only [dist_neg_neg] using hunif ε hε
  obtain ⟨h1, h2⟩ := prop_7_1 (Q := fun n ω θ => -S n ω θ) (Q₀ := fun θ => -S₀ θ) hΘ
    (fun n ω => (hc n ω).neg) (fun n θ hθ => (hm n θ hθ).neg) hθ₀
    (fun θ hθ hne => neg_lt_neg (hid θ hθ hne)) hunif'
  refine ⟨?_, fun θh hθh => h2 θh ((isMEstimatorMin_iff S Θ θh).1 hθh)⟩
  obtain ⟨θh, hmeas, hest⟩ := h1
  exact ⟨θh, hmeas, (isMEstimatorMin_iff S Θ θh).2 hest⟩

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The convexity lemma (Hayashi §7.2, p. 458; Hansen §24.7 via Pollard 1991)

**Convexity lemma.** On an open convex set `A ⊆ ℝ^p`, if the random functions `Qₙ(ω, ·)` are
concave for every data point and `Qₙ(θ) →p Q₀(θ)` for every `θ ∈ A`, then `Q₀` is concave on `A`
(`cvx_limit_concaveOn`), hence continuous there, and `Qₙ → Q₀` uniformly in probability on every
compact `K ⊆ A` (`convexity_lemma`). This is the step behind Hayashi's Proposition 7.2 ("under
which pointwise convergence implies uniform convergence", p. 458, citing Newey and McFadden,
1994, pp. 2133–2134, and Rockafellar's Theorem 10.8) and Hansen's quantile-regression and
binary-choice consistency (`convexity_lemma_convex`, for convex criteria).

The proof is a finite-grid argument, with no subsequences.

* `cvx_exists_vertex_le`: a concave `f` on a convex set containing the cube
  `{y : ‖y − m‖_∞ ≤ r}` is bounded below on the cube by its value at one of the `2^p` vertices
  `cvxVertex m r s` (move one coordinate at a time to a face; concavity on the segment).
* `cvx_reflect_le`: `f(x) ≤ 2f(m) − f(2m − x)` (concavity at the midpoint `m`).
* On a compact `K ⊆ A`, cover `K` by finitely many cubes of side `2r` inside `A`. If
  `|Qₙ − Q₀| < η` at the finitely many centres and vertices (probability `→ 1`) and `Q₀` varies
  by less than `η` over distances `≤ 2r` (uniform continuity), then
  `Q₀(x) − 2η < Qₙ(x) < Q₀(x) + 5η` on all of `K`.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {Ω T : Type*} [MeasurableSpace Ω] [MetricSpace T]

/-! ### Finitely many points -/

omit [MetricSpace T] in
/-- Pointwise convergence in probability at finitely many points is uniform over them. -/
theorem cvx_unif_of_finite {P : Measure Ω} {Q : ℕ → Ω → T → ℝ} {Q₀ : T → ℝ} {S : Set T}
    (hS : S.Finite)
    (hpt : ∀ θ ∈ S, TendstoInMeasure P (fun n ω => Q n ω θ) atTop (fun _ => Q₀ θ)) :
    UnifTendstoInProb P Q Q₀ S := by
  intro ε hε
  have hsum : Tendsto (fun n => ∑ θ ∈ hS.toFinset, P {ω | ε ≤ dist (Q n ω θ) (Q₀ θ)}) atTop
      (𝓝 0) := by
    have := tendsto_finsetSum hS.toFinset fun θ hθ =>
      tendstoInMeasure_iff_dist.1 (hpt θ (hS.mem_toFinset.1 hθ)) ε hε
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_biUnion_finset_le _ _)
  obtain ⟨θ, hθ, h⟩ := hω
  exact Set.mem_biUnion (hS.mem_toFinset.2 hθ) h

omit [MetricSpace T] in
/-- If `Qₙ → Q₀` uniformly in probability on `S` (under a probability measure), then for every
`ε > 0` some data point `ω` has `|Qₙ(ω, θ) − Q₀(θ)| < ε` on all of `S`, for some `n`. -/
theorem cvx_exists_good {P : Measure Ω} [IsProbabilityMeasure P] {Q : ℕ → Ω → T → ℝ}
    {Q₀ : T → ℝ} {S : Set T} (h : UnifTendstoInProb P Q Q₀ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ω, ∀ θ ∈ S, |Q n ω θ - Q₀ θ| < ε := by
  obtain ⟨n, hn⟩ := ((h ε hε).eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))).exists
  have hne : {ω | ∃ θ ∈ S, ε ≤ dist (Q n ω θ) (Q₀ θ)} ≠ Set.univ := by
    intro he
    rw [he, measure_univ] at hn
    exact lt_irrefl _ hn
  obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le, Real.dist_eq] at hω
  exact ⟨n, ω, hω⟩

/-- Hayashi, p. 458: the pointwise probability limit of concave random functions is concave. -/
theorem cvx_limit_concaveOn {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {A : Set (Fin p → ℝ)} (hAc : Convex ℝ A) {Q : ℕ → Ω → (Fin p → ℝ) → ℝ}
    (hQ : ∀ n ω, ConcaveOn ℝ A (Q n ω)) {Q₀ : (Fin p → ℝ) → ℝ}
    (hpt : ∀ θ ∈ A, TendstoInMeasure P (fun n ω => Q n ω θ) atTop (fun _ => Q₀ θ)) :
    ConcaveOn ℝ A Q₀ := by
  refine ⟨hAc, fun x hx y hy a b ha hb hab => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  set δ := a • Q₀ x + b • Q₀ y - Q₀ (a • x + b • y) with hδ
  have hδpos : 0 < δ := by linarith
  have hz : a • x + b • y ∈ A := hAc hx hy ha hb hab
  have hfin : ({x, y, a • x + b • y} : Set (Fin p → ℝ)).Finite := by
    simp only [Set.finite_insert, Set.finite_singleton]
  obtain ⟨n, ω, hω⟩ := cvx_exists_good (cvx_unif_of_finite hfin fun θ hθ => by
    rcases hθ with rfl | rfl | rfl
    exacts [hpt _ hx, hpt _ hy, hpt _ hz]) (show 0 < δ / 3 by positivity)
  have h1 := abs_lt.1 (hω x (by simp))
  have h2 := abs_lt.1 (hω y (by simp))
  have h3 := abs_lt.1 (hω (a • x + b • y) (by simp))
  have hc := (hQ n ω).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hc hδ
  nlinarith [mul_le_mul_of_nonneg_left h1.1.le ha, mul_le_mul_of_nonneg_left h2.1.le hb]

/-! ### Concave functions on cubes -/

/-- The vertex `(m_i ± r)_i` of the cube `{y : ‖y − m‖_∞ ≤ r}` selected by `s`. -/
def cvxVertex {p : ℕ} (m : Fin p → ℝ) (r : ℝ) (s : Fin p → Bool) : Fin p → ℝ :=
  fun i => if s i then m i + r else m i - r

/-- A vertex lies at sup-distance `r` from the centre. -/
theorem cvx_dist_vertex_le {p : ℕ} (m : Fin p → ℝ) {r : ℝ} (hr : 0 ≤ r) (s : Fin p → Bool) :
    dist (cvxVertex m r s) m ≤ r := by
  refine (dist_pi_le_iff hr).2 fun i => ?_
  unfold cvxVertex
  split_ifs <;> simp [abs_of_nonneg hr]

/-- A concave function on a convex set containing the cube `closedBall m r` (sup norm) is
bounded below on the cube by its value at some vertex. -/
theorem cvx_exists_vertex_le {p : ℕ} {A : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → ℝ}
    (hf : ConcaveOn ℝ A f) {m : Fin p → ℝ} {r : ℝ} (hr : 0 < r) (hcube : closedBall m r ⊆ A)
    {x : Fin p → ℝ} (hx : x ∈ closedBall m r) : ∃ s, f (cvxVertex m r s) ≤ f x := by
  classical
  have key : ∀ k : ℕ, ∃ y ∈ closedBall m r,
      (∀ i : Fin p, (i : ℕ) < k → (y i = m i + r ∨ y i = m i - r)) ∧ f y ≤ f x := by
    intro k
    induction k with
    | zero => exact ⟨x, hx, fun i hi => absurd hi (Nat.not_lt_zero _), le_rfl⟩
    | succ k ih =>
      obtain ⟨y, hy, hfix, hfy⟩ := ih
      by_cases hk : k < p
      · set i₀ : Fin p := ⟨k, hk⟩ with hi₀
        set yp := Function.update y i₀ (m i₀ + r) with hyp
        set ym := Function.update y i₀ (m i₀ - r) with hym
        have hyb : ∀ i, |y i - m i| ≤ r := fun i => by
          have := (dist_pi_le_iff hr.le).1 (mem_closedBall.1 hy) i
          rwa [Real.dist_eq] at this
        have hball : ∀ v : Fin p → ℝ, (∀ i, i ≠ i₀ → v i = y i) → |v i₀ - m i₀| ≤ r →
            v ∈ closedBall m r := by
          intro v hv hv0
          refine mem_closedBall.2 ((dist_pi_le_iff hr.le).2 fun i => ?_)
          rw [Real.dist_eq]
          by_cases hi : i = i₀
          · rw [hi]
            exact hv0
          · rw [hv i hi]
            exact hyb i
        have hyp_mem : yp ∈ closedBall m r := hball yp (fun i hi => by
          simp [hyp, Function.update_of_ne hi]) (by simp [hyp, abs_of_nonneg hr.le])
        have hym_mem : ym ∈ closedBall m r := hball ym (fun i hi => by
          simp [hym, Function.update_of_ne hi]) (by simp [hym, abs_of_nonneg hr.le])
        set a := (y i₀ - (m i₀ - r)) / (2 * r) with ha
        set b := (m i₀ + r - y i₀) / (2 * r) with hb
        have hy0 := abs_le.1 (hyb i₀)
        have ha0 : 0 ≤ a := div_nonneg (by linarith) (by linarith)
        have hb0 : 0 ≤ b := div_nonneg (by linarith) (by linarith)
        have hab : a + b = 1 := by
          rw [ha, hb, ← add_div]
          field_simp
          ring
        have hcomb : a • yp + b • ym = y := by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hi : i = i₀
          · subst hi
            simp only [hyp, hym, Function.update_self]
            rw [ha, hb]
            field_simp
            ring
          · simp only [hyp, hym, Function.update_of_ne hi]
            rw [← add_mul, hab, one_mul]
        have hconc := hf.2 (hcube hyp_mem) (hcube hym_mem) ha0 hb0 hab
        rw [hcomb] at hconc
        simp only [smul_eq_mul] at hconc
        have hmin : min (f yp) (f ym) ≤ f y := by
          have h1 : a * min (f yp) (f ym) + b * min (f yp) (f ym) ≤ a * f yp + b * f ym :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha0)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hb0)
          have h2 : a * min (f yp) (f ym) + b * min (f yp) (f ym) = min (f yp) (f ym) := by
            rw [← add_mul, hab, one_mul]
          linarith
        have hfix' : ∀ v : Fin p → ℝ, (∀ i, i ≠ i₀ → v i = y i) →
            (v i₀ = m i₀ + r ∨ v i₀ = m i₀ - r) →
            ∀ i : Fin p, (i : ℕ) < k + 1 → (v i = m i + r ∨ v i = m i - r) := by
          intro v hv hv0 i hi
          by_cases hii : i = i₀
          · rw [hii]
            exact hv0
          · rw [hv i hii]
            refine hfix i ?_
            have : (i : ℕ) ≠ k := fun h => hii (Fin.ext h)
            omega
        rcases le_total (f yp) (f ym) with hle | hle
        · refine ⟨yp, hyp_mem, hfix' yp (fun i hi => by simp [hyp, Function.update_of_ne hi])
            (Or.inl (by simp [hyp])), ?_⟩
          rw [min_eq_left hle] at hmin
          exact hmin.trans hfy
        · refine ⟨ym, hym_mem, hfix' ym (fun i hi => by simp [hym, Function.update_of_ne hi])
            (Or.inr (by simp [hym])), ?_⟩
          rw [min_eq_right hle] at hmin
          exact hmin.trans hfy
      · refine ⟨y, hy, fun i hi => hfix i ?_, hfy⟩
        have := i.isLt
        omega
  obtain ⟨y, -, hfix, hfy⟩ := key p
  refine ⟨fun i => decide (y i = m i + r), ?_⟩
  have hyv : cvxVertex m r (fun i => decide (y i = m i + r)) = y := by
    funext i
    unfold cvxVertex
    rcases hfix i i.isLt with h | h
    · simp [h]
    · have hne : y i ≠ m i + r := by rw [h]; linarith
      have hd : decide (y i = m i + r) = false := decide_eq_false hne
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      exact h.symm
  rw [hyv]
  exact hfy

/-- Concavity at the midpoint `m` of `x` and `2m − x`: `f(x) ≤ 2f(m) − f(2m − x)`. -/
theorem cvx_reflect_le {p : ℕ} {A : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → ℝ}
    (hf : ConcaveOn ℝ A f) {m x : Fin p → ℝ} (hx : x ∈ A) (hx' : (2 : ℝ) • m - x ∈ A) :
    f x ≤ 2 * f m - f ((2 : ℝ) • m - x) := by
  have h := hf.2 hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • m - x) = m := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e] at h
  simp only [smul_eq_mul] at h
  linarith

/-! ### The convexity lemma -/

/-- **Convexity lemma** (Hayashi, p. 458, "under which pointwise convergence implies uniform
convergence"; Newey and McFadden 1994, Theorem 2.7; Rockafellar 1970, Theorem 10.8; Pollard
1991). Let `A ⊆ ℝ^p` be open and convex, let each `Qₙ(ω, ·)` be concave on `A`, and let
`Qₙ(θ) →p Q₀(θ)` for every `θ ∈ A`. Then `Qₙ → Q₀` uniformly in probability on every compact
`K ⊆ A`. -/
theorem convexity_lemma {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {A : Set (Fin p → ℝ)} (hA : IsOpen A) (hAc : Convex ℝ A) {Q : ℕ → Ω → (Fin p → ℝ) → ℝ}
    (hQ : ∀ n ω, ConcaveOn ℝ A (Q n ω)) {Q₀ : (Fin p → ℝ) → ℝ}
    (hpt : ∀ θ ∈ A, TendstoInMeasure P (fun n ω => Q n ω θ) atTop (fun _ => Q₀ θ))
    {K : Set (Fin p → ℝ)} (hK : IsCompact K) (hKA : K ⊆ A) : UnifTendstoInProb P Q Q₀ K := by
  intro ε hε
  have hQ₀c : ContinuousOn Q₀ A := (cvx_limit_concaveOn hAc hQ hpt).continuousOn hA
  obtain ⟨δ₀, hδ₀, hthick⟩ := hK.exists_cthickening_subset_open hA hKA
  set L := cthickening δ₀ K with hL
  have hLc : IsCompact L := hK.cthickening
  set η := ε / 6 with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨ρ, hρ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hLc.uniformContinuousOn_of_continuous (hQ₀c.mono hthick)) η hηpos
  set r := min δ₀ (ρ / 3) with hr
  have hrpos : 0 < r := lt_min hδ₀ (by positivity)
  have hrδ : r ≤ δ₀ := min_le_left _ _
  have hrρ : r ≤ ρ / 3 := min_le_right _ _
  obtain ⟨t, htK, htfin, hcov⟩ := finite_cover_balls_of_compact hK hrpos
  have hcubeL : ∀ m ∈ t, closedBall m r ⊆ L := fun m hm =>
    (closedBall_subset_closedBall hrδ).trans (closedBall_subset_cthickening (htK hm) δ₀)
  set G : Set (Fin p → ℝ) := t ∪ ⋃ m ∈ t, Set.range (cvxVertex m r) with hG
  have hGfin : G.Finite := htfin.union (htfin.biUnion fun m _ => Set.finite_range _)
  have hGA : G ⊆ A := by
    intro z hz
    rcases hz with hz | hz
    · exact hKA (htK hz)
    · obtain ⟨m, hm, s, rfl⟩ := Set.mem_iUnion₂.1 hz
      exact hthick (hcubeL m hm (mem_closedBall.2 (cvx_dist_vertex_le m hrpos.le s)))
  have hGunif := cvx_unif_of_finite hGfin fun θ hθ => hpt θ (hGA hθ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hGunif η hηpos)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  obtain ⟨x, hxK, hxε⟩ := hω
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le, Real.dist_eq] at hcon
  simp only [Real.dist_eq] at hxε
  obtain ⟨m, hmt, hxm⟩ := Set.mem_iUnion₂.1 (hcov hxK)
  have hmG : m ∈ G := Or.inl hmt
  have hvG : ∀ s, cvxVertex m r s ∈ G := fun s =>
    Or.inr (Set.mem_iUnion₂.2 ⟨m, hmt, s, rfl⟩)
  have hxcube : x ∈ closedBall m r := ball_subset_closedBall hxm
  have hcubeA : closedBall m r ⊆ A := (hcubeL m hmt).trans hthick
  have hxL : x ∈ L := hcubeL m hmt hxcube
  have hmL : m ∈ L := hcubeL m hmt (mem_closedBall_self hrpos.le)
  have hvL : ∀ s, cvxVertex m r s ∈ L := fun s =>
    hcubeL m hmt (mem_closedBall.2 (cvx_dist_vertex_le m hrpos.le s))
  have hdxm : dist x m ≤ r := mem_closedBall.1 hxcube
  have hdvm : ∀ s, dist (cvxVertex m r s) m ≤ r := fun s => cvx_dist_vertex_le m hrpos.le s
  have hρ3 : 2 * r < ρ := by linarith
  -- uniform continuity of `Q₀` on the relevant pairs
  have hux : ∀ s, |Q₀ (cvxVertex m r s) - Q₀ x| < η := fun s => by
    have := hunif _ (hvL s) _ hxL (by
      calc dist (cvxVertex m r s) x ≤ dist (cvxVertex m r s) m + dist m x := dist_triangle _ _ _
        _ ≤ r + r := add_le_add (hdvm s) (by rw [dist_comm]; exact hdxm)
        _ < ρ := by linarith)
    rwa [Real.dist_eq] at this
  have hum : ∀ s, |Q₀ (cvxVertex m r s) - Q₀ m| < η := fun s => by
    have := hunif _ (hvL s) _ hmL (by linarith [hdvm s])
    rwa [Real.dist_eq] at this
  have hmx : |Q₀ m - Q₀ x| < η := by
    have := hunif _ hmL _ hxL (by rw [dist_comm]; linarith)
    rwa [Real.dist_eq] at this
  -- lower bound
  obtain ⟨s, hs⟩ := cvx_exists_vertex_le (hQ n ω) hrpos hcubeA hxcube
  have hlow : Q₀ x - 2 * η < Q n ω x := by
    have a1 := (abs_lt.1 (hcon _ (hvG s))).1
    have a2 := (abs_lt.1 (hux s)).1
    linarith
  -- upper bound, through the reflected point `2m − x`
  have hyc : (2 : ℝ) • m - x ∈ closedBall m r := by
    rw [mem_closedBall, dist_eq_norm]
    have e : (2 : ℝ) • m - x - m = m - x := by rw [two_smul]; abel
    rw [e, ← dist_eq_norm, dist_comm]
    exact hdxm
  obtain ⟨s', hs'⟩ := cvx_exists_vertex_le (hQ n ω) hrpos hcubeA hyc
  have href := cvx_reflect_le (hQ n ω) (hcubeA hxcube) (hcubeA hyc)
  have hup : Q n ω x < Q₀ x + 5 * η := by
    have b1 := (abs_lt.1 (hcon _ hmG)).2
    have b2 := (abs_lt.1 (hcon _ (hvG s'))).1
    have b3 := (abs_lt.1 (hum s')).1
    have b4 := (abs_lt.1 hmx).2
    linarith
  have : |Q n ω x - Q₀ x| < ε := by
    rw [abs_lt]
    constructor <;> linarith
  exact absurd hxε (not_le.2 this)

/-- The convexity lemma for convex criteria (Hansen's minimisation orientation, Chapter 24): if
each `Sₙ(ω, ·)` is convex on the open convex `A` and `Sₙ(θ) →p S(θ)` for every `θ ∈ A`, then
`Sₙ → S` uniformly in probability on every compact `K ⊆ A`, and `S` is convex on `A`. -/
theorem convexity_lemma_convex {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {A : Set (Fin p → ℝ)} (hA : IsOpen A) (hAc : Convex ℝ A) {S : ℕ → Ω → (Fin p → ℝ) → ℝ}
    (hS : ∀ n ω, ConvexOn ℝ A (S n ω)) {S₀ : (Fin p → ℝ) → ℝ}
    (hpt : ∀ θ ∈ A, TendstoInMeasure P (fun n ω => S n ω θ) atTop (fun _ => S₀ θ))
    {K : Set (Fin p → ℝ)} (hK : IsCompact K) (hKA : K ⊆ A) :
    UnifTendstoInProb P S S₀ K ∧ ConvexOn ℝ A S₀ := by
  have hpt' : ∀ θ ∈ A, TendstoInMeasure P (fun n ω => -S n ω θ) atTop (fun _ => -S₀ θ) :=
    fun θ hθ => by
      have := tendstoInMeasure_iff_dist.1 (hpt θ hθ)
      rw [tendstoInMeasure_iff_dist]
      simpa only [dist_neg_neg] using this
  have h := convexity_lemma (Q := fun n ω θ => -S n ω θ) hA hAc (fun n ω => (hS n ω).neg)
    hpt' hK hKA
  refine ⟨fun ε hε => by simpa only [dist_neg_neg] using h ε hε, ?_⟩
  have hc := cvx_limit_concaveOn (Q := fun n ω θ => -S n ω θ) hAc (fun n ω => (hS n ω).neg) hpt'
  convert hc.neg using 1
  funext θ
  simp

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency without compactness: Proposition 7.2 (Hayashi §7.2, pp. 458, 461)

Hayashi's **Proposition 7.2**, which the book cites to Newey and McFadden (1994, pp. 2133–2134):
if `θ₀` is an interior point of a convex parameter space `Θ ⊆ ℝ^p`, the random objectives are
concave and converge pointwise in probability to `Q₀`, uniquely maximised at `θ₀`, then the
extremum estimator exists with probability approaching one and is consistent.

* `ccons_det`: the deterministic step. If `f` is concave on `Θ`, the closed ball `B(θ₀, r)` lies
  in the interior of `Θ` and `f < f(θ₀)` on the sphere `‖θ − θ₀‖ = r`, then `f < f(θ₀)` outside
  the ball (concavity along the segment to `θ₀`), and `f` has a global maximiser on `Θ` inside
  the open ball (its maximiser over the ball is a local, hence global, maximiser of a concave
  function).
* `ccons_core`: by the convexity lemma `Qₙ → Q₀` uniformly on the ball, where `Q₀` is concave,
  continuous and has a gap `η` on the sphere; so with probability approaching one a maximiser
  exists and every maximiser lies within `ε` of `θ₀`.
* `prop_7_2` (**Proposition 7.2**): existence with probability approaching one, consistency of any
  estimator that maximises `Qₙ` whenever a maximiser exists, and a *measurable* such estimator
  (Lemma 7.1 on a fixed ball, using condition (iii)). `prop_7_2_min`: Hansen's orientation for
  convex criteria (the route of Hansen's Chapter 24).
* (7.2.5)–(7.2.6) (concavity after reparameterisation, p. 461): `eq_7_2_6` transfers maximisers
  and consistency through a one-to-one `τ` whose inverse is continuous at `λ₀ = τ(θ₀)`.
* Footnote 7 (p. 461) says that a necessary condition for a twice differentiable `h` to be
  concave is that `∂²h/∂x_j²` be non-negative; it is non-positive (`footnote_7`).
  `footnote_7_printed_false`: `h(x) = −x²` is concave with `h'' = −2`.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The deterministic step of Proposition 7.2: for `f` concave on `Θ`, with
`closedBall θ₀ r ⊆ interior Θ` and `f < f(θ₀)` on the sphere of radius `r`, (1) `f(θ) < f(θ₀)`
for every `θ ∈ Θ` with `‖θ − θ₀‖ ≥ r`, and (2) `f` has a maximiser on `Θ` within `r` of `θ₀`. -/
theorem ccons_det {p : ℕ} {Θ : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → ℝ} (hf : ConcaveOn ℝ Θ f)
    {θ₀ : Fin p → ℝ} {r : ℝ} (hr : 0 < r) (hK : closedBall θ₀ r ⊆ interior Θ)
    (hsph : ∀ θ, dist θ θ₀ = r → f θ < f θ₀) :
    (∀ θ ∈ Θ, r ≤ dist θ θ₀ → f θ < f θ₀) ∧ ∃ θ ∈ Θ, IsMaxOn f Θ θ ∧ dist θ θ₀ < r := by
  have hθ₀ : θ₀ ∈ Θ := interior_subset (hK (mem_closedBall_self hr.le))
  have hout : ∀ θ ∈ Θ, r ≤ dist θ θ₀ → f θ < f θ₀ := by
    intro θ hθ hd
    have hdpos : 0 < dist θ θ₀ := lt_of_lt_of_le hr hd
    set t := r / dist θ θ₀ with ht
    have ht0 : 0 < t := div_pos hr hdpos
    have ht1 : t ≤ 1 := (div_le_one hdpos).2 hd
    set s := (1 - t) • θ₀ + t • θ with hs
    have hsd : dist s θ₀ = r := by
      rw [dist_eq_norm]
      have e : s - θ₀ = t • (θ - θ₀) := by
        rw [hs, smul_sub, sub_smul, one_smul]
        abel
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm, ht,
        div_mul_cancel₀ _ hdpos.ne']
    have hconc := hf.2 hθ₀ hθ (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring : 1 - t + t = 1)
    simp only [smul_eq_mul] at hconc
    have h1 := hsph s hsd
    have h2 : t * f θ < t * f θ₀ := by linarith
    exact lt_of_mul_lt_mul_left h2 ht0.le
  refine ⟨hout, ?_⟩
  have hKc : IsCompact (closedBall θ₀ r) := isCompact_closedBall θ₀ r
  have hcont : ContinuousOn f (closedBall θ₀ r) := hf.continuousOn_interior.mono hK
  obtain ⟨θm, hθm, hmax⟩ := hKc.exists_isMaxOn ⟨θ₀, mem_closedBall_self hr.le⟩ hcont
  have hlt : dist θm θ₀ < r := by
    rcases (mem_closedBall.1 hθm).lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := hsph θm h
      have h2 := isMaxOn_iff.1 hmax θ₀ (mem_closedBall_self hr.le)
      linarith
  have hθmΘ : θm ∈ Θ := interior_subset (hK hθm)
  refine ⟨θm, hθmΘ, ?_, hlt⟩
  refine IsMaxOn.of_isLocalMaxOn_of_concaveOn hθmΘ ?_ hf
  have hball : ball θ₀ r ∈ 𝓝 θm := isOpen_ball.mem_nhds (mem_ball.2 hlt)
  filter_upwards [nhdsWithin_le_nhds hball] with y hy
  exact isMaxOn_iff.1 hmax y (ball_subset_closedBall hy)

/-- The probabilistic core of Proposition 7.2: for every `ε > 0`, the probability that `Qₙ` has
no maximiser on `Θ`, or has one at distance at least `ε` from `θ₀`, tends to zero. -/
theorem ccons_core {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} {Θ : Set (Fin p → ℝ)}
    (hΘc : Convex ℝ Θ) {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ interior Θ)
    {Q : ℕ → Ω → (Fin p → ℝ) → ℝ} (hQ : ∀ n ω, ConcaveOn ℝ Θ (Q n ω))
    {Q₀ : (Fin p → ℝ) → ℝ} (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hpt : ∀ θ ∈ Θ, TendstoInMeasure P (fun n ω => Q n ω θ) atTop (fun _ => Q₀ θ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ¬ ((∃ θ ∈ Θ, IsMaxOn (Q n ω) Θ θ) ∧
      ∀ θ ∈ Θ, IsMaxOn (Q n ω) Θ θ → dist θ θ₀ < ε)}) atTop (𝓝 0) := by
  set A := interior Θ with hA
  have hAo : IsOpen A := isOpen_interior
  have hAc : Convex ℝ A := hΘc.interior
  have hQA : ∀ n ω, ConcaveOn ℝ A (Q n ω) := fun n ω => (hQ n ω).subset interior_subset hAc
  have hptA : ∀ θ ∈ A, TendstoInMeasure P (fun n ω => Q n ω θ) atTop (fun _ => Q₀ θ) :=
    fun θ hθ => hpt θ (interior_subset hθ)
  have hQ₀c : ContinuousOn Q₀ A := (cvx_limit_concaveOn hAc hQA hptA).continuousOn hAo
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hAo θ₀ hθ₀
  set r := min ε (δ / 2) with hr
  have hrpos : 0 < r := lt_min hε (by positivity)
  have hrε : r ≤ ε := min_le_left _ _
  have hK : closedBall θ₀ r ⊆ A :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith))).trans hball
  have hKc : IsCompact (closedBall θ₀ r) := isCompact_closedBall θ₀ r
  obtain ⟨-, hsep⟩ := wellSeparatedMax_of_compact hKc (hQ₀c.mono hK)
    (mem_closedBall_self hrpos.le) fun θ hθ hne => hid θ (interior_subset (hK hθ)) hne
  obtain ⟨η, hη, hgap⟩ := hsep r hrpos
  have hunif := convexity_lemma hAo hAc hQA hptA hKc hK
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hunif (η / 2) (half_pos hη)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le, Real.dist_eq] at hcon
  have hsph : ∀ θ, dist θ θ₀ = r → Q n ω θ < Q n ω θ₀ := by
    intro θ hd
    have hθK : θ ∈ closedBall θ₀ r := mem_closedBall.2 hd.le
    have a1 := (abs_lt.1 (hcon θ hθK)).2
    have a2 := (abs_lt.1 (hcon θ₀ (mem_closedBall_self hrpos.le))).1
    have a3 := hgap θ hθK hd.ge
    linarith
  obtain ⟨hout, θm, hθm, hmax, -⟩ := ccons_det (hQ n ω) hrpos hK hsph
  apply hω
  refine ⟨⟨θm, hθm, hmax⟩, fun θ hθ hmaxθ => ?_⟩
  by_contra hfar
  have h1 := hout θ hθ (hrε.trans (not_lt.1 hfar))
  have h2 := isMaxOn_iff.1 hmaxθ θ₀ (interior_subset hθ₀)
  linarith

/-- **Proposition 7.2** (consistency without compactness; Hayashi, p. 458). Suppose that (i) the
true parameter `θ₀` is an interior point of a convex parameter space `Θ ⊆ ℝ^p`, (ii) `Qₙ(θ)` is
concave over `Θ` for any data, and (iii) `Qₙ(θ)` is measurable in the data for all `θ ∈ Θ`. If
(a) `Q₀` is uniquely maximised on `Θ` at `θ₀` and (b) `Qₙ(θ) →p Q₀(θ)` for all `θ ∈ Θ`, then
as `n → ∞`:
* the extremum estimator exists with probability approaching one (outer measure of the event
  "no maximiser" tends to `0`);
* every `θ̂` that maximises `Qₙ` whenever a maximiser exists satisfies `θ̂ →p θ₀`;
* there is a measurable `θ̂ ∈ Θ`, consistent, that maximises `Qₙ` over `Θ` with probability
  approaching one. -/
theorem prop_7_2 {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} {Θ : Set (Fin p → ℝ)}
    (hΘc : Convex ℝ Θ) {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ interior Θ)
    {Q : ℕ → Ω → (Fin p → ℝ) → ℝ} (hQ : ∀ n ω, ConcaveOn ℝ Θ (Q n ω))
    (hm : ∀ n, ∀ θ ∈ Θ, Measurable fun ω => Q n ω θ)
    {Q₀ : (Fin p → ℝ) → ℝ} (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ < Q₀ θ₀)
    (hpt : ∀ θ ∈ Θ, TendstoInMeasure P (fun n ω => Q n ω θ) atTop (fun _ => Q₀ θ)) :
    Tendsto (fun n => P {ω | ¬ ∃ θ ∈ Θ, IsMaxOn (Q n ω) Θ θ}) atTop (𝓝 0) ∧
    (∀ θh : ℕ → Ω → (Fin p → ℝ), (∀ n ω, (∃ θ ∈ Θ, IsMaxOn (Q n ω) Θ θ) →
        θh n ω ∈ Θ ∧ IsMaxOn (Q n ω) Θ (θh n ω)) →
      TendstoInMeasure P θh atTop (fun _ => θ₀)) ∧
    ∃ θh : ℕ → Ω → (Fin p → ℝ), (∀ n, Measurable (θh n)) ∧ (∀ n ω, θh n ω ∈ Θ) ∧
      Tendsto (fun n => P {ω | ¬ IsMaxOn (Q n ω) Θ (θh n ω)}) atTop (𝓝 0) ∧
      TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  have hcore := fun ε (hε : 0 < ε) => ccons_core hΘc hθ₀ hQ hid hpt hε
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcore 1 one_pos)
      (fun _ => zero_le) fun n => measure_mono fun ω hω h => hω h.1
  · intro θh hθh
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcore ε hε)
      (fun _ => zero_le) fun n => measure_mono fun ω hω h => ?_
    obtain ⟨hθ, hmax⟩ := hθh n ω h.1
    exact absurd (h.2 _ hθ hmax) (not_lt.2 hω)
  · -- a measurable selection over a fixed ball around `θ₀`
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior θ₀ hθ₀
    set r₀ := δ / 2 with hr₀
    have hr₀pos : 0 < r₀ := by positivity
    have hK₀ : closedBall θ₀ r₀ ⊆ interior Θ :=
      (closedBall_subset_ball (by linarith)).trans hball
    have hK₀Θ : closedBall θ₀ r₀ ⊆ Θ := hK₀.trans interior_subset
    have hsel : ∀ n, ∃ θh : Ω → (Fin p → ℝ), Measurable θh ∧ ∀ ω, θh ω ∈ closedBall θ₀ r₀ ∧
        IsMaxOn (Q n ω) (closedBall θ₀ r₀) (θh ω) := fun n =>
      lemma_7_1 (isCompact_closedBall θ₀ r₀) ⟨θ₀, mem_closedBall_self hr₀pos.le⟩
        (fun ω => (hQ n ω).continuousOn_interior.mono hK₀) fun θ hθ => hm n θ (hK₀Θ hθ)
    choose θh hmeas hθh using hsel
    -- on the good event for a radius `ε' ≤ r₀`, `θ̂` is a global maximiser within `ε'`
    have hgood : ∀ n ω ε', ε' ≤ r₀ → ((∃ θ ∈ Θ, IsMaxOn (Q n ω) Θ θ) ∧
        ∀ θ ∈ Θ, IsMaxOn (Q n ω) Θ θ → dist θ θ₀ < ε') →
        IsMaxOn (Q n ω) Θ (θh n ω) ∧ dist (θh n ω) θ₀ < ε' := by
      intro n ω ε' hε' ⟨⟨θs, hθs, hmaxs⟩, hloc⟩
      have hθsK : θs ∈ closedBall θ₀ r₀ := mem_closedBall.2 ((hloc θs hθs hmaxs).le.trans hε')
      have hmax : IsMaxOn (Q n ω) Θ (θh n ω) := by
        rw [isMaxOn_iff]
        intro θ hθ
        exact (isMaxOn_iff.1 hmaxs θ hθ).trans (isMaxOn_iff.1 (hθh n ω).2 θs hθsK)
      exact ⟨hmax, hloc _ (hK₀Θ (hθh n ω).1) hmax⟩
    refine ⟨θh, hmeas, fun n ω => hK₀Θ (hθh n ω).1, ?_, ?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcore r₀ hr₀pos)
        (fun _ => zero_le) fun n => measure_mono fun ω hω h => hω (hgood n ω r₀ le_rfl h).1
    · rw [tendstoInMeasure_iff_dist]
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hcore (min ε r₀) (lt_min hε hr₀pos)) (fun _ => zero_le)
        fun n => measure_mono fun ω hω h => ?_
      have h2 := (hgood n ω (min ε r₀) (min_le_right _ _) h).2
      exact absurd (lt_of_lt_of_le h2 (min_le_left _ _)) (not_lt.2 hω)

/-- Hayashi, Proposition 7.2 (p. 458), minimisation orientation for convex criteria (the
convexity-lemma route of Hansen's Chapter 24: quantile regression, binary choice): if `Sₙ` is
convex on the convex `Θ`, `θ₀ ∈ interior Θ` uniquely minimises `S₀` and `Sₙ(θ) →p S₀(θ)` for all
`θ ∈ Θ`, then a minimiser exists with probability approaching one, and every estimator that
minimises `Sₙ` whenever a minimiser exists is consistent. -/
theorem prop_7_2_min {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} {Θ : Set (Fin p → ℝ)}
    (hΘc : Convex ℝ Θ) {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ interior Θ)
    {S : ℕ → Ω → (Fin p → ℝ) → ℝ} (hS : ∀ n ω, ConvexOn ℝ Θ (S n ω))
    (hm : ∀ n, ∀ θ ∈ Θ, Measurable fun ω => S n ω θ)
    {S₀ : (Fin p → ℝ) → ℝ} (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → S₀ θ₀ < S₀ θ)
    (hpt : ∀ θ ∈ Θ, TendstoInMeasure P (fun n ω => S n ω θ) atTop (fun _ => S₀ θ)) :
    Tendsto (fun n => P {ω | ¬ ∃ θ ∈ Θ, IsMinOn (S n ω) Θ θ}) atTop (𝓝 0) ∧
    ∀ θh : ℕ → Ω → (Fin p → ℝ), (∀ n ω, (∃ θ ∈ Θ, IsMinOn (S n ω) Θ θ) →
        θh n ω ∈ Θ ∧ IsMinOn (S n ω) Θ (θh n ω)) →
      TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  have hpt' : ∀ θ ∈ Θ, TendstoInMeasure P (fun n ω => -S n ω θ) atTop (fun _ => -S₀ θ) :=
    fun θ hθ => by
      have := tendstoInMeasure_iff_dist.1 (hpt θ hθ)
      rw [tendstoInMeasure_iff_dist]
      simpa only [dist_neg_neg] using this
  obtain ⟨h1, h2, -⟩ := prop_7_2 (Q := fun n ω θ => -S n ω θ) (Q₀ := fun θ => -S₀ θ) hΘc hθ₀
    (fun n ω => (hS n ω).neg) (fun n θ hθ => (hm n θ hθ).neg)
    (fun θ hθ hne => neg_lt_neg (hid θ hθ hne)) hpt'
  simp only [← ext_isMinOn_iff_neg] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Concavity after reparameterisation -/

/-- Hayashi, (7.2.5)–(7.2.6), p. 461 (concavity after reparameterisation). Let `τ` be one-to-one
on `Θ` with left inverse `τ⁻¹` (`τ⁻¹(τ(θ)) = θ` on `Θ`) continuous at `λ₀ = τ(θ₀)`, and
`Q̃ₙ(λ) = Qₙ(τ⁻¹(λ))`. If `λ̂ ∈ τ(Θ)` maximises `Q̃ₙ` over `τ(Θ)` then `θ̂ = τ⁻¹(λ̂)` maximises
`Qₙ` over `Θ`, and if `λ̂ →p λ₀` then `θ̂ →p θ₀`
(`plim θ̂ = τ⁻¹(plim λ̂) = τ⁻¹(λ₀) = θ₀`). The continuity of `τ⁻¹` and the interiority of `λ₀`,
which Hayashi derives from "continuous one-to-one", are hypotheses here (invariance of domain). -/
theorem eq_7_2_6 {T L : Type*} [MetricSpace T] [MetricSpace L] {P : Measure Ω}
    (Q : ℕ → Ω → T → ℝ) (Θ : Set T) (τ : T → L) (τinv : L → T)
    (hinv : ∀ θ ∈ Θ, τinv (τ θ) = θ) {θ₀ : T} (hθ₀ : θ₀ ∈ Θ) (hc : ContinuousAt τinv (τ θ₀))
    {lh : ℕ → Ω → L} (hl : TendstoInMeasure P lh atTop (fun _ => τ θ₀)) :
    (∀ n ω, lh n ω ∈ τ '' Θ → IsMaxOn (fun l => Q n ω (τinv l)) (τ '' Θ) (lh n ω) →
      τinv (lh n ω) ∈ Θ ∧ IsMaxOn (Q n ω) Θ (τinv (lh n ω))) ∧
    TendstoInMeasure P (fun n ω => τinv (lh n ω)) atTop (fun _ => θ₀) := by
  refine ⟨fun n ω hmem hmax => ?_, ?_⟩
  · obtain ⟨θ', hθ', he⟩ := hmem
    rw [← he, hinv θ' hθ']
    refine ⟨hθ', ?_⟩
    have h := (eq_7_1_17 (Q n ω) (fun l => Q n ω (τinv l)) τ Θ
      (fun θ hθ => by simp only [hinv θ hθ]) hθ').2
    rw [← he] at hmax
    exact h hmax
  · have h := Econometrics.Asymptotics.theorem_6_6 hl hc
    rwa [hinv θ₀ hθ₀] at h

/-! ### Footnote 7 -/

/-- Hayashi, footnote 7, p. 461, as printed: "a necessary condition for a twice differentiable
function `h` to be concave is that `∂²h/(∂x_j)²` be non-negative". False: `h(x) = −x²` is
concave on `ℝ` with second derivative `−2 < 0` everywhere (the correct condition is
non-positive). -/
theorem footnote_7_printed_false :
    ConcaveOn ℝ Set.univ (fun x : ℝ => -x ^ 2) ∧
      ∀ x : ℝ, deriv (deriv fun x : ℝ => -x ^ 2) x < 0 := by
  refine ⟨?_, fun x => ?_⟩
  · have h : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := (even_two.convexOn_pow)
    exact h.neg
  · have h1 : deriv (fun x : ℝ => -x ^ 2) = fun x => -(2 * x) := by
      funext y
      simp
    rw [h1]
    simp

/-- Hayashi, footnote 7, p. 461, corrected: a necessary condition for a twice differentiable
`h(x₁, …, x_p)` to be concave is that each `∂²h/(∂x_j)²` be non-positive (differentiability of
the coordinate restrictions suffices): the restriction `t ↦ h(x + t e_j)` is concave, so its
derivative is antitone and its second derivative is `≤ 0`. -/
theorem footnote_7 {p : ℕ} {h : (Fin p → ℝ) → ℝ} (hc : ConcaveOn ℝ Set.univ h)
    (x : Fin p → ℝ) (j : Fin p) (hd : Differentiable ℝ fun t : ℝ => h (x + t • Pi.single j 1))
    (s : ℝ) : deriv (deriv fun t : ℝ => h (x + t • Pi.single j 1)) s ≤ 0 := by
  have hg : ConcaveOn ℝ Set.univ fun t : ℝ => h (x + t • Pi.single j 1) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    have h1 := hc.2 (Set.mem_univ (x + u • Pi.single j 1)) (Set.mem_univ (x + v • Pi.single j 1))
      ha hb hab
    have e : a • (x + u • Pi.single j (1 : ℝ)) + b • (x + v • Pi.single j 1) =
        x + (a • u + b • v) • Pi.single j 1 := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, smul_smul, smul_smul,
        ← add_smul]
      rfl
    rw [e] at h1
    exact h1
  have ha : Antitone (deriv fun t : ℝ => h (x + t • Pi.single j 1)) := by
    have := hg.antitoneOn_deriv fun t _ => hd t
    exact fun a b hab => this (Set.mem_univ a) (Set.mem_univ b) hab
  exact ha.deriv_nonpos

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Uniform laws of large numbers (Hayashi Lemma 7.2, p. 459; Hansen Theorem 22.2, p. 764)

For an ergodic stationary process `{w_t}`, a compact `Θ ⊆ ℝ^p` (`Fin p → ℝ`), a function
`m(w; θ)` measurable in `w`, continuous in `θ` and dominated by an integrable envelope,
`(1/n) Σ_{t<n} m(w_t; ·) → E m(w_t; ·)` uniformly on `Θ`, almost surely and in probability, and
`θ ↦ E m(w_t; θ)` is continuous.

* `ulln_ae`: the general statement, with continuity in `θ` required only for almost every
  observation (Hansen's "continuous in `θ ∈ Θ` with probability one"). It is derived from Miao's
  `gm_ulln_scalar` (Birkhoff's theorem and a bracketing argument, DynamicProgramming
  `StructuralEstimation`): `m` is modified on a measurable null set `N` of observations (where it
  may be discontinuous) to be continuous everywhere, and by stationarity no `w_t` lies in `N`,
  almost surely. Uniform convergence in probability is obtained through measurable majorants of
  the bad events (countable dense subsets of `Θ`).
* `lemma_7_2` (**Lemma 7.2**, Hayashi; Newey and McFadden 1994, Lemma 2.4): Hayashi's statement,
  continuity for all `w_t`; `lemma_7_2_vec`: the vector version stated right below it, for
  Miao's sample moments `gₙ(θ) = (1/n) Σ g(w_t; θ)` with dominance `E sup_Θ ‖g‖ < ∞` in envelope
  form (sup norm on `ℝ^K`, implied by the Euclidean-norm condition).
* `theorem_22_2` (**Theorem 22.2**, Hansen): the i.i.d. case, a corollary (a random sample is
  ergodic stationary, F5's `erg_randomSample`).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Econometrics.ErgodicStationary Econometrics.Asymptotics

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- **Uniform law of large numbers**, ergodic stationary data, continuity almost surely. Let
`{w_t}` be strictly stationary and ergodic, `Θ ⊆ ℝ^p` compact, `m(·; θ)` measurable for
`θ ∈ Θ`, `m(w; ·)` continuous on `Θ` for almost every `w` (under the law of `w_t`), and
`|m(w; θ)| ≤ d(w)` on `Θ` with `E d(w_t) < ∞`. Then almost surely, and in probability,
`sup_{θ∈Θ} |(1/n) Σ_{t<n} m(w_t; θ) − E m(w_t; θ)| → 0`, and `E m(w_t; ·)` is continuous on
`Θ`. -/
theorem ulln_ae {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p : ℕ} {Θ : Set (Fin p → ℝ)} (hΘ : IsCompact Θ) {m : E → (Fin p → ℝ) → ℝ}
    (hm : ∀ θ ∈ Θ, Measurable fun w => m w θ)
    (hc : ∀ᵐ w ∂(P.map (X 0)), ContinuousOn (m w) Θ) {d : E → ℝ}
    (hdi : Integrable (fun ω => d (X 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |m w θ| ≤ d w) :
    (∀ᵐ ω ∂P, TendstoUniformlyOn (fun n θ => mObjective m X n ω θ)
      (fun θ => ∫ ω', m (X 0 ω') θ ∂P) atTop Θ) ∧
    UnifTendstoInProb P (mObjective m X) (fun θ => ∫ ω', m (X 0 ω') θ ∂P) Θ ∧
    ContinuousOn (fun θ => ∫ ω', m (X 0 ω') θ ∂P) Θ := by
  classical
  -- a measurable null set of observations off which `m(w; ·)` is continuous
  obtain ⟨N, hN0, hNm, hNnull⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  set m' : E → (Fin p → ℝ) → ℝ := fun w θ => if w ∈ N then 0 else m w θ with hm'
  have hm'c : ∀ w, ContinuousOn (m' w) Θ := by
    intro w
    by_cases hw : w ∈ N
    · simp only [hm', hw, ↓reduceIte]
      exact continuousOn_const
    · simp only [hm', hw, ↓reduceIte]
      by_contra hcon
      exact hw (hN0 hcon)
  have hm'm : ∀ θ ∈ Θ, Measurable fun w => m' w θ := fun θ hθ =>
    Measurable.ite hNm measurable_const (hm θ hθ)
  have hm'dom : ∀ w, ∀ θ ∈ Θ, |m' w θ| ≤ |d w| := by
    intro w θ hθ
    by_cases hw : w ∈ N
    · simp only [hm', hw, ↓reduceIte, abs_zero]
      exact abs_nonneg _
    · simp only [hm', hw, ↓reduceIte]
      exact (hdom w θ hθ).trans (le_abs_self _)
  -- no observation falls in `N`, almost surely
  have hnull : ∀ t, P (X t ⁻¹' N) = 0 := by
    intro t
    have h0 : (P.map (X 0)) N = 0 := hNnull
    rw [← (stat_identDistrib hX hst t).map_eq, Measure.map_apply (hX t) hNm] at h0
    exact h0
  have hgood : ∀ᵐ ω ∂P, ∀ t, X t ω ∉ N := ae_all_iff.2 fun t => by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (hnull t)
    simpa using hω
  have hagree : ∀ ω, (∀ t, X t ω ∉ N) → ∀ n θ, mObjective m' X n ω θ = mObjective m X n ω θ := by
    intro ω hω n θ
    simp only [mObjective, hm']
    congr 1
    exact Finset.sum_congr rfl fun t _ => by simp only [hω t, ↓reduceIte]
  have hint_eq : ∀ θ, ∫ ω', m' (X 0 ω') θ ∂P = ∫ ω', m (X 0 ω') θ ∂P := by
    intro θ
    refine integral_congr_ae ?_
    filter_upwards [hgood] with ω hω
    simp only [hm', hω 0, ↓reduceIte]
  -- Miao's uniform law of large numbers for the modified function
  have hstM : Miao.StructuralEstimation.IsStationary P X :=
    (isStrictlyStationary_iff_isStationary hX).1 hst
  have hergM : Miao.StructuralEstimation.IsErgodicProcess P X :=
    (erg_iff_isErgodicProcess hX hst).1 herg
  have hU := Miao.StructuralEstimation.gm_ulln_scalar hX hstM hergM hΘ hm'm hm'c hdi.abs
    hm'dom
  have hcont' : ContinuousOn (fun θ => ∫ ω', m' (X 0 ω') θ ∂P) Θ := by
    refine continuousOn_of_dominated (bound := fun ω => |d (X 0 ω)|)
      (fun θ hθ => ((hm'm θ hθ).comp (hX 0)).aestronglyMeasurable)
      (fun θ hθ => ae_of_all _ fun ω => ?_) hdi.abs (ae_of_all _ fun ω => hm'c _)
    rw [Real.norm_eq_abs]
    exact hm'dom _ θ hθ
  have hcont : ContinuousOn (fun θ => ∫ ω', m (X 0 ω') θ ∂P) Θ := by
    simpa only [hint_eq] using hcont'
  have hae : ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n θ => mObjective m X n ω θ)
      (fun θ => ∫ ω', m (X 0 ω') θ ∂P) atTop Θ := by
    filter_upwards [hU, hgood] with ω hω hωg
    have e1 : (fun n θ => mObjective m X n ω θ) = fun n θ => mObjective m' X n ω θ := by
      funext n θ
      rw [hagree ω hωg n θ]
    have e2 : (fun θ => ∫ ω', m (X 0 ω') θ ∂P) = fun θ => ∫ ω', m' (X 0 ω') θ ∂P := by
      funext θ
      rw [hint_eq θ]
    rw [e1, e2]
    exact hω
  refine ⟨hae, ?_, hcont⟩
  -- in probability: measurable majorants of the bad events
  obtain ⟨C, hCΘ, hCc, hΘC⟩ := hΘ.isSeparable.exists_countable_dense_subset
  set M : ℝ → ℕ → Set Ω := fun ε n => {ω | ∃ c ∈ C, ε / 2 <
      |mObjective m' X n ω c - ∫ ω', m' (X 0 ω') c ∂P|} ∪ ⋃ t, X t ⁻¹' N with hM
  refine unif_of_subset_measurable (M := M) (fun ε n => ?_) (fun ε hε n => ?_) (fun ε hε => ?_)
  · refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun t => hX t hNm)
    have heq : {ω | ∃ c ∈ C, ε / 2 < |mObjective m' X n ω c - ∫ ω', m' (X 0 ω') c ∂P|} =
        ⋃ c ∈ C, {ω | ε / 2 < |mObjective m' X n ω c - ∫ ω', m' (X 0 ω') c ∂P|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [heq]
    refine MeasurableSet.biUnion hCc fun c hc => measurableSet_lt measurable_const ?_
    refine continuous_abs.measurable.comp (Measurable.sub ?_ measurable_const)
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun t _ =>
      (hm'm c (hCΘ hc)).comp (hX t))
  · rintro ω ⟨θ, hθ, hle⟩
    by_cases hω : ∀ t, X t ω ∉ N
    · refine Or.inl ?_
      rw [Real.dist_eq, ← hagree ω hω n θ, ← hint_eq θ] at hle
      set f : (Fin p → ℝ) → ℝ := fun θ => mObjective m' X n ω θ - ∫ ω', m' (X 0 ω') θ ∂P
        with hf
      have hfc : ContinuousOn f Θ := by
        refine ContinuousOn.sub ?_ hcont'
        exact continuousOn_const.mul (continuousOn_finsetSum _ fun t _ => hm'c _)
      have hcl : f θ ∈ closure (f '' C) :=
        ((hfc θ hθ).mono hCΘ).mem_closure_image (hΘC hθ)
      obtain ⟨_, ⟨c, hc, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 hcl (ε / 2) (half_pos hε)
      refine ⟨c, hc, ?_⟩
      rw [Real.dist_eq] at hdist
      have := abs_sub_abs_le_abs_sub (f θ) (f c)
      simp only [hf] at hle this hdist ⊢
      linarith
    · push Not at hω
      obtain ⟨t, ht⟩ := hω
      exact Or.inr (Set.mem_iUnion.2 ⟨t, ht⟩)
  · filter_upwards [hU, hgood] with ω hω hωg
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hω (ε / 2) (half_pos hε)] with n hn
    simp only [hM, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, not_or,
      not_exists, not_and, not_lt]
    refine ⟨fun c hc => ?_, hωg⟩
    have := (hn c (hCΘ hc)).le
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this

/-- **Lemma 7.2** (uniform law of large numbers; Hayashi, p. 459, citing Newey and McFadden 1994,
Lemma 2.4). Let `{w_t}` be ergodic stationary, (i) `Θ` compact, (ii) `m(w_t; θ)` continuous in
`θ` for all `w_t`, (iii) `m(w_t; θ)` measurable in `w_t` for all `θ ∈ Θ`, and the dominance
condition `|m(w_t; θ)| ≤ d(w_t)` on `Θ` with `E d(w_t) < ∞`. Then
`(1/n) Σ m(w_t; ·)` converges uniformly in probability to `E m(w_t; ·)` over `Θ`, and
`E m(w_t; θ)` is continuous in `θ`. -/
theorem lemma_7_2 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p : ℕ} {Θ : Set (Fin p → ℝ)} (hΘ : IsCompact Θ) {m : E → (Fin p → ℝ) → ℝ}
    (hc : ∀ w, ContinuousOn (m w) Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => m w θ) {d : E → ℝ}
    (hdi : Integrable (fun ω => d (X 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |m w θ| ≤ d w) :
    UnifTendstoInProb P (mObjective m X) (fun θ => ∫ ω, m (X 0 ω) θ ∂P) Θ ∧
      ContinuousOn (fun θ => ∫ ω, m (X 0 ω) θ ∂P) Θ :=
  let h := ulln_ae hX hst herg hΘ hm (ae_of_all _ hc) hdi hdom
  ⟨h.2.1, h.2.2⟩

/-- Hayashi, p. 459, the vector version of Lemma 7.2: for `g(w_t; θ) ∈ ℝ^K` continuous in `θ` for
all `w_t`, measurable in `w_t`, with the dominance condition `E sup_Θ ‖g(w_t; θ)‖ < ∞` (envelope
form), `E g(w_t; θ)` is continuous and `gₙ(·) = (1/n) Σ g(w_t; ·)` (Miao's `gm_sampleMoment`)
converges uniformly in probability to `E g(w_t; ·)` (Miao's `gm_popMoment`) over `Θ`. -/
theorem lemma_7_2_vec {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p K : ℕ} {Θ : Set (Fin p → ℝ)} (hΘ : IsCompact Θ) {g : E → (Fin p → ℝ) → Fin K → ℝ}
    (hc : ∀ w, ContinuousOn (g w) Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => g w θ)
    (hdom : Miao.StructuralEstimation.Assumption_12_1_7 P X g Θ) :
    UnifTendstoInProb P (Miao.StructuralEstimation.gm_sampleMoment X g)
      (Miao.StructuralEstimation.gm_popMoment P X g) Θ ∧
      ContinuousOn (Miao.StructuralEstimation.gm_popMoment P X g) Θ := by
  obtain ⟨D, -, hDi, hD⟩ := hdom
  have hi : ∀ i : Fin K, UnifTendstoInProb P (mObjective (fun w θ => g w θ i) X)
      (fun θ => ∫ ω, g (X 0 ω) θ i ∂P) Θ ∧
      ContinuousOn (fun θ => ∫ ω, g (X 0 ω) θ i ∂P) Θ := fun i =>
    lemma_7_2 hX hst herg hΘ (fun w => continuousOn_pi.1 (hc w) i)
      (fun θ hθ => measurable_pi_iff.1 (hm θ hθ) i) hDi
      (fun w θ hθ => (norm_le_pi_norm (g w θ) i).trans (hD w θ hθ))
  refine ⟨unif_vec_iff.2 fun i => (hi i).1, continuousOn_pi.2 fun i => (hi i).2⟩

/-- **Theorem 22.2** (uniform law of large numbers; Hansen, p. 764, citing *Probability and
Statistics for Economists*, Theorem 18.2). Assume (1) the observations are i.i.d. (a random
sample), (2) `ρ(Y, X, θ)` is continuous in `θ ∈ Θ` with probability one, (3)
`|ρ(Y, X, θ)| ≤ G(Y, X)` with `E G(Y, X) < ∞`, and (4) `Θ` is compact; with `ρ(·; θ)`
measurable. Then `sup_{θ∈Θ} |Sₙ(θ) − S(θ)| →p 0`. A corollary of `ulln_ae`. -/
theorem theorem_22_2 {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E}
    (hW : RandomSample P W) {p : ℕ} {Θ : Set (Fin p → ℝ)} {ρ : E → (Fin p → ℝ) → ℝ}
    (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (ρ w) Θ) {G : E → ℝ}
    (hGi : Integrable (fun ω => G (W 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w)
    (hΘ : IsCompact Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => ρ w θ) :
    UnifTendstoInProb P (mObjective ρ W) (fun θ => ∫ ω, ρ (W 0 ω) θ ∂P) Θ := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  exact (ulln_ae hW.measurable hst herg hΘ hm hc hGi hdom).2.1

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency of M-estimators (Hayashi §7.2, pp. 458–461; Hansen §22.5, p. 765)

The two consistency theorems for extremum estimators specialised to M-estimators
`Qₙ(θ) = (1/n) Σ_{t<n} m(w_t; θ)` (`mObjective`) of an ergodic stationary process.

* `prop_7_3` (**Proposition 7.3**, Hayashi p. 459): compact `Θ`, `m` continuous in `θ` and
  measurable in `w_t`, `E m(w_t; θ)` uniquely maximised at `θ₀`, `E sup_Θ |m| < ∞`: a measurable
  M-estimator exists and every M-estimator is consistent (Lemma 7.2 + Proposition 7.1).
  `mest_envelope_of_sup`: the book's `E[sup_θ |m|] < ∞` gives the envelope form used here.
* `prop_7_4` (**Proposition 7.4**, Hayashi p. 460): `θ₀` interior to a convex `Θ`, `m` concave in
  `θ`, `E|m(w_t; θ)| < ∞` for all `θ ∈ Θ`: the M-estimator exists with probability approaching
  one and is consistent (the ergodic theorem + Proposition 7.2). `mest_concaveOn` is footnote 6
  (a sum of concave functions is concave).
* `prop_7_4_reparam` (p. 461): Proposition 7.4 after a reparameterisation `λ = τ(θ)` with
  continuous inverse at `λ₀ = τ(θ₀)`; `θ̂ = τ⁻¹(λ̂)` is consistent.
* `mest_consistency_min` (Hansen's orientation, ergodic stationary data, continuity of `ρ` in `θ`
  with probability one) and its i.i.d. corollary `theorem_22_3` (**Theorem 22.3**, Hansen
  p. 765): every m-estimator `θ̂ ∈ argmin_Θ Sₙ` is consistent; the continuity of `S(θ) = E ρ` and
  the well-separation of its unique minimiser are derived (dominated convergence, compactness).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Econometrics.ErgodicStationary Econometrics.Asymptotics

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

omit [MeasurableSpace Ω] [MeasurableSpace E] in
/-- The M-estimator objective is continuous in `θ` on `Θ` when every `m(w; ·)` is. -/
theorem mest_continuousOn {T : Type*} [TopologicalSpace T] {m : E → T → ℝ} {Θ : Set T}
    (hc : ∀ w, ContinuousOn (m w) Θ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    ContinuousOn (mObjective m X n ω) Θ :=
  continuousOn_const.mul (continuousOn_finsetSum _ fun _ _ => hc _)

/-- The M-estimator objective is a measurable function of the data for each `θ`. -/
theorem mest_measurable {T : Type*} {m : E → T → ℝ} {θ : T} (hm : Measurable fun w => m w θ)
    {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t)) (n : ℕ) :
    Measurable fun ω => mObjective m X n ω θ :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun t _ => hm.comp (hX t))

omit [MeasurableSpace Ω] [MeasurableSpace E] in
/-- Hayashi, p. 460 and footnote 6: `Qₙ(θ)` is concave if `m(w_t; θ)` is concave in `θ` (a sum of
concave functions is concave). -/
theorem mest_concaveOn {p : ℕ} {m : E → (Fin p → ℝ) → ℝ} {Θ : Set (Fin p → ℝ)}
    (hΘ : Convex ℝ Θ) (hcv : ∀ w, ConcaveOn ℝ Θ (m w)) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    ConcaveOn ℝ Θ (mObjective m X n ω) := by
  have hsum : ∀ k, ConcaveOn ℝ Θ (fun θ => ∑ t ∈ Finset.range k, m (X t ω) θ) := by
    intro k
    induction k with
    | zero => simpa using concaveOn_const (0 : ℝ) hΘ
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hcv _)
  have h := (hsum n).smul (inv_nonneg.2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
  convert h using 1
  funext θ
  simp [mObjective, smul_eq_mul]

omit [MeasurableSpace E] in
/-- Hayashi, p. 459: "we can use `sup_{θ∈Θ} |m(w_t; θ)|` for `d(w_t)`": if the supremum is finite,
measurable and integrable, it is an envelope, so `E[sup_θ |m(w_t; θ)|] < ∞` gives the dominance
condition. -/
theorem mest_envelope_of_sup {P : Measure Ω} {X : ℕ → Ω → E} {p : ℕ}
    {m : E → (Fin p → ℝ) → ℝ} {Θ : Set (Fin p → ℝ)}
    (hbdd : ∀ w, BddAbove ((fun θ => |m w θ|) '' Θ))
    (hi : Integrable (fun ω => sSup ((fun θ => |m (X 0 ω) θ|) '' Θ)) P) :
    ∃ d : E → ℝ, Integrable (fun ω => d (X 0 ω)) P ∧ ∀ w, ∀ θ ∈ Θ, |m w θ| ≤ d w :=
  ⟨fun w => sSup ((fun θ => |m w θ|) '' Θ), hi, fun w _ hθ =>
    le_csSup (hbdd w) (Set.mem_image_of_mem _ hθ)⟩

/-- **Proposition 7.3** (consistency of M-estimators with compact parameter space; Hayashi,
p. 459). Let `{w_t}` be ergodic stationary, (i) `Θ ⊆ ℝ^p` compact, (ii) `m(w_t; θ)` continuous in
`θ` for all `w_t`, (iii) `m(w_t; θ)` measurable in `w_t` for all `θ ∈ Θ`, (a) `E m(w_t; θ)`
uniquely maximised on `Θ` at `θ₀ ∈ Θ`, and (b) the dominance condition (envelope form of
`E[sup_Θ |m(w_t; θ)|] < ∞`). Then a measurable M-estimator exists and every M-estimator
satisfies `θ̂ →p θ₀`. -/
theorem prop_7_3 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p : ℕ} {Θ : Set (Fin p → ℝ)} (hΘ : IsCompact Θ) {m : E → (Fin p → ℝ) → ℝ}
    (hc : ∀ w, ContinuousOn (m w) Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => m w θ)
    {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ Θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, m (X 0 ω) θ ∂P < ∫ ω, m (X 0 ω) θ₀ ∂P)
    {d : E → ℝ} (hdi : Integrable (fun ω => d (X 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |m w θ| ≤ d w) :
    (∃ θh : ℕ → Ω → (Fin p → ℝ), (∀ n, Measurable (θh n)) ∧
        IsExtremumEstimator (mObjective m X) Θ θh) ∧
      ∀ θh : ℕ → Ω → (Fin p → ℝ), IsExtremumEstimator (mObjective m X) Θ θh →
        TendstoInMeasure P θh atTop (fun _ => θ₀) :=
  prop_7_1 hΘ (mest_continuousOn hc X) (fun n θ hθ => mest_measurable (hm θ hθ) hX n) hθ₀ hid
    (lemma_7_2 hX hst herg hΘ hc hm hdi hdom).1

/-- The ergodic theorem for the M-estimator objective: `Qₙ(θ) →p E m(w_t; θ)` for each `θ` with
`E|m(w_t; θ)| < ∞` (Hayashi, p. 458). -/
theorem mest_pointwise {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {T : Type*} {m : E → T → ℝ} {θ : T} (hm : Measurable fun w => m w θ)
    (hint : Integrable (fun ω => m (X 0 ω) θ) P) :
    TendstoInMeasure P (fun n ω => mObjective m X n ω θ) atTop
      (fun _ => ∫ ω, m (X 0 ω) θ ∂P) := by
  have h := (ergthm_comp hX hst herg hm hint).2
  have e : (fun n ω => mObjective m X n ω θ) = sampleMean (fun t ω => m (X t ω) θ) := by
    funext n ω
    exact mObjective_eq_sampleMean m X n ω θ
  rw [e]
  exact h

/-- **Proposition 7.4** (consistency of M-estimators without compactness; Hayashi, p. 460). Let
`{w_t}` be ergodic stationary, (i) `θ₀` an interior point of a convex `Θ ⊆ ℝ^p`, (ii)
`m(w_t; θ)` concave over `Θ` for all `w_t`, (iii) `m(w_t; θ)` measurable in `w_t`, (a)
`E m(w_t; θ)` uniquely maximised on `Θ` at `θ₀`, (b) `E|m(w_t; θ)| < ∞` for all `θ ∈ Θ`. Then
the M-estimator exists with probability approaching one, every estimator that maximises `Qₙ`
whenever a maximiser exists is consistent, and a measurable such estimator exists. -/
theorem prop_7_4 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p : ℕ} {Θ : Set (Fin p → ℝ)} (hΘc : Convex ℝ Θ) {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ interior Θ)
    {m : E → (Fin p → ℝ) → ℝ} (hcv : ∀ w, ConcaveOn ℝ Θ (m w))
    (hm : ∀ θ ∈ Θ, Measurable fun w => m w θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, m (X 0 ω) θ ∂P < ∫ ω, m (X 0 ω) θ₀ ∂P)
    (hint : ∀ θ ∈ Θ, Integrable (fun ω => m (X 0 ω) θ) P) :
    Tendsto (fun n => P {ω | ¬ ∃ θ ∈ Θ, IsMaxOn (mObjective m X n ω) Θ θ}) atTop (𝓝 0) ∧
    (∀ θh : ℕ → Ω → (Fin p → ℝ), (∀ n ω, (∃ θ ∈ Θ, IsMaxOn (mObjective m X n ω) Θ θ) →
        θh n ω ∈ Θ ∧ IsMaxOn (mObjective m X n ω) Θ (θh n ω)) →
      TendstoInMeasure P θh atTop (fun _ => θ₀)) ∧
    ∃ θh : ℕ → Ω → (Fin p → ℝ), (∀ n, Measurable (θh n)) ∧ (∀ n ω, θh n ω ∈ Θ) ∧
      Tendsto (fun n => P {ω | ¬ IsMaxOn (mObjective m X n ω) Θ (θh n ω)}) atTop (𝓝 0) ∧
      TendstoInMeasure P θh atTop (fun _ => θ₀) :=
  prop_7_2 hΘc hθ₀ (mest_concaveOn hΘc hcv X) (fun n θ hθ => mest_measurable (hm θ hθ) hX n)
    hid fun θ hθ => mest_pointwise hX hst herg (hm θ hθ) (hint θ hθ)

/-- Hayashi, p. 461 (concavity after reparameterisation): suppose the conditions of
Proposition 7.4 hold for `m̃(w_t; λ) = m(w_t; τ⁻¹(λ))` on a convex `Λ` with `λ₀ = τ(θ₀)` interior,
where `τ⁻¹(τ(θ)) = θ` on `Θ`, `Λ = τ(Θ)` and `τ⁻¹` is continuous at `λ₀`. If `λ̂` maximises
`Q̃ₙ` whenever a maximiser exists, then `θ̂ = τ⁻¹(λ̂)` maximises `Qₙ` over `Θ` whenever `λ̂` is a
maximiser, and `θ̂ →p θ₀` (7.2.6). -/
theorem prop_7_4_reparam {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {T : Type*} [MetricSpace T] {p : ℕ} {Θ : Set T} {m : E → T → ℝ} (τ : T → (Fin p → ℝ))
    (τinv : (Fin p → ℝ) → T) (hinv : ∀ θ ∈ Θ, τinv (τ θ) = θ) {θ₀ : T} (hθ₀ : θ₀ ∈ Θ)
    (hcont : ContinuousAt τinv (τ θ₀)) (hΛc : Convex ℝ (τ '' Θ))
    (hl₀ : τ θ₀ ∈ interior (τ '' Θ))
    (hcv : ∀ w, ConcaveOn ℝ (τ '' Θ) fun l => m w (τinv l))
    (hm : ∀ l ∈ τ '' Θ, Measurable fun w => m w (τinv l))
    (hid : ∀ l ∈ τ '' Θ, l ≠ τ θ₀ →
      ∫ ω, m (X 0 ω) (τinv l) ∂P < ∫ ω, m (X 0 ω) (τinv (τ θ₀)) ∂P)
    (hint : ∀ l ∈ τ '' Θ, Integrable (fun ω => m (X 0 ω) (τinv l)) P)
    {lh : ℕ → Ω → (Fin p → ℝ)}
    (hlh : ∀ n ω, (∃ l ∈ τ '' Θ, IsMaxOn (mObjective (fun w l => m w (τinv l)) X n ω)
        (τ '' Θ) l) → lh n ω ∈ τ '' Θ ∧
        IsMaxOn (mObjective (fun w l => m w (τinv l)) X n ω) (τ '' Θ) (lh n ω)) :
    (∀ n ω, lh n ω ∈ τ '' Θ →
      IsMaxOn (mObjective (fun w l => m w (τinv l)) X n ω) (τ '' Θ) (lh n ω) →
      τinv (lh n ω) ∈ Θ ∧ IsMaxOn (mObjective m X n ω) Θ (τinv (lh n ω))) ∧
    TendstoInMeasure P (fun n ω => τinv (lh n ω)) atTop (fun _ => θ₀) := by
  obtain ⟨-, h2, -⟩ := prop_7_4 (m := fun w l => m w (τinv l)) hX hst herg hΛc hl₀ hcv hm hid
    hint
  exact eq_7_2_6 (mObjective m X) Θ τ τinv hinv hθ₀ hcont (h2 lh hlh)

/-- Hansen, Theorems 22.1–22.3 for ergodic stationary data (Hansen notes, p. 765, that the
uniform law extends to time series): let `{w_t}` be ergodic stationary, `ρ(w; θ)` measurable in
`w`, continuous in `θ ∈ Θ` with probability one, `|ρ| ≤ G` with `E G < ∞`, `Θ ⊆ ℝ^p` compact and
`θ₀ ∈ Θ` the unique minimiser of `S(θ) = E ρ(w_t; θ)`. Then every m-estimator
`θ̂ ∈ argmin_Θ Sₙ` satisfies `θ̂ →p θ₀`. -/
theorem mest_consistency_min {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p : ℕ} {Θ : Set (Fin p → ℝ)} {ρ : E → (Fin p → ℝ) → ℝ}
    (hc : ∀ᵐ w ∂(P.map (X 0)), ContinuousOn (ρ w) Θ) {G : E → ℝ}
    (hGi : Integrable (fun ω => G (X 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w)
    (hΘ : IsCompact Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => ρ w θ) {θ₀ : Fin p → ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, ρ (X 0 ω) θ₀ ∂P < ∫ ω, ρ (X 0 ω) θ ∂P)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsMEstimatorMin (mObjective ρ X) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  obtain ⟨-, hunif, hcont⟩ := ulln_ae hX hst herg hΘ hm hc hGi hdom
  exact theorem_22_1 hunif (wellSeparatedMin_of_compact hΘ hcont hθ₀ hid) hθh

/-- **Theorem 22.3** (Hansen, p. 765). If (1) the observations are i.i.d., (2) `ρ(Y, X, θ)` is
continuous in `θ ∈ Θ` with probability one, (3) `|ρ(Y, X, θ)| ≤ G(Y, X)` with `E G < ∞`, (4) `Θ`
is compact and (5) `θ₀` uniquely minimises `S(θ) = E ρ(Y, X, θ)` (with `ρ(·; θ)` measurable),
then every m-estimator satisfies `θ̂ →p θ₀`. A corollary of `mest_consistency_min`. -/
theorem theorem_22_3 {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E}
    (hW : RandomSample P W) {p : ℕ} {Θ : Set (Fin p → ℝ)} {ρ : E → (Fin p → ℝ) → ℝ}
    (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (ρ w) Θ) {G : E → ℝ}
    (hGi : Integrable (fun ω => G (W 0 ω)) P) (hdom : ∀ w, ∀ θ ∈ Θ, |ρ w θ| ≤ G w)
    (hΘ : IsCompact Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => ρ w θ) {θ₀ : Fin p → ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, ρ (W 0 ω) θ₀ ∂P < ∫ ω, ρ (W 0 ω) θ ∂P)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsMEstimatorMin (mObjective ρ W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  exact mest_consistency_min hW.measurable hst herg hc hGi hdom hΘ hm hθ₀ hid hθh

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Identification in NLS and ML (Hayashi §7.2, pp. 462–465; Analytical Exercise 1, p. 501)

The primitive identification conditions for the two M-estimators of Hayashi §7.2.

**Nonlinear least squares.** If `E(y_t | x_t) = φ(x_t; θ₀)`, then for every measurable `h` with
square-integrable `h(x_t)`, `E[(y − h(x))²] = E[(y − E(y|x))²] + E[(E(y|x) − h(x))²]` (7.2.8)
(`eq_7_2_8`; the cross term vanishes by the pull-out property of `condExp`). Hence (7.2.9)
(`eq_7_2_9`) and, under conditional mean identification (7.2.10), `E m(w_t; θ) =
−E[(y_t − φ(x_t; θ))²]` is uniquely maximised at `θ₀` (`eq_7_2_10`); Review Question 7.2.2:
conditional mean identification is also necessary (`review_7_2_2`).

**Maximum likelihood.** `IsCondDensity P W μx ν f₀`: `f₀(y | x)` is the conditional density
(with respect to `ν`) of `y_t` given `x_t`, whose law is `μx` (the data are pairs `w = (y, x)`),
that is `E g(y_t, x_t) = ∫∫ g(y, x) f₀(y | x) dν(y) dμx(x)` for every measurable `g ≥ 0` (7.2.11).
`IsCondDensity` holds when the joint law is a `compProd` (`isCondDensity_of_map_eq`).

* `kl_integral_log_le`: for a positive random variable `r`, `E log r ≤ E r − 1`, strictly unless
  `r = 1` almost surely (from `log u ≤ u − 1`, equality only at `u = 1`).
* `exercise_7_1_a`, `exercise_7_1_b` (strict Jensen for `log`), `exercise_7_1_c` (`E a(w) = 1`
  for the likelihood ratio `a(w) = f(y|x;θ)/f(y|x;θ₀)`), and the **Kullback–Leibler information
  inequality** (7.2.12) (`eq_7_2_12`, = Analytical Exercise 1(d)): `E log f(y|x;θ) <
  E log f(y|x;θ₀)` if `f(y|x;θ) ≠ f(y|x;θ₀)` with positive probability, and `=` otherwise.
* (7.2.13) conditional density identification gives the identification condition of
  Propositions 7.5–7.6 (`eq_7_2_13`); Review Question 7.2.1: it is also necessary
  (`review_7_2_1`).
* The unconditional inequality (remark on p. 465): `kl_unconditional`.

The book's argument for (7.2.12) is strict Jensen; the proof here uses `log u ≤ u − 1`, which
gives the same inequality directly (Exercise 1(b) is also proved).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The elementary inequality -/

/-- For a positive random variable `r` with `E r`, `E log r` finite: `E log r ≤ E r − 1`, and
the inequality is strict when `P(r ≠ 1) > 0`. -/
theorem kl_integral_log_le {P : Measure Ω} [IsProbabilityMeasure P] {r : Ω → ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < r ω) (hri : Integrable r P)
    (hli : Integrable (fun ω => Real.log (r ω)) P) :
    ∫ ω, Real.log (r ω) ∂P ≤ ∫ ω, r ω ∂P - 1 ∧
      (P {ω | r ω ≠ 1} ≠ 0 → ∫ ω, Real.log (r ω) ∂P < ∫ ω, r ω ∂P - 1) := by
  set g : Ω → ℝ := fun ω => r ω - 1 - Real.log (r ω) with hg
  have hgi : Integrable g P := (hri.sub (integrable_const 1)).sub hli
  have hnn : 0 ≤ᵐ[P] g := by
    filter_upwards [hpos] with ω h
    simp only [hg, Pi.zero_apply]
    linarith [Real.log_le_sub_one_of_pos h]
  have heq : ∫ ω, g ω ∂P = ∫ ω, r ω ∂P - 1 - ∫ ω, Real.log (r ω) ∂P := by
    have h1 : ∫ ω, g ω ∂P = ∫ ω, (r ω - 1) ∂P - ∫ ω, Real.log (r ω) ∂P :=
      integral_sub (hri.sub (integrable_const 1)) hli
    have h2 : ∫ ω, (r ω - 1) ∂P = ∫ ω, r ω ∂P - 1 := by
      rw [integral_sub hri (integrable_const 1)]
      simp
    rw [h1, h2]
  refine ⟨?_, fun hne => ?_⟩
  · have := integral_nonneg_of_ae hnn
    linarith
  · have hsupp : 0 < P (Function.support g) := by
      have hnull : P {ω | ¬ 0 < r ω} = 0 := ae_iff.1 hpos
      have hsub : {ω | r ω ≠ 1} ⊆ Function.support g ∪ {ω | ¬ 0 < r ω} := by
        intro ω hω
        by_cases h0 : 0 < r ω
        · left
          simp only [Function.mem_support, hg]
          have := Real.log_lt_sub_one_of_pos h0 hω
          linarith
        · exact Or.inr h0
      have := (measure_mono (μ := P) hsub).trans (measure_union_le _ _)
      rw [hnull, add_zero] at this
      exact lt_of_lt_of_le (pos_iff_ne_zero.2 hne) this
    have := (integral_pos_iff_support_of_nonneg_ae hnn hgi).2 hsupp
    linarith

/-! ### Conditional densities -/

/-- Hayashi, (7.2.11), p. 463: `f₀(y | x)` is the (true) conditional density, with respect to
`ν`, of `y_t` given `x_t`, where `x_t` has law `μx` and `W = (y_t, x_t)`: for every measurable
`g ≥ 0`, `E g(y_t, x_t) = ∫ ∫ g(y, x) f₀(y | x) dν(y) dμx(x)`. -/
def IsCondDensity {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] (P : Measure Ω)
    (W : Ω → Y × X) (μx : Measure X) (ν : Measure Y) (f₀ : Y × X → ℝ) : Prop :=
  ∀ g : Y × X → ℝ≥0∞, Measurable g →
    ∫⁻ ω, g (W ω) ∂P = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f₀ (y, x)) * g (y, x) ∂ν ∂μx

/-- The likelihood ratio `a(w) = f(y | x; θ)/f(y | x; θ₀)` has mean one under the true conditional
density (Hayashi, Analytical Exercise 1(c), p. 501: "the conditional mean of `a(w)` equals 1"),
in `lintegral` form. -/
theorem kl_lintegral_ratio {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Y × X} {μx : Measure X} {ν : Measure Y}
    {f₀ f : Y × X → ℝ} (hcond : IsCondDensity P W μx ν f₀) (hf₀m : Measurable f₀)
    (hfm : Measurable f) (hpos₀ : ∀ w, 0 < f₀ w)
    (hdens₀ : ∀ x, ∫⁻ y, ENNReal.ofReal (f₀ (y, x)) ∂ν = 1)
    (hdens : ∀ x, ∫⁻ y, ENNReal.ofReal (f (y, x)) ∂ν = 1) :
    ∫⁻ ω, ENNReal.ofReal (f (W ω) / f₀ (W ω)) ∂P = 1 := by
  have hμ : μx Set.univ = 1 := by
    have h := hcond (fun _ => 1) measurable_const
    simp only [lintegral_const, measure_univ, mul_one, hdens₀, one_mul] at h
    exact h.symm
  have h := hcond (fun w => ENNReal.ofReal (f w / f₀ w))
    (ENNReal.measurable_ofReal.comp (hfm.div hf₀m))
  rw [h]
  have hin : ∀ x, ∫⁻ y, ENNReal.ofReal (f₀ (y, x)) * ENNReal.ofReal (f (y, x) / f₀ (y, x)) ∂ν
      = 1 := by
    intro x
    rw [← hdens x]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul (hpos₀ _).le, mul_div_cancel₀ _ (hpos₀ _).ne']
  simp only [hin, lintegral_const, hμ, mul_one]

/-- Hayashi, Analytical Exercise 1(a) (p. 501): `a(w) = f(y | x; θ)/f(y | x; θ₀) ≠ 1` with
positive probability iff `f(y | x; θ) ≠ f(y | x; θ₀)` with positive probability. -/
theorem exercise_7_1_a {Y X : Type*} {W : Ω → Y × X} {P : Measure Ω} {f₀ f : Y × X → ℝ}
    (hpos₀ : ∀ w, 0 < f₀ w) :
    P {ω | f (W ω) / f₀ (W ω) ≠ 1} = P {ω | f (W ω) ≠ f₀ (W ω)} := by
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, ne_eq, div_eq_one_iff_eq (hpos₀ _).ne']

/-- Hayashi, Analytical Exercise 1(b) (p. 501), the strict Jensen inequality for the strictly
concave `log`: for a positive, nonconstant random variable `a` (`P(a ≠ E a) > 0`) with `E a`
and `E log a` finite, `E log a < log E a`. -/
theorem exercise_7_1_b {P : Measure Ω} [IsProbabilityMeasure P] {a : Ω → ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < a ω) (hai : Integrable a P)
    (hli : Integrable (fun ω => Real.log (a ω)) P) (hnc : P {ω | a ω ≠ ∫ ω, a ω ∂P} ≠ 0) :
    ∫ ω, Real.log (a ω) ∂P < Real.log (∫ ω, a ω ∂P) := by
  set c := ∫ ω, a ω ∂P with hc
  have hcpos : 0 < c := by
    refine (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun ω h => h.le) hai).2 ?_
    have hnull : P {ω | ¬ 0 < a ω} = 0 := ae_iff.1 hpos
    have hsub : (Set.univ : Set Ω) ⊆ Function.support a ∪ {ω | ¬ 0 < a ω} := by
      intro ω _
      by_cases h : 0 < a ω
      · exact Or.inl h.ne'
      · exact Or.inr h
    have := (measure_mono (μ := P) hsub).trans (measure_union_le _ _)
    rw [hnull, add_zero, measure_univ] at this
    exact lt_of_lt_of_le one_pos this
  have hr := kl_integral_log_le (r := fun ω => a ω / c)
    (hpos.mono fun ω h => div_pos h hcpos) (hai.div_const c)
    (by
      refine (hli.sub (integrable_const (Real.log c))).congr ?_
      filter_upwards [hpos] with ω h
      simp only [Pi.sub_apply, Real.log_div h.ne' hcpos.ne'])
  have hmean : ∫ ω, a ω / c ∂P = 1 := by
    rw [integral_div, ← hc, div_self hcpos.ne']
  have hne : P {ω | a ω / c ≠ 1} ≠ 0 := by
    have e : {ω | a ω / c ≠ 1} = {ω | a ω ≠ c} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ne_eq, div_eq_one_iff_eq hcpos.ne']
    rw [e]
    exact hnc
  have hlt := hr.2 hne
  rw [hmean, sub_self] at hlt
  have hlog : ∫ ω, Real.log (a ω / c) ∂P = ∫ ω, Real.log (a ω) ∂P - Real.log c := by
    have h1 : ∫ ω, (Real.log (a ω) - Real.log c) ∂P = ∫ ω, Real.log (a ω) ∂P - Real.log c := by
      rw [integral_sub hli (integrable_const _)]
      simp
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hpos] with ω h
    simp only [Real.log_div h.ne' hcpos.ne']
  rw [hlog] at hlt
  linarith

/-- Hayashi, Analytical Exercise 1(c) (p. 501): `E a(w) = 1` for the likelihood ratio
`a(w) = f(y | x; θ)/f(y | x; θ₀)` under the true conditional density. -/
theorem exercise_7_1_c {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Y × X} (hW : Measurable W)
    {μx : Measure X} {ν : Measure Y} {f₀ f : Y × X → ℝ} (hcond : IsCondDensity P W μx ν f₀)
    (hf₀m : Measurable f₀) (hfm : Measurable f) (hpos₀ : ∀ w, 0 < f₀ w) (hpos : ∀ w, 0 < f w)
    (hdens₀ : ∀ x, ∫⁻ y, ENNReal.ofReal (f₀ (y, x)) ∂ν = 1)
    (hdens : ∀ x, ∫⁻ y, ENNReal.ofReal (f (y, x)) ∂ν = 1) :
    Integrable (fun ω => f (W ω) / f₀ (W ω)) P ∧ ∫ ω, f (W ω) / f₀ (W ω) ∂P = 1 := by
  have hl := kl_lintegral_ratio hcond hf₀m hfm hpos₀ hdens₀ hdens
  have hnn : 0 ≤ᵐ[P] fun ω => f (W ω) / f₀ (W ω) :=
    ae_of_all _ fun ω => (div_pos (hpos _) (hpos₀ _)).le
  have hmeas : AEStronglyMeasurable (fun ω => f (W ω) / f₀ (W ω)) P :=
    ((hfm.div hf₀m).comp hW).aestronglyMeasurable
  have hint : Integrable (fun ω => f (W ω) / f₀ (W ω)) P :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).2 (by rw [hl]; exact ENNReal.one_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, hl, ENNReal.toReal_one]

/-- **The Kullback–Leibler information inequality** (Hayashi, (7.2.12), p. 463, and Analytical
Exercise 1(d), p. 501). Let `f(y | x; θ)` be a family of positive conditional densities with
respect to `ν`, `f(y | x; θ₀)` the true conditional density of `y_t` given `x_t`, and let
`E log f(y_t | x_t; θ)` and `E log f(y_t | x_t; θ₀)` be finite. Then
`E log f(y_t | x_t; θ) < E log f(y_t | x_t; θ₀)` if `f(y_t | x_t; θ) ≠ f(y_t | x_t; θ₀)` with
positive probability, and `E log f(y_t | x_t; θ) = E log f(y_t | x_t; θ₀)` otherwise. -/
theorem eq_7_2_12 {Y X T : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Y × X} (hW : Measurable W)
    {μx : Measure X} {ν : Measure Y} {f : T → Y × X → ℝ} {θ₀ θ : T}
    (hcond : IsCondDensity P W μx ν (f θ₀)) (hf₀m : Measurable (f θ₀)) (hfm : Measurable (f θ))
    (hpos₀ : ∀ w, 0 < f θ₀ w) (hpos : ∀ w, 0 < f θ w)
    (hdens₀ : ∀ x, ∫⁻ y, ENNReal.ofReal (f θ₀ (y, x)) ∂ν = 1)
    (hdens : ∀ x, ∫⁻ y, ENNReal.ofReal (f θ (y, x)) ∂ν = 1)
    (hint₀ : Integrable (fun ω => Real.log (f θ₀ (W ω))) P)
    (hint : Integrable (fun ω => Real.log (f θ (W ω))) P) :
    (P {ω | f θ (W ω) ≠ f θ₀ (W ω)} ≠ 0 →
      ∫ ω, Real.log (f θ (W ω)) ∂P < ∫ ω, Real.log (f θ₀ (W ω)) ∂P) ∧
    (P {ω | f θ (W ω) ≠ f θ₀ (W ω)} = 0 →
      ∫ ω, Real.log (f θ (W ω)) ∂P = ∫ ω, Real.log (f θ₀ (W ω)) ∂P) := by
  refine ⟨fun hne => ?_, fun h0 => ?_⟩
  · obtain ⟨hri, hmean⟩ := exercise_7_1_c hW hcond hf₀m hfm hpos₀ hpos hdens₀ hdens
    have hli : Integrable (fun ω => Real.log (f θ (W ω) / f θ₀ (W ω))) P :=
      (hint.sub hint₀).congr (ae_of_all _ fun ω => by
        simp only [Pi.sub_apply, Real.log_div (hpos _).ne' (hpos₀ _).ne'])
    have hk := (kl_integral_log_le (ae_of_all _ fun ω => div_pos (hpos _) (hpos₀ _)) hri hli).2
      (by rw [exercise_7_1_a hpos₀]; exact hne)
    rw [hmean, sub_self] at hk
    have e : ∫ ω, Real.log (f θ (W ω) / f θ₀ (W ω)) ∂P =
        ∫ ω, Real.log (f θ (W ω)) ∂P - ∫ ω, Real.log (f θ₀ (W ω)) ∂P := by
      rw [← integral_sub hint hint₀]
      exact integral_congr_ae (ae_of_all _ fun ω => by
        simp only [Real.log_div (hpos _).ne' (hpos₀ _).ne'])
    rw [e] at hk
    linarith
  · refine integral_congr_ae ?_
    have : ∀ᵐ ω ∂P, f θ (W ω) = f θ₀ (W ω) := by
      rw [ae_iff]
      simpa only [Set.mem_ofPred_eq, ne_eq] using h0
    filter_upwards [this] with ω h
    rw [h]

/-- Hayashi, (7.2.13), p. 463 (conditional density identification): if
`f(y_t | x_t; θ) ≠ f(y_t | x_t; θ₀)` with positive probability for all `θ ≠ θ₀` in `Θ`, then
`E log f(y_t | x_t; θ)` is uniquely maximised on `Θ` at `θ₀` (the identification condition (a)
of Propositions 7.5 and 7.6). -/
theorem eq_7_2_13 {Y X T : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Y × X} (hW : Measurable W)
    {μx : Measure X} {ν : Measure Y} {f : T → Y × X → ℝ} {Θ : Set T} {θ₀ : T}
    (hcond : IsCondDensity P W μx ν (f θ₀)) (hfm : ∀ θ, Measurable (f θ))
    (hpos : ∀ θ w, 0 < f θ w) (hdens : ∀ θ x, ∫⁻ y, ENNReal.ofReal (f θ (y, x)) ∂ν = 1)
    (hint : ∀ θ ∈ Θ, Integrable (fun ω => Real.log (f θ (W ω))) P) (hθ₀ : θ₀ ∈ Θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | f θ (W ω) ≠ f θ₀ (W ω)} ≠ 0) :
    ∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, Real.log (f θ (W ω)) ∂P < ∫ ω, Real.log (f θ₀ (W ω)) ∂P :=
  fun θ hθ hne => (eq_7_2_12 hW hcond (hfm θ₀) (hfm θ) (hpos θ₀) (hpos θ) (hdens θ₀) (hdens θ)
    (hint θ₀ hθ₀) (hint θ hθ)).1 (hid θ hθ hne)

/-- Hayashi, Review Question 7.2.1 (p. 468), necessity of density identification: if
`E log f(y_t | x_t; θ)` is uniquely maximised at `θ₀` on `Θ`, then `f(y_t | x_t; θ) ≠
f(y_t | x_t; θ₀)` with positive probability for every `θ ≠ θ₀` in `Θ` (otherwise
`E log f(·; θ₁) = E log f(·; θ₀)`). The question's text says "conditional mean identification";
its title and hint concern density identification. -/
theorem review_7_2_1 {Y X T : Type*} {P : Measure Ω} {W : Ω → Y × X} {f : T → Y × X → ℝ}
    {Θ : Set T} {θ₀ : T}
    (hmax : ∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, Real.log (f θ (W ω)) ∂P < ∫ ω, Real.log (f θ₀ (W ω)) ∂P) :
    ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | f θ (W ω) ≠ f θ₀ (W ω)} ≠ 0 := by
  intro θ hθ hne h0
  have hae : ∀ᵐ ω ∂P, f θ (W ω) = f θ₀ (W ω) := by
    rw [ae_iff]
    simpa only [Set.mem_ofPred_eq, ne_eq] using h0
  have heq : ∫ ω, Real.log (f θ (W ω)) ∂P = ∫ ω, Real.log (f θ₀ (W ω)) ∂P :=
    integral_congr_ae (hae.mono fun ω h => by simp only [h])
  exact lt_irrefl _ (heq ▸ hmax θ hθ hne)

/-- Hayashi, p. 465 (first remark): the Kullback–Leibler inequality for unconditional densities:
if `f₀` is the density of `w_t` with respect to `ν` and `f` is another positive density, then
`E log f(w_t) < E log f₀(w_t)` when `f(w_t) ≠ f₀(w_t)` with positive probability. -/
theorem kl_unconditional {Y : Type*} [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → Y} (hW : Measurable W) {ν : Measure Y} {f₀ f : Y → ℝ}
    (hdensity : ∀ g : Y → ℝ≥0∞, Measurable g →
      ∫⁻ ω, g (W ω) ∂P = ∫⁻ y, ENNReal.ofReal (f₀ y) * g y ∂ν)
    (hf₀m : Measurable f₀) (hfm : Measurable f) (hpos₀ : ∀ y, 0 < f₀ y) (hpos : ∀ y, 0 < f y)
    (hdens₀ : ∫⁻ y, ENNReal.ofReal (f₀ y) ∂ν = 1) (hdens : ∫⁻ y, ENNReal.ofReal (f y) ∂ν = 1)
    (hint₀ : Integrable (fun ω => Real.log (f₀ (W ω))) P)
    (hint : Integrable (fun ω => Real.log (f (W ω))) P)
    (hne : P {ω | f (W ω) ≠ f₀ (W ω)} ≠ 0) :
    ∫ ω, Real.log (f (W ω)) ∂P < ∫ ω, Real.log (f₀ (W ω)) ∂P := by
  have hcond : IsCondDensity P (fun ω => (W ω, ())) (Measure.dirac ()) ν
      (fun w : Y × Unit => f₀ w.1) := by
    intro g hg
    rw [hdensity (fun y => g (y, ())) (hg.comp (measurable_id.prodMk measurable_const)),
      lintegral_dirac]
  have h := eq_7_2_12 (f := fun b : Bool => fun w : Y × Unit => if b then f₀ w.1 else f w.1)
    (θ₀ := true) (θ := false) (hW.prodMk measurable_const) hcond (hf₀m.comp measurable_fst)
    (hfm.comp measurable_fst) (fun w => hpos₀ _) (fun w => hpos _) (fun _ => hdens₀)
    (fun _ => hdens) hint₀ hint
  exact h.1 hne

/-! ### Nonlinear least squares -/

/-- Hayashi, (7.2.8), p. 462 (= (2.9.4)): if `E(y | x) = m(x)` and `y`, `m(x)`, `h(x)` are square
integrable, then `E[(y − h(x))²] = E[(y − m(x))²] + E[(m(x) − h(x))²]`. -/
theorem eq_7_2_8 {Xs : Type*} [mX : MeasurableSpace Xs] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : Ω → ℝ} {x : Ω → Xs} (hx : Measurable x) {m h : Xs → ℝ} (hm : Measurable m)
    (hh : Measurable h) (hcm : P[y | MeasurableSpace.comap x mX] =ᵐ[P] fun ω => m (x ω))
    (hy : MemLp y 2 P) (hmL : MemLp (fun ω => m (x ω)) 2 P)
    (hhL : MemLp (fun ω => h (x ω)) 2 P) :
    ∫ ω, (y ω - h (x ω)) ^ 2 ∂P =
      ∫ ω, (y ω - m (x ω)) ^ 2 ∂P + ∫ ω, (m (x ω) - h (x ω)) ^ 2 ∂P := by
  set g : Ω → ℝ := fun ω => m (x ω) - h (x ω) with hg
  have hgL : MemLp g 2 P := hmL.sub hhL
  have hgm : StronglyMeasurable[MeasurableSpace.comap x mX] g :=
    ((hm.sub hh).comp (comap_measurable x)).stronglyMeasurable
  have hle : MeasurableSpace.comap x mX ≤ ‹MeasurableSpace Ω› := hx.comap_le
  have hgy : Integrable (fun ω => g ω * y ω) P := hgL.integrable_mul hy
  have hgm' : Integrable (fun ω => g ω * m (x ω)) P := hgL.integrable_mul hmL
  -- `E[g y] = E[g m(x)]`
  have hcross : ∫ ω, g ω * y ω ∂P = ∫ ω, g ω * m (x ω) ∂P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left hgm hgy (hy.integrable one_le_two)
    have h2 : ∫ ω, (P[g * y | MeasurableSpace.comap x mX]) ω ∂P = ∫ ω, (g * y) ω ∂P :=
      integral_condExp hle
    rw [← show ∫ ω, (g * y) ω ∂P = ∫ ω, g ω * y ω ∂P from rfl, ← h2]
    refine integral_congr_ae ?_
    filter_upwards [h1, hcm] with ω h1ω hcmω
    rw [h1ω, Pi.mul_apply, hcmω]
  have hyL : MemLp (fun ω => y ω - m (x ω)) 2 P := hy.sub hmL
  have hi1 : Integrable (fun ω => (y ω - m (x ω)) ^ 2) P := hyL.integrable_sq
  have hi2 : Integrable (fun ω => g ω ^ 2) P := hgL.integrable_sq
  have hi3 : Integrable (fun ω => (y ω - m (x ω)) * g ω) P := by
    have := hgy.sub hgm'
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  have hexp : (fun ω => (y ω - h (x ω)) ^ 2) =
      fun ω => (y ω - m (x ω)) ^ 2 + 2 * ((y ω - m (x ω)) * g ω) + g ω ^ 2 := by
    funext ω
    simp only [hg]
    ring
  have hzero : ∫ ω, (y ω - m (x ω)) * g ω ∂P = 0 := by
    have e : (fun ω => (y ω - m (x ω)) * g ω) = fun ω => g ω * y ω - g ω * m (x ω) := by
      funext ω
      ring
    rw [e, integral_sub hgy hgm', hcross, sub_self]
  have hA : ∫ ω, ((y ω - m (x ω)) ^ 2 + 2 * ((y ω - m (x ω)) * g ω) + g ω ^ 2) ∂P =
      ∫ ω, ((y ω - m (x ω)) ^ 2 + 2 * ((y ω - m (x ω)) * g ω)) ∂P + ∫ ω, g ω ^ 2 ∂P :=
    integral_add (hi1.add (hi3.const_mul 2)) hi2
  have hB : ∫ ω, ((y ω - m (x ω)) ^ 2 + 2 * ((y ω - m (x ω)) * g ω)) ∂P =
      ∫ ω, (y ω - m (x ω)) ^ 2 ∂P + ∫ ω, 2 * ((y ω - m (x ω)) * g ω) ∂P :=
    integral_add hi1 (hi3.const_mul 2)
  rw [hexp, hA, hB, integral_const_mul, hzero, mul_zero, add_zero]

/-- Hayashi, (7.2.9), p. 463: with `E(y_t | x_t) = φ(x_t; θ₀)`,
`E[(y_t − φ(x_t; θ))²] > E[(y_t − φ(x_t; θ₀))²]` if `φ(x_t; θ) ≠ φ(x_t; θ₀)` with positive
probability, and `=` if `φ(x_t; θ) = φ(x_t; θ₀)` almost surely. -/
theorem eq_7_2_9 {Xs T : Type*} [mX : MeasurableSpace Xs] {P : Measure Ω}
    [IsProbabilityMeasure P] {y : Ω → ℝ} {x : Ω → Xs} (hx : Measurable x) {φ : Xs → T → ℝ}
    {θ₀ θ : T} (hφ₀ : Measurable fun z => φ z θ₀) (hφ : Measurable fun z => φ z θ)
    (hcm : P[y | MeasurableSpace.comap x mX] =ᵐ[P] fun ω => φ (x ω) θ₀) (hy : MemLp y 2 P)
    (hL₀ : MemLp (fun ω => φ (x ω) θ₀) 2 P) (hL : MemLp (fun ω => φ (x ω) θ) 2 P) :
    (P {ω | φ (x ω) θ ≠ φ (x ω) θ₀} ≠ 0 →
      ∫ ω, (y ω - φ (x ω) θ₀) ^ 2 ∂P < ∫ ω, (y ω - φ (x ω) θ) ^ 2 ∂P) ∧
    (P {ω | φ (x ω) θ ≠ φ (x ω) θ₀} = 0 →
      ∫ ω, (y ω - φ (x ω) θ) ^ 2 ∂P = ∫ ω, (y ω - φ (x ω) θ₀) ^ 2 ∂P) := by
  have h8 := eq_7_2_8 hx hφ₀ hφ hcm hy hL₀ hL
  set d : Ω → ℝ := fun ω => (φ (x ω) θ₀ - φ (x ω) θ) ^ 2 with hd
  have hdi : Integrable d P := (hL₀.sub hL).integrable_sq
  have hsupp : Function.support d = {ω | φ (x ω) θ ≠ φ (x ω) θ₀} := by
    ext ω
    simp only [Function.mem_support, hd, ne_eq, pow_eq_zero_iff two_ne_zero, sub_eq_zero,
      Set.mem_ofPred_eq]
    exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩
  refine ⟨fun hne => ?_, fun h0 => ?_⟩
  · have := (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _) hdi).2
      (by rw [hsupp]; exact pos_iff_ne_zero.2 hne)
    rw [h8]
    linarith
  · have : ∫ ω, d ω ∂P = 0 := by
      refine integral_eq_zero_of_ae ?_
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun ω hω => ?_) h0
      have : d ω ≠ 0 := hω
      rwa [← Function.mem_support, hsupp] at this
    rw [h8]
    simp only [hd] at this
    rw [this, add_zero]

/-- Hayashi, (7.2.10), p. 463 (conditional mean identification): if `E(y_t | x_t) = φ(x_t; θ₀)`
and `φ(x_t; θ) ≠ φ(x_t; θ₀)` with positive probability for all `θ ≠ θ₀` in `Θ`, then
`E m(w_t; θ) = −E[(y_t − φ(x_t; θ))²]` is uniquely maximised on `Θ` at `θ₀`. -/
theorem eq_7_2_10 {Xs T : Type*} [mX : MeasurableSpace Xs] {P : Measure Ω}
    [IsProbabilityMeasure P] {y : Ω → ℝ} {x : Ω → Xs} (hx : Measurable x) {φ : Xs → T → ℝ}
    {Θ : Set T} {θ₀ : T} (hφm : ∀ θ, Measurable fun z => φ z θ)
    (hcm : P[y | MeasurableSpace.comap x mX] =ᵐ[P] fun ω => φ (x ω) θ₀) (hy : MemLp y 2 P)
    (hL : ∀ θ, MemLp (fun ω => φ (x ω) θ) 2 P)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | φ (x ω) θ ≠ φ (x ω) θ₀} ≠ 0) :
    ∀ θ ∈ Θ, θ ≠ θ₀ → -∫ ω, (y ω - φ (x ω) θ) ^ 2 ∂P < -∫ ω, (y ω - φ (x ω) θ₀) ^ 2 ∂P :=
  fun θ hθ hne => neg_lt_neg ((eq_7_2_9 hx (hφm θ₀) (hφm θ) hcm hy (hL θ₀) (hL θ)).1
    (hid θ hθ hne))

/-- Hayashi, Review Question 7.2.2 (p. 468): conditional mean identification (7.2.10) is
necessary as well as sufficient for identification in NLS. -/
theorem review_7_2_2 {Xs T : Type*} [mX : MeasurableSpace Xs] {P : Measure Ω}
    [IsProbabilityMeasure P] {y : Ω → ℝ} {x : Ω → Xs} (hx : Measurable x) {φ : Xs → T → ℝ}
    {Θ : Set T} {θ₀ : T} (hφm : ∀ θ, Measurable fun z => φ z θ)
    (hcm : P[y | MeasurableSpace.comap x mX] =ᵐ[P] fun ω => φ (x ω) θ₀) (hy : MemLp y 2 P)
    (hL : ∀ θ, MemLp (fun ω => φ (x ω) θ) 2 P) :
    (∀ θ ∈ Θ, θ ≠ θ₀ → ∫ ω, (y ω - φ (x ω) θ₀) ^ 2 ∂P < ∫ ω, (y ω - φ (x ω) θ) ^ 2 ∂P) ↔
      ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | φ (x ω) θ ≠ φ (x ω) θ₀} ≠ 0 := by
  constructor
  · intro H θ hθ hne h0
    have := (eq_7_2_9 hx (hφm θ₀) (hφm θ) hcm hy (hL θ₀) (hL θ)).2 h0
    exact lt_irrefl _ (this ▸ H θ hθ hne)
  · intro H θ hθ hne
    exact (eq_7_2_9 hx (hφm θ₀) (hφm θ) hcm hy (hL θ₀) (hL θ)).1 (H θ hθ hne)

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency of conditional ML (Hayashi §7.2, pp. 463–465)

Propositions 7.3 and 7.4 specialised to the conditional ML estimator
`θ̂ = argmax_Θ (1/n) Σ log f(y_t | x_t; θ)` of an ergodic stationary process `{y_t, x_t}` whose
conditional density is `f(y | x; θ₀)` (`IsCondDensity`), with the identification condition
replaced by conditional density identification through the Kullback–Leibler inequality.

* `prop_7_5` (**Proposition 7.5**, compact parameter space) and `prop_7_6`
  (**Proposition 7.6**, concave log likelihood). As in Hayashi's footnote 8, the densities are
  positive on `Θ`. The log likelihood is derived under the i.i.d. assumption but the data need
  only be ergodic stationary (the "quasi-ML" remark, p. 465).
* `review_7_2_5` (Review Question 7.2.5, quasi-ML): with i.i.d. data and `θ₀ ∉ Θ` allowed, the
  QML estimator converges to the unique maximiser `θ*` of `E log f(y_t | x_t; θ)`.
* Non-vacuity: a Bernoulli model with i.i.d. coin tosses (`mlb_density`, `mlb_law`) satisfies all
  hypotheses of Proposition 7.5 on `Θ = [1/4, 3/4]` (`mlb_prop_7_5`) and of Proposition 7.6 on
  `Θ = (0, 1)` (`mlb_prop_7_6`).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.ErgodicStationary Econometrics.Asymptotics
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Proposition 7.5** (consistency of conditional ML with compact parameter space; Hayashi,
p. 464). Let `{y_t, x_t}` be ergodic stationary with conditional density `f(y_t | x_t; θ₀)`
(positive on `Θ`, a density for every `θ ∈ Θ`), and let the model be correctly specified,
`θ₀ ∈ Θ`. Suppose (i) `Θ ⊆ ℝ^p` is compact, (ii) `f(y_t | x_t; θ)` is continuous in `θ`,
(iii) measurable in `(y_t, x_t)`, (a) `P[f(y_t | x_t; θ) ≠ f(y_t | x_t; θ₀)] > 0` for all
`θ ≠ θ₀` in `Θ`, and (b) `E sup_Θ |log f(y_t | x_t; θ)| < ∞` (envelope form). Then a measurable
conditional ML estimator exists and every conditional ML estimator satisfies `θ̂ →p θ₀`. -/
theorem prop_7_5 {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → Y × X} (hW : ∀ t, Measurable (W t))
    (hst : IsStrictlyStationary P W) (herg : IsErgodicProc P W) {μx : Measure X}
    {ν : Measure Y} {p : ℕ} {Θ : Set (Fin p → ℝ)} {f : Y × X → (Fin p → ℝ) → ℝ}
    {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ Θ) (hcond : IsCondDensity P (W 0) μx ν fun w => f w θ₀)
    (hpos : ∀ w, ∀ θ ∈ Θ, 0 < f w θ)
    (hdens : ∀ θ ∈ Θ, ∀ x, ∫⁻ y, ENNReal.ofReal (f (y, x) θ) ∂ν = 1)
    (hΘ : IsCompact Θ) (hc : ∀ w, ContinuousOn (f w) Θ)
    (hm : ∀ θ ∈ Θ, Measurable fun w => f w θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | f (W 0 ω) θ ≠ f (W 0 ω) θ₀} ≠ 0)
    {d : Y × X → ℝ} (hdi : Integrable (fun ω => d (W 0 ω)) P)
    (hdom : ∀ w, ∀ θ ∈ Θ, |Real.log (f w θ)| ≤ d w) :
    (∃ θh : ℕ → Ω → (Fin p → ℝ), (∀ n, Measurable (θh n)) ∧
        IsExtremumEstimator (mObjective (fun w θ => Real.log (f w θ)) W) Θ θh) ∧
      ∀ θh : ℕ → Ω → (Fin p → ℝ),
        IsExtremumEstimator (mObjective (fun w θ => Real.log (f w θ)) W) Θ θh →
        TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  have hint : ∀ θ ∈ Θ, Integrable (fun ω => Real.log (f (W 0 ω) θ)) P := fun θ hθ =>
    Integrable.mono' hdi (((hm θ hθ).log).comp (hW 0)).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hdom _ θ hθ)
  refine prop_7_3 hW hst herg hΘ (fun w => (hc w).log fun θ hθ => (hpos w θ hθ).ne')
    (fun θ hθ => (hm θ hθ).log) hθ₀ (fun θ hθ hne => ?_) hdi hdom
  exact (eq_7_2_12 (f := fun θ w => f w θ) (hW 0) hcond (hm θ₀ hθ₀) (hm θ hθ)
    (fun w => hpos w θ₀ hθ₀) (fun w => hpos w θ hθ) (hdens θ₀ hθ₀) (hdens θ hθ) (hint θ₀ hθ₀)
    (hint θ hθ)).1 (hid θ hθ hne)

/-- **Proposition 7.6** (consistency of conditional ML without compactness; Hayashi, p. 464).
Let `{y_t, x_t}` be ergodic stationary with conditional density `f(y_t | x_t; θ₀)` (positive on
`Θ`, a density for every `θ ∈ Θ`). Suppose (i) `θ₀` is an interior point of a convex
`Θ ⊆ ℝ^p`, (ii) `log f(y_t | x_t; θ)` is concave in `θ`, (iii) measurable in `(y_t, x_t)`,
(a) `P[f(y_t | x_t; θ) ≠ f(y_t | x_t; θ₀)] > 0` for all `θ ≠ θ₀` in `Θ`, and (b)
`E|log f(y_t | x_t; θ)| < ∞` for all `θ ∈ Θ`. Then the conditional ML estimator exists with
probability approaching one and is consistent (and a measurable version exists). -/
theorem prop_7_6 {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → Y × X} (hW : ∀ t, Measurable (W t))
    (hst : IsStrictlyStationary P W) (herg : IsErgodicProc P W) {μx : Measure X}
    {ν : Measure Y} {p : ℕ} {Θ : Set (Fin p → ℝ)} {f : Y × X → (Fin p → ℝ) → ℝ}
    {θ₀ : Fin p → ℝ} (hcond : IsCondDensity P (W 0) μx ν fun w => f w θ₀)
    (hpos : ∀ w, ∀ θ ∈ Θ, 0 < f w θ)
    (hdens : ∀ θ ∈ Θ, ∀ x, ∫⁻ y, ENNReal.ofReal (f (y, x) θ) ∂ν = 1)
    (hΘc : Convex ℝ Θ) (hθ₀ : θ₀ ∈ interior Θ)
    (hcv : ∀ w, ConcaveOn ℝ Θ fun θ => Real.log (f w θ))
    (hm : ∀ θ ∈ Θ, Measurable fun w => f w θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | f (W 0 ω) θ ≠ f (W 0 ω) θ₀} ≠ 0)
    (hint : ∀ θ ∈ Θ, Integrable (fun ω => Real.log (f (W 0 ω) θ)) P) :
    Tendsto (fun n => P {ω | ¬ ∃ θ ∈ Θ,
      IsMaxOn (mObjective (fun w θ => Real.log (f w θ)) W n ω) Θ θ}) atTop (𝓝 0) ∧
    (∀ θh : ℕ → Ω → (Fin p → ℝ), (∀ n ω, (∃ θ ∈ Θ,
        IsMaxOn (mObjective (fun w θ => Real.log (f w θ)) W n ω) Θ θ) →
        θh n ω ∈ Θ ∧ IsMaxOn (mObjective (fun w θ => Real.log (f w θ)) W n ω) Θ (θh n ω)) →
      TendstoInMeasure P θh atTop (fun _ => θ₀)) ∧
    ∃ θh : ℕ → Ω → (Fin p → ℝ), (∀ n, Measurable (θh n)) ∧ (∀ n ω, θh n ω ∈ Θ) ∧
      Tendsto (fun n => P {ω | ¬ IsMaxOn (mObjective (fun w θ => Real.log (f w θ)) W n ω) Θ
        (θh n ω)}) atTop (𝓝 0) ∧
      TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  have hθ₀Θ : θ₀ ∈ Θ := interior_subset hθ₀
  refine prop_7_4 hW hst herg hΘc hθ₀ hcv (fun θ hθ => (hm θ hθ).log) (fun θ hθ hne => ?_) hint
  exact (eq_7_2_12 (f := fun θ w => f w θ) (hW 0) hcond (hm θ₀ hθ₀Θ) (hm θ hθ)
    (fun w => hpos w θ₀ hθ₀Θ) (fun w => hpos w θ hθ) (hdens θ₀ hθ₀Θ) (hdens θ hθ)
    (hint θ₀ hθ₀Θ) (hint θ hθ)).1 (hid θ hθ hne)

/-- Hayashi, Review Question 7.2.5 (quasi-ML, p. 469): with i.i.d. data, a compact `Θ` that need
not contain the true parameter, `log f` continuous in `θ`, measurable, dominated, and a unique
maximiser `θ*` of `E log f(y_t | x_t; θ)` on `Θ`, the QML estimator satisfies `θ̂ →p θ*`
("in Propositions 7.1–7.4, `θ₀` does not need to be the true parameter"). -/
theorem review_7_2_5 {E : Type*} [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → E} (hW : RandomSample P W) {p : ℕ} {Θ : Set (Fin p → ℝ)}
    {f : E → (Fin p → ℝ) → ℝ} (hΘ : IsCompact Θ)
    (hc : ∀ w, ContinuousOn (fun θ => Real.log (f w θ)) Θ)
    (hm : ∀ θ ∈ Θ, Measurable fun w => Real.log (f w θ)) {θs : Fin p → ℝ} (hθs : θs ∈ Θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θs →
      ∫ ω, Real.log (f (W 0 ω) θ) ∂P < ∫ ω, Real.log (f (W 0 ω) θs) ∂P)
    {d : E → ℝ} (hdi : Integrable (fun ω => d (W 0 ω)) P)
    (hdom : ∀ w, ∀ θ ∈ Θ, |Real.log (f w θ)| ≤ d w) {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (mObjective (fun w θ => Real.log (f w θ)) W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θs) := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  exact (prop_7_3 hW.measurable hst herg hΘ hc hm hθs hid hdi hdom).2 θh hθh

/-! ### Non-vacuity: a Bernoulli model -/

/-- The Bernoulli conditional density `f(y | x; θ) = θ` for `y = 1`, `1 − θ` for `y = 0`
(no regressors: `x ∈ Unit`; `θ ∈ ℝ¹`). -/
noncomputable def mlbDensity (w : Bool × Unit) (θ : Fin 1 → ℝ) : ℝ :=
  if w.1 then θ 0 else 1 - θ 0

/-- The law of one fair coin toss `(y, x)`, `P(y = 1) = P(y = 0) = 1/2`. -/
noncomputable def mlbLaw : Measure (Bool × Unit) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (true, ()) + (1 / 2 : ℝ≥0∞) • Measure.dirac (false, ())

/-- The true parameter `θ₀ = 1/2`. -/
noncomputable def mlbθ₀ : Fin 1 → ℝ := fun _ => 1 / 2

/-- The fair-coin law is a probability measure. -/
theorem mlb_isProbabilityMeasure : IsProbabilityMeasure mlbLaw := by
  constructor
  simp only [mlbLaw, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.add_halves]

/-- Every `f(·; θ)` with `θ ∈ [0, 1]` is a probability density with respect to counting
measure. -/
theorem mlb_density {θ : Fin 1 → ℝ} (h0 : 0 ≤ θ 0) (h1 : θ 0 ≤ 1) (x : Unit) :
    ∫⁻ y, ENNReal.ofReal (mlbDensity (y, x) θ) ∂Measure.count = 1 := by
  rw [lintegral_fintype]
  simp only [mlbDensity, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true,
    Measure.count_singleton, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

/-- The coin toss has conditional density `f(y | x; 1/2)` (`IsCondDensity`). -/
theorem mlb_law {P : Measure Ω} {W : Ω → Bool × Unit} (hW : Measurable W)
    (hlaw : P.map W = mlbLaw) :
    IsCondDensity P W (Measure.dirac ()) Measure.count fun w => mlbDensity w mlbθ₀ := by
  intro g hg
  have h1 : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have h2 : ENNReal.ofReal (1 - 1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, h1]
  rw [← lintegral_map hg hW, hlaw, lintegral_dirac, mlbLaw, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    lintegral_fintype]
  simp only [mlbDensity, mlbθ₀, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true,
    Measure.count_singleton, mul_one, smul_eq_mul, h1, h2]

/-- In the Bernoulli model, `f(y | x; θ) ≠ f(y | x; θ₀)` at every data point when `θ ≠ θ₀`. -/
theorem mlb_ne {θ : Fin 1 → ℝ} (hne : θ ≠ mlbθ₀) (w : Bool × Unit) :
    mlbDensity w θ ≠ mlbDensity w mlbθ₀ := by
  have h : θ 0 ≠ 1 / 2 := fun h => hne (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  unfold mlbDensity mlbθ₀
  split_ifs
  · exact h
  · intro e
    exact h (by linarith)

/-- Non-vacuity of Proposition 7.5: i.i.d. fair coin tosses and the Bernoulli likelihood on
the compact `Θ = [1/4, 3/4]` satisfy all its hypotheses, so the ML estimator is consistent. -/
theorem mlb_prop_7_5 :
    ∃ (P : Measure (ℕ → Bool × Unit)) (W : ℕ → (ℕ → Bool × Unit) → Bool × Unit),
      IsProbabilityMeasure P ∧ RandomSample P W ∧
      ∀ θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ),
        IsExtremumEstimator (mObjective (fun w θ => Real.log (mlbDensity w θ)) W)
          (Set.univ.pi fun _ => Set.Icc (1 / 4) (3 / 4)) θh →
        TendstoInMeasure P θh atTop (fun _ => mlbθ₀) := by
  have := mlb_isProbabilityMeasure
  obtain ⟨hrs, hsf⟩ := randomSample_coord mlbLaw
  set P := Measure.infinitePi fun _ : ℕ => mlbLaw
  set W : ℕ → (ℕ → Bool × Unit) → Bool × Unit := fun i ω => ω i
  refine ⟨P, W, inferInstance, hrs, fun θh hθh => ?_⟩
  obtain ⟨hst, herg⟩ := erg_randomSample hrs
  set Θ : Set (Fin 1 → ℝ) := Set.univ.pi fun _ => Set.Icc (1 / 4) (3 / 4) with hΘ
  have hmem : ∀ θ ∈ Θ, 1 / 4 ≤ θ 0 ∧ θ 0 ≤ 3 / 4 := fun θ hθ => hθ 0 (Set.mem_univ _)
  have hposΘ : ∀ w, ∀ θ ∈ Θ, 0 < mlbDensity w θ := by
    intro w θ hθ
    obtain ⟨h1, h2⟩ := hmem θ hθ
    unfold mlbDensity
    split_ifs <;> linarith
  have hθ₀ : mlbθ₀ ∈ Θ := fun i _ => by
    simp only [mlbθ₀, Set.mem_Icc]
    constructor <;> norm_num
  have hlog : ∀ w, ∀ θ ∈ Θ, |Real.log (mlbDensity w θ)| ≤ Real.log 4 := by
    intro w θ hθ
    obtain ⟨h1, h2⟩ := hmem θ hθ
    have hb : 1 / 4 ≤ mlbDensity w θ ∧ mlbDensity w θ ≤ 1 := by
      unfold mlbDensity
      split_ifs <;> constructor <;> linarith
    have hp : 0 < mlbDensity w θ := by linarith
    rw [abs_of_nonpos (Real.log_nonpos hp.le hb.2)]
    have := Real.log_le_log (by norm_num) hb.1
    rw [one_div, Real.log_inv] at this
    linarith
  refine (prop_7_5 (μx := Measure.dirac ()) (ν := Measure.count) (fun t => measurable_pi_apply t)
    hst herg hθ₀ (mlb_law (measurable_pi_apply 0) (hsf 0).map_eq) hposΘ
    (fun θ hθ x => mlb_density (by linarith [(hmem θ hθ).1]) (by linarith [(hmem θ hθ).2]) x)
    (isCompact_univ_pi fun _ => isCompact_Icc) (fun w => ?_) (fun θ _ => measurable_of_countable _)
    (fun θ hθ hne => ?_) (integrable_const (Real.log 4)) hlog).2 θh hθh
  · unfold mlbDensity
    split_ifs
    · exact (continuous_apply 0).continuousOn
    · exact (continuous_const.sub (continuous_apply 0)).continuousOn
  · have : {ω | mlbDensity (W 0 ω) θ ≠ mlbDensity (W 0 ω) mlbθ₀} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact mlb_ne hne _
    rw [this, measure_univ]
    exact one_ne_zero

/-- Non-vacuity of Proposition 7.6: i.i.d. fair coin tosses and the Bernoulli likelihood on the
open convex `Θ = (0, 1)` (on which `log f` is concave) satisfy all its hypotheses. -/
theorem mlb_prop_7_6 :
    ∃ (P : Measure (ℕ → Bool × Unit)) (W : ℕ → (ℕ → Bool × Unit) → Bool × Unit),
      IsProbabilityMeasure P ∧ RandomSample P W ∧
      Tendsto (fun n => P {ω | ¬ ∃ θ ∈ Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1,
        IsMaxOn (mObjective (fun w θ => Real.log (mlbDensity w θ)) W n ω)
          (Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1) θ}) atTop (𝓝 0) := by
  have := mlb_isProbabilityMeasure
  obtain ⟨hrs, hsf⟩ := randomSample_coord mlbLaw
  set P := Measure.infinitePi fun _ : ℕ => mlbLaw
  set W : ℕ → (ℕ → Bool × Unit) → Bool × Unit := fun i ω => ω i
  refine ⟨P, W, inferInstance, hrs, ?_⟩
  obtain ⟨hst, herg⟩ := erg_randomSample hrs
  set Θ : Set (Fin 1 → ℝ) := Set.univ.pi fun _ => Set.Ioo 0 1 with hΘ
  have hmem : ∀ θ ∈ Θ, 0 < θ 0 ∧ θ 0 < 1 := fun θ hθ => hθ 0 (Set.mem_univ _)
  have hposΘ : ∀ w, ∀ θ ∈ Θ, 0 < mlbDensity w θ := by
    intro w θ hθ
    obtain ⟨h1, h2⟩ := hmem θ hθ
    unfold mlbDensity
    split_ifs <;> linarith
  have hΘo : IsOpen Θ := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hθ₀ : mlbθ₀ ∈ interior Θ := by
    rw [hΘo.interior_eq]
    intro i _
    simp only [mlbθ₀, Set.mem_Ioo]
    constructor <;> norm_num
  have hΘc : Convex ℝ Θ := convex_pi fun _ _ => convex_Ioo 0 1
  have hcv : ∀ w, ConcaveOn ℝ Θ fun θ => Real.log (mlbDensity w θ) := by
    intro w
    refine ⟨hΘc, fun x hx y hy a b ha hb hab => ?_⟩
    obtain ⟨hx1, hx2⟩ := hmem x hx
    obtain ⟨hy1, hy2⟩ := hmem y hy
    have hlog := strictConcaveOn_log_Ioi.concaveOn
    unfold mlbDensity
    split_ifs
    · have := hlog.2 (Set.mem_Ioi.2 hx1) (Set.mem_Ioi.2 hy1) ha hb hab
      simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using this
    · have := hlog.2 (Set.mem_Ioi.2 (sub_pos.2 hx2)) (Set.mem_Ioi.2 (sub_pos.2 hy2)) ha hb hab
      have e : a * (1 - x 0) + b * (1 - y 0) = 1 - (a * x 0 + b * y 0) := by
        linear_combination hab
      simp only [smul_eq_mul] at this
      rw [e] at this
      simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using this
  have hint : ∀ θ ∈ Θ, Integrable (fun ω => Real.log (mlbDensity (W 0 ω) θ)) P := by
    intro θ hθ
    refine Integrable.of_bound (C := |Real.log (θ 0)| + |Real.log (1 - θ 0)|)
      ((measurable_of_countable fun w : Bool × Unit => Real.log (mlbDensity w θ)).comp
        (measurable_pi_apply 0)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    unfold mlbDensity
    split_ifs
    · linarith [abs_nonneg (Real.log (1 - θ 0))]
    · linarith [abs_nonneg (Real.log (θ 0))]
  refine (prop_7_6 (μx := Measure.dirac ()) (ν := Measure.count) (fun t => measurable_pi_apply t)
    hst herg (mlb_law (measurable_pi_apply 0) (hsf 0).map_eq) hposΘ
    (fun θ hθ x => mlb_density (hmem θ hθ).1.le (hmem θ hθ).2.le x) hΘc hθ₀ hcv
    (fun θ _ => measurable_of_countable _) (fun θ hθ hne => ?_) hint).1
  have : {ω | mlbDensity (W 0 ω) θ ≠ mlbDensity (W 0 ω) mlbθ₀} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact mlb_ne hne _
  rw [this, measure_univ]
  exact one_ne_zero

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency of GMM (Hayashi §7.2, pp. 467–469; Hansen §13.25, p. 432)

The GMM estimator `θ̂ = argmax_Θ −½ gₙ(θ)' Ŵ gₙ(θ)` (Hayashi (7.1.3)) is an extremum estimator,
and Proposition 7.1 applies.

* `gmm_unif` (Hayashi p. 467, citing Newey and McFadden 1994, p. 2132: "it is not hard to show
  that the condition is satisfied if `gₙ(·)` converges uniformly to `E[g(w_t; ·)]`"): if
  `gₙ → g` uniformly in probability on a compact `Θ` with `g` continuous, and `Ŵ →p W`, then
  `Qₙ → Q₀ = −½ g'Wg` uniformly in probability (Miao's perturbation bound
  `gm_quadForm_perturb`).
* `gmm_core`: uniform convergence and a well-separated maximum of `Q₀` from the vector uniform
  law (Lemma 7.2) whenever `g(θ)'Wg(θ) > 0` for `θ ≠ θ₀` and `E g(w_t; θ₀) = 0`.
* `prop_7_7` (**Proposition 7.7**, Hayashi p. 467): consistency of GMM with compact `Θ`;
  `prop_7_7_exists`: a measurable GMM estimator exists when `Ŵ` is measurable. Hayashi assumes
  `Ŵ` symmetric; this is not needed.
* `review_7_2_8` (Review Question 7.2.8): with `W` only positive semidefinite, the identification
  condition is `W E g(w_t; θ) ≠ 0` for `θ ≠ θ₀`, and GMM is then consistent
  (`review_7_2_8_consistency`).
* `prop_13_1_consistency` (Hansen, Proposition 13.1, p. 432, the consistency half, with the
  "general regularity conditions" supplied: i.i.d. data, compact `B`, continuity, dominance,
  identification, `Ŵ →p W > 0`): the minimiser of `J(β) = n gₙ'Ŵgₙ` is consistent.
* `miao_theorem_12_1_1`: Miao's Theorem 12.1.1 (DynamicProgramming `StructuralEstimation`) is an
  instance of Proposition 7.7 (the abstract theorem is proved here; Miao's GMM version follows).
* `gmm_instance`: non-vacuity, the mean of i.i.d. fair coin tosses estimated by GMM.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Econometrics.ErgodicStationary Econometrics.Asymptotics
open Miao.StructuralEstimation
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Hayashi, p. 467 (Newey and McFadden 1994, p. 2132): if `Gₙ → g` uniformly in probability on
a compact `Θ`, with `g` continuous on `Θ`, and `Ŵₙ →p W` entrywise, then
`−½ Gₙ'ŴₙGₙ → −½ g'Wg` uniformly in probability on `Θ`. -/
theorem gmm_unif {P : Measure Ω} {p K : ℕ} {Θ : Set (Fin p → ℝ)} (hΘ : IsCompact Θ)
    {G : ℕ → Ω → (Fin p → ℝ) → Fin K → ℝ} {g : (Fin p → ℝ) → Fin K → ℝ}
    (hg : ContinuousOn g Θ) (hG : UnifTendstoInProb P G g Θ)
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : ∀ i j, TendstoInMeasure P (fun n ω => Wh n ω i j) atTop (fun _ => W i j)) :
    UnifTendstoInProb P (fun n ω θ => -(1 / 2) * gm_quadForm (Wh n ω) (G n ω θ))
      (fun θ => -(1 / 2) * gm_quadForm W (g θ)) Θ := by
  intro ε hε
  obtain ⟨C, hC⟩ := hΘ.exists_bound_of_continuousOn hg
  set B := max C 0 with hBdef
  have hB : 0 ≤ B := le_max_right _ _
  have hgB : ∀ θ ∈ Θ, ∀ i, |g θ i| ≤ B := fun θ hθ i =>
    ((norm_le_pi_norm (g θ) i).trans (hC θ hθ)).trans (le_max_left _ _)
  set Kc := ∑ i, ∑ j, 3 * (|W i j| + 1) * (B + 1) ^ 2 with hKdef
  have hK : 0 ≤ Kc := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  set ρ := min 1 (ε / (Kc + 1)) with hρdef
  have hρ0 : 0 < ρ := lt_min one_pos (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρK : ρ * Kc < 2 * ε := by
    have h1 : ρ ≤ ε / (Kc + 1) := min_le_right _ _
    have h2 : ρ * Kc ≤ ε / (Kc + 1) * Kc := mul_le_mul_of_nonneg_right h1 hK
    have h3 : ε / (Kc + 1) * Kc < 2 * ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hsum := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ
    fun j _ => tendstoInMeasure_iff_dist.1 (hW i j) ρ hρ0
  have hlim := (hG ρ hρ0).add hsum
  simp only [Finset.sum_const_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => ?_
  have hsub : {ω | ∃ θ ∈ Θ, ε ≤ dist (-(1 / 2) * gm_quadForm (Wh n ω) (G n ω θ))
      (-(1 / 2) * gm_quadForm W (g θ))} ⊆ {ω | ∃ θ ∈ Θ, ρ ≤ dist (G n ω θ) (g θ)} ∪
      ⋃ i, ⋃ j, {ω | ρ ≤ dist (Wh n ω i j) (W i j)} := by
    intro ω hω
    obtain ⟨θ, hθ, hle⟩ := hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_and,
      not_le] at hcon
    obtain ⟨hcG, hcW⟩ := hcon
    have hGi : ∀ i, |G n ω θ i - g θ i| ≤ ρ := fun i => by
      have := (dist_le_pi_dist (G n ω θ) (g θ) i).trans (hcG θ hθ).le
      rwa [Real.dist_eq] at this
    have hWij : ∀ i j, |Wh n ω i j - W i j| ≤ ρ := fun i j => by
      have := (hcW i j).le
      rwa [Real.dist_eq] at this
    have hb := gm_quadForm_perturb hρ0.le hρ1 hB (hgB θ hθ) hGi hWij
    rw [Real.dist_eq] at hle
    have e : -(1 / 2) * gm_quadForm (Wh n ω) (G n ω θ) - -(1 / 2) * gm_quadForm W (g θ) =
        -(1 / 2) * (gm_quadForm (Wh n ω) (G n ω θ) - gm_quadForm W (g θ)) := by ring
    rw [e, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hle
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measure_iUnion_fintype_le P _).trans
    (Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le P _)

/-- The GMM core: under the conditions of Proposition 7.7, with identification in the form
`E g(θ)' W E g(θ) > 0` for `θ ≠ θ₀`, the GMM objective converges uniformly in probability to
`Q₀(θ) = −½ E g(θ)' W E g(θ)`, which has a well-separated maximum at `θ₀`. -/
theorem gmm_core {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p K : ℕ} {Θ : Set (Fin p → ℝ)} (hΘ : IsCompact Θ) {g : E → (Fin p → ℝ) → Fin K → ℝ}
    (hc : ∀ w, ContinuousOn (g w) Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => g w θ)
    (hdom : Assumption_12_1_7 P X g Θ) {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ Θ)
    (horth : gm_popMoment P X g θ₀ = 0) {W : Matrix (Fin K) (Fin K) ℝ}
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → 0 < gm_quadForm W (gm_popMoment P X g θ))
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ}
    (hWh : ∀ i j, TendstoInMeasure P (fun n ω => Wh n ω i j) atTop (fun _ => W i j)) :
    UnifTendstoInProb P (gmmObjective X g Wh)
      (fun θ => -(1 / 2) * gm_quadForm W (gm_popMoment P X g θ)) Θ ∧
    IsWellSeparatedMax (fun θ => -(1 / 2) * gm_quadForm W (gm_popMoment P X g θ)) Θ θ₀ := by
  obtain ⟨hunifg, hcont⟩ := lemma_7_2_vec hX hst herg hΘ hc hm hdom
  refine ⟨gmm_unif hΘ hcont hunifg hWh, ?_⟩
  refine wellSeparatedMax_of_compact hΘ
    (continuousOn_const.mul ((gm_continuous_quadForm W).comp_continuousOn hcont)) hθ₀
    fun θ hθ hne => ?_
  change -(1 / 2) * gm_quadForm W (gm_popMoment P X g θ) <
    -(1 / 2) * gm_quadForm W (gm_popMoment P X g θ₀)
  rw [horth, gm_quadForm_zero, mul_zero]
  have := hid θ hθ hne
  linarith

/-- **Proposition 7.7** (consistency of GMM with compact parameter space; Hayashi, p. 467). Let
`{w_t}` be ergodic stationary and `θ̂` a GMM estimator, maximising `−½ gₙ(θ)'Ŵgₙ(θ)` over `Θ`,
where `Ŵ →p W` (entrywise) with `W` symmetric positive definite. Suppose the model is correctly
specified, `E g(w_t; θ₀) = 0` with `θ₀ ∈ Θ`, and (i) `Θ ⊆ ℝ^p` is compact, (ii) `g(w_t; θ)` is
continuous in `θ` for all `w_t`, (iii) measurable in `w_t` for all `θ ∈ Θ`, (a) `E g(w_t; θ) ≠ 0`
for all `θ ≠ θ₀` in `Θ`, (b) `E sup_Θ ‖g(w_t; θ)‖ < ∞` (envelope form, Miao's
`Assumption_12_1_7`). Then `θ̂ →p θ₀`. -/
theorem prop_7_7 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p K : ℕ} {Θ : Set (Fin p → ℝ)} {g : E → (Fin p → ℝ) → Fin K → ℝ}
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef)
    (hWh : ∀ i j, TendstoInMeasure P (fun n ω => Wh n ω i j) atTop (fun _ => W i j))
    {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ Θ) (horth : gm_popMoment P X g θ₀ = 0) (hΘ : IsCompact Θ)
    (hc : ∀ w, ContinuousOn (g w) Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => g w θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → gm_popMoment P X g θ ≠ 0) (hdom : Assumption_12_1_7 P X g Θ)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsExtremumEstimator (gmmObjective X g Wh) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  obtain ⟨hunif, hsep⟩ := gmm_core hX hst herg hΘ hc hm hdom hθ₀ horth
    (fun θ hθ hne => gm_quadForm_pos hW (hid θ hθ hne)) hWh
  exact theorem_22_1_max hunif hsep hθh

/-- Hayashi, Proposition 7.7 with Lemma 7.1 (p. 468, "so `θ̂` is a well-defined random variable
by Lemma 7.1"): if moreover the weighting matrices `Ŵ` are measurable, a measurable GMM estimator
exists. -/
theorem prop_7_7_exists {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t)) {p K : ℕ}
    {Θ : Set (Fin p → ℝ)} {g : E → (Fin p → ℝ) → Fin K → ℝ}
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} (hWm : ∀ n i j, Measurable fun ω => Wh n ω i j)
    (hne : Θ.Nonempty) (hΘ : IsCompact Θ) (hc : ∀ w, ContinuousOn (g w) Θ)
    (hm : ∀ θ ∈ Θ, Measurable fun w => g w θ) :
    ∃ θh : ℕ → Ω → (Fin p → ℝ), (∀ n, Measurable (θh n)) ∧
      IsExtremumEstimator (gmmObjective X g Wh) Θ θh := by
  have h := fun n => lemma_7_1 (Q := gmmObjective X g Wh n) hΘ hne
    (fun ω => continuousOn_const.mul ((gm_continuous_quadForm _).comp_continuousOn
      (gm_continuousOn_sampleMoment hc n ω)))
    (fun θ hθ => by
      unfold gmmObjective gm_quadForm gm_sampleMoment
      refine measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun j _ => ?_)
      have hgi : ∀ k, Measurable fun ω =>
          (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, g (X t ω) θ k := fun k =>
        measurable_const.mul (Finset.measurable_sum _ fun t _ =>
          (measurable_pi_iff.1 (hm θ hθ) k).comp (hX t))
      exact ((hgi i).mul (hWm n i j)).mul (hgi j))
  choose θh hmeas hmax using h
  exact ⟨θh, hmeas, hmax⟩

/-- Hayashi, Review Question 7.2.8 (p. 469), GMM identification with singular `W`: if `W` is
only positive semidefinite, `E g(w_t; θ₀) = 0` and `W E g(w_t; θ) ≠ 0` for `θ ≠ θ₀`, then
`Q₀(θ) = −½ E g(θ)' W E g(θ)` has a unique maximum at `θ₀`. -/
theorem review_7_2_8 {p K : ℕ} {Θ : Set (Fin p → ℝ)} {g : (Fin p → ℝ) → Fin K → ℝ}
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosSemidef) {θ₀ : Fin p → ℝ} (h0 : g θ₀ = 0)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → W.mulVec (g θ) ≠ 0) :
    ∀ θ ∈ Θ, θ ≠ θ₀ → -(1 / 2) * gm_quadForm W (g θ) < -(1 / 2) * gm_quadForm W (g θ₀) := by
  intro θ hθ hne
  rw [h0, gm_quadForm_zero, mul_zero]
  have hnn : 0 ≤ gm_quadForm W (g θ) := by
    rw [gm_quadForm_eq]
    simpa using hW.dotProduct_mulVec_nonneg (g θ)
  have hne0 : gm_quadForm W (g θ) ≠ 0 := by
    rw [gm_quadForm_eq]
    intro h
    have := hW.dotProduct_mulVec_zero_iff (x := g θ)
    simp only [star_trivial] at this
    exact hid θ hθ hne (this.1 h)
  have := lt_of_le_of_ne hnn (Ne.symm hne0)
  linarith

/-- Hayashi, Review Question 7.2.8 (p. 469): Proposition 7.7 with `W` positive semidefinite and
the identification condition `W E g(w_t; θ) ≠ 0` for `θ ≠ θ₀`. -/
theorem review_7_2_8_consistency {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {p K : ℕ} {Θ : Set (Fin p → ℝ)} {g : E → (Fin p → ℝ) → Fin K → ℝ}
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : W.PosSemidef)
    (hWh : ∀ i j, TendstoInMeasure P (fun n ω => Wh n ω i j) atTop (fun _ => W i j))
    {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ Θ) (horth : gm_popMoment P X g θ₀ = 0) (hΘ : IsCompact Θ)
    (hc : ∀ w, ContinuousOn (g w) Θ) (hm : ∀ θ ∈ Θ, Measurable fun w => g w θ)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → W.mulVec (gm_popMoment P X g θ) ≠ 0)
    (hdom : Assumption_12_1_7 P X g Θ)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsExtremumEstimator (gmmObjective X g Wh) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  have hpos : ∀ θ ∈ Θ, θ ≠ θ₀ → 0 < gm_quadForm W (gm_popMoment P X g θ) := by
    intro θ hθ hne
    have := review_7_2_8 hW horth hid θ hθ hne
    rw [horth, gm_quadForm_zero, mul_zero] at this
    linarith
  obtain ⟨hunif, hsep⟩ := gmm_core hX hst herg hΘ hc hm hdom hθ₀ horth hpos hWh
  exact theorem_22_1_max hunif hsep hθh

/-- Hansen, **Proposition 13.1** (p. 432), consistency half, with the "general regularity
conditions" supplied: for i.i.d. observations, a compact parameter space `B`, `g(w; β)`
continuous in `β` and measurable in `w`, `E sup_B ‖g‖ < ∞`, `E g(β) = 0` iff `β = β₀`, and
`Ŵ →p W > 0`, every minimiser `β̂` of `J(β) = n gₙ(β)'Ŵgₙ(β)` satisfies `β̂ →p β₀`. (The
distributional half is pass 2.) -/
theorem prop_13_1_consistency {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hrs : RandomSample P X) {p K : ℕ} {B : Set (Fin p → ℝ)} {g : E → (Fin p → ℝ) → Fin K → ℝ}
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef)
    (hWh : ∀ i j, TendstoInMeasure P (fun n ω => Wh n ω i j) atTop (fun _ => W i j))
    {β₀ : Fin p → ℝ} (hβ₀ : β₀ ∈ B) (hB : IsCompact B) (hc : ∀ w, ContinuousOn (g w) B)
    (hm : ∀ β ∈ B, Measurable fun w => g w β)
    (hid : ∀ β ∈ B, gm_popMoment P X g β = 0 ↔ β = β₀) (hdom : Assumption_12_1_7 P X g B)
    {βh : ℕ → Ω → (Fin p → ℝ)}
    (hβh : ∀ n ω, βh n ω ∈ B ∧ IsMinOn (hansenJ X g Wh n ω) B (βh n ω)) :
    TendstoInMeasure P βh atTop (fun _ => β₀) := by
  obtain ⟨hst, herg⟩ := erg_randomSample hrs
  obtain ⟨hunif, hsep⟩ := gmm_core hrs.measurable hst herg hB hc hm hdom hβ₀
    ((hid β₀ hβ₀).2 rfl) (fun β hβ hne => gm_quadForm_pos hW fun h0 => hne ((hid β hβ).1 h0))
    hWh
  exact cons_eventually (N := 1) hunif hsep fun n hn ω =>
    ⟨(hβh n ω).1, (hansenJ_isMinOn_iff X g Wh hn ω B _).1 (hβh n ω).2⟩

/-- Miao's **Theorem 12.1.1** (consistency of GMM, DynamicProgramming `StructuralEstimation`) as
an instance of Hayashi's Proposition 7.7: under Miao's Assumptions 12.1.1–12.1.7, a minimiser of
Miao's `Q_T = g_T'W_Tg_T` maximises Hayashi's `−½ g_T'W_Tg_T`, so it is consistent. -/
theorem miao_theorem_12_1_1 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ n, Measurable (X n)) (hst : IsStationary P X) (herg : IsErgodicProcess P X)
    {k q : ℕ} {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) {θ₀ : Fin k → ℝ} (hθ₀ : θ₀ ∈ Θ)
    {h : E → (Fin k → ℝ) → Fin q → ℝ} (hm : ∀ θ ∈ Θ, Measurable fun x => h x θ)
    (hc : ∀ x, ContinuousOn (h x) Θ) (hid : Assumption_12_1_3 P X h Θ θ₀)
    (hdom : Assumption_12_1_7 P X h Θ)
    {WT : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ} {W : Matrix (Fin q) (Fin q) ℝ}
    (hA4 : Assumption_12_1_4 P WT W)
    {θh : ℕ → Ω → Fin k → ℝ} (hθh : ∀ T ω, θh T ω ∈ Θ)
    (hmin : ∀ T ω, ∀ θ ∈ Θ, gm_objective X h WT T ω (θh T ω) ≤ gm_objective X h WT T ω θ) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  have hst' : IsStrictlyStationary P X := (isStrictlyStationary_iff_isStationary hX).2 hst
  have herg' : IsErgodicProc P X := (erg_iff_isErgodicProcess hX hst').2 herg
  obtain ⟨-, hW, hWT⟩ := hA4
  refine prop_7_7 hX hst' herg' hW hWT hθ₀ ((hid θ₀ hθ₀).2 rfl) hΘ hc hm
    (fun θ hθ hne h0 => hne ((hid θ hθ).1 h0)) hdom fun T ω => ⟨hθh T ω, ?_⟩
  rw [gmmObjective_isMaxOn_iff, isMinOn_iff]
  exact hmin T ω

/-! ### Non-vacuity -/

/-- Under the fair-coin law, `E f(y, x) = (f(1, ·) + f(0, ·))/2`. -/
theorem mlb_integral (f : Bool × Unit → ℝ) :
    ∫ w, f w ∂mlbLaw = (f (true, ()) + f (false, ())) / 2 := by
  have := mlb_isProbabilityMeasure
  rw [integral_fintype Integrable.of_finite]
  simp [mlbLaw, Measure.real, Fintype.sum_prod_type]
  ring

/-- The moment function `g(w; θ) = y − θ` for the mean of a coin toss (`K = p = 1`). -/
noncomputable def gmmCoin (w : Bool × Unit) (θ : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ => (if w.1 then 1 else 0) - θ 0

/-- Non-vacuity of Proposition 7.7: the mean `θ₀ = 1/2` of i.i.d. fair coin tosses, estimated by
GMM with `g(w; θ) = y − θ`, `Ŵ = W = 1` and `Θ = [0, 1]`, satisfies all its hypotheses. -/
theorem gmm_instance :
    ∃ (P : Measure (ℕ → Bool × Unit)) (X : ℕ → (ℕ → Bool × Unit) → Bool × Unit),
      IsProbabilityMeasure P ∧ RandomSample P X ∧
      ∀ θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ),
        IsExtremumEstimator (gmmObjective X gmmCoin fun _ _ => 1)
          (Set.univ.pi fun _ => Set.Icc 0 1) θh →
        TendstoInMeasure P θh atTop (fun _ => mlbθ₀) := by
  have := mlb_isProbabilityMeasure
  obtain ⟨hrs, hsf⟩ := randomSample_coord mlbLaw
  set P := Measure.infinitePi fun _ : ℕ => mlbLaw
  set X : ℕ → (ℕ → Bool × Unit) → Bool × Unit := fun i ω => ω i
  refine ⟨P, X, inferInstance, hrs, fun θh hθh => ?_⟩
  obtain ⟨hst, herg⟩ := erg_randomSample hrs
  set Θ : Set (Fin 1 → ℝ) := Set.univ.pi fun _ => Set.Icc 0 1 with hΘ
  have hmem : ∀ θ ∈ Θ, 0 ≤ θ 0 ∧ θ 0 ≤ 1 := fun θ hθ => hθ 0 (Set.mem_univ _)
  have hpop : ∀ θ, gm_popMoment P X gmmCoin θ = fun _ => 1 / 2 - θ 0 := by
    intro θ
    funext i
    simp only [gm_popMoment]
    have e := integral_map (μ := P) (hrs.measurable 0).aemeasurable
      (measurable_of_countable fun w : Bool × Unit => gmmCoin w θ i).aestronglyMeasurable
    rw [← e, (hsf 0).map_eq, mlb_integral]
    simp only [gmmCoin, ↓reduceIte, Bool.false_eq_true]
    ring
  have hθ₀ : mlbθ₀ ∈ Θ := fun i _ => by
    simp only [mlbθ₀, Set.mem_Icc]
    constructor <;> norm_num
  refine prop_7_7 (P := P) (X := X) (Θ := Θ) (g := gmmCoin) (Wh := fun _ _ => 1) (W := 1)
    (θ₀ := mlbθ₀) (fun t => measurable_pi_apply t) hst herg Matrix.PosDef.one
    (fun i j => tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds)) hθ₀ ?_
    (isCompact_univ_pi fun _ => isCompact_Icc) (fun w => ?_)
    (fun θ _ => measurable_of_countable _) (fun θ hθ hne h0 => ?_) ?_ hθh
  · rw [hpop]
    funext i
    simp [mlbθ₀]
  · refine continuousOn_pi.2 fun i => ?_
    exact (continuous_const.sub (continuous_apply 0)).continuousOn
  · rw [hpop] at h0
    have h1 : 1 / 2 - θ 0 = 0 := congrFun h0 0
    exact hne (funext fun i => by rw [Subsingleton.elim i 0]; simp [mlbθ₀]; linarith)
  · refine ⟨fun _ => 2, measurable_const, integrable_const _, fun w θ hθ => ?_⟩
    obtain ⟨h0, h1⟩ := hmem θ hθ
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    unfold gmmCoin
    split_ifs <;> constructor <;> linarith

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Mean value expansions (Hayashi §7.3, pp. 470–472, footnotes 10–11)

The tools of the asymptotic normality arguments of Hayashi §7.3 and Hansen §22.6.

* `eq_7_3_4`: the first-order conditions (7.3.4): at an interior maximiser `θ̂` of the
  M-estimator objective `Qₙ(θ) = (1/n) Σ m(w_t; θ)` the sample score `(1/n) Σ s(w_t; θ̂)` is zero
  (`s(w; θ)ᵢ = ∂m(w; θ)/∂θᵢ`, (7.3.2)).
* The Mean Value Theorem on p. 470–471 (`h(x) = h(x₀) + ∂h(x̄)/∂x' (x − x₀)` with one `x̄`) is
  false for vector-valued `h`, as footnote 10 says (`footnote_10`, the circle `(cos t, sin t)`;
  proved in F4 as `lemma_2_5_mvt_false`). The correct statement has one mean value per element
  (`eq_7_3_5`, via Miao's `eq_12_3`): `hᵢ(x) = hᵢ(x₀) + Σⱼ ∂hᵢ(x̄ᵢ)/∂xⱼ (x − x₀)ⱼ` with
  `x̄ᵢ = x₀ + sᵢ(x − x₀)`, `sᵢ ∈ [0, 1]`. The `p × p` matrix `H̄` of (7.3.5) has its `i`-th row
  evaluated at `x̄ᵢ` (`mvJac`); every `x̄ᵢ` is no farther from `x₀` than `x` (`mv_dist_le`).
* `footnote_11` (Amemiya 1985, Theorem 4.1.5): if `hₙ(θ)` converges to `h₀(θ)` uniformly in
  probability over a neighbourhood of `θ₀`, `h₀` is continuous at `θ₀` and `θ̃ →p θ₀`, then
  `hₙ(θ̃) →p h₀(θ₀)`. No measurability of `θ̃` is needed (convergence in probability is in
  outer measure), so it applies to the row-wise mean values. `footnote_11_mat` is the
  element-by-element matrix version, and `footnote_11_rows` the row-wise mean value matrix
  `H̄ₙ →p H₀` ((7.3.8)).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory Filter Topology Metric
open Miao.StructuralEstimation Econometrics.Asymptotics
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω]

/-! ### The first-order conditions -/

omit [MeasurableSpace Ω] in
/-- Hayashi, (7.3.4), p. 470: if `m(w; ·)` is differentiable with derivative `Dm(w; θ)` and `θ̂`
maximises `Qₙ(θ) = (1/n) Σ_{t<n} m(w_t; θ)` over `Θ` with `θ̂` interior (a ball around `θ̂` lies
in `Θ`), then the sample score vanishes: `(1/n) Σ_{t<n} s(w_t; θ̂) = 0`, `s(w; θ)ᵢ = Dm(w; θ)eᵢ`. -/
theorem eq_7_3_4 {p : ℕ} {m : E → (Fin p → ℝ) → ℝ}
    {Dm : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ} {X : ℕ → Ω → E} {n : ℕ} {ω : Ω}
    {Θ : Set (Fin p → ℝ)} {θh : Fin p → ℝ} (hd : ∀ x, HasFDerivAt (m x) (Dm x θh) θh)
    (hint : Θ ∈ 𝓝 θh) (hmax : IsMaxOn (mObjective m X n ω) Θ θh) :
    gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θh = 0 := by
  have hD : HasFDerivAt (mObjective m X n ω)
      ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, Dm (X t ω) θh) θh := by
    have h := (HasFDerivAt.fun_sum (u := Finset.range n) fun t _ => hd (X t ω)).const_mul
      ((n : ℝ)⁻¹)
    exact h
  have h0 := (hmax.isLocalMax hint).hasFDerivAt_eq_zero hD
  funext i
  have := congrArg (fun L : (Fin p → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) h0
  simpa [gm_sampleMoment] using this

/-! ### Mean value expansions -/

/-- Hayashi, p. 471, footnote 10: the Mean Value Theorem as displayed on pp. 470–471, with a
single mean value `x̄` for the whole vector `h(x)`, is **false**: for
`h(t) = (cos t, sin t)` (`h' = (−sin t, cos t)`), `x₀ = 0`, `x = 2π`, no `x̄` at all satisfies
`h(x) − h(x₀) = h'(x̄)(x − x₀)`. A corollary of F4's `lemma_2_5_mvt_false`. -/
theorem footnote_10 :
    (∀ y : ℝ, HasDerivAt (fun t : ℝ => (Real.cos t, Real.sin t)) (-Real.sin y, Real.cos y) y) ∧
      ¬ ∃ y : ℝ, (Real.cos (2 * Real.pi), Real.sin (2 * Real.pi)) - (Real.cos 0, Real.sin 0) =
        (2 * Real.pi - 0) • (-Real.sin y, Real.cos y) :=
  lemma_2_5_mvt_false

/-- The row-wise mean value Jacobian of (7.3.5): row `i` of `∂h/∂x'` evaluated at its own mean
value `x̄ᵢ = x₀ + sᵢ(x − x₀)`. -/
noncomputable def mvJac {p q : ℕ} (Dh : (Fin p → ℝ) → Fin q → (Fin p → ℝ) →L[ℝ] ℝ)
    (x₀ x : Fin p → ℝ) (s : Fin q → ℝ) : Matrix (Fin q) (Fin p) ℝ :=
  Matrix.of fun i j => Dh (x₀ + s i • (x - x₀)) i (Pi.single j 1)

/-- The mean values `x̄ = x₀ + s(x − x₀)`, `s ∈ [0, 1]`, are no farther from `x₀` than `x`. -/
theorem mv_dist_le {p : ℕ} {x₀ x : Fin p → ℝ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    dist (x₀ + s • (x - x₀)) x₀ ≤ dist x x₀ :=
  gm_dist_segment_le hs

/-- Hayashi, (7.3.5), p. 471, with footnote 10 (the corrected Mean Value Theorem): if every
element `hᵢ` of `h : ℝ^p → ℝ^q` is differentiable on the ball `B(x₀, r)` and `x` lies in that
ball, then there are `sᵢ ∈ [0, 1]` with `h(x) = h(x₀) + H̄ (x − x₀)`, where row `i` of `H̄` is
`∂hᵢ/∂x'` at its own mean value `x̄ᵢ = x₀ + sᵢ(x − x₀)` (`mvJac`). Proved with Miao's row-wise
`eq_12_3`. -/
theorem eq_7_3_5 {p q : ℕ} {h : (Fin p → ℝ) → Fin q → ℝ}
    {Dh : (Fin p → ℝ) → Fin q → (Fin p → ℝ) →L[ℝ] ℝ} {x₀ : Fin p → ℝ} {r : ℝ}
    (hd : ∀ θ ∈ ball x₀ r, ∀ i, HasFDerivAt (fun θ' => h θ' i) (Dh θ i) θ)
    {x : Fin p → ℝ} (hx : x ∈ ball x₀ r) :
    ∃ s : Fin q → ℝ, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      h x = h x₀ + (mvJac Dh x₀ x s).mulVec (x - x₀) := by
  have hrow : ∀ i, ∃ s ∈ Set.Ioo (0 : ℝ) 1, h x i = h x₀ i +
      ∑ j, gm_jacobian (Dh (x₀ + s • (x - x₀))) i j * (x - x₀) j := fun i =>
    eq_12_3 (fun i s hs => hd _ (mem_ball.2 ((mv_dist_le hs).trans_lt (mem_ball.1 hx))) i) i
  choose s hs heq using hrow
  refine ⟨s, fun i => Set.Ioo_subset_Icc_self (hs i), funext fun i => ?_⟩
  rw [heq i]
  simp [mvJac, gm_jacobian, Matrix.mulVec, dotProduct]

/-! ### Footnote 11: plims of random functions at consistent arguments -/

/-- Hayashi, p. 472, footnote 11 (Amemiya, 1985, Theorem 4.1.5): if `hₙ(θ)` converges to `h₀(θ)`
uniformly in probability over a neighbourhood `N` of `θ₀`, `h₀` is continuous at `θ₀` and
`θ̃ₙ →p θ₀`, then `hₙ(θ̃ₙ) →p h₀(θ₀)`. -/
theorem footnote_11 {T F : Type*} [PseudoMetricSpace T] [PseudoMetricSpace F] {P : Measure Ω}
    {h : ℕ → Ω → T → F} {h₀ : T → F} {N : Set T} {θ₀ : T} (hN : N ∈ 𝓝 θ₀)
    (hu : UnifTendstoInProb P h h₀ N) (hc : ContinuousAt h₀ θ₀) {θt : ℕ → Ω → T}
    (hθ : TendstoInMeasure P θt atTop (fun _ => θ₀)) :
    TendstoInMeasure P (fun n ω => h n ω (θt n ω)) atTop (fun _ => h₀ θ₀) := by
  rw [tendstoInMeasure_iff_dist] at hθ ⊢
  intro ε hε
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by linarith)
  have hδ' : 0 < min δ r := lt_min hδ hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => P {ω | min δ r ≤ dist (θt n ω) θ₀} +
      P {ω | ∃ θ ∈ N, ε / 2 ≤ dist (h n ω θ) (h₀ θ)}) ?_ (fun _ => zero_le) fun n => ?_
  · simpa using (hθ _ hδ').add (hu (ε / 2) (by linarith))
  · refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists, not_and] at hn hω
    obtain ⟨h1, h2⟩ := hn
    have hb : θt n ω ∈ N := hrN (mem_ball.2 (h1.trans_le (min_le_right _ _)))
    have e1 := h2 _ hb
    have e2 := hcont (h1.trans_le (min_le_left _ _))
    have := dist_triangle (h n ω (θt n ω)) (h₀ (θt n ω)) (h₀ θ₀)
    linarith

/-- Hayashi, p. 472, footnote 11, element by element for random matrices: if every element of
`Hₙ(θ)` converges uniformly in probability over a neighbourhood `N` of `θ₀` to the element of
`H₀(θ)`, `H₀` is continuous at `θ₀` and `θ̃ →p θ₀`, then `Hₙ(θ̃) →p H₀(θ₀)`. -/
theorem footnote_11_mat {T : Type*} [PseudoMetricSpace T] {ι κ : Type*} {P : Measure Ω}
    {H : ℕ → Ω → T → Matrix ι κ ℝ} {H₀ : T → Matrix ι κ ℝ} {N : Set T} {θ₀ : T}
    (hN : N ∈ 𝓝 θ₀)
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => H n ω θ i j) (fun θ => H₀ θ i j) N)
    (hc : ∀ i j, ContinuousAt (fun θ => H₀ θ i j) θ₀) {θt : ℕ → Ω → T}
    (hθ : TendstoInMeasure P θt atTop (fun _ => θ₀)) :
    PlimMat P (fun n ω => H n ω (θt n ω)) (H₀ θ₀) := fun i j =>
  footnote_11 hN (hu i j) (hc i j) hθ

/-- Hayashi, (7.3.8), p. 471, with footnote 11: if every element of the sample Jacobian
`Hₙ(θ)` converges uniformly in probability on a neighbourhood `N` of `θ₀` to a limit continuous
at `θ₀`, and the mean values `θ̄ᵢ` (one per row) are consistent, then the row-wise mean value
matrix `H̄ₙ` (row `i` of `Hₙ` at `θ̄ᵢ`) converges in probability to `H₀(θ₀)`. -/
theorem footnote_11_rows {T : Type*} [PseudoMetricSpace T] {ι κ : Type*} {P : Measure Ω}
    {H : ℕ → Ω → T → Matrix ι κ ℝ} {H₀ : T → Matrix ι κ ℝ} {N : Set T} {θ₀ : T}
    (hN : N ∈ 𝓝 θ₀)
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => H n ω θ i j) (fun θ => H₀ θ i j) N)
    (hc : ∀ i j, ContinuousAt (fun θ => H₀ θ i j) θ₀) {θb : ι → ℕ → Ω → T}
    (hθ : ∀ i, TendstoInMeasure P (θb i) atTop (fun _ => θ₀)) :
    PlimMat P (fun n ω => Matrix.of fun i j => H n ω (θb i n ω) i j) (H₀ θ₀) := fun i j =>
  footnote_11 hN (hu i j) (hc i j) (hθ i)

/-- A random point no farther from `θ₀` than a consistent `θ̂` is consistent (the mean values of
(7.3.5): "since `θ̄` lies between `θ₀` and `θ̂`, `θ̄` is consistent for `θ₀` if `θ̂` is",
p. 471). -/
theorem mv_consistent {T : Type*} [PseudoMetricSpace T] {P : Measure Ω} {θ₀ : T}
    {θh θt : ℕ → Ω → T} (hθ : TendstoInMeasure P θh atTop (fun _ => θ₀))
    (hle : ∀ n ω, dist (θt n ω) θ₀ ≤ dist (θh n ω) θ₀) :
    TendstoInMeasure P θt atTop (fun _ => θ₀) := by
  rw [tendstoInMeasure_iff_dist] at hθ ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hθ ε hε)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans (hle n ω)

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic normality of M-estimators (Hayashi §7.3, pp. 469–474; Hansen §22.6)

* The common engine (`an_taylor`, `an_limit`, `an_law`): if, with probability approaching one,
  `Aₙ Uₙ = −Bₙ cₙ` where `Aₙ →p A` (nonsingular), `Bₙ →p B` and `cₙ →d Z`, then
  `Uₙ + A⁻¹B cₙ →p 0` (a Taylor expansion in the sense of Hayashi (7.3.43)) and, for measurable
  `Uₙ`, `Uₙ →d −A⁻¹BZ`, which is `N(0, A⁻¹BSB'A⁻¹')` when `Z ~ N(0, S)`. The random matrices need
  not be measurable, so the row-wise mean value matrices of `eq_7_3_5` can be used directly.
  This makes rigorous the two "technicalities" Hayashi sets aside on p. 473 (that `θ̂` is interior
  and `(1/n) Σ H(w_t; θ̄)` is nonsingular only hold with probability approaching one).
* `prop_7_8_unif`: **Proposition 7.8** with condition (4) in the form (7.3.8) (uniform
  convergence of the sample Hessian on a neighbourhood of `θ₀`, as the text allows on p. 472).
  It gives the Taylor expansion (7.3.43) with `Ψ = E[H(w_t; θ₀)]`, `√n(θ̂ − θ₀) →d −Ψ⁻¹Z` and the
  sandwich law `N(0, Ψ⁻¹ΣΨ⁻¹)` of (7.3.10).
* `prop_7_8`: **Proposition 7.8** as printed, with the local dominance condition (4) on a
  closed ball around `θ₀` and ergodic stationary data (the uniform convergence then comes from
  Lemma 7.2, `lemma_7_2`).
* `eq_7_3_11`: the sandwich estimator `Ĥ⁻¹Σ̂Ĥ⁻¹` is consistent.

The mean value theorem is used row by row (footnote 10; `eq_7_3_5`), consistency of `θ̂` is a
hypothesis (supplied by `prop_7_3` or `prop_7_4`), and so is the central limit theorem (3), as
in the book.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Miao.StructuralEstimation Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-! ### The engine -/

/-- Two random vectors that agree with probability approaching one have the same plim `0`. -/
theorem an_tendstoInMeasure_of_eq {F : Type*} [SeminormedAddCommGroup F] {P : Measure Ω}
    {X Y : ℕ → Ω → F} (hY : TendstoInMeasure P Y atTop 0)
    (hXY : Tendsto (fun n => P {ω | X n ω ≠ Y n ω}) atTop (𝓝 0)) :
    TendstoInMeasure P X atTop 0 := by
  rw [tendstoInMeasure_iff_dist] at hY ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => P {ω | ε ≤ dist (Y n ω) ((0 : Ω → F) ω)} + P {ω | X n ω ≠ Y n ω}) ?_
    (fun _ => zero_le) fun n => ?_
  · simpa using (hY ε hε).add hXY
  · refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases h : X n ω = Y n ω
    · left
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rwa [← h]
    · exact Or.inr h

/-- If `Aₙ →p A₀` with `A₀` nonsingular, then `P[det Aₙ = 0] → 0`. -/
theorem an_det_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {A : ℕ → Ω → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ} (hA : PlimMat P A A₀) (hA₀ : A₀.det ≠ 0) :
    Tendsto (fun n => P {ω | (A n ω).det = 0}) atTop (𝓝 0) := by
  have h := cmt_plimMat_comp hA (g := fun A : Matrix ι ι ℝ => Matrix.of fun (_ _ : Unit) => A.det)
    (continuous_pi fun _ => continuous_pi fun _ => continuous_id.matrix_det).continuousAt
  have hd := h () ()
  simp only [Matrix.of_apply] at hd
  rw [tendstoInMeasure_iff_dist] at hd
  have hpos : 0 < |A₀.det| := abs_pos.2 hA₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hd _ hpos)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [hω, Real.dist_eq, zero_sub, abs_neg]

/-- `A(Bx) = (AB)x`. -/
theorem an_mulVecE_mulVecE {ι κ μ : Type*} [Fintype κ] [Fintype μ] (A : Matrix ι κ ℝ)
    (B : Matrix κ μ ℝ) (x : EuclideanSpace ℝ μ) :
    mulVecE A (mulVecE B x) = mulVecE (A * B) x := by
  simp [mulVecE, Matrix.mulVec_mulVec]

/-- `A(−x) = −Ax`. -/
theorem an_mulVecE_neg {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    mulVecE A (-x) = -mulVecE A x := by
  simp [mulVecE, Matrix.mulVec_neg]

/-- `(−A)x = −Ax`. -/
theorem an_neg_mulVecE {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    mulVecE (-A) x = -mulVecE A x := by
  simp [mulVecE, Matrix.neg_mulVec]

/-- `1x = x`. -/
theorem an_one_mulVecE {ι : Type*} [Fintype ι] [DecidableEq ι] (x : EuclideanSpace ℝ ι) :
    mulVecE (1 : Matrix ι ι ℝ) x = x := by
  simp [mulVecE]

/-- Hayashi, (7.3.43), p. 483, the engine of all the asymptotic normality arguments of §§7.3–7.4:
if with probability approaching one `Aₙ Uₙ = −Bₙ cₙ`, where `Aₙ →p A₀` (nonsingular),
`Bₙ →p B₀` and `cₙ` converges in distribution, then `Uₙ = −A₀⁻¹B₀ cₙ + o_p`. Neither `Aₙ` nor
`Bₙ` need be measurable. -/
theorem an_taylor {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U : ℕ → Ω → EuclideanSpace ℝ ι} {c : ℕ → Ω → EuclideanSpace ℝ κ}
    {Z : Ω' → EuclideanSpace ℝ κ} (hc : TendstoInDistribution c atTop Z (fun _ => P) P')
    {A : ℕ → Ω → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ} (hA : PlimMat P A A₀) (hA₀ : A₀.det ≠ 0)
    {B : ℕ → Ω → Matrix ι κ ℝ} {B₀ : Matrix ι κ ℝ} (hB : PlimMat P B B₀)
    (hgood : Tendsto (fun n => P {ω | mulVecE (A n ω) (U n ω) ≠ -mulVecE (B n ω) (c n ω)})
      atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => U n ω + mulVecE (A₀⁻¹ * B₀) (c n ω)) atTop 0 := by
  have hg : ContinuousAt (fun q : Matrix ι ι ℝ × Matrix ι κ ℝ => A₀⁻¹ * B₀ - q.1⁻¹ * q.2)
      (A₀, B₀) := by
    refine continuousAt_const.sub ?_
    exact (continuous_fst.matrix_mul continuous_snd).continuousAt.comp
      (((cmt_continuousAt_matrix_inv hA₀).comp continuousAt_fst).prodMk continuousAt_snd)
  have hD : PlimMat P (fun n ω => A₀⁻¹ * B₀ - (A n ω)⁻¹ * B n ω) 0 := by
    have h := cmt_plimMat_comp₂ hA hB hg
    simpa using h
  have hX := slutsky_isop_mulVecE hc hD
  refine an_tendstoInMeasure_of_eq hX ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => P {ω | mulVecE (A n ω) (U n ω) ≠ -mulVecE (B n ω) (c n ω)} +
      P {ω | (A n ω).det = 0}) ?_ (fun _ => zero_le) fun n => ?_
  · simpa using hgood.add (an_det_eq_zero hA hA₀)
  · refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn hω
    obtain ⟨h1, h2⟩ := hn
    apply hω
    have hu : IsUnit (A n ω).det := isUnit_iff_ne_zero.2 h2
    have hU : U n ω = -mulVecE ((A n ω)⁻¹ * B n ω) (c n ω) := by
      calc U n ω = mulVecE ((A n ω)⁻¹ * A n ω) (U n ω) := by
            rw [Matrix.nonsing_inv_mul _ hu, an_one_mulVecE]
        _ = _ := by rw [← an_mulVecE_mulVecE, h1, an_mulVecE_neg, an_mulVecE_mulVecE]
    rw [hU, slutsky_mulVecE_sub]
    abel

/-- Hayashi, p. 484 (from (7.3.43) "by Lemma 2.4(a)"): under the hypotheses of `an_taylor`, if the
`Uₙ` are measurable then `Uₙ →d −A₀⁻¹B₀Z`. -/
theorem an_limit {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U : ℕ → Ω → EuclideanSpace ℝ ι} {c : ℕ → Ω → EuclideanSpace ℝ κ}
    {Z : Ω' → EuclideanSpace ℝ κ} (hc : TendstoInDistribution c atTop Z (fun _ => P) P')
    {A : ℕ → Ω → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ} (hA : PlimMat P A A₀) (hA₀ : A₀.det ≠ 0)
    {B : ℕ → Ω → Matrix ι κ ℝ} {B₀ : Matrix ι κ ℝ} (hB : PlimMat P B B₀)
    (hgood : Tendsto (fun n => P {ω | mulVecE (A n ω) (U n ω) ≠ -mulVecE (B n ω) (c n ω)})
      atTop (𝓝 0)) (hU : ∀ n, AEMeasurable (U n) P) :
    TendstoInDistribution U atTop (fun ω => -mulVecE (A₀⁻¹ * B₀) (Z ω)) (fun _ => P) P' := by
  have hV := hc.continuous_comp (g := fun z => -mulVecE (A₀⁻¹ * B₀) z)
    (slutsky_continuous_mulVecE _).neg
  refine tendstoInDistribution_of_tendstoInMeasure_sub U _ hV ?_ hU
  refine (an_taylor hc hA hA₀ hB hgood).congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [sub_eq_add_neg]

/-- The limit law: if `Z ~ N(0, S)` then `−MZ ~ N(0, MSM')`. -/
theorem an_law {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P' : Measure Ω'} {Z : Ω' → EuclideanSpace ℝ κ} {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') (M : Matrix ι κ ℝ) :
    HasLaw (fun ω => -mulVecE M (Z ω)) (multivariateGaussian 0 (M * S * M.transpose)) P' := by
  have h := slutsky_map_multivariateGaussian_mulVecE (-M) hS
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at h
  have hf : (fun ω => -mulVecE M (Z ω)) = mulVecE (-M) ∘ Z := by
    funext ω
    simp [an_neg_mulVecE]
  rw [hf]
  exact HasLaw.comp ⟨(slutsky_continuous_mulVecE _).aemeasurable, h⟩ hZ

/-- Plims of constant random matrices. -/
theorem an_plimMat_const {ι κ : Type*} {P : Measure Ω} (A : Matrix ι κ ℝ) :
    PlimMat P (fun _ _ => A) A := fun i j => by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have he : {ω : Ω | ε ≤ dist (A i j) (A i j)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω h => absurd (h.trans_eq (dist_self _)) (not_le.2 hε)
  simp only [he, measure_empty]
  exact tendsto_const_nhds

/-! ### Proposition 7.8 -/

omit [MeasurableSpace Ω] in
/-- The sample Hessian of the M-estimator objective is the M-estimator objective of the Hessian
entries: `∂²Qₙ(θ)/∂θᵢ∂θⱼ = (1/n) Σ H(w_t; θ)ᵢⱼ`. -/
theorem an_sampleJac_eq {p q : ℕ} (X : ℕ → Ω → E)
    (D2 : E → (Fin p → ℝ) → Fin q → (Fin p → ℝ) →L[ℝ] ℝ) (n : ℕ) (ω : Ω) (θ : Fin p → ℝ)
    (i : Fin q) (j : Fin p) :
    gm_sampleJac X D2 n ω θ i j = mObjective (fun x θ => gm_jacobian (D2 x θ) i j) X n ω θ := by
  simp [gm_sampleJac, gm_jacobian, gm_sampleDeriv, mObjective]

/-- **Proposition 7.8** (asymptotic normality of M-estimators; Hayashi, pp. 472–473), with
condition (4) in its uniform form (7.3.8) (p. 472: "if you can directly verify (7.3.8), then
there is no need to verify the dominance condition"). Let `θ̂` be a measurable M-estimator,
maximising `Qₙ(θ) = (1/n) Σ m(w_t; θ)` over `Θ`, consistent for `θ₀`. Suppose (1) a ball
`B(θ₀, r)` lies in `Θ`; (2) `m(w; ·)` is twice differentiable on the ball, with gradient `Dm`
(score `s(w; θ)ᵢ = Dm(w; θ)eᵢ`) and Hessian rows `D2`; (3) `√n (1/n) Σ s(w_t; θ₀) →d Z` with
`Z ~ N(0, Σ)`; (4) the sample Hessian `(1/n) Σ H(w_t; θ)` converges uniformly in probability on
the ball to `Ψ(θ)`, continuous at `θ₀`; (5) `Ψ = Ψ(θ₀)` is nonsingular. Then
(a) the Taylor expansion (7.3.43): `√n(θ̂ − θ₀) = −Ψ⁻¹ √n (1/n) Σ s(w_t; θ₀) + o_p`;
(b) `√n(θ̂ − θ₀) →d −Ψ⁻¹Z`; (c) the limit is `N(0, Ψ⁻¹ΣΨ⁻¹')` ((7.3.10); `Ψ⁻¹' = Ψ⁻¹` for a
symmetric Hessian, `prop_7_8_symm`). -/
theorem prop_7_8_unif {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {p : ℕ} {Θ : Set (Fin p → ℝ)}
    {m : E → (Fin p → ℝ) → ℝ} {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (mObjective m X) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    {r : ℝ} (hr : 0 < r) (hball : ball θ₀ r ⊆ Θ)
    {Dm : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i,
      HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2 x θ i) θ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)) atTop Z
      (fun _ => P) P')
    {Ψ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => Ψ θ i j) (ball θ₀ r))
    (hΨc : ∀ i j, ContinuousAt (fun θ => Ψ θ i j) θ₀) (hΨ : (Ψ θ₀).det ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) +
      mulVecE (Ψ θ₀)⁻¹ (WithLp.toLp 2
        (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)))
      atTop 0 ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      (fun ω => -mulVecE (Ψ θ₀)⁻¹ (Z ω)) (fun _ => P) P' ∧
    HasLaw (fun ω => -mulVecE (Ψ θ₀)⁻¹ (Z ω))
      (multivariateGaussian 0 ((Ψ θ₀)⁻¹ * S * ((Ψ θ₀)⁻¹).transpose)) P' := by
  classical
  set sc : E → (Fin p → ℝ) → Fin p → ℝ := fun x θ i => Dm x θ (Pi.single i 1) with hscdef
  -- the row-wise mean values of the sample score
  have hsx : ∀ n ω, ∃ s : Fin p → ℝ, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      (θh n ω ∈ ball θ₀ r → gm_sampleMoment X sc n ω (θh n ω) = gm_sampleMoment X sc n ω θ₀ +
        (mvJac (gm_sampleDeriv X D2 n ω) θ₀ (θh n ω) s).mulVec (θh n ω - θ₀)) := by
    intro n ω
    by_cases hb : θh n ω ∈ ball θ₀ r
    · obtain ⟨s, hs, heq⟩ := eq_7_3_5 (h := gm_sampleMoment X sc n ω)
        (Dh := gm_sampleDeriv X D2 n ω) (fun θ hθ i =>
          gm_hasFDerivAt_sampleMoment (fun x i' => hd2 x θ hθ i') n ω i) hb
      exact ⟨s, hs, fun _ => heq⟩
    · exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun h' => absurd h' hb⟩
  choose s hs01 hsexp using hsx
  set θb : Fin p → ℕ → Ω → Fin p → ℝ := fun i n ω => θ₀ + s n ω i • (θh n ω - θ₀) with hθbdef
  set A : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω => Matrix.of fun i j => gm_sampleJac X D2 n ω (θb i n ω) i j with hAdef
  have hAm : ∀ n ω, mvJac (gm_sampleDeriv X D2 n ω) θ₀ (θh n ω) (s n ω) = A n ω := by
    intro n ω
    rfl
  have hA : PlimMat P A (Ψ θ₀) := footnote_11_rows (ball_mem_nhds θ₀ hr) hu hΨc
    fun i => mv_consistent hcons fun n ω => mv_dist_le (hs01 n ω i)
  set U : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) with hUdef
  set c : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω => WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X sc n ω θ₀) with hcdef
  have hgood : Tendsto (fun n => P {ω | mulVecE (A n ω) (U n ω) ≠
      -mulVecE ((fun _ _ => (1 : Matrix (Fin p) (Fin p) ℝ)) n ω) (c n ω)}) atTop (𝓝 0) := by
    have hc := (tendstoInMeasure_iff_dist.1 hcons) r hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    have hb : θh n ω ∈ ball θ₀ r := mem_ball.2 (not_le.1 hlt)
    apply hω
    have hfoc := eq_7_3_4 (Dm := Dm) (fun x => hd1 x _ hb) (Filter.mem_of_superset
      (isOpen_ball.mem_nhds hb) hball) ((hθh n ω).2)
    have hexp := hsexp n ω hb
    rw [hfoc, hAm] at hexp
    have hmv : (A n ω).mulVec (θh n ω - θ₀) = -gm_sampleMoment X sc n ω θ₀ := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hexp.symm
    simp only [hUdef, hcdef, mulVecE, WithLp.ofLp_toLp, Matrix.mulVec_smul, hmv,
      smul_neg]
    simp [Matrix.one_mulVec]
  have hB := an_plimMat_const (P := P) (1 : Matrix (Fin p) (Fin p) ℝ)
  have hUm : ∀ n, AEMeasurable (U n) P := fun n =>
    ((PiLp.continuous_toLp 2 _).measurable.comp
      (((hθm n).sub measurable_const).const_smul (Real.sqrt (n : ℝ)))).aemeasurable
  have h1 := an_taylor hclt hA hΨ hB hgood
  have h2 := an_limit hclt hA hΨ hB hgood hUm
  rw [Matrix.mul_one] at h1 h2
  exact ⟨h1, h2, an_law hS hZ _⟩

/-- Hayashi, (7.3.10), p. 472: for a symmetric `Ψ` (a Hessian, by the symmetry of second
derivatives) the sandwich `Ψ⁻¹ΣΨ⁻¹'` of `prop_7_8_unif` is the printed `Ψ⁻¹ΣΨ⁻¹`. -/
theorem prop_7_8_symm {p : ℕ} {Ψ : Matrix (Fin p) (Fin p) ℝ} (hΨ : Ψ.transpose = Ψ)
    (S : Matrix (Fin p) (Fin p) ℝ) : Ψ⁻¹ * S * (Ψ⁻¹).transpose = Ψ⁻¹ * S * Ψ⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hΨ]

/-- Uniform convergence in probability over a set gives it over every subset. -/
theorem an_unif_mono {T F : Type*} [PseudoMetricSpace F] {P : Measure Ω} {Q : ℕ → Ω → T → F}
    {Q₀ : T → F} {N N' : Set T} (hu : UnifTendstoInProb P Q Q₀ N) (hN : N' ⊆ N) :
    UnifTendstoInProb P Q Q₀ N' := fun ε hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hu ε hε) (fun _ => zero_le)
    fun _ => measure_mono fun _ ⟨θ, hθ, h⟩ => ⟨θ, hN hθ, h⟩

/-- Hayashi, p. 472 and condition (4) of Proposition 7.8 (p. 473) (and condition (4) of
Proposition 7.10, p. 480, for a `q × p` Jacobian): with ergodic stationary data, Hessian
(Jacobian) entries `H(w; θ)ᵢⱼ` continuous on a closed ball `B̄(θ₀, ρ)` and measurable in `w`,
and the local dominance condition `|H(w; θ)ᵢⱼ| ≤ d(w)`, `E d(w_t) < ∞` (envelope form of
`E sup_N ‖H(w_t; θ)‖ < ∞`), the sample Hessian converges uniformly in probability to `E H(w_t; θ)`
on the open ball `B(θ₀, ρ)`, and `E H(w_t; θ)` is continuous at `θ₀` (Lemma 7.2). -/
theorem an_hessian_unif {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace E]
    {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X)
    (herg : IsErgodicProc P X) {p q : ℕ} {D2 : E → (Fin p → ℝ) → Fin q → (Fin p → ℝ) →L[ℝ] ℝ}
    {θ₀ : Fin p → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hHc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (D2 x θ) i j) (closedBall θ₀ ρ))
    (hHm : ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, Measurable fun x => gm_jacobian (D2 x θ) i j)
    {d : E → ℝ} (hdi : Integrable (fun ω => d (X 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, |gm_jacobian (D2 x θ) i j| ≤ d x) (i : Fin q)
    (j : Fin p) :
    UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => gm_popJac P X D2 θ i j) (ball θ₀ ρ) ∧
      ContinuousAt (fun θ => gm_popJac P X D2 θ i j) θ₀ := by
  obtain ⟨hu, hc⟩ := lemma_7_2 hX hst herg (isCompact_closedBall θ₀ ρ) (fun x => hHc x i j)
    (fun θ hθ => hHm θ hθ i j) hdi (fun x θ hθ => hdom x θ hθ i j)
  refine ⟨?_, ?_⟩
  · have h := an_unif_mono hu ball_subset_closedBall
    simp only [UnifTendstoInProb, an_sampleJac_eq] at h ⊢
    simpa [gm_popJac] using h
  · have h := hc.continuousAt (closedBall_mem_nhds θ₀ hρ)
    simpa [gm_popJac] using h

/-- **Proposition 7.8** (asymptotic normality of M-estimators; Hayashi, pp. 472–473), as printed:
ergodic stationary `{w_t}`, a measurable M-estimator `θ̂` consistent for `θ₀` (by Proposition 7.3
or 7.4), (1) `θ₀` interior (`B(θ₀, r) ⊆ Θ`), (2) `m(w; θ)` twice differentiable on the ball with
Hessian entries continuous on `B̄(θ₀, ρ)`, `ρ < r`, (3) `√n (1/n) Σ s(w_t; θ₀) →d N(0, Σ)`,
(4) the local dominance condition on the Hessian on `B̄(θ₀, ρ)` (envelope form), and (5)
`E[H(w_t; θ₀)]` nonsingular. Then `√n(θ̂ − θ₀) = −E[H]⁻¹ √n (1/n) Σ s(w_t; θ₀) + o_p` and
`√n(θ̂ − θ₀) →d N(0, E[H]⁻¹ Σ E[H]⁻¹')`. -/
theorem prop_7_8 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace E] {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X) {p : ℕ} {Θ : Set (Fin p → ℝ)}
    {m : E → (Fin p → ℝ) → ℝ} {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (mObjective m X) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    {r : ℝ} (hball : ball θ₀ r ⊆ Θ)
    {Dm : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i,
      HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2 x θ i) θ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hHc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (D2 x θ) i j) (closedBall θ₀ ρ))
    (hHm : ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, Measurable fun x => gm_jacobian (D2 x θ) i j)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)) atTop Z
      (fun _ => P) P')
    {d : E → ℝ} (hdi : Integrable (fun ω => d (X 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, |gm_jacobian (D2 x θ) i j| ≤ d x)
    (hΨ : (gm_popJac P X D2 θ₀).det ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) +
      mulVecE (gm_popJac P X D2 θ₀)⁻¹ (WithLp.toLp 2
        (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)))
      atTop 0 ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      (fun ω => -mulVecE (gm_popJac P X D2 θ₀)⁻¹ (Z ω)) (fun _ => P) P' ∧
    HasLaw (fun ω => -mulVecE (gm_popJac P X D2 θ₀)⁻¹ (Z ω))
      (multivariateGaussian 0 ((gm_popJac P X D2 θ₀)⁻¹ * S *
        ((gm_popJac P X D2 θ₀)⁻¹).transpose)) P' := by
  have hsub : ball θ₀ ρ ⊆ ball θ₀ r := ball_subset_ball hρr.le
  have hH := an_hessian_unif hX hst herg hρ hHc hHm hdi hdom
  exact prop_7_8_unif hθh hθm hcons hρ (hsub.trans hball) (fun x θ hθ => hd1 x θ (hsub hθ))
    (fun x θ hθ => hd2 x θ (hsub hθ)) hS hZ hclt (fun i j => (hH i j).1) (fun i j => (hH i j).2)
    hΨ

/-- Hayashi, (7.3.11), p. 474: with `θ̂ →p θ₀`, condition (4) of Proposition 7.8 (here in its
uniform form) and a consistent `Σ̂`, the sandwich estimator
`{(1/n) Σ H(w_t; θ̂)}⁻¹ Σ̂ {(1/n) Σ H(w_t; θ̂)}⁻¹` is consistent for `Ψ⁻¹ΣΨ⁻¹`. -/
theorem eq_7_3_11 {P : Measure Ω} {X : ℕ → Ω → E} {p : ℕ} {θh : ℕ → Ω → (Fin p → ℝ)}
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hr : 0 < r)
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    {Ψ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => Ψ θ i j) (ball θ₀ r))
    (hΨc : ∀ i j, ContinuousAt (fun θ => Ψ θ i j) θ₀) (hΨ : (Ψ θ₀).det ≠ 0)
    {Sh : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hSh : PlimMat P Sh S) :
    PlimMat P (fun n ω => (gm_sampleJac X D2 n ω (θh n ω))⁻¹ * Sh n ω *
      (gm_sampleJac X D2 n ω (θh n ω))⁻¹) ((Ψ θ₀)⁻¹ * S * (Ψ θ₀)⁻¹) := by
  have hH := footnote_11_mat (ball_mem_nhds θ₀ hr) hu hΨc hcons
  have hinv := cmt_plimMat_inv hH hΨ
  exact cmt_plimMat_mul (cmt_plimMat_mul hinv hSh) hinv

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic normality of (conditional) ML and Hansen's Theorem 22.4 (Hayashi §7.3, pp. 474–476;
Analytical Exercise 2, pp. 502–503; Hansen §§22.6, 22.8)

* `eq_7_3_12`: for i.i.d. data and a square-integrable score with mean zero,
  `√n (1/n) Σ s(w_t; θ₀) →d N(0, E[ss'])` (Lindeberg–Lévy; Miao's `lemma_12_1_1_iid`).
* `exercise_7_2_a`, `exercise_7_2_b`, `exercise_7_2_hessian` (Analytical Exercise 2): if
  `∫ f(y | x; θ) dy = 1` near `θ₀` and differentiation under the integral is justified by
  integrable bounds on the first and second derivatives of `f` (Newey–McFadden Lemma 3.6, the
  "technical condition" of p. 475), then `∫ s(w; θ) f(y | x; θ) dy = 0` and
  `−∫ H(w; θ₀) f dy = ∫ s s' f dy` (the conditional score has mean zero and the conditional
  information matrix equality holds), where `s = ∂ log f/∂θ` and `H = ∂² log f/∂θ∂θ'`.
* `prop_7_9`: **Proposition 7.9** for i.i.d. data: `√n(θ̂ − θ₀) →d N(0, −E[H]⁻¹)`, and
  `−E[H]⁻¹ = E[ss']⁻¹` ((7.3.13), `eq_7_3_13`).
* `eq_7_3_14`, `eq_7_3_15`: the two estimators of `Avar(θ̂)`; the second under a uniform
  convergence condition on the outer product of the scores (the "additional assumption" the text
  cites from Newey–McFadden Theorem 4.4).
* `eq_22_3`: the population first-order condition `E ψ(θ₀) = 0` at an interior minimiser of
  `S(θ) = E ρ(θ)` (Hansen (22.3)), with the interchange justified by an integrable bound.
* `theorem_22_4`: **Hansen Theorem 22.4** for i.i.d. data with a continuously differentiable
  score (Hansen's Lipschitz Assumption 4 is replaced by differentiability of `ψ` with a dominated,
  continuous derivative: the Lipschitz route needs the stochastic equicontinuity of PSE
  Theorem 18.5, an empirical-process result deferred by proposal decision 6). `V = Q⁻¹ΩQ⁻¹`.
* `eq_22_5`: the sandwich estimator `V̂ = Q̂⁻¹Ω̂Q̂⁻¹` of Hansen (22.5) is consistent.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Miao.StructuralEstimation Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω]

/-! ### The central limit theorem for the score -/

/-- `(−M)⁻¹ = −M⁻¹`. -/
theorem cml_inv_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.det ≠ 0) : (-M)⁻¹ = -M⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM)])

/-- Miao's `gm_covMat` (the matrix `E[uu']`) is symmetric. -/
theorem cml_covMat_transpose {p : ℕ} (P : Measure Ω) (X : ℕ → Ω → E) (u : E → Fin p → ℝ) :
    (gm_covMat P X u).transpose = gm_covMat P X u := by
  ext i j
  simp [gm_covMat, mul_comm]

/-- Hayashi, (7.3.12), p. 474 (the Lindeberg–Lévy CLT for the score): for i.i.d. `w_t` and a
measurable `s(·; θ₀)` with `E s(w_t; θ₀)ᵢ² < ∞` and `E s(w_t; θ₀) = 0`,
`√n (1/n) Σ s(w_t; θ₀) →d N(0, Σ)`, `Σ = E[s(w_t; θ₀) s(w_t; θ₀)']`. A corollary of Miao's
`lemma_12_1_1_iid`. -/
theorem eq_7_3_12 [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → E} (hW : RandomSample P W) {p q : ℕ} {s : E → (Fin p → ℝ) → Fin q → ℝ}
    {θ₀ : Fin p → ℝ} (hsm : Measurable fun x => s x θ₀)
    (hL2 : ∀ i, MemLp (fun ω => s (W 0 ω) θ₀ i) 2 P)
    (hmean : ∀ i, ∫ ω, s (W 0 ω) θ₀ i ∂P = 0) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment W s n ω θ₀)) atTop id (fun _ => P)
      (multivariateGaussian 0 (gm_covMat P W fun x => s x θ₀)) :=
  lemma_12_1_1_iid hW.measurable hW.indep hW.identDistrib hsm hL2 hmean

/-! ### Analytical Exercise 2: score identities -/

/-- Differentiating `∫ f(y; θ) dν(y) = c` under the integral sign (Hayashi, Analytical Exercise
2(a), p. 502, with `c = 1`; also used with `c = 0` for 2(b)): if `f(y; θ)` is integrable,
`f(y; ·)` has derivative `Df(y; θ)` on a ball, dominated by an integrable `b`, and the integral is
constant on the ball, then `∫ Df(y; θ) dν(y) = 0` at every `θ` of the ball. -/
theorem exercise_7_2_deriv {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {p : ℕ}
    {f : Y → (Fin p → ℝ) → ℝ} {Df : Y → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {θ₀ : Fin p → ℝ} {r : ℝ} {c : ℝ} (hconst : ∀ θ ∈ ball θ₀ r, ∫ y, f y θ ∂ν = c)
    (hfi : ∀ θ ∈ ball θ₀ r, Integrable (fun y => f y θ) ν)
    (hDfm : ∀ θ ∈ ball θ₀ r, AEStronglyMeasurable (fun y => Df y θ) ν)
    {b : Y → ℝ} (hbi : Integrable b ν) (hb : ∀ y, ∀ θ ∈ ball θ₀ r, ‖Df y θ‖ ≤ b y)
    (hd : ∀ y, ∀ θ ∈ ball θ₀ r, HasFDerivAt (f y) (Df y θ) θ) {θ : Fin p → ℝ}
    (hθ : θ ∈ ball θ₀ r) : ∫ y, Df y θ ∂ν = 0 := by
  have hs : ball θ₀ r ∈ 𝓝 θ := isOpen_ball.mem_nhds hθ
  have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun θ y => f y θ)
    (F' := fun θ y => Df y θ) hs
    (Filter.eventually_of_mem hs fun θ' hθ' => (hfi θ' hθ').aestronglyMeasurable) (hfi θ hθ)
    (hDfm θ hθ) (ae_of_all _ fun y θ' hθ' => hb y θ' hθ') hbi
    (ae_of_all _ fun y θ' hθ' => hd y θ' hθ')
  have h2 : HasFDerivAt (fun θ' => ∫ y, f y θ' ∂ν) (0 : (Fin p → ℝ) →L[ℝ] ℝ) θ :=
    (hasFDerivAt_const c θ).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs fun θ' hθ' => hconst θ' hθ')
  exact h1.unique h2

/-- A density integrates to one, so it is integrable. -/
theorem cml_integrable_of_density {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {g : Y → ℝ} (h : ∫ y, g y ∂ν = 1) : Integrable g ν :=
  Integrable.of_integral_ne_zero (by rw [h]; exact one_ne_zero)

/-- Hayashi, Analytical Exercise 2(a), p. 502: for a positive density `f(y | x; θ)` (any fixed
`x`), `∫ f dy = 1` near `θ₀` and an integrable bound on `∂f/∂θ`, the score
`s(w; θ) = ∂ log f/∂θ = (∂f/∂θ)/f` satisfies `∫ s(w; θ) f(y | x; θ) dy = 0`; at `θ = θ₀` this is
`E[s(w; θ₀) | x] = 0`. -/
theorem exercise_7_2_a {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {p : ℕ}
    {f : Y → (Fin p → ℝ) → ℝ} {Df : Y → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {θ₀ : Fin p → ℝ} {r : ℝ} (hpos : ∀ y θ, 0 < f y θ)
    (hdens : ∀ θ ∈ ball θ₀ r, ∫ y, f y θ ∂ν = 1)
    (hDfm : ∀ θ ∈ ball θ₀ r, AEStronglyMeasurable (fun y => Df y θ) ν)
    {b : Y → ℝ} (hbi : Integrable b ν) (hb : ∀ y, ∀ θ ∈ ball θ₀ r, ‖Df y θ‖ ≤ b y)
    (hd : ∀ y, ∀ θ ∈ ball θ₀ r, HasFDerivAt (f y) (Df y θ) θ) {θ : Fin p → ℝ}
    (hθ : θ ∈ ball θ₀ r) (i : Fin p) :
    ∫ y, Df y θ (Pi.single i 1) / f y θ * f y θ ∂ν = 0 := by
  have h0 := exercise_7_2_deriv hdens (fun θ hθ => cml_integrable_of_density (hdens θ hθ)) hDfm
    hbi hb hd hθ
  have hDi : Integrable (fun y => Df y θ) ν :=
    Integrable.mono' hbi (hDfm θ hθ) (ae_of_all _ fun y => hb y θ hθ)
  have e : (fun y => Df y θ (Pi.single i 1) / f y θ * f y θ) = fun y => Df y θ (Pi.single i 1) :=
    funext fun y => div_mul_cancel₀ _ (hpos y θ).ne'
  rw [e, ← ContinuousLinearMap.integral_apply hDi, h0]
  rfl

/-- Hayashi, Analytical Exercise 2, p. 502: the Hessian of `log f`. If `f(y; ·) > 0` has derivative
`Df` near `θ` and `θ ↦ Df(y; θ)eᵢ` has derivative `D2f(y; θ)ᵢ`, then the score
`sᵢ = (Df eᵢ)/f` has derivative `D2fᵢ/f − sᵢ (Df/f)`, whose `j`-th entry is
`H(w; θ)ᵢⱼ = (D2fᵢ eⱼ)/f − sᵢ sⱼ`; equivalently (p. 503)
`∂[s(w; θ) f]/∂θ' = H f + s s' f`. -/
theorem exercise_7_2_hessian {Y : Type*} {p : ℕ} {f : Y → (Fin p → ℝ) → ℝ}
    {Df : Y → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2f : Y → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ} {y : Y} {θ : Fin p → ℝ}
    (hpos : 0 < f y θ) (hd : HasFDerivAt (f y) (Df y θ) θ)
    (hd2 : ∀ i, HasFDerivAt (fun θ' => Df y θ' (Pi.single i 1)) (D2f y θ i) θ) (i j : Fin p) :
    HasFDerivAt (fun θ' => Df y θ' (Pi.single i 1) / f y θ')
      ((f y θ)⁻¹ • D2f y θ i - (Df y θ (Pi.single i 1) / f y θ * (f y θ)⁻¹) • Df y θ) θ ∧
    ((f y θ)⁻¹ • D2f y θ i - (Df y θ (Pi.single i 1) / f y θ * (f y θ)⁻¹) • Df y θ)
        (Pi.single j 1) * f y θ + Df y θ (Pi.single i 1) / f y θ *
          (Df y θ (Pi.single j 1) / f y θ) * f y θ = D2f y θ i (Pi.single j 1) := by
  have hne := hpos.ne'
  refine ⟨?_, ?_⟩
  · have h := (hd2 i).mul ((hasDerivAt_inv hne).comp_hasFDerivAt θ hd)
    convert h using 1
    · funext θ'
      simp [div_eq_mul_inv]
    · ext v
      simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add, Pi.sub_apply,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply]
      field_simp
      ring
  · simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- Hayashi, Analytical Exercise 2(b), p. 502–503, the (conditional) **information matrix
equality** `−E[H(w; θ₀) | x] = E[s(w; θ₀)s(w; θ₀)' | x]`: with `∫ f dy = 1` near `θ₀`,
integrable bounds on the first and second derivatives of `f` (so both interchanges of
differentiation and integration are legal) and `E[sᵢsⱼ | x] < ∞`,
`−∫ Hᵢⱼ f dy = ∫ sᵢ sⱼ f dy` with `H` as in `exercise_7_2_hessian`. -/
theorem exercise_7_2_b {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {p : ℕ}
    {f : Y → (Fin p → ℝ) → ℝ} {Df : Y → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2f : Y → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    {θ₀ : Fin p → ℝ} {r : ℝ} (hr : 0 < r) (hpos : ∀ y θ, 0 < f y θ)
    (hdens : ∀ θ ∈ ball θ₀ r, ∫ y, f y θ ∂ν = 1)
    (hDfm : ∀ θ ∈ ball θ₀ r, AEStronglyMeasurable (fun y => Df y θ) ν)
    (hD2m : ∀ i, ∀ θ ∈ ball θ₀ r, AEStronglyMeasurable (fun y => D2f y θ i) ν)
    {b b2 : Y → ℝ} (hbi : Integrable b ν) (hb : ∀ y, ∀ θ ∈ ball θ₀ r, ‖Df y θ‖ ≤ b y)
    (hb2i : Integrable b2 ν) (hb2 : ∀ y, ∀ θ ∈ ball θ₀ r, ∀ i, ‖D2f y θ i‖ ≤ b2 y)
    (hd : ∀ y, ∀ θ ∈ ball θ₀ r, HasFDerivAt (f y) (Df y θ) θ)
    (hd2 : ∀ y, ∀ θ ∈ ball θ₀ r, ∀ i,
      HasFDerivAt (fun θ' => Df y θ' (Pi.single i 1)) (D2f y θ i) θ) (i j : Fin p)
    (hss : Integrable (fun y => Df y θ₀ (Pi.single i 1) / f y θ₀ *
      (Df y θ₀ (Pi.single j 1) / f y θ₀) * f y θ₀) ν) :
    -∫ y, ((f y θ₀)⁻¹ • D2f y θ₀ i - (Df y θ₀ (Pi.single i 1) / f y θ₀ * (f y θ₀)⁻¹) •
        Df y θ₀) (Pi.single j 1) * f y θ₀ ∂ν =
      ∫ y, Df y θ₀ (Pi.single i 1) / f y θ₀ * (Df y θ₀ (Pi.single j 1) / f y θ₀) *
        f y θ₀ ∂ν := by
  have hθ₀ : θ₀ ∈ ball θ₀ r := mem_ball_self hr
  have hDi : ∀ θ ∈ ball θ₀ r, Integrable (fun y => Df y θ) ν := fun θ hθ =>
    Integrable.mono' hbi (hDfm θ hθ) (ae_of_all _ fun y => hb y θ hθ)
  have hDie : ∀ θ ∈ ball θ₀ r, Integrable (fun y => Df y θ (Pi.single i 1)) ν := fun θ hθ =>
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).integrable_comp (hDi θ hθ)
  -- `θ ↦ ∫ Df(y; θ)eᵢ dν` vanishes on the ball, so its derivative `∫ D2f(y; θ₀)ᵢ dν` is zero
  have hz : ∀ θ ∈ ball θ₀ r, ∫ y, Df y θ (Pi.single i 1) ∂ν = 0 := fun θ hθ => by
    rw [← ContinuousLinearMap.integral_apply (hDi θ hθ),
      exercise_7_2_deriv hdens (fun θ hθ => cml_integrable_of_density (hdens θ hθ)) hDfm hbi hb
        hd hθ]
    rfl
  have h2 : ∫ y, D2f y θ₀ i ∂ν = 0 :=
    exercise_7_2_deriv (f := fun y θ => Df y θ (Pi.single i 1)) (Df := fun y θ => D2f y θ i)
      hz hDie (fun θ hθ => hD2m i θ hθ) hb2i (fun y θ hθ => hb2 y θ hθ i)
      (fun y θ hθ => hd2 y θ hθ i) hθ₀
  have hD2i : Integrable (fun y => D2f y θ₀ i) ν :=
    Integrable.mono' hb2i (hD2m i θ₀ hθ₀) (ae_of_all _ fun y => hb2 y θ₀ hθ₀ i)
  have h3 : ∫ y, D2f y θ₀ i (Pi.single j 1) ∂ν = 0 := by
    rw [← ContinuousLinearMap.integral_apply hD2i, h2]
    rfl
  have hD2ie : Integrable (fun y => D2f y θ₀ i (Pi.single j 1)) ν :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).integrable_comp hD2i
  have e : (fun y => ((f y θ₀)⁻¹ • D2f y θ₀ i - (Df y θ₀ (Pi.single i 1) / f y θ₀ *
      (f y θ₀)⁻¹) • Df y θ₀) (Pi.single j 1) * f y θ₀) = fun y =>
      D2f y θ₀ i (Pi.single j 1) - Df y θ₀ (Pi.single i 1) / f y θ₀ *
        (Df y θ₀ (Pi.single j 1) / f y θ₀) * f y θ₀ := by
    funext y
    rw [← (exercise_7_2_hessian (hpos y θ₀) (hd y θ₀ hθ₀) (fun i' => hd2 y θ₀ hθ₀ i') i j).2]
    ring
  rw [e, integral_sub hD2ie hss, h3, zero_sub, neg_neg]

/-! ### Proposition 7.9 -/

/-- Hayashi, (7.3.13), p. 474: with the information matrix equality `−Ψ = Σ` (`Σ = E[ss']`
symmetric, `Ψ = E[H]` nonsingular) the sandwich of Proposition 7.8 simplifies in two ways:
`Ψ⁻¹ΣΨ⁻¹' = −Ψ⁻¹ = Σ⁻¹`. -/
theorem eq_7_3_13 {p : ℕ} {Ψ S : Matrix (Fin p) (Fin p) ℝ} (hΨ : Ψ.det ≠ 0)
    (hS : S.transpose = S) (hime : -Ψ = S) :
    Ψ⁻¹ * S * (Ψ⁻¹).transpose = -Ψ⁻¹ ∧ -Ψ⁻¹ = S⁻¹ := by
  have hΨs : Ψ.transpose = Ψ := by
    have h : (-Ψ).transpose = -Ψ := by rw [hime, hS]
    rw [Matrix.transpose_neg] at h
    exact neg_inj.1 h
  have hu : IsUnit Ψ.det := isUnit_iff_ne_zero.2 hΨ
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_nonsing_inv, hΨs, ← hime, Matrix.mul_neg, Matrix.nonsing_inv_mul _ hu,
      Matrix.neg_mul, Matrix.one_mul]
  · rw [← hime, cml_inv_neg hΨ]

/-- **Proposition 7.9** (asymptotic normality of conditional ML; Hayashi, p. 475). Let `{w_t}` be
i.i.d. and `θ̂` a measurable (conditional) ML estimator, maximising
`Qₙ(θ) = (1/n) Σ m(w_t; θ)` (`m = log f(y_t | x_t; θ)`), consistent for `θ₀` (Proposition 7.5
or 7.6). Suppose (1) `B(θ₀, r) ⊆ Θ`; (2) `m(w; ·)` twice differentiable on the ball, with Hessian
entries continuous on `B̄(θ₀, ρ)`, `ρ < r`; (3) `E s(w_t; θ₀) = 0` and `−E H(w_t; θ₀) =
E[s s']` (with `E sᵢ² < ∞`); (4) local dominance of the Hessian on `B̄(θ₀, ρ)`; (5) `E H(w_t; θ₀)`
nonsingular. Then `√n(θ̂ − θ₀) →d N(0, −E[H]⁻¹)` and `−E[H]⁻¹ = E[ss']⁻¹` ((7.3.13)). -/
theorem prop_7_9 {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace E]
    {W : ℕ → Ω → E} (hW : RandomSample P W) {p : ℕ} {Θ : Set (Fin p → ℝ)}
    {m : E → (Fin p → ℝ) → ℝ} {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (mObjective m W) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    {r : ℝ} (hball : ball θ₀ r ⊆ Θ)
    {Dm : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i,
      HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2 x θ i) θ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hHc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (D2 x θ) i j) (closedBall θ₀ ρ))
    (hHm : ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, Measurable fun x => gm_jacobian (D2 x θ) i j)
    (hsm : Measurable fun x => fun i => Dm x θ₀ (Pi.single i 1))
    (hL2 : ∀ i, MemLp (fun ω => Dm (W 0 ω) θ₀ (Pi.single i 1)) 2 P)
    (hmean : ∀ i, ∫ ω, Dm (W 0 ω) θ₀ (Pi.single i 1) ∂P = 0)
    (hime : -gm_popJac P W D2 θ₀ = gm_covMat P W fun x i => Dm x θ₀ (Pi.single i 1))
    {d : E → ℝ} (hdi : Integrable (fun ω => d (W 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, |gm_jacobian (D2 x θ) i j| ≤ d x)
    (hΨ : (gm_popJac P W D2 θ₀).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      id (fun _ => P) (multivariateGaussian 0 (-(gm_popJac P W D2 θ₀)⁻¹)) ∧
    -(gm_popJac P W D2 θ₀)⁻¹ = (gm_covMat P W fun x i => Dm x θ₀ (Pi.single i 1))⁻¹ := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  set S := gm_covMat P W fun x i => Dm x θ₀ (Pi.single i 1) with hSdef
  have hS : S.PosSemidef := gm_covMat_posSemidef hL2
  have hclt := eq_7_3_12 hW (s := fun x θ i => Dm x θ (Pi.single i 1)) hsm hL2 hmean
  obtain ⟨-, h2, h3⟩ := prop_7_8 (P' := multivariateGaussian 0 S) hW.measurable hst herg hθh hθm
    hcons hball hd1 hd2 hρ hρr hHc hHm hS HasLaw.id hclt hdi hdom hΨ
  obtain ⟨e1, e2⟩ := eq_7_3_13 hΨ (cml_covMat_transpose P W _) hime
  rw [e1] at h3
  exact ⟨slutsky_tendstoInDistribution_id_of_hasLaw h2 h3, e2⟩

/-- Hayashi, (7.3.14), p. 475: the first estimator of `Avar(θ̂)`, `−{(1/n) Σ H(w_t; θ̂)}⁻¹`, is
consistent for `−Ψ⁻¹` (by condition (4), here in its uniform form). -/
theorem eq_7_3_14 {P : Measure Ω} {X : ℕ → Ω → E} {p : ℕ} {θh : ℕ → Ω → (Fin p → ℝ)}
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hr : 0 < r)
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    {Ψ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => Ψ θ i j) (ball θ₀ r))
    (hΨc : ∀ i j, ContinuousAt (fun θ => Ψ θ i j) θ₀) (hΨ : (Ψ θ₀).det ≠ 0) :
    PlimMat P (fun n ω => -(gm_sampleJac X D2 n ω (θh n ω))⁻¹) (-(Ψ θ₀)⁻¹) := by
  have hH := footnote_11_mat (ball_mem_nhds θ₀ hr) hu hΨc hcons
  exact cmt_plimMat_comp (cmt_plimMat_inv hH hΨ) (g := fun M => -M) continuous_neg.continuousAt

/-- Hayashi, (7.3.15), p. 476: the second estimator of `Avar(θ̂)`,
`{(1/n) Σ s(w_t; θ̂)s(w_t; θ̂)'}⁻¹`, is consistent for `E[ss']⁻¹` under the "additional assumption"
the text cites (Newey–McFadden, Theorem 4.4), here: the sample outer product of the scores
converges uniformly in probability near `θ₀` to a limit continuous at `θ₀` and nonsingular
there. -/
theorem eq_7_3_15 {P : Measure Ω} {X : ℕ → Ω → E} {p : ℕ} {θh : ℕ → Ω → (Fin p → ℝ)}
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hr : 0 < r)
    {s : E → (Fin p → ℝ) → Fin p → ℝ} {Vf : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (mObjective (fun x θ => s x θ i * s x θ j) X)
      (fun θ => Vf θ i j) (ball θ₀ r))
    (hc : ∀ i j, ContinuousAt (fun θ => Vf θ i j) θ₀) (hVf : (Vf θ₀).det ≠ 0) :
    PlimMat P (fun n ω => (Matrix.of fun i j =>
      mObjective (fun x θ => s x θ i * s x θ j) X n ω (θh n ω))⁻¹) (Vf θ₀)⁻¹ := by
  have h := footnote_11_mat (H := fun n ω θ => Matrix.of fun i j =>
    mObjective (fun x θ => s x θ i * s x θ j) X n ω θ) (ball_mem_nhds θ₀ hr) hu hc hcons
  exact cmt_plimMat_inv h hVf

/-! ### Hansen §22.6 -/

/-- Hansen, (22.3), p. 766: if `θ₀` minimises `S(θ) = E ρ(Y, X, θ)` over a ball around it and
`ρ(·; θ)` is differentiable with derivative bounded by an integrable function on the ball (so that
`∂S/∂θ = E ψ`), then `E ψ(Y, X, θ₀) = 0`: the summands of (22.2) have mean zero. -/
theorem eq_22_3 {P : Measure Ω} {W₀ : Ω → E} {p : ℕ} {ρf : E → (Fin p → ℝ) → ℝ}
    {Dρ : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ} {θ₀ : Fin p → ℝ} {r : ℝ} (hr : 0 < r)
    (hρi : ∀ θ ∈ ball θ₀ r, Integrable (fun ω => ρf (W₀ ω) θ) P)
    (hDm : AEStronglyMeasurable (fun ω => Dρ (W₀ ω) θ₀) P)
    {b : Ω → ℝ} (hbi : Integrable b P) (hb : ∀ ω, ∀ θ ∈ ball θ₀ r, ‖Dρ (W₀ ω) θ‖ ≤ b ω)
    (hd : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (ρf x) (Dρ x θ) θ)
    (hmin : ∀ θ ∈ ball θ₀ r, ∫ ω, ρf (W₀ ω) θ₀ ∂P ≤ ∫ ω, ρf (W₀ ω) θ ∂P) (i : Fin p) :
    ∫ ω, Dρ (W₀ ω) θ₀ (Pi.single i 1) ∂P = 0 := by
  have hs : ball θ₀ r ∈ 𝓝 θ₀ := ball_mem_nhds θ₀ hr
  have hθ₀ : θ₀ ∈ ball θ₀ r := mem_ball_self hr
  have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun θ ω => ρf (W₀ ω) θ)
    (F' := fun θ ω => Dρ (W₀ ω) θ) hs
    (Filter.eventually_of_mem hs fun θ hθ => (hρi θ hθ).aestronglyMeasurable) (hρi θ₀ hθ₀) hDm
    (ae_of_all _ fun ω θ hθ => hb ω θ hθ) hbi (ae_of_all _ fun ω θ hθ => hd (W₀ ω) θ hθ)
  have hmin' : IsLocalMin (fun θ => ∫ ω, ρf (W₀ ω) θ ∂P) θ₀ :=
    Filter.eventually_of_mem hs fun θ hθ => hmin θ hθ
  have h0 := hmin'.hasFDerivAt_eq_zero h1
  have hDi : Integrable (fun ω => Dρ (W₀ ω) θ₀) P :=
    Integrable.mono' hbi hDm (ae_of_all _ fun ω => hb ω θ₀ hθ₀)
  rw [← ContinuousLinearMap.integral_apply hDi, h0]
  rfl

/-- **Theorem 22.4** (Hansen, p. 766), for i.i.d. data with a continuously differentiable score.
Let `θ̂` be a measurable m-estimator minimising `Sₙ(θ) = (1/n) Σ ρ(Yᵢ, Xᵢ, θ)` over `Θ`,
consistent for `θ₀` (Theorem 22.1), where `θ₀` minimises `S(θ) = E ρ` over `Θ`. Assume
(1) `E ψᵢ(θ₀)² < ∞`; (2) `Q = E ∂²ρ(θ₀)/∂θ∂θ' > 0`; (3)–(4) `ψ = ∂ρ/∂θ` is differentiable on a
ball with Hessian entries continuous and dominated on `B̄(θ₀, ρ₀)` (in place of the Lipschitz
condition, see the module docstring) and `‖ψ‖` dominated on the ball (so `∂S/∂θ = E ψ`);
(5) `B(θ₀, r) ⊆ Θ`. Then `√n(θ̂ − θ₀) →d N(0, V)`, `V = Q⁻¹ΩQ⁻¹`, `Ω = E[ψψ']`. -/
theorem theorem_22_4 {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace E]
    {W : ℕ → Ω → E} (hW : RandomSample P W) {p : ℕ} {Θ : Set (Fin p → ℝ)}
    {ρf : E → (Fin p → ℝ) → ℝ} {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsMEstimatorMin (mObjective ρf W) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    (hmin : ∀ θ ∈ Θ, ∫ ω, ρf (W 0 ω) θ₀ ∂P ≤ ∫ ω, ρf (W 0 ω) θ ∂P)
    {r : ℝ} (hr : 0 < r) (hball : ball θ₀ r ⊆ Θ)
    {Dρ : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2ρ : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (ρf x) (Dρ x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i,
      HasFDerivAt (fun θ' => Dρ x θ' (Pi.single i 1)) (D2ρ x θ i) θ)
    (hρi : ∀ θ ∈ ball θ₀ r, Integrable (fun ω => ρf (W 0 ω) θ) P)
    (hDm : AEStronglyMeasurable (fun ω => Dρ (W 0 ω) θ₀) P)
    {b : Ω → ℝ} (hbi : Integrable b P) (hb : ∀ ω, ∀ θ ∈ ball θ₀ r, ‖Dρ (W 0 ω) θ‖ ≤ b ω)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρr : ρ₀ < r)
    (hHc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (D2ρ x θ) i j) (closedBall θ₀ ρ₀))
    (hHm : ∀ θ ∈ closedBall θ₀ ρ₀, ∀ i j, Measurable fun x => gm_jacobian (D2ρ x θ) i j)
    {d : E → ℝ} (hdi : Integrable (fun ω => d (W 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ₀, ∀ i j, |gm_jacobian (D2ρ x θ) i j| ≤ d x)
    (hsm : Measurable fun x => fun i => Dρ x θ₀ (Pi.single i 1))
    (hL2 : ∀ i, MemLp (fun ω => Dρ (W 0 ω) θ₀ (Pi.single i 1)) 2 P)
    (hQ : (gm_popJac P W D2ρ θ₀).PosDef) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      id (fun _ => P) (multivariateGaussian 0 ((gm_popJac P W D2ρ θ₀)⁻¹ *
        (gm_covMat P W fun x i => Dρ x θ₀ (Pi.single i 1)) * (gm_popJac P W D2ρ θ₀)⁻¹)) := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  set Q := gm_popJac P W D2ρ θ₀ with hQdef
  set Om := gm_covMat P W fun x i => Dρ x θ₀ (Pi.single i 1) with hOmdef
  -- the maximisation form: `m = −ρ`
  have hθh' : IsExtremumEstimator (mObjective (fun x θ => -ρf x θ) W) Θ θh := by
    have h := (isMEstimatorMin_iff _ _ _).1 hθh
    have e : (fun n ω θ => -mObjective ρf W n ω θ) = mObjective (fun x θ => -ρf x θ) W := by
      funext n ω θ
      rw [mObjective_neg]
    rwa [e] at h
  have hmean : ∀ i, ∫ ω, Dρ (W 0 ω) θ₀ (Pi.single i 1) ∂P = 0 :=
    eq_22_3 hr hρi hDm hbi hb hd1 fun θ hθ => hmin θ (hball hθ)
  have hsm' : Measurable fun x => fun i => (-Dρ x θ₀) (Pi.single i 1) := hsm.neg
  have hL2' : ∀ i, MemLp (fun ω => (-Dρ (W 0 ω) θ₀) (Pi.single i 1)) 2 P := fun i =>
    (hL2 i).neg
  have hmean' : ∀ i, ∫ ω, (-Dρ (W 0 ω) θ₀) (Pi.single i 1) ∂P = 0 := fun i => by
    simp [integral_neg, hmean i]
  have hcov : (gm_covMat P W fun x i => (-Dρ x θ₀) (Pi.single i 1)) = Om := by
    ext i j
    simp [hOmdef, gm_covMat]
  have hclt := eq_7_3_12 hW (s := fun x θ i => (-Dρ x θ) (Pi.single i 1)) hsm' hL2' hmean'
  rw [hcov] at hclt
  have hS : Om.PosSemidef := gm_covMat_posSemidef hL2
  have hpop : gm_popJac P W (fun x θ i => -D2ρ x θ i) θ₀ = -Q := by
    ext i j
    simp [hQdef, gm_popJac, gm_jacobian, integral_neg]
  have hdetQ : Q.det ≠ 0 := hQ.det_pos.ne'
  have hΨ : (gm_popJac P W (fun x θ i => -D2ρ x θ i) θ₀).det ≠ 0 := by
    rw [hpop, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdetQ
  obtain ⟨-, h2, h3⟩ := prop_7_8 (P' := multivariateGaussian 0 Om) (m := fun x θ => -ρf x θ)
    (Dm := fun x θ => -Dρ x θ) (D2 := fun x θ i => -D2ρ x θ i) hW.measurable hst herg hθh' hθm
    hcons hball (fun x θ hθ => (hd1 x θ hθ).neg)
    (fun x θ hθ i => (hd2 x θ hθ i).neg) hρ₀ hρr
    (fun x i j => (hHc x i j).neg)
    (fun θ hθ i j => (hHm θ hθ i j).neg) hS HasLaw.id hclt hdi
    (fun x θ hθ i j => by simpa [gm_jacobian] using hdom x θ hθ i j) hΨ
  have hQs : Q.transpose = Q := hQ.isHermitian.eq
  have hV : (gm_popJac P W (fun x θ i => -D2ρ x θ i) θ₀)⁻¹ * Om *
      ((gm_popJac P W (fun x θ i => -D2ρ x θ i) θ₀)⁻¹).transpose = Q⁻¹ * Om * Q⁻¹ := by
    rw [hpop, cml_inv_neg hdetQ, Matrix.transpose_neg, Matrix.transpose_nonsing_inv, hQs]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [hV] at h3
  exact slutsky_tendstoInDistribution_id_of_hasLaw h2 h3

/-- Hansen, (22.5), p. 767: the sandwich covariance estimator `V̂ = Q̂⁻¹Ω̂Q̂⁻¹`, with
`Q̂ = (1/n) Σ ∂²ρ(θ̂)/∂θ∂θ'` and `Ω̂ = (1/n) Σ ψᵢ(θ̂)ψᵢ(θ̂)'`, is consistent for `V = Q⁻¹ΩQ⁻¹`
when both sample averages converge uniformly in probability near `θ₀` to limits continuous at
`θ₀` (Hansen states no conditions; these are those of Hayashi (7.3.11) and (7.3.15)). -/
theorem eq_22_5 {P : Measure Ω} {X : ℕ → Ω → E} {p : ℕ} {θh : ℕ → Ω → (Fin p → ℝ)}
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hr : 0 < r)
    {D2ρ : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    {Qf : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hQu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2ρ n ω θ i j)
      (fun θ => Qf θ i j) (ball θ₀ r))
    (hQc : ∀ i j, ContinuousAt (fun θ => Qf θ i j) θ₀) (hQ : (Qf θ₀).det ≠ 0)
    {ψ : E → (Fin p → ℝ) → Fin p → ℝ} {Of : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hOu : ∀ i j, UnifTendstoInProb P (mObjective (fun x θ => ψ x θ i * ψ x θ j) X)
      (fun θ => Of θ i j) (ball θ₀ r))
    (hOc : ∀ i j, ContinuousAt (fun θ => Of θ i j) θ₀) :
    PlimMat P (fun n ω => (gm_sampleJac X D2ρ n ω (θh n ω))⁻¹ *
      (Matrix.of fun i j => mObjective (fun x θ => ψ x θ i * ψ x θ j) X n ω (θh n ω)) *
      (gm_sampleJac X D2ρ n ω (θh n ω))⁻¹) ((Qf θ₀)⁻¹ * Of θ₀ * (Qf θ₀)⁻¹) :=
  eq_7_3_11 hcons hr hQu hQc hQ (footnote_11_mat (H := fun n ω θ => Matrix.of fun i j =>
    mObjective (fun x θ => ψ x θ i * ψ x θ j) X n ω θ) (ball_mem_nhds θ₀ hr) hOu hOc hcons)

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic normality of GMM (Hayashi §7.3, pp. 478–486; Hansen Proposition 13.1, p. 432)

* `eq_7_3_28`: the first-order condition `Gₙ(θ̂)'Ŵgₙ(θ̂) = 0` at an interior maximiser of
  `Qₙ = −½ gₙ'Ŵgₙ` (Ŵ symmetric; Miao's `eq_12_2`).
* `prop_7_10_unif`: **Proposition 7.10** (a) with condition (4) in uniform form: the Taylor
  expansion `√n(θ̂ − θ₀) = −(G'WG)⁻¹G'W √n gₙ(θ₀) + o_p`, `√n(θ̂ − θ₀) →d −MZ`,
  `M = (G'WG)⁻¹G'W` (Miao's `gm_M`), and the law
  `N(0, (G'WG)⁻¹G'WSWG(G'WG)⁻¹)`. The mean value expansion (7.3.30) of `gₙ` is row-wise
  (`eq_7_3_5`), so `Ḡ` has rows at different points; the "technicalities" are handled by
  `an_taylor`. This generalises Miao's `theorem_12_1_2` (no compactness or stationarity is used
  beyond consistency and the stated conditions).
* `prop_7_10`: Proposition 7.10 (a) as printed: ergodic stationary data with the local dominance
  condition (4) on the Jacobian.
* `eq_7_3_34`: Proposition 7.10 (b), the consistent estimator of the asymptotic variance.
* `eq_7_3_36`: efficient GMM (`W = S⁻¹` attains the bound `(G'S⁻¹G)⁻¹`; Miao's `gm_efficiency`).
* Table 7.1: `review_7_3_5` (the GMM Taylor expansion (7.3.43) with `Ψ = −G'WG`, (7.3.48), and
  `√n ∂Qₙ(θ₀)/∂θ = −Gₙ(θ₀)'Ŵ √n gₙ(θ₀)`, (7.3.45)), `eq_7_3_49` (`Σ = −Ψ` for efficient GMM),
  `review_7_3_6` (the factor `½`) and `review_7_3_4` (score moments attain the inverse
  information).
* `prop_13_1`: Hansen's Proposition 13.1 (distribution half) with the conditions supplied.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Miao.StructuralEstimation Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

omit [MeasurableSpace Ω] in
/-- Hayashi, (7.3.28), p. 479: if `θ̂` maximises the GMM objective `−½ gₙ(θ)'Ŵgₙ(θ)` over `Θ`,
`θ̂` is interior, `Ŵ` is symmetric and `g(w; ·)` is differentiable at `θ̂` (row derivatives `Dg`),
then `Gₙ(θ̂)'Ŵgₙ(θ̂) = 0`, `Gₙ = ∂gₙ/∂θ'`. -/
theorem eq_7_3_28 {p K : ℕ} {X : ℕ → Ω → E} {g : E → (Fin p → ℝ) → Fin K → ℝ}
    {Dg : E → (Fin p → ℝ) → Fin K → (Fin p → ℝ) →L[ℝ] ℝ}
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {n : ℕ} {ω : Ω} {Θ : Set (Fin p → ℝ)}
    {θh : Fin p → ℝ} (hW : (Wh n ω).IsSymm)
    (hd : ∀ x i, HasFDerivAt (fun θ => g x θ i) (Dg x θh i) θh)
    (hint : Θ ∈ 𝓝 θh) (hmax : IsMaxOn (gmmObjective X g Wh n ω) Θ θh) :
    (gm_sampleJac X Dg n ω θh).transpose.mulVec
      ((Wh n ω).mulVec (gm_sampleMoment X g n ω θh)) = 0 := by
  have hmin := ((gmmObjective_isMaxOn_iff X g Wh n ω Θ θh).1 hmax).isLocalMin hint
  exact eq_12_2 hW (fun i => gm_hasFDerivAt_sampleMoment hd n ω i) hmin

/-- **Proposition 7.10 (a)** (asymptotic normality of GMM; Hayashi, p. 480), with condition (4)
in uniform form. Let `θ̂` be a measurable GMM estimator (maximising `−½ gₙ'Ŵgₙ` over `Θ`),
consistent for `θ₀`, with `Ŵ` symmetric and `Ŵ →p W` positive definite. Suppose (1)
`B(θ₀, r) ⊆ Θ`; (2) `g(w; ·)` is differentiable on the ball (row derivatives `Dg`);
(3) `√n gₙ(θ₀) →d Z ~ N(0, S)`; (4) the sample Jacobian `Gₙ(θ)` converges uniformly in
probability on the ball to `G(θ)`, continuous at `θ₀`; (5) `G = G(θ₀)` has full column rank.
Then `√n(θ̂ − θ₀) + M√n gₙ(θ₀) →p 0`, `√n(θ̂ − θ₀) →d −MZ`, and `−MZ ~ N(0, MSM')`,
`M = (G'WG)⁻¹G'W`; `MSM' = (G'WG)⁻¹G'WSWG(G'WG)⁻¹` is `gm_asymVar_eq`. -/
theorem prop_7_10_unif {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {p K : ℕ} {Θ : Set (Fin p → ℝ)}
    {g : E → (Fin p → ℝ) → Fin K → ℝ} {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ}
    {W : Matrix (Fin K) (Fin K) ℝ} (hWs : ∀ n ω, (Wh n ω).IsSymm) (hWp : W.PosDef)
    (hWh : PlimMat P Wh W) {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (gmmObjective X g Wh) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    {r : ℝ} (hr : 0 < r) (hball : ball θ₀ r ⊆ Θ)
    {Dg : E → (Fin p → ℝ) → Fin K → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i, HasFDerivAt (fun θ' => g x θ' i) (Dg x θ i) θ)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef) {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X g n ω θ₀)) atTop Z (fun _ => P) P')
    {G : (Fin p → ℝ) → Matrix (Fin K) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X Dg n ω θ i j)
      (fun θ => G θ i j) (ball θ₀ r))
    (hGc : ∀ i j, ContinuousAt (fun θ => G θ i j) θ₀)
    (hrank : Function.Injective (G θ₀).mulVec) :
    TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) +
      mulVecE (gm_M (G θ₀) W) (WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X g n ω θ₀)))
      atTop 0 ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      (fun ω => -mulVecE (gm_M (G θ₀) W) (Z ω)) (fun _ => P) P' ∧
    HasLaw (fun ω => -mulVecE (gm_M (G θ₀) W) (Z ω))
      (multivariateGaussian 0 (gm_M (G θ₀) W * S * (gm_M (G θ₀) W).transpose)) P' := by
  classical
  set G₀ := G θ₀ with hG₀
  -- the row-wise mean values of `gₙ`
  have hsx : ∀ n ω, ∃ s : Fin K → ℝ, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      (θh n ω ∈ ball θ₀ r → gm_sampleMoment X g n ω (θh n ω) = gm_sampleMoment X g n ω θ₀ +
        (mvJac (gm_sampleDeriv X Dg n ω) θ₀ (θh n ω) s).mulVec (θh n ω - θ₀)) := by
    intro n ω
    by_cases hb : θh n ω ∈ ball θ₀ r
    · obtain ⟨s, hs, heq⟩ := eq_7_3_5 (h := gm_sampleMoment X g n ω)
        (Dh := gm_sampleDeriv X Dg n ω) (fun θ hθ i =>
          gm_hasFDerivAt_sampleMoment (fun x i' => hd x θ hθ i') n ω i) hb
      exact ⟨s, hs, fun _ => heq⟩
    · exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun h' => absurd h' hb⟩
  choose s hs01 hsexp using hsx
  set θb : Fin K → ℕ → Ω → Fin p → ℝ := fun i n ω => θ₀ + s n ω i • (θh n ω - θ₀) with hθbdef
  set Gb : ℕ → Ω → Matrix (Fin K) (Fin p) ℝ :=
    fun n ω => Matrix.of fun i j => gm_sampleJac X Dg n ω (θb i n ω) i j with hGbdef
  set Gh : ℕ → Ω → Matrix (Fin K) (Fin p) ℝ := fun n ω => gm_sampleJac X Dg n ω (θh n ω)
    with hGhdef
  have hGbm : ∀ n ω, mvJac (gm_sampleDeriv X Dg n ω) θ₀ (θh n ω) (s n ω) = Gb n ω :=
    fun n ω => rfl
  have hGb : PlimMat P Gb G₀ := footnote_11_rows (ball_mem_nhds θ₀ hr) hu hGc
    fun i => mv_consistent hcons fun n ω => mv_dist_le (hs01 n ω i)
  have hGh : PlimMat P Gh G₀ := footnote_11_mat (ball_mem_nhds θ₀ hr) hu hGc hcons
  have hGht : PlimMat P (fun n ω => (Gh n ω).transpose) G₀.transpose :=
    cmt_plimMat_comp hGh (g := Matrix.transpose)
      (Continuous.matrix_transpose continuous_id).continuousAt
  have hB : PlimMat P (fun n ω => (Gh n ω).transpose * Wh n ω) (G₀.transpose * W) :=
    cmt_plimMat_mul hGht hWh
  have hA : PlimMat P (fun n ω => (Gh n ω).transpose * Wh n ω * Gb n ω)
      (G₀.transpose * W * G₀) := cmt_plimMat_mul hB hGb
  have hA₀ : (G₀.transpose * W * G₀).det ≠ 0 := (gm_isUnit_det_GWG hWp hrank).ne_zero
  set U : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) with hUdef
  set c : ℕ → Ω → EuclideanSpace ℝ (Fin K) :=
    fun n ω => WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X g n ω θ₀) with hcdef
  have hgood : Tendsto (fun n => P {ω | mulVecE ((Gh n ω).transpose * Wh n ω * Gb n ω) (U n ω) ≠
      -mulVecE ((Gh n ω).transpose * Wh n ω) (c n ω)}) atTop (𝓝 0) := by
    have hc := (tendstoInMeasure_iff_dist.1 hcons) r hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    have hb : θh n ω ∈ ball θ₀ r := mem_ball.2 (not_le.1 hlt)
    apply hω
    have hfoc := eq_7_3_28 (Dg := Dg) (hWs n ω) (fun x i => hd x _ hb i)
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hb) hball) ((hθh n ω).2)
    have hexp := hsexp n ω hb
    rw [hexp, hGbm] at hfoc
    have hmv : ((Gh n ω).transpose * Wh n ω * Gb n ω).mulVec (θh n ω - θ₀) =
        -((Gh n ω).transpose * Wh n ω).mulVec (gm_sampleMoment X g n ω θ₀) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add] at hfoc
      simp only [← Matrix.mulVec_mulVec]
      exact eq_neg_of_add_eq_zero_right hfoc
    simp only [hUdef, hcdef, mulVecE, WithLp.ofLp_toLp, Matrix.mulVec_smul, hmv, smul_neg]
    simp
  have hUm : ∀ n, AEMeasurable (U n) P := fun n =>
    ((PiLp.continuous_toLp 2 _).measurable.comp
      (((hθm n).sub measurable_const).const_smul (Real.sqrt (n : ℝ)))).aemeasurable
  have hM : (G₀.transpose * W * G₀)⁻¹ * (G₀.transpose * W) = gm_M G₀ W := by
    rw [gm_M, Matrix.mul_assoc _ G₀.transpose W]
  have h1 := an_taylor hclt hA hA₀ hB hgood
  have h2 := an_limit hclt hA hA₀ hB hgood hUm
  rw [hM] at h1 h2
  exact ⟨h1, h2, an_law hS hZ _⟩

/-- **Proposition 7.10 (a)** (asymptotic normality of GMM; Hayashi, p. 480), as printed: ergodic
stationary `{w_t}`, a measurable GMM estimator consistent for `θ₀` (Proposition 7.7), `Ŵ`
symmetric with `Ŵ →p W > 0`; (1) `B(θ₀, r) ⊆ Θ`; (2) `g(w; ·)` differentiable on the ball with
Jacobian entries continuous on `B̄(θ₀, ρ)`, `ρ < r`; (3) `√n gₙ(θ₀) →d N(0, S)`; (4) the local
dominance condition on `∂g/∂θ'` on `B̄(θ₀, ρ)` (envelope form); (5) `G = E[∂g(w_t; θ₀)/∂θ']` of
full column rank. Then `√n(θ̂ − θ₀) →d N(0, (G'WG)⁻¹G'WSWG(G'WG)⁻¹)`. -/
theorem prop_7_10 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace E] {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X) {p K : ℕ}
    {Θ : Set (Fin p → ℝ)} {g : E → (Fin p → ℝ) → Fin K → ℝ}
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {W : Matrix (Fin K) (Fin K) ℝ}
    (hWs : ∀ n ω, (Wh n ω).IsSymm) (hWp : W.PosDef) (hWh : PlimMat P Wh W)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsExtremumEstimator (gmmObjective X g Wh) Θ θh)
    (hθm : ∀ n, Measurable (θh n)) {θ₀ : Fin p → ℝ}
    (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hball : ball θ₀ r ⊆ Θ)
    {Dg : E → (Fin p → ℝ) → Fin K → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i, HasFDerivAt (fun θ' => g x θ' i) (Dg x θ i) θ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hGc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (Dg x θ) i j) (closedBall θ₀ ρ))
    (hGm : ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, Measurable fun x => gm_jacobian (Dg x θ) i j)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef) {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X g n ω θ₀)) atTop Z (fun _ => P) P')
    {d : E → ℝ} (hdi : Integrable (fun ω => d (X 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, |gm_jacobian (Dg x θ) i j| ≤ d x)
    (hrank : Function.Injective (gm_popJac P X Dg θ₀).mulVec) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      (fun ω => -mulVecE (gm_M (gm_popJac P X Dg θ₀) W) (Z ω)) (fun _ => P) P' ∧
    HasLaw (fun ω => -mulVecE (gm_M (gm_popJac P X Dg θ₀) W) (Z ω))
      (multivariateGaussian 0 (((gm_popJac P X Dg θ₀).transpose * W * gm_popJac P X Dg θ₀)⁻¹ *
        ((gm_popJac P X Dg θ₀).transpose * W * S * W * gm_popJac P X Dg θ₀) *
        ((gm_popJac P X Dg θ₀).transpose * W * gm_popJac P X Dg θ₀)⁻¹)) P' := by
  have hsub : ball θ₀ ρ ⊆ ball θ₀ r := ball_subset_ball hρr.le
  have hG := an_hessian_unif hX hst herg hρ hGc hGm hdi hdom
  obtain ⟨-, h2, h3⟩ := prop_7_10_unif hWs hWp hWh hθh hθm hcons hρ (hsub.trans hball)
    (fun x θ hθ => hd x θ (hsub hθ)) hS hZ hclt (fun i j => (hG i j).1) (fun i j => (hG i j).2)
    hrank
  rw [gm_asymVar_eq _ hWp.isHermitian.isSymm S] at h3
  exact ⟨h2, h3⟩

/-- **Proposition 7.10 (b)**, (7.3.34), p. 480: with `Ĝ = Gₙ(θ̂)` and a consistent `Ŝ`,
`(Ĝ'ŴĜ)⁻¹Ĝ'ŴŜŴĜ(Ĝ'ŴĜ)⁻¹` is consistent for `(G'WG)⁻¹G'WSWG(G'WG)⁻¹` (condition (4) in uniform
form). -/
theorem eq_7_3_34 {P : Measure Ω} {X : ℕ → Ω → E} {p K : ℕ} {θh : ℕ → Ω → (Fin p → ℝ)}
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hr : 0 < r)
    {Dg : E → (Fin p → ℝ) → Fin K → (Fin p → ℝ) →L[ℝ] ℝ}
    {G : (Fin p → ℝ) → Matrix (Fin K) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X Dg n ω θ i j)
      (fun θ => G θ i j) (ball θ₀ r))
    (hGc : ∀ i j, ContinuousAt (fun θ => G θ i j) θ₀)
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {W : Matrix (Fin K) (Fin K) ℝ} (hWp : W.PosDef)
    (hWh : PlimMat P Wh W) (hrank : Function.Injective (G θ₀).mulVec)
    {Sh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hSh : PlimMat P Sh S) :
    PlimMat P (fun n ω =>
      ((gm_sampleJac X Dg n ω (θh n ω)).transpose * Wh n ω * gm_sampleJac X Dg n ω (θh n ω))⁻¹ *
        ((gm_sampleJac X Dg n ω (θh n ω)).transpose * Wh n ω * Sh n ω * Wh n ω *
          gm_sampleJac X Dg n ω (θh n ω)) *
        ((gm_sampleJac X Dg n ω (θh n ω)).transpose * Wh n ω * gm_sampleJac X Dg n ω (θh n ω))⁻¹)
      (((G θ₀).transpose * W * G θ₀)⁻¹ * ((G θ₀).transpose * W * S * W * G θ₀) *
        ((G θ₀).transpose * W * G θ₀)⁻¹) := by
  have hG := footnote_11_mat (ball_mem_nhds θ₀ hr) hu hGc hcons
  have hGt := cmt_plimMat_comp hG (g := Matrix.transpose)
    (Continuous.matrix_transpose continuous_id).continuousAt
  have hN := cmt_plimMat_mul (cmt_plimMat_mul hGt hWh) hG
  have hNi := cmt_plimMat_inv hN (gm_isUnit_det_GWG hWp hrank).ne_zero
  have hmid := cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul hGt hWh) hSh)
    hWh) hG
  exact cmt_plimMat_mul (cmt_plimMat_mul hNi hmid) hNi

/-- Hayashi, (7.3.36), p. 481 (efficient nonlinear GMM): for `W`, `S` positive definite and `G`
of full column rank, `(G'WG)⁻¹G'WSWG(G'WG)⁻¹ − (G'S⁻¹G)⁻¹` is positive semidefinite; the lower
bound is attained at `W = S⁻¹`. From Miao's `gm_efficiency` and `gm_efficient_var`. -/
theorem eq_7_3_36 {p K : ℕ} {G : Matrix (Fin K) (Fin p) ℝ} (hG : Function.Injective G.mulVec)
    {W S : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef) (hS : S.PosDef) :
    ((G.transpose * W * G)⁻¹ * (G.transpose * W * S * W * G) * (G.transpose * W * G)⁻¹ -
      (G.transpose * S⁻¹ * G)⁻¹).PosSemidef ∧
    (G.transpose * S⁻¹ * G)⁻¹ * (G.transpose * S⁻¹ * S * S⁻¹ * G) *
      (G.transpose * S⁻¹ * G)⁻¹ = (G.transpose * S⁻¹ * G)⁻¹ := by
  have h := gm_efficiency hG hW hS
  rw [gm_asymVar_eq G hW.isHermitian.isSymm S] at h
  refine ⟨h, ?_⟩
  have h2 := gm_efficient_var G hS (gm_isUnit_det_GWG hS.inv hG)
  rwa [gm_asymVar_eq G hS.inv.isHermitian.isSymm S] at h2

/-- Hayashi, (7.3.49), p. 486 (`Σ = −Ψ` for efficient GMM): with `W = S⁻¹`, the variance
`Σ = G'WSWG` of `√n ∂Qₙ(θ₀)/∂θ` (7.3.46) equals `G'S⁻¹G = −Ψ`, `Ψ = −G'WG` (7.3.48). -/
theorem eq_7_3_49 {p K : ℕ} (G : Matrix (Fin K) (Fin p) ℝ) {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : IsUnit S.det) :
    G.transpose * S⁻¹ * S * S⁻¹ * G = -(-(G.transpose * S⁻¹ * G)) := by
  rw [neg_neg, Matrix.mul_assoc (G.transpose * S⁻¹) S, Matrix.mul_nonsing_inv _ hS,
    Matrix.mul_one]

/-- Hayashi, Review Question 7.3.6 (p. 487): without the factor `½` in the GMM objective
(`Qₙ = −gₙ'Ŵgₙ`), `Ψ` doubles to `−2G'WG` and `Σ` quadruples to `4G'WSWG`, so with `W = S⁻¹`,
`Σ = 4G'S⁻¹G ≠ 2G'S⁻¹G = −Ψ` unless `G'S⁻¹G = 0`: `Σ = −Ψ` would fail. -/
theorem review_7_3_6 {p K : ℕ} (G : Matrix (Fin K) (Fin p) ℝ) {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : IsUnit S.det) (hne : G.transpose * S⁻¹ * G ≠ 0) :
    (4 : ℝ) • (G.transpose * S⁻¹ * S * S⁻¹ * G) ≠ -(-(2 : ℝ) • (G.transpose * S⁻¹ * G)) := by
  rw [Matrix.mul_assoc (G.transpose * S⁻¹) S, Matrix.mul_nonsing_inv _ hS, Matrix.mul_one,
    neg_smul, neg_neg]
  intro h
  apply hne
  have h2 : (2 : ℝ) • (G.transpose * S⁻¹ * G) = 0 := by
    have : (4 : ℝ) • (G.transpose * S⁻¹ * G) - (2 : ℝ) • (G.transpose * S⁻¹ * G) = 0 := by
      rw [h, sub_self]
    rw [← sub_smul] at this
    norm_num at this
    rw [this, smul_zero]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Hayashi, Review Question 7.3.4 (p. 486): GMM with the score as moment function (`K = p`,
(7.3.38)) attains the inverse information. If `G = E[H]` is square and nonsingular, `W` is
nonsingular, `S = E[ss']` is symmetric and the information matrix equality `S = −G` holds, then
`Avar = MSM' = G⁻¹SG⁻¹' = S⁻¹` (`M = (G'WG)⁻¹G'W = G⁻¹`). -/
theorem review_7_3_4 {p : ℕ} {G W S : Matrix (Fin p) (Fin p) ℝ} (hG : G.det ≠ 0)
    (hW : W.det ≠ 0) (hS : S.transpose = S) (hime : -G = S) :
    gm_M G W * S * (gm_M G W).transpose = S⁻¹ := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
  have hGt : IsUnit G.transpose.det := by rwa [Matrix.det_transpose]
  have hinv : IsUnit (G.transpose * W * G).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hGt.mul hWu).mul hGu
  have hM : gm_M G W = G⁻¹ := (Matrix.inv_eq_left_inv (gm_M_mul hinv)).symm
  obtain ⟨e1, e2⟩ := eq_7_3_13 hG hS hime
  rw [hM, e1, e2]

/-- Hayashi, Review Question 7.3.5 (p. 487) and (7.3.43), (7.3.47)–(7.3.48), the GMM row of Table
7.1 (p. 485): under the hypotheses of `prop_7_10_unif`, with `Ψ = −G'WG`,
`√n(θ̂ − θ₀) = −Ψ⁻¹ √n ∂Qₙ(θ₀)/∂θ + o_p` where `√n ∂Qₙ(θ₀)/∂θ = −Gₙ(θ₀)'Ŵ √n gₙ(θ₀)` (7.3.45):
the sampling error has the common Taylor-expansion format. -/
theorem review_7_3_5 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {p K : ℕ} {Θ : Set (Fin p → ℝ)}
    {g : E → (Fin p → ℝ) → Fin K → ℝ} {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ}
    {W : Matrix (Fin K) (Fin K) ℝ} (hWs : ∀ n ω, (Wh n ω).IsSymm) (hWp : W.PosDef)
    (hWh : PlimMat P Wh W) {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (gmmObjective X g Wh) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    {r : ℝ} (hr : 0 < r) (hball : ball θ₀ r ⊆ Θ)
    {Dg : E → (Fin p → ℝ) → Fin K → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i, HasFDerivAt (fun θ' => g x θ' i) (Dg x θ i) θ)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef) {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X g n ω θ₀)) atTop Z (fun _ => P) P')
    {G : (Fin p → ℝ) → Matrix (Fin K) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X Dg n ω θ i j)
      (fun θ => G θ i j) (ball θ₀ r))
    (hGc : ∀ i j, ContinuousAt (fun θ => G θ i j) θ₀)
    (hrank : Function.Injective (G θ₀).mulVec) :
    TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) -
      mulVecE (-(-((G θ₀).transpose * W * G θ₀))⁻¹)
        (mulVecE (-((gm_sampleJac X Dg n ω θ₀).transpose * Wh n ω))
          (WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X g n ω θ₀)))) atTop 0 := by
  obtain ⟨h1, -, -⟩ := prop_7_10_unif hWs hWp hWh hθh hθm hcons hr hball hd hS hZ hclt hu hGc
    hrank
  set G₀ := G θ₀ with hG₀
  have hdet : (G₀.transpose * W * G₀).det ≠ 0 := (gm_isUnit_det_GWG hWp hrank).ne_zero
  -- `Gₙ(θ₀) →p G` (footnote 11 at the constant point `θ₀`)
  have hG : PlimMat P (fun n ω => gm_sampleJac X Dg n ω θ₀) G₀ :=
    footnote_11_mat (θt := fun _ _ => θ₀) (ball_mem_nhds θ₀ hr) hu hGc
      (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (ae_of_all _ fun _ => tendsto_const_nhds))
  have hD : PlimMat P (fun n ω => (G₀.transpose * W * G₀)⁻¹ *
      ((gm_sampleJac X Dg n ω θ₀).transpose * Wh n ω) - gm_M G₀ W) 0 := by
    have hGt := cmt_plimMat_comp hG (g := Matrix.transpose)
      (Continuous.matrix_transpose continuous_id).continuousAt
    have h := cmt_plimMat_comp (cmt_plimMat_mul hGt hWh)
      (g := fun B => (G₀.transpose * W * G₀)⁻¹ * B - gm_M G₀ W) (by fun_prop)
    simpa [gm_M, Matrix.mul_assoc] using h
  have h2 := slutsky_isop_mulVecE hclt hD
  have h3 := stochorder_isop_add h1 h2
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  have e1 : -(-(G₀.transpose * W * G₀))⁻¹ = (G₀.transpose * W * G₀)⁻¹ := by
    rw [cml_inv_neg hdet, neg_neg]
  rw [e1]
  simp only [an_neg_mulVecE, an_mulVecE_neg, an_mulVecE_mulVecE, slutsky_mulVecE_sub]
  abel

/-- **Proposition 13.1** (Hansen, p. 432), the distribution half, with the "general regularity
conditions" supplied (those of `prop_7_10`, for i.i.d. data): if `E g(w; β₀) = 0`,
`E g(w; β₀)ᵢ² < ∞`, `Ŵ →p W > 0` and `β̂` is a consistent nonlinear GMM estimator, then
`√n(β̂ − β₀) →d N(0, V_β)`, `V_β = (Q'WQ)⁻¹(Q'WΩWQ)(Q'WQ)⁻¹`, `Q = E[∂g(w; β₀)/∂β']`,
`Ω = E[g(w; β₀)g(w; β₀)']`. A corollary of `prop_7_10` and `eq_7_3_12`. -/
theorem prop_13_1 [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → E} (hW : RandomSample P W) {p K : ℕ} {Θ : Set (Fin p → ℝ)}
    {g : E → (Fin p → ℝ) → Fin K → ℝ} {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ}
    {Wm : Matrix (Fin K) (Fin K) ℝ} (hWs : ∀ n ω, (Wh n ω).IsSymm) (hWp : Wm.PosDef)
    (hWh : PlimMat P Wh Wm) {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (gmmObjective W g Wh) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ}
    (hball : ball θ₀ r ⊆ Θ) {Dg : E → (Fin p → ℝ) → Fin K → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i, HasFDerivAt (fun θ' => g x θ' i) (Dg x θ i) θ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hGc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (Dg x θ) i j) (closedBall θ₀ ρ))
    (hGm : ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, Measurable fun x => gm_jacobian (Dg x θ) i j)
    (hgm : Measurable fun x => g x θ₀) (hL2 : ∀ i, MemLp (fun ω => g (W 0 ω) θ₀ i) 2 P)
    (hmean : ∀ i, ∫ ω, g (W 0 ω) θ₀ i ∂P = 0)
    {d : E → ℝ} (hdi : Integrable (fun ω => d (W 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, |gm_jacobian (Dg x θ) i j| ≤ d x)
    (hrank : Function.Injective (gm_popJac P W Dg θ₀).mulVec) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      id (fun _ => P) (multivariateGaussian 0
        (((gm_popJac P W Dg θ₀).transpose * Wm * gm_popJac P W Dg θ₀)⁻¹ *
          ((gm_popJac P W Dg θ₀).transpose * Wm * gm_covMat P W (fun x => g x θ₀) * Wm *
            gm_popJac P W Dg θ₀) *
          ((gm_popJac P W Dg θ₀).transpose * Wm * gm_popJac P W Dg θ₀)⁻¹)) := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  have hclt := eq_7_3_12 hW hgm hL2 hmean
  have hS : (gm_covMat P W fun x => g x θ₀).PosSemidef :=
    gm_covMat_posSemidef (u := fun x => g x θ₀) hL2
  obtain ⟨h2, h3⟩ := prop_7_10 (P' := multivariateGaussian 0 (gm_covMat P W fun x => g x θ₀))
    hW.measurable hst herg hWs hWp hWh hθh hθm hcons hball hd hρ hρr hGc hGm hS HasLaw.id hclt
    hdi hdom hrank
  exact slutsky_tendstoInDistribution_id_of_hasLaw h2 h3

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Wald statistic and the `o_p` bookkeeping of the trinity (Hayashi §7.4, pp. 487–491)

The null hypothesis (7.4.1) is `a(θ₀) = 0` with `a : ℝ^p → ℝ^r` continuously differentiable and
`A₀ = ∂a(θ₀)/∂θ'` of full row rank (7.4.3). Throughout, the working assumptions (A), (B), (D)
of p. 489 are in force: (A) `√n(θ̂ − θ₀) = −Ψ⁻¹ √n ∂Qₙ(θ₀)/∂θ + o_p`, (B)
`dₙ = √n ∂Qₙ(θ₀)/∂θ →d N(0, Σ)` with `Σ` positive definite, and (D) `Σ = −Ψ`. For ML they come
from `prop_7_9` and for efficient GMM from `review_7_3_5` with `eq_7_3_49`.

* `o_p` calculus: `trin_isop_mulVecE` (`Dₙ →p D₀`, `eₙ →p 0` give `Dₙeₙ →p 0`),
  `trin_isop_near` (`Dₙ →p 0` and `yₙ = xₙ + o_p` with `xₙ` convergent in distribution give
  `Dₙyₙ →p 0`), `trin_quad` (`yₙ'Mₙyₙ − xₙ'M₀xₙ →p 0`), `trin_inner_smul`
  (`n a'Ma = (√n a)'M(√n a)`).
* `trin_chisq`, `trin_qstar`: the common limit. With `V = A₀Σ⁻¹A₀'`, the quadratic form
  `q*ₙ = (A₀Σ⁻¹dₙ)'V⁻¹(A₀Σ⁻¹dₙ)` converges in distribution to `χ²(r)` (F3's `gq_mahalanobis`).
  All three statistics differ from `q*ₙ` by `o_p` (Proposition 7.11 (c)).
* `eq_7_4_7`: `√n a(θ̌) = A₀ √n(θ̌ − θ₀) + o_p` under the null for any `θ̌` with
  `√n(θ̌ − θ₀)` convergent (mean value theorem row by row, `eq_7_3_5`).
* `eq_7_4_9`: `A₀Ψ⁻¹ΣΨ⁻¹A₀' = A₀Σ⁻¹A₀'` under (D).
* `eq_7_4_11`: the Wald statistic `W = n a(θ̂)'[A(θ̂)Σ̂⁻¹A(θ̂)']⁻¹a(θ̂)` of Table 7.2 satisfies
  `W − q*ₙ →p 0`, so `W →d χ²(r)` (`trin_limit`).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Miao.StructuralEstimation Econometrics.Asymptotics Econometrics.SamplingDistributions
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-! ### `o_p` calculus -/

/-- `Dₙ →p D₀` and `eₙ →p 0` give `Dₙeₙ →p 0` (no measurability needed). -/
theorem trin_isop_mulVecE {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Measure Ω}
    {D : ℕ → Ω → Matrix ι κ ℝ} {D₀ : Matrix ι κ ℝ} (hD : PlimMat P D D₀)
    {e : ℕ → Ω → EuclideanSpace ℝ κ} (he : TendstoInMeasure P e atTop 0) :
    TendstoInMeasure P (fun n ω => mulVecE (D n ω) (e n ω)) atTop 0 := by
  rw [modes_tendstoInMeasure_euclidean_iff] at he ⊢
  intro i
  have hsum := slutsky_isop_finset_sum Finset.univ (P := P)
    (u := fun j n ω => D n ω i j * e n ω j) fun j _ => by
      have hej : TendstoInMeasure P (fun n ω => e n ω j) atTop (fun _ => 0) := by
        simpa using he j
      have h := cmt_plim_mul (hD i j) hej
      rw [mul_zero] at h
      exact h
  exact hsum

/-- `M(u + v) = Mu + Mv`. -/
theorem trin_mulVecE_add {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ)
    (u v : EuclideanSpace ℝ κ) : mulVecE M (u + v) = mulVecE M u + mulVecE M v := by
  simp [mulVecE, Matrix.mulVec_add]

/-- `M(u − v) = Mu − Mv`. -/
theorem trin_mulVecE_sub {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ)
    (u v : EuclideanSpace ℝ κ) : mulVecE M (u - v) = mulVecE M u - mulVecE M v := by
  simp [mulVecE, Matrix.mulVec_sub]

/-- Hayashi, Lemma 2.4(b) with an `o_p` perturbation: if `Dₙ →p 0`, `xₙ →d x` and
`yₙ − xₙ →p 0`, then `Dₙyₙ →p 0`. -/
theorem trin_isop_near {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {x y : ℕ → Ω → EuclideanSpace ℝ κ} {X : Ω' → EuclideanSpace ℝ κ}
    (hx : TendstoInDistribution x atTop X (fun _ => P) P')
    (hyx : TendstoInMeasure P (fun n ω => y n ω - x n ω) atTop 0)
    {D : ℕ → Ω → Matrix ι κ ℝ} (hD : PlimMat P D 0) :
    TendstoInMeasure P (fun n ω => mulVecE (D n ω) (y n ω)) atTop 0 := by
  have h := stochorder_isop_add (E := EuclideanSpace ℝ ι) (slutsky_isop_mulVecE hx hD)
    (trin_isop_mulVecE hD hyx)
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  rw [← trin_mulVecE_add, add_sub_cancel]

/-- `Dₙ →p D₀`, `xₙ →d x` and `yₙ − xₙ →p 0` give `Dₙyₙ − D₀xₙ →p 0`. -/
theorem trin_mul_near {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {x y : ℕ → Ω → EuclideanSpace ℝ κ} {X : Ω' → EuclideanSpace ℝ κ}
    (hx : TendstoInDistribution x atTop X (fun _ => P) P')
    (hyx : TendstoInMeasure P (fun n ω => y n ω - x n ω) atTop 0)
    {D : ℕ → Ω → Matrix ι κ ℝ} {D₀ : Matrix ι κ ℝ} (hD : PlimMat P D D₀) :
    TendstoInMeasure P (fun n ω => mulVecE (D n ω) (y n ω) - mulVecE D₀ (x n ω)) atTop 0 := by
  have hD0 : PlimMat P (fun n ω => D n ω - D₀) 0 := fun i j =>
    modes_tendstoInMeasure_iff_sub.1 (hD i j)
  have h := stochorder_isop_add (E := EuclideanSpace ℝ ι) (trin_isop_near hx hyx hD0)
    (trin_isop_mulVecE (an_plimMat_const D₀) hyx)
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  rw [slutsky_mulVecE_sub, trin_mulVecE_sub, sub_add_sub_cancel]

/-- Quadratic forms of nearby sequences: if `xₙ →d x`, `yₙ − xₙ →p 0` and `Mₙ →p M₀`, then
`yₙ'Mₙyₙ − xₙ'M₀xₙ →p 0`. -/
theorem trin_quad {κ : Type*} [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {x y : ℕ → Ω → EuclideanSpace ℝ κ}
    {X : Ω' → EuclideanSpace ℝ κ} (hx : TendstoInDistribution x atTop X (fun _ => P) P')
    (hyx : TendstoInMeasure P (fun n ω => y n ω - x n ω) atTop 0)
    {M : ℕ → Ω → Matrix κ κ ℝ} {M₀ : Matrix κ κ ℝ} (hM : PlimMat P M M₀) :
    TendstoInMeasure P (fun n ω => inner ℝ (y n ω) (mulVecE (M n ω) (y n ω)) -
      inner ℝ (x n ω) (mulVecE M₀ (x n ω))) atTop 0 := by
  have hmy := trin_mul_near hx hyx hM
  -- `⟨y − x, My − M₀x⟩ →p 0` (both `o_p`)
  have h1 := theorem_6_6_pair (g := fun q : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ =>
    inner ℝ q.1 q.2) hyx hmy (continuous_fst.inner continuous_snd).continuousAt
  replace h1 : TendstoInMeasure P (fun n ω => inner ℝ (y n ω - x n ω)
      (mulVecE (M n ω) (y n ω) - mulVecE M₀ (x n ω))) atTop 0 := by
    convert h1 using 1
    funext ω
    simp
  -- `⟨y − x, M₀x⟩ →p 0` and `⟨x, My − M₀x⟩ →p 0` (Lemma 2.4(b))
  have hM0x : TendstoInDistribution (fun n ω => mulVecE M₀ (x n ω)) atTop
      (fun ω => mulVecE M₀ (X ω)) (fun _ => P) P' :=
    hx.continuous_comp (g := mulVecE M₀) (slutsky_continuous_mulVecE M₀)
  have h2 := lemma_2_4_b hM0x hyx
  have h3 := lemma_2_4_b hx hmy
  have h := stochorder_isop_add (E := ℝ) (stochorder_isop_add (E := ℝ) h1 h2) h3
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [inner_sub_left, inner_sub_right]
  rw [real_inner_comm (x n ω) (mulVecE (M n ω) (y n ω)),
    real_inner_comm (x n ω) (mulVecE M₀ (x n ω))]
  ring

/-- `n a'Ma = (√n a)'M(√n a)`: the statistics of Table 7.2 as quadratic forms in `√n`-scaled
vectors. -/
theorem trin_inner_smul {κ : Type*} [Fintype κ] (n : ℕ) (M : Matrix κ κ ℝ) (v : κ → ℝ) :
    (n : ℝ) * (v ⬝ᵥ M.mulVec v) = inner ℝ (WithLp.toLp 2 (Real.sqrt n • v))
      (mulVecE M (WithLp.toLp 2 (Real.sqrt n • v))) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, mulVecE, star_trivial,
    Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-! ### The common chi-squared limit -/

/-- Hayashi, (7.4.10), p. 490 (and the χ² laws of (7.4.24), (7.4.30)): if `Z ~ N(0, Σ)` and
`V = KΣK'` is positive definite (`K` is `r × p`, `r ≥ 1`), then `(KZ)'V⁻¹(KZ) ~ χ²(r)` (F3's
`gq_mahalanobis`). -/
theorem trin_chisq {p r : ℕ} (hr : 0 < r) {P' : Measure Ω'}
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') (K : Matrix (Fin r) (Fin p) ℝ)
    (hV : (K * S * K.transpose).PosDef) :
    HasLaw (fun ω => inner ℝ (mulVecE K (Z ω)) (mulVecE (K * S * K.transpose)⁻¹
      (mulVecE K (Z ω)))) (chiSq r) P' := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hKZ : HasLaw (fun ω => mulVecE K (Z ω)) (multivariateGaussian 0 (K * S * K.transpose))
      P' := by
    have hf : (fun ω => mulVecE K (Z ω)) = mulVecE K ∘ Z := rfl
    rw [hf]
    exact HasLaw.comp ⟨(slutsky_continuous_mulVecE K).aemeasurable,
      slutsky_map_multivariateGaussian_mulVecE K hS⟩ hZ
  have h := gq_mahalanobis hV hKZ
  rw [Fintype.card_fin] at h
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only [sub_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mulVecE,
    WithLp.ofLp_toLp]
  rw [dotProduct_comm]

/-- The common quadratic form of the trinity: `q*(d) = (A₀Σ⁻¹d)'V⁻¹(A₀Σ⁻¹d)`,
`V = A₀Σ⁻¹A₀'` (the last line of (7.4.30) and, by (7.4.8), the limit form of (7.4.10)). -/
noncomputable def trinQ {p r : ℕ} (A₀ : Matrix (Fin r) (Fin p) ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  inner ℝ (mulVecE (A₀ * S⁻¹) v) (mulVecE (A₀ * S⁻¹ * A₀.transpose)⁻¹ (mulVecE (A₀ * S⁻¹) v))

/-- Hayashi, p. 490: if `Σ > 0` and `A₀` has full row rank (7.4.3) then `V = A₀Σ⁻¹A₀'` is
positive definite, and `(A₀Σ⁻¹)Σ(A₀Σ⁻¹)' = V`. -/
theorem trin_V {p r : ℕ} {A₀ : Matrix (Fin r) (Fin p) ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hrank : Function.Injective A₀.transpose.mulVec) :
    (A₀ * S⁻¹ * A₀.transpose).PosDef ∧
      A₀ * S⁻¹ * S * (A₀ * S⁻¹).transpose = A₀ * S⁻¹ * A₀.transpose := by
  refine ⟨?_, ?_⟩
  · have h := hS.inv.conjTranspose_mul_mul_same hrank
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at h
  · have hSu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
    have hSt : S.transpose = S := by
      have h := hS.isHermitian.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSt,
      Matrix.mul_assoc (A₀ * S⁻¹) S, ← Matrix.mul_assoc S, Matrix.mul_nonsing_inv _ hSu,
      Matrix.one_mul]

/-- Hayashi, (7.4.10), p. 490 and Proposition 7.11 (b): under (B) the common quadratic form
`q*ₙ = q*(dₙ)` converges in distribution to `q*(Z)`, and `q*(Z) ~ χ²(r)`. -/
theorem trin_qstar {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {p r : ℕ} (hr : 0 < r) {d : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} (hd : TendstoInDistribution d atTop Z (fun _ => P) P')
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    {A₀ : Matrix (Fin r) (Fin p) ℝ} (hrank : Function.Injective A₀.transpose.mulVec) :
    TendstoInDistribution (fun n ω => trinQ A₀ S (d n ω)) atTop (fun ω => trinQ A₀ S (Z ω))
      (fun _ => P) P' ∧ HasLaw (fun ω => trinQ A₀ S (Z ω)) (chiSq r) P' := by
  obtain ⟨hV, hVe⟩ := trin_V hS hrank
  have hcont : Continuous (trinQ A₀ S) := by
    unfold trinQ
    exact (slutsky_continuous_mulVecE _).inner
      ((slutsky_continuous_mulVecE _).comp (slutsky_continuous_mulVecE _))
  have hlaw := trin_chisq hr hS.posSemidef hZ (A₀ * S⁻¹) (by rw [hVe]; exact hV)
  rw [hVe] at hlaw
  exact ⟨hd.continuous_comp (g := trinQ A₀ S) hcont, hlaw⟩

/-- Proposition 7.11 (b) from (c): a measurable statistic within `o_p` of `q*ₙ` converges in
distribution to `q*(Z) ~ χ²(r)`. -/
theorem trin_limit {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {p r : ℕ} (hr : 0 < r) {d : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} (hd : TendstoInDistribution d atTop Z (fun _ => P) P')
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    {A₀ : Matrix (Fin r) (Fin p) ℝ} (hrank : Function.Injective A₀.transpose.mulVec)
    {T : ℕ → Ω → ℝ} (hT : TendstoInMeasure P (fun n ω => T n ω - trinQ A₀ S (d n ω)) atTop 0)
    (hTm : ∀ n, AEMeasurable (T n) P) :
    TendstoInDistribution T atTop (fun ω => trinQ A₀ S (Z ω)) (fun _ => P) P' ∧
      HasLaw (fun ω => trinQ A₀ S (Z ω)) (chiSq r) P' := by
  obtain ⟨h1, h2⟩ := trin_qstar hr hd hS hZ hrank
  exact ⟨tendstoInDistribution_of_tendstoInMeasure_sub T _ h1 hT hTm, h2⟩

/-! ### The Wald statistic -/

/-- A deterministic function converges uniformly in probability to itself. -/
theorem trin_unif_self {T F : Type*} [PseudoMetricSpace F] {P : Measure Ω} (f : T → F)
    (N : Set T) : UnifTendstoInProb P (fun _ _ θ => f θ) f N := fun ε hε => by
  have he : {ω : Ω | ∃ θ ∈ N, ε ≤ dist (f θ) (f θ)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω ⟨θ, _, h⟩ => absurd (h.trans_eq (dist_self _))
      (not_le.2 hε)
  simp only [he, measure_empty]
  exact tendsto_const_nhds

/-- Hayashi, (7.4.6)–(7.4.7), pp. 489–490: under the null `a(θ₀) = 0`, for `a` differentiable
near `θ₀` with Jacobian `A(θ)` continuous at `θ₀`, and any consistent `θ̌` whose
`√n(θ̌ − θ₀)` is within `o_p` of a sequence `xₙ` convergent in distribution,
`√n a(θ̌) − A₀ √n(θ̌ − θ₀) →p 0` (the mean value expansion (7.4.6) becomes the Taylor expansion
(7.4.7); the rows of `A(θ̄)` are evaluated at different mean values, `eq_7_3_5`). -/
theorem eq_7_4_7 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {p r : ℕ} {θc : ℕ → Ω → (Fin p → ℝ)} {θ₀ : Fin p → ℝ}
    (hcons : TendstoInMeasure P θc atTop (fun _ => θ₀))
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {X : Ω' → EuclideanSpace ℝ (Fin p)}
    (hx : TendstoInDistribution x atTop X (fun _ => P) P')
    (hU : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θc n ω - θ₀)) -
      x n ω) atTop 0)
    {a : (Fin p → ℝ) → Fin r → ℝ} (hnull : a θ₀ = 0)
    {Da : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hda : ∀ θ ∈ ball θ₀ ρ, ∀ i, HasFDerivAt (fun θ' => a θ' i) (Da θ i) θ)
    (hAc : ∀ i j, ContinuousAt (fun θ => gm_jacobian (Da θ) i j) θ₀) :
    TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • a (θc n ω)) -
      mulVecE (gm_jacobian (Da θ₀)) (WithLp.toLp 2 (Real.sqrt n • (θc n ω - θ₀)))) atTop 0 := by
  classical
  have hsx : ∀ n ω, ∃ s : Fin r → ℝ, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      (θc n ω ∈ ball θ₀ ρ → a (θc n ω) = a θ₀ + (mvJac Da θ₀ (θc n ω) s).mulVec (θc n ω - θ₀)) := by
    intro n ω
    by_cases hb : θc n ω ∈ ball θ₀ ρ
    · obtain ⟨s, hs, heq⟩ := eq_7_3_5 hda hb
      exact ⟨s, hs, fun _ => heq⟩
    · exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun h' => absurd h' hb⟩
  choose s hs01 hsexp using hsx
  set Ab : ℕ → Ω → Matrix (Fin r) (Fin p) ℝ := fun n ω => mvJac Da θ₀ (θc n ω) (s n ω)
    with hAbdef
  have hAb : PlimMat P Ab (gm_jacobian (Da θ₀)) := by
    have h := footnote_11_rows (H := fun _ _ θ => gm_jacobian (Da θ)) (ball_mem_nhds θ₀ hρ)
      (fun i j => trin_unif_self (fun θ => gm_jacobian (Da θ) i j) _) hAc
      (θb := fun i n ω => θ₀ + s n ω i • (θc n ω - θ₀))
      (fun i => mv_consistent hcons fun n ω => mv_dist_le (hs01 n ω i))
    exact h
  have hD : PlimMat P (fun n ω => Ab n ω - gm_jacobian (Da θ₀)) 0 := fun i j =>
    modes_tendstoInMeasure_iff_sub.1 (hAb i j)
  have h1 := trin_isop_near hx hU hD
  refine an_tendstoInMeasure_of_eq h1 ?_
  have hc := (tendstoInMeasure_iff_dist.1 hcons) ρ hρ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  have hb : θc n ω ∈ ball θ₀ ρ := mem_ball.2 (not_le.1 hlt)
  apply hω
  rw [slutsky_mulVecE_sub, hsexp n ω hb, hnull, zero_add]
  simp [mvJac, Ab, mulVecE, Matrix.mulVec_smul]

/-- Hayashi, (7.4.9), p. 490: under (D) (`Ψ = −Σ`) the asymptotic variance `A₀Ψ⁻¹ΣΨ⁻¹A₀'` of
`√n a(θ̂)` is `A₀Σ⁻¹A₀'`. -/
theorem eq_7_4_9 {p r : ℕ} (A₀ : Matrix (Fin r) (Fin p) ℝ) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.det ≠ 0) (hSt : S.transpose = S) :
    A₀ * (-S)⁻¹ * S * ((-S)⁻¹).transpose * A₀.transpose = A₀ * S⁻¹ * A₀.transpose := by
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hS
  rw [cml_inv_neg hS, Matrix.transpose_neg, Matrix.transpose_nonsing_inv, hSt]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  rw [Matrix.mul_assoc (A₀ * S⁻¹) S, Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one]

/-- `A(θ̌) →p A₀` for a consistent `θ̌` and a Jacobian continuous at `θ₀`. -/
theorem trin_jac_plim {P : Measure Ω} {p r : ℕ} {θc : ℕ → Ω → (Fin p → ℝ)} {θ₀ : Fin p → ℝ}
    (hcons : TendstoInMeasure P θc atTop (fun _ => θ₀))
    {Da : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ}
    (hAc : ∀ i j, ContinuousAt (fun θ => gm_jacobian (Da θ) i j) θ₀) :
    PlimMat P (fun n ω => gm_jacobian (Da (θc n ω))) (gm_jacobian (Da θ₀)) :=
  footnote_11_mat (H := fun _ _ θ => gm_jacobian (Da θ)) Filter.univ_mem
    (fun i j => trin_unif_self (fun θ => gm_jacobian (Da θ) i j) _) hAc hcons

/-- Hayashi, (7.4.8) and (7.4.11), pp. 490–491 (the Wald statistic of Table 7.2): under the null
(7.4.1)–(7.4.3) and the working assumptions (A), (B), (D) (`Ψ = −Σ`), with `Σ̂ →p Σ`, the Wald
statistic `W = n a(θ̂)'[A(θ̂)Σ̂⁻¹A(θ̂)']⁻¹a(θ̂)` differs from the common quadratic form
`q*(dₙ) = (A₀Σ⁻¹dₙ)'(A₀Σ⁻¹A₀')⁻¹(A₀Σ⁻¹dₙ)` by `o_p`. -/
theorem eq_7_4_11 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {p r : ℕ} {θh : ℕ → Ω → (Fin p → ℝ)} {θ₀ : Fin p → ℝ}
    (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {d : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} (hd : TendstoInDistribution d atTop Z (fun _ => P) P')
    {S Ψ : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hD : Ψ = -S)
    (hA : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) +
      mulVecE Ψ⁻¹ (d n ω)) atTop 0)
    {a : (Fin p → ℝ) → Fin r → ℝ} (hnull : a θ₀ = 0)
    {Da : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hda : ∀ θ ∈ ball θ₀ ρ, ∀ i, HasFDerivAt (fun θ' => a θ' i) (Da θ i) θ)
    (hAc : ∀ i j, ContinuousAt (fun θ => gm_jacobian (Da θ) i j) θ₀)
    (hrank : Function.Injective (gm_jacobian (Da θ₀)).transpose.mulVec)
    {Sh : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} (hSh : PlimMat P Sh S) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) * (a (θh n ω) ⬝ᵥ
      ((gm_jacobian (Da (θh n ω)) * (Sh n ω)⁻¹ * (gm_jacobian (Da (θh n ω))).transpose)⁻¹.mulVec
        (a (θh n ω)))) - trinQ (gm_jacobian (Da θ₀)) S (d n ω)) atTop 0 := by
  set A₀ := gm_jacobian (Da θ₀) with hA₀
  have hSd : S.det ≠ 0 := hS.det_pos.ne'
  obtain ⟨hV, -⟩ := trin_V hS hrank
  -- `√n(θ̂ − θ₀) = Σ⁻¹dₙ + o_p`
  have hx : TendstoInDistribution (fun n ω => mulVecE S⁻¹ (d n ω)) atTop
      (fun ω => mulVecE S⁻¹ (Z ω)) (fun _ => P) P' :=
    hd.continuous_comp (g := mulVecE S⁻¹) (slutsky_continuous_mulVecE _)
  have hU : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) -
      mulVecE S⁻¹ (d n ω)) atTop 0 := by
    refine hA.congr_left fun n => Eventually.of_forall fun ω => ?_
    beta_reduce
    rw [hD, cml_inv_neg hSd, an_neg_mulVecE]
    exact (sub_eq_add_neg _ _).symm
  -- `√n a(θ̂) = A₀Σ⁻¹dₙ + o_p`
  have h1 := eq_7_4_7 hcons hx hU hnull hρ hda hAc
  rw [← hA₀] at h1
  have h2 := trin_isop_mulVecE (an_plimMat_const (P := P) A₀) hU
  have hy : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • a (θh n ω)) -
      mulVecE A₀ (mulVecE S⁻¹ (d n ω))) atTop 0 := by
    refine (stochorder_isop_add (E := EuclideanSpace ℝ (Fin r)) h1 h2).congr_left
      fun n => Eventually.of_forall fun ω => ?_
    rw [trin_mulVecE_sub, sub_add_sub_cancel]
  have hxx : TendstoInDistribution (fun n ω => mulVecE A₀ (mulVecE S⁻¹ (d n ω))) atTop
      (fun ω => mulVecE A₀ (mulVecE S⁻¹ (Z ω))) (fun _ => P) P' :=
    hx.continuous_comp (g := mulVecE A₀) (slutsky_continuous_mulVecE _)
  -- `[A(θ̂)Σ̂⁻¹A(θ̂)']⁻¹ →p (A₀Σ⁻¹A₀')⁻¹`
  have hAh := trin_jac_plim hcons hAc
  have hAt := cmt_plimMat_comp hAh (g := Matrix.transpose)
    (Continuous.matrix_transpose continuous_id).continuousAt
  have hM := cmt_plimMat_inv (cmt_plimMat_mul (cmt_plimMat_mul hAh (cmt_plimMat_inv hSh hSd)) hAt)
    hV.det_pos.ne'
  have hq := trin_quad hxx hy hM
  refine hq.congr_left fun n => Eventually.of_forall fun ω => ?_
  beta_reduce
  rw [trin_inner_smul, trinQ, an_mulVecE_mulVecE]

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The constrained estimator, the LM and LR statistics and the trinity (Hayashi §7.4,
pp. 488–495)

* `eq_7_4_4`: consistency of the constrained extremum estimator `θ̃` (7.4.4), which maximises
  `Qₙ` over `Θ ∩ {a = 0}` (Hayashi cites Newey–McFadden Theorem 9.1 and Gallant–White).
* `eq_7_4_15`: the Lagrange first-order conditions (7.4.15) `∂Qₙ(θ̃)/∂θ + A(θ̃)'γₙ = 0` at an
  interior constrained maximiser with `A(θ̃)` of full row rank (Mathlib's Lagrange multiplier
  theorem).
* `trin_taylor2`: the second-order mean value expansion (Review Question 7.4.6) along a segment
  (by Rolle's theorem twice).
* `prop_7_11_a`: **Proposition 7.11 (a)** for M-estimators: under the null, with (D), `θ̃` is
  consistent and `√n(θ̃ − θ₀) = (Σ⁻¹ − Σ⁻¹A₀'V⁻¹A₀Σ⁻¹)dₙ + o_p`, `√nγₙ = −V⁻¹A₀Σ⁻¹dₙ + o_p`
  ((7.4.21)–(7.4.22); `V = A₀Σ⁻¹A₀'`), from the bordered system (7.4.20) solved with the
  partitioned inverse (`trin_bordered`), via the engine `an_taylor` on `ℝ^{p+r}`.
* `eq_7_4_25` (LM), `eq_7_4_30` (LR), and **Proposition 7.11 (b), (c)** (`prop_7_11`): each of the
  Wald, LM and LR statistics of Table 7.2 is `q*(dₙ) + o_p`, so their differences vanish in
  probability and all converge in distribution to `χ²(r)`.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Miao.StructuralEstimation Econometrics.Asymptotics Econometrics.SamplingDistributions
open scoped ENNReal

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-! ### Consistency and the first-order conditions of the constrained estimator -/

/-- Hayashi, (7.4.4), p. 488 (cited there to Newey–McFadden, Theorem 9.1): the constrained
extremum estimator `θ̃`, maximising `Qₙ(θ)` over `Θ ∩ {a(θ) = 0}`, is consistent when `Qₙ → Q₀`
uniformly in probability over `Θ` and `θ₀` (which satisfies `a(θ₀) = 0` under the null) is a
well-separated maximum of `Q₀` on `Θ`: the limit constrained problem is solved by `θ₀`. -/
theorem eq_7_4_4 {T : Type*} [MetricSpace T] {P : Measure Ω} {Q : ℕ → Ω → T → ℝ}
    {Q₀ : T → ℝ} {Θ : Set T} {θ₀ : T} {r : ℕ} {a : T → Fin r → ℝ}
    (hunif : UnifTendstoInProb P Q Q₀ Θ) (hsep : IsWellSeparatedMax Q₀ Θ θ₀) (hnull : a θ₀ = 0)
    {θt : ℕ → Ω → T} (hθt : IsExtremumEstimator Q (Θ ∩ {θ | a θ = 0}) θt) :
    TendstoInMeasure P θt atTop (fun _ => θ₀) := by
  refine theorem_22_1_max (an_unif_mono hunif Set.inter_subset_left) ?_ hθt
  obtain ⟨hθ₀, hsep⟩ := hsep
  exact ⟨⟨hθ₀, hnull⟩, fun ε hε => (hsep ε hε).imp fun η ⟨hη, h⟩ =>
    ⟨hη, fun θ hθ hd => h θ hθ.1 hd⟩⟩

/-- Full row rank of `A` (`A'` injective) makes `AA'` nonsingular. -/
theorem trin_det_mul_transpose {p r : ℕ} {A : Matrix (Fin r) (Fin p) ℝ}
    (hA : Function.Injective A.transpose.mulVec) : (A * A.transpose).det ≠ 0 := by
  have h := (trin_V (S := 1) Matrix.PosDef.one hA).1
  simp only [inv_one, Matrix.mul_one] at h
  exact h.det_pos.ne'

/-- Hayashi, (7.4.15), p. 491 (the first-order conditions of the constrained problem (7.4.4)):
if `θ̃` maximises `Q` over `Θ ∩ {a = 0}`, `θ̃` is interior to `Θ`, `Q` and the constraints are
strictly differentiable at `θ̃` and `A(θ̃) = ∂a(θ̃)/∂θ'` has full row rank (`det A(θ̃)A(θ̃)' ≠ 0`),
then there is a Lagrange multiplier `γ ∈ ℝ^r` with `∂Q(θ̃)/∂θ + A(θ̃)'γ = 0`. -/
theorem eq_7_4_15 {p r : ℕ} {Q : (Fin p → ℝ) → ℝ} {DQ : (Fin p → ℝ) →L[ℝ] ℝ}
    {a : (Fin p → ℝ) → Fin r → ℝ} {Da : Fin r → (Fin p → ℝ) →L[ℝ] ℝ} {Θ : Set (Fin p → ℝ)}
    {θt : Fin p → ℝ} (hmax : IsMaxOn Q (Θ ∩ {θ | a θ = 0}) θt) (ha : a θt = 0)
    (hint : Θ ∈ 𝓝 θt) (hQ : HasStrictFDerivAt Q DQ θt)
    (hda : ∀ i, HasStrictFDerivAt (fun θ => a θ i) (Da i) θt)
    (hrank : (gm_jacobian Da * (gm_jacobian Da).transpose).det ≠ 0) :
    ∃ γ : Fin r → ℝ, ∀ j, DQ (Pi.single j 1) + ∑ i, γ i * gm_jacobian Da i j = 0 := by
  have hextr : IsLocalExtrOn Q {θ | ∀ i, a θ i = a θt i} θt := by
    refine Or.inr ?_
    refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hint) fun θ ⟨hθs, hθΘ⟩ => ?_
    have hθa : a θ = 0 := funext fun i => by rw [hθs i, ha]
    exact hmax ⟨hθΘ, hθa⟩
  obtain ⟨Λ, Λ₀, hne, hsum⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt hda hQ
  have hrow : ∀ j, ∑ i, Λ i * gm_jacobian Da i j + Λ₀ * DQ (Pi.single j 1) = 0 := fun j => by
    have := congrArg (fun L : (Fin p → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) hsum
    simpa [gm_jacobian] using this
  have hΛ₀ : Λ₀ ≠ 0 := by
    intro h0
    apply hne
    have hAt : (gm_jacobian Da).transpose.mulVec Λ = 0 := funext fun j => by
      have := hrow j
      rw [h0, zero_mul, add_zero] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    have hAA : (gm_jacobian Da * (gm_jacobian Da).transpose).mulVec Λ = 0 := by
      rw [← Matrix.mulVec_mulVec, hAt, Matrix.mulVec_zero]
    have hΛ : Λ = 0 := by
      have hu : IsUnit (gm_jacobian Da * (gm_jacobian Da).transpose) :=
        (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hrank)
      exact (Matrix.mulVec_injective_iff_isUnit.2 hu) (hAA.trans (Matrix.mulVec_zero _).symm)
    rw [hΛ, h0]
    rfl
  refine ⟨Λ₀⁻¹ • Λ, fun j => ?_⟩
  have h := hrow j
  have e : DQ (Pi.single j 1) + ∑ i, (Λ₀⁻¹ • Λ) i * gm_jacobian Da i j =
      Λ₀⁻¹ * (∑ i, Λ i * gm_jacobian Da i j + Λ₀ * DQ (Pi.single j 1)) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum, ← mul_assoc Λ₀⁻¹ Λ₀, inv_mul_cancel₀ hΛ₀, one_mul, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, h, mul_zero]

/-! ### The second-order mean value expansion -/

/-- Hayashi, Review Question 7.4.6 (p. 496, "take for granted the second-order mean value
expansion"), proved: if `f` is twice differentiable on a convex set containing `x` and `y`
(gradient `Df`, Hessian rows `D2`), then for some `t ∈ [0, 1]`
`f(y) = f(x) + Df(x)(y − x) + ½ (y − x)'H(x + t(y − x))(y − x)`. -/
theorem trin_taylor2 {p : ℕ} {f : (Fin p → ℝ) → ℝ} {Df : (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2 : (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ} {C : Set (Fin p → ℝ)} (hC : Convex ℝ C)
    (hd1 : ∀ θ ∈ C, HasFDerivAt f (Df θ) θ)
    (hd2 : ∀ θ ∈ C, ∀ i, HasFDerivAt (fun θ' => Df θ' (Pi.single i 1)) (D2 θ i) θ)
    {x y : Fin p → ℝ} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, f y = f x + Df x (y - x) +
      (1 / 2) * ((y - x) ⬝ᵥ (gm_jacobian (D2 (x + t • (y - x)))).mulVec (y - x)) := by
  set v := y - x with hv
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • v ∈ C := fun s hs => by
    have := hC.add_smul_sub_mem hx hy hs
    simpa [hv] using this
  have hl : ∀ s : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  set g : ℝ → ℝ := fun s => f (x + s • v) with hgdef
  set g1 : ℝ → ℝ := fun s => Df (x + s • v) v with hg1def
  set g2 : ℝ → ℝ := fun s => v ⬝ᵥ (gm_jacobian (D2 (x + s • v))).mulVec v with hg2def
  have hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g1 s) s := fun s hs =>
    (hd1 _ (hmem s hs)).comp_hasDerivAt_of_eq s (hl s) rfl
  have hg1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g1 (g2 s) s := by
    intro s hs
    have hsum : g1 = fun t => ∑ i, Df (x + t • v) (Pi.single i 1) * v i := by
      funext t
      exact gm_clm_apply_eq_sum _ _
    rw [hsum]
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((hd2 _ (hmem s hs) i).comp_hasDerivAt_of_eq s (hl s) rfl).mul_const (v i)
    refine h.congr_deriv ?_
    rw [hg2def]
    simp only [dotProduct, Matrix.mulVec, gm_jacobian, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gm_clm_apply_eq_sum (D2 (x + s • v) i) v, mul_comm]
  -- Rolle on `φ(s) = g(s) − g(0) − s g'(0) − s² K`
  set K := g 1 - g 0 - g1 0 with hK
  set φ : ℝ → ℝ := fun s => g s - g 0 - s * g1 0 - s ^ 2 * K with hφdef
  have hφ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (g1 s - g1 0 - 2 * s * K) s := by
    intro s hs
    have h := (((hg s hs).sub_const (g 0)).sub ((hasDerivAt_id s).mul_const (g1 0))).sub
      ((hasDerivAt_pow 2 s).mul_const K)
    convert h using 1
    · funext t
      simp [hφdef]
    · simp
  obtain ⟨s₁, hs₁, hs₁eq⟩ := exists_hasDerivAt_eq_slope φ
    (fun s => g1 s - g1 0 - 2 * s * K) zero_lt_one
    (fun s hs => (hφ s hs).continuousAt.continuousWithinAt)
    (fun s hs => hφ s (Set.Ioo_subset_Icc_self hs))
  have hφ1 : φ 1 = 0 := by simp [hφdef, hK]
  have hφ0 : φ 0 = 0 := by simp [hφdef]
  rw [hφ1, hφ0, sub_zero, zero_div] at hs₁eq
  have hIcc : Set.Icc 0 s₁ ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc le_rfl hs₁.2.le
  obtain ⟨s₂, hs₂, hs₂eq⟩ := exists_hasDerivAt_eq_slope g1 g2 hs₁.1
    (fun s hs => (hg1 s (hIcc hs)).continuousAt.continuousWithinAt)
    (fun s hs => hg1 s (hIcc (Set.Ioo_subset_Icc_self hs)))
  have hs₁0 : s₁ ≠ 0 := hs₁.1.ne'
  have hK2 : K = (1 / 2) * g2 s₂ := by
    rw [hs₂eq, sub_zero]
    field_simp
    linarith
  refine ⟨s₂, ⟨hs₂.1.le, (hs₂.2.trans hs₁.2).le⟩, ?_⟩
  have hg0 : g 0 = f x := by simp [hgdef]
  have hg1' : g 1 = f y := by simp [hgdef, hv]
  have hg10 : g1 0 = Df x v := by simp [hg1def]
  rw [← hg0, ← hg1', ← hg10]
  have : g 1 = g 0 + g1 0 + K := by rw [hK]; ring
  rw [this, hK2]

/-! ### The bordered system (7.4.20) -/

/-- Element-by-element plims of the four blocks give the plim of the block matrix. -/
theorem trin_plim_fromBlocks {l m n o : Type*} {P : Measure Ω} {A : ℕ → Ω → Matrix n l ℝ}
    {B : ℕ → Ω → Matrix n m ℝ} {C : ℕ → Ω → Matrix o l ℝ} {D : ℕ → Ω → Matrix o m ℝ}
    {A₀ : Matrix n l ℝ} {B₀ : Matrix n m ℝ} {C₀ : Matrix o l ℝ} {D₀ : Matrix o m ℝ}
    (hA : PlimMat P A A₀) (hB : PlimMat P B B₀) (hC : PlimMat P C C₀) (hD : PlimMat P D D₀) :
    PlimMat P (fun n ω => Matrix.fromBlocks (A n ω) (B n ω) (C n ω) (D n ω))
      (Matrix.fromBlocks A₀ B₀ C₀ D₀) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

/-- Hayashi, (7.4.20)–(7.4.21), p. 492, under (D) (`Ψ = −Σ`): the bordered matrix
`[[−Σ, A₀'], [A₀, 0]]` is nonsingular when `Σ > 0` and `A₀` has full row rank, and by the
partitioned inverse its inverse times `[I; 0]` is `[[−Σ⁻¹ + Σ⁻¹A₀'V⁻¹A₀Σ⁻¹], [V⁻¹A₀Σ⁻¹]]`,
`V = A₀Σ⁻¹A₀'`. -/
theorem trin_bordered {p r : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {A₀ : Matrix (Fin r) (Fin p) ℝ} (hrank : Function.Injective A₀.transpose.mulVec) :
    (Matrix.fromBlocks (-S) A₀.transpose A₀ 0).det ≠ 0 ∧
    (Matrix.fromBlocks (-S) A₀.transpose A₀ 0)⁻¹ *
        Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin r) (Fin p) ℝ) =
      Matrix.fromRows (-S⁻¹ + S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹)
        ((A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹) := by
  obtain ⟨hV, -⟩ := trin_V hS hrank
  have hSd : S.det ≠ 0 := hS.det_pos.ne'
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hSd
  have hVu : IsUnit (A₀ * S⁻¹ * A₀.transpose).det := isUnit_iff_ne_zero.2 hV.det_pos.ne'
  have hnS : IsUnit (-S).det := by
    rw [Matrix.det_neg]
    exact (IsUnit.pow _ (isUnit_iff_ne_zero.2 (by norm_num))).mul hSu
  have hdet : (Matrix.fromBlocks (-S) A₀.transpose A₀ 0).det ≠ 0 := by
    let _inst := Matrix.invertibleOfIsUnitDet (-S) hnS
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, cml_inv_neg hSd]
    simp only [Matrix.mul_neg, Matrix.neg_mul, zero_sub, neg_neg]
    exact mul_ne_zero hnS.ne_zero hV.det_pos.ne'
  refine ⟨hdet, ?_⟩
  have hmul : Matrix.fromBlocks (-S) A₀.transpose A₀ 0 *
      Matrix.fromRows (-S⁻¹ + S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹)
        ((A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹) =
      Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin r) (Fin p) ℝ) := by
    rw [Matrix.fromBlocks_mul_fromRows]
    congr 1
    · simp only [Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hSu, Matrix.one_mul]
      abel
    · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.zero_mul, add_zero, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hVu, Matrix.one_mul]
      abel
  rw [← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
    Matrix.one_mul]

/-- The bordered system (7.4.20) in coordinates: from the expanded first-order conditions
`H̄δ + A'γ = −s₀` and the expanded constraint `Āδ = 0`, the stacked vector `c(δ, γ)` solves
`[[H̄, A'], [Ā, 0]] c(δ, γ) = −[I; 0] c s₀`. -/
theorem trin_border_eq {p r : ℕ} {Hb : Matrix (Fin p) (Fin p) ℝ}
    {At Ab : Matrix (Fin r) (Fin p) ℝ} {δ s₀ : Fin p → ℝ} {γ : Fin r → ℝ} (c : ℝ)
    (h1 : Hb.mulVec δ + At.transpose.mulVec γ = -s₀) (h2 : Ab.mulVec δ = 0) :
    mulVecE (Matrix.fromBlocks Hb At.transpose Ab 0)
        (WithLp.toLp 2 (Sum.elim (c • δ) (c • γ))) =
      -mulVecE (Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin r) (Fin p) ℝ))
        (WithLp.toLp 2 (c • s₀)) := by
  unfold mulVecE
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec,
    ← WithLp.toLp_neg]
  congr 1
  funext i
  rcases i with i | i
  · simp only [Sum.elim_inl, Pi.neg_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.mulVec_smul, Matrix.one_mulVec]
    rw [← smul_add, h1]
    simp
  · simp only [Sum.elim_inr, Pi.neg_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.mulVec_smul, h2]
    simp

/-- The first block of a stacked vector. -/
theorem trin_proj1 {p r : ℕ} (u : Fin p → ℝ) (v : Fin r → ℝ) :
    mulVecE (Matrix.fromCols (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin p) (Fin r) ℝ))
      (WithLp.toLp 2 (Sum.elim u v)) = WithLp.toLp 2 u := by
  simp [mulVecE]

/-- The second block of a stacked vector. -/
theorem trin_proj2 {p r : ℕ} (u : Fin p → ℝ) (v : Fin r → ℝ) :
    mulVecE (Matrix.fromCols (0 : Matrix (Fin r) (Fin p) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ))
      (WithLp.toLp 2 (Sum.elim u v)) = WithLp.toLp 2 v := by
  simp [mulVecE]

/-- **Proposition 7.11 (a)** (Hayashi, p. 494; the constrained estimator (7.4.4) is consistent,
`eq_7_4_4`, and asymptotically normal), for M-estimators under the null and (D). Let `θ̃`
maximise `Qₙ = (1/n) Σ m(w_t; θ)` over `Θ ∩ {a = 0}`, consistent for `θ₀`, with
`B(θ₀, r₀) ⊆ Θ`; `m(w; ·)` strictly differentiable with Hessian rows `D2` on the ball, the sample
Hessian converging uniformly in probability on the ball to `Ψ(θ)` continuous at `θ₀`,
`Ψ(θ₀) = −Σ` ((D)), `dₙ = √n (1/n) Σ s(w_t; θ₀) →d Z`; `a` strictly differentiable near `θ₀` with
Jacobian continuous at `θ₀`, `a(θ₀) = 0` and `A₀` of full row rank. Then there are Lagrange
multipliers `γₙ` satisfying the first-order conditions (7.4.15) with probability approaching one,
and (7.4.21)–(7.4.22):
`√n(θ̃ − θ₀) = (Σ⁻¹ − Σ⁻¹A₀'V⁻¹A₀Σ⁻¹)dₙ + o_p` and `√nγₙ = −V⁻¹A₀Σ⁻¹dₙ + o_p`, `V = A₀Σ⁻¹A₀'`. -/
theorem prop_7_11_a {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {p r : ℕ} {Θ : Set (Fin p → ℝ)}
    {m : E → (Fin p → ℝ) → ℝ} {a : (Fin p → ℝ) → Fin r → ℝ} {θt : ℕ → Ω → (Fin p → ℝ)}
    (hθt : IsExtremumEstimator (mObjective m X) (Θ ∩ {θ | a θ = 0}) θt)
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θt atTop (fun _ => θ₀))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball θ₀ r₀ ⊆ Θ)
    {Dm : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r₀, HasStrictFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r₀, ∀ i,
      HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2 x θ i) θ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)) atTop Z
      (fun _ => P) P')
    {Ψ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => Ψ θ i j) (ball θ₀ r₀))
    (hΨc : ∀ i j, ContinuousAt (fun θ => Ψ θ i j) θ₀) (hD : Ψ θ₀ = -S)
    (hnull : a θ₀ = 0) {Da : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ}
    (hda : ∀ θ ∈ ball θ₀ r₀, ∀ i, HasStrictFDerivAt (fun θ' => a θ' i) (Da θ i) θ)
    (hAc : ∀ i j, ContinuousAt (fun θ => gm_jacobian (Da θ) i j) θ₀)
    (hrank : Function.Injective (gm_jacobian (Da θ₀)).transpose.mulVec) :
    ∃ γ : ℕ → Ω → Fin r → ℝ,
      Tendsto (fun n => P {ω | gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω
        (θt n ω) + (gm_jacobian (Da (θt n ω))).transpose.mulVec (γ n ω) ≠ 0}) atTop (𝓝 0) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θt n ω - θ₀)) -
        mulVecE (S⁻¹ - S⁻¹ * (gm_jacobian (Da θ₀)).transpose * (gm_jacobian (Da θ₀) * S⁻¹ *
          (gm_jacobian (Da θ₀)).transpose)⁻¹ * gm_jacobian (Da θ₀) * S⁻¹)
          (WithLp.toLp 2 (Real.sqrt n •
            gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀))) atTop 0 ∧
      TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • γ n ω) +
        mulVecE ((gm_jacobian (Da θ₀) * S⁻¹ * (gm_jacobian (Da θ₀)).transpose)⁻¹ *
          gm_jacobian (Da θ₀) * S⁻¹)
          (WithLp.toLp 2 (Real.sqrt n •
            gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀))) atTop 0 := by
  classical
  set sc : E → (Fin p → ℝ) → Fin p → ℝ := fun x θ i => Dm x θ (Pi.single i 1) with hscdef
  set A₀ := gm_jacobian (Da θ₀) with hA₀
  -- the good event: `θ̃` interior and `A(θ̃)` of full row rank
  have hsx : ∀ n ω, ∃ (s1 : Fin p → ℝ) (s2 : Fin r → ℝ) (γ : Fin r → ℝ),
      (∀ i, s1 i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, s2 i ∈ Set.Icc (0 : ℝ) 1) ∧
      (θt n ω ∈ ball θ₀ r₀ → (gm_jacobian (Da (θt n ω)) *
          (gm_jacobian (Da (θt n ω))).transpose).det ≠ 0 →
        gm_sampleMoment X sc n ω (θt n ω) = gm_sampleMoment X sc n ω θ₀ +
          (mvJac (gm_sampleDeriv X D2 n ω) θ₀ (θt n ω) s1).mulVec (θt n ω - θ₀) ∧
        a (θt n ω) = a θ₀ + (mvJac Da θ₀ (θt n ω) s2).mulVec (θt n ω - θ₀) ∧
        gm_sampleMoment X sc n ω (θt n ω) +
          (gm_jacobian (Da (θt n ω))).transpose.mulVec γ = 0) := by
    intro n ω
    by_cases hb : θt n ω ∈ ball θ₀ r₀
    · by_cases hdet : (gm_jacobian (Da (θt n ω)) * (gm_jacobian (Da (θt n ω))).transpose).det
          ≠ 0
      · obtain ⟨s1, hs1, he1⟩ := eq_7_3_5 (h := gm_sampleMoment X sc n ω)
          (Dh := gm_sampleDeriv X D2 n ω) (fun θ hθ i =>
            gm_hasFDerivAt_sampleMoment (fun x i' => hd2 x θ hθ i') n ω i) hb
        obtain ⟨s2, hs2, he2⟩ := eq_7_3_5 (h := a) (Dh := Da)
          (fun θ hθ i => (hda θ hθ i).hasFDerivAt) hb
        have hQ : HasStrictFDerivAt (mObjective m X n ω)
            ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, Dm (X t ω) (θt n ω)) (θt n ω) := by
          have h := (HasStrictFDerivAt.fun_sum (u := Finset.range n)
            fun t _ => hd1 (X t ω) _ hb).const_mul ((n : ℝ)⁻¹)
          exact h
        obtain ⟨γ, hγ⟩ := eq_7_4_15 ((hθt n ω).2) ((hθt n ω).1.2)
          (Filter.mem_of_superset (isOpen_ball.mem_nhds hb) hball) hQ
          (fun i => hda _ hb i) hdet
        refine ⟨s1, s2, γ, hs1, hs2, fun _ _ => ⟨he1, he2, funext fun j => ?_⟩⟩
        have := hγ j
        simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul] at this
        simp only [Pi.add_apply, Pi.zero_apply, gm_sampleMoment, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, hscdef]
        rw [← this]
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · exact ⟨0, 0, 0, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => ⟨le_rfl, zero_le_one⟩,
          fun _ h => absurd h hdet⟩
    · exact ⟨0, 0, 0, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => ⟨le_rfl, zero_le_one⟩,
        fun h => absurd h hb⟩
  choose s1 s2 γ hs1 hs2 hgood using hsx
  set At : ℕ → Ω → Matrix (Fin r) (Fin p) ℝ := fun n ω => gm_jacobian (Da (θt n ω)) with hAtdef
  set Hb : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω => mvJac (gm_sampleDeriv X D2 n ω) θ₀ (θt n ω) (s1 n ω) with hHbdef
  set Ab : ℕ → Ω → Matrix (Fin r) (Fin p) ℝ := fun n ω => mvJac Da θ₀ (θt n ω) (s2 n ω)
    with hAbdef
  -- plims of the blocks
  have hHb : PlimMat P Hb (-S) := by
    have h := footnote_11_rows (ball_mem_nhds θ₀ hr₀) hu hΨc
      (θb := fun i n ω => θ₀ + s1 n ω i • (θt n ω - θ₀))
      (fun i => mv_consistent hcons fun n ω => mv_dist_le (hs1 n ω i))
    rw [hD] at h
    exact h
  have hAt := trin_jac_plim hcons hAc
  have hAtt := cmt_plimMat_comp hAt (g := Matrix.transpose)
    (Continuous.matrix_transpose continuous_id).continuousAt
  have hAb : PlimMat P Ab A₀ := by
    have h := footnote_11_rows (H := fun _ _ θ => gm_jacobian (Da θ)) (ball_mem_nhds θ₀ hr₀)
      (fun i j => trin_unif_self (fun θ => gm_jacobian (Da θ) i j) _) hAc
      (θb := fun i n ω => θ₀ + s2 n ω i • (θt n ω - θ₀))
      (fun i => mv_consistent hcons fun n ω => mv_dist_le (hs2 n ω i))
    exact h
  have hM := trin_plim_fromBlocks hHb hAtt hAb (an_plimMat_const (P := P) 0)
  obtain ⟨hdet, hinv⟩ := trin_bordered hS hrank
  -- the good event has probability approaching one
  have hAA : Tendsto (fun n => P {ω | (At n ω * (At n ω).transpose).det = 0}) atTop (𝓝 0) :=
    an_det_eq_zero (cmt_plimMat_mul hAt hAtt) (trin_det_mul_transpose hrank)
  have hball' := (tendstoInMeasure_iff_dist.1 hcons) r₀ hr₀
  have hbad : ∀ n, P {ω | ¬ (θt n ω ∈ ball θ₀ r₀ ∧
      (At n ω * (At n ω).transpose).det ≠ 0)} ≤
      P {ω | r₀ ≤ dist (θt n ω) θ₀} + P {ω | (At n ω * (At n ω).transpose).det = 0} := by
    intro n
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq, not_and_or, not_not, mem_ball, not_lt] at hω
    exact hω
  have hbad0 : Tendsto (fun n => P {ω | ¬ (θt n ω ∈ ball θ₀ r₀ ∧
      (At n ω * (At n ω).transpose).det ≠ 0)}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hball'.add hAA) (fun _ => zero_le) hbad
  set U : ℕ → Ω → EuclideanSpace ℝ (Fin p ⊕ Fin r) := fun n ω =>
    WithLp.toLp 2 (Sum.elim (Real.sqrt n • (θt n ω - θ₀)) (Real.sqrt n • γ n ω)) with hUdef
  set d : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω =>
    WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X sc n ω θ₀) with hddef
  have hgoodU : Tendsto (fun n => P {ω | mulVecE (Matrix.fromBlocks (Hb n ω)
      (At n ω).transpose (Ab n ω) 0) (U n ω) ≠
      -mulVecE ((fun _ _ => Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ)
        (0 : Matrix (Fin r) (Fin p) ℝ)) n ω) (d n ω)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad0
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hG
    apply hω
    obtain ⟨e1, e2, e3⟩ := hgood n ω hG.1 hG.2
    refine trin_border_eq (Real.sqrt n) ?_ ?_
    · rw [e1] at e3
      have : (Hb n ω).mulVec (θt n ω - θ₀) + (At n ω).transpose.mulVec (γ n ω) =
          -gm_sampleMoment X sc n ω θ₀ := by
        rw [eq_neg_iff_add_eq_zero, ← e3]
        simp only [hHbdef, hAtdef]
        abel
      exact this
    · rw [hnull, zero_add, (hθt n ω).1.2] at e2
      exact e2.symm
  have h1 := an_taylor hclt hM hdet (an_plimMat_const (P := P) _) hgoodU
  rw [hinv] at h1
  refine ⟨γ, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad0
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hG
    exact hω (hgood n ω hG.1 hG.2).2.2
  · have h2 := trin_isop_mulVecE (an_plimMat_const (P := P) (Matrix.fromCols
      (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin p) (Fin r) ℝ))) h1
    refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
    have hL : -S⁻¹ + S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹ =
        -(S⁻¹ - S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹) := by abel
    rw [trin_mulVecE_add, trin_proj1, an_mulVecE_mulVecE, Matrix.fromCols_mul_fromRows,
      Matrix.one_mul, Matrix.zero_mul, add_zero, hL, an_neg_mulVecE, ← sub_eq_add_neg]
  · have h2 := trin_isop_mulVecE (an_plimMat_const (P := P) (Matrix.fromCols
      (0 : Matrix (Fin r) (Fin p) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ))) h1
    refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
    rw [trin_mulVecE_add, trin_proj2, an_mulVecE_mulVecE, Matrix.fromCols_mul_fromRows,
      Matrix.one_mul, Matrix.zero_mul, zero_add]

/-! ### The LM and LR statistics -/

/-- `(Mv)'N(Mv) = v'(M'NM)v`. -/
theorem trin_inner_mat {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ)
    (N : Matrix ι ι ℝ) (v : EuclideanSpace ℝ κ) :
    inner ℝ (mulVecE M v) (mulVecE N (mulVecE M v)) =
      v.ofLp ⬝ᵥ (M.transpose * N * M).mulVec v.ofLp := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, mulVecE, WithLp.ofLp_toLp, star_trivial]
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  rw [dotProduct_comm]

/-- The matrix of the common quadratic form: `q*(v) = v'Tv` with `T = Σ⁻¹A₀'V⁻¹A₀Σ⁻¹`. -/
theorem trin_trinQ_eq {p r : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hSt : S.transpose = S)
    (A₀ : Matrix (Fin r) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    trinQ A₀ S v = v.ofLp ⬝ᵥ (S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹).mulVec
      v.ofLp := by
  rw [trinQ, trin_inner_mat, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSt]
  simp only [Matrix.mul_assoc]

/-- The algebra behind (7.4.24) and (7.4.30): with `V = A₀Σ⁻¹A₀'` and
`T = Σ⁻¹A₀'V⁻¹A₀Σ⁻¹`, `T'ΣT = T` and `(ΣT)'Σ⁻¹(ΣT) = T`. -/
theorem trin_T_alg {p r : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {A₀ : Matrix (Fin r) (Fin p) ℝ} (hrank : Function.Injective A₀.transpose.mulVec) :
    (S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹).transpose * S *
        (S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹) =
      S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹ ∧
    (A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹).transpose * S⁻¹ *
        (A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹) =
      S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹ := by
  obtain ⟨hV, -⟩ := trin_V hS hrank
  have hSu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
  have hVu : IsUnit (A₀ * S⁻¹ * A₀.transpose).det := isUnit_iff_ne_zero.2 hV.det_pos.ne'
  have hSt : S.transpose = S := by
    have h := hS.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hVt : (A₀ * S⁻¹ * A₀.transpose).transpose = A₀ * S⁻¹ * A₀.transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hSt, Matrix.mul_assoc]
  set V := A₀ * S⁻¹ * A₀.transpose with hVdef
  have hVi : V⁻¹.transpose = V⁻¹ := by rw [Matrix.transpose_nonsing_inv, hVt]
  have hSi : S⁻¹.transpose = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
  have hVV : A₀ * S⁻¹ * A₀.transpose * V⁻¹ = 1 := Matrix.mul_nonsing_inv _ hVu
  have hSS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hSu
  constructor
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hVi, hSi]
    calc S⁻¹ * (A₀.transpose * (V⁻¹ * (A₀ * S⁻¹))) * S * (S⁻¹ * A₀.transpose * V⁻¹ * A₀ * S⁻¹)
        = S⁻¹ * A₀.transpose * V⁻¹ * (A₀ * (S⁻¹ * S) * S⁻¹ * A₀.transpose * V⁻¹) * A₀ * S⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSS, Matrix.mul_one, hVV, Matrix.mul_one]
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hVi, hSi]
    calc S⁻¹ * (A₀.transpose * (V⁻¹ * A₀)) * S⁻¹ * (A₀.transpose * V⁻¹ * A₀ * S⁻¹)
        = S⁻¹ * A₀.transpose * V⁻¹ * (A₀ * S⁻¹ * A₀.transpose * V⁻¹) * A₀ * S⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVV, Matrix.mul_one]

/-- Hayashi, (7.4.23)–(7.4.25), pp. 492–493 (the LM statistic of Table 7.2, score form): given
Lagrange multipliers satisfying the first-order conditions (7.4.15) with probability approaching
one and the expansion (7.4.22) `√nγₙ = −V⁻¹A₀Σ⁻¹dₙ + o_p` (both from `prop_7_11_a`), and
`Σ̃ →p Σ`, the statistic `LM = n s̄ₙ(θ̃)'Σ̃⁻¹s̄ₙ(θ̃)` (`s̄ₙ = ∂Qₙ/∂θ`) is `q*(dₙ) + o_p`. -/
theorem eq_7_4_25 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {p r : ℕ} {sc : E → (Fin p → ℝ) → Fin p → ℝ}
    {θt : ℕ → Ω → (Fin p → ℝ)} {θ₀ : Fin p → ℝ}
    (hcons : TendstoInMeasure P θt atTop (fun _ => θ₀)) {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X sc n ω θ₀)) atTop Z (fun _ => P) P')
    {Da : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ}
    (hAc : ∀ i j, ContinuousAt (fun θ => gm_jacobian (Da θ) i j) θ₀)
    (hrank : Function.Injective (gm_jacobian (Da θ₀)).transpose.mulVec)
    {γ : ℕ → Ω → Fin r → ℝ}
    (hfoc : Tendsto (fun n => P {ω | gm_sampleMoment X sc n ω (θt n ω) +
      (gm_jacobian (Da (θt n ω))).transpose.mulVec (γ n ω) ≠ 0}) atTop (𝓝 0))
    (hγ : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • γ n ω) +
      mulVecE ((gm_jacobian (Da θ₀) * S⁻¹ * (gm_jacobian (Da θ₀)).transpose)⁻¹ *
        gm_jacobian (Da θ₀) * S⁻¹) (WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X sc n ω θ₀)))
      atTop 0)
    {St : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} (hSt : PlimMat P St S) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) * (gm_sampleMoment X sc n ω (θt n ω) ⬝ᵥ
      (St n ω)⁻¹.mulVec (gm_sampleMoment X sc n ω (θt n ω))) -
      trinQ (gm_jacobian (Da θ₀)) S (WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X sc n ω θ₀)))
      atTop 0 := by
  set A₀ := gm_jacobian (Da θ₀) with hA₀
  set K₂ := (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹ with hK₂
  set d : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω =>
    WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X sc n ω θ₀) with hddef
  set g : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω => WithLp.toLp 2 (Real.sqrt n • γ n ω)
    with hgdef
  have hSd : S.det ≠ 0 := hS.det_pos.ne'
  have hSt' : S.transpose = S := by
    have h := hS.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hxg : TendstoInDistribution (fun n ω => -mulVecE K₂ (d n ω)) atTop
      (fun ω => -mulVecE K₂ (Z ω)) (fun _ => P) P' :=
    hclt.continuous_comp (g := fun z => -mulVecE K₂ z) (slutsky_continuous_mulVecE _).neg
  have hγ' : TendstoInMeasure P (fun n ω => g n ω - -mulVecE K₂ (d n ω)) atTop 0 :=
    hγ.congr_left fun n => Eventually.of_forall fun ω => by
      beta_reduce
      rw [sub_neg_eq_add]
  have hAt := cmt_plimMat_comp (trin_jac_plim hcons hAc) (g := fun A => -A.transpose)
    (Continuous.matrix_transpose continuous_id).neg.continuousAt
  have h1 := trin_mul_near hxg hγ' hAt
  set xx : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω =>
    mulVecE (A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹) (d n ω) with hxxdef
  have hxx : TendstoInDistribution xx atTop
      (fun ω => mulVecE (A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹) (Z ω))
      (fun _ => P) P' :=
    hclt.continuous_comp (g := mulVecE _) (slutsky_continuous_mulVecE _)
  have hy : TendstoInMeasure P (fun (n : ℕ) ω =>
      WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X sc n ω (θt n ω)) - xx n ω) atTop 0 := by
    refine an_tendstoInMeasure_of_eq h1 ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfoc
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hf
    apply hω
    have hs : gm_sampleMoment X sc n ω (θt n ω) =
        -(gm_jacobian (Da (θt n ω))).transpose.mulVec (γ n ω) := eq_neg_of_add_eq_zero_left hf
    have e2 : mulVecE (-A₀.transpose) (-mulVecE K₂ (d n ω)) = xx n ω := by
      rw [an_neg_mulVecE, an_mulVecE_neg, neg_neg, an_mulVecE_mulVecE, hxxdef, hK₂]
      simp only [Matrix.mul_assoc]
    rw [← e2, hs]
    simp [mulVecE, hgdef, Matrix.neg_mulVec, Matrix.mulVec_smul]
    rfl
  have hM := cmt_plimMat_inv hSt hSd
  have hq := trin_quad hxx hy hM
  refine hq.congr_left fun n => Eventually.of_forall fun ω => ?_
  beta_reduce
  rw [trin_inner_smul, hxxdef, trin_inner_mat, (trin_T_alg hS hrank).2, trin_trinQ_eq hSt']

/-- Points between two consistent estimators are consistent. -/
theorem trin_consistent_between {P : Measure Ω} {p : ℕ} {θ₀ : Fin p → ℝ}
    {θ₁ θ₂ θm : ℕ → Ω → (Fin p → ℝ)} (h₁ : TendstoInMeasure P θ₁ atTop (fun _ => θ₀))
    (h₂ : TendstoInMeasure P θ₂ atTop (fun _ => θ₀))
    (hle : ∀ n ω, dist (θm n ω) θ₀ ≤ dist (θ₁ n ω) θ₀ + dist (θ₂ n ω) θ₀) :
    TendstoInMeasure P θm atTop (fun _ => θ₀) := by
  rw [tendstoInMeasure_iff_dist] at h₁ h₂ ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => P {ω | ε / 2 ≤ dist (θ₁ n ω) θ₀} + P {ω | ε / 2 ≤ dist (θ₂ n ω) θ₀})
    (by simpa using (h₁ _ (half_pos hε)).add (h₂ _ (half_pos hε))) (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hn
  push Not at hn
  linarith [hle n ω]

/-- Hayashi, (7.4.27)–(7.4.30), p. 493 (the LR statistic of Table 7.2) for M-estimators: under
(D) and with both estimators interior with probability approaching one, given the expansions
`√n(θ̂ − θ₀) = Σ⁻¹dₙ + o_p` ((A) with (D)) and `√n(θ̃ − θ₀) = (Σ⁻¹ − T)dₙ + o_p` ((7.4.21);
`T = Σ⁻¹A₀'V⁻¹A₀Σ⁻¹`, `prop_7_11_a`), `LR = 2n(Qₙ(θ̂) − Qₙ(θ̃))` is
`n(θ̂ − θ̃)'Σ(θ̂ − θ̃) + o_p = q*(dₙ) + o_p` (the second-order mean value expansion,
`trin_taylor2`, replaces the Taylor expansion of Review Question 7.4.6). -/
theorem eq_7_4_30 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {p r : ℕ} {Θ : Set (Fin p → ℝ)}
    {m : E → (Fin p → ℝ) → ℝ} {θh θt : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (mObjective m X) Θ θh)
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    (hconst : TendstoInMeasure P θt atTop (fun _ => θ₀))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball θ₀ r₀ ⊆ Θ)
    {Dm : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r₀, HasFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r₀, ∀ i,
      HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2 x θ i) θ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)) atTop Z
      (fun _ => P) P')
    {Ψ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => Ψ θ i j) (ball θ₀ r₀))
    (hΨc : ∀ i j, ContinuousAt (fun θ => Ψ θ i j) θ₀) (hD : Ψ θ₀ = -S)
    {A₀ : Matrix (Fin r) (Fin p) ℝ} (hrank : Function.Injective A₀.transpose.mulVec)
    (hU : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) -
      mulVecE S⁻¹ (WithLp.toLp 2 (Real.sqrt n •
        gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀))) atTop 0)
    (hUt : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θt n ω - θ₀)) -
      mulVecE (S⁻¹ - S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹)
        (WithLp.toLp 2 (Real.sqrt n •
          gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀))) atTop 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => 2 * (n : ℝ) *
      (mObjective m X n ω (θh n ω) - mObjective m X n ω (θt n ω)) - trinQ A₀ S
        (WithLp.toLp 2 (Real.sqrt n •
          gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀))) atTop 0 := by
  classical
  set sc : E → (Fin p → ℝ) → Fin p → ℝ := fun x θ i => Dm x θ (Pi.single i 1) with hscdef
  set T := S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹ with hTdef
  set d : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω =>
    WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X sc n ω θ₀) with hddef
  have hSt : S.transpose = S := by
    have h := hS.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  -- the second-order mean values
  have hsx : ∀ n ω, ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ (θh n ω ∈ ball θ₀ r₀ →
      θt n ω ∈ ball θ₀ r₀ → mObjective m X n ω (θt n ω) = mObjective m X n ω (θh n ω) +
        (1 / 2) * ((θt n ω - θh n ω) ⬝ᵥ (gm_sampleJac X D2 n ω
          (θh n ω + t • (θt n ω - θh n ω))).mulVec (θt n ω - θh n ω))) := by
    intro n ω
    by_cases hb : θh n ω ∈ ball θ₀ r₀ ∧ θt n ω ∈ ball θ₀ r₀
    · have hD1 : ∀ θ ∈ ball θ₀ r₀, HasFDerivAt (mObjective m X n ω)
          ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, Dm (X t ω) θ) θ := fun θ hθ => by
        have h := (HasFDerivAt.fun_sum (u := Finset.range n)
          fun t _ => hd1 (X t ω) θ hθ).const_mul ((n : ℝ)⁻¹)
        exact h
      have hfun : ∀ i, (fun θ' => ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, Dm (X t ω) θ')
          (Pi.single i 1)) = fun θ' => gm_sampleMoment X sc n ω θ' i := fun i => by
        funext θ'
        simp [gm_sampleMoment, hscdef]
      have hD2 : ∀ θ ∈ ball θ₀ r₀, ∀ i, HasFDerivAt (fun θ' => ((n : ℝ)⁻¹ •
          ∑ t ∈ Finset.range n, Dm (X t ω) θ') (Pi.single i 1)) (gm_sampleDeriv X D2 n ω θ i) θ :=
        fun θ hθ i => by
          rw [hfun i]
          exact gm_hasFDerivAt_sampleMoment (fun x i' => hd2 x θ hθ i') n ω i
      obtain ⟨t, ht, heq⟩ := trin_taylor2 (convex_ball θ₀ r₀) hD1 hD2 hb.1 hb.2
      refine ⟨t, ht, fun _ _ => ?_⟩
      have hfoc := eq_7_3_4 (Dm := Dm) (fun x => hd1 x _ hb.1)
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hb.1) hball) ((hθh n ω).2)
      have h0 : ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, Dm (X t ω) (θh n ω)) (θt n ω - θh n ω) = 0 := by
        rw [gm_clm_apply_eq_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have := congrFun hfoc j
        have e := congrFun (hfun j) (θh n ω)
        rw [e, this, Pi.zero_apply, zero_mul]
      rw [heq, h0, add_zero]
      rfl
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
  choose t ht hexp using hsx
  set θm : ℕ → Ω → (Fin p → ℝ) := fun n ω => θh n ω + t n ω • (θt n ω - θh n ω) with hθmdef
  have hθm : TendstoInMeasure P θm atTop (fun _ => θ₀) := by
    refine trin_consistent_between hcons hconst fun n ω => ?_
    have e : θm n ω - θ₀ = (1 - t n ω) • (θh n ω - θ₀) + t n ω • (θt n ω - θ₀) := by
      simp only [hθmdef, smul_sub, sub_smul, one_smul]
      abel
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(ht n ω).2])]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(ht n ω).1])
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht n ω).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (ht n ω).2
  have hH : PlimMat P (fun n ω => -gm_sampleJac X D2 n ω (θm n ω)) S := by
    have h := footnote_11_mat (ball_mem_nhds θ₀ hr₀) hu hΨc hθm
    rw [hD] at h
    have h2 := cmt_plimMat_comp h (g := fun M => -M) continuous_neg.continuousAt
    simpa using h2
  -- the vector `√n(θ̃ − θ̂) = −T dₙ + o_p`
  have hxv : TendstoInDistribution (fun n ω => mulVecE (-T) (d n ω)) atTop
      (fun ω => mulVecE (-T) (Z ω)) (fun _ => P) P' :=
    hclt.continuous_comp (g := mulVecE (-T)) (slutsky_continuous_mulVecE _)
  have hUn : TendstoInMeasure P (fun (n : ℕ) ω => -(WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) -
      mulVecE S⁻¹ (d n ω))) atTop 0 := by
    rw [tendstoInMeasure_iff_dist] at hU ⊢
    intro ε hε
    refine (hU ε hε).congr fun n => ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, dist_zero_right, norm_neg]
    exact Iff.rfl
  have hy : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θt n ω - θh n ω)) -
      mulVecE (-T) (d n ω)) atTop 0 := by
    refine (stochorder_isop_add (E := EuclideanSpace ℝ (Fin p)) hUt hUn).congr_left
      fun n => Eventually.of_forall fun ω => ?_
    beta_reduce
    rw [slutsky_mulVecE_sub, an_neg_mulVecE]
    have e : WithLp.toLp 2 (Real.sqrt n • (θt n ω - θh n ω)) =
        WithLp.toLp 2 (Real.sqrt n • (θt n ω - θ₀)) -
          WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) := by
      rw [← WithLp.toLp_sub, ← smul_sub, sub_sub_sub_cancel_right]
    rw [e]
    abel
  have hq := trin_quad hxv hy hH
  refine an_tendstoInMeasure_of_eq hq ?_
  have hb1 := (tendstoInMeasure_iff_dist.1 hcons) r₀ hr₀
  have hb2 := (tendstoInMeasure_iff_dist.1 hconst) r₀ hr₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => P {ω | r₀ ≤ dist (θh n ω) θ₀} + P {ω | r₀ ≤ dist (θt n ω) θ₀})
    (by simpa using hb1.add hb2) (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hn
  push Not at hn
  apply hω
  rw [hexp n ω (mem_ball.2 hn.1) (mem_ball.2 hn.2), trin_trinQ_eq hSt, trin_inner_mat]
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [(trin_T_alg hS hrank).1, ← trin_inner_smul]
  simp only [hθmdef, Matrix.neg_mulVec, dotProduct_neg]
  ring

/-- **Proposition 7.11** (the trinity; Hayashi, p. 494) for M-estimators (ML in particular),
parts (b) and (c). Under the null (7.4.1)–(7.4.3) (`a` strictly differentiable near `θ₀` with
Jacobian continuous at `θ₀`, `a(θ₀) = 0`, `A₀` of full row rank), with `θ̂` the measurable
unconstrained and `θ̃` the constrained M-estimator, both consistent, `B(θ₀, r₀) ⊆ Θ`, `m(w; ·)`
strictly differentiable with Hessian rows on the ball, the sample Hessian converging uniformly in
probability on the ball to `Ψ(θ)` continuous at `θ₀` with `Ψ(θ₀) = −Σ` (condition (D), the
information matrix equality for ML), `dₙ = √n (1/n) Σ s(w_t; θ₀) →d Z ~ N(0, Σ)`, `Σ > 0`, and
`Σ̂, Σ̃ →p Σ`: the statistics of Table 7.2,
`W = n a(θ̂)'[A(θ̂)Σ̂⁻¹A(θ̂)']⁻¹a(θ̂)`, `LM = n s̄ₙ(θ̃)'Σ̃⁻¹s̄ₙ(θ̃)` and `LR = 2n(Qₙ(θ̂) − Qₙ(θ̃))`,
each equal `q*(dₙ) + o_p` (so their pairwise differences vanish in probability, (c)), and, if
measurable, each converges in distribution to `q*(Z) ~ χ²(r)` ((b)). Part (a) is
`prop_7_11_a` (and `eq_7_4_4`). -/
theorem prop_7_11 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {p r : ℕ} (hr : 0 < r) {Θ : Set (Fin p → ℝ)}
    {m : E → (Fin p → ℝ) → ℝ} {a : (Fin p → ℝ) → Fin r → ℝ} {θh θt : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (mObjective m X) Θ θh) (hθm : ∀ n, Measurable (θh n))
    (hθt : IsExtremumEstimator (mObjective m X) (Θ ∩ {θ | a θ = 0}) θt)
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    (hconst : TendstoInMeasure P θt atTop (fun _ => θ₀))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball θ₀ r₀ ⊆ Θ)
    {Dm : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r₀, HasStrictFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r₀, ∀ i,
      HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2 x θ i) θ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)) atTop Z
      (fun _ => P) P')
    {Ψ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => Ψ θ i j) (ball θ₀ r₀))
    (hΨc : ∀ i j, ContinuousAt (fun θ => Ψ θ i j) θ₀) (hD : Ψ θ₀ = -S)
    (hnull : a θ₀ = 0) {Da : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ}
    (hda : ∀ θ ∈ ball θ₀ r₀, ∀ i, HasStrictFDerivAt (fun θ' => a θ' i) (Da θ i) θ)
    (hAc : ∀ i j, ContinuousAt (fun θ => gm_jacobian (Da θ) i j) θ₀)
    (hrank : Function.Injective (gm_jacobian (Da θ₀)).transpose.mulVec)
    {Sh St : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} (hSh : PlimMat P Sh S) (hSt : PlimMat P St S) :
    let d : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)
    let W : ℕ → Ω → ℝ := fun n ω => (n : ℝ) * (a (θh n ω) ⬝ᵥ
      ((gm_jacobian (Da (θh n ω)) * (Sh n ω)⁻¹ * (gm_jacobian (Da (θh n ω))).transpose)⁻¹.mulVec
        (a (θh n ω))))
    let LM : ℕ → Ω → ℝ := fun n ω => (n : ℝ) *
      (gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω (θt n ω) ⬝ᵥ
        (St n ω)⁻¹.mulVec (gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω (θt n ω)))
    let LR : ℕ → Ω → ℝ := fun n ω => 2 * (n : ℝ) *
      (mObjective m X n ω (θh n ω) - mObjective m X n ω (θt n ω))
    TendstoInMeasure P (fun n ω => W n ω - trinQ (gm_jacobian (Da θ₀)) S (d n ω)) atTop 0 ∧
    TendstoInMeasure P (fun n ω => LM n ω - trinQ (gm_jacobian (Da θ₀)) S (d n ω)) atTop 0 ∧
    TendstoInMeasure P (fun n ω => LR n ω - trinQ (gm_jacobian (Da θ₀)) S (d n ω)) atTop 0 ∧
    HasLaw (fun ω => trinQ (gm_jacobian (Da θ₀)) S (Z ω)) (chiSq r) P' ∧
    ((∀ n, AEMeasurable (W n) P) → TendstoInDistribution W atTop
      (fun ω => trinQ (gm_jacobian (Da θ₀)) S (Z ω)) (fun _ => P) P') ∧
    ((∀ n, AEMeasurable (LM n) P) → TendstoInDistribution LM atTop
      (fun ω => trinQ (gm_jacobian (Da θ₀)) S (Z ω)) (fun _ => P) P') ∧
    ((∀ n, AEMeasurable (LR n) P) → TendstoInDistribution LR atTop
      (fun ω => trinQ (gm_jacobian (Da θ₀)) S (Z ω)) (fun _ => P) P') := by
  intro d W LM LR
  have hSd : S.det ≠ 0 := hS.det_pos.ne'
  -- (A): the unconstrained Taylor expansion (Proposition 7.8)
  have hΨd : (Ψ θ₀).det ≠ 0 := by
    rw [hD, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hSd
  obtain ⟨hA, -, -⟩ := prop_7_8_unif hθh hθm hcons hr₀ hball
    (fun x θ hθ => (hd1 x θ hθ).hasFDerivAt) hd2 hS.posSemidef hZ hclt hu hΨc hΨd
  have hU : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) -
      mulVecE S⁻¹ (d n ω)) atTop 0 := by
    refine hA.congr_left fun n => Eventually.of_forall fun ω => ?_
    beta_reduce
    rw [hD, cml_inv_neg hSd, an_neg_mulVecE]
    exact (sub_eq_add_neg _ _).symm
  -- (a): the constrained estimator
  obtain ⟨γ, hfoc, hUt, hγ⟩ := prop_7_11_a hθt hconst hr₀ hball hd1 hd2 hS hclt hu hΨc hD hnull
    hda hAc hrank
  have hW := eq_7_4_11 hcons hclt hS hD hA hnull hr₀ (fun θ hθ i => (hda θ hθ i).hasFDerivAt)
    hAc hrank hSh
  have hLM := eq_7_4_25 hconst hS hclt hAc hrank hfoc hγ hSt
  have hLR := eq_7_4_30 hθh hcons hconst hr₀ hball (fun x θ hθ => (hd1 x θ hθ).hasFDerivAt) hd2
    hS hclt hu hΨc hD hrank hU hUt
  have hlaw := (trin_qstar hr hclt hS hZ hrank).2
  exact ⟨hW, hLM, hLR, hlaw, fun hm => (trin_limit hr hclt hS hZ hrank hW hm).1,
    fun hm => (trin_limit hr hclt hS hZ hrank hLM hm).1,
    fun hm => (trin_limit hr hclt hS hZ hrank hLR hm).1⟩

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Hansen's Exercises 22.1–22.4 and Hayashi's Analytical Exercise 3 (f) (Hansen, p. 771;
Hayashi, pp. 503–504)

Hansen's exercises take `Y = X'θ + e` and the m-estimator with `ρ(Y, X, θ) = g(Y − X'θ)`.

* `exercise_22_2_a`: the score `ψ = ∂ρ/∂θ = −X g'(e)`, `e = Y − X'θ` (with `L_x θ = x'θ`,
  `hansenLin`); `exercise_22_2_b`: the Hessian entries `XᵢXⱼ g''(e)` and the outer product of the
  scores `XᵢXⱼ g'(e)²`, so that Theorem 22.4 (`theorem_22_4`) gives
  `V = (E[XX'g''(e)])⁻¹ E[XX'g'(e)²] (E[XX'g''(e)])⁻¹`.
* `exercise_22_2_center` and `exercise_22_3_counterexample`: as the survey notes, the exercises
  implicitly need `E[X g'(e)] = 0`. This is necessary for `θ₀` (the true `θ`) to be an interior
  minimiser of `S(θ) = E g(Y − X'θ)` (Hansen (22.3), `eq_22_3`); for `g(u) = u⁴/4`, `X = 1` and a
  mean-zero two-point `e` with `E e³ = 2`, `S'(θ₀) = −E e³ ≠ 0`, so the true value is not the
  pseudo-true value.
* `exercise_22_3`: `g(u) = u⁴/4` is `C^∞`, `g' = u³`, `g'' = 3u²`: `ψ = −Xe³`, `Q = 3E[XX'e²]`,
  `Ω = E[XX'e⁶]`.
* `exercise_22_4`: `g(u) = 1 − cos u` is `C^∞`, `g' = sin`, `g'' = cos`: `ψ = −X sin e`,
  `Q = E[XX' cos e]`, `Ω = E[XX' sin² e]`; `exercise_22_4_periodic`: `S` is `2π`-periodic in the
  direction of a coordinate with `X = 1`, so identification fails on a parameter space containing
  `θ₀` and `θ₀ + 2π`.
* `exercise_22_1`: with `ρ = −log f(Y − X'θ)` (`f > 0` differentiable), `ψ = X f'(e)/f(e)`; and
  `exercise_22_1_omega`: if `e` is independent of `X`,
  `E[XᵢXⱼ (f'/f)(e)²] = E[XᵢXⱼ] I_f`, `I_f = E[(f'/f)(e)²]`.
* `exercise_7_3_f`: Hayashi, Analytical Exercise 3(e)–(f): with `SSR_R ≥ SSR_U > 0`,
  `W = n(SSR_R − SSR_U)/SSR_U ≥ LR = n log(SSR_R/SSR_U) ≥ LM = n(SSR_R − SSR_U)/SSR_R`.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology

/-- The linear functional `θ ↦ x'θ` on `ℝ^p`. -/
noncomputable def hansenLin {p : ℕ} (x : Fin p → ℝ) : (Fin p → ℝ) →L[ℝ] ℝ :=
  ∑ i, x i • ContinuousLinearMap.proj i

/-- `L_x θ = x'θ`. -/
theorem hansenLin_apply {p : ℕ} (x θ : Fin p → ℝ) : hansenLin x θ = x ⬝ᵥ θ := by
  simp [hansenLin, dotProduct]

/-- `θ ↦ y − x'θ` has derivative `−L_x`. -/
theorem hansen_hasFDerivAt_resid {p : ℕ} (y : ℝ) (x θ : Fin p → ℝ) :
    HasFDerivAt (fun θ => y - x ⬝ᵥ θ) (-hansenLin x) θ := by
  have h : (fun θ : Fin p → ℝ => x ⬝ᵥ θ) = hansenLin x := by
    funext θ
    rw [hansenLin_apply]
  have := (hasFDerivAt_const y θ).sub ((hansenLin x).hasFDerivAt (x := θ))
  rw [← h, zero_sub] at this
  exact this

/-- Hansen, Exercise 22.2(a), p. 771: for `ρ(Y, X, θ) = g(Y − X'θ)` with `g` differentiable,
`ψ(Y, X, θ) = ∂ρ/∂θ = −X g'(Y − X'θ)`; its `i`-th coordinate is `−Xᵢ g'(e)`. -/
theorem exercise_22_2_a {p : ℕ} {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u) (y : ℝ)
    (x θ : Fin p → ℝ) :
    HasFDerivAt (fun θ => g (y - x ⬝ᵥ θ)) (-g' (y - x ⬝ᵥ θ) • hansenLin x) θ ∧
      ∀ i, (-g' (y - x ⬝ᵥ θ) • hansenLin x) (Pi.single i 1) = -x i * g' (y - x ⬝ᵥ θ) := by
  refine ⟨?_, fun i => ?_⟩
  · have h := (hg (y - x ⬝ᵥ θ)).comp_hasFDerivAt θ (hansen_hasFDerivAt_resid y x θ)
    rw [smul_neg, ← neg_smul] at h
    exact h
  · simp [hansenLin_apply, dotProduct_single]
    ring

/-- Hansen, Exercise 22.2(b), p. 771: with `g` twice differentiable, the score coordinate
`ψᵢ(θ) = −xᵢ g'(y − x'θ)` has derivative with entries `∂ψᵢ/∂θⱼ = xᵢxⱼ g''(e)` (the Hessian of
`ρ`, whose expectation is `Q = E[XX'g''(e)]`), and `ψᵢψⱼ = xᵢxⱼ g'(e)²` (whose expectation is
`Ω`); Theorem 22.4 (`theorem_22_4`) then gives `V = Q⁻¹ΩQ⁻¹`. -/
theorem exercise_22_2_b {p : ℕ} {g' g'' : ℝ → ℝ} (hg' : ∀ u, HasDerivAt g' (g'' u) u) (y : ℝ)
    (x θ : Fin p → ℝ) (i j : Fin p) :
    HasFDerivAt (fun θ => -x i * g' (y - x ⬝ᵥ θ)) ((x i * g'' (y - x ⬝ᵥ θ)) • hansenLin x) θ ∧
      ((x i * g'' (y - x ⬝ᵥ θ)) • hansenLin x) (Pi.single j 1) =
        x i * x j * g'' (y - x ⬝ᵥ θ) ∧
      (-x i * g' (y - x ⬝ᵥ θ)) * (-x j * g' (y - x ⬝ᵥ θ)) =
        x i * x j * g' (y - x ⬝ᵥ θ) ^ 2 := by
  refine ⟨?_, ?_, by ring⟩
  · have h := ((hg' (y - x ⬝ᵥ θ)).comp_hasFDerivAt θ
      (hansen_hasFDerivAt_resid y x θ)).const_mul (-x i)
    convert h using 1
    · rfl
    · simp only [smul_neg, smul_smul, neg_mul, neg_smul, neg_neg]
  · simp [hansenLin_apply, dotProduct_single]
    ring

/-- Hansen, Exercises 22.2–22.4 (the implicit condition): if the true `θ₀` is an interior
minimiser of `S(θ) = E g(Y − X'θ)` (with the interchange of `eq_22_3`), then
`E[X g'(Y − X'θ₀)] = 0`. A corollary of `eq_22_3` with `ψ = −Xg'(e)`. -/
theorem exercise_22_2_center {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Y : Ω → ℝ} {X : Ω → Fin p → ℝ} {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u)
    {θ₀ : Fin p → ℝ} {r : ℝ} (hr : 0 < r)
    (hρi : ∀ θ ∈ Metric.ball θ₀ r, Integrable (fun ω => g (Y ω - X ω ⬝ᵥ θ)) P)
    (hDm : AEStronglyMeasurable (fun ω => -g' (Y ω - X ω ⬝ᵥ θ₀) • hansenLin (X ω)) P)
    {b : Ω → ℝ} (hbi : Integrable b P)
    (hb : ∀ ω, ∀ θ ∈ Metric.ball θ₀ r, ‖-g' (Y ω - X ω ⬝ᵥ θ) • hansenLin (X ω)‖ ≤ b ω)
    (hmin : ∀ θ ∈ Metric.ball θ₀ r,
      ∫ ω, g (Y ω - X ω ⬝ᵥ θ₀) ∂P ≤ ∫ ω, g (Y ω - X ω ⬝ᵥ θ) ∂P) (i : Fin p) :
    ∫ ω, X ω i * g' (Y ω - X ω ⬝ᵥ θ₀) ∂P = 0 := by
  have h := eq_22_3 (W₀ := fun ω => (Y ω, X ω)) (ρf := fun w θ => g (w.1 - w.2 ⬝ᵥ θ))
    (Dρ := fun w θ => -g' (w.1 - w.2 ⬝ᵥ θ) • hansenLin w.2) hr hρi hDm hbi hb
    (fun w θ _ => (exercise_22_2_a hg w.1 w.2 θ).1) hmin i
  have e : (fun ω => (-g' (Y ω - X ω ⬝ᵥ θ₀) • hansenLin (X ω)) (Pi.single i 1)) =
      fun ω => -(X ω i * g' (Y ω - X ω ⬝ᵥ θ₀)) := by
    funext ω
    rw [(exercise_22_2_a hg (Y ω) (X ω) θ₀).2 i]
    ring
  simp only at h
  rw [e, integral_neg, neg_eq_zero] at h
  exact h

/-- Hansen, Exercise 22.3 (the implicit condition fails without symmetry): with
`g(u) = u⁴/4`, `X = 1` and `e` taking the values `2` and `−1` with probabilities `1/3` and `2/3`
(`E e = 0`, `E e³ = 2`), `S(θ) = E g(e − θ)` has `S'(0) = −E e³ = −2 ≠ 0`: the true `θ₀ = 0` is
not a minimiser of `S`, so `θ̂` is not consistent for it. -/
theorem exercise_22_3_counterexample :
    (1 / 3 : ℝ) * 2 + 2 / 3 * (-1) = 0 ∧
    HasDerivAt (fun θ : ℝ => 1 / 3 * ((2 - θ) ^ 4 / 4) + 2 / 3 * ((-1 - θ) ^ 4 / 4)) (-2) 0 ∧
    ¬ IsLocalMin (fun θ : ℝ => 1 / 3 * ((2 - θ) ^ 4 / 4) + 2 / 3 * ((-1 - θ) ^ 4 / 4)) 0 := by
  have hd : HasDerivAt (fun θ : ℝ => 1 / 3 * ((2 - θ) ^ 4 / 4) + 2 / 3 * ((-1 - θ) ^ 4 / 4))
      (-2) 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).const_sub 2).pow 4).div_const 4).const_mul (1 / 3 : ℝ)
    have h2 := ((((hasDerivAt_id (0 : ℝ)).const_sub (-1)).pow 4).div_const 4).const_mul
      (2 / 3 : ℝ)
    convert h1.add h2 using 1
    · rfl
    · norm_num
  refine ⟨by norm_num, hd, fun hmin => ?_⟩
  have := hmin.hasDerivAt_eq_zero hd
  norm_num at this

/-- Hansen, Exercise 22.3 (a)–(c), p. 771: `g(u) = u⁴/4` is infinitely differentiable (so
continuous, differentiable and twice differentiable), `g'(u) = u³`, `g''(u) = 3u²`; hence
`ψ = −Xe³`, `Q = 3E[XX'e²]` and `Ω = E[XX'e⁶]` (`exercise_22_2_b`). -/
theorem exercise_22_3 :
    ContDiff ℝ ⊤ (fun u : ℝ => u ^ 4 / 4) ∧ (∀ u : ℝ, HasDerivAt (fun u => u ^ 4 / 4) (u ^ 3) u) ∧
      (∀ u : ℝ, HasDerivAt (fun u => u ^ 3) (3 * u ^ 2) u) ∧
      ∀ xi xj e : ℝ, (-xi * e ^ 3) * (-xj * e ^ 3) = xi * xj * e ^ 6 := by
  refine ⟨by fun_prop, fun u => ?_, fun u => ?_, fun _ _ _ => by ring⟩
  · convert (hasDerivAt_pow 4 u).div_const 4 using 1
    ring
  · simpa using hasDerivAt_pow 3 u

/-- Hansen, Exercise 22.4 (a)–(c), p. 771: `g(u) = 1 − cos u` is infinitely differentiable,
`g' = sin`, `g'' = cos`; hence `ψ = −X sin e`, `Q = E[XX' cos e]` and `Ω = E[XX' sin² e]`
(`exercise_22_2_b`). -/
theorem exercise_22_4 :
    ContDiff ℝ ⊤ (fun u : ℝ => 1 - Real.cos u) ∧
      (∀ u : ℝ, HasDerivAt (fun u => 1 - Real.cos u) (Real.sin u) u) ∧
      (∀ u : ℝ, HasDerivAt Real.sin (Real.cos u) u) ∧
      ∀ xi xj e : ℝ, (-xi * Real.sin e) * (-xj * Real.sin e) = xi * xj * Real.sin e ^ 2 := by
  refine ⟨by fun_prop, fun u => ?_, Real.hasDerivAt_sin, fun _ _ _ => by ring⟩
  simpa using (Real.hasDerivAt_cos u).const_sub 1

/-- Hansen, Exercise 22.4: with `g(u) = 1 − cos u` the criterion is periodic: shifting `θ` by
`2π` along a coordinate on which `X = 1` leaves `ρ(Y, X, θ)` (hence `S(θ)`) unchanged, so `θ₀` is
not the unique minimiser on any `Θ` containing `θ₀` and `θ₀ + 2πeᵢ` (identification fails). -/
theorem exercise_22_4_periodic {p : ℕ} (y : ℝ) {x : Fin p → ℝ} {i : Fin p} (hxi : x i = 1)
    (θ : Fin p → ℝ) :
    1 - Real.cos (y - x ⬝ᵥ (θ + (2 * Real.pi) • Pi.single i 1)) = 1 - Real.cos (y - x ⬝ᵥ θ) := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_single, hxi, smul_eq_mul, sub_add_eq_sub_sub]
  simp only [mul_one]
  rw [Real.cos_sub_two_pi]

/-- Hansen, Exercise 22.1 (b), p. 771: with `ρ(Y, X, θ) = −log f(Y − X'θ)` (`f > 0`
differentiable, the negative log likelihood of the location model), the score is
`ψ = X f'(e)/f(e)`; its `i`-th coordinate is `xᵢ f'(e)/f(e)`. -/
theorem exercise_22_1 {p : ℕ} {f f' : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (f' u) u)
    (hpos : ∀ u, 0 < f u) (y : ℝ) (x θ : Fin p → ℝ) :
    HasFDerivAt (fun θ => -Real.log (f (y - x ⬝ᵥ θ)))
      ((f' (y - x ⬝ᵥ θ) / f (y - x ⬝ᵥ θ)) • hansenLin x) θ ∧
      ∀ i, ((f' (y - x ⬝ᵥ θ) / f (y - x ⬝ᵥ θ)) • hansenLin x) (Pi.single i 1) =
        x i * (f' (y - x ⬝ᵥ θ) / f (y - x ⬝ᵥ θ)) := by
  refine ⟨?_, fun i => ?_⟩
  · have hl : ∀ u, HasDerivAt (fun u => -Real.log (f u)) (-(f' u / f u)) u := fun u =>
      ((hf u).log (hpos u).ne').neg
    have h := (hl (y - x ⬝ᵥ θ)).comp_hasFDerivAt θ (hansen_hasFDerivAt_resid y x θ)
    rw [smul_neg, neg_smul, neg_neg] at h
    exact h
  · simp [hansenLin_apply, dotProduct_single]
    ring

/-- Hansen, Exercise 22.1 (c), p. 771: if the error `e` is independent of `X`, the score
variance factorises, `E[XᵢXⱼ (f'(e)/f(e))²] = E[XᵢXⱼ] I_f` with `I_f = E[(f'(e)/f(e))²]`
(so `Ω = E[XX'] I_f`; with the information equality `Q = Ω`, `V = (E[XX'] I_f)⁻¹`). -/
theorem exercise_22_1_omega {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {X : Ω → Fin p → ℝ} {e : Ω → ℝ} (hind : IndepFun X e P) (hX : Measurable X)
    (he : Measurable e) {h : ℝ → ℝ} (hh : Measurable h) (i j : Fin p) :
    ∫ ω, X ω i * X ω j * h (e ω) ^ 2 ∂P = (∫ ω, X ω i * X ω j ∂P) * ∫ ω, h (e ω) ^ 2 ∂P := by
  have hm : Measurable fun x : Fin p → ℝ => x i * x j := by fun_prop
  have hc := hind.comp (φ := fun x : Fin p → ℝ => x i * x j) (ψ := fun u => h u ^ 2)
    hm (hh.pow_const 2)
  exact hc.integral_fun_mul_eq_mul_integral (hm.comp hX).aestronglyMeasurable
    ((hh.pow_const 2).comp he).aestronglyMeasurable

/-- Hayashi, Analytical Exercise 3 (e)–(f), p. 504 (the inequality `W ≥ LR ≥ LM` for the linear
regression model): for `0 < SSR_U ≤ SSR_R`, with `W = n(SSR_R − SSR_U)/SSR_U`,
`LR = n log(SSR_R/SSR_U)` and `LM = n(SSR_R − SSR_U)/SSR_R` (the forms of part (e)),
`W ≥ LR ≥ LM`, from `x − 1 ≥ log x ≥ 1 − 1/x`. -/
theorem exercise_7_3_f {n SU SR : ℝ} (hn : 0 ≤ n) (hU : 0 < SU) (hUR : SU ≤ SR) :
    n * ((SR - SU) / SU) ≥ n * Real.log (SR / SU) ∧
      n * Real.log (SR / SU) ≥ n * ((SR - SU) / SR) := by
  have hR : 0 < SR := hU.trans_le hUR
  have hx : 0 < SR / SU := div_pos hR hU
  refine ⟨mul_le_mul_of_nonneg_left ?_ hn, mul_le_mul_of_nonneg_left ?_ hn⟩
  · have h := Real.log_le_sub_one_of_pos hx
    have e : SR / SU - 1 = (SR - SU) / SU := by field_simp
    linarith
  · have h := Real.one_sub_inv_le_log_of_pos hx
    have e : 1 - (SR / SU)⁻¹ = (SR - SU) / SR := by field_simp
    linarith

/-- Hayashi, Analytical Exercise 3 (b), p. 503: at the ML estimate `σ̂² = SSR/n` the average
normal log likelihood is `−½ log(2π) − ½ − ½ log(SSR/n)`. -/
theorem exercise_7_3_b {n SSR : ℝ} (hn : 0 < n) (hS : 0 < SSR) :
    -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log (SSR / n) -
        (1 / n) * (SSR / (2 * (SSR / n))) =
      -(1 / 2) * Real.log (2 * Real.pi) - 1 / 2 - (1 / 2) * Real.log (SSR / n) := by
  field_simp
  ring

/-- Hayashi, Analytical Exercise 3 (e), p. 504, the LR form: with `σ̂² = SSR_U/n`,
`σ̃² = SSR_R/n` (part (b)), `LR = 2n(Qₙ(θ̂) − Qₙ(θ̃)) = n(log(SSR_R/n) − log(SSR_U/n))
= n log(SSR_R/SSR_U)`. -/
theorem exercise_7_3_e_LR {n SU SR : ℝ} (hn : 0 < n) (hU : 0 < SU) (hR : 0 < SR) :
    2 * n * ((-(1 / 2) * Real.log (2 * Real.pi) - 1 / 2 - (1 / 2) * Real.log (SU / n)) -
        (-(1 / 2) * Real.log (2 * Real.pi) - 1 / 2 - (1 / 2) * Real.log (SR / n))) =
      n * Real.log (SR / SU) := by
  rw [Real.log_div hR.ne' hn.ne', Real.log_div hU.ne' hn.ne', Real.log_div hR.ne' hU.ne']
  ring

end Econometrics.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Non-vacuity of the asymptotic normality and trinity results

The hypotheses of the pass-2 theorems are discharged for one concrete model, i.i.d. fair coin
tosses `y_t ∈ {0, 1}` (pass 1's `mlbLaw`, realised on the product space by F4's
`randomSample_coord`), with true mean `θ₀ = 1/2` (`mlbθ₀`) and `Θ = [0, 1]`:

* the M-estimator / quasi-ML model `m(w; θ) = −2(y − θ)²` (the Gaussian log likelihood of
  `N(θ, 1/4)` up to a constant). Its score is `s = 4(y − θ)`, its Hessian `H = −4`, and
  `E s(w; θ₀) = 0`, `E[s²] = 4 = −E H`: the information matrix equality (condition (D)) holds.
  It gives `prop_7_8_instance`, `prop_7_9_instance`, `theorem_22_4_instance` (with
  `ρ = 2(y − θ)²`), and, with the restriction `a(θ) = θ − 1/2` (`r = 1`) and the constrained
  estimator `θ̃ = θ₀`, `prop_7_11_a_instance` and `prop_7_11_instance`;
* pass 1's GMM-for-the-mean model `g(w; θ) = y − θ` (`gmmCoin`) with `Ŵ = W = 1`, giving
  `prop_7_10_instance`.

In each instance a measurable estimator is supplied (Lemma 7.1 via `prop_7_3` / `prop_7_7_exists`),
consistency is proved (Propositions 7.3 and 7.7), the central limit theorem comes from
`eq_7_3_12`, and the conclusion of the theorem is stated for the model.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Miao.StructuralEstimation Econometrics.Asymptotics Econometrics.ErgodicStationary
open Econometrics.SamplingDistributions
open scoped ENNReal

/-! ### The model -/

/-- The sample space of i.i.d. fair coin tosses. -/
noncomputable def instP : Measure (ℕ → Bool × Unit) := Measure.infinitePi fun _ : ℕ => mlbLaw

/-- The `t`-th toss. -/
def instW : ℕ → (ℕ → Bool × Unit) → Bool × Unit := fun t ω => ω t

/-- The outcome `y ∈ {0, 1}` of a toss. -/
def instY (w : Bool × Unit) : ℝ := if w.1 then 1 else 0

/-- The quasi-log-likelihood `m(w; θ) = −2(y − θ)²`. -/
noncomputable def instM (w : Bool × Unit) (θ : Fin 1 → ℝ) : ℝ := -2 * (instY w - θ 0) ^ 2

/-- Its derivative: the score `s(w; θ) = 4(y − θ)`. -/
noncomputable def instDm (w : Bool × Unit) (θ : Fin 1 → ℝ) : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (4 * (instY w - θ 0)) • ContinuousLinearMap.proj 0

/-- The Hessian rows: `H(w; θ) = −4`. -/
noncomputable def instD2 (_w : Bool × Unit) (_θ : Fin 1 → ℝ) (_i : Fin 1) :
    (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (-4 : ℝ) • ContinuousLinearMap.proj 0

/-- The parameter space `Θ = [0, 1]`. -/
def instΘ : Set (Fin 1 → ℝ) := Set.univ.pi fun _ => Set.Icc 0 1

/-- The restriction `a(θ) = θ − 1/2`. -/
noncomputable def instA (θ : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ => θ 0 - 1 / 2

/-- Its Jacobian. -/
noncomputable def instDa (_θ : Fin 1 → ℝ) (_i : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0

/-- The variance `Σ = E[s(w; θ₀)²] = 4`. -/
def instS : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ => 4

theorem inst_isProbabilityMeasure : IsProbabilityMeasure instP := by
  have := mlb_isProbabilityMeasure
  unfold instP
  infer_instance

theorem inst_randomSample : RandomSample instP instW := by
  have := mlb_isProbabilityMeasure
  exact (randomSample_coord mlbLaw).1

/-- Expectations of functions of one toss. -/
theorem inst_integral (h : Bool × Unit → ℝ) :
    ∫ ω, h (instW 0 ω) ∂instP = (h (true, ()) + h (false, ())) / 2 := by
  have := mlb_isProbabilityMeasure
  have hsf := (randomSample_coord mlbLaw).2
  have e := integral_map (μ := instP) (inst_randomSample.measurable 0).aemeasurable
    (measurable_of_countable h).aestronglyMeasurable
  rw [← e]
  have hm : instP.map (instW 0) = mlbLaw := (hsf 0).map_eq
  rw [hm, mlb_integral]

theorem inst_θ₀_mem : mlbθ₀ ∈ instΘ := fun i _ => by
  simp only [mlbθ₀, Set.mem_Icc]
  constructor <;> norm_num

theorem inst_mem {θ : Fin 1 → ℝ} (hθ : θ ∈ instΘ) : 0 ≤ θ 0 ∧ θ 0 ≤ 1 :=
  hθ 0 (Set.mem_univ _)

theorem inst_ball_sub : ball mlbθ₀ (1 / 2) ⊆ instΘ := by
  intro θ hθ i _
  rw [Subsingleton.elim i 0]
  have h := (dist_le_pi_dist θ mlbθ₀ 0).trans_lt (mem_ball.1 hθ)
  rw [Real.dist_eq, abs_lt] at h
  simp only [mlbθ₀] at h
  constructor <;> linarith

theorem inst_y (w : Bool × Unit) : 0 ≤ instY w ∧ instY w ≤ 1 := by
  unfold instY
  split_ifs <;> norm_num

theorem inst_hasStrictFDerivAt_m (w : Bool × Unit) (θ : Fin 1 → ℝ) :
    HasStrictFDerivAt (instM w) (instDm w θ) θ := by
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasStrictFDerivAt
    (x := θ)
  have h := ((h0.const_sub (instY w)).pow 2).const_mul (-2 : ℝ)
  convert h using 1
  · funext v
    simp [instM]
  · ext v
    simp [instDm]
    ring

theorem inst_hasFDerivAt_s (w : Bool × Unit) (θ : Fin 1 → ℝ) (i : Fin 1) :
    HasFDerivAt (fun θ' => instDm w θ' (Pi.single i 1)) (instD2 w θ i) θ := by
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
    (x := θ)
  have h := (h0.const_sub (instY w)).const_mul (4 : ℝ)
  convert h using 1
  · funext θ'
    simp [instDm]
  · ext v
    simp [instD2]

theorem inst_jac (w : Bool × Unit) (θ : Fin 1 → ℝ) (i j : Fin 1) :
    gm_jacobian (instD2 w θ) i j = -4 := by
  rw [Subsingleton.elim j 0]
  simp [gm_jacobian, instD2]

theorem inst_score (w : Bool × Unit) (θ : Fin 1 → ℝ) (i : Fin 1) :
    instDm w θ (Pi.single i 1) = 4 * (instY w - θ 0) := by
  rw [Subsingleton.elim i 0]
  simp [instDm]

theorem inst_popJac (θ : Fin 1 → ℝ) : gm_popJac instP instW instD2 θ = -instS := by
  have := inst_isProbabilityMeasure
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [gm_popJac, inst_jac, instS]

theorem inst_covMat :
    gm_covMat instP instW (fun x i => instDm x mlbθ₀ (Pi.single i 1)) = instS := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp only [gm_covMat, Matrix.of_apply, inst_score]
  rw [inst_integral (fun w => 4 * (instY w - mlbθ₀ 0) * (4 * (instY w - mlbθ₀ 0)))]
  simp [instY, mlbθ₀, instS]
  norm_num

theorem inst_S_posDef : instS.PosDef :=
  Matrix.posDef_diagonal_iff.2 fun _ => by norm_num

theorem inst_mean (i : Fin 1) : ∫ ω, instDm (instW 0 ω) mlbθ₀ (Pi.single i 1) ∂instP = 0 := by
  simp only [inst_score]
  rw [inst_integral (fun w => 4 * (instY w - mlbθ₀ 0))]
  simp [instY, mlbθ₀]
  norm_num

theorem inst_L2 (i : Fin 1) :
    MemLp (fun ω => instDm (instW 0 ω) mlbθ₀ (Pi.single i 1)) 2 instP := by
  have := inst_isProbabilityMeasure
  refine MemLp.of_bound ((measurable_of_countable (fun w => instDm w mlbθ₀ (Pi.single i 1))).comp
    (inst_randomSample.measurable 0)).aestronglyMeasurable 4 (ae_of_all _ fun ω => ?_)
  rw [inst_score, Real.norm_eq_abs, abs_le]
  obtain ⟨h0, h1⟩ := inst_y (instW 0 ω)
  simp only [mlbθ₀]
  constructor <;> linarith

theorem inst_θ_eq {θ : Fin 1 → ℝ} (h : θ 0 = 1 / 2) : θ = mlbθ₀ :=
  funext fun i => by rw [Subsingleton.elim i 0, h]; rfl

/-- `E m(w; θ) = −(1 − t)² − t²` with `t = θ`. -/
theorem inst_popM (θ : Fin 1 → ℝ) :
    ∫ ω, instM (instW 0 ω) θ ∂instP = -((1 - θ 0) ^ 2 + θ 0 ^ 2) := by
  rw [inst_integral (fun w => instM w θ)]
  simp [instM, instY]
  ring

theorem inst_bound {w : Bool × Unit} {θ : Fin 1 → ℝ} (hθ : θ ∈ instΘ) : |instM w θ| ≤ 2 := by
  obtain ⟨h0, h1⟩ := inst_mem hθ
  obtain ⟨y0, y1⟩ := inst_y w
  have hb : (instY w - θ 0) ^ 2 ≤ 1 := by nlinarith
  unfold instM
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (instY w - θ 0)]

/-- The M-estimator of the coin model exists measurably and every M-estimator is consistent
(Proposition 7.3). -/
theorem inst_mest :
    (∃ θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ), (∀ n, Measurable (θh n)) ∧
        IsExtremumEstimator (mObjective instM instW) instΘ θh) ∧
      ∀ θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ),
        IsExtremumEstimator (mObjective instM instW) instΘ θh →
        TendstoInMeasure instP θh atTop (fun _ => mlbθ₀) := by
  have := inst_isProbabilityMeasure
  obtain ⟨hst, herg⟩ := erg_randomSample inst_randomSample
  refine prop_7_3 inst_randomSample.measurable hst herg (isCompact_univ_pi fun _ => isCompact_Icc)
    (fun w => by unfold instM; fun_prop) (fun θ _ => measurable_of_countable _) inst_θ₀_mem
    (fun θ _ hne => ?_) (d := fun _ => 2) (integrable_const _) (fun w θ hθ => inst_bound hθ)
  rw [inst_popM, inst_popM]
  have h : θ 0 - 1 / 2 ≠ 0 := fun h => hne (inst_θ_eq (by linarith))
  have := sq_pos_of_ne_zero h
  simp only [mlbθ₀]
  nlinarith

theorem inst_jac_continuous (x : Bool × Unit) (i j : Fin 1) (s : Set (Fin 1 → ℝ)) :
    ContinuousOn (fun θ => gm_jacobian (instD2 x θ) i j) s := by
  simp only [inst_jac]
  exact continuousOn_const

theorem inst_det : (gm_popJac instP instW instD2 mlbθ₀).det ≠ 0 := by
  rw [inst_popJac, Matrix.det_neg, instS, Matrix.det_diagonal]
  norm_num

theorem inst_clt [IsProbabilityMeasure instP] :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
    (Real.sqrt n • gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1)) n ω mlbθ₀))
    atTop id (fun _ => instP) (multivariateGaussian 0 instS) := by
  have h := eq_7_3_12 inst_randomSample (s := fun x θ i => instDm x θ (Pi.single i 1))
    (measurable_of_countable _) inst_L2 inst_mean
  rwa [inst_covMat] at h

/-- Non-vacuity of **Proposition 7.8** (`prop_7_8`): in the coin model a measurable M-estimator
exists and all hypotheses hold, so its Taylor expansion and limit law follow. -/
theorem prop_7_8_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator (mObjective instM instW) instΘ θh ∧
    TendstoInMeasure instP (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀)) +
      mulVecE (gm_popJac instP instW instD2 mlbθ₀)⁻¹ (WithLp.toLp 2 (Real.sqrt n •
        gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1)) n ω mlbθ₀))) atTop 0 ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀)))
      atTop (fun ω => -mulVecE (gm_popJac instP instW instD2 mlbθ₀)⁻¹ (id ω)) (fun _ => instP)
      (multivariateGaussian 0 instS) ∧
    HasLaw (fun ω => -mulVecE (gm_popJac instP instW instD2 mlbθ₀)⁻¹ (id ω))
      (multivariateGaussian 0 ((gm_popJac instP instW instD2 mlbθ₀)⁻¹ * instS *
        ((gm_popJac instP instW instD2 mlbθ₀)⁻¹).transpose)) (multivariateGaussian 0 instS) := by
  have := inst_isProbabilityMeasure
  obtain ⟨⟨θh, hm, hθh⟩, hcons⟩ := inst_mest
  obtain ⟨hst, herg⟩ := erg_randomSample inst_randomSample
  exact ⟨this, θh, hm, hθh, prop_7_8 (P' := multivariateGaussian 0 instS)
    inst_randomSample.measurable
    hst herg hθh hm (hcons θh hθh) inst_ball_sub
    (fun x θ _ => (inst_hasStrictFDerivAt_m x θ).hasFDerivAt)
    (fun x θ _ i => inst_hasFDerivAt_s x θ i) (ρ := 1 / 4) (by norm_num) (by norm_num)
    (fun x i j => inst_jac_continuous x i j _)
    (fun θ _ i j => by simp only [inst_jac]; exact measurable_const)
    inst_S_posDef.posSemidef HasLaw.id inst_clt (d := fun _ => 4) (integrable_const _)
    (fun x θ _ i j => by rw [inst_jac]; norm_num) inst_det⟩

/-- Non-vacuity of **Proposition 7.9** (`prop_7_9`): the coin model with `m = −2(y − θ)²` has
`E s(w; θ₀) = 0` and `−E H = E[ss'] = 4` (the information matrix equality), and all other
hypotheses hold. -/
theorem prop_7_9_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator (mObjective instM instW) instΘ θh ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀))) atTop
      id (fun _ => instP) (multivariateGaussian 0 (-(gm_popJac instP instW instD2 mlbθ₀)⁻¹)) ∧
    -(gm_popJac instP instW instD2 mlbθ₀)⁻¹ =
      (gm_covMat instP instW fun x i => instDm x mlbθ₀ (Pi.single i 1))⁻¹ := by
  have := inst_isProbabilityMeasure
  obtain ⟨⟨θh, hm, hθh⟩, hcons⟩ := inst_mest
  obtain ⟨h1, h2⟩ := prop_7_9 inst_randomSample hθh hm (hcons θh hθh) inst_ball_sub
    (fun x θ _ => (inst_hasStrictFDerivAt_m x θ).hasFDerivAt)
    (fun x θ _ i => inst_hasFDerivAt_s x θ i) (ρ := 1 / 4) (by norm_num) (by norm_num)
    (fun x i j => inst_jac_continuous x i j _)
    (fun θ _ i j => by simp only [inst_jac]; exact measurable_const)
    (measurable_of_countable _) inst_L2 inst_mean
    (by rw [inst_popJac, inst_covMat, neg_neg]) (d := fun _ => 4) (integrable_const _)
    (fun x θ _ i j => by rw [inst_jac]; norm_num) inst_det
  exact ⟨this, θh, hm, hθh, h1, h2⟩

/-! ### Hansen's Theorem 22.4: `ρ = 2(y − θ)²` -/

theorem inst_jac_neg (x : Bool × Unit) (θ : Fin 1 → ℝ) (i j : Fin 1) :
    gm_jacobian (fun i => -instD2 x θ i) i j = 4 := by
  rw [Subsingleton.elim j 0]
  simp [gm_jacobian, instD2]

theorem inst_popJac_neg :
    gm_popJac instP instW (fun x θ i => -instD2 x θ i) mlbθ₀ = instS := by
  have := inst_isProbabilityMeasure
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [gm_popJac, inst_jac_neg, instS]

theorem inst_norm_Dm (w : Bool × Unit) {θ : Fin 1 → ℝ} (hθ : θ ∈ instΘ) :
    ‖-instDm w θ‖ ≤ 4 := by
  obtain ⟨h0, h1⟩ := inst_mem hθ
  obtain ⟨y0, y1⟩ := inst_y w
  rw [norm_neg, instDm, norm_smul]
  have hp : ‖(ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa using norm_le_pi_norm x 0
  have ha : ‖4 * (instY w - θ 0)‖ ≤ 4 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  calc ‖4 * (instY w - θ 0)‖ * ‖(ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)‖
      ≤ 4 * 1 := mul_le_mul ha hp (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

/-- Non-vacuity of **Hansen's Theorem 22.4** (`theorem_22_4`): i.i.d. fair coin tosses with
`ρ(Y, θ) = 2(Y − θ)²` on `Θ = [0, 1]` (`Q = Ω = 4`) satisfy all its hypotheses. -/
theorem theorem_22_4_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧
    IsMEstimatorMin (mObjective (fun w θ => -instM w θ) instW) instΘ θh ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀))) atTop
      id (fun _ => instP) (multivariateGaussian 0
        ((gm_popJac instP instW (fun x θ i => -instD2 x θ i) mlbθ₀)⁻¹ *
          (gm_covMat instP instW fun x i => (-instDm x mlbθ₀) (Pi.single i 1)) *
          (gm_popJac instP instW (fun x θ i => -instD2 x θ i) mlbθ₀)⁻¹)) := by
  have := inst_isProbabilityMeasure
  obtain ⟨⟨θh, hm, hθh⟩, hcons⟩ := inst_mest
  have hmin : IsMEstimatorMin (mObjective (fun w θ => -instM w θ) instW) instΘ θh := by
    rw [isMEstimatorMin_iff]
    have e : (fun n ω θ => -mObjective (fun w θ => -instM w θ) instW n ω θ) =
        mObjective instM instW := by
      funext n ω θ
      rw [mObjective_neg, neg_neg]
    rw [e]
    exact hθh
  have hball : ball mlbθ₀ (1 / 2) ⊆ instΘ := inst_ball_sub
  have hDm : (fun ω => -instDm (instW 0 ω) mlbθ₀) =
      fun ω => (-(4 * (instY (instW 0 ω) - mlbθ₀ 0))) • ContinuousLinearMap.proj 0 := by
    funext ω
    simp only [instDm]
    exact (neg_smul _ _).symm
  refine ⟨this, θh, hm, hmin, theorem_22_4 (ρf := fun w θ => -instM w θ)
    (Dρ := fun w θ => -instDm w θ) (D2ρ := fun w θ i => -instD2 w θ i)
    inst_randomSample hmin hm (hcons θh hθh)
    (fun θ hθ => ?_) (by norm_num : (0 : ℝ) < 1 / 2) hball
    (fun x θ _ => (inst_hasStrictFDerivAt_m x θ).hasFDerivAt.neg)
    (fun x θ _ i => (inst_hasFDerivAt_s x θ i).neg) (fun θ hθ => ?_) ?_
    (b := fun _ => 4) (integrable_const _) (fun ω θ hθ => inst_norm_Dm _ (hball hθ))
    (ρ₀ := 1 / 4) (by norm_num) (by norm_num)
    (fun x i j => by simp only [inst_jac_neg]; exact continuousOn_const)
    (fun θ _ i j => by simp only [inst_jac_neg]; exact measurable_const)
    (d := fun _ => 4) (integrable_const _) (fun x θ _ i j => by rw [inst_jac_neg]; norm_num)
    (measurable_of_countable _) (fun i => (inst_L2 i).neg) ?_⟩
  · rw [integral_neg, integral_neg, neg_le_neg_iff, inst_popM, inst_popM]
    obtain ⟨h0, h1⟩ := inst_mem hθ
    simp only [mlbθ₀]
    nlinarith [sq_nonneg (θ 0 - 1 / 2)]
  · refine Integrable.of_bound (C := 2) ((measurable_of_countable
      (fun w => -instM w θ)).comp (inst_randomSample.measurable 0)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_neg]
    exact inst_bound (hball hθ)
  · rw [hDm]
    exact (((measurable_of_countable fun w => -(4 * (instY w - mlbθ₀ 0))).comp
      (inst_randomSample.measurable 0)).aestronglyMeasurable).smul_const _
  · rw [inst_popJac_neg]
    exact inst_S_posDef

/-! ### Proposition 7.10: GMM for the mean -/

/-- The moment derivative `∂g/∂θ = −1`. -/
noncomputable def instDg (_w : Bool × Unit) (_θ : Fin 1 → ℝ) (_i : Fin 1) :
    (Fin 1 → ℝ) →L[ℝ] ℝ :=
  -ContinuousLinearMap.proj 0

theorem inst_jac_g (x : Bool × Unit) (θ : Fin 1 → ℝ) (i j : Fin 1) :
    gm_jacobian (instDg x θ) i j = -1 := by
  rw [Subsingleton.elim j 0]
  simp [gm_jacobian, instDg]

theorem inst_gmm_pop (θ : Fin 1 → ℝ) :
    gm_popMoment instP instW gmmCoin θ = fun _ => 1 / 2 - θ 0 := by
  funext i
  simp only [gm_popMoment]
  rw [inst_integral (fun w => gmmCoin w θ i)]
  simp only [gmmCoin, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Every GMM estimator of the coin mean on `[0, 1]` is consistent (Proposition 7.7, as in
pass 1's `gmm_instance`). -/
theorem inst_gmm_cons {θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)}
    (hθh : IsExtremumEstimator (gmmObjective instW gmmCoin fun _ _ => 1) instΘ θh) :
    TendstoInMeasure instP θh atTop (fun _ => mlbθ₀) := by
  have := inst_isProbabilityMeasure
  obtain ⟨hst, herg⟩ := erg_randomSample inst_randomSample
  refine prop_7_7 (Wh := fun _ _ => 1) (W := 1) inst_randomSample.measurable hst herg
    Matrix.PosDef.one (an_plimMat_const 1) inst_θ₀_mem ?_
    (isCompact_univ_pi fun _ => isCompact_Icc) (fun w => ?_)
    (fun θ _ => measurable_of_countable _) (fun θ hθ hne h0 => ?_) ?_ hθh
  · rw [inst_gmm_pop]
    funext i
    simp [mlbθ₀]
  · refine continuousOn_pi.2 fun i => ?_
    exact (continuous_const.sub (continuous_apply 0)).continuousOn
  · rw [inst_gmm_pop] at h0
    have h1 : 1 / 2 - θ 0 = 0 := congrFun h0 0
    exact hne (inst_θ_eq (by linarith))
  · refine ⟨fun _ => 2, measurable_const, integrable_const _, fun w θ hθ => ?_⟩
    obtain ⟨h0, h1⟩ := inst_mem hθ
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    unfold gmmCoin
    split_ifs <;> constructor <;> linarith

theorem inst_gmm_L2 (i : Fin 1) : MemLp (fun ω => gmmCoin (instW 0 ω) mlbθ₀ i) 2 instP := by
  have := inst_isProbabilityMeasure
  refine MemLp.of_bound ((measurable_of_countable (fun w => gmmCoin w mlbθ₀ i)).comp
    (inst_randomSample.measurable 0)).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]
  unfold gmmCoin mlbθ₀
  split_ifs <;> constructor <;> norm_num

theorem inst_gmm_popJac : gm_popJac instP instW instDg mlbθ₀ = -1 := by
  have := inst_isProbabilityMeasure
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [gm_popJac, inst_jac_g]

/-- Non-vacuity of **Proposition 7.10** (`prop_7_10`): GMM for the mean of i.i.d. fair coin
tosses (`g(w; θ) = y − θ`, `Ŵ = W = 1`, `Θ = [0, 1]`, `G = −1`) satisfies all its hypotheses. -/
theorem prop_7_10_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator (gmmObjective instW gmmCoin fun _ _ => 1)
      instΘ θh ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀))) atTop
      (fun ω => -mulVecE (gm_M (gm_popJac instP instW instDg mlbθ₀) 1) (id ω)) (fun _ => instP)
      (multivariateGaussian 0 (gm_covMat instP instW fun x => gmmCoin x mlbθ₀)) ∧
    HasLaw (fun ω => -mulVecE (gm_M (gm_popJac instP instW instDg mlbθ₀) 1) (id ω))
      (multivariateGaussian 0 (((gm_popJac instP instW instDg mlbθ₀).transpose * 1 *
        gm_popJac instP instW instDg mlbθ₀)⁻¹ *
        ((gm_popJac instP instW instDg mlbθ₀).transpose * 1 *
          (gm_covMat instP instW fun x => gmmCoin x mlbθ₀) * 1 *
          gm_popJac instP instW instDg mlbθ₀) *
        ((gm_popJac instP instW instDg mlbθ₀).transpose * 1 *
          gm_popJac instP instW instDg mlbθ₀)⁻¹))
      (multivariateGaussian 0 (gm_covMat instP instW fun x => gmmCoin x mlbθ₀)) := by
  have := inst_isProbabilityMeasure
  obtain ⟨hst, herg⟩ := erg_randomSample inst_randomSample
  obtain ⟨θh, hm, hθh⟩ := prop_7_7_exists (g := gmmCoin)
    (Wh := fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
    inst_randomSample.measurable (fun _ _ _ => measurable_const) ⟨mlbθ₀, inst_θ₀_mem⟩
    (isCompact_univ_pi fun _ => isCompact_Icc)
    (fun w => continuousOn_pi.2 fun i => (continuous_const.sub (continuous_apply 0)).continuousOn)
    (fun θ _ => measurable_of_countable _)
  have hclt := eq_7_3_12 inst_randomSample (s := gmmCoin) (measurable_of_countable _)
    inst_gmm_L2 (fun i => by
      rw [inst_integral (fun w => gmmCoin w mlbθ₀ i)]
      simp [gmmCoin, mlbθ₀]
      norm_num)
  have hS : (gm_covMat instP instW fun x => gmmCoin x mlbθ₀).PosSemidef :=
    gm_covMat_posSemidef (u := fun x => gmmCoin x mlbθ₀) inst_gmm_L2
  have hd : ∀ x, ∀ θ ∈ ball mlbθ₀ (1 / 2), ∀ i,
      HasFDerivAt (fun θ' => gmmCoin x θ' i) (instDg x θ i) θ := by
    intro x θ _ i
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
      (x := θ)
    have h := h0.const_sub (if x.1 then (1 : ℝ) else 0)
    convert h using 1
    · funext θ'
      simp [gmmCoin]
    · simp [instDg]
  have hrank : Function.Injective (gm_popJac instP instW instDg mlbθ₀).mulVec := by
    rw [inst_gmm_popJac]
    intro a b h
    simpa [Matrix.neg_mulVec] using h
  obtain ⟨h2, h3⟩ := prop_7_10 (P' := multivariateGaussian 0
    (gm_covMat instP instW fun x => gmmCoin x mlbθ₀)) inst_randomSample.measurable hst herg
    (fun _ _ => Matrix.isSymm_one) Matrix.PosDef.one (an_plimMat_const 1) hθh hm
    (inst_gmm_cons hθh) inst_ball_sub hd (ρ := 1 / 4) (by norm_num) (by norm_num)
    (fun x i j => by simp only [inst_jac_g]; exact continuousOn_const)
    (fun θ _ i j => by simp only [inst_jac_g]; exact measurable_const) hS HasLaw.id hclt
    (d := fun _ => 1) (integrable_const _) (fun x θ _ i j => by rw [inst_jac_g]; norm_num) hrank
  exact ⟨this, θh, hm, hθh, h2, h3⟩

/-! ### The trinity: the restriction `θ = 1/2` -/

theorem inst_hasStrictFDerivAt_a (θ : Fin 1 → ℝ) (i : Fin 1) :
    HasStrictFDerivAt (fun θ' => instA θ' i) (instDa θ i) θ := by
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasStrictFDerivAt
    (x := θ)
  exact h0.sub_const (1 / 2)

theorem inst_jac_a (θ : Fin 1 → ℝ) (i j : Fin 1) : gm_jacobian (instDa θ) i j = 1 := by
  rw [Subsingleton.elim j 0]
  simp [gm_jacobian, instDa]

theorem inst_rank : Function.Injective (gm_jacobian (instDa mlbθ₀)).transpose.mulVec := by
  intro u v h
  funext i
  have := congrFun h i
  rw [Subsingleton.elim i 0] at this ⊢
  simpa [Matrix.mulVec, dotProduct, inst_jac_a] using this

theorem inst_θt : IsExtremumEstimator (mObjective instM instW) (instΘ ∩ {θ | instA θ = 0})
    (fun _ _ => mlbθ₀) := by
  have ha : instA mlbθ₀ = 0 := by
    funext i
    simp [instA, mlbθ₀]
  refine fun n ω => ⟨⟨inst_θ₀_mem, ha⟩, fun θ hθ => ?_⟩
  have h : θ 0 - 1 / 2 = 0 := congrFun hθ.2 0
  rw [Set.mem_ofPred_eq, inst_θ_eq (by linarith : θ 0 = 1 / 2)]

theorem inst_hu (i j : Fin 1) :
    UnifTendstoInProb instP (fun n ω θ => gm_sampleJac instW instD2 n ω θ i j)
      (fun θ => gm_popJac instP instW instD2 θ i j) (ball mlbθ₀ (1 / 4)) ∧
      ContinuousAt (fun θ => gm_popJac instP instW instD2 θ i j) mlbθ₀ := by
  have := inst_isProbabilityMeasure
  obtain ⟨hst, herg⟩ := erg_randomSample inst_randomSample
  exact an_hessian_unif inst_randomSample.measurable hst herg (ρ := 1 / 4) (by norm_num)
    (fun x i j => inst_jac_continuous x i j _)
    (fun θ _ i j => by simp only [inst_jac]; exact measurable_const) (d := fun _ => 4)
    (integrable_const _) (fun x θ _ i j => by rw [inst_jac]; norm_num) i j

theorem inst_ball_sub' : ball mlbθ₀ (1 / 4) ⊆ instΘ :=
  (ball_subset_ball (by norm_num)).trans inst_ball_sub

theorem inst_const_cons :
    TendstoInMeasure instP (fun (_ : ℕ) (_ : ℕ → Bool × Unit) => mlbθ₀) atTop
      (fun _ => mlbθ₀) := by
  have := inst_isProbabilityMeasure
  exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (ae_of_all _ fun _ => tendsto_const_nhds)

/-- Non-vacuity of **Proposition 7.11 (a)** (`prop_7_11_a`): the coin model with
`m = −2(y − θ)²` (so `Ψ(θ₀) = −Σ = −4`, condition (D)), the restriction `a(θ) = θ − 1/2`
(`r = 1`, `A₀ = 1`) and the constrained estimator `θ̃ = θ₀` satisfies all its hypotheses. -/
theorem prop_7_11_a_instance : ∃ (_ : IsProbabilityMeasure instP)
    (γ : ℕ → (ℕ → Bool × Unit) → Fin 1 → ℝ),
    Tendsto (fun n => instP {ω | gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1))
      n ω mlbθ₀ + (gm_jacobian (instDa mlbθ₀)).transpose.mulVec (γ n ω) ≠ 0}) atTop (𝓝 0) ∧
    TendstoInMeasure instP (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (mlbθ₀ - mlbθ₀)) -
      mulVecE (instS⁻¹ - instS⁻¹ * (gm_jacobian (instDa mlbθ₀)).transpose *
        (gm_jacobian (instDa mlbθ₀) * instS⁻¹ * (gm_jacobian (instDa mlbθ₀)).transpose)⁻¹ *
        gm_jacobian (instDa mlbθ₀) * instS⁻¹)
        (WithLp.toLp 2 (Real.sqrt n •
          gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1)) n ω mlbθ₀))) atTop 0 ∧
    TendstoInMeasure instP (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • γ n ω) +
      mulVecE ((gm_jacobian (instDa mlbθ₀) * instS⁻¹ * (gm_jacobian (instDa mlbθ₀)).transpose)⁻¹ *
        gm_jacobian (instDa mlbθ₀) * instS⁻¹)
        (WithLp.toLp 2 (Real.sqrt n •
          gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1)) n ω mlbθ₀))) atTop 0 := by
  have := inst_isProbabilityMeasure
  obtain ⟨γ, h1, h2, h3⟩ := prop_7_11_a (P' := multivariateGaussian 0 instS) (a := instA)
    (Da := instDa) inst_θt inst_const_cons (by norm_num : (0 : ℝ) < 1 / 4) inst_ball_sub'
    (fun x θ _ => inst_hasStrictFDerivAt_m x θ) (fun x θ _ i => inst_hasFDerivAt_s x θ i)
    inst_S_posDef inst_clt (fun i j => (inst_hu i j).1) (fun i j => (inst_hu i j).2)
    (inst_popJac mlbθ₀) (by funext i; simp [instA, mlbθ₀])
    (fun θ _ i => inst_hasStrictFDerivAt_a θ i)
    (fun i j => by simp only [inst_jac_a]; exact continuousAt_const) inst_rank
  exact ⟨this, γ, h1, h2, h3⟩

/-- Non-vacuity of **Proposition 7.11 (b), (c)** (`prop_7_11`): in the coin model with
`m = −2(y − θ)²`, `a(θ) = θ − 1/2`, the measurable M-estimator `θ̂`, `θ̃ = θ₀` and
`Σ̂ = Σ̃ = Σ = 4`, all hypotheses hold, so the Wald, LM and LR statistics are each
`q*(dₙ) + o_p` with `q*(Z) ~ χ²(1)`. -/
theorem prop_7_11_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator (mObjective instM instW) instΘ θh ∧
    let d : ℕ → (ℕ → Bool × Unit) → EuclideanSpace ℝ (Fin 1) := fun n ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1)) n ω mlbθ₀)
    let W : ℕ → (ℕ → Bool × Unit) → ℝ := fun n ω => (n : ℝ) * (instA (θh n ω) ⬝ᵥ
      ((gm_jacobian (instDa (θh n ω)) * instS⁻¹ *
        (gm_jacobian (instDa (θh n ω))).transpose)⁻¹.mulVec (instA (θh n ω))))
    let LM : ℕ → (ℕ → Bool × Unit) → ℝ := fun n ω => (n : ℝ) *
      (gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1)) n ω mlbθ₀ ⬝ᵥ
        instS⁻¹.mulVec (gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1)) n ω
          mlbθ₀))
    let LR : ℕ → (ℕ → Bool × Unit) → ℝ := fun n ω => 2 * (n : ℝ) *
      (mObjective instM instW n ω (θh n ω) - mObjective instM instW n ω mlbθ₀)
    TendstoInMeasure instP (fun n ω => W n ω - trinQ (gm_jacobian (instDa mlbθ₀)) instS (d n ω))
      atTop 0 ∧
    TendstoInMeasure instP (fun n ω => LM n ω - trinQ (gm_jacobian (instDa mlbθ₀)) instS (d n ω))
      atTop 0 ∧
    TendstoInMeasure instP (fun n ω => LR n ω - trinQ (gm_jacobian (instDa mlbθ₀)) instS (d n ω))
      atTop 0 ∧
    HasLaw (fun ω => trinQ (gm_jacobian (instDa mlbθ₀)) instS (id ω)) (chiSq 1)
      (multivariateGaussian 0 instS) ∧
    ((∀ n, AEMeasurable (W n) instP) → TendstoInDistribution W atTop
      (fun ω => trinQ (gm_jacobian (instDa mlbθ₀)) instS (id ω)) (fun _ => instP)
      (multivariateGaussian 0 instS)) ∧
    ((∀ n, AEMeasurable (LM n) instP) → TendstoInDistribution LM atTop
      (fun ω => trinQ (gm_jacobian (instDa mlbθ₀)) instS (id ω)) (fun _ => instP)
      (multivariateGaussian 0 instS)) ∧
    ((∀ n, AEMeasurable (LR n) instP) → TendstoInDistribution LR atTop
      (fun ω => trinQ (gm_jacobian (instDa mlbθ₀)) instS (id ω)) (fun _ => instP)
      (multivariateGaussian 0 instS)) := by
  have := inst_isProbabilityMeasure
  obtain ⟨⟨θh, hm, hθh⟩, hcons⟩ := inst_mest
  refine ⟨this, θh, hm, hθh, ?_⟩
  exact prop_7_11 (P' := multivariateGaussian 0 instS) (a := instA) (Da := instDa)
    (by norm_num : 0 < 1) hθh hm inst_θt (hcons θh hθh) inst_const_cons
    (by norm_num : (0 : ℝ) < 1 / 4) inst_ball_sub'
    (fun x θ _ => inst_hasStrictFDerivAt_m x θ) (fun x θ _ i => inst_hasFDerivAt_s x θ i)
    inst_S_posDef HasLaw.id inst_clt (fun i j => (inst_hu i j).1) (fun i j => (inst_hu i j).2)
    (inst_popJac mlbθ₀) (by funext i; simp [instA, mlbθ₀])
    (fun θ _ i => inst_hasStrictFDerivAt_a θ i)
    (fun i j => by simp only [inst_jac_a]; exact continuousAt_const) inst_rank
    (an_plimMat_const instS) (an_plimMat_const instS)

end Econometrics.ExtremumEstimators

set_option linter.style.longLine false
#print axioms Econometrics.ExtremumEstimators.IsExtremumEstimator
#print axioms Econometrics.ExtremumEstimators.IsMEstimatorMin
#print axioms Econometrics.ExtremumEstimators.ext_isMinOn_iff_neg
#print axioms Econometrics.ExtremumEstimators.isMEstimatorMin_iff
#print axioms Econometrics.ExtremumEstimators.mObjective
#print axioms Econometrics.ExtremumEstimators.mObjective_eq_sampleMean
#print axioms Econometrics.ExtremumEstimators.mObjective_neg
#print axioms Econometrics.ExtremumEstimators.gmmObjective
#print axioms Econometrics.ExtremumEstimators.gmmObjective_isMaxOn_iff
#print axioms Econometrics.ExtremumEstimators.hansenJ
#print axioms Econometrics.ExtremumEstimators.hansenJ_isMinOn_iff
#print axioms Econometrics.ExtremumEstimators.eq_7_1_6
#print axioms Econometrics.ExtremumEstimators.eq_7_1_5
#print axioms Econometrics.ExtremumEstimators.condML_eq_jointML
#print axioms Econometrics.ExtremumEstimators.eq_7_1_17
#print axioms Econometrics.ExtremumEstimators.ml_invariant
#print axioms Econometrics.ExtremumEstimators.marg_measurableSet
#print axioms Econometrics.ExtremumEstimators.margGood
#print axioms Econometrics.ExtremumEstimators.marg_exists
#print axioms Econometrics.ExtremumEstimators.margNext
#print axioms Econometrics.ExtremumEstimators.margIdx
#print axioms Econometrics.ExtremumEstimators.marg_measurable_idx
#print axioms Econometrics.ExtremumEstimators.marg_invariant
#print axioms Econometrics.ExtremumEstimators.lemma_7_1
#print axioms Econometrics.ExtremumEstimators.lemma_7_1_min
#print axioms Econometrics.ExtremumEstimators.UnifTendstoInProb
#print axioms Econometrics.ExtremumEstimators.unif_of_subset_measurable
#print axioms Econometrics.ExtremumEstimators.unif_iff_sup
#print axioms Econometrics.ExtremumEstimators.unif_vec_iff
#print axioms Econometrics.ExtremumEstimators.unif_continuousOn_limit
#print axioms Econometrics.ExtremumEstimators.IsWellSeparatedMax
#print axioms Econometrics.ExtremumEstimators.IsWellSeparatedMin
#print axioms Econometrics.ExtremumEstimators.wellSeparatedMin_iff
#print axioms Econometrics.ExtremumEstimators.wellSeparatedMax_of_compact
#print axioms Econometrics.ExtremumEstimators.wellSeparatedMin_of_compact
#print axioms Econometrics.ExtremumEstimators.theorem_22_1_step1
#print axioms Econometrics.ExtremumEstimators.theorem_22_1
#print axioms Econometrics.ExtremumEstimators.theorem_22_1_max
#print axioms Econometrics.ExtremumEstimators.cons_eventually
#print axioms Econometrics.ExtremumEstimators.prop_7_1
#print axioms Econometrics.ExtremumEstimators.prop_7_1_min
#print axioms Econometrics.ExtremumEstimators.cvx_unif_of_finite
#print axioms Econometrics.ExtremumEstimators.cvx_exists_good
#print axioms Econometrics.ExtremumEstimators.cvx_limit_concaveOn
#print axioms Econometrics.ExtremumEstimators.cvxVertex
#print axioms Econometrics.ExtremumEstimators.cvx_dist_vertex_le
#print axioms Econometrics.ExtremumEstimators.cvx_exists_vertex_le
#print axioms Econometrics.ExtremumEstimators.cvx_reflect_le
#print axioms Econometrics.ExtremumEstimators.convexity_lemma
#print axioms Econometrics.ExtremumEstimators.convexity_lemma_convex
#print axioms Econometrics.ExtremumEstimators.ccons_det
#print axioms Econometrics.ExtremumEstimators.ccons_core
#print axioms Econometrics.ExtremumEstimators.prop_7_2
#print axioms Econometrics.ExtremumEstimators.prop_7_2_min
#print axioms Econometrics.ExtremumEstimators.eq_7_2_6
#print axioms Econometrics.ExtremumEstimators.footnote_7_printed_false
#print axioms Econometrics.ExtremumEstimators.footnote_7
#print axioms Econometrics.ExtremumEstimators.ulln_ae
#print axioms Econometrics.ExtremumEstimators.lemma_7_2
#print axioms Econometrics.ExtremumEstimators.lemma_7_2_vec
#print axioms Econometrics.ExtremumEstimators.theorem_22_2
#print axioms Econometrics.ExtremumEstimators.mest_continuousOn
#print axioms Econometrics.ExtremumEstimators.mest_measurable
#print axioms Econometrics.ExtremumEstimators.mest_concaveOn
#print axioms Econometrics.ExtremumEstimators.mest_envelope_of_sup
#print axioms Econometrics.ExtremumEstimators.prop_7_3
#print axioms Econometrics.ExtremumEstimators.mest_pointwise
#print axioms Econometrics.ExtremumEstimators.prop_7_4
#print axioms Econometrics.ExtremumEstimators.prop_7_4_reparam
#print axioms Econometrics.ExtremumEstimators.mest_consistency_min
#print axioms Econometrics.ExtremumEstimators.theorem_22_3
#print axioms Econometrics.ExtremumEstimators.kl_integral_log_le
#print axioms Econometrics.ExtremumEstimators.IsCondDensity
#print axioms Econometrics.ExtremumEstimators.kl_lintegral_ratio
#print axioms Econometrics.ExtremumEstimators.exercise_7_1_a
#print axioms Econometrics.ExtremumEstimators.exercise_7_1_b
#print axioms Econometrics.ExtremumEstimators.exercise_7_1_c
#print axioms Econometrics.ExtremumEstimators.eq_7_2_12
#print axioms Econometrics.ExtremumEstimators.eq_7_2_13
#print axioms Econometrics.ExtremumEstimators.review_7_2_1
#print axioms Econometrics.ExtremumEstimators.kl_unconditional
#print axioms Econometrics.ExtremumEstimators.eq_7_2_8
#print axioms Econometrics.ExtremumEstimators.eq_7_2_9
#print axioms Econometrics.ExtremumEstimators.eq_7_2_10
#print axioms Econometrics.ExtremumEstimators.review_7_2_2
#print axioms Econometrics.ExtremumEstimators.prop_7_5
#print axioms Econometrics.ExtremumEstimators.prop_7_6
#print axioms Econometrics.ExtremumEstimators.review_7_2_5
#print axioms Econometrics.ExtremumEstimators.mlbDensity
#print axioms Econometrics.ExtremumEstimators.mlbLaw
#print axioms Econometrics.ExtremumEstimators.mlbθ₀
#print axioms Econometrics.ExtremumEstimators.mlb_isProbabilityMeasure
#print axioms Econometrics.ExtremumEstimators.mlb_density
#print axioms Econometrics.ExtremumEstimators.mlb_law
#print axioms Econometrics.ExtremumEstimators.mlb_ne
#print axioms Econometrics.ExtremumEstimators.mlb_prop_7_5
#print axioms Econometrics.ExtremumEstimators.mlb_prop_7_6
#print axioms Econometrics.ExtremumEstimators.gmm_unif
#print axioms Econometrics.ExtremumEstimators.gmm_core
#print axioms Econometrics.ExtremumEstimators.prop_7_7
#print axioms Econometrics.ExtremumEstimators.prop_7_7_exists
#print axioms Econometrics.ExtremumEstimators.review_7_2_8
#print axioms Econometrics.ExtremumEstimators.review_7_2_8_consistency
#print axioms Econometrics.ExtremumEstimators.prop_13_1_consistency
#print axioms Econometrics.ExtremumEstimators.miao_theorem_12_1_1
#print axioms Econometrics.ExtremumEstimators.mlb_integral
#print axioms Econometrics.ExtremumEstimators.gmmCoin
#print axioms Econometrics.ExtremumEstimators.gmm_instance
#print axioms Econometrics.ExtremumEstimators.eq_7_3_4
#print axioms Econometrics.ExtremumEstimators.footnote_10
#print axioms Econometrics.ExtremumEstimators.mvJac
#print axioms Econometrics.ExtremumEstimators.mv_dist_le
#print axioms Econometrics.ExtremumEstimators.eq_7_3_5
#print axioms Econometrics.ExtremumEstimators.footnote_11
#print axioms Econometrics.ExtremumEstimators.footnote_11_mat
#print axioms Econometrics.ExtremumEstimators.footnote_11_rows
#print axioms Econometrics.ExtremumEstimators.mv_consistent
#print axioms Econometrics.ExtremumEstimators.an_tendstoInMeasure_of_eq
#print axioms Econometrics.ExtremumEstimators.an_det_eq_zero
#print axioms Econometrics.ExtremumEstimators.an_mulVecE_mulVecE
#print axioms Econometrics.ExtremumEstimators.an_mulVecE_neg
#print axioms Econometrics.ExtremumEstimators.an_neg_mulVecE
#print axioms Econometrics.ExtremumEstimators.an_one_mulVecE
#print axioms Econometrics.ExtremumEstimators.an_taylor
#print axioms Econometrics.ExtremumEstimators.an_limit
#print axioms Econometrics.ExtremumEstimators.an_law
#print axioms Econometrics.ExtremumEstimators.an_plimMat_const
#print axioms Econometrics.ExtremumEstimators.an_sampleJac_eq
#print axioms Econometrics.ExtremumEstimators.prop_7_8_unif
#print axioms Econometrics.ExtremumEstimators.prop_7_8_symm
#print axioms Econometrics.ExtremumEstimators.an_unif_mono
#print axioms Econometrics.ExtremumEstimators.an_hessian_unif
#print axioms Econometrics.ExtremumEstimators.prop_7_8
#print axioms Econometrics.ExtremumEstimators.eq_7_3_11
#print axioms Econometrics.ExtremumEstimators.cml_inv_neg
#print axioms Econometrics.ExtremumEstimators.cml_covMat_transpose
#print axioms Econometrics.ExtremumEstimators.eq_7_3_12
#print axioms Econometrics.ExtremumEstimators.exercise_7_2_deriv
#print axioms Econometrics.ExtremumEstimators.cml_integrable_of_density
#print axioms Econometrics.ExtremumEstimators.exercise_7_2_a
#print axioms Econometrics.ExtremumEstimators.exercise_7_2_hessian
#print axioms Econometrics.ExtremumEstimators.exercise_7_2_b
#print axioms Econometrics.ExtremumEstimators.eq_7_3_13
#print axioms Econometrics.ExtremumEstimators.prop_7_9
#print axioms Econometrics.ExtremumEstimators.eq_7_3_14
#print axioms Econometrics.ExtremumEstimators.eq_7_3_15
#print axioms Econometrics.ExtremumEstimators.eq_22_3
#print axioms Econometrics.ExtremumEstimators.theorem_22_4
#print axioms Econometrics.ExtremumEstimators.eq_22_5
#print axioms Econometrics.ExtremumEstimators.eq_7_3_28
#print axioms Econometrics.ExtremumEstimators.prop_7_10_unif
#print axioms Econometrics.ExtremumEstimators.prop_7_10
#print axioms Econometrics.ExtremumEstimators.eq_7_3_34
#print axioms Econometrics.ExtremumEstimators.eq_7_3_36
#print axioms Econometrics.ExtremumEstimators.eq_7_3_49
#print axioms Econometrics.ExtremumEstimators.review_7_3_6
#print axioms Econometrics.ExtremumEstimators.review_7_3_4
#print axioms Econometrics.ExtremumEstimators.review_7_3_5
#print axioms Econometrics.ExtremumEstimators.prop_13_1
#print axioms Econometrics.ExtremumEstimators.trin_isop_mulVecE
#print axioms Econometrics.ExtremumEstimators.trin_mulVecE_add
#print axioms Econometrics.ExtremumEstimators.trin_mulVecE_sub
#print axioms Econometrics.ExtremumEstimators.trin_isop_near
#print axioms Econometrics.ExtremumEstimators.trin_mul_near
#print axioms Econometrics.ExtremumEstimators.trin_quad
#print axioms Econometrics.ExtremumEstimators.trin_inner_smul
#print axioms Econometrics.ExtremumEstimators.trin_chisq
#print axioms Econometrics.ExtremumEstimators.trinQ
#print axioms Econometrics.ExtremumEstimators.trin_V
#print axioms Econometrics.ExtremumEstimators.trin_qstar
#print axioms Econometrics.ExtremumEstimators.trin_limit
#print axioms Econometrics.ExtremumEstimators.trin_unif_self
#print axioms Econometrics.ExtremumEstimators.eq_7_4_7
#print axioms Econometrics.ExtremumEstimators.eq_7_4_9
#print axioms Econometrics.ExtremumEstimators.trin_jac_plim
#print axioms Econometrics.ExtremumEstimators.eq_7_4_11
#print axioms Econometrics.ExtremumEstimators.eq_7_4_4
#print axioms Econometrics.ExtremumEstimators.trin_det_mul_transpose
#print axioms Econometrics.ExtremumEstimators.eq_7_4_15
#print axioms Econometrics.ExtremumEstimators.trin_taylor2
#print axioms Econometrics.ExtremumEstimators.trin_plim_fromBlocks
#print axioms Econometrics.ExtremumEstimators.trin_bordered
#print axioms Econometrics.ExtremumEstimators.trin_border_eq
#print axioms Econometrics.ExtremumEstimators.trin_proj1
#print axioms Econometrics.ExtremumEstimators.trin_proj2
#print axioms Econometrics.ExtremumEstimators.prop_7_11_a
#print axioms Econometrics.ExtremumEstimators.trin_inner_mat
#print axioms Econometrics.ExtremumEstimators.trin_trinQ_eq
#print axioms Econometrics.ExtremumEstimators.trin_T_alg
#print axioms Econometrics.ExtremumEstimators.eq_7_4_25
#print axioms Econometrics.ExtremumEstimators.trin_consistent_between
#print axioms Econometrics.ExtremumEstimators.eq_7_4_30
#print axioms Econometrics.ExtremumEstimators.prop_7_11
#print axioms Econometrics.ExtremumEstimators.hansenLin
#print axioms Econometrics.ExtremumEstimators.hansenLin_apply
#print axioms Econometrics.ExtremumEstimators.hansen_hasFDerivAt_resid
#print axioms Econometrics.ExtremumEstimators.exercise_22_2_a
#print axioms Econometrics.ExtremumEstimators.exercise_22_2_b
#print axioms Econometrics.ExtremumEstimators.exercise_22_2_center
#print axioms Econometrics.ExtremumEstimators.exercise_22_3_counterexample
#print axioms Econometrics.ExtremumEstimators.exercise_22_3
#print axioms Econometrics.ExtremumEstimators.exercise_22_4
#print axioms Econometrics.ExtremumEstimators.exercise_22_4_periodic
#print axioms Econometrics.ExtremumEstimators.exercise_22_1
#print axioms Econometrics.ExtremumEstimators.exercise_22_1_omega
#print axioms Econometrics.ExtremumEstimators.exercise_7_3_f
#print axioms Econometrics.ExtremumEstimators.exercise_7_3_b
#print axioms Econometrics.ExtremumEstimators.exercise_7_3_e_LR
#print axioms Econometrics.ExtremumEstimators.instP
#print axioms Econometrics.ExtremumEstimators.instW
#print axioms Econometrics.ExtremumEstimators.instY
#print axioms Econometrics.ExtremumEstimators.instM
#print axioms Econometrics.ExtremumEstimators.instDm
#print axioms Econometrics.ExtremumEstimators.instD2
#print axioms Econometrics.ExtremumEstimators.instΘ
#print axioms Econometrics.ExtremumEstimators.instA
#print axioms Econometrics.ExtremumEstimators.instDa
#print axioms Econometrics.ExtremumEstimators.instS
#print axioms Econometrics.ExtremumEstimators.inst_isProbabilityMeasure
#print axioms Econometrics.ExtremumEstimators.inst_randomSample
#print axioms Econometrics.ExtremumEstimators.inst_integral
#print axioms Econometrics.ExtremumEstimators.inst_θ₀_mem
#print axioms Econometrics.ExtremumEstimators.inst_mem
#print axioms Econometrics.ExtremumEstimators.inst_ball_sub
#print axioms Econometrics.ExtremumEstimators.inst_y
#print axioms Econometrics.ExtremumEstimators.inst_hasStrictFDerivAt_m
#print axioms Econometrics.ExtremumEstimators.inst_hasFDerivAt_s
#print axioms Econometrics.ExtremumEstimators.inst_jac
#print axioms Econometrics.ExtremumEstimators.inst_score
#print axioms Econometrics.ExtremumEstimators.inst_popJac
#print axioms Econometrics.ExtremumEstimators.inst_covMat
#print axioms Econometrics.ExtremumEstimators.inst_S_posDef
#print axioms Econometrics.ExtremumEstimators.inst_mean
#print axioms Econometrics.ExtremumEstimators.inst_L2
#print axioms Econometrics.ExtremumEstimators.inst_θ_eq
#print axioms Econometrics.ExtremumEstimators.inst_popM
#print axioms Econometrics.ExtremumEstimators.inst_bound
#print axioms Econometrics.ExtremumEstimators.inst_mest
#print axioms Econometrics.ExtremumEstimators.inst_jac_continuous
#print axioms Econometrics.ExtremumEstimators.inst_det
#print axioms Econometrics.ExtremumEstimators.inst_clt
#print axioms Econometrics.ExtremumEstimators.prop_7_8_instance
#print axioms Econometrics.ExtremumEstimators.prop_7_9_instance
#print axioms Econometrics.ExtremumEstimators.inst_jac_neg
#print axioms Econometrics.ExtremumEstimators.inst_popJac_neg
#print axioms Econometrics.ExtremumEstimators.inst_norm_Dm
#print axioms Econometrics.ExtremumEstimators.theorem_22_4_instance
#print axioms Econometrics.ExtremumEstimators.instDg
#print axioms Econometrics.ExtremumEstimators.inst_jac_g
#print axioms Econometrics.ExtremumEstimators.inst_gmm_pop
#print axioms Econometrics.ExtremumEstimators.inst_gmm_cons
#print axioms Econometrics.ExtremumEstimators.inst_gmm_L2
#print axioms Econometrics.ExtremumEstimators.inst_gmm_popJac
#print axioms Econometrics.ExtremumEstimators.prop_7_10_instance
#print axioms Econometrics.ExtremumEstimators.inst_hasStrictFDerivAt_a
#print axioms Econometrics.ExtremumEstimators.inst_jac_a
#print axioms Econometrics.ExtremumEstimators.inst_rank
#print axioms Econometrics.ExtremumEstimators.inst_θt
#print axioms Econometrics.ExtremumEstimators.inst_hu
#print axioms Econometrics.ExtremumEstimators.inst_ball_sub'
#print axioms Econometrics.ExtremumEstimators.inst_const_cons
#print axioms Econometrics.ExtremumEstimators.prop_7_11_a_instance
#print axioms Econometrics.ExtremumEstimators.prop_7_11_instance
