/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.RandomSample
import StructuralEstimation.GMBasic
import StructuralEstimation.MLLikelihood
import Mathlib.Order.Filter.Extr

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
