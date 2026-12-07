/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import HANMultipleChoice.ConditionalLogit

/-!
# Mixed logit (Hansen, §26.7, pp. 840–841)

The mixed logit model `U_j* = W'β_j + X_j'η + ε_j` with random coefficients `η ∼ F(η | α)`.

* `mixedP`: the unconditional response probability (26.14) `∫ P_j(w, x | η) dF(η)`; it lies in
  `[0, 1]` and sums to one (`mixed_bounds`, `mixed_sum`).
* `mixed_simulator_ae`, `mixed_simulator_prob`: the simulation estimator
  `P̃_j = G⁻¹ Σ_g P_j(w, x | η_g)` with i.i.d. draws converges almost surely (strong law), hence
  in probability, to (26.14) as `G → ∞` (the text claims convergence in probability).
* `mixed_cov`: with `V_j = X_j'(η − γ) + ε_j`, `cov(V_j, V_ℓ) = X_j' var(η) X_ℓ + 1{j = ℓ}
  var(ε_j)` when the `ε_j` are uncorrelated with each other and with `η`. The text's
  `E[V_jV_ℓ | X] = X_j' var(η) X_ℓ` omits `var(ε_j)` on the diagonal: `mixed_cov_printed_false`.
-/

namespace Hansen.MultipleChoice

open MeasureTheory Filter Topology Finset ProbabilityTheory AKMM.SovereignDefault
open scoped Matrix

/-- Hansen, (26.14), p. 841: the mixed logit response probability
`P_j(w, x) = ∫ P_j(w, x | η) dF(η | α)`, with `P_j(w, x | η)` the conditional logit (26.8)
evaluated at the coefficient `η`. -/
noncomputable def mixedP {ι : Type*} [Fintype ι] {p q : ℕ} (F : Measure (Fin q → ℝ))
    (β : ι → Fin p → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j : ι) : ℝ :=
  ∫ η, condLogitP β η w x j ∂F

/-- The conditional probability `η ↦ P_j(w, x | η)` is continuous. -/
theorem mixed_continuous {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j : ι) :
    Continuous fun η : Fin q → ℝ => condLogitP β η w x j := by
  unfold condLogitP
  have hv : Continuous fun η : Fin q → ℝ => fun ℓ => w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ η := by
    refine continuous_pi fun ℓ => ?_
    simp only [dotProduct]
    fun_prop
  exact (ev_logit_continuous j).comp hv

/-- The conditional probability `η ↦ P_j(w, x | η)` is integrable for any probability law. -/
theorem mixed_integrable {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ℕ}
    (F : Measure (Fin q → ℝ)) [IsProbabilityMeasure F] (β : ι → Fin p → ℝ) (w : Fin p → ℝ)
    (x : ι → Fin q → ℝ) (j : ι) : Integrable (fun η => condLogitP β η w x j) F := by
  refine Integrable.of_bound (C := 1) (mixed_continuous β w x j).aestronglyMeasurable
    (Eventually.of_forall fun η => ?_)
  unfold condLogitP
  rw [Real.norm_eq_abs, abs_of_pos (logit_pos _ _)]
  exact logit_le_one _ _

/-- Hansen, (26.14), p. 841: the mixed logit probabilities lie in `[0, 1]`. -/
theorem mixed_bounds {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ℕ}
    (F : Measure (Fin q → ℝ)) [IsProbabilityMeasure F] (β : ι → Fin p → ℝ) (w : Fin p → ℝ)
    (x : ι → Fin q → ℝ) (j : ι) : 0 ≤ mixedP F β w x j ∧ mixedP F β w x j ≤ 1 := by
  refine ⟨integral_nonneg fun η => (logit_pos _ _).le, ?_⟩
  calc mixedP F β w x j ≤ ∫ _η, (1 : ℝ) ∂F :=
        integral_mono (mixed_integrable F β w x j) (integrable_const 1)
          fun η => logit_le_one _ _
    _ = 1 := by simp

/-- Hansen, (26.14), p. 841: the mixed logit probabilities sum to one. -/
theorem mixed_sum {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ℕ}
    (F : Measure (Fin q → ℝ)) [IsProbabilityMeasure F] (β : ι → Fin p → ℝ) (w : Fin p → ℝ)
    (x : ι → Fin q → ℝ) : ∑ j, mixedP F β w x j = 1 := by
  unfold mixedP
  rw [← integral_finsetSum _ fun j _ => mixed_integrable F β w x j]
  have : ∀ η : Fin q → ℝ, ∑ j, condLogitP β η w x j = 1 := fun η => logit_sum _
  simp only [this, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- **Hansen, p. 841**: the simulation estimator `P̃_j = G⁻¹ Σ_{g < G} P_j(w, x | η_g)` with
i.i.d. draws `η_g ∼ F` converges almost surely to (26.14) as `G → ∞` (strong law of large
numbers). -/
theorem mixed_simulator_ae {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℕ} (F : Measure (Fin q → ℝ))
    (η : ℕ → Ω → Fin q → ℝ) (hη : ∀ g, Measurable (η g))
    (hind : Pairwise fun g h => IndepFun (η g) (η h) P) (hlaw : ∀ g, P.map (η g) = F)
    (β : ι → Fin p → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j : ι) :
    ∀ᵐ ω ∂P, Tendsto (fun G : ℕ => (G : ℝ)⁻¹ * ∑ g ∈ range G, condLogitP β (η g ω) w x j)
      atTop (𝓝 (mixedP F β w x j)) := by
  set f : (Fin q → ℝ) → ℝ := fun e => condLogitP β e w x j with hf
  have hfm : Measurable f := (mixed_continuous β w x j).measurable
  have hFP : IsProbabilityMeasure F := by
    rw [← hlaw 0]; exact inferInstance
  have hint : Integrable (fun ω => f (η 0 ω)) P := by
    have h := mixed_integrable F β w x j
    rw [← hlaw 0] at h
    exact h.comp_measurable (hη 0)
  have hident : ∀ g, IdentDistrib (fun ω => f (η g ω)) (fun ω => f (η 0 ω)) P P := by
    intro g
    refine IdentDistrib.comp ⟨(hη g).aemeasurable, (hη 0).aemeasurable, ?_⟩ hfm
    rw [hlaw g, hlaw 0]
  have hindep : Pairwise fun g h => IndepFun (fun ω => f (η g ω)) (fun ω => f (η h ω)) P :=
    fun g h hgh => (hind hgh).comp hfm hfm
  have hmean : ∫ ω, f (η 0 ω) ∂P = mixedP F β w x j := by
    unfold mixedP
    rw [← hlaw 0, integral_map (hη 0).aemeasurable hfm.aestronglyMeasurable]
  have := strong_law_ae (fun g ω => f (η g ω)) hint hindep hident
  simp only [smul_eq_mul] at this
  rw [hmean] at this
  exact this

/-- **Hansen, p. 841**: the simulation estimator converges in probability to (26.14). -/
theorem mixed_simulator_prob {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℕ} (F : Measure (Fin q → ℝ))
    (η : ℕ → Ω → Fin q → ℝ) (hη : ∀ g, Measurable (η g))
    (hind : Pairwise fun g h => IndepFun (η g) (η h) P) (hlaw : ∀ g, P.map (η g) = F)
    (β : ι → Fin p → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j : ι) :
    TendstoInMeasure P (fun (G : ℕ) ω => (G : ℝ)⁻¹ * ∑ g ∈ range G, condLogitP β (η g ω) w x j)
      atTop fun _ => mixedP F β w x j := by
  refine tendstoInMeasure_of_tendsto_ae (fun G => ?_)
    (mixed_simulator_ae F η hη hind hlaw β w x j)
  have hc := mixed_continuous β w x j
  exact (aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum _ fun g _ =>
    (hc.measurable.comp (hη g)).aestronglyMeasurable))

/-- **Hansen, p. 840**, corrected: with `V_j = X_j'Z + ε_j`, `Z = η − γ`, where each `ε_j` is
uncorrelated with `Z` and with the other `ε_ℓ`,
`cov(V_j, V_ℓ) = X_j' var(η) X_ℓ + 1{j = ℓ} var(ε_j)`. -/
theorem mixed_cov {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} (x : ι → Fin q → ℝ)
    (Z : Ω → Fin q → ℝ) (ε : Ω → ι → ℝ) (hZ : ∀ a, MemLp (fun ω => Z ω a) 2 P)
    (hε : ∀ j, MemLp (fun ω => ε ω j) 2 P)
    (hZε : ∀ a j, cov[fun ω => Z ω a, fun ω => ε ω j; P] = 0)
    (hεε : ∀ j ℓ, j ≠ ℓ → cov[fun ω => ε ω j, fun ω => ε ω ℓ; P] = 0) (j ℓ : ι) :
    cov[fun ω => x j ⬝ᵥ Z ω + ε ω j, fun ω => x ℓ ⬝ᵥ Z ω + ε ω ℓ; P] =
      ∑ a, ∑ b, x j a * x ℓ b * cov[fun ω => Z ω a, fun ω => Z ω b; P] +
        if j = ℓ then Var[fun ω => ε ω j; P] else 0 := by
  have hT : ∀ m a, MemLp (fun ω => x m a * Z ω a) 2 P := fun m a => (hZ a).const_mul (x m a)
  have hS : ∀ m, MemLp (fun ω => x m ⬝ᵥ Z ω) 2 P := fun m => by
    have := memLp_finsetSum' (s := univ) fun a _ => hT m a
    convert this using 1
    funext ω
    simp [dotProduct]
  have hd : ∀ m, (fun ω => x m ⬝ᵥ Z ω) = fun ω => ∑ a, x m a * Z ω a := fun m => by
    funext ω; rfl
  rw [show (fun ω => x j ⬝ᵥ Z ω + ε ω j) = (fun ω => x j ⬝ᵥ Z ω) + fun ω => ε ω j from rfl,
    show (fun ω => x ℓ ⬝ᵥ Z ω + ε ω ℓ) = (fun ω => x ℓ ⬝ᵥ Z ω) + fun ω => ε ω ℓ from rfl,
    covariance_add_left (hS j) (hε j) ((hS ℓ).add (hε ℓ)),
    covariance_add_right (hS j) (hS ℓ) (hε ℓ), covariance_add_right (hε j) (hS ℓ) (hε ℓ),
    hd j, hd ℓ, covariance_fun_sum_fun_sum (hT j) (hT ℓ),
    covariance_fun_sum_left (hT j) (hε ℓ), covariance_comm (fun ω => ε ω j),
    covariance_fun_sum_left (hT ℓ) (hε j)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hZε, mul_zero,
    sum_const_zero, add_zero, zero_add]
  have hsum : ∑ a, ∑ b, x ℓ b * (x j a * cov[fun ω => Z ω a, fun ω => Z ω b; P]) =
      ∑ a, ∑ b, x j a * x ℓ b * cov[fun ω => Z ω a, fun ω => Z ω b; P] :=
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [hsum]
  by_cases h : j = ℓ
  · subst h
    simp only [↓reduceIte]
    rw [covariance_self (hε j).aemeasurable]
  · simp only [h, ↓reduceIte, hεε j ℓ h]

/-- Hansen, p. 840: the printed `E[V_jV_ℓ | X] = X_j' var(η) X_ℓ` fails on the diagonal: with a
nonrandom coefficient (`var(η) = 0`) and `ε ∼ N(0, 1)`, `var(V) = 1 ≠ 0 = X'var(η)X`. -/
theorem mixed_cov_printed_false :
    Var[fun ω : ℝ => (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ : Fin 1 => (0 : ℝ)) + ω;
        gaussianReal 0 1] = 1 ∧
      ∑ _a : Fin 1, ∑ _b : Fin 1, (1 : ℝ) * 1 *
        cov[fun _ : ℝ => (0 : ℝ), fun _ : ℝ => (0 : ℝ); gaussianReal 0 1] = 0 := by
  refine ⟨?_, by simp⟩
  have : (fun ω : ℝ => (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ : Fin 1 => (0 : ℝ)) + ω) = id := by
    funext ω; simp [dotProduct]
  rw [this, variance_id_gaussianReal]
  rfl

end Hansen.MultipleChoice
