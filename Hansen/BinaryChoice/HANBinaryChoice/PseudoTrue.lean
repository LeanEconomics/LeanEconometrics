/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANBinaryChoice.Likelihood
import EMFExtremumEstimators.Identification

/-!
# Pseudo-true values (Hansen, §25.6, pp. 817–818)

The expected log mass function `ℓ(β) = E log G(Z'β)`, its maximiser under correct
specification, its concavity, and the uniqueness of its maximiser under the full rank condition
(25.9).

* `popLik` (`ℓ(β)`), `qMat` (`Q(β) = E[XX'H(Z'β)]`).
* `eq_25_8`: under correct specification `P[Y = 1 | X] = G(X'β₀)` (in F6's `IsCondDensity`
  form), `β₀` maximises `ℓ(β)` (the Kullback–Leibler inequality, F6 `eq_7_2_12`);
  `eq_25_8_logit`, `eq_25_8_probit` with `E‖X‖² < ∞`.
* `pt_concave`: `log G` concave makes `ℓ(β)` concave; `pt_Q_quad`: `δ'Q(β)δ = E[H(Z'β)(X'δ)²]
  ≥ 0` when `H ≥ 0`.
* `eq_25_9`: with `log G` strictly concave and `X'δ ≠ 0` with positive probability for every
  `δ ≠ 0`, a maximiser `β₀` of `ℓ` over `ℝᵏ` is the unique one; `pt_ident_of_Q`: the full rank
  condition (25.9), `Q(β₀) > 0`, gives that condition; `eq_25_9_Q` combines them.
* `eq_25_10`: `H_logit` is symmetric, so `H_logit(Z'β) = Λ(X'β)(1 − Λ(X'β))` and `Q_logit` is
  Hayashi's logit information matrix `E[XX'Λ(1 − Λ)]`; `eq_25_11` (the probit `Q`).
* Printed errors: "For the probit model `H_logit(−x) = H_logit(x)`" concerns the logit model —
  `H_probit` is not symmetric (`pt_HProbit_not_symm`); "the minimizer (25.8) is unique" should be
  "maximizer" (`eq_25_9` is stated for the maximiser).
-/

namespace Hansen.BinaryChoice

open MeasureTheory Filter Topology Set Matrix
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators
open Hayashi.MaximumLikelihoodExamples Hayashi.ExtremumEstimators
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, §25.6, p. 817: the expected log mass function `ℓ(β) = E log G(Z'β)` for a draw
`W = (Y, X)`. -/
noncomputable def popLik {k : ℕ} (P : Measure Ω) (W : Ω → Bool × (Fin k → ℝ)) (G : ℝ → ℝ)
    (β : Fin k → ℝ) : ℝ :=
  ∫ ω, Real.log (G (zOf (W ω) ⬝ᵥ β)) ∂P

/-- Hansen, §25.6, p. 817: `Q(β) = −∂²ℓ(β)/∂β∂β' = E[XX'H(Z'β)]`. -/
noncomputable def qMat {k : ℕ} (P : Measure Ω) (W : Ω → Bool × (Fin k → ℝ)) (H : ℝ → ℝ)
    (β : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ∫ ω, H (zOf (W ω) ⬝ᵥ β) * ((W ω).2 i * (W ω).2 j) ∂P

/-- For a continuous link `G` the mass function `π(y | x)` is measurable in the data. -/
theorem pt_link_measurable {k : ℕ} {G : ℝ → ℝ} (hGc : Continuous G) (β : Fin k → ℝ) :
    Measurable fun w : Bool × (Fin k → ℝ) => linkDensity G w β := by
  have hc : Continuous fun x : Fin k → ℝ => G (x ⬝ᵥ β) :=
    hGc.comp (continuous_id.dotProduct continuous_const)
  have hs : MeasurableSet {w : Bool × (Fin k → ℝ) | w.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  exact Measurable.ite hs (hc.measurable.comp measurable_snd)
    ((measurable_const.sub hc.measurable).comp measurable_snd)

/-- For `0 < G < 1` the mass function is positive and sums to one over `y ∈ {0, 1}`. -/
theorem pt_link_density {k : ℕ} {G : ℝ → ℝ} (hG0 : ∀ u, 0 < G u) (hG1 : ∀ u, G u < 1)
    (β : Fin k → ℝ) :
    (∀ w, 0 < linkDensity G w β) ∧
      ∀ x : Fin k → ℝ, ∫⁻ y, ENNReal.ofReal (linkDensity G (y, x) β) ∂Measure.count = 1 := by
  refine ⟨fun w => ?_, fun x => ?_⟩
  · unfold linkDensity
    split_ifs
    · exact hG0 _
    · linarith [hG1 (w.2 ⬝ᵥ β)]
  · rw [lintegral_fintype]
    simp only [linkDensity, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true,
      Measure.count_singleton, mul_one]
    rw [← ENNReal.ofReal_add (hG0 _).le (by linarith [hG1 (x ⬝ᵥ β)])]
    simp

/-- `log π(y | x) = log G(z'β)` for a symmetric link. -/
theorem pt_log_link {k : ℕ} {G : ℝ → ℝ} (hsym : ∀ u, G (-u) = 1 - G u)
    (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    Real.log (linkDensity G w β) = Real.log (G (zOf w ⬝ᵥ β)) := by
  obtain ⟨h1, h2, h3⟩ := eq_25_5 hsym w.1 w.2 β
  rw [← h3, ← h2, ← h1]

/-- **Hansen, (25.8)**, p. 817: if the model is correctly specified,
`P[Y = 1 | X] = G(X'β₀)` (the conditional mass function of `Y` given `X` is `π(· | X; β₀)`),
then `β₀` maximises `ℓ(β) = E log G(Z'β)` (the Kullback–Leibler inequality, F6 `eq_7_2_12`). -/
theorem eq_25_8 {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → Bool × (Fin k → ℝ)} (hW : Measurable W) {G : ℝ → ℝ} (hGc : Continuous G)
    (hG0 : ∀ u, 0 < G u) (hG1 : ∀ u, G u < 1) (hsym : ∀ u, G (-u) = 1 - G u)
    {μx : Measure (Fin k → ℝ)} {β₀ : Fin k → ℝ}
    (hcond : IsCondDensity P W μx Measure.count fun w => linkDensity G w β₀)
    (hint : ∀ β, Integrable (fun ω => Real.log (G (zOf (W ω) ⬝ᵥ β))) P) (β : Fin k → ℝ) :
    popLik P W G β ≤ popLik P W G β₀ := by
  have hl : ∀ b, (fun ω => Real.log (linkDensity G (W ω) b)) =
      fun ω => Real.log (G (zOf (W ω) ⬝ᵥ b)) := fun b => funext fun ω => pt_log_link hsym _ b
  have key := eq_7_2_12 (f := fun b w => linkDensity G w b) (θ₀ := β₀) (θ := β) hW hcond
    (pt_link_measurable hGc β₀) (pt_link_measurable hGc β) ((pt_link_density hG0 hG1 β₀).1)
    ((pt_link_density hG0 hG1 β).1) ((pt_link_density hG0 hG1 β₀).2)
    ((pt_link_density hG0 hG1 β).2) (by rw [hl]; exact hint β₀) (by rw [hl]; exact hint β)
  simp only [hl] at key
  unfold popLik
  by_cases h : P {ω | linkDensity G (W ω) β ≠ linkDensity G (W ω) β₀} = 0
  · exact (key.2 h).le
  · exact (key.1 h).le

/-- Hansen, (25.8), p. 817, for the logit model: under correct specification with
`E‖X‖² < ∞`, `β₀` maximises `ℓ_logit(β) = E log Λ(Z'β)` (integrability: Hayashi
`logit_integrable`). -/
theorem eq_25_8_logit {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → Bool × (Fin k → ℝ)} (hW : Measurable W) {μx : Measure (Fin k → ℝ)}
    {β₀ : Fin k → ℝ}
    (hcond : IsCondDensity P W μx Measure.count fun w => logitDensity w β₀)
    (hx : ∀ i, MemLp (fun ω => (W ω).2 i) 2 P) (β : Fin k → ℝ) :
    popLik P W Real.sigmoid β ≤ popLik P W Real.sigmoid β₀ := by
  refine eq_25_8 hW continuous_sigmoid Real.sigmoid_pos Real.sigmoid_lt_one Real.sigmoid_neg
    hcond (fun b => ?_) β
  have h := logit_integrable (y := fun ω => (W ω).1) (measurable_fst.comp hW) hx b
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only
  rw [lik_logitM_eq]

/-- Hansen, (25.8), p. 817, for the probit model: under correct specification with
`E‖X‖² < ∞`, `β₀` maximises `ℓ_probit(β) = E log Φ(Z'β)` (integrability: Hayashi
`example_7_9_integrable`). -/
theorem eq_25_8_probit {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → Bool × (Fin k → ℝ)} (hW : Measurable W) {μx : Measure (Fin k → ℝ)}
    {β₀ : Fin k → ℝ}
    (hcond : IsCondDensity P W μx Measure.count fun w => probDensity w β₀)
    (hx : ∀ i, MemLp (fun ω => (W ω).2 i) 2 P) (β : Fin k → ℝ) :
    popLik P W normCDF β ≤ popLik P W normCDF β₀ := by
  refine eq_25_8 hW ncdf_continuous ncdf_pos ncdf_lt_one ncdf_neg hcond (fun b => ?_) β
  have h := example_7_9_integrable (y := fun ω => (W ω).1) (measurable_fst.comp hW) hx b
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only
  rw [lik_probitM_eq]

/-- **Hansen, §25.6**, p. 817: when `log G` is concave (probit, logit) the expected log mass
function `ℓ(β)` is globally concave (a property of the model, not of the true distribution). -/
theorem pt_concave {k : ℕ} {P : Measure Ω} {W : Ω → Bool × (Fin k → ℝ)} {G : ℝ → ℝ}
    (hg : ConcaveOn ℝ univ fun t => Real.log (G t))
    (hint : ∀ β, Integrable (fun ω => Real.log (G (zOf (W ω) ⬝ᵥ β))) P) :
    ConcaveOn ℝ univ (popLik P W G) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  simp only [popLik, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint a).const_mul s) ((hint b).const_mul t)]
  refine integral_mono (((hint a).const_mul s).add ((hint b).const_mul t)) (hint _) fun ω => ?_
  have := hg.2 (mem_univ (zOf (W ω) ⬝ᵥ a)) (mem_univ (zOf (W ω) ⬝ᵥ b)) hs ht hst
  simp only [smul_eq_mul] at this
  rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- Hansen, §25.6, p. 817: `δ'Q(β)δ = E[H(Z'β)(X'δ)²]`, so `H ≥ 0` gives `Q(β) ≥ 0` (Hayashi
`ebas_weighted_quad`). -/
theorem pt_Q_quad {k : ℕ} {P : Measure Ω} {W : Ω → Bool × (Fin k → ℝ)} {H : ℝ → ℝ}
    {β : Fin k → ℝ}
    (hi : ∀ i j, Integrable (fun ω => H (zOf (W ω) ⬝ᵥ β) * ((W ω).2 i * (W ω).2 j)) P)
    (δ : Fin k → ℝ) :
    δ ⬝ᵥ (qMat P W H β *ᵥ δ) = ∫ ω, H (zOf (W ω) ⬝ᵥ β) * ((W ω).2 ⬝ᵥ δ) ^ 2 ∂P ∧
      ((∀ t, 0 ≤ H t) → 0 ≤ δ ⬝ᵥ (qMat P W H β *ᵥ δ)) := by
  have e := ebas_weighted_quad (x := fun ω => (W ω).2) (c := fun ω => H (zOf (W ω) ⬝ᵥ β)) hi δ
  refine ⟨e, fun hH => ?_⟩
  rw [qMat, e]
  exact integral_nonneg fun ω => mul_nonneg (hH _) (sq_nonneg _)

/-- Hansen, (25.9), p. 817: the full rank condition `Q(β₀) = E[XX'H(Z'β₀)] > 0` (with `H > 0`
and integrable entries) implies that for every `δ ≠ 0`, `X'δ ≠ 0` with positive probability. -/
theorem pt_ident_of_Q {k : ℕ} {P : Measure Ω} {W : Ω → Bool × (Fin k → ℝ)} {H : ℝ → ℝ}
    {β₀ : Fin k → ℝ}
    (hi : ∀ i j, Integrable (fun ω => H (zOf (W ω) ⬝ᵥ β₀) * ((W ω).2 i * (W ω).2 j)) P)
    (hQ : (qMat P W H β₀).PosDef) {δ : Fin k → ℝ} (hδ : δ ≠ 0) :
    P {ω | (W ω).2 ⬝ᵥ δ ≠ 0} ≠ 0 := by
  intro h0
  have hae : ∀ᵐ ω ∂P, (W ω).2 ⬝ᵥ δ = 0 := by
    rw [ae_iff]
    simpa only [ne_eq] using h0
  have hq := (pt_Q_quad hi δ).1
  have hz : ∫ ω, H (zOf (W ω) ⬝ᵥ β₀) * ((W ω).2 ⬝ᵥ δ) ^ 2 ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with ω hω
    simp [hω]
  have hpos := (posDef_iff_dotProduct_mulVec.1 hQ).2 hδ
  simp only [star_trivial] at hpos
  linarith

/-- **Hansen, §25.6**, p. 817 (uniqueness of the pseudo-true value): if `log G` is strictly
concave, `ℓ(β)` is finite for all `β`, and `X'δ ≠ 0` with positive probability for every
`δ ≠ 0`, then a maximiser `β₀` of `ℓ` over `ℝᵏ` is unique: `ℓ(β) < ℓ(β₀)` for `β ≠ β₀`. -/
theorem eq_25_9 {k : ℕ} {P : Measure Ω} {W : Ω → Bool × (Fin k → ℝ)} {G : ℝ → ℝ}
    (hg : StrictConcaveOn ℝ univ fun t => Real.log (G t))
    (hint : ∀ β, Integrable (fun ω => Real.log (G (zOf (W ω) ⬝ᵥ β))) P)
    (hid : ∀ δ : Fin k → ℝ, δ ≠ 0 → P {ω | (W ω).2 ⬝ᵥ δ ≠ 0} ≠ 0) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P W G β ≤ popLik P W G β₀) {β : Fin k → ℝ} (hne : β ≠ β₀) :
    popLik P W G β < popLik P W G β₀ := by
  set mid : Fin k → ℝ := (1 / 2 : ℝ) • β + (1 / 2 : ℝ) • β₀
  set d : Ω → ℝ := fun ω => Real.log (G (zOf (W ω) ⬝ᵥ mid)) -
    ((1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β)) + (1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β₀)))
    with hd
  have hdi : Integrable d P :=
    (hint mid).sub (((hint β).const_mul _).add ((hint β₀).const_mul _))
  have hconc : ∀ ω, (1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β)) +
      (1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β₀)) ≤ Real.log (G (zOf (W ω) ⬝ᵥ mid)) :=
    fun ω => by
      have := hg.concaveOn.2 (mem_univ (zOf (W ω) ⬝ᵥ β)) (mem_univ (zOf (W ω) ⬝ᵥ β₀))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hnn : 0 ≤ᵐ[P] d := ae_of_all _ fun ω => by
    simp only [hd, Pi.zero_apply]
    linarith [hconc ω]
  have hsupp : {ω | (W ω).2 ⬝ᵥ (β - β₀) ≠ 0} ⊆ Function.support d := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    have hne' : zOf (W ω) ⬝ᵥ β ≠ zOf (W ω) ⬝ᵥ β₀ := by
      intro he
      apply hω
      have h0 : zOf (W ω) ⬝ᵥ (β - β₀) = 0 := by rw [dotProduct_sub, he, sub_self]
      have h1 := lik_zOf_sq (W ω) (β - β₀)
      rw [h0] at h1
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by rw [← h1]; norm_num)
    have := hg.2 (mem_univ (zOf (W ω) ⬝ᵥ β)) (mem_univ (zOf (W ω) ⬝ᵥ β₀)) hne'
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    simp only [Function.mem_support, hd]
    have : (1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β)) +
        (1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β₀)) <
        Real.log (G (zOf (W ω) ⬝ᵥ mid)) := by
      simp only [mid, dotProduct_add, dotProduct_smul, smul_eq_mul]
      exact this
    linarith
  have hpos : 0 < ∫ ω, d ω ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn hdi]
    exact lt_of_lt_of_le (pos_iff_ne_zero.2 (hid _ (sub_ne_zero.2 hne))) (measure_mono hsupp)
  have hsplit : ∫ ω, d ω ∂P = popLik P W G mid -
      ((1 / 2 : ℝ) * popLik P W G β + (1 / 2 : ℝ) * popLik P W G β₀) := by
    have hsum : Integrable (fun ω => (1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β)) +
        (1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β₀))) P :=
      ((hint β).const_mul _).add ((hint β₀).const_mul _)
    simp only [hd, popLik]
    rw [integral_sub (hint mid) hsum,
      integral_add ((hint β).const_mul _) ((hint β₀).const_mul _), integral_const_mul,
      integral_const_mul]
  have := hmax mid
  linarith

/-- **Hansen, (25.9)**, p. 817: under the full rank condition `E[XX'H(X'β₀)] > 0` (here
`Q(β₀) = E[XX'H(Z'β₀)] > 0`, `H > 0`), with `log G` strictly concave and `ℓ` finite, the
maximiser `β₀` of `ℓ(β)` is unique. -/
theorem eq_25_9_Q {k : ℕ} {P : Measure Ω} {W : Ω → Bool × (Fin k → ℝ)} {G H : ℝ → ℝ}
    (hg : StrictConcaveOn ℝ univ fun t => Real.log (G t))
    (hint : ∀ β, Integrable (fun ω => Real.log (G (zOf (W ω) ⬝ᵥ β))) P) {β₀ : Fin k → ℝ}
    (hi : ∀ i j, Integrable (fun ω => H (zOf (W ω) ⬝ᵥ β₀) * ((W ω).2 i * (W ω).2 j)) P)
    (hQ : (qMat P W H β₀).PosDef) (hmax : ∀ β, popLik P W G β ≤ popLik P W G β₀)
    {β : Fin k → ℝ} (hne : β ≠ β₀) : popLik P W G β < popLik P W G β₀ :=
  eq_25_9 hg hint (fun _ hδ => pt_ident_of_Q hi hQ hδ) hmax hne

/-- `H_logit` is symmetric about zero: `H_logit(−x) = H_logit(x)`. -/
theorem pt_HLogit_neg (x : ℝ) : HLogit (-x) = HLogit x := by
  unfold HLogit
  rw [Real.sigmoid_neg]
  ring

/-- **Hansen, (25.10)**, p. 818: since `H_logit` is symmetric, `H_logit(Z'β) = H_logit(X'β)
= Λ(X'β)(1 − Λ(X'β))`, and `Q_logit = E[XX'Λ(X'β)(1 − Λ(X'β))]`, Hayashi's logit information
matrix `logitInfo`. (The text introduces this with "For the probit model"; it is the logit
model, see `pt_HProbit_not_symm`.) -/
theorem eq_25_10 {k : ℕ} (P : Measure Ω) (W : Ω → Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    (∀ w : Bool × (Fin k → ℝ), HLogit (zOf w ⬝ᵥ β) =
      Real.sigmoid (w.2 ⬝ᵥ β) * (1 - Real.sigmoid (w.2 ⬝ᵥ β))) ∧
      qMat P W HLogit β = logitInfo P (fun ω => (W ω).2) β := by
  have hw : ∀ w : Bool × (Fin k → ℝ), HLogit (zOf w ⬝ᵥ β) =
      Real.sigmoid (w.2 ⬝ᵥ β) * (1 - Real.sigmoid (w.2 ⬝ᵥ β)) := fun w => by
    rw [lik_zOf_dot]
    split_ifs
    · rfl
    · rw [pt_HLogit_neg]
      rfl
  refine ⟨hw, ?_⟩
  ext i j
  simp only [qMat, logitInfo, of_apply, hw]

/-- Hansen, (25.11), p. 818: `Q_probit = E[XX'H_probit(Z'β)]`, `H_probit(t) = λ(t)(t + λ(t))`
(the definition `qMat` with `H = HProbit`). -/
theorem eq_25_11 {k : ℕ} (P : Measure Ω) (W : Ω → Bool × (Fin k → ℝ)) (β : Fin k → ℝ)
    (i j : Fin k) :
    qMat P W HProbit β i j = ∫ ω, millsLower (zOf (W ω) ⬝ᵥ β) *
      (zOf (W ω) ⬝ᵥ β + millsLower (zOf (W ω) ⬝ᵥ β)) * ((W ω).2 i * (W ω).2 j) ∂P := rfl

/-- **Printed error**, Hansen, p. 818: "For the probit model `H_logit(−x) = H_logit(x)`" — the
symmetry belongs to the logit model (`pt_HLogit_neg`); `H_probit` is not symmetric. If it were,
`λ(t) + λ(−t)` would have derivative `H(−t) − H(t) = 0` and be constant, but
`λ(−t) = φ(t)/(1 − Φ(t)) > t` makes it unbounded. -/
theorem pt_HProbit_not_symm : ∃ t, HProbit (-t) ≠ HProbit t := by
  by_contra hcon
  push Not at hcon
  set f : ℝ → ℝ := fun t => millsLower t + millsLower (-t) with hf
  have hd : ∀ t, HasDerivAt f (-HProbit t + HProbit (-t)) t := fun t => by
    have h1 := (lik_probit_h t).2.2.1
    have h2 := (lik_probit_h (-t)).2.2.1.comp t (hasDerivAt_neg t)
    convert h1.add h2 using 1
    · rfl
    · ring
  have hconst : ∀ t, f t = f 0 := fun t => by
    refine is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => ?_) t 0
    rw [(hd x).deriv, hcon x]
    ring
  have hgt : f 0 < f (f 0) := by
    have h1 : f 0 < millsLower (-f 0) := by
      rw [← ncdf_millsUpper_eq]
      exact tn_millsUpper_gt (f 0)
    have h2 := ncdf_millsLower_pos (f 0)
    simp only [hf] at h1 h2 ⊢
    linarith
  linarith [hconst (f 0)]

end Hansen.BinaryChoice
