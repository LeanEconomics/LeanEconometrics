/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANBinaryChoice.MarginalEffects
import HANBinaryChoice.IVProbit
import HANBinaryChoice.Panel
import HAYExtremumEstimators.ReviewQuestions

/-!
# Exercises (Hansen, §25.15, pp. 826–828)

The analytic exercises of Chapter 25. Exercises 25.15–25.19 are empirical (not formalised).

* 25.1 `exercise_25_1`: relabelling `Y ↦ 1 − Y` in a probit (any symmetric link) flips the sign
  of every coefficient: `ℓₙ^J(−β) = ℓₙ^E(β)`, so `β̂_J = −β̂_E`.
* 25.2 `exercise_25_2`, `exercise_25_2_thousand`: measuring a regressor in thousands of
  dollars multiplies its coefficient by 1000 (for any link, in particular logit).
* 25.3 `exercise_25_3` ((25.1), (25.2)); 25.4 `exercise_25_4` ((25.5)); 25.5 `exercise_25_5`;
  25.6 `exercise_25_6`; 25.7 `exercise_25_7_a`, `exercise_25_7_b`, `exercise_25_7_c`;
  25.8 `exercise_25_8_logit`, `exercise_25_8_probit` (in `Normality`);
  25.9 `exercise_25_9` (`Σ Xᵢ(Yᵢ − Λ(Xᵢ'β̂)) = 0`); 25.10 `exercise_25_10`
  (`Σ Zᵢλ(Zᵢ'β̂) = 0`); 25.11 `exercise_25_11`.
* 25.12 `exercise_25_12`: probit by NLLS — under `E[Y | X] = Φ(X'β₀)` the NLLS estimator over a
  compact set is consistent (Theorem 22.3 with envelope `1`; identification by F6 `eq_7_2_9` and
  Hayashi `review_7_2_4`).
* 25.13 `exercise_25_13` ((a) (25.16), (b) independence and law of `ε`, (c) the conditional law).
* 25.14 `exercise_25_14_a`–`exercise_25_14_d`, and the printed error
  `exercise_25_14_printed_false` (`Y = Y*1{Y* > 0}` is not binary; the binary choice outcome is
  `Y = 1{Y* > 0}`).
-/

namespace Hansen.BinaryChoice

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators Econometrics.Asymptotics
open Hayashi.MaximumLikelihoodExamples Hayashi.ExtremumEstimators

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Exercises 25.1–25.2 -/

/-- Relabelled data `(1 − Y, X)`. -/
def exFlip {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) : Fin n → Bool × (Fin k → ℝ) :=
  fun i => (!(ws i).1, (ws i).2)

/-- **Hansen, Exercise 25.1**, p. 826: Jacob codes `Y = 1` for no purchase. For a symmetric link
(probit) his log likelihood at `−β` equals Emily's at `β` (`Z ↦ −Z`), so `β` maximises Emily's
likelihood iff `−β` maximises Jacob's: all estimated coefficients (slopes and intercept) change
sign, `β̂_J = −β̂_E`. -/
theorem exercise_25_1 {n k : ℕ} (G : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β : Fin k → ℝ) :
    logLik G (exFlip ws) (-β) = logLik G ws β ∧
      (IsMaxOn (logLik G (exFlip ws)) univ (-β) ↔ IsMaxOn (logLik G ws) univ β) := by
  have key : ∀ b, logLik G (exFlip ws) (-b) = logLik G ws b := fun b => by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    simp only [exFlip, zOf]
    rcases Bool.eq_false_or_eq_true ((ws i).1) with hb | hb <;> simp [hb]
  refine ⟨key β, ⟨fun h => isMaxOn_iff.2 fun b _ => ?_, fun h => isMaxOn_iff.2 fun b _ => ?_⟩⟩
  · rw [← key b, ← key β]
    exact isMaxOn_iff.1 h (-b) (mem_univ _)
  · have := isMaxOn_iff.1 h (-b) (mem_univ _)
    rw [← key (-b), neg_neg, ← key β] at this
    exact this

/-- Data with regressor `l` rescaled by `d l ≠ 0`. -/
def exScale {n k : ℕ} (d : Fin k → ℝ) (ws : Fin n → Bool × (Fin k → ℝ)) :
    Fin n → Bool × (Fin k → ℝ) :=
  fun i => ((ws i).1, fun l => d l * (ws i).2 l)

/-- **Hansen, Exercise 25.2**, p. 827: rescaling regressor `l` by `d l ≠ 0` divides its
coefficient by `d l`: `ℓₙ'(β/d) = ℓₙ(β)` and `β` maximises the original likelihood iff `β/d`
maximises the rescaled one (any link, in particular logit). -/
theorem exercise_25_2 {n k : ℕ} (G : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    {d : Fin k → ℝ} (hd : ∀ l, d l ≠ 0) (β : Fin k → ℝ) :
    logLik G (exScale d ws) (fun l => β l / d l) = logLik G ws β ∧
      (IsMaxOn (logLik G (exScale d ws)) univ (fun l => β l / d l) ↔
        IsMaxOn (logLik G ws) univ β) := by
  have key : ∀ b : Fin k → ℝ, logLik G (exScale d ws) (fun l => b l / d l) = logLik G ws b :=
    fun b => by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      simp only [exScale, zOf]
      have e : ∀ x : Fin k → ℝ, (fun l => d l * x l) ⬝ᵥ (fun l => b l / d l) = x ⬝ᵥ b :=
        fun x => Finset.sum_congr rfl fun l _ => by field_simp [hd l]
      rcases Bool.eq_false_or_eq_true ((ws i).1) with hb | hb
      · simp only [hb, ↓reduceIte, e]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, neg_dotProduct, e]
  have hsurj : ∀ c : Fin k → ℝ, (fun l => c l * d l / d l) = c := fun c =>
    funext fun l => by field_simp [hd l]
  refine ⟨key β, ⟨fun h => isMaxOn_iff.2 fun b _ => ?_, fun h => isMaxOn_iff.2 fun c _ => ?_⟩⟩
  · rw [← key b, ← key β]
    exact isMaxOn_iff.1 h _ (mem_univ _)
  · have := isMaxOn_iff.1 h (fun l => c l * d l) (mem_univ _)
    rw [← key (fun l => c l * d l), hsurj, ← key β] at this
    exact this

/-- **Hansen, Exercise 25.2**, p. 827: Julie measures regressor `l` in thousands of dollars
(`x_l/1000`); her slope coefficient is `1000` times Jackson's. -/
theorem exercise_25_2_thousand {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) (l : Fin k)
    (β : Fin k → ℝ) :
    (fun m => β m / Function.update (fun _ => (1 : ℝ)) l (1 / 1000) m) l = 1000 * β l ∧
      (IsMaxOn (logLik Real.sigmoid (exScale (Function.update (fun _ => 1) l (1 / 1000)) ws))
        univ (fun m => β m / Function.update (fun _ => (1 : ℝ)) l (1 / 1000) m) ↔
        IsMaxOn (logLik Real.sigmoid ws) univ β) := by
  refine ⟨by simp only [Function.update_self]; ring, (exercise_25_2 _ ws (fun m => ?_) β).2⟩
  by_cases h : m = l
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-! ### Exercises 25.3–25.7 -/

omit [MeasurableSpace Ω] in
/-- **Hansen, Exercise 25.3**, p. 827: show (25.1) and (25.2) (`eq_25_1`, `eq_25_2`). -/
theorem exercise_25_3 {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    (hm : m ≤ m₀) {Y : Ω → ℝ} (hYm : Measurable[m₀] Y) (hY : ∀ ω, Y ω = 0 ∨ Y ω = 1) :
    μ[Y - μ[Y | m] | m] =ᵐ[μ] 0 ∧
      condVar m (Y - μ[Y | m]) μ =ᵐ[μ] μ[Y | m] * (1 - μ[Y | m]) :=
  ⟨(eq_25_1 hm hYm hY).2.2.2, (eq_25_2 hm hYm hY).1⟩

/-- **Hansen, Exercise 25.4**, p. 827: `π(Y | X) = G(Z'β)` ((25.5), `eq_25_5`). -/
theorem exercise_25_4 {k : ℕ} {G : ℝ → ℝ} (hsym : ∀ u, G (-u) = 1 - G u)
    (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) : linkDensity G w β = G (zOf w ⬝ᵥ β) := by
  obtain ⟨h1, h2, h3⟩ := eq_25_5 hsym w.1 w.2 β
  rw [h1, h2, h3]

/-- **Hansen, Exercise 25.5**, p. 827 (`lik_logit_h`): (a) `Λ' = Λ(1 − Λ)`; (b) `(log Λ)' = 1 − Λ`;
(c) `−(log Λ)'' = Λ(1 − Λ)`; (d) `|H_logit| ≤ 1`. -/
theorem exercise_25_5 (x : ℝ) :
    HasDerivAt Real.sigmoid (Real.sigmoid x * (1 - Real.sigmoid x)) x ∧
      HasDerivAt (fun s => Real.log (Real.sigmoid s)) (1 - Real.sigmoid x) x ∧
      HasDerivAt (fun s => 1 - Real.sigmoid s) (-(Real.sigmoid x * (1 - Real.sigmoid x))) x ∧
      |Real.sigmoid x * (1 - Real.sigmoid x)| ≤ 1 :=
  ⟨(lik_logit_h x).1, (lik_logit_h x).2.1, (lik_logit_h x).2.2.1,
    (lik_logit_h x).2.2.2.2.2⟩

/-- **Hansen, Exercise 25.6**, p. 827 (`lik_probit_h`): (a) `(log Φ)' = λ = φ/Φ`;
(b) `−(log Φ)'' = λ(x + λ)`. -/
theorem exercise_25_6 (x : ℝ) :
    HasDerivAt (fun s => Real.log (normCDF s)) (normPDF x / normCDF x) x ∧
      HasDerivAt (fun s => normPDF s / normCDF s) (-(millsLower x * (x + millsLower x))) x :=
  ⟨(lik_probit_h x).1, (lik_probit_h x).2.2.1⟩

/-- **Hansen, Exercise 25.7(a)**, p. 827: (25.6) and (25.7) (`eq_25_6`, `eq_25_7`). -/
theorem exercise_25_7_a {n k : ℕ} {G h H : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt (fun s => Real.log (G s)) (h t) t) (hH : ∀ t, HasDerivAt h (-H t) t)
    (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ) (j : Fin k) :
    HasFDerivAt (logLik G ws) (∑ i, h (zOf (ws i) ⬝ᵥ β) • logitL (zOf (ws i))) β ∧
      HasFDerivAt (fun b => ∑ i, h (zOf (ws i) ⬝ᵥ b) * zOf (ws i) j)
        (-∑ i, (H (zOf (ws i) ⬝ᵥ β) * (ws i).2 j) • logitL (ws i).2) β :=
  ⟨eq_25_6 hh ws β, eq_25_7 hH ws β j⟩

/-- **Hansen, Exercise 25.7(b)**, p. 827: `H > 0` implies `Hₙ(β) > 0` globally in `β` (with
spanning regressors; `lik_hessian_quad`). -/
theorem exercise_25_7_b {n k : ℕ} {H : ℝ → ℝ} (hH : ∀ t, 0 < H t)
    (ws : Fin n → Bool × (Fin k → ℝ))
    (hspan : ∀ δ : Fin k → ℝ, δ ≠ 0 → ∃ i, (ws i).2 ⬝ᵥ δ ≠ 0) (β : Fin k → ℝ)
    {δ : Fin k → ℝ} (hδ : δ ≠ 0) :
    0 < ∑ j, δ j * ∑ i, H (zOf (ws i) ⬝ᵥ β) * (ws i).2 j * ((ws i).2 ⬝ᵥ δ) := by
  rw [(lik_hessian_quad H ws β δ).1]
  exact (lik_hessian_quad H ws β δ).2.2 hH (hspan δ hδ)

/-- **Hansen, Exercise 25.7(c)**, p. 827: `H ≥ 0` (in particular part (b)) implies that `ℓₙ(β)`
is globally concave (`lik_logG_concave`, `lik_logLik_concave`). -/
theorem exercise_25_7_c {n k : ℕ} {G h H : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt (fun s => Real.log (G s)) (h t) t) (hH : ∀ t, HasDerivAt h (-H t) t)
    (hpos : ∀ t, 0 ≤ H t) (ws : Fin n → Bool × (Fin k → ℝ)) :
    ConcaveOn ℝ univ (logLik G ws) :=
  lik_logLik_concave (lik_logG_concave hh hH hpos) ws

/-! ### Exercises 25.9–25.11 -/

/-- The first-order condition at a maximiser of `ℓₙ` over `ℝᵏ`: `Σᵢ Zᵢh(Zᵢ'β̂) = 0`. -/
theorem ex_foc {n k : ℕ} {G h : ℝ → ℝ} (hh : ∀ t, HasDerivAt (fun s => Real.log (G s)) (h t) t)
    (ws : Fin n → Bool × (Fin k → ℝ)) {βh : Fin k → ℝ} (hmax : IsMaxOn (logLik G ws) univ βh)
    (j : Fin k) : ∑ i, h (zOf (ws i) ⬝ᵥ βh) * zOf (ws i) j = 0 := by
  have h0 := (hmax.isLocalMax Filter.univ_mem).hasFDerivAt_eq_zero (eq_25_6 hh ws βh)
  have this : (∑ i, h (zOf (ws i) ⬝ᵥ βh) • logitL (zOf (ws i))) (Pi.single j 1) = 0 := by
    rw [h0]
    rfl
  rw [← lik_score_apply]
  exact this

/-- **Hansen, Exercise 25.9**, p. 827: the first-order condition of the logit MLE,
`Σᵢ Xᵢ(Yᵢ − Λ(Xᵢ'β̂_logit)) = 0`. -/
theorem exercise_25_9 {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) {βh : Fin k → ℝ}
    (hmax : IsMaxOn (logLik Real.sigmoid ws) univ βh) (j : Fin k) :
    ∑ i, (ws i).2 j * (((ws i).1.toNat : ℝ) - Real.sigmoid ((ws i).2 ⬝ᵥ βh)) = 0 := by
  have h := ex_foc (fun t => (lik_logit_h t).2.1) ws hmax j
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← norm_logit_score_z, logit_score]
  ring

/-- **Hansen, Exercise 25.10**, p. 827: the first-order condition of the probit MLE,
`Σᵢ Zᵢλ(Zᵢ'β̂_probit) = 0`. -/
theorem exercise_25_10 {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) {βh : Fin k → ℝ}
    (hmax : IsMaxOn (logLik normCDF ws) univ βh) (j : Fin k) :
    ∑ i, zOf (ws i) j * millsLower (zOf (ws i) ⬝ᵥ βh) = 0 := by
  have h := ex_foc (fun t => (lik_probit_h t).1) ws hmax j
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Hansen, Exercise 25.11**, p. 827: (25.14), and its logit form `(Y − Λ(X'β))²`
(`eq_25_14`, `eq_25_14_logit`). -/
theorem exercise_25_11 {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    (HLogit (zOf w ⬝ᵥ β) / Real.sigmoid (zOf w ⬝ᵥ β)) ^ 2 =
        HLogit (w.2 ⬝ᵥ β) ^ 2 * (w.1.toNat - Real.sigmoid (w.2 ⬝ᵥ β)) ^ 2 /
          (Real.sigmoid (w.2 ⬝ᵥ β) ^ 2 * (1 - Real.sigmoid (w.2 ⬝ᵥ β)) ^ 2) ∧
      hLogit (zOf w ⬝ᵥ β) ^ 2 = (w.1.toNat - Real.sigmoid (w.2 ⬝ᵥ β)) ^ 2 := by
  have h := eq_25_14 (G := Real.sigmoid) (g := HLogit) Real.sigmoid_neg pt_HLogit_neg
    Real.sigmoid_pos Real.sigmoid_lt_one w β
  exact ⟨h.1.trans h.2, (eq_25_14_logit w β).2.2⟩

/-! ### Exercise 25.12: probit by NLLS -/

/-- **Hansen, Exercise 25.12**, p. 827: "use NLLS to estimate a probit model". Under correct
specification `E[Y | X] = Φ(X'β₀)` with `E‖X‖² < ∞` and `E[XX']` nonsingular, the NLLS estimator
minimising `n⁻¹Σ(Yᵢ − Φ(Xᵢ'β))²` over a compact `B ∋ β₀` is consistent (Hansen's Theorem 22.3
with the envelope `1`; identification: F6 `eq_7_2_9`, Hayashi `review_7_2_4`). -/
theorem exercise_25_12 {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin k → ℝ)} (hW : RandomSample P W) {β₀ : Fin k → ℝ}
    (hcm : P[fun ω => (((W 0 ω).1).toNat : ℝ) | MeasurableSpace.comap (fun ω => (W 0 ω).2)
      inferInstance] =ᵐ[P] fun ω => normCDF ((W 0 ω).2 ⬝ᵥ β₀))
    (hX : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P)
    (hdet : (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0)
    {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) (hβ₀ : β₀ ∈ Θ) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : IsMEstimatorMin
      (mObjective (fun w β => ((w.1.toNat : ℝ) - normCDF (w.2 ⬝ᵥ β)) ^ 2) W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => β₀) := by
  have hW0 := hW.measurable 0
  have hx : Measurable fun ω => (W 0 ω).2 := measurable_snd.comp hW0
  have hy : Measurable fun ω => (((W 0 ω).1).toNat : ℝ) :=
    (measurable_of_countable fun b : Bool => (b.toNat : ℝ)).comp (measurable_fst.comp hW0)
  have hφm : ∀ θ : Fin k → ℝ, Measurable fun z : Fin k → ℝ => normCDF (z ⬝ᵥ θ) := fun θ =>
    (ncdf_continuous.comp (continuous_id.dotProduct continuous_const)).measurable
  have hbound : ∀ (b : Bool) (v : ℝ), |(b.toNat : ℝ) - normCDF v| ≤ 1 := fun b v => by
    have h0 := ncdf_pos v
    have h1 := ncdf_lt_one v
    rw [abs_le]
    cases b <;> simp <;> constructor <;> linarith
  have hyL : MemLp (fun ω => (((W 0 ω).1).toNat : ℝ)) 2 P :=
    MemLp.of_bound hy.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      cases (W 0 ω).1 <;> simp)
  have hφL : ∀ θ : Fin k → ℝ, MemLp (fun ω => normCDF ((W 0 ω).2 ⬝ᵥ θ)) 2 P := fun θ =>
    MemLp.of_bound ((hφm θ).comp hx).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (ncdf_pos _)]
      exact (ncdf_lt_one _).le)
  refine Hansen.MEstimators.theorem_22_3 hW
    (ρ := fun w β => ((w.1.toNat : ℝ) - normCDF (w.2 ⬝ᵥ β)) ^ 2) (G := fun _ => 1)
    (ae_of_all _ fun w => ((continuous_const.sub (ncdf_continuous.comp
      (continuous_const.dotProduct continuous_id))).pow 2).continuousOn)
    (integrable_const 1) (fun w θ _ => ?_) hΘ
    (fun θ _ => (((measurable_of_countable fun b : Bool => (b.toNat : ℝ)).comp
      measurable_fst).sub ((hφm θ).comp measurable_snd)).pow_const 2)
    ⟨hβ₀, fun θ _ hne => ?_⟩ hθh
  · rw [abs_of_nonneg (sq_nonneg _)]
    have := hbound w.1 (w.2 ⬝ᵥ θ)
    nlinarith [abs_nonneg ((w.1.toNat : ℝ) - normCDF (w.2 ⬝ᵥ θ)),
      sq_abs ((w.1.toNat : ℝ) - normCDF (w.2 ⬝ᵥ θ))]
  · exact (eq_7_2_9 (y := fun ω => (((W 0 ω).1).toNat : ℝ)) (φ := fun z θ => normCDF (z ⬝ᵥ θ))
      hx (hφm β₀) (hφm θ) hcm hyL (hφL β₀) (hφL θ)).1 (review_7_2_4 hX hdet hne)

/-! ### Exercises 25.13–25.14 -/

/-- **Hansen, Exercise 25.13**, p. 827: (a) (25.16) (`eq_25_16`); (b) `ε = e₁ − ρe₂` is
independent of `e₂` and of `Y₂` (`ivp_decomp`); (c) the conditional distribution of `Y₁*`
given `Y₂` is `N(μ(θ), σ_ε²)` (`ivp_condDistrib`). -/
theorem exercise_25_13 {P : Measure Ω} [IsProbabilityMeasure P] {kx kz : ℕ} {e₁ e₂ : Ω → ℝ}
    (hm₁' : Measurable e₁) (hm₂' : Measurable e₂)
    (hJ : HasGaussianLaw (fun ω => (e₂ ω, e₁ ω)) P) (hv : Var[e₂; P] ≠ 0) (hm₁ : P[e₁] = 0)
    (hm₂ : P[e₂] = 0) (hv₁ : Var[e₁; P] = 1) (β₁ : Fin kx → ℝ) (β₂ : ℝ) (γ₁ : Fin kx → ℝ)
    (γ₂ : Fin kz → ℝ) (x : Fin kx → ℝ) (z : Fin kz → ℝ) :
    (∀ ω, x ⬝ᵥ β₁ + (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) * β₂ + e₁ ω =
      ivMu β₁ β₂ (cov[e₁, e₂; P] / Var[e₂; P]) γ₁ γ₂ x (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) z +
        (e₁ ω - cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω)) ∧
    IndepFun (fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω)
      (fun ω => e₁ ω - cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω) P ∧
    ∀ᵐ y ∂(P.map fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω),
      condDistrib (fun ω => x ⬝ᵥ β₁ + (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) * β₂ + e₁ ω)
        (fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) P y =
      gaussianReal (ivMu β₁ β₂ (cov[e₁, e₂; P] / Var[e₂; P]) γ₁ γ₂ x y z)
        (1 - cov[e₁, e₂; P] ^ 2 / Var[e₂; P]).toNNReal :=
  ⟨fun ω => eq_25_16 (y₂ := x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) (e₁ := e₁ ω) (e₂ := e₂ ω)
      (ε := e₁ ω - cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω) β₁ β₂ _ γ₁ γ₂ x z rfl rfl (by ring),
    (ivp_decomp hJ hv hm₁ hm₂ hv₁ (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂)).2.2.1,
    ivp_condDistrib hm₁' hm₂' hJ hv hm₁ hm₂ hv₁ β₁ β₂ γ₁ γ₂ x z⟩

/-- **Hansen, Exercise 25.14(a)**, p. 828: in `Y* = m(X) + e`, `e | X ~ N(0, σ²(X))`,
`Y = 1{Y* > 0}`, the response probability is `P(x) = P[N(m(x), σ²(x)) > 0] = Φ(m(x)/σ(x))`. -/
theorem exercise_25_14_a {X : Type*} (mf σ : X → ℝ) (hσ : ∀ x, 0 < σ x) (x : X) :
    (gaussianReal (mf x) (σ x ^ 2).toNNReal).real (Set.Ioi 0) = normCDF (mf x / σ x) :=
  ivp_gauss_pos (mf x) (hσ x) (Real.coe_toNNReal _ (sq_nonneg _))

/-- **Hansen, Exercise 25.14(b)**, p. 828: `m(x)` and `σ²(x)` are not both identified:
`(cm, cσ)` gives the same response probability as `(m, σ)` for every `c > 0`. -/
theorem exercise_25_14_b {X : Type*} (mf σ : X → ℝ) {c : ℝ} (hc : 0 < c)
    (x : X) : normCDF (c * mf x / (c * σ x)) = normCDF (mf x / σ x) := by
  rw [mul_div_mul_left _ _ hc.ne']

/-- **Hansen, Exercise 25.14(c)**, p. 828: the normalisation `σ(x) ≡ 1` achieves identification:
`Φ(m₁(x)) = Φ(m₂(x))` for all `x` forces `m₁ = m₂`. -/
theorem exercise_25_14_c {X : Type*} {m₁ m₂ : X → ℝ}
    (h : ∀ x, normCDF (m₁ x / 1) = normCDF (m₂ x / 1)) : m₁ = m₂ :=
  funext fun x => by simpa using ncdf_strictMono.injective (h x)

/-- **Hansen, Exercise 25.14(d)**, p. 828: "allowing for heteroskedasticity" is not meaningful:
every heteroskedastic model `(m, σ)` is observationally equivalent to the homoskedastic model
`(m/σ, 1)`. -/
theorem exercise_25_14_d {X : Type*} (mf σ : X → ℝ) (x : X) :
    normCDF ((mf x / σ x) / 1) = normCDF (mf x / σ x) := by
  rw [div_one]

/-- **Printed error**, Hansen, Exercise 25.14, p. 828: the outcome is printed
`Y = Y*1{Y* > 0}` (a censored outcome), which is not binary: `Y* = 2` gives `Y = 2`. The binary
choice model has `Y = 1{Y* > 0}`, as in §25.4. -/
theorem exercise_25_14_printed_false :
    ∃ ys : ℝ, ys * (if 0 < ys then 1 else 0) ≠ 0 ∧ ys * (if 0 < ys then 1 else 0) ≠ 1 :=
  ⟨2, by norm_num, by norm_num⟩

end Hansen.BinaryChoice
