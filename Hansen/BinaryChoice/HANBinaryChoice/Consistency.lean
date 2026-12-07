/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANBinaryChoice.PseudoTrue
import HANMEstimators.Consistency
import EMFExtremumEstimators.MeasurableArgmax

/-!
# Consistency of logit and probit estimation (Hansen, §25.7 and §25.14, pp. 818, 825–826)

Theorems 25.1 and 25.2: the logit and probit maximum likelihood estimators over a compact
parameter space are consistent for the pseudo-true values, by Hansen's Theorem 22.3
(`Hansen.MEstimators.theorem_22_3`) with `ρ = −log G(Z'β)`, the identification from the
uniqueness result `eq_25_9`, and the envelopes of the proofs in §25.14.

* `asy_abs_dot_le`: `|x'β| ≤ (Σ|xᵢ|)‖β‖` (sup norm on `ℝᵏ`); `asy_min_of_max`: maximising
  `ℓₙ` is minimising `−ℓₙ`.
* `proof_25_1_bound` (p. 825): `|log Λ(t)| = −log Λ(t) = log(1 + e^{−t}) ≤ log(1 + e^{|t|})
  ≤ log 2 + |t|`; `asy_logit_integrable`: `E|log Λ(Z'β)| < ∞` when `E‖X‖ < ∞`.
* `proof_25_2_bound` (p. 826): `|log Φ(t)| ≤ log √(2π) + t²/2 + |t|` (F3 `mills_neg_log_cdf_le`,
  which rests on (25.17), `eq_25_17`).
* `theorem_25_1_ident`, `theorem_25_1`: logit consistency under (1) i.i.d., (2) `E‖X‖ < ∞`,
  (3) `Q_logit > 0` and (4) `B` compact; `theorem_25_2_ident`, `theorem_25_2`: probit
  consistency under `E‖X‖² < ∞`. The `_ident` forms take, in place of (3), its consequence
  "`X'δ ≠ 0` with positive probability for `δ ≠ 0`" (`pt_ident_of_Q`), which needs no moments of
  `XX'`.
* Non-vacuity: `asy_coin_cond` (a fair coin with an intercept follows every index model with
  `G(0) = 1/2` at `β₀ = 0`), `asy_coin_Q`, `theorem_25_1_instance`, `theorem_25_2_instance`.

Departures: the pseudo-true value `β₀` is a maximiser of `ℓ(β)` over `ℝᵏ` lying in `B` (as in
the text, `β = argmax_β ℓ(β)`); the estimators are maximisers of `ℓₙ` over `B` (`B` compact, as
in condition (4)).
-/

namespace Hansen.BinaryChoice

open MeasureTheory Filter Topology Set Matrix Metric
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators Econometrics.Asymptotics
open Hayashi.MaximumLikelihoodExamples Hayashi.ExtremumEstimators
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `|x'β| ≤ (Σᵢ|xᵢ|)‖β‖` with the sup norm on `ℝᵏ`. -/
theorem asy_abs_dot_le {k : ℕ} (x β : Fin k → ℝ) : |x ⬝ᵥ β| ≤ (∑ i, |x i|) * ‖β‖ := by
  unfold dotProduct
  calc |∑ i, x i * β i| ≤ ∑ i, |x i * β i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |x i| * ‖β‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [Real.norm_eq_abs] using norm_le_pi_norm β i
    _ = (∑ i, |x i|) * ‖β‖ := by rw [Finset.sum_mul]

/-- `|Z'β| = |X'β|`. -/
theorem asy_abs_zOf_dot {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    |zOf w ⬝ᵥ β| = |w.2 ⬝ᵥ β| := by
  rw [lik_zOf_dot]
  split_ifs <;> simp

omit [MeasurableSpace Ω] in
/-- Maximising `ℓₙ = (1/n)Σ m` over `Θ` is minimising `(1/n)Σ(−m)` (F6 `isMEstimatorMin_iff`). -/
theorem asy_min_of_max {E : Type*} {k : ℕ} {m : E → (Fin k → ℝ) → ℝ} {W : ℕ → Ω → E}
    {Θ : Set (Fin k → ℝ)} {θh : ℕ → Ω → (Fin k → ℝ)}
    (h : IsExtremumEstimator (mObjective m W) Θ θh) :
    IsMEstimatorMin (mObjective (fun w β => -m w β) W) Θ θh := by
  rw [isMEstimatorMin_iff]
  have e : (fun n ω θ => -mObjective (fun w θ => -m w θ) W n ω θ) = mObjective m W := by
    funext n ω θ
    rw [mObjective_neg, neg_neg]
  rw [e]
  exact h

/-- The logit log density is continuous in `β`. -/
theorem asy_logitM_continuous {k : ℕ} (w : Bool × (Fin k → ℝ)) : Continuous (logitM w) := by
  have e : logitM w = fun β => Real.log (Real.sigmoid (zOf w ⬝ᵥ β)) :=
    funext fun β => lik_logitM_eq w β
  rw [e]
  exact (continuous_sigmoid.comp (continuous_const.dotProduct continuous_id)).log
    fun β => (Real.sigmoid_pos _).ne'

/-- The probit log density is continuous in `β`. -/
theorem asy_probitM_continuous {k : ℕ} (w : Bool × (Fin k → ℝ)) :
    Continuous fun β => Real.log (probDensity w β) := by
  have e : (fun β => Real.log (probDensity w β)) =
      fun β => Real.log (normCDF (zOf w ⬝ᵥ β)) := funext fun β => lik_probitM_eq w β
  rw [e]
  exact (ncdf_continuous.comp (continuous_const.dotProduct continuous_id)).log
    fun β => (ncdf_pos _).ne'

/-- `log Λ` is strictly concave (`H_logit > 0`). -/
theorem asy_logit_strictConcave : StrictConcaveOn ℝ univ fun t => Real.log (Real.sigmoid t) :=
  lik_logG_strictConcave (fun t => (lik_logit_h t).2.1) (fun t => (lik_logit_h t).2.2.1)
    fun t => (lik_logit_h t).2.2.2.1

/-- **Hansen, proof of Theorem 25.1**, p. 825: `|log Λ(t)| = −log Λ(t) = log(1 + exp(−t))
≤ log(1 + exp(|t|)) ≤ log 2 + |t|`. -/
theorem proof_25_1_bound (t : ℝ) :
    |Real.log (Real.sigmoid t)| = -Real.log (Real.sigmoid t) ∧
      -Real.log (Real.sigmoid t) = Real.log (1 + Real.exp (-t)) ∧
      Real.log (1 + Real.exp (-t)) ≤ Real.log (1 + Real.exp |t|) ∧
      Real.log (1 + Real.exp |t|) ≤ Real.log 2 + |t| := by
  have hneg : Real.log (Real.sigmoid t) < 0 :=
    Real.log_neg (Real.sigmoid_pos t) (Real.sigmoid_lt_one t)
  refine ⟨abs_of_neg hneg, by rw [Real.sigmoid_def, Real.log_inv, neg_neg], ?_, ?_⟩
  · refine Real.log_le_log (by positivity) ?_
    have := Real.exp_le_exp.2 (neg_le_abs t)
    linarith
  · have h := logit_sp_le |t|
    rwa [max_eq_left (abs_nonneg t)] at h

/-- `E|log Λ(Z'β)| < ∞` when `E‖X‖ < ∞` (by `proof_25_1_bound`). -/
theorem asy_logit_integrable {k : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    {W₀ : Ω → Bool × (Fin k → ℝ)} (hW : Measurable W₀)
    (hX : ∀ i, Integrable (fun ω => (W₀ ω).2 i) P) (β : Fin k → ℝ) :
    Integrable (fun ω => Real.log (Real.sigmoid (zOf (W₀ ω) ⬝ᵥ β))) P := by
  have hdom : Integrable (fun ω => Real.log 2 + (∑ i, |(W₀ ω).2 i|) * ‖β‖) P :=
    (integrable_const _).add ((integrable_finsetSum _ fun i _ => (hX i).abs).mul_const _)
  have hm : AEStronglyMeasurable (fun ω => Real.log (Real.sigmoid (zOf (W₀ ω) ⬝ᵥ β))) P := by
    have e : (fun ω => Real.log (Real.sigmoid (zOf (W₀ ω) ⬝ᵥ β))) =
        fun ω => logitM (W₀ ω) β := funext fun ω => (lik_logitM_eq _ β).symm
    rw [e]
    exact ((logit_measurable β).log.comp hW).aestronglyMeasurable
  refine hdom.mono' hm (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨h1, h2, h3, h4⟩ := proof_25_1_bound (zOf (W₀ ω) ⬝ᵥ β)
  have h5 := asy_abs_dot_le (W₀ ω).2 β
  rw [asy_abs_zOf_dot] at h3 h4
  linarith

/-- **Theorem 25.1** (Hansen, p. 818), identification form: if (1) `(Yᵢ, Xᵢ)` are i.i.d.,
(2) `E‖X‖ < ∞`, (3') `X'δ ≠ 0` with positive probability for every `δ ≠ 0`, and (4) `B` is
compact and contains the pseudo-true value `β_logit = argmax_β ℓ_logit(β)`, then the logit MLE
over `B` is consistent, `β̂_logit →p β_logit` (Theorem 22.3 with the envelope of
`proof_25_1_bound` and identification by `eq_25_9`). -/
theorem theorem_25_1_ident {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin k → ℝ)} (hW : RandomSample P W)
    (hX : ∀ i, Integrable (fun ω => (W 0 ω).2 i) P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P (W 0) Real.sigmoid β ≤ popLik P (W 0) Real.sigmoid β₀)
    (hid : ∀ δ : Fin k → ℝ, δ ≠ 0 → P {ω | (W 0 ω).2 ⬝ᵥ δ ≠ 0} ≠ 0)
    {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) (hβ₀ : β₀ ∈ Θ) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : IsExtremumEstimator (mObjective logitM W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => β₀) := by
  obtain ⟨B, hB⟩ := hΘ.isBounded.exists_norm_le
  have hint := fun β => asy_logit_integrable (hW.measurable 0) hX β
  have hS : ∀ θ, ∫ ω, -logitM (W 0 ω) θ ∂P = -popLik P (W 0) Real.sigmoid θ := fun θ => by
    rw [integral_neg]
    simp only [lik_logitM_eq, popLik]
  refine Hansen.MEstimators.theorem_22_3 hW (ρ := fun w θ => -logitM w θ)
    (G := fun w => Real.log 2 + B * ∑ i, |w.2 i|)
    (ae_of_all _ fun w => (asy_logitM_continuous w).neg.continuousOn)
    ((integrable_const _).add ((integrable_finsetSum _ fun i _ => (hX i).abs).const_mul B))
    (fun w θ hθ => ?_) hΘ (fun θ _ => (logit_measurable θ).log.neg)
    ⟨hβ₀, fun θ _ hne => ?_⟩ (asy_min_of_max hθh)
  · rw [abs_neg]
    have h1 := logit_abs_m_le w θ
    have h2 := asy_abs_dot_le w.2 θ
    have h3 : (∑ i, |w.2 i|) * ‖θ‖ ≤ B * ∑ i, |w.2 i| := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hB θ hθ) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    linarith
  · beta_reduce
    rw [hS, hS, neg_lt_neg_iff]
    exact eq_25_9 asy_logit_strictConcave hint hid hmax hne

/-- **Theorem 25.1** (Hansen, p. 818): if (1) `(Yᵢ, Xᵢ)` are i.i.d., (2) `E‖X‖ < ∞`,
(3) `Q_logit = E[XX'Λ(X'β_logit)(1 − Λ(X'β_logit))] > 0` (the matrix existing), and (4) `B` is
compact (containing the pseudo-true `β_logit`), then `β̂_logit →p β_logit`. -/
theorem theorem_25_1 {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin k → ℝ)} (hW : RandomSample P W)
    (hX : ∀ i, Integrable (fun ω => (W 0 ω).2 i) P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P (W 0) Real.sigmoid β ≤ popLik P (W 0) Real.sigmoid β₀)
    (hQi : ∀ i j, Integrable
      (fun ω => HLogit (zOf (W 0 ω) ⬝ᵥ β₀) * ((W 0 ω).2 i * (W 0 ω).2 j)) P)
    (hQ : (qMat P (W 0) HLogit β₀).PosDef)
    {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) (hβ₀ : β₀ ∈ Θ) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : IsExtremumEstimator (mObjective logitM W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => β₀) :=
  theorem_25_1_ident hW hX hmax (fun _ hδ => pt_ident_of_Q hQi hQ hδ) hΘ hβ₀ hθh

/-- **Hansen, (25.17)**, p. 826 (P&S Theorem 5.7.6): `d log Φ(t)/dt = λ(t) = φ(t)/Φ(t)
≤ 1 + |t|` (F3 `mills_hasDerivAt_logCdf`, `mills_lower_le`). -/
theorem eq_25_17 (t : ℝ) :
    HasDerivAt (fun s => Real.log (normCDF s)) (millsLower t) t ∧ millsLower t ≤ 1 + |t| :=
  ⟨mills_hasDerivAt_logCdf t, mills_lower_le t⟩

/-- **Hansen, proof of Theorem 25.2**, p. 826: `|log Φ(t)| = −log Φ(t) ≤ log √(2π) + t²/2 +
log(1 + |t|) ≤ log √(2π) + t²/2 + |t|` (F3 `mills_neg_log_cdf_le`). -/
theorem proof_25_2_bound (t : ℝ) :
    |Real.log (normCDF t)| = -Real.log (normCDF t) ∧
      -Real.log (normCDF t) ≤ Real.log √(2 * Real.pi) + t ^ 2 / 2 + Real.log (1 + |t|) ∧
      Real.log √(2 * Real.pi) + t ^ 2 / 2 + Real.log (1 + |t|) ≤
        Real.log √(2 * Real.pi) + t ^ 2 / 2 + |t| :=
  mills_neg_log_cdf_le t

/-- **Theorem 25.2** (Hansen, p. 818), identification form: if (1) `(Yᵢ, Xᵢ)` are i.i.d.,
(2) `E‖X‖² < ∞`, (3') `X'δ ≠ 0` with positive probability for every `δ ≠ 0`, and (4) `B` is
compact and contains `β_probit = argmax_β ℓ_probit(β)`, then `β̂_probit →p β_probit`
(Theorem 22.3 with the envelope `log √(2π) + B̄²‖X‖²/2 + B̄‖X‖` of `proof_25_2_bound`). -/
theorem theorem_25_2_ident {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin k → ℝ)} (hW : RandomSample P W)
    (hX : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P (W 0) normCDF β ≤ popLik P (W 0) normCDF β₀)
    (hid : ∀ δ : Fin k → ℝ, δ ≠ 0 → P {ω | (W 0 ω).2 ⬝ᵥ δ ≠ 0} ≠ 0)
    {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) (hβ₀ : β₀ ∈ Θ) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : IsExtremumEstimator (mObjective (fun w β => Real.log (probDensity w β)) W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => β₀) := by
  obtain ⟨B, hB⟩ := hΘ.isBounded.exists_norm_le
  have hint : ∀ β, Integrable (fun ω => Real.log (normCDF (zOf (W 0 ω) ⬝ᵥ β))) P := fun β => by
    refine (example_7_9_integrable (y := fun ω => (W 0 ω).1)
      (measurable_fst.comp (hW.measurable 0)) hX β).congr (ae_of_all _ fun ω => ?_)
    simp only
    rw [lik_probitM_eq]
  have hS : ∀ θ, ∫ ω, -Real.log (probDensity (W 0 ω) θ) ∂P = -popLik P (W 0) normCDF θ :=
    fun θ => by
      rw [integral_neg]
      simp only [lik_probitM_eq, popLik]
  have hs2 : MemLp (fun ω => ∑ i, |(W 0 ω).2 i|) 2 P :=
    memLp_finsetSum _ fun i _ => (hX i).abs
  have hGi : Integrable (fun ω => Real.log √(2 * Real.pi) +
      B ^ 2 * (∑ i, |(W 0 ω).2 i|) ^ 2 / 2 + B * ∑ i, |(W 0 ω).2 i|) P :=
    ((integrable_const _).add ((hs2.integrable_sq.const_mul (B ^ 2)).div_const 2)).add
      ((hs2.integrable one_le_two).const_mul B)
  refine Hansen.MEstimators.theorem_22_3 hW (ρ := fun w θ => -Real.log (probDensity w θ))
    (G := fun w => Real.log √(2 * Real.pi) + B ^ 2 * (∑ i, |w.2 i|) ^ 2 / 2 +
      B * ∑ i, |w.2 i|)
    (ae_of_all _ fun w => (asy_probitM_continuous w).neg.continuousOn) hGi
    (fun w θ hθ => ?_) hΘ (fun θ _ => (prob_measurable θ).log.neg)
    ⟨hβ₀, fun θ _ hne => ?_⟩ (asy_min_of_max hθh)
  · rw [abs_neg, lik_probitM_eq]
    obtain ⟨h1, h2, h3⟩ := proof_25_2_bound (zOf w ⬝ᵥ θ)
    have h4 := asy_abs_dot_le w.2 θ
    rw [← asy_abs_zOf_dot w θ] at h4
    have hs0 : 0 ≤ ∑ i, |w.2 i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have h5 : (∑ i, |w.2 i|) * ‖θ‖ ≤ B * ∑ i, |w.2 i| := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hB θ hθ) hs0
    have h6 : (zOf w ⬝ᵥ θ) ^ 2 ≤ B ^ 2 * (∑ i, |w.2 i|) ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h4.trans (by linarith)) 2
    linarith
  · beta_reduce
    rw [hS, hS, neg_lt_neg_iff]
    exact eq_25_9 mills_logCdf_strictConcaveOn hint hid hmax hne

/-- **Theorem 25.2** (Hansen, p. 818): if (1) `(Yᵢ, Xᵢ)` are i.i.d., (2) `E‖X‖² < ∞`,
(3) `Q_probit = E[XX'H_probit(Z'β_probit)] > 0`, and (4) `B` is compact (containing the
pseudo-true `β_probit`), then `β̂_probit →p β_probit`. -/
theorem theorem_25_2 {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin k → ℝ)} (hW : RandomSample P W)
    (hX : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P (W 0) normCDF β ≤ popLik P (W 0) normCDF β₀)
    (hQ : (qMat P (W 0) HProbit β₀).PosDef)
    {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) (hβ₀ : β₀ ∈ Θ) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : IsExtremumEstimator (mObjective (fun w β => Real.log (probDensity w β)) W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => β₀) := by
  have hQi : ∀ i j, Integrable
      (fun ω => HProbit (zOf (W 0 ω) ⬝ᵥ β₀) * ((W 0 ω).2 i * (W 0 ω).2 j)) P := fun i j => by
    have hm : AEStronglyMeasurable (fun ω => HProbit (zOf (W 0 ω) ⬝ᵥ β₀)) P := by
      have hc : Continuous HProbit := by
        unfold HProbit
        have hl : Continuous millsLower :=
          continuous_iff_continuousAt.2 fun t => (mills_hasDerivAt_lower t).continuousAt
        exact hl.mul (continuous_id.add hl)
      have hz : Measurable fun w : Bool × (Fin k → ℝ) => zOf w ⬝ᵥ β₀ := by
        have e : (fun w : Bool × (Fin k → ℝ) => zOf w ⬝ᵥ β₀) =
            fun w => if w.1 then w.2 ⬝ᵥ β₀ else -(w.2 ⬝ᵥ β₀) := funext fun w => lik_zOf_dot w β₀
        rw [e]
        have hd : Measurable fun w : Bool × (Fin k → ℝ) => w.2 ⬝ᵥ β₀ :=
          (continuous_id.dotProduct continuous_const).measurable.comp measurable_snd
        exact Measurable.ite (measurable_fst (measurableSet_singleton true)) hd hd.neg
      exact (hc.measurable.comp (hz.comp (hW.measurable 0))).aestronglyMeasurable
    refine (ebas_integrable_mul (x := fun ω => (W 0 ω).2) hX i j).bdd_mul (c := 1) hm
      (ae_of_all _ fun ω => ?_)
    obtain ⟨h1, h2⟩ := mills_lower_factor (zOf (W 0 ω) ⬝ᵥ β₀)
    rw [Real.norm_eq_abs, abs_le]
    unfold HProbit
    constructor <;> linarith
  exact theorem_25_2_ident hW hX hmax (fun _ hδ => pt_ident_of_Q hQi hQ hδ) hΘ hβ₀ hθh

/-! ### Non-vacuity -/

/-- The fair coin. -/
noncomputable abbrev asyP : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => probCoin

/-- The coin-toss sample with an intercept, `Wₜ = (Yₜ, 1)`. -/
def asyW : ℕ → (ℕ → Bool) → Bool × (Fin 1 → ℝ) := fun t ω => (ω t, fun _ => 1)

/-- The coin-toss sample is a random sample. -/
theorem asy_randomSample : IsProbabilityMeasure asyP ∧ RandomSample asyP asyW := by
  have := prob_coin_isProbabilityMeasure
  obtain ⟨hrs, -⟩ := randomSample_coord probCoin
  have hg : Measurable fun b : Bool => (b, (fun _ => 1 : Fin 1 → ℝ)) :=
    measurable_id.prodMk measurable_const
  exact ⟨inferInstance, hrs.comp hg⟩

/-- Non-vacuity of correct specification: a fair coin `Y` with the intercept `X = 1` follows
every index model with `G(0) = 1/2` at `β₀ = 0` (`P[Y = 1 | X] = G(0) = 1/2`). -/
theorem asy_coin_cond {G : ℝ → ℝ} (hG : G 0 = 1 / 2) :
    IsCondDensity asyP (asyW 0) (Measure.dirac fun _ => 1) Measure.count
      (fun w => linkDensity G w 0) := by
  have := prob_coin_isProbabilityMeasure
  obtain ⟨-, hsf⟩ := randomSample_coord probCoin
  have hg : Measurable fun b : Bool => (b, (fun _ => 1 : Fin 1 → ℝ)) :=
    measurable_id.prodMk measurable_const
  intro g hgm
  have h1 : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have h2 : ENNReal.ofReal (1 - 1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, h1]
  have hmap : asyP.map (fun ω : ℕ → Bool => ω 0) = probCoin := (hsf 0).map_eq
  have hc : Measurable fun b : Bool => g (b, fun _ => 1) := hgm.comp hg
  rw [show (∫⁻ ω, g (asyW 0 ω) ∂asyP) = ∫⁻ b, g (b, fun _ => 1) ∂(asyP.map fun ω => ω 0) from
    (lintegral_map hc (measurable_pi_apply 0)).symm, hmap, lintegral_dirac,
    probCoin, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, lintegral_fintype]
  simp only [linkDensity, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true,
    Measure.count_singleton, mul_one, smul_eq_mul, dotProduct_zero, hG, h1, h2]

/-- In the coin model, `Q(0) = E[XX'H(0)] = H(0)` (a `1 × 1` matrix), positive definite when
`H(0) > 0`. -/
theorem asy_coin_Q {H : ℝ → ℝ} (hH : 0 < H 0) :
    (qMat asyP (asyW 0) H 0).PosDef ∧
      ∀ i j, Integrable (fun ω => H (zOf (asyW 0 ω) ⬝ᵥ 0) * ((asyW 0 ω).2 i * (asyW 0 ω).2 j))
        asyP := by
  have := asy_randomSample.1
  have hq : qMat asyP (asyW 0) H 0 = Matrix.of fun _ _ => H 0 := by
    ext i j
    simp [qMat, asyW]
  refine ⟨?_, fun i j => by simp [asyW]⟩
  rw [hq, posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Subsingleton.elim i j], fun x hx => ?_⟩
  have hx0 : x 0 ≠ 0 := fun h => hx (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  simp only [star_trivial, dotProduct, mulVec, of_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  have : 0 < x 0 * x 0 := mul_self_pos.2 hx0
  nlinarith

/-- A measurable maximiser of a continuous objective over the compact `[−1, 1]` exists for the
coin-toss sample (F6 `lemma_7_1`). -/
theorem asy_coin_estimator {m : Bool × (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ}
    (hmc : ∀ w, Continuous (m w)) (hmm : ∀ θ, Measurable fun w => m w θ) :
    ∃ θh : ℕ → (ℕ → Bool) → (Fin 1 → ℝ), (∀ n, Measurable (θh n)) ∧
      IsExtremumEstimator (mObjective m asyW) (closedBall 0 1) θh := by
  have hW := asy_randomSample.2
  have hex : ∀ n, ∃ θh : (ℕ → Bool) → (Fin 1 → ℝ), Measurable θh ∧
      ∀ ω, θh ω ∈ closedBall (0 : Fin 1 → ℝ) 1 ∧
        IsMaxOn (mObjective m asyW n ω) (closedBall 0 1) (θh ω) := fun n =>
    lemma_7_1 (isCompact_closedBall 0 1) ⟨0, mem_closedBall_self zero_le_one⟩
      (fun ω => (continuous_const.mul (continuous_finsetSum _ fun t _ =>
        hmc (asyW t ω))).continuousOn)
      (fun θ _ => measurable_const.mul (Finset.measurable_sum _ fun t _ =>
        (hmm θ).comp (hW.measurable t)))
  choose θh hθm hθh using hex
  exact ⟨θh, hθm, hθh⟩

/-- Non-vacuity of **Theorem 25.1**: i.i.d. fair coin tosses with an intercept, `B = [−1, 1]`;
`β_logit = 0` (correct specification, `eq_25_8_logit`), `Q_logit = 1/4 > 0`, a measurable logit
MLE exists, and it is consistent. -/
theorem theorem_25_1_instance : ∃ θh : ℕ → (ℕ → Bool) → (Fin 1 → ℝ),
    (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator (mObjective logitM asyW) (closedBall 0 1) θh ∧
      TendstoInMeasure asyP θh atTop (fun _ => 0) := by
  obtain ⟨hP, hW⟩ := asy_randomSample
  obtain ⟨θh, hθm, hθh⟩ := asy_coin_estimator asy_logitM_continuous
    (fun θ => (logit_measurable θ).log)
  have hmax := eq_25_8_logit (hW.measurable 0) (asy_coin_cond (G := Real.sigmoid)
    (by rw [Real.sigmoid_zero]; norm_num)) (fun i => memLp_const 1)
  obtain ⟨hQ, hQi⟩ := asy_coin_Q (H := HLogit) (lik_logit_h 0).2.2.2.1
  exact ⟨θh, hθm, hθh, theorem_25_1 hW (fun i => integrable_const 1) hmax hQi hQ
    (isCompact_closedBall 0 1) (mem_closedBall_self zero_le_one) hθh⟩

/-- Non-vacuity of **Theorem 25.2**: i.i.d. fair coin tosses with an intercept, `B = [−1, 1]`;
`β_probit = 0` (`eq_25_8_probit`, `Φ(0) = 1/2`), `Q_probit = λ(0)² > 0`, a measurable probit
MLE exists, and it is consistent. -/
theorem theorem_25_2_instance : ∃ θh : ℕ → (ℕ → Bool) → (Fin 1 → ℝ),
    (∀ n, Measurable (θh n)) ∧
      IsExtremumEstimator (mObjective (fun w β => Real.log (probDensity w β)) asyW)
        (closedBall 0 1) θh ∧
      TendstoInMeasure asyP θh atTop (fun _ => 0) := by
  obtain ⟨hP, hW⟩ := asy_randomSample
  obtain ⟨θh, hθm, hθh⟩ := asy_coin_estimator asy_probitM_continuous
    (fun θ => (prob_measurable θ).log)
  have hmax := eq_25_8_probit (hW.measurable 0) (asy_coin_cond (G := normCDF) ncdf_zero)
    (fun i => memLp_const 1)
  obtain ⟨hQ, -⟩ := asy_coin_Q (H := HProbit) (lik_probit_h 0).2.2.2.1
  exact ⟨θh, hθm, hθh, theorem_25_2 hW (fun i => memLp_const 1) hmax hQ
    (isCompact_closedBall 0 1) (mem_closedBall_self zero_le_one) hθh⟩

end Hansen.BinaryChoice
