/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANBinaryChoice.Variance
import HANMEstimators.Normality

/-!
# Asymptotic normality of logit and probit estimation (Hansen, §25.7 and §25.14,
pp. 818–819, 826)

Theorems 25.3 and 25.4: `√n(β̂ − β) →d N(0, Q⁻¹ΩQ⁻¹)` for the logit and probit maximum
likelihood estimators, misspecification-robust (pseudo-true `β`), by Hansen's Theorem 22.4
(`Hansen.MEstimators.theorem_22_4`, the smooth form of F6) with `ρ = −log G(Z'β)`; and the
population first-order condition of Exercise 25.8 by Hansen's (22.3).

* `norm_logitL_continuous`, `norm_logitL_le` (`‖x'·‖ ≤ Σ|xᵢ|`); `norm_logit_negjac`,
  `norm_logit_score_mul`: the logit Hessian and score products are `H_logit(Z'β)XX'` and
  `h_logit(Z'β)²XX'`.
* `probDm`, `probD2`: the probit score `h ↦ s(w; β)'h` and Hessian rows as continuous linear
  maps (Hayashi's factors `probScoreFac`, `probHessFac`); `norm_prob_hasFDerivAt`,
  `norm_prob_hasFDerivAt2`, `norm_prob_negjac` (`H_probit(Z'β)XX'`), `norm_prob_score_mul`
  (`λ(Z'β)²XX'`), `norm_probScore_abs_le` (`|λ| ≤ 1 + |t|`).
* `theorem_25_3`: logit, `V_logit = Q_logit⁻¹Ω_logit Q_logit⁻¹` with `Ω_logit` as in (25.12);
  `theorem_25_4`: probit, `V_probit = Q_probit⁻¹Ω_probit Q_probit⁻¹` with (25.13).
* `exercise_25_8_logit`, `exercise_25_8_probit`: `E[Zh(Z'β₀)] = 0` at the pseudo-true value.
* Non-vacuity: `theorem_25_3_instance`, `theorem_25_4_instance` (fair coin with an intercept,
  `B = [−1, 1]`, `V = Q⁻¹ = 4` and `V = λ(0)⁻²`).

Departures: Hansen's Assumption 4 of Theorem 22.4 is replaced by the smooth sufficient
conditions of `Hansen.MEstimators.theorem_22_4` (Hessian entries continuous and dominated near
`β`), which are verified here; `theorem_25_3` needs only `E‖X‖² < ∞` (the text assumes
`E‖X‖⁴ < ∞`, which implies it); `theorem_25_4` uses `E‖X‖⁴ < ∞`, as in the text, for
`E‖Zλ(Z'β)‖² < ∞` (with the corrected bound `proof_25_4_moment`).
-/

namespace Hansen.BinaryChoice

open MeasureTheory Filter Topology Set Matrix Metric ProbabilityTheory
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators Econometrics.Asymptotics
open Hayashi.MaximumLikelihoodExamples Hayashi.ExtremumEstimators Miao.StructuralEstimation

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Linear functionals -/

/-- `x'h = Σᵢ xᵢhᵢ` as a sum of coordinate projections. -/
theorem norm_logitL_eq_sum {k : ℕ} (x : Fin k → ℝ) :
    logitL x = ∑ i, x i • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.ext fun h => by simp [logitL_apply, dotProduct]

/-- `x ↦ x'·` is continuous. -/
theorem norm_logitL_continuous {k : ℕ} : Continuous fun x : Fin k → ℝ => logitL x := by
  have e : (fun x : Fin k → ℝ => logitL x) =
      fun x => ∑ i, x i • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ) :=
    funext norm_logitL_eq_sum
  rw [e]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

/-- `‖x'·‖ ≤ Σᵢ|xᵢ|` (operator norm for the sup norm). -/
theorem norm_logitL_le {k : ℕ} (x : Fin k → ℝ) : ‖logitL x‖ ≤ ∑ i, |x i| :=
  ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _) fun h => by
    rw [logitL_apply, Real.norm_eq_abs]
    exact asy_abs_dot_le x h

/-- `w ↦ Z'β` is measurable. -/
theorem norm_zOf_dot_measurable {k : ℕ} (β : Fin k → ℝ) :
    Measurable fun w : Bool × (Fin k → ℝ) => zOf w ⬝ᵥ β := by
  have e : (fun w : Bool × (Fin k → ℝ) => zOf w ⬝ᵥ β) =
      fun w => if w.1 then w.2 ⬝ᵥ β else -(w.2 ⬝ᵥ β) := funext fun w => lik_zOf_dot w β
  rw [e]
  have hd : Measurable fun w : Bool × (Fin k → ℝ) => w.2 ⬝ᵥ β :=
    (continuous_id.dotProduct continuous_const).measurable.comp measurable_snd
  exact Measurable.ite (measurable_fst (measurableSet_singleton true)) hd hd.neg

/-- `‖β‖ ≤ ‖β₀‖ + r` on the ball `B(β₀, r)`. -/
theorem norm_ball_le {k : ℕ} {β₀ θ : Fin k → ℝ} {r : ℝ} (hθ : θ ∈ ball β₀ r) :
    ‖θ‖ ≤ ‖β₀‖ + r := by
  have h := mem_ball_iff_norm.1 hθ
  have := norm_le_insert' θ β₀
  linarith

/-- `H_logit` is continuous. -/
theorem norm_HLogit_continuous : Continuous HLogit :=
  continuous_sigmoid.mul (continuous_const.sub continuous_sigmoid)

/-- `H_probit` is continuous. -/
theorem norm_HProbit_continuous : Continuous HProbit := by
  have hl : Continuous millsLower :=
    continuous_iff_continuousAt.2 fun t => (mills_hasDerivAt_lower t).continuousAt
  exact hl.mul (continuous_id.add hl)

/-! ### Logit -/

/-- The logit Hessian of `−log Λ(Z'β)`: `H_logit(Z'β)xᵢxⱼ`. -/
theorem norm_logit_negjac {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i j : Fin k) :
    gm_jacobian (fun i => -logitD2 w θ i) i j = HLogit (zOf w ⬝ᵥ θ) * (w.2 i * w.2 j) := by
  change -(gm_jacobian (logitD2 w θ) i j) = _
  rw [logit_jac, (eq_25_10 (0 : Measure Unit) (fun _ => w) θ).1 w]
  ring

/-- The logit score products: `sᵢsⱼ = h_logit(Z'β)²xᵢxⱼ`. -/
theorem norm_logit_score_mul {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i j : Fin k) :
    (-logitDm w θ) (Pi.single i 1) * (-logitDm w θ) (Pi.single j 1) =
      hLogit (zOf w ⬝ᵥ θ) ^ 2 * (w.2 i * w.2 j) := by
  change (-(logitDm w θ (Pi.single i 1))) * (-(logitDm w θ (Pi.single j 1))) = _
  rw [logit_score, logit_score, (eq_25_14_logit w θ).2.2]
  ring

/-- The logit score coordinates: `s(w; β)ᵢ = h_logit(Z'β)Zᵢ`. -/
theorem norm_logit_score_z {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i : Fin k) :
    logitDm w θ (Pi.single i 1) = hLogit (zOf w ⬝ᵥ θ) * zOf w i := by
  rw [logit_score]
  obtain ⟨y, x⟩ := w
  cases y
  · simp only [zOf, Bool.false_eq_true, ↓reduceIte, neg_dotProduct, hLogit, Real.sigmoid_neg,
      Bool.toNat_false, Nat.cast_zero, Pi.neg_apply]
    ring
  · simp [zOf, hLogit]

/-- The logit score is measurable as a continuous-linear-map-valued function of the data. -/
theorem norm_logitDm_aesm {k : ℕ} {P : Measure Ω} {W₀ : Ω → Bool × (Fin k → ℝ)}
    (hW : Measurable W₀) (θ : Fin k → ℝ) :
    AEStronglyMeasurable (fun ω => -logitDm (W₀ ω) θ) P := by
  have hc : Continuous fun x : Fin k → ℝ => Real.sigmoid (x ⬝ᵥ θ) :=
    continuous_sigmoid.comp (continuous_id.dotProduct continuous_const)
  have hcm : Measurable fun w : Bool × (Fin k → ℝ) =>
      ((w.1.toNat : ℝ) - Real.sigmoid (w.2 ⬝ᵥ θ)) :=
    ((measurable_of_countable fun b : Bool => (b.toNat : ℝ)).comp measurable_fst).sub
      (hc.measurable.comp measurable_snd)
  have h1 : AEStronglyMeasurable (fun ω => ((W₀ ω).1.toNat : ℝ) -
      Real.sigmoid ((W₀ ω).2 ⬝ᵥ θ)) P := (hcm.comp hW).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun ω => logitL (W₀ ω).2) P :=
    norm_logitL_continuous.comp_aestronglyMeasurable
      (measurable_snd.comp hW).aestronglyMeasurable
  exact (h1.smul h2).neg

/-- **Theorem 25.3** (Hansen, p. 819): if the conditions of Theorem 25.1 hold with
`E‖X‖² < ∞` (implied by the text's `E‖X‖⁴ < ∞`) and `β_logit` is in the interior of `B`, then
`√n(β̂_logit − β_logit) →d N(0, V_logit)`, `V_logit = Q_logit⁻¹Ω_logit Q_logit⁻¹`, with
`Q_logit = E[XX'Λ(1 − Λ)]` (25.10) and `Ω_logit = E[XX'(Y − Λ(X'β))²]` (25.12) (Theorem 22.4
with `ψ = −Zh_logit(Z'β)`, `|h_logit| ≤ 1`, `|H_logit| ≤ 1`). -/
theorem theorem_25_3 {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin k → ℝ)} (hW : RandomSample P W)
    (hX : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P (W 0) Real.sigmoid β ≤ popLik P (W 0) Real.sigmoid β₀)
    (hQ : (qMat P (W 0) HLogit β₀).PosDef)
    {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) {r : ℝ} (hr : 0 < r) (hball : ball β₀ r ⊆ Θ)
    {θh : ℕ → Ω → (Fin k → ℝ)} (hθh : IsExtremumEstimator (mObjective logitM W) Θ θh)
    (hθm : ∀ n, Measurable (θh n)) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - β₀)))
      atTop id (fun _ => P) (multivariateGaussian 0 ((qMat P (W 0) HLogit β₀)⁻¹ *
        omegaMat P (W 0) hLogit β₀ * (qMat P (W 0) HLogit β₀)⁻¹)) := by
  have hW0 := hW.measurable 0
  have hβ₀ : β₀ ∈ Θ := hball (mem_ball_self hr)
  have hX1 : ∀ i, Integrable (fun ω => (W 0 ω).2 i) P := fun i => (hX i).integrable one_le_two
  have hQi : ∀ i j, Integrable
      (fun ω => HLogit (zOf (W 0 ω) ⬝ᵥ β₀) * ((W 0 ω).2 i * (W 0 ω).2 j)) P := fun i j =>
    (ebas_integrable_mul (x := fun ω => (W 0 ω).2) hX i j).bdd_mul (c := 1)
      ((norm_HLogit_continuous.measurable.comp
        ((norm_zOf_dot_measurable β₀).comp hW0)).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact (proof_25_3_bound _).2)
  have hcons := theorem_25_1 hW hX1 hmax hQi hQ hΘ hβ₀ hθh
  have hS : ∀ θ, ∫ ω, -logitM (W 0 ω) θ ∂P = -popLik P (W 0) Real.sigmoid θ := fun θ => by
    rw [integral_neg]
    simp only [lik_logitM_eq, popLik]
  have hJ : gm_popJac P W (fun w θ i => -logitD2 w θ i) β₀ = qMat P (W 0) HLogit β₀ := by
    ext i j
    simp only [gm_popJac, qMat, of_apply]
    congr 1
    funext ω
    exact norm_logit_negjac _ _ i j
  have hC : gm_covMat P W (fun x i => (-logitDm x β₀) (Pi.single i 1)) =
      omegaMat P (W 0) hLogit β₀ := by
    ext i j
    simp only [gm_covMat, omegaMat, of_apply]
    congr 1
    funext ω
    exact norm_logit_score_mul _ _ i j
  have hdi : Integrable (fun ω => logitDom (W 0 ω)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (ebas_integrable_mul (x := fun ω => (W 0 ω).2) hX i j).abs
  have hL2 : ∀ i, MemLp (fun ω => (-logitDm (W 0 ω) β₀) (Pi.single i 1)) 2 P := fun i => by
    refine (hX i).of_le (((measurable_pi_apply i).comp
      ((logit_score_measurable β₀).comp hW0)).neg.aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    change ‖-(logitDm (W 0 ω) β₀ (Pi.single i 1))‖ ≤ _
    rw [norm_neg, logit_score, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (logit_abs_resid_le _ _)
  have key := Hansen.MEstimators.theorem_22_4 hW (asy_min_of_max hθh) hθm hcons
    (fun θ _ => by rw [hS, hS, neg_le_neg_iff]; exact hmax θ) hr hball
    (Dρ := fun w θ => -logitDm w θ) (D2ρ := fun w θ i => -logitD2 w θ i)
    (fun x θ _ => (eq_8_1_7 x θ).neg) (fun x θ _ i => (eq_8_1_8 x θ i).neg)
    (fun θ _ => ((asy_logit_integrable hW0 hX1 θ).neg).congr (ae_of_all _ fun ω => by
      simp only [Pi.neg_apply, lik_logitM_eq]))
    (norm_logitDm_aesm hW0 β₀) (b := fun ω => ∑ i, |(W 0 ω).2 i|)
    (integrable_finsetSum _ fun i _ => (hX1 i).abs)
    (fun ω θ _ => by
      change ‖-(((((W 0 ω).1.toNat : ℝ) - Real.sigmoid ((W 0 ω).2 ⬝ᵥ θ))) •
        logitL (W 0 ω).2)‖ ≤ _
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (logit_abs_resid_le _ _)).trans
        (norm_logitL_le _))
    (ρ₀ := r / 2) (by linarith) (by linarith)
    (fun x i j => by
      simp only [norm_logit_negjac]
      exact ((norm_HLogit_continuous.comp (continuous_const.dotProduct continuous_id)).mul
        continuous_const).continuousOn)
    (fun θ _ i j => by
      simp only [norm_logit_negjac]
      exact (norm_HLogit_continuous.measurable.comp (norm_zOf_dot_measurable θ)).mul
        (((measurable_pi_apply i).comp measurable_snd).mul
          ((measurable_pi_apply j).comp measurable_snd)))
    (d := logitDom) hdi
    (fun x θ _ i j => by
      change |-(gm_jacobian (logitD2 x θ) i j)| ≤ _
      rw [abs_neg]
      exact logit_dom x θ i j)
    (Measurable.of_eval fun i => ((measurable_pi_apply i).comp (logit_score_measurable β₀)).neg)
    hL2 (by rw [hJ]; exact hQ)
  rwa [hJ, hC] at key

/-! ### Probit -/

/-- The probit score `h ↦ s(w; β)'h`, `s = [(y − Φ)φ/(Φ(1 − Φ))](x'β)·x` (Hayashi (7.3.21)). -/
noncomputable def probDm {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) :
    (Fin k → ℝ) →L[ℝ] ℝ :=
  probScoreFac w.1 (w.2 ⬝ᵥ θ) • logitL w.2

/-- Row `i` of the probit Hessian, `h ↦ {braces}(x'β) xᵢ x'h` (Hayashi (7.3.22)). -/
noncomputable def probD2 {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i : Fin k) :
    (Fin k → ℝ) →L[ℝ] ℝ :=
  (probHessFac w.1 (w.2 ⬝ᵥ θ) * w.2 i) • logitL w.2

/-- The probit log density has Fréchet derivative `probDm`. -/
theorem norm_prob_hasFDerivAt {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) :
    HasFDerivAt (fun θ => Real.log (probDensity w θ)) (probDm w θ) θ := by
  have h := (prob_hasDerivAt_log w.1 (logitL w.2 θ)).comp_hasFDerivAt θ
    (logitL w.2).hasFDerivAt
  convert h using 1
  · funext θ'
    obtain ⟨y, x⟩ := w
    cases y <;> simp [probDensity, logitL_apply]
  · rfl

/-- The score coordinates of the probit model: `sᵢ = {score factor}(x'β)xᵢ`. -/
theorem norm_prob_score {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i : Fin k) :
    probDm w θ (Pi.single i 1) = probScoreFac w.1 (w.2 ⬝ᵥ θ) * w.2 i := by
  simp [probDm, logitL_single]

/-- The probit score coordinates have Fréchet derivative `probD2`. -/
theorem norm_prob_hasFDerivAt2 {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i : Fin k) :
    HasFDerivAt (fun θ' => probDm w θ' (Pi.single i 1)) (probD2 w θ i) θ := by
  have hg : HasDerivAt (fun v => probScoreFac w.1 v * w.2 i)
      (probHessFac w.1 (logitL w.2 θ) * w.2 i) (logitL w.2 θ) :=
    (prob_hasDerivAt_scoreFac _ _).mul_const _
  have h := hg.comp_hasFDerivAt θ (logitL w.2).hasFDerivAt
  convert h using 1
  · funext θ'
    simp only [norm_prob_score, Function.comp_apply, logitL_apply]
  · rfl

/-- The probit Hessian of `−log Φ(Z'β)`: `H_probit(Z'β)xᵢxⱼ`. -/
theorem norm_prob_negjac {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i j : Fin k) :
    gm_jacobian (fun i => -probD2 w θ i) i j = HProbit (zOf w ⬝ᵥ θ) * (w.2 i * w.2 j) := by
  change -((probHessFac w.1 (w.2 ⬝ᵥ θ) * w.2 i) * logitL w.2 (Pi.single j 1)) = _
  rw [logitL_single, var_probHess_eq]
  ring

/-- The probit score products: `sᵢsⱼ = λ(Z'β)²xᵢxⱼ`. -/
theorem norm_prob_score_mul {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i j : Fin k) :
    (-probDm w θ) (Pi.single i 1) * (-probDm w θ) (Pi.single j 1) =
      millsLower (zOf w ⬝ᵥ θ) ^ 2 * (w.2 i * w.2 j) := by
  change (-(probDm w θ (Pi.single i 1))) * (-(probDm w θ (Pi.single j 1))) = _
  rw [norm_prob_score, norm_prob_score, var_probScore_eq, var_probScore_eq]
  have := lik_zOf_mul w i j
  linear_combination (millsLower (zOf w ⬝ᵥ θ)) ^ 2 * this

/-- `|{score factor}(y, t)| = λ(±t) ≤ 1 + |t|` ((25.17)). -/
theorem norm_probScore_abs_le (y : Bool) (t : ℝ) : |probScoreFac y t| ≤ 1 + |t| := by
  cases y
  · rw [prob_scoreFac_false, abs_neg, abs_of_pos (ncdf_millsUpper_pos t), ncdf_millsUpper_eq]
    have := mills_lower_le (-t)
    rwa [abs_neg] at this
  · rw [prob_scoreFac_true, abs_of_pos (ncdf_millsLower_pos t)]
    exact mills_lower_le t

/-- The probit score factor is measurable in the data. -/
theorem norm_probScore_measurable {k : ℕ} (θ : Fin k → ℝ) :
    Measurable fun w : Bool × (Fin k → ℝ) => probScoreFac w.1 (w.2 ⬝ᵥ θ) := by
  have hl : Continuous millsLower :=
    continuous_iff_continuousAt.2 fun t => (mills_hasDerivAt_lower t).continuousAt
  have e : (fun w : Bool × (Fin k → ℝ) => probScoreFac w.1 (w.2 ⬝ᵥ θ)) =
      fun w => if w.1 then millsLower (w.2 ⬝ᵥ θ) else -millsLower (-(w.2 ⬝ᵥ θ)) := by
    funext w
    cases w.1
    · simp [prob_scoreFac_false, ncdf_millsUpper_eq]
    · simp [prob_scoreFac_true]
  rw [e]
  have hd : Measurable fun w : Bool × (Fin k → ℝ) => w.2 ⬝ᵥ θ :=
    (continuous_id.dotProduct continuous_const).measurable.comp measurable_snd
  exact Measurable.ite (measurable_fst (measurableSet_singleton true)) (hl.measurable.comp hd)
    (hl.measurable.comp hd.neg).neg

/-- **Theorem 25.4** (Hansen, p. 819): if the conditions of Theorem 25.2 hold plus
`E‖X‖⁴ < ∞` and `β_probit` is in the interior of `B`, then
`√n(β̂_probit − β_probit) →d N(0, V_probit)`, `V_probit = Q_probit⁻¹Ω_probit Q_probit⁻¹`, with
`Q_probit = E[XX'H_probit(Z'β)]` (25.11) and `Ω_probit = E[XX'λ(Z'β)²]` (25.13) (Theorem 22.4,
with (25.17) for the score and `|H_probit| ≤ 1` for the Hessian). -/
theorem theorem_25_4 {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin k → ℝ)} (hW : RandomSample P W)
    (hX4 : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 4 P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P (W 0) normCDF β ≤ popLik P (W 0) normCDF β₀)
    (hQ : (qMat P (W 0) HProbit β₀).PosDef)
    {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) {r : ℝ} (hr : 0 < r) (hball : ball β₀ r ⊆ Θ)
    {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : IsExtremumEstimator (mObjective (fun w β => Real.log (probDensity w β)) W) Θ θh)
    (hθm : ∀ n, Measurable (θh n)) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - β₀)))
      atTop id (fun _ => P) (multivariateGaussian 0 ((qMat P (W 0) HProbit β₀)⁻¹ *
        omegaMat P (W 0) millsLower β₀ * (qMat P (W 0) HProbit β₀)⁻¹)) := by
  have hW0 := hW.measurable 0
  have hβ₀ : β₀ ∈ Θ := hball (mem_ball_self hr)
  have hX : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P := fun i =>
    (hX4 i).mono_exponent (by norm_num)
  have hcons := theorem_25_2 hW hX hmax hQ hΘ hβ₀ hθh
  have hS : ∀ θ, ∫ ω, -Real.log (probDensity (W 0 ω) θ) ∂P = -popLik P (W 0) normCDF θ :=
    fun θ => by
      rw [integral_neg]
      simp only [lik_probitM_eq, popLik]
  have hJ : gm_popJac P W (fun w θ i => -probD2 w θ i) β₀ = qMat P (W 0) HProbit β₀ := by
    ext i j
    simp only [gm_popJac, qMat, of_apply]
    congr 1
    funext ω
    exact norm_prob_negjac _ _ i j
  have hC : gm_covMat P W (fun x i => (-probDm x β₀) (Pi.single i 1)) =
      omegaMat P (W 0) millsLower β₀ := by
    ext i j
    simp only [gm_covMat, omegaMat, of_apply]
    congr 1
    funext ω
    exact norm_prob_score_mul _ _ i j
  set s : Ω → ℝ := fun ω => ∑ i, |(W 0 ω).2 i| with hs
  have hs2 : MemLp s 2 P := memLp_finsetSum _ fun i _ => (hX i).abs
  have hs4 : MemLp s 4 P := memLp_finsetSum _ fun i _ => (hX4 i).abs
  have hs4i : Integrable (fun ω => s ω ^ 4) P := by
    have h := hs4.integrable_norm_pow (p := 4) (by norm_num)
    refine h.congr (ae_of_all _ fun ω => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  have hdi : Integrable (fun ω => logitDom (W 0 ω)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (ebas_integrable_mul (x := fun ω => (W 0 ω).2) hX i j).abs
  have hxi_le : ∀ ω i, |(W 0 ω).2 i| ≤ s ω := fun ω i =>
    Finset.single_le_sum (f := fun i => |(W 0 ω).2 i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
  have hscore_m : ∀ i, AEStronglyMeasurable
      (fun ω => (-probDm (W 0 ω) β₀) (Pi.single i 1)) P := fun i => by
    have e : (fun ω => (-probDm (W 0 ω) β₀) (Pi.single i 1)) =
        fun ω => -(probScoreFac (W 0 ω).1 ((W 0 ω).2 ⬝ᵥ β₀) * (W 0 ω).2 i) := by
      funext ω
      change -(probDm (W 0 ω) β₀ (Pi.single i 1)) = _
      rw [norm_prob_score]
    rw [e]
    exact (((norm_probScore_measurable β₀).mul
      ((measurable_pi_apply i).comp measurable_snd)).neg.comp hW0).aestronglyMeasurable
  have hL2 : ∀ i, MemLp (fun ω => (-probDm (W 0 ω) β₀) (Pi.single i 1)) 2 P := fun i => by
    refine (memLp_two_iff_integrable_sq (hscore_m i)).2 ?_
    refine ((hs2.integrable_sq.const_mul 2).add (hs4i.const_mul (2 * ‖β₀‖ ^ 2))).mono'
      ((hscore_m i).pow 2) (ae_of_all _ fun ω => ?_)
    change ‖(-(probDm (W 0 ω) β₀ (Pi.single i 1))) ^ 2‖ ≤ _
    rw [norm_prob_score, Real.norm_eq_abs, neg_sq, abs_of_nonneg (sq_nonneg _), mul_pow]
    have ha : |(W 0 ω).2 ⬝ᵥ β₀| ≤ ‖β₀‖ * s ω := by
      rw [mul_comm]
      exact asy_abs_dot_le _ β₀
    have hm := proof_25_4_moment (n := s ω) ha
    have h1 : probScoreFac (W 0 ω).1 ((W 0 ω).2 ⬝ᵥ β₀) ^ 2 ≤
        (1 + |(W 0 ω).2 ⬝ᵥ β₀|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_probScore_abs_le _ _) 2
    have h2 : (W 0 ω).2 i ^ 2 ≤ s ω ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hxi_le ω i) 2
    have h3 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    simp only [Pi.add_apply]
    nlinarith
  have hb : ∀ ω, ∀ θ ∈ ball β₀ r, ‖-probDm (W 0 ω) θ‖ ≤ s ω + (‖β₀‖ + r) * s ω ^ 2 := by
    intro ω θ hθ
    rw [norm_neg, probDm, norm_smul, Real.norm_eq_abs]
    have h1 := norm_probScore_abs_le (W 0 ω).1 ((W 0 ω).2 ⬝ᵥ θ)
    have h2 := asy_abs_dot_le (W 0 ω).2 θ
    have h3 := norm_ball_le hθ
    have h4 := norm_logitL_le (W 0 ω).2
    have hs0 : 0 ≤ s ω := Finset.sum_nonneg fun i _ => abs_nonneg _
    have h5 : |(W 0 ω).2 ⬝ᵥ θ| ≤ s ω * (‖β₀‖ + r) :=
      h2.trans (mul_le_mul_of_nonneg_left h3 hs0)
    calc |probScoreFac (W 0 ω).1 ((W 0 ω).2 ⬝ᵥ θ)| * ‖logitL (W 0 ω).2‖
        ≤ (1 + s ω * (‖β₀‖ + r)) * s ω :=
          mul_le_mul (h1.trans (by linarith)) h4 (norm_nonneg _) (by positivity)
      _ = s ω + (‖β₀‖ + r) * s ω ^ 2 := by ring
  have hDm : AEStronglyMeasurable (fun ω => -probDm (W 0 ω) β₀) P := by
    have h1 : AEStronglyMeasurable (fun ω => probScoreFac (W 0 ω).1 ((W 0 ω).2 ⬝ᵥ β₀)) P :=
      ((norm_probScore_measurable β₀).comp hW0).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun ω => logitL (W 0 ω).2) P :=
      norm_logitL_continuous.comp_aestronglyMeasurable
        (measurable_snd.comp hW0).aestronglyMeasurable
    exact (h1.smul h2).neg
  have key := Hansen.MEstimators.theorem_22_4 hW (asy_min_of_max hθh) hθm hcons
    (fun θ _ => by rw [hS, hS, neg_le_neg_iff]; exact hmax θ) hr hball
    (Dρ := fun w θ => -probDm w θ) (D2ρ := fun w θ i => -probD2 w θ i)
    (fun x θ _ => (norm_prob_hasFDerivAt x θ).neg)
    (fun x θ _ i => (norm_prob_hasFDerivAt2 x θ i).neg)
    (fun θ _ => (example_7_9_integrable (y := fun ω => (W 0 ω).1)
      (measurable_fst.comp hW0) hX θ).neg) hDm
    (b := fun ω => s ω + (‖β₀‖ + r) * s ω ^ 2)
    ((hs2.integrable one_le_two).add (hs2.integrable_sq.const_mul _)) hb
    (ρ₀ := r / 2) (by linarith) (by linarith)
    (fun x i j => by
      simp only [norm_prob_negjac]
      exact ((norm_HProbit_continuous.comp (continuous_const.dotProduct continuous_id)).mul
        continuous_const).continuousOn)
    (fun θ _ i j => by
      simp only [norm_prob_negjac]
      exact (norm_HProbit_continuous.measurable.comp (norm_zOf_dot_measurable θ)).mul
        (((measurable_pi_apply i).comp measurable_snd).mul
          ((measurable_pi_apply j).comp measurable_snd)))
    (d := logitDom) hdi
    (fun x θ _ i j => by
      rw [norm_prob_negjac, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (proof_25_4_bound _).1).trans ?_
      refine (Finset.single_le_sum (f := fun j => |x.2 i * x.2 j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)).trans ?_
      exact Finset.single_le_sum (f := fun i => ∑ j, |x.2 i * x.2 j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
    (Measurable.of_eval fun i => by
      have e : (fun x : Bool × (Fin k → ℝ) => (-probDm x β₀) (Pi.single i 1)) =
          fun x => -(probScoreFac x.1 (x.2 ⬝ᵥ β₀) * x.2 i) := by
        funext x
        change -(probDm x β₀ (Pi.single i 1)) = _
        rw [norm_prob_score]
      rw [e]
      exact ((norm_probScore_measurable β₀).mul
        ((measurable_pi_apply i).comp measurable_snd)).neg)
    hL2 (by rw [hJ]; exact hQ)
  rwa [hJ, hC] at key

/-! ### Exercise 25.8: the population first-order condition -/

/-- **Hansen, Exercise 25.8**, p. 827, for the logit model: at the pseudo-true value (a maximiser
of `ℓ_logit` over `ℝᵏ`, `E‖X‖ < ∞`), the first-order condition of (25.8) is
`E[Zh_logit(Z'β₀)] = E[X(Y − Λ(X'β₀))] = 0` (Hansen's (22.3), differentiating under the
integral with the bound `‖Zh_logit‖ ≤ Σ|Xᵢ|`). -/
theorem exercise_25_8_logit {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W₀ : Ω → Bool × (Fin k → ℝ)} (hW : Measurable W₀)
    (hX : ∀ i, Integrable (fun ω => (W₀ ω).2 i) P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P W₀ Real.sigmoid β ≤ popLik P W₀ Real.sigmoid β₀) (i : Fin k) :
    ∫ ω, hLogit (zOf (W₀ ω) ⬝ᵥ β₀) * zOf (W₀ ω) i ∂P = 0 := by
  have hS : ∀ θ, ∫ ω, -logitM (W₀ ω) θ ∂P = -popLik P W₀ Real.sigmoid θ := fun θ => by
    rw [integral_neg]
    simp only [lik_logitM_eq, popLik]
  have h := Hansen.MEstimators.eq_22_3 (W₀ := W₀) (ρ := fun w θ => -logitM w θ)
    (Dρ := fun w θ => -logitDm w θ) (θ₀ := β₀) one_pos
    (fun θ _ => ((asy_logit_integrable hW hX θ).neg).congr (ae_of_all _ fun ω => by
      simp only [Pi.neg_apply, lik_logitM_eq]))
    (norm_logitDm_aesm hW β₀) (b := fun ω => ∑ i, |(W₀ ω).2 i|)
    (integrable_finsetSum _ fun i _ => (hX i).abs)
    (fun ω θ _ => by
      change ‖-(((((W₀ ω).1.toNat : ℝ) - Real.sigmoid ((W₀ ω).2 ⬝ᵥ θ))) •
        logitL (W₀ ω).2)‖ ≤ _
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (logit_abs_resid_le _ _)).trans
        (norm_logitL_le _))
    (fun x θ _ => (eq_8_1_7 x θ).neg)
    (fun θ _ => by rw [hS, hS, neg_le_neg_iff]; exact hmax θ) i
  have e : (fun ω => (-logitDm (W₀ ω) β₀) (Pi.single i 1)) =
      fun ω => -(hLogit (zOf (W₀ ω) ⬝ᵥ β₀) * zOf (W₀ ω) i) := by
    funext ω
    change -(logitDm (W₀ ω) β₀ (Pi.single i 1)) = _
    rw [norm_logit_score_z]
  simp only [e, integral_neg, neg_eq_zero] at h
  exact h

/-- **Hansen, Exercise 25.8**, p. 827, for the probit model: at the pseudo-true value (a
maximiser of `ℓ_probit` over `ℝᵏ`, `E‖X‖² < ∞`), `E[Zλ(Z'β₀)] = 0`. -/
theorem exercise_25_8_probit {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W₀ : Ω → Bool × (Fin k → ℝ)} (hW : Measurable W₀)
    (hX : ∀ i, MemLp (fun ω => (W₀ ω).2 i) 2 P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P W₀ normCDF β ≤ popLik P W₀ normCDF β₀) (i : Fin k) :
    ∫ ω, millsLower (zOf (W₀ ω) ⬝ᵥ β₀) * zOf (W₀ ω) i ∂P = 0 := by
  have hS : ∀ θ, ∫ ω, -Real.log (probDensity (W₀ ω) θ) ∂P = -popLik P W₀ normCDF θ :=
    fun θ => by
      rw [integral_neg]
      simp only [lik_probitM_eq, popLik]
  set s : Ω → ℝ := fun ω => ∑ i, |(W₀ ω).2 i| with hs
  have hs2 : MemLp s 2 P := memLp_finsetSum _ fun i _ => (hX i).abs
  have hDm : AEStronglyMeasurable (fun ω => -probDm (W₀ ω) β₀) P := by
    have h1 : AEStronglyMeasurable (fun ω => probScoreFac (W₀ ω).1 ((W₀ ω).2 ⬝ᵥ β₀)) P :=
      ((norm_probScore_measurable β₀).comp hW).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun ω => logitL (W₀ ω).2) P :=
      norm_logitL_continuous.comp_aestronglyMeasurable
        (measurable_snd.comp hW).aestronglyMeasurable
    exact (h1.smul h2).neg
  have h := Hansen.MEstimators.eq_22_3 (W₀ := W₀)
    (ρ := fun w θ => -Real.log (probDensity w θ)) (Dρ := fun w θ => -probDm w θ) (θ₀ := β₀)
    one_pos
    (fun θ _ => (example_7_9_integrable (y := fun ω => (W₀ ω).1)
      (measurable_fst.comp hW) hX θ).neg) hDm
    (b := fun ω => s ω + (‖β₀‖ + 1) * s ω ^ 2)
    ((hs2.integrable one_le_two).add (hs2.integrable_sq.const_mul _))
    (fun ω θ hθ => by
      rw [norm_neg, probDm, norm_smul, Real.norm_eq_abs]
      have h1 := norm_probScore_abs_le (W₀ ω).1 ((W₀ ω).2 ⬝ᵥ θ)
      have h2 := asy_abs_dot_le (W₀ ω).2 θ
      have h3 := norm_ball_le hθ
      have h4 := norm_logitL_le (W₀ ω).2
      have hs0 : 0 ≤ s ω := Finset.sum_nonneg fun i _ => abs_nonneg _
      have h5 : |(W₀ ω).2 ⬝ᵥ θ| ≤ s ω * (‖β₀‖ + 1) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 hs0)
      calc |probScoreFac (W₀ ω).1 ((W₀ ω).2 ⬝ᵥ θ)| * ‖logitL (W₀ ω).2‖
          ≤ (1 + s ω * (‖β₀‖ + 1)) * s ω :=
            mul_le_mul (h1.trans (by linarith)) h4 (norm_nonneg _) (by positivity)
        _ = s ω + (‖β₀‖ + 1) * s ω ^ 2 := by ring)
    (fun x θ _ => (norm_prob_hasFDerivAt x θ).neg)
    (fun θ _ => by rw [hS, hS, neg_le_neg_iff]; exact hmax θ) i
  have e : (fun ω => (-probDm (W₀ ω) β₀) (Pi.single i 1)) =
      fun ω => -(millsLower (zOf (W₀ ω) ⬝ᵥ β₀) * zOf (W₀ ω) i) := by
    funext ω
    change -(probDm (W₀ ω) β₀ (Pi.single i 1)) = _
    rw [norm_prob_score, var_probScore_eq]
  simp only [e, integral_neg, neg_eq_zero] at h
  exact h

/-! ### Non-vacuity -/

/-- Non-vacuity of **Theorem 25.3**: i.i.d. fair coin tosses with an intercept, `B = [−1, 1]`,
`β_logit = 0`, `Q_logit = 1/4`; a measurable logit MLE exists and
`√n β̂ →d N(0, Q⁻¹ΩQ⁻¹)`. -/
theorem theorem_25_3_instance : ∃ (_ : IsProbabilityMeasure asyP)
    (θh : ℕ → (ℕ → Bool) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator (mObjective logitM asyW) (closedBall 0 1) θh ∧
      TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - 0)))
        atTop id (fun _ => asyP) (multivariateGaussian 0 ((qMat asyP (asyW 0) HLogit 0)⁻¹ *
          omegaMat asyP (asyW 0) hLogit 0 * (qMat asyP (asyW 0) HLogit 0)⁻¹)) := by
  obtain ⟨hP, hW⟩ := asy_randomSample
  obtain ⟨θh, hθm, hθh⟩ := asy_coin_estimator asy_logitM_continuous
    (fun θ => (logit_measurable θ).log)
  have hmax := eq_25_8_logit (hW.measurable 0) (asy_coin_cond (G := Real.sigmoid)
    (by rw [Real.sigmoid_zero]; norm_num)) (fun i => memLp_const 1)
  obtain ⟨hQ, -⟩ := asy_coin_Q (H := HLogit) (lik_logit_h 0).2.2.2.1
  exact ⟨hP, θh, hθm, hθh, theorem_25_3 hW (fun i => memLp_const (μ := asyP) 1) hmax hQ
    (isCompact_closedBall 0 1) one_pos ball_subset_closedBall hθh hθm⟩

/-- Non-vacuity of **Theorem 25.4**: i.i.d. fair coin tosses with an intercept, `B = [−1, 1]`,
`β_probit = 0`; a measurable probit MLE exists and `√n β̂ →d N(0, Q⁻¹ΩQ⁻¹)`. -/
theorem theorem_25_4_instance : ∃ (_ : IsProbabilityMeasure asyP)
    (θh : ℕ → (ℕ → Bool) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧
      IsExtremumEstimator (mObjective (fun w β => Real.log (probDensity w β)) asyW)
        (closedBall 0 1) θh ∧
      TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - 0)))
        atTop id (fun _ => asyP) (multivariateGaussian 0 ((qMat asyP (asyW 0) HProbit 0)⁻¹ *
          omegaMat asyP (asyW 0) millsLower 0 * (qMat asyP (asyW 0) HProbit 0)⁻¹)) := by
  obtain ⟨hP, hW⟩ := asy_randomSample
  obtain ⟨θh, hθm, hθh⟩ := asy_coin_estimator asy_probitM_continuous
    (fun θ => (prob_measurable θ).log)
  have hmax := eq_25_8_probit (hW.measurable 0) (asy_coin_cond (G := normCDF) ncdf_zero)
    (fun i => memLp_const 1)
  obtain ⟨hQ, -⟩ := asy_coin_Q (H := HProbit) (lik_probit_h 0).2.2.2.1
  exact ⟨hP, θh, hθm, hθh, theorem_25_4 hW (fun i => memLp_const (μ := asyP) 1) hmax hQ
    (isCompact_closedBall 0 1) one_pos ball_subset_closedBall hθh hθm⟩

end Hansen.BinaryChoice
