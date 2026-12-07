/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANQuantileRegression.Normality
import EMFExtremumEstimators.MeasurableArgmax
import Mathlib.Probability.ProductMeasure

/-!
# Non-vacuity instances for Theorems 24.3 and 24.4

One concrete model discharges every hypothesis of `beta_tau_unique`, `theorem_24_3` and
`theorem_24_4`: the median regression (`τ = 1/2`) of `Yᵢ ~ U[0, 1]` i.i.d. on the intercept
`Xᵢ = 1` (`k = 1`). Here `Yᵢ = c(ωᵢ)` with `c(t) = max 0 (min t 1)` on the product space of
uniform laws (F4 `randomSample_coord`), so every `Yᵢ ∈ [0, 1]`. The conditional law of `Y` given
the constant `X` is `U[0, 1]` (`instCondDistrib`), whose distribution function is `1`-Lipschitz
(`instCdf_lipschitz`) with derivative `1` at the median `β = 1/2` (`instCdf_deriv`), so
`Q_τ = [1] ≻ 0`; `β = 1/2` minimises `E ρ_{1/2}(Y − b)` (`instMin`). The estimator is a
measurable minimiser over `[0, 1]` (F6 `lemma_7_1_min`), which is a global minimiser because the
data lie in `[0, 1]` (`instGlobal`).
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Hansen.MEstimators (checkFn)
open Econometrics.ExtremumEstimators (mObjective IsMEstimatorMin lemma_7_1_min)
open Econometrics.Asymptotics (RandomSample randomSample_coord)

/-- The uniform law on `[0, 1]`. -/
noncomputable abbrev instU : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The sample space: sequences of independent uniforms. -/
noncomputable def instP : Measure (ℕ → ℝ) := by
  haveI := unifIcc_isProb
  exact Measure.infinitePi fun _ => instU

/-- `c(t) = max 0 (min t 1)`. -/
noncomputable def instClamp (t : ℝ) : ℝ := max 0 (min t 1)

/-- The observations `Wᵢ = (c(ωᵢ), 1)`. -/
noncomputable def instW (i : ℕ) (ω : ℕ → ℝ) : ℝ × (Fin 1 → ℝ) := (instClamp (ω i), fun _ => 1)

/-- The median `β = 1/2`. -/
noncomputable def instβ : Fin 1 → ℝ := fun _ => 1 / 2

theorem instP_isProb : IsProbabilityMeasure instP := by
  have := unifIcc_isProb
  unfold instP
  infer_instance

theorem measurable_instClamp : Measurable instClamp :=
  (measurable_const.max (measurable_id.min measurable_const))

theorem instClamp_mem (t : ℝ) : instClamp t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- The model is a random sample. -/
theorem instW_randomSample : RandomSample instP instW := by
  have := unifIcc_isProb
  have h := (randomSample_coord instU).1
  unfold instP
  exact h.comp (f := fun t : ℝ => (instClamp t, fun _ : Fin 1 => (1 : ℝ)))
    (measurable_instClamp.prodMk measurable_const)

/-- The law of `Y₀ = c(ω₀)` is `U[0, 1]`. -/
theorem instY_law : instP.map (fun ω => (instW 0 ω).1) = instU := by
  have := unifIcc_isProb
  have := instP_isProb
  have h0 : instP.map (fun ω : ℕ → ℝ => ω 0) = instU := by
    unfold instP
    exact ((randomSample_coord instU).2 0).map_eq
  have e : (fun ω => (instW 0 ω).1) = instClamp ∘ fun ω : ℕ → ℝ => ω 0 := rfl
  rw [e, ← Measure.map_map measurable_instClamp (measurable_pi_apply 0), h0]
  have hae : instClamp =ᵐ[instU] id := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht => ?_
    simp [instClamp, ht.1, ht.2]
  rw [Measure.map_congr hae, Measure.map_id]

/-- The conditional law of `Y` given the constant regressor is `U[0, 1]`. -/
theorem instCondDistrib [IsProbabilityMeasure instP] :
    ∀ᵐ x ∂(instP.map fun ω => (instW 0 ω).2),
    x = (fun _ => 1) ∧ condDistrib (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) instP x =
      instU := by
  have hU := unifIcc_isProb
  have hmapX : instP.map (fun _ : ℕ → ℝ => fun _ : Fin 1 => (1 : ℝ)) =
      Measure.dirac (fun _ : Fin 1 => (1 : ℝ)) := by
    rw [Measure.map_const, measure_univ, one_smul]
  have hYm : Measurable fun ω => (instW 0 ω).1 :=
    measurable_instClamp.comp (measurable_pi_apply 0)
  have hκ : condDistrib (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) instP =ᵐ[instP.map
      fun ω => (instW 0 ω).2] Kernel.const _ instU := by
    refine condDistrib_ae_eq_of_measure_eq_compProd (measurable_const.aemeasurable)
      hYm.aemeasurable ?_
    rw [hmapX, Measure.compProd_const, Measure.dirac_prod, ← instY_law,
      Measure.map_map (measurable_prodMk_left) hYm]
    rfl
  have hpt : ∀ᵐ x ∂(instP.map fun ω => (instW 0 ω).2), x = (fun _ => 1) := by
    change ∀ᵐ x ∂(instP.map fun _ : ℕ → ℝ => fun _ : Fin 1 => (1 : ℝ)), x = (fun _ => 1)
    rw [hmapX, ae_dirac_eq]
    exact eventually_pure.2 rfl
  filter_upwards [hκ, hpt] with x hx hx1
  exact ⟨hx1, by rw [hx, Kernel.const_apply]⟩

/-- The distribution function of `U[0, 1]` is `F(x) = x` on `[0, 1]`. -/
theorem instCdf_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : cdf instU x = x := by
  have := unifIcc_isProb
  rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic]
  have e : Set.Iic x ∩ Set.Icc 0 1 = Set.Icc 0 x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hx.2⟩
  rw [e, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hx.1]

/-- The distribution function of `U[0, 1]` is `1`-Lipschitz. -/
theorem instCdf_lipschitz (a b : ℝ) : |cdf instU a - cdf instU b| ≤ 1 * |a - b| := by
  have := unifIcc_isProb
  have key : ∀ a b : ℝ, a ≤ b → cdf instU b - cdf instU a ≤ b - a := by
    intro a b hab
    have h1 := (cdf instU).measure_Ioc a b
    rw [measure_cdf] at h1
    have hle : instU (Set.Ioc a b) ≤ volume (Set.Ioc a b) := Measure.restrict_apply_le _ _
    rw [Real.volume_Ioc, h1] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hab)).1 hle
  rw [one_mul]
  rcases le_total a b with h | h
  · have k := key a b h
    have m := monotone_cdf instU h
    rw [abs_sub_comm (cdf instU a), abs_of_nonneg (by linarith), abs_sub_comm a,
      abs_of_nonneg (by linarith)]
    exact k
  · have k := key b a h
    have m := monotone_cdf instU h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact k

/-- The distribution function of `U[0, 1]` has derivative `1` at `1/2`. -/
theorem instCdf_deriv : HasDerivAt (cdf instU) 1 (1 / 2) := by
  have hev : (cdf instU : ℝ → ℝ) =ᶠ[𝓝 (1 / 2)] id := by
    filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
    exact instCdf_eq hx
  exact (hasDerivAt_id _).congr_of_eventuallyEq hev

/-- `β = 1/2` minimises `b ↦ E ρ_{1/2}(Y − X'b)`. -/
theorem instMin : IsMinOn (fun b => ∫ ω, checkFn (1 / 2) ((instW 0 ω).1 - (instW 0 ω).2 ⬝ᵥ b)
    ∂instP) Set.univ instβ := by
  have := instP_isProb
  have hU := unifIcc_isProb
  have hYm : Measurable fun ω => (instW 0 ω).1 :=
    measurable_instClamp.comp (measurable_pi_apply 0)
  have hdot : ∀ ω (b : Fin 1 → ℝ), (instW 0 ω).2 ⬝ᵥ b = b 0 := fun ω b => by
    simp [instW, dotProduct]
  have e : ∀ b : Fin 1 → ℝ, ∫ ω, checkFn (1 / 2) ((instW 0 ω).1 - (instW 0 ω).2 ⬝ᵥ b) ∂instP =
      ∫ y, checkFn (1 / 2) (y - b 0) ∂instU := by
    intro b
    simp only [hdot]
    rw [← instY_law]
    exact (integral_map (μ := instP) hYm.aemeasurable (f := fun y => checkFn (1 / 2) (y - b 0))
      ((continuous_checkFn _).comp (continuous_id.sub continuous_const)).aestronglyMeasurable).symm
  have hint : Integrable id instU := (continuous_id.integrableOn_Icc (a := 0) (b := 1))
  have hhalf : instU.real (Set.Iic (1 / 2)) = 1 / 2 := by
    rw [← cdf_eq_real, instCdf_eq ⟨by norm_num, by norm_num⟩]
  have hmin := pop_isMinOn_of_le hint (τ := 1 / 2) (q := 1 / 2)
    ((measureReal_mono Set.Iio_subset_Iic_self).trans hhalf.le) hhalf.ge
  intro b _
  simp only [Set.mem_ofPred_eq, e]
  exact hmin (Set.mem_univ (b 0))

/-- `Q_τ = E[XX'·1] = [1]`, positive definite. -/
theorem instQ : (qTau instP (fun ω => (instW 0 ω).2) (fun _ => 1)).PosDef := by
  have := instP_isProb
  have e : qTau instP (fun ω => (instW 0 ω).2) (fun _ => 1) = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    simp [qTau, instW]
  rw [e]
  exact Matrix.PosDef.one

/-- The conditional hypotheses of Theorems 24.3–24.4 in the model. -/
theorem instHyps [IsProbabilityMeasure instP] :
    (∀ᵐ x ∂(instP.map fun ω => (instW 0 ω).2), ∀ a b,
      |cdf (condDistrib (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) instP x) a -
        cdf (condDistrib (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) instP x) b| ≤
          1 * |a - b|) ∧
    (∀ᵐ x ∂(instP.map fun ω => (instW 0 ω).2), HasDerivAt
      (cdf (condDistrib (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) instP x))
        ((fun _ => (1 : ℝ)) x) (x ⬝ᵥ instβ)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [instCondDistrib] with x hx
    rw [hx.2]
    exact instCdf_lipschitz
  · filter_upwards [instCondDistrib] with x hx
    rw [hx.2, hx.1]
    have : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ instβ = 1 / 2 := by simp [instβ, dotProduct]
    rw [this]
    exact instCdf_deriv

/-- The moment conditions of the model. -/
theorem instMoments : Integrable (fun ω => (instW 0 ω).1) instP ∧
    ∀ j, MemLp (fun ω => (instW 0 ω).2 j) 2 instP := by
  have := instP_isProb
  refine ⟨?_, fun j => memLp_const 1⟩
  refine Integrable.of_bound
    (measurable_instClamp.comp (measurable_pi_apply 0)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => ?_)
  have h := instClamp_mem (ω 0)
  simp only [instW, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- **Non-vacuity of identification** (`beta_tau_unique`): in the model, `β = 1/2` is the unique
minimiser of `E ρ_{1/2}(Y − X'b)`. -/
theorem beta_tau_unique_instance (b : Fin 1 → ℝ) (hb : b ≠ instβ) :
    ∫ ω, checkFn (1 / 2) ((instW 0 ω).1 - (instW 0 ω).2 ⬝ᵥ instβ) ∂instP <
      ∫ ω, checkFn (1 / 2) ((instW 0 ω).1 - (instW 0 ω).2 ⬝ᵥ b) ∂instP := by
  have := instP_isProb
  have hW0 := instW_randomSample.measurable 0
  obtain ⟨hY1, hX2⟩ := instMoments
  obtain ⟨hlip, hderiv⟩ := instHyps
  have hatom : ∀ᵐ x ∂(instP.map fun ω => (instW 0 ω).2),
      ∀ y, condDistrib (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) instP x {y} = 0 := by
    filter_upwards [hlip] with x hx
    exact noatom_of_lipschitz hx
  exact beta_tau_unique (measurable_snd.comp hW0) (measurable_fst.comp hW0) hY1
    (fun j => (hX2 j).integrable one_le_two) (fun i j => (hX2 i).integrable_mul (hX2 j))
    (1 / 2) instMin hatom measurable_const (D := 1) (fun _ => by norm_num) hderiv instQ b hb

/-- The parameter set `[0, 1]` (sup-norm ball around `1/2`). -/
theorem instB_compact : IsCompact (closedBall instβ (1 / 2)) := isCompact_closedBall _ _

/-- Clamping to `[0, 1]` moves a point closer to every `y ∈ [0, 1]`. -/
theorem instClamp_dist (y z : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |y - instClamp z| ≤ |y - z| := by
  unfold instClamp
  rcases le_total z 0 with h0 | h0
  · rw [min_eq_left (by linarith), max_eq_left h0, sub_zero, abs_of_nonneg hy.1,
      abs_of_nonneg (by linarith [hy.1])]
    linarith
  · rcases le_total z 1 with h1 | h1
    · rw [min_eq_left h1, max_eq_right h0]
    · rw [min_eq_right h1, max_eq_right zero_le_one, abs_of_nonpos (by linarith [hy.2]),
        abs_of_nonpos (by linarith [hy.2])]
      linarith

/-- In the model every minimiser of `Mₙ` over `[0, 1]` is a global minimiser (the data lie in
`[0, 1]`). -/
theorem instGlobal (n : ℕ) (ω : ℕ → ℝ) {θ : Fin 1 → ℝ}
    (hθ : IsMinOn (mObjective (qrRho (1 / 2)) instW n ω) (closedBall instβ (1 / 2)) θ) :
    IsMinOn (mObjective (qrRho (1 / 2)) instW n ω) Set.univ θ := by
  intro b _
  set c : Fin 1 → ℝ := fun _ => instClamp (b 0) with hc
  have hcB : c ∈ closedBall instβ (1 / 2) := by
    rw [mem_closedBall, dist_pi_le_iff (by norm_num)]
    intro i
    have h := instClamp_mem (b 0)
    rw [Real.dist_eq]
    simp only [hc, instβ, abs_le]
    constructor <;> linarith [h.1, h.2]
  have h1 : mObjective (qrRho (1 / 2)) instW n ω θ ≤ mObjective (qrRho (1 / 2)) instW n ω c :=
    hθ hcB
  simp only [Set.mem_ofPred_eq]
  refine h1.trans ?_
  simp only [mObjective, qrRho]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  have hdot : ∀ v : Fin 1 → ℝ, (instW i ω).2 ⬝ᵥ v = v 0 := fun v => by
    simp [instW, dotProduct]
  rw [hdot, hdot, checkFn_half, checkFn_half]
  exact div_le_div_of_nonneg_right (instClamp_dist _ (b 0) (instClamp_mem _)) (by norm_num)

/-- Measurable minimisers of `Mₙ` over `[0, 1]` (F6 `lemma_7_1_min`). -/
theorem instEstimator : ∃ θh : ℕ → (ℕ → ℝ) → (Fin 1 → ℝ), (∀ n, Measurable (θh n)) ∧
    IsMEstimatorMin (mObjective (qrRho (1 / 2)) instW) (closedBall instβ (1 / 2)) θh := by
  have hsel : ∀ n, ∃ θh : (ℕ → ℝ) → (Fin 1 → ℝ), Measurable θh ∧ ∀ ω,
      θh ω ∈ closedBall instβ (1 / 2) ∧
        IsMinOn (mObjective (qrRho (1 / 2)) instW n ω) (closedBall instβ (1 / 2)) (θh ω) := by
    intro n
    refine lemma_7_1_min instB_compact ⟨instβ, mem_closedBall_self (by norm_num)⟩
      (fun ω => ?_) (fun θ _ => ?_)
    · refine (Continuous.continuousOn ?_)
      unfold mObjective
      exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_qrRho _ _)
    · unfold mObjective
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (measurable_qrRho _ θ).comp (instW_randomSample.measurable i))
  choose θh hm hθ using hsel
  exact ⟨θh, hm, fun n ω => hθ n ω⟩

/-- **Non-vacuity of Theorem 24.3**: in the model, the quantile regression estimator over the
compact `[0, 1]` is consistent for the median `1/2`. -/
theorem theorem_24_3_instance : ∃ θh : ℕ → (ℕ → ℝ) → (Fin 1 → ℝ),
    IsMEstimatorMin (mObjective (qrRho (1 / 2)) instW) (closedBall instβ (1 / 2)) θh ∧
      TendstoInMeasure instP θh atTop (fun _ => instβ) := by
  have := instP_isProb
  obtain ⟨θh, -, hθ⟩ := instEstimator
  obtain ⟨hY1, hX2⟩ := instMoments
  obtain ⟨hlip, hderiv⟩ := instHyps
  have hatom : ∀ᵐ x ∂(instP.map fun ω => (instW 0 ω).2),
      ∀ y, condDistrib (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) instP x {y} = 0 := by
    filter_upwards [hlip] with x hx
    exact noatom_of_lipschitz hx
  exact ⟨θh, hθ, theorem_24_3 instW_randomSample hY1 hX2 (1 / 2) instMin hatom measurable_const
    (D := 1) (fun _ => by norm_num) hderiv instQ instB_compact
    (mem_closedBall_self (by norm_num)) hθ⟩

/-- **Non-vacuity of Theorem 24.4**: in the model, `√n(β̂ − 1/2)` converges in distribution to
`N(0, Q_τ⁻¹Ω_τQ_τ⁻¹)` (which is `N(0, 1/4)`); the instance argument is `instP_isProb`. -/
theorem theorem_24_4_instance [IsProbabilityMeasure instP] : ∃ θh : ℕ → (ℕ → ℝ) → (Fin 1 → ℝ),
    (∀ n ω, IsMinOn (mObjective (qrRho (1 / 2)) instW n ω) Set.univ (θh n ω)) ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - instβ)))
      atTop id (fun _ => instP)
      (multivariateGaussian 0 ((qTau instP (fun ω => (instW 0 ω).2) (fun _ => 1))⁻¹ *
        omegaTau instP (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) (1 / 2) instβ *
          ((qTau instP (fun ω => (instW 0 ω).2) (fun _ => 1))⁻¹).transpose)) := by
  obtain ⟨θh, hm, hθ⟩ := instEstimator
  obtain ⟨hY1, hX2⟩ := instMoments
  obtain ⟨hlip, hderiv⟩ := instHyps
  have hglob : ∀ n ω, IsMinOn (mObjective (qrRho (1 / 2)) instW n ω) Set.univ (θh n ω) :=
    fun n ω => instGlobal n ω (hθ n ω).2
  exact ⟨θh, hglob, theorem_24_4 instW_randomSample hY1 hX2 (1 / 2) instMin measurable_const
    (D := 1) (fun _ => by norm_num) hlip hderiv instQ hglob hm⟩

end Hansen.QuantileRegression
