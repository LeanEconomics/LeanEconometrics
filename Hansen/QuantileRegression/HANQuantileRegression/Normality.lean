/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANQuantileRegression.NormalityLemmas
import HANQuantileRegression.Consistency
import EMFAsymptotics.CLT
import EMFAsymptotics.StochasticOrder
import EMFAsymptotics.Slutsky
import EMFAsymptotics.Modes
import EMFExtremumEstimators.ConvexityLemma
import Mathlib.Probability.Moments.Variance

/-!
# Asymptotic normality of quantile regression (Hansen, Theorem 24.4, p. 798)

Hansen proves Theorem 24.4 through Theorem 22.6 (stochastic equicontinuity for a discontinuous
score), which is deferred (proposal decision 6). Here the theorem is proved by the convexity
route (Pollard 1991; Hjort and Pollard 1993), with F6's convexity lemma. With
`eᵢ = Yᵢ − Xᵢ'β_τ` and Knight's remainder `r` (`knightR`):

* `Rₙ(u) = Σ_{i<n} r(eᵢ, Xᵢ'u/√n)` (`knightSum`) is convex in `u` (`knightSum_convex`) and
  `Rₙ(u) − u'Wₙ = n(Mₙ(β_τ + u/√n) − Mₙ(β_τ))` with `Wₙ = n^{-1/2} Σ Xᵢψ_τ(eᵢ)`
  (`knightSum_identity`), so `√n(β̂_τ − β_τ)` minimises `Rₙ(u) − u'Wₙ`;
* `E Rₙ(u) → ½u'Q_τu` (`knight_mean_tendsto`, the Hessian (24.22) through L'Hôpital and
  dominated convergence) and `Var Rₙ(u) → 0` (`knight_sq_tendsto`), so `Rₙ(u) →p ½u'Q_τu`
  (`knightSum_tendsto`), uniformly on compacts by the convexity lemma;
* `Wₙ →d N(0, Ω_τ)` by the CLT (F4 `theorem_6_3`) and the first-order condition (`wn_clt`);
* the argmin lemma (`argmin_close`) gives `√n(β̂_τ − β_τ) − Q_τ⁻¹Wₙ →p 0` (`theorem_24_4_bahadur`),
  hence **Theorem 24.4** (`theorem_24_4`): `√n(β̂_τ − β_τ) →d N(0, Q_τ⁻¹Ω_τQ_τ⁻¹)`.

Assumptions (corrections 9): i.i.d. `(Yᵢ, Xᵢ)`, `E|Y| < ∞`, `E‖X‖² < ∞`; `β_τ` the best linear
quantile predictor; the conditional distribution function `F(· | x)` of `Y` is `D`-Lipschitz (a
conditional density bounded by `D`) and differentiable at `x'β_τ` with derivative `f_τ(0 | x)`
(continuity of the density at `0`), `|f_τ(0 | x)| ≤ D`; `Q_τ ≻ 0`. The estimator minimises
`Mₙ(·; τ)` over `ℝᵏ` (`β_τ` interior) and is measurable.
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Hansen.MEstimators (checkFn)
open Econometrics.ExtremumEstimators (mObjective convexity_lemma_convex UnifTendstoInProb)
open Econometrics.Asymptotics (RandomSample sampleMean theorem_6_3 covMat IsOpOne
  stochorder_isOpOne_of_tendstoInDistribution mulVecE lemma_2_4_c_gaussian PlimMat
  modes_tendstoInMeasure_comp_lipschitz clt_integral_euclidean_apply
  slutsky_norm_le_sum_abs_euclidean clt_covMat_posSemidef)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}

/-- Hansen, proof of Theorem 24.4 (convexity route): `Rₙ(u) = Σ_{i<n} r(eᵢ, Xᵢ'u/√n)`,
`eᵢ = Yᵢ − Xᵢ'β`. -/
noncomputable def knightSum (τ : ℝ) (W : ℕ → Ω → ℝ × (Fin k → ℝ)) (β : Fin k → ℝ) (n : ℕ)
    (ω : Ω) (u : Fin k → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, knightR τ ((W i ω).1 - (W i ω).2 ⬝ᵥ β) ((W i ω).2 ⬝ᵥ u / Real.sqrt n)

/-- The score `Xψ_τ(Y − X'β)` as a vector of `ℝᵏ` with the Euclidean norm. -/
noncomputable def scoreVec (τ : ℝ) (β : Fin k → ℝ) (w : ℝ × (Fin k → ℝ)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (psiTau τ (w.1 - w.2 ⬝ᵥ β) • w.2)

omit [MeasurableSpace Ω] in
/-- `Rₙ` is convex in `u`. -/
theorem knightSum_convex (τ : ℝ) (W : ℕ → Ω → ℝ × (Fin k → ℝ)) (β : Fin k → ℝ) (n : ℕ)
    (ω : Ω) : ConvexOn ℝ Set.univ (knightSum τ W β n ω) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  simp only [knightSum, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : (W i ω).2 ⬝ᵥ (s • a + t • b) / Real.sqrt n =
      s * ((W i ω).2 ⬝ᵥ a / Real.sqrt n) + t * ((W i ω).2 ⬝ᵥ b / Real.sqrt n) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [e]
  exact (knightR_convex τ _).2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst

/-- The measurability of `w ↦ r(y − x'β, x'u/√n)`. -/
theorem measurable_knight_term (τ : ℝ) (β u : Fin k → ℝ) (c : ℝ) :
    Measurable fun w : ℝ × (Fin k → ℝ) => knightR τ (w.1 - w.2 ⬝ᵥ β) (w.2 ⬝ᵥ u / c) := by
  have hl : ∀ v : Fin k → ℝ, Measurable fun x : Fin k → ℝ => x ⬝ᵥ v := fun v =>
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  exact (measurable_knightR τ).comp ((measurable_fst.sub ((hl β).comp measurable_snd)).prodMk
    (((hl u).comp measurable_snd).div_const c))

/-- `|r(e, x'u/√n)| ≤ |x'u|`. -/
theorem abs_knight_term_le (τ e a : ℝ) (n : ℕ) : |knightR τ e (a / Real.sqrt n)| ≤ |a| := by
  rw [abs_of_nonneg (knightR_nonneg _ _ _)]
  refine (knightR_le τ e _).trans ?_
  have h1 : |a / Real.sqrt n| ≤ |a| := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · rw [abs_div, abs_of_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))]
      exact div_le_self (abs_nonneg a) (Real.one_le_sqrt.2 (by exact_mod_cast hn))
  split_ifs <;> nlinarith [abs_nonneg (a / Real.sqrt n)]

/-- A `D`-Lipschitz distribution function has no atoms. -/
theorem noatom_of_lipschitz {μ : Measure ℝ} [IsProbabilityMeasure μ] {D : ℝ}
    (hlip : ∀ a b, |cdf μ a - cdf μ b| ≤ D * |a - b|) (y : ℝ) : μ {y} = 0 := by
  have hc : ContinuousAt (cdf μ) y := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (|D| + 1), by positivity, fun x hx => ?_⟩
    rw [Real.dist_eq] at hx ⊢
    calc |cdf μ x - cdf μ y| ≤ D * |x - y| := hlip x y
      _ ≤ (|D| + 1) * |x - y| := mul_le_mul_of_nonneg_right
          ((le_abs_self D).trans (by linarith)) (abs_nonneg _)
      _ < (|D| + 1) * (ε / (|D| + 1)) := mul_lt_mul_of_pos_left hx (by positivity)
      _ = ε := by field_simp
  have hl := (cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim.1 hc
  rw [(cdf μ).rightLim_eq] at hl
  have h := (cdf μ).measure_singleton y
  rw [measure_cdf, hl, sub_self, ENNReal.ofReal_zero] at h
  exact h

variable {W : ℕ → Ω → ℝ × (Fin k → ℝ)}

omit [IsProbabilityMeasure P] in
/-- `X'u ∈ L²` when every coordinate of `X` is. -/
theorem memLp_dot {X : Ω → Fin k → ℝ} (hX2 : ∀ j, MemLp (fun ω => X ω j) 2 P)
    (u : Fin k → ℝ) : MemLp (fun ω => X ω ⬝ᵥ u) 2 P := by
  simp only [dotProduct]
  exact memLp_finsetSum _ fun j _ => (hX2 j).mul_const (u j)

/-- **The mean of `Rₙ(u)`** (the Hessian (24.22) at `β_τ`, p. 808):
`n E r(e, X'u/√n) → ½u'Q_τu`. -/
theorem knight_mean_tendsto (hW : RandomSample P W) (hY1 : Integrable (fun ω => (W 0 ω).1) P)
    (hX2 : ∀ j, MemLp (fun ω => (W 0 ω).2 j) 2 P) (τ : ℝ) (β : Fin k → ℝ)
    {f₀ : (Fin k → ℝ) → ℝ} (hf₀m : Measurable f₀) {D : ℝ} (hf₀b : ∀ x, |f₀ x| ≤ D)
    (hlip : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), ∀ a b,
      |cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) a -
        cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) b| ≤ D * |a - b|)
    (hderiv : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), HasDerivAt
      (cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x)) (f₀ x) (x ⬝ᵥ β))
    (u : Fin k → ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, knightR τ ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ β)
      ((W 0 ω).2 ⬝ᵥ u / Real.sqrt n) ∂P) atTop
      (𝓝 (1 / 2 * (u ⬝ᵥ (qTau P (fun ω => (W 0 ω).2) f₀).mulVec u))) := by
  set X0 : Ω → Fin k → ℝ := fun ω => (W 0 ω).2 with hX0
  set Y0 : Ω → ℝ := fun ω => (W 0 ω).1 with hY0
  set κ := condDistrib Y0 X0 P with hκ
  have hW0 := hW.measurable 0
  have hXm : Measurable X0 := measurable_snd.comp hW0
  have hYm : Measurable Y0 := measurable_fst.comp hW0
  have hXX : ∀ i j, Integrable (fun ω => X0 ω i * X0 ω j) P := fun i j =>
    (hX2 i).integrable_mul (hX2 j)
  have hD : 0 ≤ D := (abs_nonneg _).trans (hf₀b 0)
  have hlu : Measurable fun x : Fin k → ℝ => x ⬝ᵥ u :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hXu := memLp_dot hX2 u
  have hXu2 : Integrable (fun ω => (X0 ω ⬝ᵥ u) ^ 2) P := hXu.integrable_sq
  -- the inner conditional integrals
  set inner : ℕ → (Fin k → ℝ) → ℝ := fun n x =>
    ∫ y, knightR τ (y - x ⬝ᵥ β) (x ⬝ᵥ u / Real.sqrt n) ∂(κ x) with hinner
  have hiter : ∀ n : ℕ, ∫ ω, knightR τ (Y0 ω - X0 ω ⬝ᵥ β) (X0 ω ⬝ᵥ u / Real.sqrt n) ∂P =
      ∫ x, inner n x ∂(P.map X0) ∧ Integrable (inner n) (P.map X0) := by
    intro n
    have hfm : Measurable fun p : (Fin k → ℝ) × ℝ =>
        knightR τ (p.2 - p.1 ⬝ᵥ β) (p.1 ⬝ᵥ u / Real.sqrt n) :=
      (measurable_knight_term τ β u (Real.sqrt n)).comp (measurable_snd.prodMk measurable_fst)
    have hfi : Integrable (fun ω => knightR τ (Y0 ω - X0 ω ⬝ᵥ β) (X0 ω ⬝ᵥ u / Real.sqrt n)) P :=
      Integrable.mono' (hXu.integrable one_le_two).norm
        ((hfm.comp (hXm.prodMk hYm)).aestronglyMeasurable)
        (Eventually.of_forall fun ω => by
          simpa [Real.norm_eq_abs] using abs_knight_term_le τ _ (X0 ω ⬝ᵥ u) n)
    exact cond_iterated hXm hYm hfm hfi
  have hlim : Tendsto (fun n : ℕ => ∫ x, (n : ℝ) * inner n x ∂(P.map X0)) atTop
      (𝓝 (∫ x, (x ⬝ᵥ u) ^ 2 * f₀ x / 2 ∂(P.map X0))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => D * (x ⬝ᵥ u) ^ 2)
      (fun n => ((hiter n).2.const_mul _).aestronglyMeasurable) ?_ ?_ ?_
    · have hm : Measurable fun x : Fin k → ℝ => D * (x ⬝ᵥ u) ^ 2 :=
        (hlu.pow_const 2).const_mul D
      exact (integrable_map_measure hm.aestronglyMeasurable hXm.aemeasurable).2
        (hXu2.const_mul D)
    · intro n
      filter_upwards [hlip, condDistrib_integrable_id hXm hYm hY1] with x hx hxi
      have hb := knightR_integral_le hxi τ (noatom_of_lipschitz hx) hx (x ⬝ᵥ β)
        (x ⬝ᵥ u / Real.sqrt n)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hb.1)]
      have hsq : (n : ℝ) * (x ⬝ᵥ u / Real.sqrt n) ^ 2 ≤ (x ⬝ᵥ u) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simp [sq_nonneg]
        · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          rw [div_pow, Real.sq_sqrt hn'.le]
          field_simp
          exact le_refl _
      calc (n : ℝ) * inner n x ≤ (n : ℝ) * (D * (x ⬝ᵥ u / Real.sqrt n) ^ 2) :=
            mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg n)
        _ = D * ((n : ℝ) * (x ⬝ᵥ u / Real.sqrt n) ^ 2) := by ring
        _ ≤ D * (x ⬝ᵥ u) ^ 2 := mul_le_mul_of_nonneg_left hsq hD
    · filter_upwards [hlip, hderiv, condDistrib_integrable_id hXm hYm hY1] with x hx hxd hxi
      exact knightR_integral_seq hxi τ (noatom_of_lipschitz hx) hx hxd (x ⬝ᵥ u)
  have hval : ∫ x, (x ⬝ᵥ u) ^ 2 * f₀ x / 2 ∂(P.map X0) =
      1 / 2 * (u ⬝ᵥ (qTau P X0 f₀).mulVec u) := by
    have hm2 : Measurable fun x : Fin k → ℝ => (x ⬝ᵥ u) ^ 2 * f₀ x / 2 :=
      ((hlu.pow_const 2).mul hf₀m).div_const 2
    rw [integral_map hXm.aemeasurable hm2.aestronglyMeasurable,
      (qTau_quadForm (P := P) hXm hXX u hf₀m ⟨D, hf₀b⟩).2]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  rw [hval] at hlim
  refine hlim.congr fun n => ?_
  rw [(hiter n).1, integral_const_mul]

omit [IsProbabilityMeasure P] in
/-- **The variance of `Rₙ(u)` vanishes**: `n E[r(e, X'u/√n)²] → 0` when `P(e = 0) = 0`
(`E‖X‖² < ∞`). -/
theorem knight_sq_tendsto {X : Ω → Fin k → ℝ} {Y : Ω → ℝ} (hXm : Measurable X)
    (hYm : Measurable Y) (hX2 : ∀ j, MemLp (fun ω => X ω j) 2 P) (τ : ℝ) (β u : Fin k → ℝ)
    (hatom_e : P {ω | Y ω - X ω ⬝ᵥ β = 0} = 0) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, knightR τ (Y ω - X ω ⬝ᵥ β)
      (X ω ⬝ᵥ u / Real.sqrt n) ^ 2 ∂P) atTop (𝓝 0) := by
  have hlu : Measurable fun x : Fin k → ℝ => x ⬝ᵥ u :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hlb : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hXu2 : Integrable (fun ω => (X ω ⬝ᵥ u) ^ 2) P := (memLp_dot hX2 u).integrable_sq
  set e : Ω → ℝ := fun ω => Y ω - X ω ⬝ᵥ β with he
  have hem : Measurable e := hYm.sub (hlb.comp hXm)
  set h : ℕ → Ω → ℝ := fun n ω =>
    (X ω ⬝ᵥ u) ^ 2 * (if |e ω| ≤ |X ω ⬝ᵥ u / Real.sqrt n| then 1 else 0) with hh
  have hhm : ∀ n, Measurable (h n) := fun n =>
    ((hlu.comp hXm).pow_const 2).mul (Measurable.ite (measurableSet_le
      (continuous_abs.measurable.comp hem)
      (continuous_abs.measurable.comp ((hlu.comp hXm).div_const _))) measurable_const
      measurable_const)
  have hhb : ∀ n ω, ‖h n ω‖ ≤ (X ω ⬝ᵥ u) ^ 2 := by
    intro n ω
    simp only [hh]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num))]
    split_ifs
    · simp
    · simp [sq_nonneg]
  have hhi : ∀ n, Integrable (h n) P := fun n =>
    hXu2.mono' (hhm n).aestronglyMeasurable (Eventually.of_forall (hhb n))
  have hlim : Tendsto (fun n => ∫ ω, h n ω ∂P) atTop (𝓝 (∫ _ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => (X ω ⬝ᵥ u) ^ 2)
      (fun n => (hhm n).aestronglyMeasurable) hXu2 (fun n => Eventually.of_forall (hhb n)) ?_
    have hae : ∀ᵐ ω ∂P, e ω ≠ 0 := by
      rw [ae_iff]
      simpa [he] using hatom_e
    filter_upwards [hae] with ω hω
    have hs : Tendsto (fun n : ℕ => |X ω ⬝ᵥ u / Real.sqrt n|) atTop (𝓝 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (X ω ⬝ᵥ u)
      have := h0.abs
      simpa [div_eq_mul_inv] using this
    have hev : ∀ᶠ n : ℕ in atTop, |X ω ⬝ᵥ u / Real.sqrt n| < |e ω| :=
      hs.eventually (Iio_mem_nhds (abs_pos.2 hω))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    simp only [hh, not_le.2 hn, ↓reduceIte, mul_zero]
  simp only [integral_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => ?_)
    (fun n => ?_)
  · exact mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun ω => sq_nonneg _)
  · rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) (hhi n)
      (Eventually.of_forall fun ω => ?_)
    · exact mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    · simp only [hh]
      have h1 := knightR_le τ (e ω) (X ω ⬝ᵥ u / Real.sqrt n)
      have h0 := knightR_nonneg τ (e ω) (X ω ⬝ᵥ u / Real.sqrt n)
      have hsq : (n : ℝ) * (X ω ⬝ᵥ u / Real.sqrt n) ^ 2 ≤ (X ω ⬝ᵥ u) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simp [sq_nonneg]
        · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          rw [div_pow, Real.sq_sqrt hn'.le]
          field_simp
          exact le_refl _
      rw [show Y ω - X ω ⬝ᵥ β = e ω from rfl]
      by_cases hc : |e ω| ≤ |X ω ⬝ᵥ u / Real.sqrt n|
      · simp only [hc, ↓reduceIte, mul_one] at h1 ⊢
        have : knightR τ (e ω) (X ω ⬝ᵥ u / Real.sqrt n) ^ 2 ≤
            (X ω ⬝ᵥ u / Real.sqrt n) ^ 2 := by
          rw [← sq_abs (X ω ⬝ᵥ u / Real.sqrt n)]
          exact pow_le_pow_left₀ h0 h1 2
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      · simp only [hc, ↓reduceIte, mul_zero] at h1 ⊢
        have : knightR τ (e ω) (X ω ⬝ᵥ u / Real.sqrt n) = 0 := le_antisymm h1 h0
        rw [this]
        simp

/-- **`Rₙ(u) →p ½u'Q_τu`** for every `u` (mean `knight_mean_tendsto`, variance
`knight_sq_tendsto`, Chebyshev's inequality). -/
theorem knightSum_tendsto (hW : RandomSample P W) (hY1 : Integrable (fun ω => (W 0 ω).1) P)
    (hX2 : ∀ j, MemLp (fun ω => (W 0 ω).2 j) 2 P) (τ : ℝ) (β : Fin k → ℝ)
    {f₀ : (Fin k → ℝ) → ℝ} (hf₀m : Measurable f₀) {D : ℝ} (hf₀b : ∀ x, |f₀ x| ≤ D)
    (hlip : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), ∀ a b,
      |cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) a -
        cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) b| ≤ D * |a - b|)
    (hderiv : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), HasDerivAt
      (cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x)) (f₀ x) (x ⬝ᵥ β))
    (u : Fin k → ℝ) :
    TendstoInMeasure P (fun n ω => knightSum τ W β n ω u) atTop
      (fun _ => 1 / 2 * (u ⬝ᵥ (qTau P (fun ω => (W 0 ω).2) f₀).mulVec u)) := by
  set c := 1 / 2 * (u ⬝ᵥ (qTau P (fun ω => (W 0 ω).2) f₀).mulVec u) with hc
  have hW0 := hW.measurable 0
  have hXm : Measurable fun ω => (W 0 ω).2 := measurable_snd.comp hW0
  have hYm : Measurable fun ω => (W 0 ω).1 := measurable_fst.comp hW0
  have hlu : Measurable fun x : Fin k → ℝ => x ⬝ᵥ u :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hlb : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  set G : ℕ → ℝ × (Fin k → ℝ) → ℝ := fun n w =>
    knightR τ (w.1 - w.2 ⬝ᵥ β) (w.2 ⬝ᵥ u / Real.sqrt n) with hG
  have hGm : ∀ n, Measurable (G n) := fun n => measurable_knight_term τ β u _
  have hS : ∀ n ω, knightSum τ W β n ω u = ∑ i ∈ Finset.range n, G n (W i ω) :=
    fun n ω => rfl
  have hXu0 : MemLp (fun ω => (W 0 ω).2 ⬝ᵥ u) 2 P := memLp_dot hX2 u
  have hmem : ∀ n i, MemLp (fun ω => G n (W i ω)) 2 P := by
    intro n i
    have hid := (hW.identDistrib i).comp (hlu.comp measurable_snd)
    have hXui : MemLp (fun ω => (W i ω).2 ⬝ᵥ u) 2 P := hid.symm.memLp_snd hXu0
    refine hXui.of_le ((hGm n).comp (hW.measurable i)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simpa [Real.norm_eq_abs, hG] using abs_knight_term_le τ _ ((W i ω).2 ⬝ᵥ u) n
  have hmemS : ∀ n, MemLp (fun ω => knightSum τ W β n ω u) 2 P := by
    intro n
    simp only [hS]
    exact memLp_finsetSum _ fun i _ => hmem n i
  have hmean : ∀ n, ∫ ω, knightSum τ W β n ω u ∂P = (n : ℝ) * ∫ ω, G n (W 0 ω) ∂P := by
    intro n
    simp only [hS]
    rw [integral_finsetSum _ fun i _ => (hmem n i).integrable one_le_two]
    rw [Finset.sum_congr rfl fun i _ => by exact ((hW.identDistrib i).comp (hGm n)).integral_eq]
    simp
  have hvar : ∀ n, variance (fun ω => knightSum τ W β n ω u) P ≤
      (n : ℝ) * ∫ ω, G n (W 0 ω) ^ 2 ∂P := by
    intro n
    have e : (fun ω => knightSum τ W β n ω u) = ∑ i ∈ Finset.range n, fun ω => G n (W i ω) := by
      funext ω
      simp [hS, Finset.sum_apply]
    rw [e, IndepFun.variance_sum (fun i _ => hmem n i)]
    · rw [Finset.sum_congr rfl fun i _ => by exact ((hW.identDistrib i).comp (hGm n)).variance_eq]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (variance_le_expectation_sq ((hGm n).comp hW0).aestronglyMeasurable) (Nat.cast_nonneg n)
    · intro i _ j _ hij
      exact (hW.indep.comp (fun _ => G n) (fun _ => hGm n)).indepFun hij
  have hatom : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2),
      ∀ y, condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x {y} = 0 := by
    filter_upwards [hlip] with x hx
    exact noatom_of_lipschitz hx
  have hatom_e := noatom_resid hXm hYm hlb hatom
  have hm := knight_mean_tendsto hW hY1 hX2 τ β hf₀m hf₀b hlip hderiv u
  have hv := knight_sq_tendsto hXm hYm hX2 τ β u hatom_e
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have hup : Tendsto (fun n : ℕ => ENNReal.ofReal
      (((n : ℝ) * ∫ ω, G n (W 0 ω) ^ 2 ∂P) / (ε / 2) ^ 2)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hv.div_const ((ε / 2) ^ 2))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hm.eventually (Metric.ball_mem_nhds c hε2)] with n hn
  rw [Real.dist_eq] at hn
  change |(n : ℝ) * ∫ ω, G n (W 0 ω) ∂P - c| < ε / 2 at hn
  calc P {ω | ε ≤ dist (knightSum τ W β n ω u) c}
      ≤ P {ω | ε / 2 ≤ |knightSum τ W β n ω u - ∫ ω', knightSum τ W β n ω' u ∂P|} := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
        rw [hmean n]
        have := abs_sub_abs_le_abs_sub (knightSum τ W β n ω u - c)
          ((n : ℝ) * ∫ ω, G n (W 0 ω) ∂P - c)
        rw [show knightSum τ W β n ω u - c - ((n : ℝ) * ∫ ω, G n (W 0 ω) ∂P - c) =
          knightSum τ W β n ω u - (n : ℝ) * ∫ ω, G n (W 0 ω) ∂P by ring] at this
        linarith
    _ ≤ ENNReal.ofReal (variance (fun ω => knightSum τ W β n ω u) P / (ε / 2) ^ 2) :=
        meas_ge_le_variance_div_sq (hmemS n) hε2
    _ ≤ ENNReal.ofReal (((n : ℝ) * ∫ ω, G n (W 0 ω) ^ 2 ∂P) / (ε / 2) ^ 2) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hvar n) (sq_nonneg _))

/-- `Wₙ = n^{-1/2} Σ_{i<n} Xᵢψ_τ(eᵢ)`, written `(√n · n⁻¹) Σ ψ_τ(eᵢ)Xᵢ`. -/
noncomputable def wnVec (τ : ℝ) (W : ℕ → Ω → ℝ × (Fin k → ℝ)) (β : Fin k → ℝ) (n : ℕ)
    (ω : Ω) : Fin k → ℝ :=
  (Real.sqrt n * (n : ℝ)⁻¹) • ∑ i ∈ Finset.range n,
    psiTau τ ((W i ω).1 - (W i ω).2 ⬝ᵥ β) • (W i ω).2

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- The basic identity: `Rₙ(u) − u'Wₙ = n(Mₙ(β + u/√n) − Mₙ(β))` for `n ≥ 1`. -/
theorem knightSum_identity (τ : ℝ) (W : ℕ → Ω → ℝ × (Fin k → ℝ)) (β : Fin k → ℝ) {n : ℕ}
    (hn : 0 < n) (ω : Ω) (u : Fin k → ℝ) :
    knightSum τ W β n ω u - u ⬝ᵥ wnVec τ W β n ω =
      (n : ℝ) * (mObjective (qrRho τ) W n ω (β + (Real.sqrt n)⁻¹ • u) -
        mObjective (qrRho τ) W n ω β) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    have h := Real.sq_sqrt hn'.le
    have hsp : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    field_simp
    nlinarith [h]
  simp only [knightSum, wnVec, mObjective, qrRho, knightR, hs, dotProduct_smul,
    dotProduct_sum, smul_eq_mul]
  rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm u]
  ring_nf

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- If `β̂` minimises `Mₙ`, then `û = √n(β̂ − β)` minimises `u ↦ Rₙ(u) − u'Wₙ` (`n ≥ 1`). -/
theorem knightSum_isMinOn (τ : ℝ) (W : ℕ → Ω → ℝ × (Fin k → ℝ)) (β : Fin k → ℝ) {n : ℕ}
    (hn : 0 < n) (ω : Ω) {θ : Fin k → ℝ}
    (hθ : IsMinOn (mObjective (qrRho τ) W n ω) Set.univ θ) :
    IsMinOn (fun u => knightSum τ W β n ω u - u ⬝ᵥ wnVec τ W β n ω) Set.univ
      (Real.sqrt n • (θ - β)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsp : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  intro u _
  simp only [Set.mem_ofPred_eq]
  rw [knightSum_identity τ W β hn ω, knightSum_identity τ W β hn ω]
  have e : β + (Real.sqrt n)⁻¹ • (Real.sqrt n • (θ - β)) = θ := by
    rw [smul_smul, inv_mul_cancel₀ hsp.ne', one_smul, add_sub_cancel]
  rw [e]
  have h := hθ (Set.mem_univ (β + (Real.sqrt n)⁻¹ • u))
  simp only [Set.mem_ofPred_eq] at h
  nlinarith

omit [IsProbabilityMeasure P] in
/-- The score vector is measurable. -/
theorem measurable_scoreVec (τ : ℝ) (β : Fin k → ℝ) :
    Measurable (scoreVec (k := k) τ β) := by
  have hlb : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  unfold scoreVec
  exact (WithLp.measurable_toLp 2 _).comp (((measurable_psiTau τ).comp
    (measurable_fst.sub (hlb.comp measurable_snd))).smul measurable_snd)

/-- **The score CLT** (F4 `theorem_6_3`): with the first-order condition `E[Xψ_τ(e)] = 0`,
`Wₙ = n^{-1/2} Σ Xᵢψ_τ(eᵢ) →d N(0, Ω_τ)`, `Ω_τ = E[XX'ψ_τ²]` positive semidefinite. -/
theorem wn_clt (hW : RandomSample P W) (hY1 : Integrable (fun ω => (W 0 ω).1) P)
    (hX2 : ∀ j, MemLp (fun ω => (W 0 ω).2 j) 2 P) (τ : ℝ) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, checkFn τ ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ b) ∂P) Set.univ β)
    (hatom_e : P {ω | (W 0 ω).1 - (W 0 ω).2 ⬝ᵥ β = 0} = 0) :
    (∀ (n : ℕ) (ω : Ω), WithLp.ofLp (Real.sqrt n •
      (sampleMean (fun i ω => scoreVec τ β (W i ω)) n ω -
        ∫ ω', scoreVec τ β (W 0 ω') ∂P)) = wnVec τ W β n ω) ∧
    (omegaTau P (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) τ β).PosSemidef ∧
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n •
      (sampleMean (fun i ω => scoreVec τ β (W i ω)) n ω - ∫ ω', scoreVec τ β (W 0 ω') ∂P))
      atTop id (fun _ => P)
      (multivariateGaussian 0 (omegaTau P (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) τ β)) := by
  have hW0 := hW.measurable 0
  have hXm : Measurable fun ω => (W 0 ω).2 := measurable_snd.comp hW0
  have hYm : Measurable fun ω => (W 0 ω).1 := measurable_fst.comp hW0
  have hXi : ∀ j, Integrable (fun ω => (W 0 ω).2 j) P := fun j => (hX2 j).integrable one_le_two
  have hV := hW.comp (measurable_scoreVec (k := k) τ β)
  have happ : ∀ w : ℝ × (Fin k → ℝ), ∀ j,
      scoreVec τ β w j = psiTau τ (w.1 - w.2 ⬝ᵥ β) * w.2 j := fun w j => rfl
  have hL : MemLp (fun ω => scoreVec τ β (W 0 ω)) 2 P := by
    have hg : MemLp (fun ω => (|τ| + 1) * ∑ j, |(W 0 ω).2 j|) 2 P :=
      (memLp_finsetSum _ fun j _ => (hX2 j).abs).const_mul _
    refine hg.of_le ((measurable_scoreVec τ β).comp hW0).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    refine (slutsky_norm_le_sum_abs_euclidean _).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [happ, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    unfold psiTau
    split_ifs
    · exact (abs_sub _ _).trans (by simp)
    · simp
  have hfoc : ∀ j, ∫ ω, scoreVec τ β (W 0 ω) j ∂P = 0 := by
    intro j
    simp only [happ]
    have := eq_24_16_foc hXm hYm hY1 hXi τ hmin hatom_e j
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
  have h0 : ∫ ω, scoreVec τ β (W 0 ω) ∂P = 0 := by
    ext j
    rw [clt_integral_euclidean_apply (hL.integrable one_le_two) j, hfoc j]
    rfl
  have hcov : covMat P (fun ω => scoreVec τ β (W 0 ω)) =
      omegaTau P (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) τ β := by
    ext j l
    simp only [covMat, omegaTau, Matrix.of_apply, hfoc, sub_zero]
    simp only [happ]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
  refine ⟨fun n ω => ?_, hcov ▸ clt_covMat_posSemidef hL, hcov ▸ theorem_6_3 hV hL⟩
  rw [h0, sub_zero]
  ext j
  simp only [sampleMean, wnVec, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, happ]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The sup norm of `ofLp x` is at most the Euclidean norm of `x`. -/
theorem norm_ofLp_le (x : EuclideanSpace ℝ (Fin k)) : ‖WithLp.ofLp x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun j => PiLp.norm_apply_le x j

/-- `toLp : (ℝᵏ, sup) → (ℝᵏ, Euclidean)` is Lipschitz. -/
theorem lipschitz_toLp : LipschitzWith (k : NNReal) (WithLp.toLp 2 : (Fin k → ℝ) →
    EuclideanSpace ℝ (Fin k)) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm, ← WithLp.toLp_sub]
  refine (slutsky_norm_le_sum_abs_euclidean _).trans ?_
  calc ∑ j, |(WithLp.toLp 2 (a - b) : EuclideanSpace ℝ (Fin k)) j| ≤ ∑ _j : Fin k, ‖a - b‖ :=
        Finset.sum_le_sum fun j _ => by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm (a - b) j
    _ = (k : NNReal) * ‖a - b‖ := by simp

/-- **Bahadur representation** (Hansen, proof of Theorem 24.4, by the convexity route): under
the assumptions of `theorem_24_4`, `√n(β̂_τ − β_τ) − Q_τ⁻¹Wₙ →p 0`. -/
theorem theorem_24_4_bahadur (hW : RandomSample P W) (hY1 : Integrable (fun ω => (W 0 ω).1) P)
    (hX2 : ∀ j, MemLp (fun ω => (W 0 ω).2 j) 2 P) (τ : ℝ) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, checkFn τ ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ b) ∂P) Set.univ β)
    {f₀ : (Fin k → ℝ) → ℝ} (hf₀m : Measurable f₀) {D : ℝ} (hf₀b : ∀ x, |f₀ x| ≤ D)
    (hlip : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), ∀ a b,
      |cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) a -
        cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) b| ≤ D * |a - b|)
    (hderiv : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), HasDerivAt
      (cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x)) (f₀ x) (x ⬝ᵥ β))
    (hQ : (qTau P (fun ω => (W 0 ω).2) f₀).PosDef) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : ∀ n ω, IsMinOn (mObjective (qrRho τ) W n ω) Set.univ (θh n ω)) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n • (θh n ω - β) -
      (qTau P (fun ω => (W 0 ω).2) f₀)⁻¹.mulVec (wnVec τ W β n ω)) atTop (fun _ => 0) := by
  set Q := qTau P (fun ω => (W 0 ω).2) f₀ with hQdef
  have hW0 := hW.measurable 0
  have hXm : Measurable fun ω => (W 0 ω).2 := measurable_snd.comp hW0
  have hYm : Measurable fun ω => (W 0 ω).1 := measurable_fst.comp hW0
  have hlb : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hatom : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2),
      ∀ y, condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x {y} = 0 := by
    filter_upwards [hlip] with x hx
    exact noatom_of_lipschitz hx
  have hatom_e := noatom_resid hXm hYm hlb hatom
  obtain ⟨hwn, -, hclt⟩ := wn_clt hW hY1 hX2 τ hmin hatom_e
  have hOp := stochorder_isOpOne_of_tendstoInDistribution hclt
  obtain ⟨lam, hlam, hlamb⟩ := quad_lower_bound hQ
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have hQα : ∀ w : Fin k → ℝ, Q.mulVec (Q⁻¹.mulVec w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  set L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Q⁻¹) with hLdef
  have hLb : ∀ w : Fin k → ℝ, ‖Q⁻¹.mulVec w‖ ≤ ‖L‖ * ‖w‖ := fun w => by
    simpa [hLdef] using L.le_opNorm w
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨M, hM⟩ := hOp (η / 2) hη2
  set M' := max M 0 with hM'
  set δ := ε / 2 with hδ
  have hδpos : 0 < δ := by positivity
  set Δ := lam * δ ^ 2 / 8 with hΔ
  have hΔpos : 0 < Δ := by positivity
  set K : Set (Fin k → ℝ) := closedBall 0 (‖L‖ * M' + δ) with hK
  have hU := (convexity_lemma_convex isOpen_univ convex_univ
    (fun n ω => knightSum_convex τ W β n ω) (S₀ := fun u => 1 / 2 * (u ⬝ᵥ Q.mulVec u))
    (fun u _ => knightSum_tendsto hW hY1 hX2 τ β hf₀m hf₀b hlip hderiv u)
    (isCompact_closedBall (0 : Fin k → ℝ) (‖L‖ * M' + δ)) (Set.subset_univ _)).1
  have hU' := ENNReal.tendsto_nhds_zero.1 (hU Δ hΔpos) (η / 2) hη2
  filter_upwards [hM, hU', eventually_gt_atTop 0] with n hn1 hn2 hn3
  calc P {ω | ε ≤ dist (Real.sqrt n • (θh n ω - β) - Q⁻¹.mulVec (wnVec τ W β n ω)) 0}
      ≤ P ({ω | M < ‖Real.sqrt n • (sampleMean (fun i ω => scoreVec τ β (W i ω)) n ω -
          ∫ ω', scoreVec τ β (W 0 ω') ∂P)‖} ∪
        {ω | ∃ u ∈ K, Δ ≤ dist (knightSum τ W β n ω u) (1 / 2 * (u ⬝ᵥ Q.mulVec u))}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_and,
          not_le] at hcon
        obtain ⟨hW1, hK1⟩ := hcon
        simp only [Set.mem_ofPred_eq, dist_zero_right] at hω
        set wn := wnVec τ W β n ω with hwndef
        set α := Q⁻¹.mulVec wn with hαdef
        have hwnM : ‖wn‖ ≤ M' := by
          rw [hwndef, ← hwn n ω]
          exact (norm_ofLp_le _).trans (hW1.trans (le_max_left _ _))
        have hαM : ‖α‖ ≤ ‖L‖ * M' :=
          (hLb wn).trans (mul_le_mul_of_nonneg_left hwnM (norm_nonneg _))
        have hball : closedBall α δ ⊆ K := by
          intro u hu
          rw [hK, mem_closedBall, dist_zero_right]
          rw [mem_closedBall, dist_eq_norm] at hu
          calc ‖u‖ = ‖(u - α) + α‖ := by rw [sub_add_cancel]
            _ ≤ ‖u - α‖ + ‖α‖ := norm_add_le _ _
            _ ≤ δ + ‖L‖ * M' := add_le_add hu hαM
            _ = ‖L‖ * M' + δ := add_comm _ _
        -- the convex criterion `u ↦ Rₙ(u) − u'Wₙ`
        set lin : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun u => u ⬝ᵥ wn
            map_add' := fun a b => add_dotProduct a b wn
            map_smul' := fun c a => smul_dotProduct c a wn } with hlin
        have hconv : ConvexOn ℝ Set.univ (fun u => knightSum τ W β n ω u - u ⬝ᵥ wn) :=
          (knightSum_convex τ W β n ω).sub (lin.concaveOn convex_univ)
        have hclose : ∀ u ∈ closedBall α δ, |(knightSum τ W β n ω u - u ⬝ᵥ wn) -
            (1 / 2 * (u ⬝ᵥ Q.mulVec u) - u ⬝ᵥ wn)| ≤ Δ := by
          intro u hu
          have := hK1 u (hball hu)
          rw [Real.dist_eq] at this
          rw [show knightSum τ W β n ω u - u ⬝ᵥ wn - (1 / 2 * (u ⬝ᵥ Q.mulVec u) - u ⬝ᵥ wn) =
            knightSum τ W β n ω u - 1 / 2 * (u ⬝ᵥ Q.mulVec u) by ring]
          exact this.le
        have h4 : 4 * Δ < lam * δ ^ 2 := by
          rw [hΔ]
          nlinarith [mul_pos hlam (pow_pos hδpos 2)]
        have hd := argmin_close hconv hQ.isHermitian hlamb (hQα wn) hδpos h4 hclose
          (knightSum_isMinOn τ W β hn3 ω (hθh n ω))
        rw [dist_eq_norm] at hd
        linarith
    _ ≤ P {ω | M < ‖Real.sqrt n • (sampleMean (fun i ω => scoreVec τ β (W i ω)) n ω -
          ∫ ω', scoreVec τ β (W 0 ω') ∂P)‖} +
        P {ω | ∃ u ∈ K, Δ ≤ dist (knightSum τ W β n ω u) (1 / 2 * (u ⬝ᵥ Q.mulVec u))} :=
        measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hn1 hn2
    _ = η := ENNReal.add_halves η

/-- **Theorem 24.4** (Hansen, p. 798): **asymptotic distribution of the quantile regression
estimator.** Let `(Yᵢ, Xᵢ)` be i.i.d. with `E|Y| < ∞`, `E‖X‖² < ∞`; let `β_τ` be the best linear
quantile predictor (24.16); let the conditional distribution function of `Y` given `X = x` be
`D`-Lipschitz (a conditional density bounded by `D`) and differentiable at `x'β_τ` with
derivative `f_τ(0 | x)` (`|f_τ(0 | x)| ≤ D`), and let `Q_τ = E[XX'f_τ(0 | X)] ≻ 0` (24.18). If
`β̂_τ` is a measurable minimiser of `Mₙ(·; τ)` over `ℝᵏ`, then
`√n(β̂_τ − β_τ) →d N(0, V_τ)`, `V_τ = Q_τ⁻¹Ω_τQ_τ⁻¹`, `Ω_τ = E[XX'ψ_τ²]`. -/
theorem theorem_24_4 (hW : RandomSample P W) (hY1 : Integrable (fun ω => (W 0 ω).1) P)
    (hX2 : ∀ j, MemLp (fun ω => (W 0 ω).2 j) 2 P) (τ : ℝ) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, checkFn τ ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ b) ∂P) Set.univ β)
    {f₀ : (Fin k → ℝ) → ℝ} (hf₀m : Measurable f₀) {D : ℝ} (hf₀b : ∀ x, |f₀ x| ≤ D)
    (hlip : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), ∀ a b,
      |cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) a -
        cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) b| ≤ D * |a - b|)
    (hderiv : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), HasDerivAt
      (cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x)) (f₀ x) (x ⬝ᵥ β))
    (hQ : (qTau P (fun ω => (W 0 ω).2) f₀).PosDef) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : ∀ n ω, IsMinOn (mObjective (qrRho τ) W n ω) Set.univ (θh n ω))
    (hθm : ∀ n, Measurable (θh n)) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - β)))
      atTop id (fun _ => P)
      (multivariateGaussian 0 ((qTau P (fun ω => (W 0 ω).2) f₀)⁻¹ *
        omegaTau P (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) τ β *
          ((qTau P (fun ω => (W 0 ω).2) f₀)⁻¹).transpose)) := by
  set Q := qTau P (fun ω => (W 0 ω).2) f₀ with hQdef
  have hW0 := hW.measurable 0
  have hXm : Measurable fun ω => (W 0 ω).2 := measurable_snd.comp hW0
  have hYm : Measurable fun ω => (W 0 ω).1 := measurable_fst.comp hW0
  have hlb : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hatom : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2),
      ∀ y, condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x {y} = 0 := by
    filter_upwards [hlip] with x hx
    exact noatom_of_lipschitz hx
  have hatom_e := noatom_resid hXm hYm hlb hatom
  obtain ⟨hwn, hpsd, hclt⟩ := wn_clt hW hY1 hX2 τ hmin hatom_e
  have hA : PlimMat P (fun _ _ => Q⁻¹) Q⁻¹ := fun i j =>
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hα := lemma_2_4_c_gaussian hpsd hclt hA (fun n =>
    ((Econometrics.Asymptotics.slutsky_continuous_mulVecE Q⁻¹).measurable.comp_aemeasurable
      (hclt.forall_aemeasurable n)))
  have hbah := theorem_24_4_bahadur hW hY1 hX2 τ hmin hf₀m hf₀b hlip hderiv hQ hθh
  have hdiff := modes_tendstoInMeasure_comp_lipschitz lipschitz_toLp hbah
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hα ?_ fun n =>
    (show Measurable fun ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - β)) from
      (WithLp.measurable_toLp 2 _).comp (((hθm n).sub_const β).const_smul
        (Real.sqrt (n : ℝ)))).aemeasurable
  convert hdiff using 1
  · funext n ω
    simp only [Pi.sub_apply, mulVecE, ← hwn n ω, WithLp.toLp_sub]
    rfl
  · funext ω
    simp

end Hansen.QuantileRegression
