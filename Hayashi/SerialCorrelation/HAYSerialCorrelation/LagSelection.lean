/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.SUR
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Choice of lag length and estimation of VARs

Hayashi, *Econometrics* (2000), §6.4, pp. 394–398.

* **The general-to-specific sequential `t` rule** (p. 395): `p̂` is the largest `j ≤ p_max`
  whose last-lag `t`-statistic is significant (`seqT`). Hayashi's (6.4.6): if the `t`-test of the
  true last lag is consistent, `P(p̂ < p) → 0` (`eq_6_4_6_under`); if `p < p_max` and the last
  `t`-statistic of the `p_max`-lag regression is asymptotically `N(0, 1)`, the probability of
  overfitting stays bounded away from zero (`eq_6_4_6_over`; the book's `lim P(p̂ > p) > 0`, whose
  limit need not exist in general, is proved as `liminf P(p̂ > p) ≥ P(|Z| > c) > 0`). The
  Gaussian tail and Portmanteau facts used are `lagsel_tail_tendsto`, `lagsel_tail_pos`.
* **Information criteria** (6.4.7) (`infoCrit`) and claim (1), p. 397: `p̂_BIC ≤ p̂_AIC` for every
  sample once `n − p_max ≥ 8` (`claim_6_4_1`): an algebraic fact, true for any criterion of the
  form `f(j) + Cπ(j)` with a strictly increasing penalty `π` and `C_BIC > C_AIC`
  (`lagsel_argmin_mono`), because `log 8 > 2` (`lagsel_log_eight`). The multivariate
  criterion (6.4.12) (`infoCritVAR`) has the same property (`claim_6_4_1_var`).
  Claim (2), (6.4.8) (BIC consistency, cited to Lütkepohl), is not formalised.
* **VARs** (6.4.9)–(6.4.11): the `M` equations share the regressors
  `x_t = (1, y_{t−1}', …, y_{t−p}')'` (`varRegressors`); with Chapter 4's multivariate
  regression model, efficient GMM is equation-by-equation OLS and
  `Avar(δ̂) = Ω ⊗ E(x_tx_t')⁻¹` (`eq_6_4_9`, `eq_6_4_10`, corollaries of Chapter 4's `mvr_ols`
  and `eq_4_5_22`); (6.4.11) is `varOmegaHat`.
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ### The sequential `t` rule and (6.4.6) -/

/-- Hayashi, p. 395: the general-to-specific sequential `t` rule. Given the last-lag
`t`-statistics `T j` of the `j`-lag autoregressions and the critical value `c`, the chosen lag
length is the largest `j ∈ {1, …, p_max}` with `|T j| > c`, and `0` if there is none. -/
noncomputable def seqT (pmax : ℕ) (c : ℝ) (T : ℕ → ℝ) : ℕ :=
  ((Finset.Icc 1 pmax).filter fun j => c < |T j|).sup id

/-- If the `p`-th lag is significant, the rule selects at least `p`. -/
theorem lagsel_le_seqT {pmax p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ pmax) {c : ℝ} {T : ℕ → ℝ}
    (hT : c < |T p|) : p ≤ seqT pmax c T :=
  Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp1, hp⟩, hT⟩)

/-- If the last lag `p_max` is significant, the rule selects `p_max`. -/
theorem lagsel_seqT_eq_max {pmax : ℕ} (hp : 1 ≤ pmax) {c : ℝ} {T : ℕ → ℝ}
    (hT : c < |T pmax|) : seqT pmax c T = pmax := by
  refine le_antisymm (Finset.sup_le fun j hj => ?_) (lagsel_le_seqT hp le_rfl hT)
  exact (Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Hayashi, (6.4.6), first part (p. 395): if the `t`-test on the true last lag `φ_p ≠ 0` is
consistent, `P(|T_p| ≤ c) → 0`, then the sequential `t` rule never underfits in large samples:
`P(p̂ < p) → 0`. -/
theorem eq_6_4_6_under {pmax p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ pmax) {c : ℝ}
    {T : ℕ → ℕ → Ω → ℝ}
    (hcons : Tendsto (fun n => P {ω | |T p n ω| ≤ c}) atTop (𝓝 0)) :
    Tendsto (fun n => P {ω | seqT pmax c (fun j => T j n ω) < p}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcons
    (fun n => bot_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra h
  exact absurd (lagsel_le_seqT hp1 hp (not_le.1 h)) (not_le.2 hω)

/-- The Gaussian tail `P(|Z| > c)` is positive. -/
theorem lagsel_tail_pos (c : ℝ) : 0 < gaussianReal 0 1 {z : ℝ | c < |z|} := by
  have hsub : Set.Ioi |c| ⊆ {z : ℝ | c < |z|} := fun z hz =>
    lt_of_le_of_lt (le_abs_self c) (lt_of_lt_of_le hz (le_abs_self z))
  have hvol : volume (Set.Ioi |c|) ≠ 0 := by simp
  have h0 : gaussianReal 0 1 (Set.Ioi |c|) ≠ 0 := fun h =>
    hvol (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
  exact lt_of_lt_of_le (pos_iff_ne_zero.2 h0) (measure_mono hsub)

/-- Portmanteau: if `T_n →d N(0, 1)`, then `P(|T_n| > c) → P(|Z| > c)` (the boundary
`{|z| = c}` is Gaussian-null). -/
theorem lagsel_tail_tendsto {T : ℕ → Ω → ℝ}
    (hT : TendstoInDistribution T atTop id (fun _ => P) (gaussianReal 0 1)) (c : ℝ) :
    Tendsto (fun n => P {ω | c < |T n ω|}) atTop (𝓝 (gaussianReal 0 1 {z : ℝ | c < |z|})) := by
  set E : Set ℝ := {z : ℝ | c < |z|}
  have hEm : MeasurableSet E := measurableSet_lt measurable_const continuous_abs.measurable
  have hfr : frontier E ⊆ {c, -c} := by
    have hcl : closure E ⊆ {z : ℝ | c ≤ |z|} :=
      closure_minimal (fun z (hz : c < |z|) => (le_of_lt hz : c ≤ |z|))
        (isClosed_le continuous_const continuous_abs)
    have hint : {z : ℝ | c < |z|} ⊆ interior E :=
      interior_maximal le_rfl (isOpen_lt continuous_const continuous_abs)
    intro z hz
    have h1 : c ≤ |z| := hcl hz.1
    have h2 : ¬ c < |z| := fun h => hz.2 (hint h)
    have h3 : |z| = c := le_antisymm (not_lt.1 h2) h1
    have hc0 : 0 ≤ c := h3 ▸ abs_nonneg z
    rcases (abs_eq hc0).1 h3 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hnull : gaussianReal 0 1 (frontier E) = 0 := by
    refine measure_mono_null hfr ?_
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero (Set.Finite.measure_zero (by simp) _)
  have key := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hT.tendsto
    (E := E) (by simpa using hnull)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at key
  refine key.congr fun n => ?_
  rw [Measure.map_apply₀ (hT.forall_aemeasurable n) hEm.nullMeasurableSet]
  rfl

/-- Hayashi, (6.4.6), second part (p. 395): if `p < p_max` and the `t`-statistic of the
(truly zero) last lag of the `p_max`-lag regression is asymptotically `N(0, 1)`, then the rule
overfits with probability bounded away from zero: `liminf P(p̂ > p) ≥ P(|Z| > c) > 0`, so in
particular `P(p̂ > p) ≥ P(|Z| > c)/2 > 0` for all large `n`. -/
theorem eq_6_4_6_over {pmax p : ℕ} (hp : p < pmax) {c : ℝ} {T : ℕ → ℕ → Ω → ℝ}
    (hnull : TendstoInDistribution (T pmax) atTop id (fun _ => P) (gaussianReal 0 1)) :
    0 < gaussianReal 0 1 {z : ℝ | c < |z|} ∧
      ∀ᶠ n in atTop, gaussianReal 0 1 {z : ℝ | c < |z|} / 2 ≤
        P {ω | p < seqT pmax c (fun j => T j n ω)} := by
  have hpos := lagsel_tail_pos c
  refine ⟨hpos, ?_⟩
  have ht := lagsel_tail_tendsto hnull c
  have hfin : gaussianReal 0 1 {z : ℝ | c < |z|} ≠ ∞ := measure_ne_top _ _
  have hlt : gaussianReal 0 1 {z : ℝ | c < |z|} / 2 < gaussianReal 0 1 {z : ℝ | c < |z|} :=
    ENNReal.half_lt_self hpos.ne' hfin
  filter_upwards [ht.eventually (lt_mem_nhds hlt)] with n hn
  refine hn.le.trans (measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [lagsel_seqT_eq_max (by omega) hω]
  exact hp

/-! ### Information criteria (6.4.7) and claim (1) -/

/-- Hayashi, **(6.4.7)** (p. 396): the information criterion `log(SSR_j/N) + (j + 1)C(N)/N`
(`C = 2` for the AIC, `C = log N` for the BIC; `N` is the sample size used, `n − p_max` for the
fixed sample). -/
noncomputable def infoCrit (N C : ℝ) (ssr : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.log (ssr j / N) + ((j : ℝ) + 1) * C / N

/-- The minimisers of `f + C·π` move down as `C` increases, for any strictly increasing penalty
`π`: if `a` minimises `f + C₁π` and `b` minimises `f + C₂π` over `{0, …, p_max}` with
`C₁ < C₂`, then `b ≤ a`. -/
theorem lagsel_argmin_mono {pmax : ℕ} (f π : ℕ → ℝ) (hπ : StrictMono π) {C₁ C₂ : ℝ}
    (hC : C₁ < C₂) {a b : ℕ} (ha : a ≤ pmax) (hb : b ≤ pmax)
    (hamin : ∀ j ≤ pmax, f a + C₁ * π a ≤ f j + C₁ * π j)
    (hbmin : ∀ j ≤ pmax, f b + C₂ * π b ≤ f j + C₂ * π j) : b ≤ a := by
  by_contra h
  have hab : a < b := not_le.1 h
  have h1 := hamin b hb
  have h2 := hbmin a ha
  have hπab : π a < π b := hπ hab
  nlinarith

/-- `log 8 > 2`, i.e. `e² < 8`. -/
theorem lagsel_log_eight : 2 < Real.log 8 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith [Real.exp_pos 1]

/-- Hayashi, claim (1), p. 397: with the fixed sample `t = p_max + 1, …, n` and `N = n − p_max`
in place of `n` in (6.4.7), `p̂_BIC ≤ p̂_AIC` for any sample once `n ≥ p_max + 8` (for any
minimisers `p̂_AIC`, `p̂_BIC` of the two criteria over `0, …, p_max`). -/
theorem claim_6_4_1 {n pmax : ℕ} (hn : pmax + 8 ≤ n) (ssr : ℕ → ℝ) {a b : ℕ} (ha : a ≤ pmax)
    (hb : b ≤ pmax)
    (haic : ∀ j ≤ pmax, infoCrit ((n : ℝ) - pmax) 2 ssr a ≤
      infoCrit ((n : ℝ) - pmax) 2 ssr j)
    (hbic : ∀ j ≤ pmax, infoCrit ((n : ℝ) - pmax) (Real.log ((n : ℝ) - pmax)) ssr b ≤
      infoCrit ((n : ℝ) - pmax) (Real.log ((n : ℝ) - pmax)) ssr j) : b ≤ a := by
  set N : ℝ := (n : ℝ) - pmax
  have hN8 : (8 : ℝ) ≤ N := by
    have : ((pmax + 8 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    simp only [N]
    linarith
  have hN : 0 < N := by linarith
  have hL : 2 < Real.log N :=
    lagsel_log_eight.trans_le (Real.log_le_log (by norm_num) hN8)
  refine lagsel_argmin_mono (pmax := pmax) (fun j => Real.log (ssr j / N))
    (fun j => ((j : ℝ) + 1) / N) (fun i j hij => ?_) (C₁ := 2) (C₂ := Real.log N) hL ha hb
    (fun j hj => ?_) (fun j hj => ?_)
  · have : (i : ℝ) < j := by exact_mod_cast hij
    exact div_lt_div_of_pos_right (by linarith) hN
  · have := haic j hj
    simp only [infoCrit] at this
    convert this using 2 <;> ring
  · have := hbic j hj
    simp only [infoCrit] at this
    convert this using 2 <;> ring

/-- Hayashi, **(6.4.12)** (p. 398): the multivariate information criterion
`log|Ω̂(k)| + (kM² + M)C(n)/n` for a VAR(k) in `M` variables (`ldet k = log|Ω̂(k)|`). -/
noncomputable def infoCritVAR (n C : ℝ) (M : ℕ) (ldet : ℕ → ℝ) (k : ℕ) : ℝ :=
  ldet k + ((k : ℝ) * M ^ 2 + M) * C / n

/-- Hayashi, p. 398: claim (1) holds for the multivariate criterion (6.4.12) as well:
`p̂_BIC ≤ p̂_AIC` whenever `n ≥ 8` (and `M ≥ 1`). -/
theorem claim_6_4_1_var {n : ℝ} (hn : 8 ≤ n) {M : ℕ} (hM : 1 ≤ M) (ldet : ℕ → ℝ) {pmax a b : ℕ}
    (ha : a ≤ pmax) (hb : b ≤ pmax)
    (haic : ∀ j ≤ pmax, infoCritVAR n 2 M ldet a ≤ infoCritVAR n 2 M ldet j)
    (hbic : ∀ j ≤ pmax, infoCritVAR n (Real.log n) M ldet b ≤
      infoCritVAR n (Real.log n) M ldet j) : b ≤ a := by
  have hn0 : 0 < n := by linarith
  have hL : 2 < Real.log n := lagsel_log_eight.trans_le (Real.log_le_log (by norm_num) hn)
  have hM' : (0 : ℝ) < (M : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    positivity
  refine lagsel_argmin_mono (pmax := pmax) ldet (fun k => ((k : ℝ) * M ^ 2 + M) / n)
    (fun i j hij => ?_) (C₁ := 2) (C₂ := Real.log n) hL ha hb (fun j hj => ?_) (fun j hj => ?_)
  · have : (i : ℝ) < j := by exact_mod_cast hij
    exact div_lt_div_of_pos_right (by nlinarith) hn0
  · have := haic j hj
    simp only [infoCritVAR] at this
    convert this using 2 <;> ring
  · have := hbic j hj
    simp only [infoCritVAR] at this
    convert this using 2 <;> ring

/-! ### VARs (6.4.9)–(6.4.11) -/

open Hayashi.LargeSampleTheory Hayashi.MultipleEquationGMM Econometrics.Asymptotics in
/-- Hayashi, (6.4.9), p. 397: the common regressors of the `M` VAR(p) equations,
`x_t = (1, y_{t−1}', …, y_{t−p}')'`, indexed by `none` (the constant) and `(j, m)`
(the `m`-th variable at lag `j + 1`); here for observation `t ∈ ℕ` of a process `y` on `ℤ`. -/
noncomputable def varRegressors {M : Type*} (p : ℕ) (y : ℤ → Ω → EuclideanSpace ℝ M) (t : ℕ)
    (ω : Ω) : EuclideanSpace ℝ (Option (Fin p × M)) :=
  WithLp.toLp 2 fun a => match a with
    | none => 1
    | some (j, m) => y ((t : ℤ) - ((j : ℕ) + 1 : ℕ)) ω m

omit [MeasurableSpace Ω] in
open Hayashi.LargeSampleTheory Hayashi.MultipleEquationGMM Econometrics.Asymptotics in
/-- Hayashi, (6.4.9) and p. 398: the VAR is an `M`-equation system with common regressors, so
multiple-equation GMM with any nonsingular weighting matrix (SUR in particular) is
equation-by-equation OLS: the `m`-th block is `S_xx⁻¹s_xy,m` (Chapter 4's `mvr_ols`). -/
theorem eq_6_4_9 {M : Type*} [Fintype M] [DecidableEq M] {p : ℕ}
    (yv : ℤ → Ω → EuclideanSpace ℝ M)
    (W : ℕ → Ω → Matrix (Σ _ : M, Option (Fin p × M)) (Σ _ : M, Option (Fin p × M)) ℝ) (n : ℕ)
    (ω : Ω) (hxx : (sxx (varRegressors p yv) n ω).det ≠ 0) (hW : (W n ω).det ≠ 0) (m : M)
    (a : Option (Fin p × M)) :
    meEst (kk := fun _ => Option (Fin p × M)) (ll := fun _ => Option (Fin p × M))
        (fun m (t : ℕ) ω => yv t ω m) (fun _ => varRegressors p yv)
        (fun _ => varRegressors p yv) W n ω ⟨m, a⟩ =
      mulVecE (sxx (varRegressors p yv) n ω)⁻¹
        (sxy (fun (t : ℕ) ω => yv t ω m) (varRegressors p yv) n ω) a :=
  mvr_ols _ _ W n ω hxx hW m a

open Hayashi.LargeSampleTheory Hayashi.MultipleEquationGMM Econometrics.Asymptotics in
/-- Hayashi, **(6.4.10)**, p. 398: under the conditions of the multivariate regression model
of §4.5 (Assumptions 4.5 and 4.7 with error covariance `Ω`), the efficient GMM estimator of the
stacked VAR coefficients has `Avar(δ̂) = Ω ⊗ E(x_tx_t')⁻¹` (Chapter 4's (4.5.22)). -/
theorem eq_6_4_10 {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M] {p : ℕ}
    {yv : ℤ → Ω → EuclideanSpace ℝ M} {δ : M → EuclideanSpace ℝ (Option (Fin p × M))}
    {σ : Matrix M M ℝ} (hx : ∀ t, Measurable (varRegressors p yv t))
    (h5 : Assumption45 (kk := fun _ => Option (Fin p × M)) (ll := fun _ => Option (Fin p × M)) P
      (fun m (t : ℕ) ω => yv t ω m) (fun _ => varRegressors p yv) (fun _ => varRegressors p yv) δ)
    (h47 : Assumption47 (kk := fun _ => Option (Fin p × M)) (ll := fun _ => Option (Fin p × M)) P
      (fun m (t : ℕ) ω => yv t ω m) (fun _ => varRegressors p yv) (fun _ => varRegressors p yv) δ
      σ) :
    ((meSigmaXZ P (fun _ => varRegressors p yv) (fun _ => varRegressors p yv)).transpose *
      (meSmat (kk := fun _ => Option (Fin p × M)) (ll := fun _ => Option (Fin p × M)) P
        (fun m (t : ℕ) ω => yv t ω m) (fun _ => varRegressors p yv)
        (fun _ => varRegressors p yv) δ)⁻¹ *
        meSigmaXZ P (fun _ => varRegressors p yv) (fun _ => varRegressors p yv))⁻¹ =
      kronS σ (sigmaXX P (varRegressors p yv))⁻¹ :=
  eq_4_5_22 hx h5 h47

end Hayashi.SerialCorrelation
