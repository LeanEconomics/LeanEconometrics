/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANQuantileRegression.Covariance

/-!
# Identification of the best linear quantile predictor (Hansen, proof of Theorem 24.3,
pp. 808–809)

Hansen shows that `β_τ` uniquely minimises `M(β) = E ρ_τ(Y − X'β)` from convexity and the
Hessian `∂²M/∂β∂β' = E[XX' f_τ(X'(β − β_τ) | X)]` (24.21)–(24.22), positive definite at `β_τ`
by (24.18). The argument here needs only first-order information and uses Knight's remainder
`r(e, s) = ρ_τ(e − s) − ρ_τ(e) + sψ_τ(e)` (`knightR`):

* `0 ≤ r(e, s) ≤ |s| 1{|e| ≤ |s|}` (`knightR_nonneg`, `knightR_le`);
* for a law `μ` without atoms, `∫ r(y − θ, s) dμ = G(θ + s) − G(θ) − s(F(θ) − τ)` with
  `G(φ) = ∫ ρ_τ(y − φ) dμ` (`knightR_integral`), and it is at least
  `(s/2)(F(θ + s/2) − F(θ))` (`knightR_integral_ge`);
* `E r(e, tX'v) = M(β_τ + tv) − M(β_τ) + tE[X'vψ_τ(e)]` and the last term vanishes by the
  first-order condition (`eq_24_16_foc`).

**Identification** (`beta_tau_unique`): if `β_τ` minimises `M`, the conditional distribution of
`Y` given `X = x` has no atoms and its distribution function has derivative `f_τ(0 | x)` at
`x'β_τ`, and `Q_τ = E[XX'f_τ(0 | X)] ≻ 0` (24.18), then `β_τ` is the unique minimiser.

**Corrections.** (i) Hansen's Theorem 24.3 assumes only a bounded conditional density; the
uniqueness step evaluates `f_τ(0 | x)`, which needs the conditional distribution function to be
differentiable at the quantile (a density continuous at `0`, assumed only in Theorem 24.4).
(ii) p. 809: "(24.22) is bounded below `E[XX']D`" should read "bounded above by"
(`eq_24_22_bound`).
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology
open Hansen.MEstimators (checkFn example_quantile_convex)

/-- Knight's remainder `r(e, s) = ρ_τ(e − s) − ρ_τ(e) + sψ_τ(e)`. -/
noncomputable def knightR (τ e s : ℝ) : ℝ := checkFn τ (e - s) - checkFn τ e + s * psiTau τ e

/-- `r(e, s) ≥ 0` (the subgradient inequality). -/
theorem knightR_nonneg (τ e s : ℝ) : 0 ≤ knightR τ e s := by
  have := checkFn_subgrad τ e (e - s)
  unfold knightR
  rw [show e - s - e = -s by ring] at this
  linarith

/-- `r(e, s) ≤ |s| 1{|e| ≤ |s|}`. -/
theorem knightR_le (τ e s : ℝ) :
    knightR τ e s ≤ |s| * (if |e| ≤ |s| then 1 else 0) := by
  unfold knightR
  rw [checkFn_eq_mul_psi, checkFn_eq_mul_psi]
  split_ifs with h
  · rw [mul_one]
    rcases lt_or_ge e 0 with he | he <;> rcases lt_or_ge (e - s) 0 with hes | hes
    · rw [psiTau_of_neg he, psiTau_of_neg hes]
      nlinarith [abs_nonneg s, le_abs_self s, neg_abs_le s]
    · rw [psiTau_of_neg he, psiTau_of_nonneg hes]
      nlinarith [abs_nonneg s, le_abs_self s, neg_abs_le s, abs_le.1 h]
    · rw [psiTau_of_nonneg he, psiTau_of_neg hes]
      nlinarith [abs_nonneg s, le_abs_self s, neg_abs_le s, abs_le.1 h]
    · rw [psiTau_of_nonneg he, psiTau_of_nonneg hes]
      nlinarith [abs_nonneg s, le_abs_self s, neg_abs_le s]
  · rw [mul_zero]
    push Not at h
    rcases lt_or_ge e 0 with he | he
    · have hes : e - s < 0 := by
        rw [abs_of_neg he] at h
        linarith [neg_abs_le s]
      rw [psiTau_of_neg he, psiTau_of_neg hes]
      ring_nf
      exact le_refl _
    · have hes : 0 ≤ e - s := by
        rw [abs_of_nonneg he] at h
        linarith [le_abs_self s]
      rw [psiTau_of_nonneg he, psiTau_of_nonneg hes]
      ring_nf
      exact le_refl _

/-- Knight's remainder is jointly measurable in `(e, s)`. -/
theorem measurable_knightR (τ : ℝ) : Measurable fun p : ℝ × ℝ => knightR τ p.1 p.2 := by
  unfold knightR
  have hc := (continuous_checkFn τ).measurable
  exact ((hc.comp (measurable_fst.sub measurable_snd)).sub (hc.comp measurable_fst)).add
    (measurable_snd.mul ((measurable_psiTau τ).comp measurable_fst))

/-- `|r(e, s)| ≤ (|τ| + 1)·|s|·3` (a crude bound for integrability, any `τ`). -/
theorem abs_knightR_le (τ e s : ℝ) : |knightR τ e s| ≤ 3 * (|τ| + 1) * |s| := by
  rw [abs_of_nonneg (knightR_nonneg τ e s)]
  unfold knightR
  have h1 : checkFn τ (e - s) - checkFn τ e ≤ |checkFn τ (e - s) - checkFn τ e| := le_abs_self _
  have hL : |checkFn τ (e - s) - checkFn τ e| ≤ (|τ| + 1) * |s| := by
    rw [Hansen.MEstimators.example_quantile_max, Hansen.MEstimators.example_quantile_max]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [← mul_sub, abs_mul, show e - s - e = -s by ring, abs_neg]
      exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg τ]) (abs_nonneg s)
    · rw [← mul_sub, abs_mul, show e - s - e = -s by ring, abs_neg]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by simp)) (abs_nonneg s)
  have h2 : s * psiTau τ e ≤ |s| * (|τ| + 1) := by
    have := le_abs_self (s * psiTau τ e)
    rw [abs_mul] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg s))
    unfold psiTau
    split_ifs
    · exact (abs_sub _ _).trans (by simp)
    · simp
  nlinarith [abs_nonneg s, abs_nonneg τ]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- `∫ r(y − θ, s) dμ = G(θ + s) − G(θ) − s(F(θ) − τ)` for a law without an atom at `θ`. -/
theorem knightR_integral (hμ : Integrable id μ) (τ : ℝ) {θ : ℝ} (hθ : μ {θ} = 0) (s : ℝ) :
    ∫ y, knightR τ (y - θ) s ∂μ = ∫ y, checkFn τ (y - (θ + s)) ∂μ -
      ∫ y, checkFn τ (y - θ) ∂μ - s * (cdf μ θ - τ) := by
  unfold knightR
  have e : ∀ y, y - θ - s = y - (θ + s) := fun y => by ring
  simp only [e]
  have h1 : ∫ y, (checkFn τ (y - (θ + s)) - checkFn τ (y - θ) + s * psiTau τ (y - θ)) ∂μ =
      ∫ y, (checkFn τ (y - (θ + s)) - checkFn τ (y - θ)) ∂μ + ∫ y, s * psiTau τ (y - θ) ∂μ :=
    integral_add ((pop_integrable_check hμ τ _).sub (pop_integrable_check hμ τ _))
      ((pop_integrable_psi τ θ).const_mul s)
  have h2 : ∫ y, (checkFn τ (y - (θ + s)) - checkFn τ (y - θ)) ∂μ =
      ∫ y, checkFn τ (y - (θ + s)) ∂μ - ∫ y, checkFn τ (y - θ) ∂μ :=
    integral_sub (pop_integrable_check hμ τ _) (pop_integrable_check hμ τ _)
  rw [h1, h2, integral_const_mul, pop_integral_psi]
  have hIio : μ.real (Set.Iio θ) = cdf μ θ := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' hθ)]
  rw [hIio]
  ring

/-- `∫ r(y − θ, s) dμ ≥ (s/2)(F(θ + s/2) − F(θ))` for a law without atoms. -/
theorem knightR_integral_ge (hμ : Integrable id μ) (τ : ℝ) (hatom : ∀ y, μ {y} = 0)
    (θ s : ℝ) :
    s / 2 * (cdf μ (θ + s / 2) - cdf μ θ) ≤ ∫ y, knightR τ (y - θ) s ∂μ := by
  rw [knightR_integral hμ τ (hatom θ) s]
  have hIio : ∀ x, μ.real (Set.Iio x) = cdf μ x := fun x => by
    rw [cdf_eq_real, measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' (hatom x))]
  have h1 := pop_bound_left hμ τ (θ + s) (θ + s / 2)
  have h2 := pop_bound_left hμ τ (θ + s / 2) θ
  rw [hIio] at h1 h2
  nlinarith

/-! ### Iterated integrals over the conditional distribution -/

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The law of total expectation through the conditional distribution:
`E f(X, Y) = ∫ ∫ f(x, y) dF(y | x) dP_X(x)`, and the inner integral is `P_X`-integrable. -/
theorem cond_iterated {X : Ω → E} {Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {f : E × ℝ → ℝ} (hfm : Measurable f) (hfi : Integrable (fun ω => f (X ω, Y ω)) P) :
    ∫ ω, f (X ω, Y ω) ∂P = ∫ x, ∫ y, f (x, y) ∂(condDistrib Y X P x) ∂(P.map X) ∧
      Integrable (fun x => ∫ y, f (x, y) ∂(condDistrib Y X P x)) (P.map X) := by
  have hi : Integrable f (P.map fun ω => (X ω, Y ω)) :=
    (integrable_map_measure hfm.aestronglyMeasurable (hX.prodMk hY).aemeasurable).2 hfi
  refine ⟨?_, hi.integral_condDistrib_map hX.aemeasurable hY.aemeasurable⟩
  rw [← integral_map (hX.prodMk hY).aemeasurable hfm.aestronglyMeasurable,
    ← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]
  rw [← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable] at hi
  exact Measure.integral_compProd hi

/-- No conditional atoms give no atom of the error at zero: `P(Y = g(X)) = 0`. -/
theorem noatom_resid {X : Ω → E} {Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {g : E → ℝ} (hg : Measurable g)
    (hatom : ∀ᵐ x ∂(P.map X), ∀ y, condDistrib Y X P x {y} = 0) :
    P {ω | Y ω - g (X ω) = 0} = 0 := by
  have hS : MeasurableSet {p : E × ℝ | p.2 - g p.1 = 0} :=
    measurableSet_eq_fun (measurable_snd.sub (hg.comp measurable_fst)) measurable_const
  have e : {ω | Y ω - g (X ω) = 0} = (fun ω => (X ω, Y ω)) ⁻¹' {p : E × ℝ | p.2 - g p.1 = 0} :=
    rfl
  rw [e, ← Measure.map_apply (hX.prodMk hY) hS, ← compProd_map_condDistrib hX.aemeasurable
    hY.aemeasurable, Measure.compProd_apply hS]
  have h : ∀ᵐ x ∂(P.map X),
      condDistrib Y X P x (Prod.mk x ⁻¹' {p : E × ℝ | p.2 - g p.1 = 0}) = 0 := by
    filter_upwards [hatom] with x hx
    have : Prod.mk x ⁻¹' {p : E × ℝ | p.2 - g p.1 = 0} = {g x} := by
      ext y
      simp [sub_eq_zero]
    rw [this, hx]
  rw [lintegral_congr_ae h, lintegral_zero]

/-! ### Identification -/

variable {k : ℕ} {Xk : Ω → Fin k → ℝ} {Y : Ω → ℝ}

/-- **Identification of `β_τ`** (Hansen, proof of Theorem 24.3, (24.20)–(24.22), pp. 808–809):
let `β` minimise `M(b) = E ρ_τ(Y − X'b)` (`E|Y|, E‖X‖² < ∞`), let the conditional law of `Y`
given `X = x` have no atoms and a distribution function with derivative `f₀(x) = f_τ(0 | x)`
(bounded) at `x'β`, and let `Q_τ = E[XX'f₀(X)] ≻ 0` (24.18). Then `β` is the unique minimiser:
`M(β) < M(b)` for every `b ≠ β`. -/
theorem beta_tau_unique (hXk : Measurable Xk) (hY : Measurable Y) (hint : Integrable Y P)
    (hXi : ∀ j, Integrable (fun ω => Xk ω j) P)
    (hXX : ∀ i j, Integrable (fun ω => Xk ω i * Xk ω j) P) (τ : ℝ) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ b) ∂P) Set.univ β)
    (hatom : ∀ᵐ x ∂(P.map Xk), ∀ y, condDistrib Y Xk P x {y} = 0)
    {f₀ : (Fin k → ℝ) → ℝ} (hf₀m : Measurable f₀) {D : ℝ} (hf₀b : ∀ x, |f₀ x| ≤ D)
    (hderiv : ∀ᵐ x ∂(P.map Xk), HasDerivAt (cdf (condDistrib Y Xk P x)) (f₀ x) (x ⬝ᵥ β))
    (hQ : (qTau P Xk f₀).PosDef) (b : Fin k → ℝ) (hb : b ≠ β) :
    ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ β) ∂P < ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ b) ∂P := by
  set M : (Fin k → ℝ) → ℝ := fun c => ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ c) ∂P with hM
  set κ := condDistrib Y Xk P with hκ
  set v : Fin k → ℝ := b - β with hvdef
  have hv : v ≠ 0 := sub_ne_zero.2 hb
  by_contra hcon
  push Not at hcon
  have hlinβ : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hlinv : Measurable fun x : Fin k → ℝ => x ⬝ᵥ v :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hXv : Integrable (fun ω => Xk ω ⬝ᵥ v) P := by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun j _ => (hXi j).mul_const (v j)
  -- (1) `M(β + tv) = M(β)` for `t ∈ [0, 1]`
  have hflat : ∀ t ∈ Set.Icc (0 : ℝ) 1, M (β + t • v) = M β := by
    intro t ht
    have hcomb : β + t • v = (1 - t) • β + t • b := by
      ext i
      simp only [hvdef, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hpt : ∀ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ (β + t • v)) ≤
        (1 - t) * checkFn τ (Y ω - Xk ω ⬝ᵥ β) + t * checkFn τ (Y ω - Xk ω ⬝ᵥ b) := by
      intro ω
      rw [hcomb]
      exact (example_quantile_convex τ (Y ω) (Xk ω)).2 (Set.mem_univ β) (Set.mem_univ b)
        (sub_nonneg.2 ht.2) ht.1 (by ring)
    have hle : M (β + t • v) ≤ (1 - t) * M β + t * M b := by
      have hi : ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ (β + t • v)) ∂P ≤
          ∫ ω, ((1 - t) * checkFn τ (Y ω - Xk ω ⬝ᵥ β) +
            t * checkFn τ (Y ω - Xk ω ⬝ᵥ b)) ∂P :=
        integral_mono (integrable_check_lin hXk hY hint hXi τ _)
          (((integrable_check_lin hXk hY hint hXi τ β).const_mul (1 - t)).add
            ((integrable_check_lin hXk hY hint hXi τ b).const_mul t)) hpt
      have hadd : ∫ ω, ((1 - t) * checkFn τ (Y ω - Xk ω ⬝ᵥ β) +
            t * checkFn τ (Y ω - Xk ω ⬝ᵥ b)) ∂P =
          (1 - t) * M β + t * M b := by
        rw [integral_add ((integrable_check_lin hXk hY hint hXi τ β).const_mul (1 - t))
          ((integrable_check_lin hXk hY hint hXi τ b).const_mul t), integral_const_mul,
          integral_const_mul]
      exact hi.trans hadd.le
    have hge : M β ≤ M (β + t • v) := hmin (Set.mem_univ _)
    nlinarith [ht.1, ht.2]
  -- (2) the first-order condition `E[X'v ψ_τ(e)] = 0`
  have hatom_e := noatom_resid hXk hY hlinβ hatom
  have hfoc : ∫ ω, (Xk ω ⬝ᵥ v) * psiTau τ (Y ω - Xk ω ⬝ᵥ β) ∂P = 0 := by
    have hint_j : ∀ j, Integrable (fun ω => v j * (Xk ω j * psiTau τ (Y ω - Xk ω ⬝ᵥ β))) P := by
      intro j
      refine Integrable.const_mul ?_ _
      refine Integrable.mono' ((hXi j).norm.const_mul (|τ| + 1))
        (((measurable_pi_apply j).comp hXk).mul ((measurable_psiTau τ).comp
          (hY.sub (hlinβ.comp hXk)))).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm (|τ| + 1), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold psiTau
      split_ifs
      · exact (abs_sub _ _).trans (by simp)
      · simp
    have e : ∀ ω, (Xk ω ⬝ᵥ v) * psiTau τ (Y ω - Xk ω ⬝ᵥ β) =
        ∑ j, v j * (Xk ω j * psiTau τ (Y ω - Xk ω ⬝ᵥ β)) := by
      intro ω
      simp only [dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun j _ => hint_j j]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, eq_24_16_foc hXk hY hint hXi τ hmin hatom_e j, mul_zero]
  -- (3) `E r(e, tX'v) = 0` and the inner conditional integrals vanish
  have hinner : ∀ m : ℕ, ∀ᵐ x ∂(P.map Xk),
      ∫ y, knightR τ (y - x ⬝ᵥ β) (1 / ((m : ℝ) + 1) * (x ⬝ᵥ v)) ∂(κ x) = 0 := by
    intro m
    set t : ℝ := 1 / ((m : ℝ) + 1) with ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [ht, div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    set f : (Fin k → ℝ) × ℝ → ℝ := fun p => knightR τ (p.2 - p.1 ⬝ᵥ β) (t * (p.1 ⬝ᵥ v))
      with hf
    have hfm : Measurable f := (measurable_knightR τ).comp
      ((measurable_snd.sub (hlinβ.comp measurable_fst)).prodMk
        (measurable_const.mul (hlinv.comp measurable_fst)))
    have hfi : Integrable (fun ω => f (Xk ω, Y ω)) P := by
      refine Integrable.mono' ((hXv.norm.const_mul (3 * (|τ| + 1) * |t|)))
        (hfm.comp (hXk.prodMk hY)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      simp only [hf, Real.norm_eq_abs]
      refine (abs_knightR_le _ _ _).trans (le_of_eq ?_)
      rw [abs_mul]
      ring
    have hzero : ∫ ω, f (Xk ω, Y ω) ∂P = 0 := by
      have e : ∀ ω, f (Xk ω, Y ω) = checkFn τ (Y ω - Xk ω ⬝ᵥ (β + t • v)) -
          checkFn τ (Y ω - Xk ω ⬝ᵥ β) + t * ((Xk ω ⬝ᵥ v) * psiTau τ (Y ω - Xk ω ⬝ᵥ β)) := by
        intro ω
        simp only [hf, knightR, dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring_nf
      simp only [e]
      have hψi : Integrable (fun ω => (Xk ω ⬝ᵥ v) * psiTau τ (Y ω - Xk ω ⬝ᵥ β)) P := by
        refine Integrable.mono' (hXv.norm.const_mul (|τ| + 1))
          ((hlinv.comp hXk).mul ((measurable_psiTau τ).comp
            (hY.sub (hlinβ.comp hXk)))).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm (|τ| + 1), Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        unfold psiTau
        split_ifs
        · exact (abs_sub _ _).trans (by simp)
        · simp
      have h1 : ∫ ω, (checkFn τ (Y ω - Xk ω ⬝ᵥ (β + t • v)) - checkFn τ (Y ω - Xk ω ⬝ᵥ β) +
            t * ((Xk ω ⬝ᵥ v) * psiTau τ (Y ω - Xk ω ⬝ᵥ β))) ∂P =
          ∫ ω, (checkFn τ (Y ω - Xk ω ⬝ᵥ (β + t • v)) - checkFn τ (Y ω - Xk ω ⬝ᵥ β)) ∂P +
            ∫ ω, t * ((Xk ω ⬝ᵥ v) * psiTau τ (Y ω - Xk ω ⬝ᵥ β)) ∂P :=
        integral_add ((integrable_check_lin hXk hY hint hXi τ _).sub
          (integrable_check_lin hXk hY hint hXi τ β)) (hψi.const_mul t)
      have h2 : ∫ ω, (checkFn τ (Y ω - Xk ω ⬝ᵥ (β + t • v)) - checkFn τ (Y ω - Xk ω ⬝ᵥ β)) ∂P =
          ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ (β + t • v)) ∂P - ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ β) ∂P :=
        integral_sub (integrable_check_lin hXk hY hint hXi τ _)
          (integrable_check_lin hXk hY hint hXi τ β)
      rw [h1, h2, integral_const_mul, hfoc]
      have := hflat t ht01
      simp only [hM] at this
      rw [this]
      ring
    obtain ⟨hit, hii⟩ := cond_iterated hXk hY hfm hfi
    rw [hzero] at hit
    have hnn : 0 ≤ᵐ[P.map Xk] fun x => ∫ y, f (x, y) ∂(κ x) :=
      Eventually.of_forall fun x => integral_nonneg fun y => knightR_nonneg _ _ _
    have := (integral_eq_zero_iff_of_nonneg_ae hnn hii).1 hit.symm
    filter_upwards [this] with x hx
    exact hx
  -- (4) a positive-probability set where `X'v ≠ 0` and `f₀ > 0`
  set S : Set (Fin k → ℝ) := {x | x ⬝ᵥ v ≠ 0 ∧ 0 < f₀ x} with hSdef
  have hSm : MeasurableSet S :=
    ((measurableSet_eq_fun hlinv measurable_const).compl).inter
      (measurableSet_lt measurable_const hf₀m)
  have hSpos : P.map Xk S ≠ 0 := by
    intro h0
    rw [Measure.map_apply hXk hSm] at h0
    obtain ⟨-, hq⟩ := qTau_quadForm (P := P) hXk hXX v hf₀m ⟨D, hf₀b⟩
    have hpos := hQ.dotProduct_mulVec_pos hv
    simp only [star_trivial] at hpos
    rw [hq] at hpos
    have hle : (fun ω => (Xk ω ⬝ᵥ v) ^ 2 * f₀ (Xk ω)) ≤ᵐ[P] 0 := by
      refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) h0)
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, not_le] at hω
      change Xk ω ⬝ᵥ v ≠ 0 ∧ 0 < f₀ (Xk ω)
      refine ⟨fun h => ?_, pos_of_mul_pos_right hω (sq_nonneg _)⟩
      rw [h] at hω
      simp at hω
    linarith [integral_nonpos_of_ae hle]
  -- (5) pick a good `x`
  have hall : ∀ᵐ x ∂(P.map Xk), ∀ m : ℕ,
      ∫ y, knightR τ (y - x ⬝ᵥ β) (1 / ((m : ℝ) + 1) * (x ⬝ᵥ v)) ∂(κ x) = 0 :=
    ae_all_iff.2 hinner
  obtain ⟨x, ⟨hxv, hxf⟩, hx1, hx2, hx3, hx4⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hSpos
    (ae_restrict_of_ae (hall.and (hatom.and (hderiv.and
      (condDistrib_integrable_id hXk hY hint)))))
  set θ := x ⬝ᵥ β
  set a := x ⬝ᵥ v
  -- the slope of `F` at `θ` tends to `f₀(x) > 0`
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hx3
  set h : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) * a / 2 with hh
  have hh0 : Tendsto h atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const a).div_const 2
      simpa [hh] using this
    · simp only [hh, Set.mem_compl_iff, Set.mem_singleton_iff]
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact div_ne_zero (mul_ne_zero this.ne' hxv) two_ne_zero
  obtain ⟨m, hm⟩ := ((hslope.comp hh0).eventually (Ioi_mem_nhds hxf)).exists
  simp only [Function.comp_apply, smul_eq_mul] at hm
  have hge := knightR_integral_ge hx4 τ hx2 θ (1 / ((m : ℝ) + 1) * a)
  rw [hx1 m] at hge
  have hne : h m ≠ 0 := by
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact div_ne_zero (mul_ne_zero this.ne' hxv) two_ne_zero
  have hpos : 0 < h m * (cdf (κ x) (θ + h m) - cdf (κ x) θ) := by
    have e : h m * (cdf (κ x) (θ + h m) - cdf (κ x) θ) =
        h m ^ 2 * ((h m)⁻¹ * (cdf (κ x) (θ + h m) - cdf (κ x) θ)) := by
      field_simp
    rw [e]
    exact mul_pos (by positivity) hm
  have e2 : 1 / ((m : ℝ) + 1) * a / 2 = h m := rfl
  rw [e2] at hge
  linarith

omit [IsProbabilityMeasure P] in
/-- **Printed error** (Hansen, p. 809, "the right-hand-side of (24.22) is bounded below
`E[XX']D`"): with a conditional density bounded by `D` the Hessian `E[XX'f]` is bounded
**above** by `D·E[XX']`: `v'E[XX'f(X)]v ≤ D·v'E[XX']v`. -/
theorem eq_24_22_bound {X : Ω → Fin k → ℝ} (hX : Measurable X)
    (hXX : ∀ i j, Integrable (fun ω => X ω i * X ω j) P) {f : (Fin k → ℝ) → ℝ}
    (hfm : Measurable f) {D : ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfD : ∀ x, f x ≤ D) (v : Fin k → ℝ) :
    v ⬝ᵥ (qTau P X f).mulVec v ≤ D * (v ⬝ᵥ (qMat P X).mulVec v) := by
  have hD : ∀ x, |f x| ≤ D := fun x => by rw [abs_of_nonneg (hf0 x)]; exact hfD x
  obtain ⟨hi1, he1⟩ := qTau_quadForm (P := P) hX hXX v hfm ⟨D, hD⟩
  obtain ⟨hi2, he2⟩ := qTau_quadForm (P := P) hX hXX v (g := fun _ => D) measurable_const
    ⟨|D|, fun _ => le_rfl⟩
  have e : qTau P X (fun _ => D) = D • qMat P X := eq_24_19 X D
  rw [e, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at he2
  rw [he1, he2]
  exact integral_mono hi1 hi2 fun ω => mul_le_mul_of_nonneg_left (hfD _) (sq_nonneg _)

/-- **Printed error** (p. 809): "bounded below by `E[XX']D`" is false: with `X = 1` (a point
mass), conditional density `f = 0 ≤ D = 1`, `E[XX'f] = 0 < 1 = D·E[XX']`. -/
theorem eq_24_22_printed_false :
    qTau (Measure.dirac ()) (fun _ : Unit => fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) 0 0 <
      1 * qMat (Measure.dirac ()) (fun _ : Unit => fun _ : Fin 1 => (1 : ℝ)) 0 0 := by
  simp [qTau, qMat]

end Hansen.QuantileRegression
