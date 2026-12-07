/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANCensoringSelection.Tobit
import EMFExtremumEstimators.MaximumLikelihood
import EMFErgodicStationary.Ergodic

/-!
# Consistency of the Tobit maximum likelihood estimator (Hansen, §27.5, p. 858)

Hansen (p. 858) cites Amemiya (1973) for the asymptotics of Tobit ML; Hayashi (§8.3,
pp. 518–521) proves the density, the reparameterisation and the concavity of the log likelihood
but leaves consistency unverified. Here consistency is a corollary of F6's Proposition 7.6
(`prop_7_6`, conditional ML with a concave log likelihood), in Olsen's/Hayashi's parameter
`λ = (δ', γ)'` (`δ = β/σ`, `γ = 1/σ`) on `Θ = {γ > 0}` with censoring point `0`.

* `tobitParams`: the parameter space `Θ = {λ | γ > 0}` (open and convex).
* `tcons_dens_eq_exp`: on `Θ` the Tobit density (Hayashi (8.3.6) at `(β, σ²) = τ⁻¹(λ)`) is
  `exp` of the reparameterised log likelihood (8.3.10), so the objective is Hansen's (27.5)`/n`.
* `tcons_density`: it integrates to one against Lebesgue measure on `(0, ∞)` plus a unit atom at
  `0` (Hayashi `eq_8_3_6`).
* `tcons_abs_le`, `tcons_integrable`: `E|log f(y | x; λ)| < ∞` when `E y² < ∞` and `E x² < ∞`
  (F3's `mills_neg_log_cdf_le` bounds `|log Φ|`).
* `tcons_ident_pointwise`, `tcons_ident`: identification from the uncensored part: if the
  densities at `λ` and `λ₀` agree almost surely, then for almost every `x` they agree Lebesgue-a.e.
  on `(0, ∞)`, hence everywhere there (continuity), which forces `γ = γ₀` and `x'δ = x'δ₀`;
  nonsingular `E(xx')` then gives `λ = λ₀`.
* `tobit_consistent`: for a random sample with Tobit conditional density at `λ₀`, finite second
  moments and nonsingular `E(xx')`, the Tobit ML estimator exists with probability approaching
  one, every maximiser selection is consistent, and a measurable consistent selection exists.
* `tobit_isCondDensity`: the Tobit conditional density hypothesis holds when
  `y = max(x'β₀ + e, 0)` with `e ~ N(0, σ₀²)` independent of `x`.
* `tobit_consistent_instance`: non-vacuity (an intercept-only design, `y = max(1 + ε, 0)`,
  `ε ~ N(0, 1)` i.i.d.).

The hypothesis `E y² < ∞` is assumed (it is implied by the model and `E x² < ∞`, but is not
derived here).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal Matrix
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators Econometrics.Asymptotics
open Econometrics.ErgodicStationary Hayashi.MaximumLikelihoodExamples
open Hayashi.ExtremumEstimators
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hansen, §27.5**, p. 858 (Hayashi p. 520): the Tobit parameter space in Olsen's
parameterisation, `Θ = {λ = (δ', γ)' | γ > 0}`. -/
def tobitParams (k : ℕ) : Set (Fin (k + 1) → ℝ) := {l | 0 < l (Fin.last k)}

/-- **Hayashi, p. 520**: `Θ = {γ > 0}` is open. -/
theorem tcons_params_open (k : ℕ) : IsOpen (tobitParams k) :=
  isOpen_lt continuous_const (continuous_apply _)

/-- **Hayashi, p. 520**: `Θ = {γ > 0}` is convex. -/
theorem tcons_params_convex (k : ℕ) : Convex ℝ (tobitParams k) :=
  (convex_Ioi (0 : ℝ)).is_linear_preimage (LinearMap.proj (Fin.last k)).isLinear

/-- **Hayashi, (8.3.6)**, p. 519: the Tobit density is positive when `σ² > 0`. -/
theorem tcons_dens_pos {k : ℕ} (c : ℝ) (w : ℝ × (Fin k → ℝ)) {θ : (Fin k → ℝ) × ℝ}
    (hσ : 0 < θ.2) : 0 < tobitDens c w θ := by
  unfold tobitDens
  split_ifs
  · exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 hσ)) (ncdf_pdf_pos _)
  · exact ncdf_pos _

/-- **Hayashi, (8.3.10)**, p. 519: `σ² = 1/γ² > 0` on `γ > 0`. -/
theorem tcons_var_pos {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k)) :
    0 < (nrTauInv l).2 :=
  one_div_pos.2 (pow_pos hl 2)

/-- **Hayashi, (8.3.8)–(8.3.10)**, p. 519: on `γ > 0` the Tobit density at `(β, σ²) = τ⁻¹(λ)` is
`exp` of the reparameterised log likelihood, `f(y | x; τ⁻¹(λ)) = exp m̃(w; λ)`. -/
theorem tcons_dens_eq_exp {k : ℕ} (w : ℝ × (Fin k → ℝ)) {l : Fin (k + 1) → ℝ}
    (hl : 0 < l (Fin.last k)) : tobitDens 0 w (nrTauInv l) = Real.exp (tobitLogFt 0 w l) := by
  rw [← eq_8_3_10 0 w hl, ← eq_8_3_8 0 w (tcons_var_pos hl),
    Real.exp_log (tcons_dens_pos 0 w (tcons_var_pos hl))]

/-- **Hayashi, (8.3.6)**, p. 519 (Hansen footnote 3): for `γ > 0` the Tobit density
`exp m̃(·, x; λ)` integrates to one against Lebesgue measure on `(0, ∞)` plus a unit atom at
`0` (Hayashi `eq_8_3_6` with `g = 1`). -/
theorem tcons_density {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (x : Fin k → ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (tobitLogFt 0 (y, x) l))
      ∂(volume.restrict (Set.Ioi 0) + Measure.dirac 0) = 1 := by
  have h := eq_8_3_6 (θ := nrTauInv l) 0 x (tcons_var_pos hl) (g := fun _ ↦ (1 : ℝ≥0∞))
    measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at h
  rw [h]
  exact lintegral_congr fun y ↦ by rw [tcons_dens_eq_exp _ hl]

/-- **Hayashi, (8.3.10)**, p. 519: the reparameterised Tobit log likelihood is measurable in the
data. -/
theorem tcons_logFt_measurable {k : ℕ} (l : Fin (k + 1) → ℝ) :
    Measurable fun w : ℝ × (Fin k → ℝ) ↦ tobitLogFt 0 w l := by
  have hd : Measurable fun w : ℝ × (Fin k → ℝ) ↦ w.2 ⬝ᵥ Fin.init l :=
    (continuous_snd.dotProduct continuous_const).measurable
  unfold tobitLogFt nrLogFt
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ ?_
  · exact measurable_const.sub (measurable_const.mul
      (((measurable_const.mul measurable_fst).sub hd).pow_const 2))
  · exact Real.measurable_log.comp (ncdf_continuous.measurable.comp (measurable_const.sub hd))

/-- **Hayashi, (8.3.10)**, p. 519, with F3's `mills_neg_log_cdf_le`: the envelope
`|m̃(w; λ)| ≤ |−½log(2π) + log γ| + ½(γy − x'δ)² + log √(2π) + (x'δ)²/2 + |x'δ|`. -/
theorem tcons_abs_le {k : ℕ} (w : ℝ × (Fin k → ℝ)) (l : Fin (k + 1) → ℝ) :
    |tobitLogFt 0 w l| ≤ |-(1 / 2) * Real.log (2 * Real.pi) + Real.log (l (Fin.last k))| +
      (1 / 2) * (l (Fin.last k) * w.1 - w.2 ⬝ᵥ Fin.init l) ^ 2 +
      (Real.log √(2 * Real.pi) + (w.2 ⬝ᵥ Fin.init l) ^ 2 / 2 + |w.2 ⬝ᵥ Fin.init l|) := by
  set A := -(1 / 2) * Real.log (2 * Real.pi) + Real.log (l (Fin.last k))
  set s := l (Fin.last k) * w.1 - w.2 ⬝ᵥ Fin.init l
  set a := w.2 ⬝ᵥ Fin.init l
  have hL : 0 ≤ Real.log √(2 * Real.pi) := Real.log_nonneg (by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three]))
  have hC : 0 ≤ Real.log √(2 * Real.pi) + a ^ 2 / 2 + |a| := by positivity
  unfold tobitLogFt
  split_ifs
  · have e : nrLogFt w l = A - (1 / 2) * s ^ 2 := rfl
    rw [e, abs_le]
    constructor <;> nlinarith [le_abs_self A, neg_abs_le A, sq_nonneg s]
  · obtain ⟨h1, h2, h3⟩ := mills_neg_log_cdf_le (l (Fin.last k) * 0 - a)
    simp only [mul_zero, zero_sub, neg_sq, abs_neg] at h1 h2 h3 ⊢
    rw [h1]
    nlinarith [abs_nonneg A, sq_nonneg s]

/-- **Hayashi, p. 520** (condition (b) of Proposition 7.6): if `E y² < ∞` and `E x² < ∞`, then
`E|m̃(w; λ)| < ∞` for every `λ` (by `tcons_abs_le`). -/
theorem tcons_integrable {k : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    {W0 : Ω → ℝ × (Fin k → ℝ)} (hW0 : Measurable W0) (hy : MemLp (fun ω ↦ (W0 ω).1) 2 P)
    (hx : ∀ i, MemLp (fun ω ↦ (W0 ω).2 i) 2 P) (l : Fin (k + 1) → ℝ) :
    Integrable (fun ω ↦ tobitLogFt 0 (W0 ω) l) P := by
  have hd := ebas_memLp_dot (x := fun ω ↦ (W0 ω).2) hx (Fin.init l)
  have hs : MemLp (fun ω ↦ l (Fin.last k) * (W0 ω).1 - (W0 ω).2 ⬝ᵥ Fin.init l) 2 P :=
    (hy.const_mul _).sub hd
  have hdom : Integrable (fun ω ↦
      |-(1 / 2) * Real.log (2 * Real.pi) + Real.log (l (Fin.last k))| +
        (1 / 2) * (l (Fin.last k) * (W0 ω).1 - (W0 ω).2 ⬝ᵥ Fin.init l) ^ 2 +
        (Real.log √(2 * Real.pi) + ((W0 ω).2 ⬝ᵥ Fin.init l) ^ 2 / 2 +
          |(W0 ω).2 ⬝ᵥ Fin.init l|)) P :=
    ((integrable_const _).add (hs.integrable_sq.const_mul _)).add
      (((integrable_const _).add (hd.integrable_sq.div_const _)).add
        (hd.integrable one_le_two).abs)
  refine hdom.mono' ((tcons_logFt_measurable l).comp hW0).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact tcons_abs_le (W0 ω) l

/-- **Hayashi, p. 516 adapted to §8.3** (identification from the uncensored part): if the
uncensored log densities `m̃((y, x); λ)` and `m̃((y, x); λ₀)` agree for all `y > 0`, then
`γ = γ₀` and `x'δ = x'δ₀` (compare the quadratics in `y` at `y = 1, 2, 3`). -/
theorem tcons_ident_pointwise {k : ℕ} (x : Fin k → ℝ) {l l₀ : Fin (k + 1) → ℝ}
    (hl : 0 < l (Fin.last k)) (hl₀ : 0 < l₀ (Fin.last k))
    (h : ∀ y, 0 < y → nrLogFt (y, x) l = nrLogFt (y, x) l₀) :
    l (Fin.last k) = l₀ (Fin.last k) ∧ x ⬝ᵥ Fin.init l = x ⬝ᵥ Fin.init l₀ := by
  set g := l (Fin.last k)
  set g₀ := l₀ (Fin.last k)
  set a := x ⬝ᵥ Fin.init l
  set a₀ := x ⬝ᵥ Fin.init l₀
  have hE : ∀ y, nrLogFt (y, x) l - nrLogFt (y, x) l₀ =
      (Real.log g - Real.log g₀ - (1 / 2) * (a ^ 2 - a₀ ^ 2)) +
      (g * a - g₀ * a₀) * y - (1 / 2) * (g ^ 2 - g₀ ^ 2) * y ^ 2 := fun y ↦ by
    simp only [nrLogFt, g, g₀, a, a₀]
    ring
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  rw [← sub_eq_zero, hE] at h1 h2 h3
  have hq : g ^ 2 - g₀ ^ 2 = 0 := by linear_combination (-1 : ℝ) * h1 + 2 * h2 - h3
  have hg : g = g₀ := by
    have : g ^ 2 = g₀ ^ 2 := by linarith
    exact (sq_eq_sq₀ hl.le hl₀.le).1 this
  refine ⟨hg, ?_⟩
  have hb : g * a - g₀ * a₀ = 0 := by linear_combination h2 - h1 + (3 / 2 : ℝ) * hq
  rw [hg] at hb
  have : g₀ * (a - a₀) = 0 := by linear_combination hb
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hl₀.ne'
  · linarith

/-- **Hayashi, p. 520** (condition (a) of Proposition 7.6 for Tobit): if `y` given `x` has the
Tobit density at `λ₀`, `E(xx')` is nonsingular and `λ ≠ λ₀` with `γ > 0`, then
`f(y | x; λ) ≠ f(y | x; λ₀)` with positive probability. If not, the densities agree
`ν`-a.e. for almost every `x`, hence Lebesgue-a.e. on `(0, ∞)`, hence (continuity) everywhere on
`(0, ∞)`, so `γ = γ₀` and `x'δ = x'δ₀` almost surely (`tcons_ident_pointwise`). -/
theorem tcons_ident {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W0 : Ω → ℝ × (Fin k → ℝ)} (hW0 : Measurable W0) {μx : Measure (Fin k → ℝ)}
    {l₀ : Fin (k + 1) → ℝ} (hl₀ : 0 < l₀ (Fin.last k))
    (hcond : IsCondDensity P W0 μx (volume.restrict (Set.Ioi 0) + Measure.dirac 0)
      fun w ↦ Real.exp (tobitLogFt 0 w l₀))
    (hx : ∀ i, MemLp (fun ω ↦ (W0 ω).2 i) 2 P) (hdet : (ebasMxx P fun ω ↦ (W0 ω).2).det ≠ 0)
    {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k)) (hne : l ≠ l₀) :
    P {ω | Real.exp (tobitLogFt 0 (W0 ω) l) ≠ Real.exp (tobitLogFt 0 (W0 ω) l₀)} ≠ 0 := by
  have hFm : Measurable fun w : ℝ × (Fin k → ℝ) ↦ Real.exp (tobitLogFt 0 w l) :=
    Real.measurable_exp.comp (tcons_logFt_measurable l)
  have hF₀m : Measurable fun w : ℝ × (Fin k → ℝ) ↦ Real.exp (tobitLogFt 0 w l₀) :=
    Real.measurable_exp.comp (tcons_logFt_measurable l₀)
  set D : Set (ℝ × (Fin k → ℝ)) :=
    {w | Real.exp (tobitLogFt 0 w l) ≠ Real.exp (tobitLogFt 0 w l₀)} with hDdef
  have hD : MeasurableSet D := (measurableSet_eq_fun hFm hF₀m).compl
  set I : (Fin k → ℝ) → ℝ≥0∞ := fun x ↦ ∫⁻ y, ENNReal.ofReal (Real.exp (tobitLogFt 0 (y, x) l₀)) *
    D.indicator 1 (y, x) ∂(volume.restrict (Set.Ioi 0) + Measure.dirac 0) with hIdef
  have hIm : Measurable I := by
    have : Measurable fun p : (Fin k → ℝ) × ℝ ↦
        ENNReal.ofReal (Real.exp (tobitLogFt 0 (p.2, p.1) l₀)) * D.indicator 1 (p.2, p.1) :=
      (ENNReal.measurable_ofReal.comp (hF₀m.comp measurable_swap)).mul
        ((measurable_one.indicator hD).comp measurable_swap)
    exact this.lintegral_prod_right'
  set S : Set (Fin k → ℝ) := {x | I x ≠ 0} with hSdef
  have hS : MeasurableSet S := hIm (measurableSet_singleton 0).compl
  -- off `S`, the uncensored densities agree on `(0, ∞)`
  have hpt : ∀ x, x ∉ S →
      l (Fin.last k) = l₀ (Fin.last k) ∧ x ⬝ᵥ Fin.init l = x ⬝ᵥ Fin.init l₀ := by
    intro x hx0
    have hI0 : I x = 0 := by simpa [hSdef] using hx0
    have hmx : Measurable fun y : ℝ ↦ ENNReal.ofReal (Real.exp (tobitLogFt 0 (y, x) l₀)) *
        D.indicator 1 (y, x) :=
      (ENNReal.measurable_ofReal.comp (hF₀m.comp (measurable_id.prodMk measurable_const))).mul
        ((measurable_one.indicator hD).comp (measurable_id.prodMk measurable_const))
    rw [hIdef] at hI0
    simp only at hI0
    rw [lintegral_add_measure, add_eq_zero] at hI0
    have hae := (lintegral_eq_zero_iff hmx).1 hI0.1
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi, ae_iff] at hae
    set U : Set ℝ := {y | 0 < y ∧ nrLogFt (y, x) l ≠ nrLogFt (y, x) l₀} with hUdef
    have hUo : IsOpen U :=
      isOpen_Ioi.inter (isOpen_ne_fun (by simp only [nrLogFt]; fun_prop)
        (by simp only [nrLogFt]; fun_prop))
    have hU0 : volume U = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) hae
      obtain ⟨hy0, hyne⟩ := hy
      have hmem : (y, x) ∈ D := by
        simp only [hDdef, Set.mem_ofPred_eq, tobitLogFt, hy0, ↓reduceIte]
        exact fun he ↦ hyne (Real.exp_injective he)
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Pi.zero_apply, not_imp]
      refine ⟨hy0, mul_ne_zero ?_ ?_⟩
      · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      · rw [Set.indicator_of_mem hmem]
        exact one_ne_zero
    have hUe : U = ∅ := (hUo.measure_eq_zero_iff volume).1 hU0
    refine tcons_ident_pointwise x hl hl₀ fun y hy ↦ ?_
    by_contra hne'
    have : y ∈ U := ⟨hy, hne'⟩
    rw [hUe] at this
    exact this
  -- the probability that `x ∈ S` is `μx S`
  have hPS : P {ω | (W0 ω).2 ∈ S} = μx S := by
    have h := hcond (fun w ↦ S.indicator 1 w.2) ((measurable_one.indicator hS).comp measurable_snd)
    simp only at h
    have hmS : MeasurableSet {ω | (W0 ω).2 ∈ S} := (measurable_snd.comp hW0) hS
    rw [← lintegral_indicator_one hmS, ← lintegral_indicator_one hS]
    refine (lintegral_congr fun ω ↦ ?_).trans (h.trans (lintegral_congr fun x ↦ ?_))
    · simp [Set.indicator_apply]
    · have hm : Measurable fun y : ℝ ↦ ENNReal.ofReal (Real.exp (tobitLogFt 0 (y, x) l₀)) :=
        ENNReal.measurable_ofReal.comp (hF₀m.comp (measurable_id.prodMk measurable_const))
      rw [lintegral_mul_const _ hm, tcons_density hl₀ x, one_mul]
  intro H
  have hPD : P {ω | Real.exp (tobitLogFt 0 (W0 ω) l) ≠ Real.exp (tobitLogFt 0 (W0 ω) l₀)} =
      ∫⁻ x, I x ∂μx := by
    have h := hcond (D.indicator 1) (measurable_one.indicator hD)
    have hpre : MeasurableSet (W0 ⁻¹' D) := hW0 hD
    rw [show {ω | Real.exp (tobitLogFt 0 (W0 ω) l) ≠ Real.exp (tobitLogFt 0 (W0 ω) l₀)} =
      W0 ⁻¹' D from rfl, ← lintegral_indicator_one hpre]
    exact (lintegral_congr fun _ ↦ Set.indicator_comp_right (s := D) (g := 1) W0).trans h
  have hμS : μx S = 0 := by
    have h0 := (lintegral_eq_zero_iff hIm).1 (hPD ▸ H)
    rw [Filter.EventuallyEq, ae_iff] at h0
    simpa [hSdef] using h0
  have hPS0 : P {ω | (W0 ω).2 ∈ S} = 0 := hPS.trans hμS
  by_cases hδ : Fin.init l = Fin.init l₀
  · have hγ : l (Fin.last k) ≠ l₀ (Fin.last k) := fun hγ ↦ hne (by
      rw [← Fin.snoc_init_self l, ← Fin.snoc_init_self l₀, hδ, hγ])
    have : {ω | (W0 ω).2 ∈ S} = Set.univ := Set.eq_univ_of_forall fun ω ↦
      Classical.byContradiction fun h ↦ hγ (hpt _ h).1
    rw [this, measure_univ] at hPS0
    exact one_ne_zero hPS0
  · have h := (eq_8_1_10 (x := fun ω ↦ (W0 ω).2) (y := fun _ ↦ true) hx hdet hδ).1
    exact h (measure_mono_null (fun ω hω ↦
      Classical.byContradiction fun h' ↦ hω (hpt _ h').2) hPS0)

/-- **Hansen, §27.5**, p. 858 (consistency of Tobit ML; Hayashi §8.3, p. 520, citing Amemiya
1973): let `{yᵢ, xᵢ}` be a random sample whose conditional density of `y` given `x` is the Tobit
density (Hayashi (8.3.6), censoring at `0`) at `λ₀ = (δ₀', γ₀)'`, `γ₀ > 0`, with respect to
Lebesgue measure on `(0, ∞)` plus a unit atom at `0`; suppose `E y² < ∞`, `E x² < ∞` and
`E(xx')` is nonsingular. Then, maximising Hansen's (27.5)`/n` (Hayashi's (8.3.10) averaged) over
`Θ = {γ > 0}`: a maximiser exists with probability approaching one, every selection of maximisers
is consistent for `λ₀`, and a measurable consistent selection exists (F6 `prop_7_6`). -/
theorem tobit_consistent {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × (Fin k → ℝ)} (hW : RandomSample P W) {μx : Measure (Fin k → ℝ)}
    {l₀ : Fin (k + 1) → ℝ} (hl₀ : 0 < l₀ (Fin.last k))
    (hcond : IsCondDensity P (W 0) μx (volume.restrict (Set.Ioi 0) + Measure.dirac 0)
      fun w ↦ tobitDens 0 w (nrTauInv l₀))
    (hy : MemLp (fun ω ↦ (W 0 ω).1) 2 P) (hx : ∀ i, MemLp (fun ω ↦ (W 0 ω).2 i) 2 P)
    (hdet : (ebasMxx P fun ω ↦ (W 0 ω).2).det ≠ 0) :
    Tendsto (fun n ↦ P {ω | ¬ ∃ l ∈ tobitParams k,
      IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams k) l}) atTop
        (𝓝 0) ∧
    (∀ lh : ℕ → Ω → (Fin (k + 1) → ℝ), (∀ n ω, (∃ l ∈ tobitParams k,
        IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams k) l) →
        lh n ω ∈ tobitParams k ∧
          IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams k) (lh n ω)) →
      TendstoInMeasure P lh atTop (fun _ ↦ l₀)) ∧
    ∃ lh : ℕ → Ω → (Fin (k + 1) → ℝ), (∀ n, Measurable (lh n)) ∧
      (∀ n ω, lh n ω ∈ tobitParams k) ∧
      Tendsto (fun n ↦ P {ω | ¬ IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω)
        (tobitParams k) (lh n ω)}) atTop (𝓝 0) ∧
      TendstoInMeasure P lh atTop (fun _ ↦ l₀) := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  have hcond' : IsCondDensity P (W 0) μx (volume.restrict (Set.Ioi 0) + Measure.dirac 0)
      fun w ↦ Real.exp (tobitLogFt 0 w l₀) := by
    have e : (fun w ↦ tobitDens 0 w (nrTauInv l₀)) = fun w ↦ Real.exp (tobitLogFt 0 w l₀) :=
      funext fun w ↦ tcons_dens_eq_exp w hl₀
    rwa [e] at hcond
  have hθ₀ : l₀ ∈ interior (tobitParams k) := by
    rw [(tcons_params_open k).interior_eq]
    exact hl₀
  have h := prop_7_6 (f := fun w l ↦ Real.exp (tobitLogFt 0 w l)) (Θ := tobitParams k)
    hW.measurable hst herg hcond' (fun _ _ _ ↦ Real.exp_pos _)
    (fun _ hl x ↦ tcons_density hl x) (tcons_params_convex k) hθ₀
    (fun w ↦ by simp only [Real.log_exp]; exact tobit_concave 0 w)
    (fun l _ ↦ Real.measurable_exp.comp (tcons_logFt_measurable l))
    (fun _ hl hne ↦ tcons_ident (hW.measurable 0) hl₀ hcond' hx hdet hl hne)
    (fun l _ ↦ by simpa only [Real.log_exp] using
      tcons_integrable (hW.measurable 0) hy hx l)
  simp only [Real.log_exp] at h
  exact h

/-- **Hansen, §27.5**, p. 857 (Hayashi (8.3.1)–(8.3.6), pp. 518–519): if
`y = max(x'β₀ + e, 0)` with `e ~ N(0, σ₀²)` independent of `x`, where `(β₀, σ₀²) = τ⁻¹(λ₀)`,
then `y` given `x` has the Tobit conditional density at `λ₀` with respect to Lebesgue measure on
`(0, ∞)` plus a unit atom at `0`, the law of `x` being `P.map x` (independence gives the product
law of `(e, x)`, Tonelli gives the iterated integral, and Hayashi `eq_8_3_6` the inner one). -/
theorem tobit_isCondDensity {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ}
    {x : Ω → Fin k → ℝ} (he : Measurable e) (hxm : Measurable x) {l₀ : Fin (k + 1) → ℝ}
    (hl₀ : 0 < l₀ (Fin.last k)) (hlaw : HasLaw e (gaussianReal 0 (nrTauInv l₀).2.toNNReal) P)
    (hind : IndepFun e x P) :
    IsCondDensity P (fun ω ↦ (max (x ω ⬝ᵥ (nrTauInv l₀).1 + e ω) 0, x ω)) (P.map x)
      (volume.restrict (Set.Ioi 0) + Measure.dirac 0) fun w ↦ tobitDens 0 w (nrTauInv l₀) := by
  intro g hg
  set β := (nrTauInv l₀).1
  set v := (nrTauInv l₀).2.toNNReal
  have hG : Measurable fun p : ℝ × (Fin k → ℝ) ↦ g (max (p.2 ⬝ᵥ β + p.1) 0, p.2) :=
    hg.comp ((((continuous_snd.dotProduct continuous_const).measurable.add measurable_fst).max
      measurable_const).prodMk measurable_snd)
  have hprod : P.map (fun ω ↦ (e ω, x ω)) = (P.map e).prod (P.map x) :=
    (indepFun_iff_map_prod_eq_prod_map_map he.aemeasurable hxm.aemeasurable).1 hind
  rw [← lintegral_map hG (he.prodMk hxm), hprod, hlaw.map_eq, lintegral_prod_symm' _ hG]
  refine lintegral_congr fun z ↦ ?_
  have hc : Measurable fun t : ℝ ↦ g (max t 0, z) :=
    hg.comp ((measurable_id.max measurable_const).prodMk measurable_const)
  have hmap : gaussianReal (z ⬝ᵥ β) v = (gaussianReal 0 v).map (z ⬝ᵥ β + ·) := by
    rw [gaussianReal_map_const_add, zero_add]
  have h := eq_8_3_6 (θ := nrTauInv l₀) 0 z (tcons_var_pos hl₀) (g := fun t ↦ g (t, z))
    (hg.comp (measurable_id.prodMk measurable_const))
  rw [← h, hmap, lintegral_map hc (measurable_const_add _)]

/-- **Hansen, §27.5**, p. 858 (non-vacuity of `tobit_consistent`): an intercept-only Tobit
design, `x ≡ 1`, `y = max(1 + ε, 0)` with `ε ~ N(0, 1)` i.i.d. (`λ₀ = (1, 1)`, i.e. `β₀ = 1`,
`σ₀ = 1`), satisfies every hypothesis of `tobit_consistent`, so Tobit ML is consistent there. -/
theorem tobit_consistent_instance :
    ∃ (P : Measure (ℕ → ℝ)) (W : ℕ → (ℕ → ℝ) → ℝ × (Fin 1 → ℝ)) (μx : Measure (Fin 1 → ℝ))
      (l₀ : Fin (1 + 1) → ℝ),
      IsProbabilityMeasure P ∧ RandomSample P W ∧ 0 < l₀ (Fin.last 1) ∧
      IsCondDensity P (W 0) μx (volume.restrict (Set.Ioi 0) + Measure.dirac 0)
        (fun w ↦ tobitDens 0 w (nrTauInv l₀)) ∧
      MemLp (fun ω ↦ (W 0 ω).1) 2 P ∧ (∀ i, MemLp (fun ω ↦ (W 0 ω).2 i) 2 P) ∧
      (ebasMxx P fun ω ↦ (W 0 ω).2).det ≠ 0 ∧
      ∀ lh : ℕ → (ℕ → ℝ) → (Fin (1 + 1) → ℝ), (∀ n ω, (∃ l ∈ tobitParams 1,
          IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams 1) l) →
          lh n ω ∈ tobitParams 1 ∧
            IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams 1) (lh n ω)) →
        TendstoInMeasure P lh atTop (fun _ ↦ l₀) := by
  obtain ⟨hrs, hsf⟩ := randomSample_coord (gaussianReal 0 1)
  set P := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  set l₀ : Fin (1 + 1) → ℝ := fun _ ↦ 1
  have hl₀ : 0 < l₀ (Fin.last 1) := one_pos
  have hg : Measurable fun b : ℝ ↦ (max (1 + b) 0, (fun _ ↦ 1 : Fin 1 → ℝ)) :=
    ((measurable_const_add 1).max measurable_const).prodMk measurable_const
  set W : ℕ → (ℕ → ℝ) → ℝ × (Fin 1 → ℝ) := fun t ω ↦ (max (1 + ω t) 0, fun _ ↦ 1)
  have hW : RandomSample P W := hrs.comp hg
  have hβ : (fun _ ↦ 1 : Fin 1 → ℝ) ⬝ᵥ (nrTauInv l₀).1 = 1 := by
    simp [nrTauInv, l₀, dotProduct]
  have hv : (nrTauInv l₀).2.toNNReal = 1 := by
    simp [nrTauInv, l₀]
  have hcond : IsCondDensity P (W 0) (P.map fun _ ↦ (fun _ ↦ 1 : Fin 1 → ℝ))
      (volume.restrict (Set.Ioi 0) + Measure.dirac 0) (fun w ↦ tobitDens 0 w (nrTauInv l₀)) := by
    have hlaw : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) (gaussianReal 0 (nrTauInv l₀).2.toNNReal) P := by
      rw [hv]
      exact hsf 0
    have h := tobit_isCondDensity (measurable_pi_apply 0) measurable_const hl₀ hlaw
      (indepFun_const_right _ (fun _ ↦ 1 : Fin 1 → ℝ))
    have e : (fun ω : ℕ → ℝ ↦ (max ((fun _ ↦ 1 : Fin 1 → ℝ) ⬝ᵥ (nrTauInv l₀).1 + ω 0) 0,
        (fun _ ↦ 1 : Fin 1 → ℝ))) = W 0 := by
      funext ω
      rw [hβ]
    rwa [e] at h
  have hx : ∀ i, MemLp (fun ω ↦ (W 0 ω).2 i) 2 P := fun _ ↦ memLp_const 1
  have hy : MemLp (fun ω ↦ (W 0 ω).1) 2 P := by
    have hmap : P.map (fun ω : ℕ → ℝ ↦ ω 0) = gaussianReal 0 1 := (hsf 0).map_eq
    have h := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    rw [← hmap] at h
    have h0 : MemLp (fun ω : ℕ → ℝ ↦ ω 0) 2 P :=
      (memLp_map_measure_iff (by rw [hmap]; exact aestronglyMeasurable_id)
        (measurable_pi_apply 0).aemeasurable).1 h
    have h1 : MemLp ((fun _ : ℕ → ℝ ↦ (1 : ℝ)) + fun ω : ℕ → ℝ ↦ ω 0) 2 P :=
      (memLp_const (1 : ℝ)).add h0
    refine h1.of_le ((measurable_const_add 1).comp (measurable_pi_apply 0) |>.max
      measurable_const).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    simp only [W, Real.norm_eq_abs, Pi.add_apply]
    rw [abs_le]
    constructor
    · exact (neg_nonpos.2 (abs_nonneg _)).trans (le_max_right _ _)
    · exact max_le (le_abs_self _) (abs_nonneg _)
  have hdet : (ebasMxx P fun ω ↦ (W 0 ω).2).det ≠ 0 := by
    rw [Matrix.det_unique]
    simp only [ebasMxx, W, of_apply, mul_one, integral_const, probReal_univ, smul_eq_mul]
    norm_num
  refine ⟨P, W, _, l₀, inferInstance, hW, hl₀, hcond, hy, hx, hdet, fun lh hlh ↦ ?_⟩
  exact (tobit_consistent hW hl₀ hcond hy hx hdet).2.1 lh hlh

end Hansen.CensoringSelection
