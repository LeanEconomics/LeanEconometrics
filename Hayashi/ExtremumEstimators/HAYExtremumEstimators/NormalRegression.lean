/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYExtremumEstimators.Basic
import HAYFiniteSampleOLS.MaximumLikelihood
import EMFExtremumEstimators.MaximumLikelihood
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Convex.Mul
import Mathlib.Algebra.Polynomial.Roots
import EMFErgodicStationary.Ergodic

/-!
# The linear regression model with normal errors (Hayashi, Examples 7.2, 7.7 and 7.8)

The conditional ML estimator of the normal linear regression model
`y_t = x_t'β₀ + ε_t`, `ε_t | x_t ~ N(0, σ₀²)` ((7.1.12)), `θ = (β, σ²)`, `Θ = ℝ^K × ℝ₊₊`.

* `nrLogF`, `eq_7_1_13` ((7.1.13), p. 451): `m(w; θ) = −½log(2π) − log σ − ½((y − x'β)/σ)²`;
  `nrDens` is the normal density `f(y | x; θ)` and `nr_log_dens` its logarithm.
* `example_7_2` (Example 7.2, p. 451): the ML estimator is `β̂ = OLS` and `σ̂² = SSR/n`, the
  unique maximiser of `Qₙ` (a corollary of Hayashi Ch 1's Proposition 1.5).
* `example_7_7_not_concave` (p. 461, footnote 7): `m(w; θ)` is not concave in `θ`.
* `nrTau`, `nrTauInv`, `eq_7_2_7`, `example_7_7` (Example 7.7, pp. 461–462): the
  reparameterisation `γ = 1/σ`, `δ = β/σ` maps `Θ` one-to-one onto the open convex
  `Λ = ℝ^K × ℝ₊₊` with continuous inverse, and
  `m̃(w; δ, γ) = −½log(2π) + log γ − ½(γy − x'δ)²` is concave on `Λ`. The parameter
  `λ = (δ', γ)'` is a vector in `ℝ^(K+1)` (`Fin.snoc`).
* `example_7_8_ident` (Example 7.8, pp. 465–466): nonsingularity of `E(xx')` gives conditional
  density identification; `example_7_8_moment`: `E(y − x'β)² = E(ε²) + (β₀ − β)'E(xx')(β₀ − β)`;
  `example_7_8_integrable`: condition (b).
* `example_7_8` (p. 466): the conditional ML estimator is consistent for ergodic stationary
  `{y_t, x_t}` with `E(xx')` nonsingular (F6's `prop_7_4_reparam` with Example 7.7 and the KL
  inequality `eq_7_2_12`); non-vacuity `example_7_8_instance` (i.i.d. `N(0, 1)` draws with an
  intercept).

Departures: `E(y_t²) < ∞` is assumed in Example 7.8 (Hayashi takes `E(ε_t²) = σ₀²` finite as
given); the regressors have finite second moments.
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory Matrix Filter Topology ProbabilityTheory
open Econometrics.ExtremumEstimators Hayashi.FiniteSampleOLS Econometrics.Asymptotics
open Econometrics.ErgodicStationary
open scoped ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Hayashi, (7.1.13), p. 451, and (7.3.16), p. 476: the log conditional density of the normal
linear regression model, `−½log(2π) − ½log(σ²) − (y − x'β)²/(2σ²)`, `θ = (β, σ²)`. -/
noncomputable def nrLogF {K : ℕ} (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) : ℝ :=
  -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log θ.2 - (w.1 - w.2 ⬝ᵥ θ.1) ^ 2 / (2 * θ.2)

/-- Hayashi, (7.1.12), p. 451: the conditional density of `y_t` given `x_t`, `N(x_t'β, σ²)`. -/
noncomputable def nrDens {K : ℕ} (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) : ℝ :=
  gaussianPDFReal (w.2 ⬝ᵥ θ.1) (Real.toNNReal θ.2) w.1

/-- The normal density is positive for `σ² > 0`. -/
theorem nr_dens_pos {K : ℕ} (w : ℝ × (Fin K → ℝ)) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) :
    0 < nrDens w θ :=
  gaussianPDFReal_pos _ _ _ (by simpa using hσ)

/-- Hayashi, (7.1.13): `log f(y | x; θ)` is `nrLogF` for `σ² > 0`. -/
theorem nr_log_dens {K : ℕ} (w : ℝ × (Fin K → ℝ)) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) :
    Real.log (nrDens w θ) = nrLogF w θ := by
  have hv : ((Real.toNNReal θ.2 : ℝ≥0) : ℝ) = θ.2 := Real.coe_toNNReal _ hσ.le
  have h2 : (0 : ℝ) < 2 * Real.pi * θ.2 := by positivity
  rw [nrDens, gaussianPDFReal, hv, Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 h2).ne')
    (Real.exp_pos _).ne', Real.log_inv, Real.log_exp, Real.log_sqrt h2.le,
    Real.log_mul (by positivity) hσ.ne', nrLogF]
  ring

/-- The normal `f(· | x; θ)` integrates to one (`σ² > 0`). -/
theorem nr_dens_lintegral {K : ℕ} (x : Fin K → ℝ) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) :
    ∫⁻ y, ENNReal.ofReal (nrDens (y, x) θ) = 1 := by
  have hv : Real.toNNReal θ.2 ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact hσ
  exact lintegral_gaussianPDFReal_eq_one (x ⬝ᵥ θ.1) hv

/-- The normal density is measurable in the data. -/
theorem nr_dens_measurable {K : ℕ} (θ : (Fin K → ℝ) × ℝ) :
    Measurable fun w : ℝ × (Fin K → ℝ) => nrDens w θ := by
  have h := measurable_uncurry_gaussianPDFReal
  have hm : Measurable fun w : ℝ × (Fin K → ℝ) => (w.2 ⬝ᵥ θ.1, Real.toNNReal θ.2, w.1) :=
    ((continuous_snd.dotProduct continuous_const).measurable).prodMk
      (measurable_const.prodMk measurable_fst)
  exact h.comp hm

/-- **Hayashi, (7.1.13)**, p. 451: `m(w; θ) = −½log(2π) − log(σ) − ½((y − x'β)/σ)²`,
`σ = √σ²`. -/
theorem eq_7_1_13 {K : ℕ} (w : ℝ × (Fin K → ℝ)) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) :
    nrLogF w θ = -(1 / 2) * Real.log (2 * Real.pi) - Real.log √θ.2 -
      (1 / 2) * ((w.1 - w.2 ⬝ᵥ θ.1) / √θ.2) ^ 2 := by
  rw [div_pow, Real.sq_sqrt hσ.le, Real.log_sqrt hσ.le, nrLogF]
  field_simp

/-! ### Example 7.2: ML = OLS -/

/-- The data matrix `X` (`n × K`, rows `x_t'`) of the first `n` observations. -/
noncomputable def nrX {K : ℕ} (W : ℕ → Ω → ℝ × (Fin K → ℝ)) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin K) ℝ :=
  Matrix.of fun t k => (W t ω).2 k

/-- The data vector `y` of the first `n` observations. -/
noncomputable def nrY {K : ℕ} (W : ℕ → Ω → ℝ × (Fin K → ℝ)) (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun t => (W t ω).1

omit mΩ in
/-- The average log likelihood `Qₙ(θ) = (1/n) Σ log f(y_t | x_t; θ)` is `1/n` times Hayashi
Ch 1's log likelihood `log L(β, σ²)` ((1.5.5)). -/
theorem nr_mObjective {K : ℕ} (W : ℕ → Ω → ℝ × (Fin K → ℝ)) (n : ℕ) (ω : Ω)
    (θ : (Fin K → ℝ) × ℝ) :
    mObjective nrLogF W n ω θ = (n : ℝ)⁻¹ * logLik (nrX W n ω) (nrY W n ω) θ.1 θ.2 := by
  simp only [mObjective, logLik, ssr, Fintype.card_fin]
  congr 1
  rw [Finset.sum_range (fun t => nrLogF (W t ω) θ)]
  simp only [nrLogF, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, dotProduct, Pi.sub_apply, nrY, nrX, mulVec, of_apply]
  rw [← Finset.sum_div]
  simp only [sq]
  ring

omit mΩ in
/-- **Hayashi, Example 7.2** (p. 451, "as was verified in Chapter 1"): with `n ≥ 1`
observations, `X'X` nonsingular and `SSR > 0`, the conditional ML estimator of `(β₀, σ₀²)`
over `Θ = ℝ^K × ℝ₊₊` is `(OLS, SSR/n)`, and it is the unique maximiser of `Qₙ` (Hayashi Ch 1,
Proposition 1.5). -/
theorem example_7_2 {K : ℕ} (W : ℕ → Ω → ℝ × (Fin K → ℝ)) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (hX : ((nrX W n ω)ᵀ * nrX W n ω).det ≠ 0)
    (hS : 0 < olsResid (nrX W n ω) (nrY W n ω) ⬝ᵥ olsResid (nrX W n ω) (nrY W n ω)) :
    IsMaxOn (mObjective nrLogF W n ω) {θ | 0 < θ.2}
        (olsCoef (nrX W n ω) (nrY W n ω),
          olsResid (nrX W n ω) (nrY W n ω) ⬝ᵥ olsResid (nrX W n ω) (nrY W n ω) / n) ∧
      ∀ θ : (Fin K → ℝ) × ℝ, 0 < θ.2 →
        mObjective nrLogF W n ω θ = mObjective nrLogF W n ω
          (olsCoef (nrX W n ω) (nrY W n ω),
            olsResid (nrX W n ω) (nrY W n ω) ⬝ᵥ olsResid (nrX W n ω) (nrY W n ω) / n) →
        θ = (olsCoef (nrX W n ω) (nrY W n ω),
          olsResid (nrX W n ω) (nrY W n ω) ⬝ᵥ olsResid (nrX W n ω) (nrY W n ω) / n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨h1, h2⟩ := prop_1_5 (nrX W n ω) hX (nrY W n ω) hS
  simp only [Fintype.card_fin] at h1 h2
  have hn' : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hn)
  refine ⟨fun θ hθ => ?_, fun θ hθ he => ?_⟩
  · simp only [Set.mem_ofPred_eq, nr_mObjective]
    exact mul_le_mul_of_nonneg_left (h1 θ.1 θ.2 hθ) hn'.le
  · rw [nr_mObjective, nr_mObjective] at he
    obtain ⟨hb, hg⟩ := h2 θ.1 θ.2 hθ (mul_left_cancel₀ hn'.ne' he)
    exact Prod.ext hb hg

/-! ### Example 7.7: concavity after reparameterisation -/

/-- The reparameterisation of Example 7.7: `τ(β, σ²) = (δ', γ)'` with `δ = β/σ`, `γ = 1/σ`,
`σ = √σ²`, as a vector in `ℝ^(K+1)`. -/
noncomputable def nrTau {K : ℕ} (θ : (Fin K → ℝ) × ℝ) : Fin (K + 1) → ℝ :=
  Fin.snoc (fun i => θ.1 i / √θ.2) (1 / √θ.2)

/-- The inverse reparameterisation: `β = δ/γ`, `σ² = 1/γ²`. -/
noncomputable def nrTauInv {K : ℕ} (l : Fin (K + 1) → ℝ) : (Fin K → ℝ) × ℝ :=
  (fun i => l (Fin.castSucc i) / l (Fin.last K), 1 / l (Fin.last K) ^ 2)

/-- Hayashi, (7.2.7), p. 462: the reparameterised log likelihood
`m̃(w; λ) = −½log(2π) + log(γ) − ½(γy − x'δ)²`, `λ = (δ', γ)'`. -/
noncomputable def nrLogFt {K : ℕ} (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) : ℝ :=
  -(1 / 2) * Real.log (2 * Real.pi) + Real.log (l (Fin.last K)) -
    (1 / 2) * (l (Fin.last K) * w.1 - w.2 ⬝ᵥ Fin.init l) ^ 2

/-- The linear map `λ ↦ γy − x'δ`. -/
def nrLin {K : ℕ} (w : ℝ × (Fin K → ℝ)) : (Fin (K + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun l := l (Fin.last K) * w.1 - w.2 ⬝ᵥ Fin.init l
  map_add' u v := by
    rw [show Fin.init (u + v) = Fin.init u + Fin.init v from rfl, dotProduct_add, Pi.add_apply]
    ring
  map_smul' c u := by
    rw [show Fin.init (c • u) = c • Fin.init u from rfl, dotProduct_smul, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
    ring

/-- **Hayashi, (7.2.7)**, p. 462: on `γ > 0`, `m(w; τ⁻¹(λ)) = m̃(w; λ)`. -/
theorem eq_7_2_7 {K : ℕ} (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) : nrLogF w (nrTauInv l) = nrLogFt w l := by
  have hg := hl.ne'
  have hlog : Real.log (1 / l (Fin.last K) ^ 2) = -(2 * Real.log (l (Fin.last K))) := by
    rw [one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  simp only [nrLogF, nrTauInv, nrLogFt, dotProduct, Fin.init]
  rw [hlog]
  have e : w.1 - ∑ i, w.2 i * (l (Fin.castSucc i) / l (Fin.last K)) =
      (l (Fin.last K) * w.1 - ∑ i, w.2 i * l (Fin.castSucc i)) / l (Fin.last K) := by
    rw [eq_div_iff hg, sub_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [e]
  field_simp
  ring

/-- `nrLogF` is measurable in the data. -/
theorem nr_logF_measurable {K : ℕ} (θ : (Fin K → ℝ) × ℝ) :
    Measurable fun w : ℝ × (Fin K → ℝ) => nrLogF w θ := by
  unfold nrLogF
  exact measurable_const.sub (((measurable_fst.sub
    (continuous_snd.dotProduct continuous_const).measurable).pow_const 2).div_const _)

/-- The concavity of `m̃(w; ·)` on `Λ = {γ > 0}`: `log γ`, and `−½(γy − x'δ)²` (a concave function
of the linear function `γy − x'δ`), plus a constant. -/
theorem nr_logFt_concave {K : ℕ} (w : ℝ × (Fin K → ℝ)) :
    ConcaveOn ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)} (nrLogFt w) := by
  have hΛ : Convex ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)} :=
    (convex_Ioi (0 : ℝ)).is_linear_preimage (LinearMap.proj (Fin.last K)).isLinear
  have hlog : ConcaveOn ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)}
      fun l => Real.log (l (Fin.last K)) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.comp_linearMap
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (K + 1) => ℝ) (Fin.last K))
    exact h
  have hq0 := (((Even.convexOn_pow (𝕜 := ℝ) even_two).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).neg).comp_linearMap (nrLin w)
  have hq : ConcaveOn ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)}
      fun l => -(1 / 2 * (nrLin w l) ^ 2) :=
    (hq0.subset (Set.subset_univ _) hΛ).congr fun l _ => by
      simp only [Function.comp_apply, smul_eq_mul, Pi.neg_apply]
  refine (((concaveOn_const (-(1 / 2) * Real.log (2 * Real.pi)) hΛ).add hlog).add hq).congr
    fun l _ => ?_
  simp only [nrLogFt, nrLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
  ring

/-- **Hayashi, Example 7.7** (pp. 461–462): `τ(β, σ²) = (β/σ, 1/σ)` is one-to-one on
`Θ = ℝ^K × ℝ₊₊` with inverse `τ⁻¹(δ, γ) = (δ/γ, 1/γ²)`, maps `Θ` onto `Λ = ℝ^K × ℝ₊₊`, which is
convex and open, `τ⁻¹` is continuous on `Λ`, and `m(w; τ⁻¹(λ))` is concave on `Λ` for every
`w` ((7.2.7)). -/
theorem example_7_7 {K : ℕ} :
    (∀ θ : (Fin K → ℝ) × ℝ, 0 < θ.2 → nrTauInv (nrTau θ) = θ) ∧
      nrTau '' {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} = {l | 0 < l (Fin.last K)} ∧
      Convex ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)} ∧
      IsOpen {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)} ∧
      (∀ l : Fin (K + 1) → ℝ, 0 < l (Fin.last K) → ContinuousAt nrTauInv l) ∧
      ∀ w : ℝ × (Fin K → ℝ),
        ConcaveOn ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)} fun l => nrLogF w (nrTauInv l) := by
  have hinv : ∀ θ : (Fin K → ℝ) × ℝ, 0 < θ.2 → nrTauInv (nrTau θ) = θ := by
    intro θ hθ
    have hs := (Real.sqrt_pos.2 hθ).ne'
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [nrTauInv, nrTau, Fin.snoc_castSucc, Fin.snoc_last]
      field_simp
    · simp only [nrTauInv, nrTau, Fin.snoc_last]
      rw [div_pow, Real.sq_sqrt hθ.le]
      field_simp
  refine ⟨hinv, ?_, (convex_Ioi (0 : ℝ)).is_linear_preimage (LinearMap.proj (Fin.last K)).isLinear,
    isOpen_lt continuous_const (continuous_apply _), fun l hl => ?_, fun w => ?_⟩
  · ext l
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      simp only [Set.mem_ofPred_eq, nrTau, Fin.snoc_last]
      exact one_div_pos.2 (Real.sqrt_pos.2 hθ)
    · intro hl
      have hl' : 0 < l (Fin.last K) := hl
      refine ⟨nrTauInv l, by simp only [Set.mem_ofPred_eq, nrTauInv]; positivity, ?_⟩
      have hsq : √(1 / l (Fin.last K) ^ 2) = 1 / l (Fin.last K) := by
        rw [one_div, Real.sqrt_inv, Real.sqrt_sq hl'.le, one_div]
      conv_rhs => rw [← Fin.snoc_init_self l]
      simp only [nrTau, nrTauInv, hsq]
      congr 1
      · funext i
        simp only [Fin.init]
        field_simp
      · field_simp
  · have hne := hl.ne'
    refine ContinuousAt.prodMk (continuousAt_pi.2 fun i => ?_) ?_
    · exact (continuous_apply _).continuousAt.div (continuous_apply _).continuousAt hne
    · exact continuousAt_const.div ((continuous_apply _).continuousAt.pow 2) (pow_ne_zero 2 hne)
  · exact (nr_logFt_concave w).congr fun l hl => (eq_7_2_7 w hl).symm

/-- Hayashi, p. 461 and footnote 7: the normal regression `m(w; θ)` is "not necessarily
concave" in `θ = (β', σ²)'`. At `y = 0`, `x = 0` it is `−½log(2π) − ½log σ²`, convex in `σ²`:
midpoint concavity fails between `σ² = 1` and `σ² = 3` (`log 4 > log 3`). -/
theorem example_7_7_not_concave {K : ℕ} :
    ¬ ConcaveOn ℝ {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} (nrLogF ((0 : ℝ), (0 : Fin K → ℝ))) := by
  intro h
  have h1 : ((0 : Fin K → ℝ), (1 : ℝ)) ∈ {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} := by
    simp only [Set.mem_ofPred_eq]; norm_num
  have h3 : ((0 : Fin K → ℝ), (3 : ℝ)) ∈ {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} := by
    simp only [Set.mem_ofPred_eq]; norm_num
  have hc := h.2 h1 h3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [nrLogF, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, dotProduct_zero, sub_zero,
    Real.log_one] at hc
  norm_num at hc
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-! ### Example 7.8: identification and consistency -/

omit mΩ in
/-- The set of `y` at which two normal densities with different parameters agree is finite
unless `σ² = σ₀²` and `x'β = x'β₀` (a nonzero quadratic in `y` vanishes there). -/
theorem nr_section_null {K : ℕ} {θ θ₀ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) (hσ₀ : 0 < θ₀.2)
    (x : Fin K → ℝ) (hxB : ¬ (θ.2 = θ₀.2 ∧ x ⬝ᵥ θ.1 = x ⬝ᵥ θ₀.1)) :
    volume {y : ℝ | nrDens (y, x) θ = nrDens (y, x) θ₀} = 0 := by
  set v := θ.2
  set v₀ := θ₀.2
  set μ := x ⬝ᵥ θ.1
  set μ₀ := x ⬝ᵥ θ₀.1
  set a := -(1 / (2 * v)) + 1 / (2 * v₀)
  set b := μ / v - μ₀ / v₀
  set c := -(1 / 2) * Real.log v + (1 / 2) * Real.log v₀ - μ ^ 2 / (2 * v) + μ₀ ^ 2 / (2 * v₀)
  set q : Polynomial ℝ := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C c
  have hq0 : q ≠ 0 := by
    by_cases ha : a = 0
    · have hv : v = v₀ := by
        have : 1 / (2 * v₀) = 1 / (2 * v) := by linarith
        field_simp at this
        linarith
      have hμ : μ ≠ μ₀ := fun h => hxB ⟨hv, h⟩
      have hb : b ≠ 0 := by
        simp only [b, hv]
        rw [← sub_div]
        exact div_ne_zero (sub_ne_zero.2 hμ) hσ₀.ne'
      intro hq
      apply hb
      have := congrArg (fun r : Polynomial ℝ => r.coeff 1) hq
      simpa [q] using this
    · intro hq
      apply ha
      have := congrArg (fun r : Polynomial ℝ => r.coeff 2) hq
      simpa [q] using this
  refine measure_mono_null (fun y hy => ?_)
    ((Polynomial.finite_setOfPred_isRoot hq0).measure_zero volume)
  have hl := congrArg Real.log (show nrDens (y, x) θ = nrDens (y, x) θ₀ from hy)
  rw [nr_log_dens _ hσ, nr_log_dens _ hσ₀] at hl
  have e : q.eval y = nrLogF (y, x) θ - nrLogF (y, x) θ₀ := by
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, nrLogF, a, b, c, μ, μ₀, v, v₀]
    ring
  change q.IsRoot y
  rw [Polynomial.IsRoot.def, e, hl, sub_self]

/-- **Hayashi, Example 7.8** (pp. 465–466), identification: if `E(x_t x_t')` is nonsingular,
the normal regression model satisfies conditional density identification: for `θ ≠ θ₀` in `Θ`,
`f(y_t | x_t; θ) ≠ f(y_t | x_t; θ₀)` with positive probability (if `σ² ≠ σ₀²`, or `β ≠ β₀`
and `x_t'β ≠ x_t'β₀`, the two densities agree only at finitely many `y`). -/
theorem example_7_8_ident {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ × (Fin K → ℝ)} (hW : Measurable W) {μx : Measure (Fin K → ℝ)}
    {θ₀ : (Fin K → ℝ) × ℝ} (hσ₀ : 0 < θ₀.2)
    (hcond : IsCondDensity P W μx volume fun w => nrDens w θ₀)
    (hx : ∀ i, MemLp (fun ω => (W ω).2 i) 2 P) (hdet : (ebasMxx P fun ω => (W ω).2).det ≠ 0)
    {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) (hne : θ ≠ θ₀) :
    P {ω | nrDens (W ω) θ ≠ nrDens (W ω) θ₀} ≠ 0 := by
  set E : Set (ℝ × (Fin K → ℝ)) := {w | nrDens w θ = nrDens w θ₀}
  have hE : MeasurableSet E := measurableSet_eq_fun (nr_dens_measurable θ) (nr_dens_measurable θ₀)
  set B : Set (Fin K → ℝ) := {_x | θ.2 = θ₀.2} ∩ {x | x ⬝ᵥ θ.1 = x ⬝ᵥ θ₀.1}
  have hc1 : Continuous fun x : Fin K → ℝ => x ⬝ᵥ θ.1 := continuous_id.dotProduct continuous_const
  have hc0 : Continuous fun x : Fin K → ℝ => x ⬝ᵥ θ₀.1 :=
    continuous_id.dotProduct continuous_const
  have hB : MeasurableSet B :=
    (MeasurableSet.const _).inter (measurableSet_eq_fun hc1.measurable hc0.measurable)
  have hfm : Measurable fun w : ℝ × (Fin K → ℝ) => ENNReal.ofReal (nrDens w θ₀) :=
    ENNReal.measurable_ofReal.comp (nr_dens_measurable θ₀)
  -- `P(W ∈ E) ≤ P(x ∈ B)`
  have hle : P (W ⁻¹' E) ≤ P (W ⁻¹' (Prod.snd ⁻¹' B)) := by
    have h1 := hcond (E.indicator 1) (measurable_one.indicator hE)
    have h2 := hcond ((Prod.snd ⁻¹' B).indicator 1) (measurable_one.indicator (measurable_snd hB))
    rw [← lintegral_indicator_one (hW hE), ← lintegral_indicator_one (hW (measurable_snd hB))]
    have e1 : ∀ S : Set (ℝ × (Fin K → ℝ)), (W ⁻¹' S).indicator (1 : Ω → ℝ≥0∞) =
        fun ω => S.indicator 1 (W ω) := fun S => by
      funext ω
      by_cases h : W ω ∈ S <;> simp [Set.indicator, h]
    rw [e1, e1, h1, h2]
    refine lintegral_mono fun x => ?_
    by_cases hxB : x ∈ B
    · refine lintegral_mono fun y => ?_
      have : (y, x) ∈ Prod.snd ⁻¹' B := hxB
      by_cases hE' : (y, x) ∈ E <;> simp [Set.indicator_of_mem this, hE']
    · have hnull := nr_section_null hσ hσ₀ x (fun h => hxB ⟨h.1, h.2⟩)
      have hae : ∀ᵐ y ∂volume, y ∉ {y : ℝ | nrDens (y, x) θ = nrDens (y, x) θ₀} :=
        measure_eq_zero_iff_ae_notMem.1 hnull
      have h0 : ∫⁻ y, ENNReal.ofReal (nrDens (y, x) θ₀) * E.indicator 1 (y, x) = 0 := by
        rw [← lintegral_zero]
        refine lintegral_congr_ae (hae.mono fun y hy => ?_)
        change ENNReal.ofReal _ * E.indicator 1 (y, x) = 0
        rw [Set.indicator_of_notMem (show (y, x) ∉ E from hy), mul_zero]
      simp only at h0 ⊢
      rw [h0]
      exact zero_le
  intro hP
  have hcompl : {ω | nrDens (W ω) θ ≠ nrDens (W ω) θ₀} = (W ⁻¹' E)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, E]
  rw [hcompl] at hP
  have hPE : P (W ⁻¹' E) = 1 := (prob_compl_eq_zero_iff (hW hE)).1 hP
  have hPB : P (W ⁻¹' (Prod.snd ⁻¹' B)) = 1 :=
    le_antisymm prob_le_one (hPE ▸ hle)
  have hPBc : P (W ⁻¹' (Prod.snd ⁻¹' B))ᶜ = 0 :=
    (prob_compl_eq_zero_iff (hW (measurable_snd hB))).2 hPB
  by_cases hβ : θ.1 = θ₀.1
  · have hv : θ.2 ≠ θ₀.2 := fun hv => hne (Prod.ext hβ hv)
    have hB0 : B = ∅ := by
      ext x
      simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hv h.1
    rw [hB0, Set.preimage_empty, Set.preimage_empty, measure_empty] at hPB
    exact zero_ne_one hPB
  · refine ebas_measure_ne hx hdet (sub_ne_zero.2 hβ) (measure_mono_null (fun ω hω => ?_) hPBc)
    simp only [Set.mem_ofPred_eq, dotProduct_sub, ne_eq, sub_eq_zero] at hω
    simp only [Set.mem_compl_iff, Set.mem_preimage, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact fun h => hω h.2

/-- **Hayashi, Example 7.8** (p. 466), the moment identity behind condition (b): with
`ε_t = y_t − x_t'β₀` and `E(ε_t x_t) = 0`,
`E[(y_t − x_t'β)²] = E(ε_t²) + (β₀ − β)'E(x_t x_t')(β₀ − β)`. -/
theorem example_7_8_moment {K : ℕ} {P : Measure Ω} {y : Ω → ℝ} {x : Ω → Fin K → ℝ}
    {β₀ : Fin K → ℝ} (hε : MemLp (fun ω => y ω - x ω ⬝ᵥ β₀) 2 P)
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P)
    (horth : ∀ i, ∫ ω, (y ω - x ω ⬝ᵥ β₀) * x ω i ∂P = 0) (β : Fin K → ℝ) :
    ∫ ω, (y ω - x ω ⬝ᵥ β) ^ 2 ∂P =
      ∫ ω, (y ω - x ω ⬝ᵥ β₀) ^ 2 ∂P + (β₀ - β) ⬝ᵥ (ebasMxx P x *ᵥ (β₀ - β)) := by
  set d := β₀ - β
  have hd := ebas_memLp_dot hx d
  have hcross : ∫ ω, (y ω - x ω ⬝ᵥ β₀) * (x ω ⬝ᵥ d) ∂P = 0 := by
    have hi : ∀ i, Integrable (fun ω => (y ω - x ω ⬝ᵥ β₀) * x ω i * d i) P := fun i =>
      (hε.integrable_mul (hx i)).mul_const (d i)
    have e : (fun ω => (y ω - x ω ⬝ᵥ β₀) * (x ω ⬝ᵥ d)) =
        fun ω => ∑ i, (y ω - x ω ⬝ᵥ β₀) * x ω i * d i := by
      funext ω
      simp only [dotProduct, Finset.mul_sum, mul_assoc]
    rw [e, integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_mul_const, horth i, zero_mul]
  have e : (fun ω => (y ω - x ω ⬝ᵥ β) ^ 2) = fun ω =>
      (y ω - x ω ⬝ᵥ β₀) ^ 2 + 2 * ((y ω - x ω ⬝ᵥ β₀) * (x ω ⬝ᵥ d)) + (x ω ⬝ᵥ d) ^ 2 := by
    funext ω
    simp only [d, dotProduct_sub]
    ring
  have i1 : Integrable (fun ω => (y ω - x ω ⬝ᵥ β₀) ^ 2) P := hε.integrable_sq
  have i2 : Integrable (fun ω => 2 * ((y ω - x ω ⬝ᵥ β₀) * (x ω ⬝ᵥ d))) P :=
    (hε.integrable_mul hd).const_mul 2
  have i3 : Integrable (fun ω => (x ω ⬝ᵥ d) ^ 2) P := hd.integrable_sq
  have i12 : Integrable (fun ω => (y ω - x ω ⬝ᵥ β₀) ^ 2 +
      2 * ((y ω - x ω ⬝ᵥ β₀) * (x ω ⬝ᵥ d))) P := i1.add i2
  rw [e, integral_add i12 i3, integral_add i1 i2, integral_const_mul, hcross,
    ebas_quad hx d]
  ring

/-- Hayashi, Example 7.8, condition (b) of Proposition 7.6 (p. 466): if `y_t` and `x_t` have
finite second moments, `E|log f(y_t | x_t; θ)| < ∞` for every `θ`. -/
theorem example_7_8_integrable {K : ℕ} {P : Measure Ω} {W : Ω → ℝ × (Fin K → ℝ)}
    (hy : MemLp (fun ω => (W ω).1) 2 P) (hx : ∀ i, MemLp (fun ω => (W ω).2 i) 2 P)
    [IsFiniteMeasure P] (θ : (Fin K → ℝ) × ℝ) :
    Integrable (fun ω => nrLogF (W ω) θ) P := by
  have hr : MemLp (fun ω => (W ω).1 - (W ω).2 ⬝ᵥ θ.1) 2 P :=
    hy.sub (ebas_memLp_dot hx θ.1)
  exact (integrable_const _).sub (hr.integrable_sq.div_const _)

/-- **Hayashi, Example 7.8** (p. 466): "the conditional ML estimator of the linear regression
model with normal errors (derived under the i.i.d. assumption for `{y_t, x_t}`) is consistent
if `{y_t, x_t}` is ergodic stationary and `E(x_t x_t')` is nonsingular" (with `E(y_t²)`,
`E‖x_t‖² < ∞`). The estimator is computed in Example 7.7's parameters `λ = (δ', γ)'`: every
maximiser `λ̂` of the concave reparameterised objective gives `θ̂ = τ⁻¹(λ̂)`, which maximises the
original objective, and `θ̂ →p θ₀` (F6's `prop_7_4_reparam`, with `example_7_7`, the KL
inequality `eq_7_2_12` and `example_7_8_ident`). -/
theorem example_7_8 {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × (Fin K → ℝ)} (hW : ∀ t, Measurable (W t))
    (hst : IsStrictlyStationary P W) (herg : IsErgodicProc P W) {μx : Measure (Fin K → ℝ)}
    {θ₀ : (Fin K → ℝ) × ℝ} (hσ₀ : 0 < θ₀.2)
    (hcond : IsCondDensity P (W 0) μx volume fun w => nrDens w θ₀)
    (hy : MemLp (fun ω => (W 0 ω).1) 2 P) (hx : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P)
    (hdet : (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0) {lh : ℕ → Ω → (Fin (K + 1) → ℝ)}
    (hlh : ∀ n ω, (∃ l ∈ nrTau '' {θ : (Fin K → ℝ) × ℝ | 0 < θ.2},
        IsMaxOn (mObjective (fun w l => nrLogF w (nrTauInv l)) W n ω)
          (nrTau '' {θ : (Fin K → ℝ) × ℝ | 0 < θ.2}) l) →
      lh n ω ∈ nrTau '' {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} ∧
        IsMaxOn (mObjective (fun w l => nrLogF w (nrTauInv l)) W n ω)
          (nrTau '' {θ : (Fin K → ℝ) × ℝ | 0 < θ.2}) (lh n ω)) :
    (∀ n ω, lh n ω ∈ nrTau '' {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} →
      IsMaxOn (mObjective (fun w l => nrLogF w (nrTauInv l)) W n ω)
        (nrTau '' {θ : (Fin K → ℝ) × ℝ | 0 < θ.2}) (lh n ω) →
      nrTauInv (lh n ω) ∈ {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} ∧
        IsMaxOn (mObjective nrLogF W n ω) {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} (nrTauInv (lh n ω))) ∧
    TendstoInMeasure P (fun n ω => nrTauInv (lh n ω)) atTop (fun _ => θ₀) := by
  obtain ⟨hinv, himg, hΛc, hΛo, hcont, hcv⟩ := example_7_7 (K := K)
  have hθ₀ : θ₀ ∈ {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} := hσ₀
  refine prop_7_4_reparam (Θ := {θ : (Fin K → ℝ) × ℝ | 0 < θ.2}) hW hst herg nrTau nrTauInv
    hinv hθ₀ ?_ (himg ▸ hΛc) ?_
    (himg ▸ hcv) (fun l _ => (nr_logF_measurable _)) ?_
    (fun l _ => example_7_8_integrable hy hx _) hlh
  · have : 0 < nrTau θ₀ (Fin.last K) := by
      have h := himg ▸ Set.mem_image_of_mem nrTau hθ₀
      exact h
    exact hcont _ this
  · rw [himg, hΛo.interior_eq]
    exact himg ▸ Set.mem_image_of_mem nrTau hθ₀
  · rintro l ⟨θ, hθ, rfl⟩ hne
    have hθ' : 0 < θ.2 := hθ
    have hne' : θ ≠ θ₀ := fun h => hne (h ▸ rfl)
    rw [hinv θ hθ', hinv θ₀ hσ₀]
    have hpos : ∀ θ' : (Fin K → ℝ) × ℝ, 0 < θ'.2 →
        ∀ w : ℝ × (Fin K → ℝ), 0 < (fun θ w => nrDens w θ) θ' w :=
      fun θ' h w => nr_dens_pos w h
    have hint : ∀ θ' : (Fin K → ℝ) × ℝ, 0 < θ'.2 →
        Integrable (fun ω => Real.log (nrDens (W 0 ω) θ')) P := fun θ' h =>
      (example_7_8_integrable hy hx θ').congr (ae_of_all _ fun ω => (nr_log_dens _ h).symm)
    have key := (eq_7_2_12 (f := fun θ w => nrDens w θ) (hW 0) hcond
      (nr_dens_measurable θ₀) (nr_dens_measurable θ) (hpos θ₀ hσ₀) (hpos θ hθ')
      (fun x => nr_dens_lintegral x hσ₀) (fun x => nr_dens_lintegral x hθ')
      (hint θ₀ hσ₀) (hint θ hθ')).1
      (example_7_8_ident (hW 0) hσ₀ hcond hx hdet hθ' hne')
    simp only [nr_log_dens _ hθ', nr_log_dens _ hσ₀] at key
    exact key

/-- Non-vacuity of Example 7.8: i.i.d. `y_t ~ N(0, 1)` with the intercept `x_t = 1` (`K = 1`)
follow the normal regression model with `θ₀ = (β₀, σ₀²) = (0, 1)`, and all hypotheses of
`example_7_8` hold, so the conditional ML estimator is consistent. -/
theorem example_7_8_instance :
    ∃ (P : Measure (ℕ → ℝ)) (W : ℕ → (ℕ → ℝ) → ℝ × (Fin 1 → ℝ)),
      IsProbabilityMeasure P ∧ RandomSample P W ∧
      IsCondDensity P (W 0) (Measure.dirac fun _ => 1) volume
        (fun w => nrDens w ((0 : Fin 1 → ℝ), (1 : ℝ))) ∧
      MemLp (fun ω => (W 0 ω).1) 2 P ∧ (∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P) ∧
      (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0 ∧
      ∀ lh : ℕ → (ℕ → ℝ) → (Fin 2 → ℝ),
        (∀ n ω, (∃ l ∈ nrTau '' {θ : (Fin 1 → ℝ) × ℝ | 0 < θ.2},
            IsMaxOn (mObjective (fun w l => nrLogF w (nrTauInv l)) W n ω)
              (nrTau '' {θ : (Fin 1 → ℝ) × ℝ | 0 < θ.2}) l) →
          lh n ω ∈ nrTau '' {θ : (Fin 1 → ℝ) × ℝ | 0 < θ.2} ∧
            IsMaxOn (mObjective (fun w l => nrLogF w (nrTauInv l)) W n ω)
              (nrTau '' {θ : (Fin 1 → ℝ) × ℝ | 0 < θ.2}) (lh n ω)) →
        TendstoInMeasure P (fun n ω => nrTauInv (lh n ω)) atTop
          (fun _ => ((0 : Fin 1 → ℝ), (1 : ℝ))) := by
  obtain ⟨hrs, hsf⟩ := randomSample_coord (gaussianReal 0 1)
  set P := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  have hg : Measurable fun b : ℝ => (b, (fun _ => 1 : Fin 1 → ℝ)) :=
    measurable_id.prodMk measurable_const
  set W : ℕ → (ℕ → ℝ) → ℝ × (Fin 1 → ℝ) := fun t ω => (ω t, fun _ => 1)
  have hW : RandomSample P W := hrs.comp hg
  have hmap : P.map (fun ω : ℕ → ℝ => ω 0) = gaussianReal 0 1 := (hsf 0).map_eq
  have hcond : IsCondDensity P (W 0) (Measure.dirac fun _ => 1) volume
      (fun w => nrDens w ((0 : Fin 1 → ℝ), (1 : ℝ))) := by
    intro g hgm
    have hc : Measurable fun b : ℝ => g (b, fun _ => 1) := hgm.comp hg
    rw [show (∫⁻ ω, g (W 0 ω) ∂P) = ∫⁻ b, g (b, fun _ => 1) ∂(P.map fun ω => ω 0) from
      (lintegral_map hc (measurable_pi_apply 0)).symm, hmap,
      gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hc, lintegral_dirac]
    simp only [nrDens, dotProduct_zero, Real.toNNReal_one, gaussianPDF, Pi.mul_apply]
  have hx : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P := fun i => memLp_const 1
  have hy : MemLp (fun ω => (W 0 ω).1) 2 P := by
    have h := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    rw [← hmap] at h
    exact (memLp_map_measure_iff (by rw [hmap]; exact aestronglyMeasurable_id)
      (measurable_pi_apply 0).aemeasurable).1 h
  have hdet : (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0 := by
    rw [Matrix.det_unique]
    simp only [ebasMxx, W, of_apply, mul_one, integral_const, probReal_univ, smul_eq_mul]
    norm_num
  refine ⟨P, W, inferInstance, hW, hcond, hy, hx, hdet, fun lh hlh => ?_⟩
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  exact (example_7_8 hW.measurable hst herg (by norm_num) hcond hy hx hdet hlh).2

end Hayashi.ExtremumEstimators
