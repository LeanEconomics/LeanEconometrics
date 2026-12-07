/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANQuantileRegression.Identification
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Deterministic steps of Theorem 24.4 by the convexity route (Hansen §24.7; Pollard 1991,
Hjort and Pollard 1993)

* `quad_lower_bound`: a positive definite `Q` has `λ‖u‖² ≤ u'Qu` for some `λ > 0`.
* `argmin_close`: if a convex `f` is within `Δ` of the quadratic `g(u) = ½u'Qu − u'w` on the
  ball of radius `δ` around `α = Q⁻¹w` and `4Δ < λδ²`, every minimiser of `f` is within `δ` of
  `α` (the Hjort–Pollard argument: convexity along the segment from `α`).
* `knightR_convex`: Knight's remainder `s ↦ r(e, s)` is convex.
* For a law `μ` with distribution function `F`, `D`-Lipschitz, differentiable at `θ` with
  derivative `f₀`: `φ(s) = ∫ r(y − θ, s) dμ` satisfies `0 ≤ φ(s) ≤ Ds²`
  (`knightR_integral_le`) and `φ(s)/(s²/2) → f₀` (`knightR_integral_tendsto`, by L'Hôpital, the
  second-order expansion behind (24.21)–(24.22)); hence `nφ(a/√n) → a²f₀/2`
  (`knightR_integral_seq`).
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Hansen.MEstimators (checkFn example_quantile_max)

variable {k : ℕ}

/-- A symmetric matrix gives a symmetric bilinear form: `x'Qy = y'Qx`. -/
theorem dot_mulVec_symm {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.IsHermitian) (x y : Fin k → ℝ) :
    x ⬝ᵥ Q.mulVec y = y ⬝ᵥ Q.mulVec x := by
  have hT : Q.transpose = Q := by
    have := hQ.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

/-- **A positive definite matrix is coercive**: `λ‖u‖² ≤ u'Qu` for some `λ > 0`. -/
theorem quad_lower_bound {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.PosDef) :
    ∃ lam > 0, ∀ u : Fin k → ℝ, lam * ‖u‖ ^ 2 ≤ u ⬝ᵥ Q.mulVec u := by
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · refine ⟨1, one_pos, fun u => ?_⟩
    have : u = 0 := Subsingleton.elim _ _
    simp [this]
  have hnt : Nontrivial (Fin k → ℝ) := Function.nontrivial
  set f : (Fin k → ℝ) → ℝ := fun u => u ⬝ᵥ Q.mulVec u with hf
  have hfc : Continuous f := by
    simp only [hf]
    exact Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const
      continuous_id)
  have hS : (sphere (0 : Fin k → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : Fin k → ℝ) 1).exists_isMinOn hS
    hfc.continuousOn
  have hu₀ne : u₀ ≠ 0 := by
    intro h
    rw [h, mem_sphere, dist_self] at hu₀
    exact zero_ne_one hu₀
  have hpos : 0 < f u₀ := by
    have := hQ.dotProduct_mulVec_pos hu₀ne
    simpa [hf] using this
  refine ⟨f u₀, hpos, fun u => ?_⟩
  rcases eq_or_ne u 0 with hu | hu
  · simp [hu]
  · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    set v : Fin k → ℝ := ‖u‖⁻¹ • u with hv
    have hvS : v ∈ sphere (0 : Fin k → ℝ) 1 := by
      rw [mem_sphere, dist_zero_right, hv, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hn.ne']
    have h1 := hmin hvS
    have e : u = ‖u‖ • v := by
      rw [hv, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have h2 : f u = ‖u‖ ^ 2 * f v := by
      conv_lhs => rw [e]
      simp only [hf, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    simp only [Set.mem_ofPred_eq] at h1
    change f u₀ * ‖u‖ ^ 2 ≤ f u
    rw [h2]
    nlinarith [sq_nonneg ‖u‖]

/-- The quadratic `g(u) = ½u'Qu − u'w` with `Qα = w` and `Q` symmetric:
`g(α + d) = g(α) + ½d'Qd`. -/
theorem quad_expand {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.IsHermitian) {w α : Fin k → ℝ}
    (hα : Q.mulVec α = w) (d : Fin k → ℝ) :
    1 / 2 * ((α + d) ⬝ᵥ Q.mulVec (α + d)) - (α + d) ⬝ᵥ w =
      (1 / 2 * (α ⬝ᵥ Q.mulVec α) - α ⬝ᵥ w) + 1 / 2 * (d ⬝ᵥ Q.mulVec d) := by
  have hs := dot_mulVec_symm hQ α d
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [hα] at hs ⊢
  rw [hs]
  ring

/-- **The Hjort–Pollard argmin lemma** (deterministic): let `f` be convex, `Q` symmetric with
`λ‖d‖² ≤ d'Qd`, `Qα = w`, and `|f(u) − (½u'Qu − u'w)| ≤ Δ` on `closedBall α δ` with
`4Δ < λδ²`. Then every minimiser of `f` lies in `closedBall α δ`. -/
theorem argmin_close {f : (Fin k → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.IsHermitian) {lam : ℝ}
    (hlam : ∀ d : Fin k → ℝ, lam * ‖d‖ ^ 2 ≤ d ⬝ᵥ Q.mulVec d) {w α : Fin k → ℝ}
    (hα : Q.mulVec α = w) {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : 4 * Δ < lam * δ ^ 2)
    (hclose : ∀ u ∈ closedBall α δ, |f u - (1 / 2 * (u ⬝ᵥ Q.mulVec u) - u ⬝ᵥ w)| ≤ Δ)
    {u : Fin k → ℝ} (hu : IsMinOn f Set.univ u) : dist u α ≤ δ := by
  by_contra hfar
  push Not at hfar
  set r := dist u α with hr
  have hrpos : 0 < r := hδ.trans hfar
  set t := δ / r with ht
  have ht0 : 0 < t := div_pos hδ hrpos
  have ht1 : t ≤ 1 := (div_le_one hrpos).2 hfar.le
  set d : Fin k → ℝ := t • (u - α) with hd
  set p : Fin k → ℝ := α + d with hp
  have hdn : ‖d‖ = δ := by
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm, ← hr, ht,
      div_mul_cancel₀ _ hrpos.ne']
  have hpball : p ∈ closedBall α δ := by
    rw [mem_closedBall, hp, dist_eq_norm, add_sub_cancel_left, hdn]
  have hαball : α ∈ closedBall α δ := mem_closedBall_self hδ.le
  -- convexity along the segment: `f(p) ≤ (1 − t)f(α) + t f(u) ≤ f(α)`
  have hpcomb : p = (1 - t) • α + t • u := by
    rw [hp, hd, smul_sub]
    module
  have hconv := hf.2 (Set.mem_univ α) (Set.mem_univ u) (sub_nonneg.2 ht1) ht0.le (by ring)
  rw [← hpcomb] at hconv
  simp only [smul_eq_mul] at hconv
  have hmin := hu (Set.mem_univ α)
  simp only [Set.mem_ofPred_eq] at hmin
  have hfp : f p ≤ f α := by nlinarith
  -- the quadratic gains `½d'Qd ≥ ½λδ²` at `p`
  have hexp := quad_expand hQ hα d
  have hq := hlam d
  rw [hdn] at hq
  have h1 := abs_le.1 (hclose p hpball)
  have h2 := abs_le.1 (hclose α hαball)
  rw [← hp] at hexp
  nlinarith

/-! ### Knight's remainder -/

/-- `s ↦ r(e, s)` is convex. -/
theorem knightR_convex (τ e : ℝ) : ConvexOn ℝ Set.univ (fun s => knightR τ e s) := by
  have hc : ConvexOn ℝ Set.univ (checkFn τ) := by
    have h : checkFn τ = fun u => max (τ * u) ((τ - 1) * u) := funext (example_quantile_max τ)
    rw [h]
    exact ConvexOn.sup ((LinearMap.mulLeft ℝ τ).convexOn convex_univ)
      ((LinearMap.mulLeft ℝ (τ - 1)).convexOn convex_univ)
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have h := hc.2 (Set.mem_univ (e - a)) (Set.mem_univ (e - b)) hs ht hst
  simp only [smul_eq_mul] at h ⊢
  unfold knightR
  have e1 : e - (s * a + t * b) = s * (e - a) + t * (e - b) := by
    have : e = (s + t) * e := by rw [hst, one_mul]
    linear_combination this
  rw [e1]
  have e2 : checkFn τ e = s * checkFn τ e + t * checkFn τ e := by
    rw [← add_mul, hst, one_mul]
  nlinarith [e2]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- `0 ≤ φ(s) ≤ s(F(θ + s) − F(θ)) ≤ Ds²` for `φ(s) = ∫ r(y − θ, s) dμ`, a law without atoms
whose distribution function is `D`-Lipschitz. -/
theorem knightR_integral_le (hμ : Integrable id μ) (τ : ℝ) (hatom : ∀ y, μ {y} = 0) {D : ℝ}
    (hlip : ∀ a b, |cdf μ a - cdf μ b| ≤ D * |a - b|) (θ s : ℝ) :
    0 ≤ ∫ y, knightR τ (y - θ) s ∂μ ∧ ∫ y, knightR τ (y - θ) s ∂μ ≤ D * s ^ 2 := by
  refine ⟨integral_nonneg fun y => knightR_nonneg _ _ _, ?_⟩
  rw [knightR_integral hμ τ (hatom θ) s]
  have hIio : μ.real (Set.Iio (θ + s)) = cdf μ (θ + s) := by
    rw [cdf_eq_real, measureReal_def, measureReal_def,
      measure_congr (Iio_ae_eq_Iic' (hatom (θ + s)))]
  have h := pop_bound_left hμ τ θ (θ + s)
  rw [hIio] at h
  have hl := hlip (θ + s) θ
  rw [show θ + s - θ = s by ring] at hl
  have hb : s * (cdf μ (θ + s) - cdf μ θ) ≤ D * s ^ 2 := by
    calc s * (cdf μ (θ + s) - cdf μ θ) ≤ |s| * |cdf μ (θ + s) - cdf μ θ| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |s| * (D * |s|) := mul_le_mul_of_nonneg_left hl (abs_nonneg s)
      _ = D * s ^ 2 := by rw [← sq_abs s]; ring
  nlinarith

/-- **The second-order expansion** (the Hessian (24.22) at `β_τ`, by L'Hôpital): for a law
without atoms with `D`-Lipschitz distribution function `F`, differentiable at `θ` with
derivative `f₀`, `φ(s)/(s²/2) → f₀` as `s → 0`, where `φ(s) = ∫ r(y − θ, s) dμ`. -/
theorem knightR_integral_tendsto (hμ : Integrable id μ) (τ : ℝ) (hatom : ∀ y, μ {y} = 0)
    {D : ℝ} (hlip : ∀ a b, |cdf μ a - cdf μ b| ≤ D * |a - b|) {θ f₀ : ℝ}
    (hd : HasDerivAt (cdf μ) f₀ θ) :
    Tendsto (fun s => (∫ y, knightR τ (y - θ) s ∂μ) / (s ^ 2 / 2)) (𝓝[≠] 0) (𝓝 f₀) := by
  set φ : ℝ → ℝ := fun s => ∫ y, knightR τ (y - θ) s ∂μ with hφ
  have hφeq : ∀ s, φ s = ∫ y, checkFn τ (y - (θ + s)) ∂μ - ∫ y, checkFn τ (y - θ) ∂μ -
      s * (cdf μ θ - τ) := fun s => knightR_integral hμ τ (hatom θ) s
  -- `φ'(s) = F(θ + s) − F(θ)`
  have hφd : ∀ s, HasDerivAt φ (cdf μ (θ + s) - cdf μ θ) s := by
    intro s
    have hG := pop_hasDerivAt hμ τ (hatom (θ + s))
    have hshift : HasDerivAt (fun s : ℝ => ∫ y, checkFn τ (y - (θ + s)) ∂μ)
        (cdf μ (θ + s) - τ) s := by
      exact HasDerivAt.comp_const_add θ s hG
    have := (hshift.sub_const (∫ y, checkFn τ (y - θ) ∂μ)).sub
      ((hasDerivAt_id s).mul_const (cdf μ θ - τ))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun s' => hφeq s')).congr_deriv ?_
    ring
  have hgd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
    intro s
    have := (hasDerivAt_pow 2 s).div_const 2
    simpa using this
  have hφ0 : Tendsto φ (𝓝[≠] 0) (𝓝 0) := by
    have hb := fun s => knightR_integral_le hμ τ hatom hlip θ s
    have hup : Tendsto (fun s : ℝ => D * s ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => D * s ^ 2) (𝓝 0) (𝓝 (D * 0 ^ 2)) :=
        (continuous_const.mul (continuous_pow 2)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun s => (hb s).1) (fun s => (hb s).2)
  have hg0 : Tendsto (fun s : ℝ => s ^ 2 / 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => s ^ 2 / 2) (𝓝 0) (𝓝 (0 ^ 2 / 2)) :=
      ((continuous_pow 2).div_const 2).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun s => (cdf μ (θ + s) - cdf μ θ) / s) (𝓝[≠] 0) (𝓝 f₀) := by
    have := hasDerivAt_iff_tendsto_slope_zero.1 hd
    refine this.congr fun s => ?_
    simp only [smul_eq_mul]
    rw [div_eq_inv_mul]
  exact HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall fun s => hφd s)
    (Eventually.of_forall fun s => hgd s) self_mem_nhdsWithin hφ0 hg0 hdiv

/-- `n φ(a/√n) → a² f₀/2` (the mean of `Rₙ(u)` given `X = x`, `a = x'u`). -/
theorem knightR_integral_seq (hμ : Integrable id μ) (τ : ℝ) (hatom : ∀ y, μ {y} = 0)
    {D : ℝ} (hlip : ∀ a b, |cdf μ a - cdf μ b| ≤ D * |a - b|) {θ f₀ : ℝ}
    (hd : HasDerivAt (cdf μ) f₀ θ) (a : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ y, knightR τ (y - θ) (a / Real.sqrt n) ∂μ) atTop
      (𝓝 (a ^ 2 * f₀ / 2)) := by
  rcases eq_or_ne a 0 with ha | ha
  · subst ha
    simp [knightR]
  set s : ℕ → ℝ := fun n => a / Real.sqrt n with hs
  have hs0 : Tendsto s atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul a
      simpa [hs, div_eq_mul_inv] using h
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [hs, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact div_ne_zero ha (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have hlim := (knightR_integral_tendsto hμ τ hatom hlip hd).comp hs0
  have h2 := hlim.const_mul (a ^ 2 / 2)
  rw [show a ^ 2 / 2 * f₀ = a ^ 2 * f₀ / 2 by ring] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : s n ^ 2 = a ^ 2 / n := by
    simp only [hs, div_pow, Real.sq_sqrt hn'.le]
  simp only [Function.comp_apply]
  rw [hsq]
  simp only [hs]
  field_simp

end Hansen.QuantileRegression
