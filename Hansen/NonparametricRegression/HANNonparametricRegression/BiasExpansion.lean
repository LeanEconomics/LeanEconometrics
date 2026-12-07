/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonparametricRegression.AIMSE
import HANNonparametricRegression.KernelAverages
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The bias expansion (19.29)–(19.32)

Hansen, *Econometrics* (2022), proof of Theorem 19.1.1, pp. 700–701.

* `bias_taylor2`: Peano's form of Taylor's theorem to second order,
  `m(x + t) − m(x) − m'(x)t − m''(x)t²/2 = o(t²)`, assuming only that `m` is differentiable
  near `x` and `m'` is differentiable at `x` (the book assumes `m''` continuous on `N`);
  `bias_taylor1`: `f(x + t) − f(x) − f'(x)t = o(t)` for `f` differentiable at `x` (the book
  assumes `f'` continuous on `N`). These are (19.30).
* `bias_integral`: for a normalized kernel with bounded support,
  `∫ K(u)(m(x + hu) − m(x))f(x + hu)du = h²(m''(x)f(x)/2 + m'(x)f'(x)) + o(h²)
  = h²f(x)B_nw(x) + o(h²)` ((19.31)–(19.32); `bias_integral_eq_B`).
* `bias_sq_integral_le`: `∫ K(u)²(m(x + hu) − m(x) − c h²)²f(x + hu)du = O(h²)`, the second
  moment bound of (19.33).
-/

open MeasureTheory Filter Topology

namespace Hansen.NonparametricRegression

/-- Hansen, (19.30), p. 700 (first line): Peano's second-order Taylor remainder. If `m` has
derivative `m'(v)` at every `v` near `x` and `m'` has derivative `m₂` at `x`, then for every
`ε > 0`, `|m(x + t) − m(x) − m'(x)t − m₂t²/2| ≤ εt²` for small `|t|`. -/
theorem bias_taylor2 {m m' : ℝ → ℝ} {x m₂ : ℝ} (hd : ∀ᶠ v in 𝓝 x, HasDerivAt m (m' v) v)
    (hd2 : HasDerivAt m' m₂ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, |t| < δ → |m (x + t) - m x - m' x * t - m₂ / 2 * t ^ 2| ≤ ε * t ^ 2 := by
  have hlo := (hasDerivAt_iff_isLittleO.1 hd2).def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hd.and hlo)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  set R : ℝ → ℝ := fun s => m (x + s) - m x - m' x * s - m₂ / 2 * s ^ 2 with hR
  set S := Set.Icc (-|t|) |t|
  have hS : ∀ s ∈ S, dist (x + s) x < δ := fun s hs => by
    rw [Real.dist_eq, add_sub_cancel_left]
    exact lt_of_le_of_lt (abs_le.2 hs) ht
  have hder : ∀ s ∈ S, HasDerivWithinAt R (m' (x + s) - m' x - m₂ * s) S s := fun s hs => by
    have h1 : HasDerivAt (fun s => m (x + s)) (m' (x + s)) s :=
      ((hball (hS s hs)).1).comp_const_add x s
    have h2 : HasDerivAt (fun s : ℝ => m₂ / 2 * s ^ 2) (m₂ * s) s := by
      have := ((hasDerivAt_pow 2 s).const_mul (m₂ / 2))
      convert this using 1; push_cast; ring
    have h3 := ((h1.sub_const (m x)).sub ((hasDerivAt_id s).const_mul (m' x))).sub h2
    simp only [id, mul_one] at h3
    exact h3.hasDerivWithinAt
  have hbound : ∀ s ∈ S, ‖m' (x + s) - m' x - m₂ * s‖ ≤ ε * |t| := fun s hs => by
    have := (hball (hS s hs)).2
    simp only [add_sub_cancel_left, smul_eq_mul, Real.norm_eq_abs] at this
    rw [Real.norm_eq_abs, mul_comm m₂ s]
    exact this.trans (mul_le_mul_of_nonneg_left (abs_le.2 hs) hε.le)
  have hmvt := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (show (0 : ℝ) ∈ S from ⟨by linarith [abs_nonneg t], abs_nonneg t⟩)
    (show t ∈ S from abs_le.1 le_rfl)
  have hR0 : R 0 = 0 := by simp [hR]
  rw [hR0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |R t| ≤ ε * |t| * |t| := hmvt
    _ = ε * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Hansen, (19.30), p. 700 (second line): `f(x + t) = f(x) + f'(x)t + o(t)`. -/
theorem bias_taylor1 {f : ℝ → ℝ} {x f₁ : ℝ} (hf : HasDerivAt f f₁ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, |t| < δ → |f (x + t) - f x - f₁ * t| ≤ ε * |t| := by
  have hlo := (hasDerivAt_iff_isLittleO.1 hf).def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hlo
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have := hball (show dist (x + t) x < δ by rwa [Real.dist_eq, add_sub_cancel_left])
  simp only [add_sub_cancel_left, smul_eq_mul, Real.norm_eq_abs] at this
  rwa [mul_comm f₁]

/-- The pointwise bound on the remainder `D` of (19.31): with `|rₘ| ≤ εt²`, `|r_f| ≤ ε|t|`,
`|t| ≤ 1`, `ε ≤ 1`, the product remainder is at most `ε t²(|f₀| + |f₁| + 1 + |m₁| + |m₂|)`. -/
theorem bias_product_bound {t ε m₁ m₂ f₀ f₁ rm rf : ℝ} (ht : |t| ≤ 1) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1) (hrm : |rm| ≤ ε * t ^ 2) (hrf : |rf| ≤ ε * |t|) :
    |(m₁ * t + m₂ / 2 * t ^ 2 + rm) * (f₀ + f₁ * t + rf) - (m₁ * t + m₂ / 2 * t ^ 2) *
      (f₀ + f₁ * t)| ≤ ε * t ^ 2 * (|f₀| + |f₁| + 1 + |m₁| + |m₂|) := by
  have e : (m₁ * t + m₂ / 2 * t ^ 2 + rm) * (f₀ + f₁ * t + rf) - (m₁ * t + m₂ / 2 * t ^ 2) *
      (f₀ + f₁ * t) = rm * (f₀ + f₁ * t + rf) + (m₁ + m₂ / 2 * t) * t * rf := by ring
  have hta : 0 ≤ |t| := abs_nonneg t
  have h1 : |f₀ + f₁ * t + rf| ≤ |f₀| + |f₁| + 1 := by
    have : |rf| ≤ 1 := hrf.trans (by nlinarith)
    calc |f₀ + f₁ * t + rf| ≤ |f₀| + |f₁ * t| + |rf| := abs_add_three _ _ _
      _ ≤ |f₀| + |f₁| + 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg f₁]
  have h2 : |m₁ + m₂ / 2 * t| ≤ |m₁| + |m₂| := by
    calc |m₁ + m₂ / 2 * t| ≤ |m₁| + |m₂ / 2 * t| := abs_add_le _ _
      _ ≤ |m₁| + |m₂| := by
        rw [abs_mul, abs_div]; norm_num; nlinarith [abs_nonneg m₂]
  rw [e]
  calc |rm * (f₀ + f₁ * t + rf) + (m₁ + m₂ / 2 * t) * t * rf|
      ≤ |rm| * |f₀ + f₁ * t + rf| + |m₁ + m₂ / 2 * t| * |t| * |rf| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ ε * t ^ 2 * (|f₀| + |f₁| + 1) + (|m₁| + |m₂|) * |t| * (ε * |t|) := by
        gcongr
    _ = ε * t ^ 2 * (|f₀| + |f₁| + 1 + |m₁| + |m₂|) := by
        rw [show (|m₁| + |m₂|) * |t| * (ε * |t|) = ε * |t| ^ 2 * (|m₁| + |m₂|) by ring, sq_abs]
        ring

/-- Hansen, (19.29)–(19.32), pp. 700: for a normalized kernel with bounded support,
`m` differentiable near `x` with `m'` differentiable at `x` (derivative `m₂`), and `f`
differentiable at `x` (derivative `f₁`),
`h⁻²[∫ K(u)(m(x + hu) − m(x))f(x + hu)du − h²(m₂f(x)/2 + m'(x)f₁)] → 0` as `h ↓ 0`. -/
theorem bias_integral {K : ℝ → ℝ} (hK : IsNormalizedKernel K) (hKm : Measurable K) {a : ℝ}
    (ha : 0 ≤ a) (hsupp : ∀ u, a < |u| → K u = 0) {m m' f : ℝ → ℝ} (hmm : Measurable m)
    (hfm : Measurable f) {x m₂ f₁ : ℝ} (hd : ∀ᶠ v in 𝓝 x, HasDerivAt m (m' v) v)
    (hd2 : HasDerivAt m' m₂ x) (hf1 : HasDerivAt f f₁ x) :
    Tendsto (fun h => ((∫ u, K u * ((m (x + h * u) - m x) * f (x + h * u))) -
      h ^ 2 * (m₂ / 2 * f x + m' x * f₁)) / h ^ 2) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C := |f x| + |f₁| + 1 + |m' x| + |m₂| with hC
  have hC0 : 0 < C := by positivity
  set ε₁ := min (ε / (2 * C)) 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by positivity) one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁C : ε₁ * C < ε := by
    have : ε₁ ≤ ε / (2 * C) := min_le_left _ _
    calc ε₁ * C ≤ ε / (2 * C) * C := mul_le_mul_of_nonneg_right this hC0.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  obtain ⟨δm, hδm, hm⟩ := bias_taylor2 hd hd2 hε₁0
  obtain ⟨δf, hδf, hf⟩ := bias_taylor1 hf1 hε₁0
  set δ := min (min δm δf) 1 with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hδm hδf) one_pos
  have hpos : 0 < δ / (a + 1) := div_pos hδ0 (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
  have hh0 : 0 < h := hh.1
  -- the polynomial part and the remainder
  set Pl : ℝ → ℝ := fun u => K u * ((m' x * (h * u) + m₂ / 2 * (h * u) ^ 2) *
    (f x + f₁ * (h * u))) with hPl
  set G : ℝ → ℝ := fun u => K u * ((m (x + h * u) - m x) * f (x + h * u)) with hG
  have hDb : ∀ u, |G u - Pl u| ≤ ε₁ * C * h ^ 2 * (u ^ 2 * K u) := fun u => by
    by_cases hu : a < |u|
    · simp [hG, hPl, hsupp u hu]
    · have htu : |h * u| < δ := by
        rw [abs_mul, abs_of_pos hh0]
        have h2 := hh.2
        rw [lt_div_iff₀ (by linarith)] at h2
        nlinarith [abs_nonneg u, not_lt.1 hu]
      have ht1 : |h * u| ≤ 1 := htu.le.trans (min_le_right _ _)
      have hrm := hm (h * u) (htu.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hrf := hf (h * u) (htu.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hb := bias_product_bound (m₁ := m' x) (m₂ := m₂) (f₀ := f x) (f₁ := f₁) ht1
        hε₁0.le hε₁1 hrm hrf
      have e1 : m (x + h * u) - m x = m' x * (h * u) + m₂ / 2 * (h * u) ^ 2 +
          (m (x + h * u) - m x - m' x * (h * u) - m₂ / 2 * (h * u) ^ 2) := by ring
      have e2 : f (x + h * u) = f x + f₁ * (h * u) + (f (x + h * u) - f x - f₁ * (h * u)) := by
        ring
      simp only [hG, hPl]
      rw [← mul_sub, abs_mul, abs_of_nonneg (hK.nonneg u), e1, e2]
      calc K u * |_| ≤ K u * (ε₁ * (h * u) ^ 2 * C) := mul_le_mul_of_nonneg_left hb (hK.nonneg u)
        _ = ε₁ * C * h ^ 2 * (u ^ 2 * K u) := by ring
  have hPli : Integrable Pl := by
    have e : Pl = fun u => (m' x * f x * h) * (u ^ 1 * K u) +
        ((m' x * f₁ + m₂ / 2 * f x) * h ^ 2) * (u ^ 2 * K u) +
        (m₂ / 2 * f₁ * h ^ 3) * (u ^ 3 * K u) := by
      funext u; simp only [hPl]; ring
    rw [e]
    exact (((hK.integrable_pow 1).const_mul _).add ((hK.integrable_pow 2).const_mul _)).add
      ((hK.integrable_pow 3).const_mul _)
  have hPlint : ∫ u, Pl u = h ^ 2 * (m₂ / 2 * f x + m' x * f₁) := by
    have i1 : Integrable (fun u => m' x * f x * h * (u ^ 1 * K u)) :=
      (hK.integrable_pow 1).const_mul _
    have i2 : Integrable (fun u => (m' x * f₁ + m₂ / 2 * f x) * h ^ 2 * (u ^ 2 * K u)) :=
      (hK.integrable_pow 2).const_mul _
    have i3 : Integrable (fun u => m₂ / 2 * f₁ * h ^ 3 * (u ^ 3 * K u)) :=
      (hK.integrable_pow 3).const_mul _
    have i12 : Integrable (fun u => m' x * f x * h * (u ^ 1 * K u) +
        (m' x * f₁ + m₂ / 2 * f x) * h ^ 2 * (u ^ 2 * K u)) := i1.add i2
    have e : Pl = fun u => (m' x * f x * h * (u ^ 1 * K u) +
        (m' x * f₁ + m₂ / 2 * f x) * h ^ 2 * (u ^ 2 * K u)) +
        m₂ / 2 * f₁ * h ^ 3 * (u ^ 3 * K u) := by
      funext u; simp only [hPl]; ring
    rw [e, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, hK.var_one]
    have h1 : ∫ u, u ^ 1 * K u = 0 := by simpa using kern_moment_one hK.isKernel
    rw [h1, kern_moment_three hK.isKernel]
    ring
  have hbnd : Integrable fun u => ε₁ * C * h ^ 2 * (u ^ 2 * K u) :=
    (hK.integrable_pow 2).const_mul _
  have hGi : Integrable G := by
    refine (hPli.norm.add hbnd).mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact (hKm.mul (((hmm.comp (measurable_const.add (measurable_const.mul measurable_id))).sub
        measurable_const).mul (hfm.comp (measurable_const.add
          (measurable_const.mul measurable_id))))).aestronglyMeasurable
    · have := hDb u
      rw [Real.norm_eq_abs]
      calc |G u| = |Pl u + (G u - Pl u)| := by ring_nf
        _ ≤ |Pl u| + |G u - Pl u| := abs_add_le _ _
        _ ≤ ‖Pl u‖ + ε₁ * C * h ^ 2 * (u ^ 2 * K u) := by rw [Real.norm_eq_abs]; linarith
  have hdiff : |(∫ u, G u) - h ^ 2 * (m₂ / 2 * f x + m' x * f₁)| ≤ ε₁ * C * h ^ 2 := by
    rw [← hPlint]
    calc |(∫ u, G u) - ∫ u, Pl u| = |∫ u, (G u - Pl u)| := by rw [integral_sub hGi hPli]
      _ ≤ ∫ u, |G u - Pl u| := abs_integral_le_integral_abs
      _ ≤ ∫ u, ε₁ * C * h ^ 2 * (u ^ 2 * K u) :=
          integral_mono (hGi.sub hPli).abs hbnd hDb
      _ = ε₁ * C * h ^ 2 := by rw [integral_const_mul, hK.var_one, mul_one]
  have hh2 : 0 < h ^ 2 := by positivity
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hh2, div_lt_iff₀ hh2]
  calc |(∫ u, G u) - h ^ 2 * (m₂ / 2 * f x + m' x * f₁)| ≤ ε₁ * C * h ^ 2 := hdiff
    _ < ε * h ^ 2 := mul_lt_mul_of_pos_right hε₁C hh2

/-- (19.32): `m₂f(x)/2 + m'(x)f₁ = f(x)B_nw(x)` when `f(x) ≠ 0`. -/
theorem bias_integral_eq_B {f₀ f₁ m₁ m₂ : ℝ} (hf : f₀ ≠ 0) :
    m₂ / 2 * f₀ + m₁ * f₁ = f₀ * biasNW m₁ m₂ f₀ f₁ := by
  unfold biasNW; field_simp

end Hansen.NonparametricRegression
