/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The bivariate DOLS projection algebra

Hayashi, *Econometrics* (2000), §10.4, pp. 652–656. In the bivariate triangular system (10.4.2)
`y_{1t} = γy_{2t} + z*_t`, `Δy_{2t} = u_{2t}`, all second moments are computed with zero means,
so covariances are `E(XY)`. The hypotheses are the second-moment content of "`(z*_t, u_{2t})` is
i.i.d. with mean zero" (no correlation across different dates) and `Cov(y_{2,0}, ·) = 0`.

* **(10.4.3)** `Cov(y_{2t}, z*_t) = Cov(u_{2t}, z*_t)` (`eq_10_4_3`).
* **(10.4.4)**: with `β₀ = Cov(u_{2t}, z*_t)/Var(u_{2t})` and `v_t = z*_t − β₀u_{2t}`,
  `Cov(u_{2t}, v_t) = 0` (`eq_10_4_4`); **(10.4.5)** the augmented cointegrating regression
  (`eq_10_4_5`); **(10.4.6)** `Cov(Δy_{2s}, v_t) = 0` for all `s, t` (`eq_10_4_6`);
  **(10.4.7)** strict exogeneity of the level `y_{2s}` (`eq_10_4_7`, from any errors uncorrelated
  with all `Δy_{2s}` and with `y_{2,0}`).
* **(10.4.9)–(10.4.11)**: with finitely many leads and lags,
  `z*_t = Σ_{|j|≤p} β_jΔy_{2,t−j} + v_t` turns the cointegrating regression into the DOLS
  regression (`eq_10_4_11`), and the level regressor stays strictly exogenous whenever `v_t` is
  uncorrelated with every `Δy_{2s}` (`eq_10_4_7`).
* **(10.4.14)–(10.4.15)**: the `t`-value with the standard error rescaled by `λ̂_v/s` is the usual
  `t`-value times `s/λ̂_v` (`eq_10_4_15`).
-/

namespace Hayashi.Cointegration

open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `E(XY)` is integrable for square-integrable `X`, `Y`. -/
theorem dols_integrable_mul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω * g ω) P :=
  hf.integrable_mul hg

/-- Hayashi, **(10.4.7)**, p. 653: if `y_{2t} = y_{2,0} + Δy_{2,1} + ⋯ + Δy_{2t}` and `w` is
uncorrelated with `y_{2,0}` and with every `Δy_{2s}`, then `w` is uncorrelated with every level
`y_{2t}`. -/
theorem eq_10_4_7 {u : ℕ → Ω → ℝ} {y0 w : Ω → ℝ} (hu : ∀ s, MemLp (u s) 2 P) (hy0 : MemLp y0 2 P)
    (hw : MemLp w 2 P) (h0 : ∫ ω, y0 ω * w ω ∂P = 0) (hs : ∀ s, ∫ ω, u (s + 1) ω * w ω ∂P = 0)
    (t : ℕ) : ∫ ω, (y0 ω + ∑ s ∈ range t, u (s + 1) ω) * w ω ∂P = 0 := by
  simp only [add_mul, Finset.sum_mul]
  rw [integral_add (dols_integrable_mul hy0 hw)
    (integrable_finsetSum _ fun s _ => dols_integrable_mul (hu _) hw),
    integral_finsetSum _ fun s _ => dols_integrable_mul (hu _) hw, h0]
  simp [hs]

/-- Hayashi, **(10.4.3)**, p. 652: `Cov(y_{2t}, z*_t) = Cov(u_{2t}, z*_t)` when
`Cov(y_{2,0}, z*_t) = 0` and `u_{2s}` is uncorrelated with `z*_t` for `s ≠ t`. -/
theorem eq_10_4_3 {u z : ℕ → Ω → ℝ} {y0 : Ω → ℝ} (hu : ∀ s, MemLp (u s) 2 P)
    (hz : ∀ s, MemLp (z s) 2 P) (hy0 : MemLp y0 2 P) (h0 : ∀ t, ∫ ω, y0 ω * z t ω ∂P = 0)
    (hcross : ∀ s t, s ≠ t → ∫ ω, u s ω * z t ω ∂P = 0) (t : ℕ) :
    ∫ ω, (y0 ω + ∑ s ∈ range t, u (s + 1) ω) * z t ω ∂P =
      if t = 0 then 0 else ∫ ω, u t ω * z t ω ∂P := by
  simp only [add_mul, Finset.sum_mul]
  rw [integral_add (dols_integrable_mul hy0 (hz t))
    (integrable_finsetSum _ fun s _ => dols_integrable_mul (hu _) (hz t)),
    integral_finsetSum _ fun s _ => dols_integrable_mul (hu _) (hz t), h0, zero_add]
  rcases t with _ | t
  · simp
  · rw [Finset.sum_eq_single t (fun s hs hst => hcross _ _ (by
      have := Finset.mem_range.1 hs; omega)) (by simp)]
    simp

/-- Hayashi, **(10.4.4)**, p. 652: the projection error `v_t = z*_t − β₀u_{2t}`,
`β₀ = Cov(u_{2t}, z*_t)/Var(u_{2t})`, is uncorrelated with `u_{2t}`. -/
theorem eq_10_4_4 {u z : Ω → ℝ} (hu : MemLp u 2 P) (hz : MemLp z 2 P)
    (hvar : ∫ ω, u ω * u ω ∂P ≠ 0) :
    ∫ ω, u ω * (z ω - (∫ ω, u ω * z ω ∂P) / (∫ ω, u ω * u ω ∂P) * u ω) ∂P = 0 := by
  simp only [mul_sub]
  rw [integral_sub (dols_integrable_mul hu hz) ((dols_integrable_mul hu hu).const_mul
    ((∫ ω, u ω * z ω ∂P) / (∫ ω, u ω * u ω ∂P)) |>.congr (by
      filter_upwards with ω; ring))]
  have : ∫ ω, u ω * ((∫ ω, u ω * z ω ∂P) / (∫ ω, u ω * u ω ∂P) * u ω) ∂P =
      (∫ ω, u ω * z ω ∂P) / (∫ ω, u ω * u ω ∂P) * ∫ ω, u ω * u ω ∂P := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  rw [this, div_mul_cancel₀ _ hvar, sub_self]

/-- Hayashi, **(10.4.5)**, p. 652: substituting `z*_t = β₀Δy_{2t} + v_t` into the cointegrating
regression gives the augmented cointegrating regression `y_{1t} = γy_{2t} + β₀Δy_{2t} + v_t`. -/
theorem eq_10_4_5 {γ β0 y1 y2 dy2 z v : ℝ} (h1 : y1 = γ * y2 + z) (hz : z = β0 * dy2 + v) :
    y1 = γ * y2 + β0 * dy2 + v := by
  rw [h1, hz]; ring

/-- Hayashi, **(10.4.6)**, p. 652: for `s ≠ t`,
`Cov(Δy_{2s}, v_t) = Cov(u_{2s}, z*_t) − β₀Cov(u_{2s}, u_{2t}) = 0` (no correlation across
dates); together with (10.4.4), `Δy_{2s}` is uncorrelated with `v_t` for all `s, t`. -/
theorem eq_10_4_6 {us zt ut : Ω → ℝ} (hus : MemLp us 2 P) (hzt : MemLp zt 2 P)
    (hut : MemLp ut 2 P) (β0 : ℝ) (h1 : ∫ ω, us ω * zt ω ∂P = 0)
    (h2 : ∫ ω, us ω * ut ω ∂P = 0) : ∫ ω, us ω * (zt ω - β0 * ut ω) ∂P = 0 := by
  simp only [mul_sub]
  rw [integral_sub (dols_integrable_mul hus hzt) ((dols_integrable_mul hus hut).const_mul β0
    |>.congr (by filter_upwards with ω; ring))]
  have : ∫ ω, us ω * (β0 * ut ω) ∂P = β0 * ∫ ω, us ω * ut ω ∂P := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  rw [this, h1, h2, mul_zero, sub_zero]

/-- Hayashi, **(10.4.9)–(10.4.11)**, p. 655: with the two-sided projection truncated at `p`
leads and lags, `z*_t = Σ_{j=−p}^{p} β_jΔy_{2,t−j} + v_t`, the cointegrating regression becomes
the DOLS regression `y_{1t} = γy_{2t} + Σ_{j=−p}^{p} β_jΔy_{2,t−j} + v_t`. -/
theorem eq_10_4_11 {γ : ℝ} {y1 y2 z v : ℤ → ℝ} (dy2 : ℤ → ℝ) (p : ℕ) (β : ℤ → ℝ)
    (h1 : ∀ t, y1 t = γ * y2 t + z t)
    (hz : ∀ t, z t = ∑ j ∈ Icc (-(p : ℤ)) p, β j * dy2 (t - j) + v t) (t : ℤ) :
    y1 t = γ * y2 t + ∑ j ∈ Icc (-(p : ℤ)) p, β j * dy2 (t - j) + v t := by
  rw [h1, hz]; ring

/-- Hayashi, **(10.4.14)–(10.4.15)**, p. 656: the `t`-value computed with the rescaled standard
error `(λ̂_v/s) × (usual standard error)` equals `(s/λ̂_v)·t`. -/
theorem eq_10_4_15 {num se s lam : ℝ} (hse : se ≠ 0) (hs : s ≠ 0) (hlam : lam ≠ 0) :
    num / (lam / s * se) = s / lam * (num / se) := by
  field_simp

end Hayashi.Cointegration
