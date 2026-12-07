/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANRegressionDiscontinuity.SimpleEstimator
import HANNonparametricRegression.AIMSE
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Bias, bandwidths and kernel normalisations

Hansen, *Econometrics* (2022), §§21.4–21.6 and §21.8, pp. 749–755, and Exercise 21.6.

Proved:
* §21.5: the first-order bias `h²σ²_{K*}(m''(c+) − m''(c−))/2` vanishes with a common bandwidth
  when `m''` is continuous at `c` (`rd_bias_common_zero`), but not with different bandwidths on
  the two sides (`rd_bias_different_bw`); the asymptotic variance is nonnegative
  (`rd_avar_nonneg`). The formulas themselves are cited from Theorem 19.6, which Hansen Ch 19
  does not prove (see the source map).
* footnote 2, p. 750, and §21.8: the normalized triangular kernel at bandwidth `h` is the
  unnormalized triangular kernel `1 − |u|` at `√6 h` (`rd_est_tri`); the normalized rectangular
  kernel at `h` is the unnormalized `1/2·1{|u| ≤ 1}` at `√3 h` when no observation is exactly at
  distance `√3 h` from `c` (`rd_est_rect`); the numbers `8√6 ≈ 19.6`, `4√6 ≈ 9.8`,
  `12√6 ≈ 29.4`, `8√3 ≈ 13.86` (`rd_bandwidth_numbers`); the printed window
  `59.1984 ± 13.8 = [45.4, 72.0]` has upper end `73.0` (`rd_window_printed_false`).
* (21.3): the ROT bandwidth is Ch 19's `h₀ = (R_K σ̄²/(4B̄))^{1/5} n^{−1/5}` with
  `σ̄² = σ̂²(ξ₂ − ξ₁)` (`eq_21_3`); the reference second derivative of the polynomial with a level
  shift is `2β₂ + 6β₃x + ⋯ + q(q − 1)β_q x^{q−2}` away from `c` (`rot_second_deriv`);
* p. 752: the constants for the unnormalized kernels are `(R_K/4)^{1/5}·√3 = (9/8)^{1/5} ∈
  (1.02, 1.03)` (rectangular) and `(R_K/4)^{1/5}·√6 = 6^{1/5} ∈ (1.43, 1.44)` (triangular)
  (`rot_const_rect`, `rot_const_tri`); the printed `1.00` and `1.42` are `0.58·√3` and `0.58·√6`
  (`rot_const_printed`).
-/

namespace Hansen.RegressionDiscontinuity

open Filter Topology

open Hansen.NonparametricRegression

variable {n : ℕ}

/-! ### First-order bias and variance (§21.5) -/

/-- Hansen, p. 750: the first-order bias `(σ²_{K*}/2)(h₁²m''(c+) − h₀²m''(c−))` of `θ̂` with
bandwidths `h₀` (left) and `h₁` (right); the book's display is the case `h₀ = h₁ = h`. -/
noncomputable def rdBias (s2 h₀ h₁ m2R m2L : ℝ) : ℝ := s2 / 2 * (h₁ ^ 2 * m2R - h₀ ^ 2 * m2L)

/-- Hansen, p. 750: the asymptotic variance `(R_{K*}/(nh))(σ²(c+)/f(c+) + σ²(c−)/f(c−))`. -/
noncomputable def rdAvar (R nh s2R fR s2L fL : ℝ) : ℝ := R / nh * (s2R / fR + s2L / fL)

/-- Hansen, p. 750: the asymptotic variance is nonnegative. -/
theorem rd_avar_nonneg {R nh s2R fR s2L fL : ℝ} (hR : 0 ≤ R) (hnh : 0 ≤ nh) (h1 : 0 ≤ s2R)
    (h2 : 0 ≤ fR) (h3 : 0 ≤ s2L) (h4 : 0 ≤ fL) : 0 ≤ rdAvar R nh s2R fR s2L fL := by
  unfold rdAvar; positivity

/-- Hansen, p. 751: with a common bandwidth and `m''` continuous at `c`, the first-order bias
of `θ̂` is zero. -/
theorem rd_bias_common_zero {m2 : ℝ → ℝ} {c : ℝ} (hm : ContinuousAt m2 c) (s2 h : ℝ) :
    rdBias s2 h h (Function.rightLim m2 c) (Function.leftLim m2 c) = 0 := by
  have hr : Function.rightLim m2 c = m2 c :=
    rightLim_eq_of_tendsto (hm.tendsto.mono_left nhdsWithin_le_nhds)
  have hl : Function.leftLim m2 c = m2 c :=
    leftLim_eq_of_tendsto (hm.tendsto.mono_left nhdsWithin_le_nhds)
  rw [rdBias, hr, hl, sub_self, mul_zero]

/-- Hansen, p. 751: with different bandwidths `h₀² ≠ h₁²` the first-order bias does not
vanish even when `m''` is continuous at `c` (unless `σ²_{K*} = 0` or `m''(c) = 0`). -/
theorem rd_bias_different_bw {m2 : ℝ → ℝ} {c : ℝ} (hm : ContinuousAt m2 c) {s2 h₀ h₁ : ℝ}
    (hs : s2 ≠ 0) (hh : h₀ ^ 2 ≠ h₁ ^ 2) (hc : m2 c ≠ 0) :
    rdBias s2 h₀ h₁ (Function.rightLim m2 c) (Function.leftLim m2 c) ≠ 0 := by
  have hr : Function.rightLim m2 c = m2 c :=
    rightLim_eq_of_tendsto (hm.tendsto.mono_left nhdsWithin_le_nhds)
  have hl : Function.leftLim m2 c = m2 c :=
    leftLim_eq_of_tendsto (hm.tendsto.mono_left nhdsWithin_le_nhds)
  rw [rdBias, hr, hl, ← sub_mul]
  exact mul_ne_zero (div_ne_zero hs two_ne_zero)
    (mul_ne_zero (sub_ne_zero.2 (Ne.symm hh)) hc)

/-! ### Kernel normalisations and bandwidth conversions -/

/-- Hansen, p. 752: the unnormalized triangular kernel `K(u) = 1 − |u|` for `|u| ≤ 1`. -/
noncomputable def triU (u : ℝ) : ℝ := if |u| ≤ 1 then 1 - |u| else 0

/-- The RD estimator depends on the kernel only through its values at the points
`(Xᵢ − c)/h`. -/
theorem rd_est_congr_kernel {K K' : ℝ → ℝ} (X Y : Fin n → ℝ) (c h : ℝ)
    (hK : ∀ i, K ((X i - c) / h) = K' ((X i - c) / h)) :
    rdEst K X Y c h = rdEst K' X Y c h := by
  have e0 : rdW0 K X c c h = rdW0 K' X c c h := funext fun i => by simp only [rdW0, hK i]
  have e1 : rdW1 K X c c h = rdW1 K' X c c h := funext fun i => by simp only [rdW1, hK i]
  simp only [rdEst, rdCoef0, rdCoef1, e0, e1]

/-- The normalized triangular kernel of Table 19.1 is the rescaled unnormalized one:
`triKernel(u) = (1/√6)·triU(u/√6)`. -/
theorem tri_eq_rescale : triKernel = kernRescale triU (1 / √6) := by
  have h6 : (0 : ℝ) < √6 := by positivity
  funext u
  simp only [triKernel, kernRescale, triU, Set.indicator, Set.mem_Ioo]
  have e : |1 / √6 * u| = |u| / √6 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / √6)]; ring
  simp only [e, div_le_one h6]
  by_cases h1 : |u| < √6
  · have h1' : -√6 < u ∧ u < √6 := abs_lt.1 h1
    simp only [h1', and_self, ite_true, le_of_lt h1]
  · have h1' : ¬ (-√6 < u ∧ u < √6) := fun h => h1 (abs_lt.2 h)
    simp only [h1', ite_false]
    by_cases h2 : |u| ≤ √6
    · simp only [h2, ite_true]
      have : |u| = √6 := le_antisymm h2 (not_lt.1 h1)
      rw [this, div_self h6.ne']; ring
    · simp [h2]

/-- Hansen, p. 750, footnote 2, and Exercise 21.6: the RD estimate with the normalized
triangular kernel and bandwidth `h` equals that with the unnormalized triangular kernel on
`[−1, 1]` and bandwidth `√6 h`. -/
theorem rd_est_tri (X Y : Fin n → ℝ) (c h : ℝ) :
    rdEst triKernel X Y c h = rdEst triU X Y c (√6 * h) := by
  rw [tri_eq_rescale, rd_est_rescale _ _ _ _ _ (by positivity : (1 : ℝ) / √6 ≠ 0)]
  congr 1
  field_simp

/-- Hansen, §21.8, p. 755: the RD estimate with the normalized rectangular kernel and bandwidth
`h > 0` equals that with the unnormalized rectangular kernel `1/2·1{|u| ≤ 1}` and bandwidth
`√3 h`, provided no observation is exactly at distance `√3 h` from the cut-off (the normalized
kernel of Table 19.1 is open at `±√3`, the book's unnormalized one closed at `±1`). -/
theorem rd_est_rect (X Y : Fin n → ℝ) (c : ℝ) {h : ℝ} (hh : 0 < h)
    (hX : ∀ i, |X i - c| ≠ √3 * h) :
    rdEst rectKernel X Y c h = rdEst rectU X Y c (√3 * h) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [rd_est_congr_kernel (K' := kernRescale rectU (1 / √3)) X Y c h, rd_est_rescale _ _ _ _ _
    (by positivity : (1 : ℝ) / √3 ≠ 0)]
  · congr 1; field_simp
  · intro i
    have hu : |(X i - c) / h| ≠ √3 := fun he => hX i (by
      rw [abs_div, abs_of_pos hh, div_eq_iff hh.ne'] at he; linarith)
    simp only [rectKernel, kernRescale, rectU, Set.indicator, Set.mem_Ioo]
    have e : |1 / √3 * ((X i - c) / h)| = |(X i - c) / h| / √3 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / √3)]; ring
    simp only [e, div_le_one h3]
    by_cases h1 : |(X i - c) / h| < √3
    · have h1' := abs_lt.1 h1
      simp only [h1', and_self, ite_true, le_of_lt h1]
      ring
    · have h1' : ¬ (-√3 < (X i - c) / h ∧ (X i - c) / h < √3) := fun h => h1 (abs_lt.2 h)
      have h2 : ¬ |(X i - c) / h| ≤ √3 := fun h2 => hu (le_antisymm h2 (not_lt.1 h1))
      simp [h1', h2]

/-- Hansen, p. 750 footnote 2, p. 755 and Exercise 21.6: `8√6 ≈ 19.6`, `4√6 ≈ 9.8`,
`12√6 ≈ 29.4` (triangular) and `8√3 ≈ 13.86` (rectangular; printed `≃ 13.8`). -/
theorem rd_bandwidth_numbers :
    (19.59 < 8 * √6 ∧ 8 * √6 < 19.6) ∧ (9.79 < 4 * √6 ∧ 4 * √6 < 9.8) ∧
      (29.39 < 12 * √6 ∧ 12 * √6 < 29.4) ∧ (13.85 < 8 * √3 ∧ 8 * √3 < 13.86) := by
  have a1 : (2.4494 : ℝ) < √6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : √6 < 2.4495 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have b1 : (1.7313 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b2 : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Hansen, p. 755: the window `59.1984 ± 13.8` is `[45.3984, 72.9984]`, i.e. `[45.4, 73.0]`
to one decimal; the printed upper end `72.0` is off by one. -/
theorem rd_window_printed_false :
    (59.1984 : ℝ) - 13.8 = 45.3984 ∧ (59.1984 : ℝ) + 13.8 = 72.9984 ∧
      (72.0 : ℝ) < 59.1984 + 13.8 - 0.9 := by
  norm_num

/-! ### The rule-of-thumb bandwidth (21.3) -/

/-- Hansen, (21.3), p. 752: `h_rot = (R_K/4)^{1/5}(σ̂²(ξ₂ − ξ₁)/B̂)^{1/5}n^{−1/5}` is Ch 19's
AIMSE-optimal bandwidth (19.6) `hOpt` with `σ̄² = σ̂²(ξ₂ − ξ₁)`. -/
theorem eq_21_3 {B R s2 ξ₁ ξ₂ n : ℝ} (hB : 0 < B) (hR : 0 ≤ R) (hs : 0 ≤ s2) (hξ : ξ₁ ≤ ξ₂)
    (hn : 0 < n) :
    (R / 4) ^ ((1 : ℝ) / 5) * (s2 * (ξ₂ - ξ₁) / B) ^ ((1 : ℝ) / 5) * n ^ (-(1 : ℝ) / 5) =
      hOpt B R (s2 * (ξ₂ - ξ₁)) n := by
  have hS : 0 ≤ s2 * (ξ₂ - ξ₁) := mul_nonneg hs (sub_nonneg.2 hξ)
  rw [eq_19_7 hB hR hS hn, mul_assoc]
  congr 1
  rw [show s2 * (ξ₂ - ξ₁) / (n * B) = s2 * (ξ₂ - ξ₁) / B * n⁻¹ by field_simp,
    Real.mul_rpow (by positivity) (inv_nonneg.2 hn.le), Real.inv_rpow hn.le,
    ← Real.rpow_neg hn.le]
  congr 2
  ring

/-- The reference model of p. 751: a polynomial of order `q` plus a level shift at `c`,
`β₀ + β₁x + ⋯ + β_qx^q + γ1{x ≥ c}`. -/
noncomputable def rotPoly {q : ℕ} (β : Fin (q + 1) → ℝ) (γ c : ℝ) (x : ℝ) : ℝ :=
  ∑ j, β j * x ^ (j : ℕ) + γ * (if c ≤ x then 1 else 0)

/-- The derivative of a polynomial `Σ βⱼxʲ`. -/
theorem rot_hasDerivAt_poly {q : ℕ} (β : Fin (q + 1) → ℝ) (x : ℝ) :
    HasDerivAt (fun y => ∑ j, β j * y ^ (j : ℕ)) (∑ j, β j * ((j : ℕ) * x ^ ((j : ℕ) - 1))) x :=
  HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow (j : ℕ) x).const_mul (β j)

/-- Hansen, p. 752: away from the cut-off, the second derivative of the reference model is
`m''(x) = 2β₂ + 6β₃x + 12β₄x² + ⋯ + q(q − 1)β_qx^{q−2}` (the level shift does not enter). -/
theorem rot_second_deriv {q : ℕ} (β : Fin (q + 1) → ℝ) (γ c : ℝ) {x : ℝ} (hx : x ≠ c) :
    deriv (deriv (rotPoly β γ c)) x =
      ∑ j : Fin (q + 1), ((j : ℕ) * ((j : ℕ) - 1 : ℕ) : ℝ) * β j * x ^ ((j : ℕ) - 2) := by
  set p : ℝ → ℝ := fun y => ∑ j, β j * y ^ (j : ℕ) with hp
  have hd1 : deriv p = fun y => ∑ j, β j * ((j : ℕ) * y ^ ((j : ℕ) - 1)) :=
    funext fun y => (rot_hasDerivAt_poly β y).deriv
  have hloc : ∀ y, y ≠ c → rotPoly β γ c =ᶠ[𝓝 y]
      fun z => p z + γ * (if c ≤ y then 1 else 0) := fun y hy => by
    rcases lt_or_gt_of_ne hy with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      simp [rotPoly, hp, not_le.2 (Set.mem_Iio.1 hz), not_le.2 h]
    · filter_upwards [Ioi_mem_nhds h] with z hz
      simp [rotPoly, hp, le_of_lt (Set.mem_Ioi.1 hz), le_of_lt h]
  have hD : deriv (rotPoly β γ c) =ᶠ[𝓝 x] deriv p := by
    have hne : ∀ᶠ y in 𝓝 x, y ≠ c := isOpen_ne.mem_nhds hx
    filter_upwards [hne] with y hy
    rw [(hloc y hy).deriv_eq, deriv_add_const]
  rw [hD.deriv_eq, hd1]
  have h2 : HasDerivAt (fun y => ∑ j : Fin (q + 1), β j * ((j : ℕ) * y ^ ((j : ℕ) - 1)))
      (∑ j : Fin (q + 1), β j * ((j : ℕ) * (((j : ℕ) - 1 : ℕ) * x ^ ((j : ℕ) - 1 - 1)))) x :=
    HasDerivAt.fun_sum fun j _ =>
      ((hasDerivAt_pow ((j : ℕ) - 1) x).const_mul ((j : ℕ) : ℝ)).const_mul (β j)
  rw [h2.deriv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.sub_sub]
  ring

/-! ### The constants for the unnormalized kernels (p. 752) -/

/-- Hansen, p. 752, rectangular: the ROT constant for the unnormalized rectangular kernel is
the normalized constant `(R_K/4)^{1/5}` times `√3` (`rd_est_rect`), which is `(9/8)^{1/5} ∈
(1.02, 1.03)`; the printed `1.00` is not this constant rounded. -/
theorem rot_const_rect :
    (roughness rectKernel / 4) ^ ((1 : ℝ) / 5) * √3 = (9 / 8 : ℝ) ^ ((1 : ℝ) / 5) ∧
      1.02 < (9 / 8 : ℝ) ^ ((1 : ℝ) / 5) ∧ (9 / 8 : ℝ) ^ ((1 : ℝ) / 5) < 1.03 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e3 : √3 = (√3 ^ 5) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3.le]; norm_num
  refine ⟨?_, aimse_fifth_root_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have h5 : √3 ^ 5 = 9 * √3 := by
    have : √3 ^ 5 = (√3 ^ 2) ^ 2 * √3 := by ring
    rw [this, hs]; norm_num
  have hkey : 1 / (2 * √3) / 4 * √3 ^ 5 = 9 / 8 := by
    rw [h5]; field_simp; norm_num
  rw [rectKernel_roughness]
  calc (1 / (2 * √3) / 4) ^ ((1 : ℝ) / 5) * √3
      = (1 / (2 * √3) / 4) ^ ((1 : ℝ) / 5) * (√3 ^ 5) ^ ((1 : ℝ) / 5) := by rw [← e3]
    _ = (1 / (2 * √3) / 4 * √3 ^ 5) ^ ((1 : ℝ) / 5) :=
        (Real.mul_rpow (by positivity) (by positivity)).symm
    _ = (9 / 8 : ℝ) ^ ((1 : ℝ) / 5) := by rw [hkey]

/-- Hansen, p. 752, triangular: the ROT constant for the unnormalized triangular kernel is
`(R_K/4)^{1/5}·√6 = 6^{1/5} ∈ (1.43, 1.44)` (`rd_est_tri`); the printed `1.42` is not this
constant rounded. -/
theorem rot_const_tri :
    (roughness triKernel / 4) ^ ((1 : ℝ) / 5) * √6 = (6 : ℝ) ^ ((1 : ℝ) / 5) ∧
      1.43 < (6 : ℝ) ^ ((1 : ℝ) / 5) ∧ (6 : ℝ) ^ ((1 : ℝ) / 5) < 1.44 := by
  have h6 : (0 : ℝ) < √6 := by positivity
  have hs : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have e6 : √6 = (√6 ^ 5) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h6.le]; norm_num
  refine ⟨?_, aimse_fifth_root_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have h5 : √6 ^ 5 = 36 * √6 := by
    have : √6 ^ 5 = (√6 ^ 2) ^ 2 * √6 := by ring
    rw [this, hs]; norm_num
  have hkey : √6 / 9 / 4 * √6 ^ 5 = 6 := by
    rw [h5]
    have : √6 / 9 / 4 * (36 * √6) = √6 ^ 2 := by ring
    rw [this, hs]
  rw [triKernel_roughness]
  calc (√6 / 9 / 4) ^ ((1 : ℝ) / 5) * √6
      = (√6 / 9 / 4) ^ ((1 : ℝ) / 5) * (√6 ^ 5) ^ ((1 : ℝ) / 5) := by rw [← e6]
    _ = (√6 / 9 / 4 * √6 ^ 5) ^ ((1 : ℝ) / 5) :=
        (Real.mul_rpow (by positivity) (by positivity)).symm
    _ = (6 : ℝ) ^ ((1 : ℝ) / 5) := by rw [hkey]

/-- Hansen, p. 752: the printed constants are the rounded normalized constant `0.58` times the
scale factors: `1.00 < 0.58·√3 < 1.01` and `1.42 < 0.58·√6 < 1.43`. -/
theorem rot_const_printed :
    (1.00 < 0.58 * √3 ∧ 0.58 * √3 < 1.01) ∧ (1.42 < 0.58 * √6 ∧ 0.58 * √6 < 1.43) := by
  have a1 : (2.4494 : ℝ) < √6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : √6 < 2.4495 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have b1 : (1.7313 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b2 : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Hansen.RegressionDiscontinuity
