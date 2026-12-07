/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonparametricRegression.Epanechnikov
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Asymptotics.Defs

/-!
# AIMSE and the optimal bandwidth

Hansen, *Econometrics* (2022), §19.8 (pp. 679–681), §19.9 (p. 681) and §19.23 (pp. 697–698).

* (19.5): `AIMSE(h) = h⁴B̄ + R_K σ̄²/(nh)` (`aimse`), and its `d`-regressor analogue
  `h⁴B̄ + R_K^d σ̄²/(nh^d)` (`aimseD`, p. 697).
* **Theorem 19.3** (`theorem_19_3`): `h₀ = (R_K σ̄²/(4B̄))^{1/5} n^{−1/5}` (19.6) is the unique
  minimiser of (19.5) over `h > 0`; with `h = c n^{−1/5}` the AIMSE is exactly
  `n^{−4/5}(c⁴B̄ + R_Kσ̄²/c) = O(n^{−4/5})` (`theorem_19_3_rate`).
* The optimal AIMSE (p. 680): `AIMSE₀ = (4^{−4/5} + 4^{1/5})(R_K⁴B̄σ̄⁸)^{1/5}n^{−4/5}`
  (`aimse_at_opt`), with `1.649 < 4^{−4/5} + 4^{1/5} < 1.65` (`aimse_const_bounds`).
* **Theorem 19.4** (`theorem_19_4`): among normalized kernels (for which `B̄` and `σ̄²` do not
  depend on the kernel) the Epanechnikov kernel with its optimal bandwidth has AIMSE no larger
  than any kernel with any bandwidth (from `epan_roughness_le`).
* (19.7) (`eq_19_7`): `h₀ = (R_K/4)^{1/5}(σ̄²/(nB̄))^{1/5}`; footnote 3, `(R_K/4)^{1/5}` lies in
  `(0.58, 0.59)` for the Epanechnikov, Gaussian, triangular and biweight kernels
  (`aimse_footnote3_*`) but is above `0.59` (it is `0.591…`) for the rectangular kernel
  (`aimse_footnote3_rect`).
* **Theorem 19.11** (`theorem_19_11`, Exercise 19.6): for `d ≥ 1` regressors the AIMSE is
  minimised by `h₀ = (d R_K^d σ̄²/(4B̄ n))^{1/(4+d)} ∝ n^{−1/(4+d)}`, and with
  `h = c n^{−1/(4+d)}` the AIMSE is exactly `n^{−4/(4+d)}(c⁴B̄ + R_K^dσ̄²/c^d)`
  (`theorem_19_11_rate`, an `O(n^{−4/(4+d)})`).
-/

open Real Filter Asymptotics

namespace Hansen.NonparametricRegression

/-- Hansen, (19.5), p. 680: `AIMSE(h) = h⁴B̄ + R_K σ̄²/(nh)`. -/
noncomputable def aimse (B R S n h : ℝ) : ℝ := h ^ 4 * B + R * S / (n * h)

/-- Hansen, p. 697: the AIMSE with `d` regressors and a common bandwidth,
`h⁴B̄ + R_K^d σ̄²/(nh^d)` (here `C = R_K^d σ̄²`). -/
noncomputable def aimseD (d : ℕ) (B C n h : ℝ) : ℝ := h ^ 4 * B + C / (n * h ^ d)

/-- Hansen, Theorem 19.1.1, p. 677: the NW bias function
`B_nw(x) = m''(x)/2 + f(x)⁻¹f'(x)m'(x)`, in terms of the values `m'(x), m''(x), f(x), f'(x)`. -/
noncomputable def biasNW (m1 m2 f0 f1 : ℝ) : ℝ := m2 / 2 + f1 * m1 / f0

/-- Hansen, Theorem 19.1.2, p. 677: the local linear bias function `B_LL(x) = m''(x)/2`. -/
noncomputable def biasLL (m2 : ℝ) : ℝ := m2 / 2

/-- Hansen, (19.6), p. 680: `h₀ = (R_K σ̄²/(4B̄))^{1/5} n^{−1/5}`. -/
noncomputable def hOpt (B R S n : ℝ) : ℝ := (R * S / (4 * B)) ^ ((1 : ℝ) / 5) * n ^ (-(1 : ℝ) / 5)

/-- `(x^{k/m})^m = x^k` for `x ≥ 0`. -/
theorem aimse_rpow_pow {x : ℝ} (hx : 0 ≤ x) (k : ℝ) (m : ℕ) (hm : m ≠ 0) :
    (x ^ (k / m)) ^ m = x ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  field_simp

/-- The key inequality: `d t^{d+4} + 4 ≥ (d + 4) t^d` for `t ≥ 0` (weighted AM–GM). -/
theorem aimse_amgm (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (d + 4) * t ^ d ≤ d * t ^ (d + 4) + 4 := by
  have hd : (0 : ℝ) < d + 4 := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := d / (d + 4)) (w₂ := 4 / (d + 4))
    (p₁ := t ^ (d + 4)) (p₂ := 1) (by positivity) (by positivity) (by positivity) zero_le_one
    (by field_simp)
  rw [Real.one_rpow, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul ht] at h
  have e : ((d + 4 : ℕ) : ℝ) * (d / (d + 4)) = (d : ℕ) := by push_cast; field_simp
  rw [e] at h
  simp only [Real.rpow_natCast] at h
  have := mul_le_mul_of_nonneg_left h hd.le
  have e2 : (d + 4 : ℝ) * (d / (d + 4) * t ^ (d + 4) + 4 / (d + 4) * 1) =
      d * t ^ (d + 4) + 4 := by field_simp
  linarith

/-- The minimisation step for `h⁴B̄ + C/(nh^d)`: if `4B̄ h₀^{4+d} n = dC` then `h₀` minimises. -/
theorem aimseD_min (d : ℕ) (hd : 1 ≤ d) {B C n h₀ : ℝ} (hB : 0 < B) (hn : 0 < n) (hh₀ : 0 < h₀)
    (hfoc : 4 * B * h₀ ^ (4 + d) * n = d * C) {h : ℝ} (hh : 0 < h) :
    aimseD d B C n h₀ ≤ aimseD d B C n h := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set t := h / h₀ with htdef
  have ht : 0 < t := div_pos hh hh₀
  have hht : h = t * h₀ := by rw [htdef]; field_simp
  have hC : C = 4 * B * h₀ ^ (4 + d) * n / d := by field_simp; linarith
  have key := aimse_amgm d ht.le
  have e1 : C / (n * h₀ ^ d) = 4 * B * h₀ ^ 4 / d := by rw [hC, pow_add]; field_simp
  have e2 : C / (n * (t * h₀) ^ d) = 4 * B * h₀ ^ 4 / (d * t ^ d) := by
    rw [hC, pow_add, mul_pow]; field_simp
  unfold aimseD
  rw [hht, e1, e2, mul_pow]
  have htd : 0 < t ^ d := pow_pos ht d
  have hdiff : t ^ 4 * h₀ ^ 4 * B + 4 * B * h₀ ^ 4 / (d * t ^ d) -
      (h₀ ^ 4 * B + 4 * B * h₀ ^ 4 / d) =
      B * h₀ ^ 4 / (d * t ^ d) * (d * t ^ (d + 4) + 4 - (d + 4) * t ^ d) := by
    field_simp; ring
  have : 0 ≤ B * h₀ ^ 4 / (d * t ^ d) * (d * t ^ (d + 4) + 4 - (d + 4) * t ^ d) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- **Theorem 19.3** (Hansen, p. 680) and Exercise 19.2: for `B̄ > 0`, `R_Kσ̄² > 0`, `n > 0`,
the bandwidth (19.6) minimises the AIMSE (19.5) over `h > 0`, uniquely. -/
theorem theorem_19_3 {B R S n : ℝ} (hB : 0 < B) (hRS : 0 < R * S) (hn : 0 < n) :
    0 < hOpt B R S n ∧ (∀ h, 0 < h → aimse B R S n (hOpt B R S n) ≤ aimse B R S n h) ∧
      ∀ h, 0 < h → aimse B R S n h = aimse B R S n (hOpt B R S n) → h = hOpt B R S n := by
  set h₀ := hOpt B R S n with hh₀def
  have hq : 0 < R * S / (4 * B) := by positivity
  have hh₀ : 0 < h₀ := by unfold h₀ hOpt; positivity
  have h5 : h₀ ^ 5 * n = R * S / (4 * B) := by
    rw [hh₀def, hOpt, mul_pow]
    have a1 := aimse_rpow_pow hq.le 1 5 (by norm_num)
    have a2 := aimse_rpow_pow hn.le (-1) 5 (by norm_num)
    simp only [Nat.cast_ofNat] at a1 a2
    rw [a1, a2, Real.rpow_one, Real.rpow_neg_one]
    field_simp
  have hfoc : 4 * B * h₀ ^ (4 + 1) * n = (1 : ℕ) * (R * S) := by
    rw [show 4 + 1 = 5 from rfl, mul_assoc (4 * B), h5]; push_cast; field_simp
  have hmin : ∀ h, 0 < h → aimse B R S n h₀ ≤ aimse B R S n h := fun h hh => by
    have := aimseD_min 1 le_rfl hB hn hh₀ hfoc hh
    simpa [aimseD, aimse] using this
  refine ⟨hh₀, hmin, fun h hh heq => ?_⟩
  -- uniqueness: `t⁵ − 5t + 4 = (t − 1)²(t³ + 2t² + 3t + 4)`
  set t := h / h₀ with htdef
  have ht : 0 < t := div_pos hh hh₀
  have hht : h = t * h₀ := by rw [htdef]; field_simp
  have hRS' : R * S = 4 * B * h₀ ^ 5 * n := by
    have := h5; field_simp at this; linarith
  unfold aimse at heq
  rw [hht, hRS'] at heq
  have hfac : (t - 1) ^ 2 * (t ^ 3 + 2 * t ^ 2 + 3 * t + 4) = 0 := by
    have hA : 0 < B * h₀ ^ 4 := by positivity
    field_simp at heq
    have : B * h₀ ^ 4 * (t ^ 5 - 5 * t + 4) = 0 := by nlinarith [heq]
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hA.ne'
    · linear_combination h1
  have hpos : 0 < t ^ 3 + 2 * t ^ 2 + 3 * t + 4 := by positivity
  have : (t - 1) ^ 2 = 0 := by
    rcases mul_eq_zero.1 hfac with h1 | h1
    · exact h1
    · exact absurd h1 hpos.ne'
  have ht1 : t = 1 := by nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this]
  rw [hht, ht1, one_mul]

/-- Theorem 19.3, second part (p. 680): with `h = c n^{−1/5}` the AIMSE equals
`n^{−4/5}(c⁴B̄ + R_Kσ̄²/c)`, so `AIMSE = O(n^{−4/5})`. -/
theorem theorem_19_3_rate {B R S c : ℝ} (hc : 0 < c) :
    (∀ n : ℝ, 0 < n → aimse B R S n (c * n ^ (-(1 : ℝ) / 5)) =
      n ^ (-(4 : ℝ) / 5) * (c ^ 4 * B + R * S / c)) ∧
      (fun n : ℕ => aimse B R S n (c * (n : ℝ) ^ (-(1 : ℝ) / 5))) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (-(4 : ℝ) / 5) := by
  have hid : ∀ n : ℝ, 0 < n → aimse B R S n (c * n ^ (-(1 : ℝ) / 5)) =
      n ^ (-(4 : ℝ) / 5) * (c ^ 4 * B + R * S / c) := fun n hn => by
    unfold aimse
    have e4 : (n ^ (-(1 : ℝ) / 5)) ^ 4 = n ^ (-(4 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
    have e1 : n * n ^ (-(1 : ℝ) / 5) = (n ^ (-(4 : ℝ) / 5))⁻¹ := by
      rw [← Real.rpow_neg hn.le, ← Real.rpow_one_add' hn.le (by norm_num)]; norm_num
    have hp : 0 < n ^ (-(4 : ℝ) / 5) := Real.rpow_pos_of_pos hn _
    rw [mul_pow, e4, show n * (c * n ^ (-(1 : ℝ) / 5)) = c * (n * n ^ (-(1 : ℝ) / 5)) by ring,
      e1]
    field_simp
  refine ⟨hid, ?_⟩
  refine IsBigO.of_bound (|c ^ 4 * B + R * S / c|) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hid n hn', norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]

/-! ### The optimal AIMSE and the constant 1.65 -/

/-- p. 680: at `h₀` the two AIMSE terms are `B̄h₀⁴` and `4B̄h₀⁴`, so
`AIMSE₀ = 5B̄h₀⁴`; equivalently `AIMSE₀ = 5·4^{−4/5}(R_K⁴B̄σ̄⁸)^{1/5}n^{−4/5}`, and
`5·4^{−4/5} = 4^{−4/5} + 4^{1/5}` is the printed constant `1.65`. -/
theorem aimse_at_opt {B R S n : ℝ} (hB : 0 < B) (hR : 0 < R) (hS : 0 < S) (hn : 0 < n) :
    aimse B R S n (hOpt B R S n) = 5 * B * hOpt B R S n ^ 4 ∧
      aimse B R S n (hOpt B R S n) =
        (4 ^ (-(4 : ℝ) / 5) + 4 ^ ((1 : ℝ) / 5)) * (R ^ 4 * B * S ^ 4) ^ ((1 : ℝ) / 5) *
          n ^ (-(4 : ℝ) / 5) := by
  set h₀ := hOpt B R S n with hh₀def
  have hq : 0 < R * S / (4 * B) := by positivity
  have hh₀ : 0 < h₀ := by unfold h₀ hOpt; positivity
  have h5 : h₀ ^ 5 * n = R * S / (4 * B) := by
    rw [hh₀def, hOpt, mul_pow]
    have a1 := aimse_rpow_pow hq.le 1 5 (by norm_num)
    have a2 := aimse_rpow_pow hn.le (-1) 5 (by norm_num)
    simp only [Nat.cast_ofNat] at a1 a2
    rw [a1, a2, Real.rpow_one, Real.rpow_neg_one]
    field_simp
  have hfirst : aimse B R S n h₀ = 5 * B * h₀ ^ 4 := by
    unfold aimse
    have : R * S = 4 * B * h₀ ^ 5 * n := by field_simp at h5; linarith
    rw [this]; field_simp; ring
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  -- compare fifth powers of two positive numbers
  have e4 : (4 : ℝ) ^ (-(4 : ℝ) / 5) + 4 ^ ((1 : ℝ) / 5) = 5 * 4 ^ (-(4 : ℝ) / 5) := by
    have : (4 : ℝ) ^ ((1 : ℝ) / 5) = 4 * 4 ^ (-(4 : ℝ) / 5) := by
      rw [show ((1 : ℝ) / 5) = 1 + (-(4 : ℝ) / 5) by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one]
    rw [this]; ring
  rw [e4]
  have hL : 0 ≤ 5 * B * h₀ ^ 4 := by positivity
  have hRpos : 0 ≤ 5 * 4 ^ (-(4 : ℝ) / 5) * (R ^ 4 * B * S ^ 4) ^ ((1 : ℝ) / 5) *
      n ^ (-(4 : ℝ) / 5) := by positivity
  refine (pow_left_inj₀ hL hRpos (by norm_num : (5 : ℕ) ≠ 0)).1 ?_
  have p1 := aimse_rpow_pow (show (0 : ℝ) ≤ 4 by norm_num) (-4) 5 (by norm_num)
  have p2 := aimse_rpow_pow (show 0 ≤ R ^ 4 * B * S ^ 4 by positivity) 1 5 (by norm_num)
  have p3 := aimse_rpow_pow hn.le (-4) 5 (by norm_num)
  simp only [Nat.cast_ofNat] at p1 p2 p3
  simp only [mul_pow]
  rw [p1, p2, p3, Real.rpow_one]
  have hm4 : ∀ x : ℝ, 0 < x → x ^ (-(4 : ℝ)) = (x ^ 4)⁻¹ := fun x hx => by
    rw [Real.rpow_neg hx.le]; norm_cast
  rw [hm4 4 (by norm_num), hm4 n hn]
  have h20 : (h₀ ^ 4) ^ 5 = (h₀ ^ 5) ^ 4 := by ring
  rw [h20, show h₀ ^ 5 = R * S / (4 * B) / n by rw [eq_div_iff hn.ne', h5]]
  field_simp

/-- p. 680: the constant `4^{−4/5} + 4^{1/5}` is `1.65` to two decimals:
`1.649 < 4^{−4/5} + 4^{1/5} < 1.65`. -/
theorem aimse_const_bounds :
    1.649 < (4 : ℝ) ^ (-(4 : ℝ) / 5) + 4 ^ ((1 : ℝ) / 5) ∧
      (4 : ℝ) ^ (-(4 : ℝ) / 5) + 4 ^ ((1 : ℝ) / 5) < 1.65 := by
  set y : ℝ := 4 ^ ((4 : ℝ) / 5) with hy
  have hy0 : 0 < y := by positivity
  have hy5 : y ^ 5 = 256 := by
    have := aimse_rpow_pow (x := 4) (by norm_num) 4 5 (by norm_num)
    simp only [Nat.cast_ofNat] at this
    rw [hy, this]; norm_num
  have e : (4 : ℝ) ^ (-(4 : ℝ) / 5) + 4 ^ ((1 : ℝ) / 5) = 5 / y := by
    have h1 : (4 : ℝ) ^ (-(4 : ℝ) / 5) = y⁻¹ := by
      rw [hy, ← Real.rpow_neg (by norm_num)]; norm_num
    have h2 : (4 : ℝ) ^ ((1 : ℝ) / 5) = 4 * y⁻¹ := by
      rw [← h1, show ((1 : ℝ) / 5) = 1 + (-(4 : ℝ) / 5) by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one]
    rw [h1, h2]; field_simp; ring
  rw [e]
  have hlo : 3.03031 < y := by
    by_contra h
    have := pow_le_pow_left₀ hy0.le (le_of_not_gt h) 5
    rw [hy5] at this; norm_num at this
  have hhi : y < 3.0321 := by
    by_contra h
    have := pow_le_pow_left₀ (by norm_num) (le_of_not_gt h) 5
    rw [hy5] at this; norm_num at this
  constructor
  · rw [lt_div_iff₀ hy0]; nlinarith
  · rw [div_lt_iff₀ hy0]; nlinarith

/-- **Theorem 19.4** (Hansen, p. 681): for normalized kernels (Definition 19.2) the AIMSE
terms `B̄`, `σ̄²` do not depend on the kernel, and the Epanechnikov kernel at its optimal
bandwidth has AIMSE no larger than any normalized kernel `K` at any bandwidth `h > 0`. -/
theorem theorem_19_4 {K : ℝ → ℝ} (hK : IsNormalizedKernel K) {B S n : ℝ} (hB : 0 < B)
    (hS : 0 < S) (hn : 0 < n) {h : ℝ} (hh : 0 < h) :
    aimse B (roughness epanKernel) S n (hOpt B (roughness epanKernel) S n) ≤
      aimse B (roughness K) S n h := by
  have hE : 0 < roughness epanKernel := kern_roughness_pos epanKernel_isKernel
  have h1 := (theorem_19_3 hB (mul_pos hE hS) hn).2.1 h hh
  refine h1.trans ?_
  unfold aimse
  have := epan_roughness_le hK
  gcongr

/-! ### The reference bandwidth (19.7) and footnote 3 -/

/-- Hansen, (19.7), p. 681: `h₀ = (R_K/4)^{1/5}(σ̄²/(nB̄))^{1/5}`. -/
theorem eq_19_7 {B R S n : ℝ} (hB : 0 < B) (hR : 0 ≤ R) (hS : 0 ≤ S) (hn : 0 < n) :
    hOpt B R S n = (R / 4) ^ ((1 : ℝ) / 5) * (S / (n * B)) ^ ((1 : ℝ) / 5) := by
  unfold hOpt
  rw [← Real.mul_rpow (by positivity) (by positivity), show (-(1 : ℝ) / 5) = -((1 : ℝ) / 5) by
    ring, Real.rpow_neg hn.le, ← Real.inv_rpow hn.le,
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

/-- `a < x^{1/5} < b` from `a⁵ < x < b⁵`. -/
theorem aimse_fifth_root_bounds {a b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (h1 : a ^ 5 < x)
    (h2 : x < b ^ 5) : a < x ^ ((1 : ℝ) / 5) ∧ x ^ ((1 : ℝ) / 5) < b := by
  have hy : (x ^ ((1 : ℝ) / 5)) ^ 5 = x := by
    have := aimse_rpow_pow hx 1 5 (by norm_num)
    simpa using this
  have hy0 : 0 ≤ x ^ ((1 : ℝ) / 5) := Real.rpow_nonneg hx _
  constructor
  · by_contra h
    have := pow_le_pow_left₀ hy0 (le_of_not_gt h) 5
    linarith
  · by_contra h
    have := pow_le_pow_left₀ hb (le_of_not_gt h) 5
    linarith

/-- Footnote 3 (p. 681), Epanechnikov: `0.58 < (R_K/4)^{1/5} < 0.59`. -/
theorem aimse_footnote3_epan :
    0.58 < (roughness epanKernel / 4) ^ ((1 : ℝ) / 5) ∧
      (roughness epanKernel / 4) ^ ((1 : ℝ) / 5) < 0.59 := by
  rw [epanKernel_roughness]
  have h1 : (2.236 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √5 < 2.2361 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine aimse_fifth_root_bounds (by norm_num) (by positivity) ?_ ?_ <;> nlinarith

/-- Footnote 3 (p. 681), Gaussian: `0.58 < (R_K/4)^{1/5} < 0.59`. -/
theorem aimse_footnote3_gauss :
    0.58 < (roughness gaussKernel / 4) ^ ((1 : ℝ) / 5) ∧
      (roughness gaussKernel / 4) ^ ((1 : ℝ) / 5) < 0.59 := by
  rw [gaussKernel_roughness]
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have h1 : (1.7724 : ℝ) < √π := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have h2 : √π < 1.7725 := by rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have hp : 0 < √π := by positivity
  refine aimse_fifth_root_bounds (by norm_num) (by positivity) ?_ ?_
  · rw [div_div, lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith

/-- Footnote 3 (p. 681), triangular: `0.58 < (R_K/4)^{1/5} < 0.59`. -/
theorem aimse_footnote3_tri :
    0.58 < (roughness triKernel / 4) ^ ((1 : ℝ) / 5) ∧
      (roughness triKernel / 4) ^ ((1 : ℝ) / 5) < 0.59 := by
  rw [triKernel_roughness]
  have h1 : (2.449 : ℝ) < √6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √6 < 2.4495 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine aimse_fifth_root_bounds (by norm_num) (by positivity) ?_ ?_ <;> nlinarith

/-- Footnote 3 (p. 681), biweight: `0.58 < (R_K/4)^{1/5} < 0.59`. -/
theorem aimse_footnote3_biweight :
    0.58 < (roughness biweightKernel / 4) ^ ((1 : ℝ) / 5) ∧
      (roughness biweightKernel / 4) ^ ((1 : ℝ) / 5) < 0.59 := by
  rw [biweightKernel_roughness]
  have h1 : (2.6457 : ℝ) < √7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √7 < 2.6458 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine aimse_fifth_root_bounds (by norm_num) (by positivity) ?_ ?_ <;> nlinarith

/-- Footnote 3 (p. 681), rectangular: `(R_K/4)^{1/5} = (1/(8√3))^{1/5} > 0.59` (it is
`0.5911…`), so the printed bracket `[0.58, 0.59]` does not cover the rectangular kernel. -/
theorem aimse_footnote3_rect : 0.59 < (roughness rectKernel / 4) ^ ((1 : ℝ) / 5) := by
  rw [rectKernel_roughness]
  have h2 : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < √3 := by positivity
  have hx : (0.59 : ℝ) ^ 5 < 1 / (2 * √3) / 4 := by
    rw [div_div, lt_div_iff₀ (by positivity)]; nlinarith
  by_contra h
  have h' := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) (le_of_not_gt h) 5
  have := aimse_rpow_pow (show 0 ≤ 1 / (2 * √3) / 4 by positivity) 1 5 (by norm_num)
  simp only [Nat.cast_ofNat, Real.rpow_one] at this
  rw [this] at h'
  linarith

/-! ### Several regressors: Theorem 19.11 -/

/-- **Theorem 19.11** (Hansen, p. 698) and Exercise 19.6: with `d ≥ 1` regressors the AIMSE
`h⁴B̄ + C/(nh^d)` (`C = R_K^dσ̄²`) is minimised over `h > 0` by
`h₀ = (dC/(4B̄))^{1/(4+d)} n^{−1/(4+d)}`. -/
theorem theorem_19_11 (d : ℕ) (hd : 1 ≤ d) {B C n : ℝ} (hB : 0 < B) (hC : 0 < C) (hn : 0 < n) :
    let h₀ := (d * C / (4 * B)) ^ ((1 : ℝ) / (4 + d)) * n ^ (-(1 : ℝ) / (4 + d))
    0 < h₀ ∧ ∀ h, 0 < h → aimseD d B C n h₀ ≤ aimseD d B C n h := by
  intro h₀
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : 0 < d * C / (4 * B) := by positivity
  have hh₀ : 0 < h₀ := by positivity
  have hm : ((4 + d : ℕ) : ℝ) = 4 + d := by push_cast; ring
  have hpow : h₀ ^ (4 + d) * n = d * C / (4 * B) := by
    simp only [h₀]
    rw [mul_pow]
    have a1 := aimse_rpow_pow hq.le 1 (4 + d) (by omega)
    have a2 := aimse_rpow_pow hn.le (-1) (4 + d) (by omega)
    rw [hm] at a1 a2
    rw [a1, a2, Real.rpow_one, Real.rpow_neg_one]
    field_simp
  refine ⟨hh₀, fun h hh => aimseD_min d hd hB hn hh₀ ?_ hh⟩
  rw [mul_assoc (4 * B), hpow]; field_simp

/-- Theorem 19.11, rate (p. 698): with `h = c n^{−1/(4+d)}` the AIMSE equals
`n^{−4/(4+d)}(c⁴B̄ + C/c^d)`, hence is `O(n^{−4/(4+d)})`. -/
theorem theorem_19_11_rate (d : ℕ) {B C c : ℝ} (hc : 0 < c) :
    (∀ n : ℝ, 0 < n → aimseD d B C n (c * n ^ (-(1 : ℝ) / (4 + d))) =
      n ^ (-(4 : ℝ) / (4 + d)) * (c ^ 4 * B + C / c ^ d)) ∧
      (fun n : ℕ => aimseD d B C n (c * (n : ℝ) ^ (-(1 : ℝ) / (4 + d)))) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (-(4 : ℝ) / (4 + d)) := by
  have hid : ∀ n : ℝ, 0 < n → aimseD d B C n (c * n ^ (-(1 : ℝ) / (4 + d))) =
      n ^ (-(4 : ℝ) / (4 + d)) * (c ^ 4 * B + C / c ^ d) := fun n hn => by
    unfold aimseD
    have hd4 : (4 : ℝ) + d ≠ 0 := by positivity
    have e4 : (n ^ (-(1 : ℝ) / (4 + d))) ^ 4 = n ^ (-(4 : ℝ) / (4 + d)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; field_simp; norm_num
    have ed : n * (n ^ (-(1 : ℝ) / (4 + d))) ^ d = (n ^ (-(4 : ℝ) / (4 + d)))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_neg hn.le,
        ← Real.rpow_one_add' hn.le]
      · congr 1; field_simp; ring
      · field_simp; ring_nf; positivity
    have hp : 0 < n ^ (-(4 : ℝ) / (4 + d)) := Real.rpow_pos_of_pos hn _
    rw [mul_pow, e4, mul_pow, show n * (c ^ d * (n ^ (-(1 : ℝ) / (4 + d))) ^ d) =
      c ^ d * (n * (n ^ (-(1 : ℝ) / (4 + d))) ^ d) by ring, ed]
    field_simp
  refine ⟨hid, ?_⟩
  refine IsBigO.of_bound (|c ^ 4 * B + C / c ^ d|) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hid n hn', norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]

end Hansen.NonparametricRegression
