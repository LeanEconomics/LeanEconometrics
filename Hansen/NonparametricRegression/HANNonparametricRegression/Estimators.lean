/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonparametricRegression.KernelTable
import ApproximationAndLearning.KernelAverager
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Binned means, Nadaraya–Watson, local linear and local polynomial estimators

Hansen, *Econometrics* (2022), §§19.2–19.5, pp. 671–676. A sample is `X Y : Fin n → ℝ`.

* (19.1) binned means `binnedMean` and (19.2) the Nadaraya–Watson estimator `nw`; the rolling
  binned means estimator is NW with the indicator kernel (`eq_19_1_nw`), and with the
  rectangular kernel of Table 19.1 at bandwidth `h/√3` when no observation sits exactly at
  distance `h` (`binned_eq_nw_rect`); NW does not change if the kernel is scaled
  (`nw_smul_kernel`).
* p. 674: NW solves the weighted least squares problem of `Y` on an intercept, uniquely
  (`nw_wls`, from the exact decomposition `nw_wls_decomp`).
* §§19.4–19.5: local linear and local polynomial estimation as weighted least squares,
  `β̂ = (Z'KZ)⁻¹Z'KY` (`wlsCoef`, `lpDesign`, `lpCoef`); `β̂` minimises the weighted sum of
  squares, uniquely, whenever `Z'KZ` is invertible (`wls_min`, a corollary of
  DynamicProgramming's `least_squares` applied to `diag(√K)Z`); NW is the case `p = 0`
  (`lp_zero_eq_nw`); local polynomial fitting reproduces any polynomial of degree `≤ p`
  exactly and local linear fitting reproduces any line (`wls_reproduces`, `ll_reproduces_line`).
* p. 674, the limits in `h`: `h → ∞` gives the sample mean (`nw_tendsto_mean`, for a kernel
  continuous at `0` with `K(0) > 0`), and `h → 0` gives `m̂(Xᵢ) = Yᵢ` eventually when the `Xⱼ`
  are distinct and `K` has bounded support (`nw_eventually_eq_obs`).
-/

open Finset Filter Topology Matrix

namespace Hansen.NonparametricRegression

variable {n : ℕ}

/-- Hansen, (19.1), p. 672: the binned means estimator `Σ 1{|Xᵢ − x| ≤ h}Yᵢ / Σ 1{|Xᵢ − x| ≤ h}`. -/
noncomputable def binnedMean (X Y : Fin n → ℝ) (x h : ℝ) : ℝ :=
  (∑ i, (if |X i - x| ≤ h then 1 else 0) * Y i) / ∑ i, (if |X i - x| ≤ h then (1 : ℝ) else 0)

/-- Hansen, (19.2), p. 673: the Nadaraya–Watson estimator
`m̂(x) = Σ K((Xᵢ − x)/h)Yᵢ / Σ K((Xᵢ − x)/h)`. -/
noncomputable def nw (K : ℝ → ℝ) (X Y : Fin n → ℝ) (x h : ℝ) : ℝ :=
  (∑ i, K ((X i - x) / h) * Y i) / ∑ i, K ((X i - x) / h)

/-- p. 673: the rolling binned means estimator (19.1) is NW with the indicator kernel
`1{|u| ≤ 1}`. -/
theorem eq_19_1_nw (X Y : Fin n → ℝ) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    binnedMean X Y x h = nw (fun u => if |u| ≤ 1 then 1 else 0) X Y x h := by
  have e : ∀ i, (|(X i - x) / h| ≤ 1) ↔ (|X i - x| ≤ h) := fun i => by
    rw [abs_div, abs_of_pos hh, div_le_one hh]
  unfold binnedMean nw
  simp only [e]

/-- NW is unchanged when the kernel is multiplied by `c ≠ 0`. -/
theorem nw_smul_kernel (K : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (X Y : Fin n → ℝ) (x h : ℝ) :
    nw (fun u => c * K u) X Y x h = nw K X Y x h := by
  unfold nw
  simp only [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- p. 673: rolling binned means with half-width `h` are NW with the rectangular kernel of
Table 19.1 and bandwidth `h/√3`, provided no `Xᵢ` is exactly at distance `h` from `x` (the
table's kernel uses `|u| < √3`, (19.1) uses `≤`). -/
theorem binned_eq_nw_rect (X Y : Fin n → ℝ) (x : ℝ) {h : ℝ} (hh : 0 < h)
    (hX : ∀ i, |X i - x| ≠ h) :
    binnedMean X Y x h = nw rectKernel X Y x (h / √3) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have e : ∀ i, rectKernel ((X i - x) / (h / √3)) =
      1 / (2 * √3) * (if |X i - x| ≤ h then 1 else 0) := fun i => by
    have hmem : (X i - x) / (h / √3) ∈ Set.Ioo (-√3) √3 ↔ |X i - x| ≤ h := by
      rw [Set.mem_Ioo, ← abs_lt, abs_div, abs_of_pos (div_pos hh h3), div_lt_iff₀ (div_pos hh h3),
        mul_div_cancel₀ _ h3.ne']
      exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' (hX i)⟩
    by_cases hi : |X i - x| ≤ h
    · simp [rectKernel, Set.indicator_of_mem (hmem.2 hi), hi]
    · simp [rectKernel, Set.indicator_of_notMem (fun h' => hi (hmem.1 h')), hi]
  unfold binnedMean nw
  simp only [e, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ (by positivity)]

/-- p. 674: the weighted sum of squares decomposes about the NW estimate:
`Σ wᵢ(Yᵢ − m)² = Σ wᵢ(Yᵢ − m̂)² + (Σ wᵢ)(m − m̂)²`. -/
theorem nw_wls_decomp (K : ℝ → ℝ) (X Y : Fin n → ℝ) (x h m : ℝ)
    (hpos : ∑ i, K ((X i - x) / h) ≠ 0) :
    ∑ i, K ((X i - x) / h) * (Y i - m) ^ 2 =
      ∑ i, K ((X i - x) / h) * (Y i - nw K X Y x h) ^ 2 +
        (∑ i, K ((X i - x) / h)) * (m - nw K X Y x h) ^ 2 := by
  have hnum : ∑ i, K ((X i - x) / h) * Y i = (∑ i, K ((X i - x) / h)) * nw K X Y x h := by
    unfold nw; field_simp
  have e : ∀ i, K ((X i - x) / h) * (Y i - m) ^ 2 =
      K ((X i - x) / h) * (Y i - nw K X Y x h) ^ 2 + K ((X i - x) / h) * (m - nw K X Y x h) ^ 2 -
        2 * (m - nw K X Y x h) * (K ((X i - x) / h) * Y i -
          K ((X i - x) / h) * nw K X Y x h) := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hnum]
  ring

/-- Hansen, p. 674: with nonnegative weights and `Σ K((Xᵢ − x)/h) > 0`, the NW estimator is
the unique minimiser of `Σ K((Xᵢ − x)/h)(Yᵢ − m)²`. -/
theorem nw_wls (K : ℝ → ℝ) (X Y : Fin n → ℝ) (x h : ℝ) (hpos : 0 < ∑ i, K ((X i - x) / h))
    (m : ℝ) :
    ∑ i, K ((X i - x) / h) * (Y i - nw K X Y x h) ^ 2 ≤ ∑ i, K ((X i - x) / h) * (Y i - m) ^ 2 ∧
      (∑ i, K ((X i - x) / h) * (Y i - m) ^ 2 =
        ∑ i, K ((X i - x) / h) * (Y i - nw K X Y x h) ^ 2 → m = nw K X Y x h) := by
  rw [nw_wls_decomp K X Y x h m hpos.ne']
  refine ⟨le_add_of_nonneg_right (mul_nonneg hpos.le (sq_nonneg _)), fun heq => ?_⟩
  have : (∑ i, K ((X i - x) / h)) * (m - nw K X Y x h) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 hpos.ne'
  · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

/-! ### Weighted least squares, local linear and local polynomial estimators -/

/-- The weighted least squares coefficient `β̂ = (Z'WZ)⁻¹Z'WY` with `W = diag(w)`
(Hansen, pp. 675–676). -/
noncomputable def wlsCoef {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w Y : Fin n → ℝ) :
    Fin k → ℝ :=
  (Zᵀ * diagonal w * Z)⁻¹ *ᵥ (Zᵀ *ᵥ (fun i => w i * Y i))

/-- The weighted sum of squared residuals `Σ wᵢ(Yᵢ − Zᵢ'θ)²`. -/
def wssr {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w Y : Fin n → ℝ) (θ : Fin k → ℝ) : ℝ :=
  ∑ i, w i * ((Z *ᵥ θ) i - Y i) ^ 2

/-- Hansen, pp. 675–676: with `w ≥ 0` and `Z'WZ` invertible, `β̂ = (Z'WZ)⁻¹Z'WY` minimises
`Σ wᵢ(Yᵢ − Zᵢ'θ)²`, uniquely. Corollary of DynamicProgramming's `least_squares`
(Sargent–Stachurski) applied to the design `diag(√w)Z` and response `√w ⊙ Y`. -/
theorem wls_min {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (Y : Fin n → ℝ) (hdet : IsUnit (Zᵀ * diagonal w * Z).det) (θ : Fin k → ℝ) :
    wssr Z w Y (wlsCoef Z w Y) ≤ wssr Z w Y θ ∧
      (wssr Z w Y θ = wssr Z w Y (wlsCoef Z w Y) → θ = wlsCoef Z w Y) := by
  set s : Fin n → ℝ := fun i => √(w i) with hs
  set Zt := diagonal s * Z with hZt
  set yt : Fin n → ℝ := fun i => s i * Y i with hyt
  have hss : diagonal s * diagonal s = diagonal w := by
    rw [diagonal_mul_diagonal]; congr 1; funext i
    exact Real.mul_self_sqrt (hw i)
  have hgram : Ztᵀ * Zt = Zᵀ * diagonal w * Z := by
    rw [hZt, transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal s),
      hss, Matrix.mul_assoc]
  have hcross : Ztᵀ *ᵥ yt = Zᵀ *ᵥ (fun i => w i * Y i) := by
    rw [hZt, transpose_mul, diagonal_transpose, ← mulVec_mulVec]
    congr 1
    funext i
    simp only [mulVec_diagonal, hyt, hs, ← mul_assoc, Real.mul_self_sqrt (hw i)]
  have hlsq : SargentStachurski.ApproximationAndLearning.lsq Zt yt = wlsCoef Z w Y := by
    simp only [SargentStachurski.ApproximationAndLearning.lsq, wlsCoef, hgram, hcross]
  have hssr : ∀ θ, SargentStachurski.ApproximationAndLearning.ssr Zt yt θ = wssr Z w Y θ :=
    fun θ => by
      simp only [SargentStachurski.ApproximationAndLearning.ssr, wssr, hZt, ← mulVec_mulVec,
        mulVec_diagonal, hyt]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, mul_pow, hs, Real.sq_sqrt (hw i)]
  clear_value Zt yt
  have hinj : Function.Injective Zt.mulVec := by
    intro a b hab
    have h1 : (Zᵀ * diagonal w * Z) *ᵥ a = (Zᵀ * diagonal w * Z) *ᵥ b := by
      rw [← hgram, ← mulVec_mulVec, ← mulVec_mulVec, hab]
    have hU : IsUnit (Zᵀ * diagonal w * Z) := (isUnit_iff_isUnit_det _).2 hdet
    exact (mulVec_injective_iff_isUnit.2 hU) h1
  have := SargentStachurski.ApproximationAndLearning.least_squares Zt yt hinj θ
  rw [hlsq, hssr, hssr] at this
  exact this

/-- Hansen, p. 676: the local polynomial design `Zᵢ(x) = (1, Xᵢ − x, …, (Xᵢ − x)^p/p!)'`. -/
noncomputable def lpDesign (p : ℕ) (X : Fin n → ℝ) (x : ℝ) : Matrix (Fin n) (Fin (p + 1)) ℝ :=
  fun i j => (X i - x) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)

/-- Hansen, pp. 675–676: the local polynomial estimator
`β̂_LP(x) = (Z'KZ)⁻¹Z'KY` with `K = diag{K((Xᵢ − x)/h)}`; `p = 1` is local linear, and
`m̂(x)` is its first coordinate. -/
noncomputable def lpCoef (K : ℝ → ℝ) (p : ℕ) (X Y : Fin n → ℝ) (x h : ℝ) : Fin (p + 1) → ℝ :=
  wlsCoef (lpDesign p X x) (fun i => K ((X i - x) / h)) Y

/-- Hansen, p. 675: the local linear estimator `m̂_LL(x)`, the intercept of `β̂_LL(x)`. -/
noncomputable def llEst (K : ℝ → ℝ) (X Y : Fin n → ℝ) (x h : ℝ) : ℝ := lpCoef K 1 X Y x h 0

/-- Hansen, p. 676: the local polynomial estimator with `p = 0` is the NW estimator. -/
theorem lp_zero_eq_nw (K : ℝ → ℝ) (X Y : Fin n → ℝ) (x h : ℝ) :
    lpCoef K 0 X Y x h 0 = nw K X Y x h := by
  set w : Fin n → ℝ := fun i => K ((X i - x) / h)
  have hZ : lpDesign 0 X x = of fun _ _ => (1 : ℝ) := by
    ext i j; simp [lpDesign, Fin.fin_one_eq_zero j]
  have hM : (lpDesign 0 X x)ᵀ * diagonal w * lpDesign 0 X x = of fun _ _ => ∑ i, w i := by
    ext a b; simp [hZ, Matrix.mul_apply, diagonal]
  have hinv : ((lpDesign 0 X x)ᵀ * diagonal w * lpDesign 0 X x)⁻¹ =
      of fun _ _ => (∑ i, w i)⁻¹ := by
    rw [hM, Matrix.inv_def]
    ext a b
    simp [adjugate_fin_one, Ring.inverse_eq_inv', Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  simp only [lpCoef, wlsCoef]
  rw [hinv, hZ]
  simp [mulVec, dotProduct, nw, w, div_eq_inv_mul]

/-- Local polynomial fitting is exact for data on the model: if `Y = Zθ` and `Z'WZ` is
invertible then `β̂ = θ` (conditionally on `X`, `E[β̂ | X] = β` when `m` is a polynomial of
degree `≤ p`; p. 682 for the local linear case). -/
theorem wls_reproduces {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ)
    (hdet : IsUnit (Zᵀ * diagonal w * Z).det) (θ : Fin k → ℝ) :
    wlsCoef Z w (Z *ᵥ θ) = θ := by
  have e : (fun i => w i * (Z *ᵥ θ) i) = diagonal w *ᵥ (Z *ᵥ θ) := by
    funext i; simp [mulVec_diagonal]
  rw [wlsCoef, e, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    show (Zᵀ * diagonal w * Z)⁻¹ * Zᵀ * diagonal w * Z =
      (Zᵀ * diagonal w * Z)⁻¹ * (Zᵀ * diagonal w * Z) by simp only [Matrix.mul_assoc],
    Matrix.nonsing_inv_mul _ hdet, one_mulVec]

/-- Hansen, p. 682: if `m(x) = a + bx` and the data lie on it, `Yᵢ = a + bXᵢ`, the local
linear estimator returns `m̂_LL(x) = a + bx` and slope `b` (whenever `Z'KZ` is invertible). -/
theorem ll_reproduces_line (K : ℝ → ℝ) (X : Fin n → ℝ) (x h a b : ℝ)
    (hdet : IsUnit ((lpDesign 1 X x)ᵀ * diagonal (fun i => K ((X i - x) / h)) *
      lpDesign 1 X x).det) :
    lpCoef K 1 X (fun i => a + b * X i) x h = ![a + b * x, b] := by
  have e : (fun i => a + b * X i) = lpDesign 1 X x *ᵥ ![a + b * x, b] := by
    funext i
    simp [lpDesign, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [lpCoef, e, wls_reproduces _ _ hdet]

/-! ### The two bandwidth limits (p. 674) -/

/-- Hansen, p. 674: as `h → ∞` the NW estimator tends to the sample mean `Ȳ`, for a kernel
continuous at `0` with `K(0) > 0` and `n ≥ 1`. -/
theorem nw_tendsto_mean (K : ℝ → ℝ) (hK : ContinuousAt K 0) (hK0 : 0 < K 0) (hn : 0 < n)
    (X Y : Fin n → ℝ) (x : ℝ) :
    Tendsto (fun h => nw K X Y x h) atTop (𝓝 ((∑ i, Y i) / n)) := by
  have hu : ∀ i, Tendsto (fun h : ℝ => (X i - x) / h) atTop (𝓝 0) := fun i =>
    tendsto_const_nhds.div_atTop tendsto_id
  have hk : ∀ i, Tendsto (fun h : ℝ => K ((X i - x) / h)) atTop (𝓝 (K 0)) := fun i =>
    hK.tendsto.comp (hu i)
  have hnum : Tendsto (fun h => ∑ i, K ((X i - x) / h) * Y i) atTop (𝓝 (∑ i, K 0 * Y i)) :=
    tendsto_finsetSum _ fun i _ => (hk i).mul_const _
  have hden : Tendsto (fun h => ∑ i, K ((X i - x) / h)) atTop (𝓝 (∑ _i : Fin n, K 0)) :=
    tendsto_finsetSum _ fun i _ => hk i
  have hne : (∑ _i : Fin n, K 0) ≠ 0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast hn.ne') hK0.ne'
  have hlim : (∑ i, K 0 * Y i) / (∑ _i : Fin n, K 0) = (∑ i, Y i) / n := by
    rw [Finset.sum_const, ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [← hlim]
  exact hnum.div hden hne

/-- Hansen, p. 674: as `h → 0`, `m̂(Xᵢ) = Yᵢ` for all small `h` when the `Xⱼ` are distinct and
the kernel has bounded support (`K(u) = 0` for `|u| ≥ a`) with `K(0) > 0`. -/
theorem nw_eventually_eq_obs (K : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (hsupp : ∀ u, a ≤ |u| → K u = 0)
    (hK0 : 0 < K 0) (X Y : Fin n → ℝ) (hX : Function.Injective X) (i : Fin n) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), nw K X Y (X i) h = Y i := by
  -- the smallest gap `δ` to the other observations
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ j, j ≠ i → δ ≤ |X j - X i| := by
    by_cases hs : (Finset.univ.erase i).Nonempty
    · obtain ⟨j₀, hj₀m, hj₀⟩ := Finset.exists_min_image (Finset.univ.erase i)
        (fun j => |X j - X i|) hs
      have hne : j₀ ≠ i := (Finset.mem_erase.1 hj₀m).1
      exact ⟨|X j₀ - X i|, abs_pos.2 (sub_ne_zero.2 fun h => hne (hX h)),
        fun j hj => hj₀ j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)⟩
    · refine ⟨1, one_pos, fun j hj => absurd ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩⟩ hs⟩
  have hpos : (0 : ℝ) < δ / a := div_pos hδ ha
  filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
  have hh0 : 0 < h := hh.1
  have hzero : ∀ j, j ≠ i → K ((X j - X i) / h) = 0 := fun j hj => by
    refine hsupp _ ?_
    rw [abs_div, abs_of_pos hh0, le_div_iff₀ hh0]
    have := hh.2
    rw [lt_div_iff₀ ha] at this
    linarith [hgap j hj]
  have hsum : ∀ f : Fin n → ℝ, ∑ j, K ((X j - X i) / h) * f j = K 0 * f i := fun f => by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hzero j hj, zero_mul])
      (fun hi => absurd (Finset.mem_univ i) hi), sub_self, zero_div]
  unfold nw
  have h1 := hsum Y
  have h2 := hsum (fun _ => 1)
  simp only [mul_one] at h2
  rw [h1, h2, mul_div_cancel_left₀ _ hK0.ne']

end Hansen.NonparametricRegression
