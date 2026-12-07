/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMEstimators.Examples
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The check function and the sample criteria (Hansen §§24.2–24.4, 24.6, pp. 790–797)

The check function `ρ_τ(x) = x(τ − 1{x < 0})` of (24.10) is Chapter 22's `checkFn`
(`Hansen.MEstimators.checkFn`, with `example_quantile_max`, `example_quantile_convex` and
`example_lad`). Here:

* the sign function and `ψ_τ(x) = τ − 1{x < 0}` (`sgnH`, `psiTau`); `ρ_τ(x) = xψ_τ(x)`, the
  two branches of (24.10) (`eq_24_10`), `ρ_{1/2}(x) = |x|/2`, the derivatives
  `d|x|/dx = sgn x` and `dρ_τ/dx = ψ_τ` off zero (`hasDerivAt_abs_sgn`, `hasDerivAt_checkFn`);
* bounds: `|ψ_τ| ≤ 1`, `0 ≤ ρ_τ(x) ≤ |x|`, `ρ_τ` is 1-Lipschitz (`checkFn_lipschitz`), and the
  two subgradient inequalities `ρ_τ(u') ≥ ρ_τ(u) + ψ_τ(u)(u' − u)` and the same with
  `τ − 1{u ≤ 0}` (`checkFn_subgrad`, `checkFn_subgrad'`), which drive every population result;
* the tilt (p. 794): for `x > 0`, `ρ_τ(−x) < ρ_τ(x)` iff `τ > 1/2` (`check_tilt_iff`); the
  printed "for `τ > 0` it is tilted to the left" is false for `τ = 0.2`
  (`check_tilt_printed_false`, corrections);
* the sample criteria of §24.3 and §24.6: `Mₙ(β; τ) = n⁻¹ Σ ρ_τ(Yᵢ − Xᵢ'β)` (`qrCrit`) and the
  LAD criterion (`ladCrit = 2 qrCrit (1/2)`); `Mₙ` is convex and continuous, its set of
  minimisers is convex (`qrCrit_argmin_convex`), it is affine on any convex set on which no
  residual changes sign (the facets, `qrCrit_affine_of_sign`), the minimiser need not be unique
  (`lad_nonunique`), the linear-programming characterisation (`qr_lp_le`, `qr_lp_attained`) and
  the exact first-order condition (24.17) when no residual is zero (`eq_24_17`).
-/

namespace Hansen.QuantileRegression

open Hansen.MEstimators (checkFn example_quantile_max example_quantile_convex example_lad)
open Finset

/-- Hansen, p. 790: the sign function `sgn(x) = 1{x > 0} − 1{x < 0}` (`SignType.sign` cast to
`ℝ`). -/
noncomputable def sgnH (x : ℝ) : ℝ := (SignType.sign x : ℝ)

/-- Hansen, p. 794: `ψ_τ(x) = τ − 1{x < 0}`, the derivative of `ρ_τ` off zero (with the
right-derivative value `τ` at zero). -/
noncomputable def psiTau (τ x : ℝ) : ℝ := τ - if x < 0 then 1 else 0

/-- Hansen, p. 790: `sgn(x) = 1{x > 0} − 1{x < 0}`. -/
theorem sgnH_eq (x : ℝ) :
    sgnH x = (if 0 < x then 1 else 0) - (if x < 0 then 1 else 0) := by
  unfold sgnH
  rcases lt_trichotomy x 0 with h | h | h
  · simp [h, not_lt.2 h.le]
  · simp [h]
  · simp [h, not_lt.2 h.le]

/-- Hansen, p. 790: `d|x|/dx = sgn(x)` for `x ≠ 0`. -/
theorem hasDerivAt_abs_sgn {x : ℝ} (hx : x ≠ 0) : HasDerivAt (|·|) (sgnH x) x :=
  hasDerivAt_abs hx

/-- Hansen, (24.10), p. 794: `ρ_τ(x) = xψ_τ(x)`. -/
theorem checkFn_eq_mul_psi (τ x : ℝ) : checkFn τ x = x * psiTau τ x := rfl

/-- Hansen, (24.10), p. 794: `ρ_τ(x) = −x(1 − τ)` for `x < 0` and `xτ` for `x ≥ 0`. -/
theorem eq_24_10 (τ x : ℝ) : checkFn τ x = if x < 0 then -x * (1 - τ) else x * τ := by
  unfold checkFn
  split_ifs <;> ring

/-- Hansen, p. 794: for `τ = 0.5` the check function is the scaled absolute loss `|x|/2`. -/
theorem checkFn_half (x : ℝ) : checkFn (1 / 2) x = |x| / 2 := by
  rw [example_lad x]
  ring

/-- `ψ_τ` takes the values `τ` (`x ≥ 0`) and `τ − 1` (`x < 0`). -/
theorem psiTau_of_neg {τ x : ℝ} (hx : x < 0) : psiTau τ x = τ - 1 := by
  simp [psiTau, hx]

/-- `ψ_τ(x) = τ` for `x ≥ 0`. -/
theorem psiTau_of_nonneg {τ x : ℝ} (hx : 0 ≤ x) : psiTau τ x = τ := by
  simp [psiTau, not_lt.2 hx]

/-- Hansen, (24.23), p. 809: `|ψ_τ(x)| ≤ 1` for `τ ∈ [0, 1]`. -/
theorem psiTau_abs_le {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (x : ℝ) : |psiTau τ x| ≤ 1 := by
  rcases lt_or_ge x 0 with h | h
  · rw [psiTau_of_neg h, abs_le]
    constructor <;> linarith
  · rw [psiTau_of_nonneg h, abs_le]
    constructor <;> linarith

/-- `ψ_{1/2}(x) = sgn(x)/2` for `x ≠ 0`. -/
theorem psiTau_half {x : ℝ} (hx : x ≠ 0) : psiTau (1 / 2) x = sgnH x / 2 := by
  rw [sgnH_eq]
  rcases hx.lt_or_gt with h | h
  · rw [psiTau_of_neg h]
    simp [h, not_lt.2 h.le]
    norm_num
  · rw [psiTau_of_nonneg h.le]
    simp [h, not_lt.2 h.le]

/-- Hansen, p. 794: `ψ_τ(x) = dρ_τ(x)/dx` for `x ≠ 0`. -/
theorem hasDerivAt_checkFn (τ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (checkFn τ) (psiTau τ x) x := by
  rcases hx.lt_or_gt with h | h
  · have e : checkFn τ =ᶠ[nhds x] fun y => y * (τ - 1) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [checkFn, show y < 0 from hy]
    rw [psiTau_of_neg h]
    exact ((hasDerivAt_id x).mul_const (τ - 1)).congr_of_eventuallyEq e |>.congr_deriv (by simp)
  · have e : checkFn τ =ᶠ[nhds x] fun y => y * τ := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [checkFn, not_lt.2 (le_of_lt (show 0 < y from hy))]
    rw [psiTau_of_nonneg h.le]
    exact ((hasDerivAt_id x).mul_const τ).congr_of_eventuallyEq e |>.congr_deriv (by simp)

/-- The check function is continuous. -/
theorem continuous_checkFn (τ : ℝ) : Continuous (checkFn τ) := by
  have e : checkFn τ = fun u => max (τ * u) ((τ - 1) * u) := funext (example_quantile_max τ)
  rw [e]
  fun_prop

/-- `|ρ_τ(x)| ≤ (|τ| + 1)|x|` for every `τ`. -/
theorem abs_checkFn_le (τ x : ℝ) : |checkFn τ x| ≤ (|τ| + 1) * |x| := by
  rw [checkFn_eq_mul_psi, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
  rcases lt_or_ge x 0 with h | h
  · rw [psiTau_of_neg h]
    exact (abs_sub _ _).trans (by simp)
  · rw [psiTau_of_nonneg h]
    linarith

/-- The check function is nonnegative and bounded by `|x|` for `τ ∈ [0, 1]`. -/
theorem checkFn_le_abs {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (x : ℝ) : checkFn τ x ≤ |x| := by
  rw [eq_24_10]
  split_ifs with h
  · rw [abs_of_neg h]
    nlinarith
  · rw [abs_of_nonneg (not_lt.1 h)]
    nlinarith [not_lt.1 h]

/-- The check function is 1-Lipschitz for `τ ∈ [0, 1]`:
`|ρ_τ(a) − ρ_τ(b)| ≤ |a − b|`. -/
theorem checkFn_lipschitz {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (a b : ℝ) :
    |checkFn τ a - checkFn τ b| ≤ |a - b| := by
  rw [example_quantile_max, example_quantile_max]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [← mul_sub, abs_mul, abs_of_nonneg hτ0]
    exact mul_le_of_le_one_left (abs_nonneg _) hτ1
  · rw [← mul_sub, abs_mul, abs_of_nonpos (by linarith)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

/-- The subgradient inequality of the check function (any `τ`):
`ρ_τ(u') ≥ ρ_τ(u) + ψ_τ(u)(u' − u)` (`ψ_τ(u)` is a subgradient, also at `u = 0`). -/
theorem checkFn_subgrad (τ u u' : ℝ) :
    checkFn τ u + psiTau τ u * (u' - u) ≤ checkFn τ u' := by
  rw [checkFn_eq_mul_psi, checkFn_eq_mul_psi]
  rcases lt_or_ge u 0 with h | h <;> rcases lt_or_ge u' 0 with h' | h'
  · rw [psiTau_of_neg h, psiTau_of_neg h']; nlinarith
  · rw [psiTau_of_neg h, psiTau_of_nonneg h']; nlinarith
  · rw [psiTau_of_nonneg h, psiTau_of_neg h']; nlinarith
  · rw [psiTau_of_nonneg h, psiTau_of_nonneg h']; nlinarith

/-- The other end of the subdifferential: `ρ_τ(u') ≥ ρ_τ(u) + (τ − 1{u ≤ 0})(u' − u)` for
(any `τ`). -/
theorem checkFn_subgrad' (τ u u' : ℝ) :
    checkFn τ u + (τ - if u ≤ 0 then 1 else 0) * (u' - u) ≤ checkFn τ u' := by
  rw [checkFn_eq_mul_psi, checkFn_eq_mul_psi]
  rcases lt_or_ge 0 u with h | h
  · simp only [not_le.2 h, ↓reduceIte, psiTau_of_nonneg h.le]
    rcases lt_or_ge u' 0 with h' | h'
    · rw [psiTau_of_neg h']; nlinarith
    · rw [psiTau_of_nonneg h']; nlinarith
  · simp only [h, ↓reduceIte]
    rcases lt_or_ge u 0 with hu | hu
    · rw [psiTau_of_neg hu]
      rcases lt_or_ge u' 0 with h' | h'
      · rw [psiTau_of_neg h']; nlinarith
      · rw [psiTau_of_nonneg h']; nlinarith
    · have hu0 : u = 0 := le_antisymm h hu
      subst hu0
      rcases lt_or_ge u' 0 with h' | h'
      · rw [psiTau_of_neg h']; nlinarith
      · rw [psiTau_of_nonneg h']; nlinarith

/-- Hansen, p. 794, the tilt of the check function: for `x > 0`, the loss of the negative error
`−x` is smaller than that of `x` exactly when `τ > 1/2` (positive errors are penalised more
heavily, the check is "tilted to the left"). -/
theorem check_tilt_iff (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    checkFn τ (-x) < checkFn τ x ↔ 1 / 2 < τ := by
  rw [eq_24_10, eq_24_10]
  simp only [neg_lt_zero.2 hx, ↓reduceIte, not_lt.2 hx.le, neg_neg]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Printed error** (Hansen, p. 794: "For `τ > 0` it is tilted to the left"): the condition is
`τ > 0.5`. For `τ = 0.2 > 0` the check function has the opposite tilt to the `τ > 0.5` case:
`ρ_{0.2}(−1) > ρ_{0.2}(1)` (`check_tilt_iff`). -/
theorem check_tilt_printed_false :
    (0 : ℝ) < 0.2 ∧ checkFn 0.2 1 < checkFn 0.2 (-1) := by
  refine ⟨by norm_num, ?_⟩
  rw [eq_24_10, eq_24_10]
  norm_num

/-! ### Sample criteria -/

variable {n k : ℕ}

/-- Hansen, §24.6, p. 797: the quantile-regression criterion
`Mₙ(β; τ) = n⁻¹ Σᵢ ρ_τ(Yᵢ − Xᵢ'β)`, for data `Y : Fin n → ℝ`, `X : Fin n → ℝᵏ`. -/
noncomputable def qrCrit (τ : ℝ) (Y : Fin n → ℝ) (X : Fin n → Fin k → ℝ) (β : Fin k → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, checkFn τ (Y i - X i ⬝ᵥ β)

/-- Hansen, §24.3, p. 792: the LAD criterion `Mₙ(β) = n⁻¹ Σᵢ |Yᵢ − Xᵢ'β|`. -/
noncomputable def ladCrit (Y : Fin n → ℝ) (X : Fin n → Fin k → ℝ) (β : Fin k → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, |Y i - X i ⬝ᵥ β|

/-- Hansen, p. 797: LAD is quantile regression at `τ = 1/2`: `Mₙ^{LAD} = 2 Mₙ(·; 1/2)`. -/
theorem ladCrit_eq (Y : Fin n → ℝ) (X : Fin n → Fin k → ℝ) (β : Fin k → ℝ) :
    ladCrit Y X β = 2 * qrCrit (1 / 2) Y X β := by
  unfold ladCrit qrCrit
  have h : ∀ i, |Y i - X i ⬝ᵥ β| = 2 * checkFn (1 / 2) (Y i - X i ⬝ᵥ β) := fun i =>
    example_lad _
  simp only [h, ← mul_sum]
  ring

/-- Hansen, §24.3, p. 792: the criterion `Mₙ(·; τ)` is convex. -/
theorem qrCrit_convex (τ : ℝ) (Y : Fin n → ℝ) (X : Fin n → Fin k → ℝ) :
    ConvexOn ℝ Set.univ (qrCrit τ Y X) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have hi : ∀ i, checkFn τ (Y i - X i ⬝ᵥ (s • a + t • b)) ≤
      s * checkFn τ (Y i - X i ⬝ᵥ a) + t * checkFn τ (Y i - X i ⬝ᵥ b) := fun i =>
    (example_quantile_convex τ (Y i) (X i)).2 (Set.mem_univ a) (Set.mem_univ b) hs ht hst
  unfold qrCrit
  simp only [smul_eq_mul]
  calc (n : ℝ)⁻¹ * ∑ i, checkFn τ (Y i - X i ⬝ᵥ (s • a + t • b))
      ≤ (n : ℝ)⁻¹ * ∑ i, (s * checkFn τ (Y i - X i ⬝ᵥ a) + t * checkFn τ (Y i - X i ⬝ᵥ b)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hi i) (inv_nonneg.2 (Nat.cast_nonneg n))
    _ = s * ((n : ℝ)⁻¹ * ∑ i, checkFn τ (Y i - X i ⬝ᵥ a)) +
        t * ((n : ℝ)⁻¹ * ∑ i, checkFn τ (Y i - X i ⬝ᵥ b)) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        ring

/-- Hansen, §24.3, p. 792: the criterion `Mₙ(·; τ)` is (globally) continuous. -/
theorem qrCrit_continuous (τ : ℝ) (Y : Fin n → ℝ) (X : Fin n → Fin k → ℝ) :
    Continuous (qrCrit τ Y X) := by
  have hc := continuous_checkFn τ
  unfold qrCrit
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => hc.comp ?_)
  fun_prop

/-- Hansen, §24.3, p. 792 ("the minimum may be a set"): the set of minimisers of `Mₙ(·; τ)` is
convex. -/
theorem qrCrit_argmin_convex (τ : ℝ) (Y : Fin n → ℝ) (X : Fin n → Fin k → ℝ) :
    Convex ℝ {β | IsMinOn (qrCrit τ Y X) Set.univ β} := by
  by_cases hne : ∃ β₀, IsMinOn (qrCrit τ Y X) Set.univ β₀
  · obtain ⟨β₀, h₀⟩ := hne
    have e : {β | IsMinOn (qrCrit τ Y X) Set.univ β} =
        {β ∈ Set.univ | qrCrit τ Y X β ≤ qrCrit τ Y X β₀} := by
      ext β
      simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
      constructor
      · intro h; exact h (Set.mem_univ β₀)
      · intro h γ _; exact h.trans (h₀ (Set.mem_univ γ))
    rw [e]
    exact (qrCrit_convex τ Y X).convex_le _
  · push Not at hne
    have e : {β | IsMinOn (qrCrit τ Y X) Set.univ β} = ∅ := by
      ext β
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact hne β
    rw [e]
    exact convex_empty

/-- Hansen, §24.3, p. 792 (the facets): on a convex set `S` on which no residual changes sign
(`ψ_τ(Yᵢ − Xᵢ'β)` constant in `β ∈ S`), `Mₙ` is affine:
`Mₙ(β) = Mₙ(β₀) − n⁻¹ Σ ψ_τ(Yᵢ − Xᵢ'β₀) Xᵢ'(β − β₀)`. -/
theorem qrCrit_affine_of_sign (τ : ℝ) (Y : Fin n → ℝ) (X : Fin n → Fin k → ℝ)
    {β₀ β : Fin k → ℝ}
    (hs : ∀ i, psiTau τ (Y i - X i ⬝ᵥ β) = psiTau τ (Y i - X i ⬝ᵥ β₀)) :
    qrCrit τ Y X β = qrCrit τ Y X β₀ -
      (n : ℝ)⁻¹ * ∑ i, psiTau τ (Y i - X i ⬝ᵥ β₀) * (X i ⬝ᵥ (β - β₀)) := by
  unfold qrCrit
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [checkFn_eq_mul_psi, checkFn_eq_mul_psi, hs i, dotProduct_sub]
  ring

/-- Hansen, §24.3, p. 792 ("the minimum may be a set"): with `n = 2` observations `Y = (0, 1)`
and the intercept only, every `θ ∈ [0, 1]` minimises the LAD criterion; in particular `0` and `1`
are two distinct minimisers. -/
theorem lad_nonunique :
    (∀ θ : Fin 1 → ℝ, θ 0 ∈ Set.Icc (0 : ℝ) 1 →
      IsMinOn (ladCrit ![0, 1] (fun _ _ => (1 : ℝ))) Set.univ θ) ∧
    IsMinOn (ladCrit ![0, 1] (fun _ _ => (1 : ℝ))) Set.univ (fun _ : Fin 1 => (0 : ℝ)) ∧
    IsMinOn (ladCrit ![0, 1] (fun _ _ => (1 : ℝ))) Set.univ (fun _ : Fin 1 => (1 : ℝ)) := by
  have key : ∀ θ : Fin 1 → ℝ, ladCrit ![0, 1] (fun _ _ => 1) θ = (|θ 0| + |1 - θ 0|) / 2 := by
    intro θ
    simp [ladCrit, Fin.sum_univ_two, dotProduct]
    ring
  have hmin : ∀ θ : Fin 1 → ℝ, θ 0 ∈ Set.Icc (0 : ℝ) 1 →
      IsMinOn (ladCrit ![0, 1] (fun _ _ => 1)) Set.univ θ := by
    intro θ hθ γ _
    simp only [Set.mem_ofPred_eq, key]
    rw [abs_of_nonneg hθ.1, abs_of_nonneg (by linarith [hθ.2])]
    have := abs_sub_abs_le_abs_sub (1 : ℝ) (γ 0)
    have h1 : (1 : ℝ) ≤ |γ 0| + |1 - γ 0| := by
      calc (1 : ℝ) = |γ 0 + (1 - γ 0)| := by norm_num
        _ ≤ |γ 0| + |1 - γ 0| := abs_add_le _ _
    linarith
  exact ⟨hmin, hmin _ (by simp), hmin _ (by simp)⟩

/-- Hansen, §24.3, p. 792 (linear programming): for any split `r = u⁺ − u⁻` with `u⁺, u⁻ ≥ 0`,
`τu⁺ + (1 − τ)u⁻ ≥ ρ_τ(r)`, so `Mₙ(β; τ)` is bounded by the value of every
feasible point of the linear programme `min n⁻¹ Σ (τuᵢ⁺ + (1 − τ)uᵢ⁻)` subject to
`Yᵢ − Xᵢ'β = uᵢ⁺ − uᵢ⁻`, `u± ≥ 0`. -/
theorem qr_lp_le (τ : ℝ) (Y : Fin n → ℝ) (X : Fin n → Fin k → ℝ)
    (β : Fin k → ℝ) (up um : Fin n → ℝ) (hup : ∀ i, 0 ≤ up i) (hum : ∀ i, 0 ≤ um i)
    (hfeas : ∀ i, Y i - X i ⬝ᵥ β = up i - um i) :
    qrCrit τ Y X β ≤ (n : ℝ)⁻¹ * ∑ i, (τ * up i + (1 - τ) * um i) := by
  unfold qrCrit
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (inv_nonneg.2 (Nat.cast_nonneg n))
  rw [hfeas i, example_quantile_max]
  have := hup i
  have := hum i
  refine max_le ?_ ?_ <;> nlinarith

/-- Hansen, §24.3, p. 792 (linear programming): the bound `qr_lp_le` is attained at
`uᵢ⁺ = max(rᵢ, 0)`, `uᵢ⁻ = max(−rᵢ, 0)`, so `Mₙ(β; τ)` is the value of the linear programme and
minimising `Mₙ` is a linear programme in `(β, u⁺, u⁻)`. -/
theorem qr_lp_attained (τ : ℝ) (Y : Fin n → ℝ) (X : Fin n → Fin k → ℝ) (β : Fin k → ℝ) :
    (∀ i, Y i - X i ⬝ᵥ β = max (Y i - X i ⬝ᵥ β) 0 - max (-(Y i - X i ⬝ᵥ β)) 0) ∧
    qrCrit τ Y X β = (n : ℝ)⁻¹ * ∑ i, (τ * max (Y i - X i ⬝ᵥ β) 0 +
      (1 - τ) * max (-(Y i - X i ⬝ᵥ β)) 0) := by
  refine ⟨fun i => ?_, ?_⟩
  · rcases le_total 0 (Y i - X i ⬝ᵥ β) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · unfold qrCrit
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [eq_24_10]
    split_ifs with h
    · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
    · rw [max_eq_left (not_lt.1 h), max_eq_right (by linarith [not_lt.1 h])]; ring

/-- Hansen, (24.17), p. 797, holds exactly when no residual is zero: if `β̂` minimises
`Mₙ(·; τ)` and `êᵢ = Yᵢ − Xᵢ'β̂ ≠ 0` for all `i`, then `n⁻¹ Σ Xᵢ ψ_τ(êᵢ) = 0`. -/
theorem eq_24_17 (τ : ℝ) (Y : Fin n → ℝ) (X : Fin n → Fin k → ℝ) {βh : Fin k → ℝ}
    (hmin : IsMinOn (qrCrit τ Y X) Set.univ βh) (hne : ∀ i, Y i - X i ⬝ᵥ βh ≠ 0) :
    (n : ℝ)⁻¹ • ∑ i, psiTau τ (Y i - X i ⬝ᵥ βh) • X i = 0 := by
  funext j
  set v : Fin k → ℝ := Pi.single j 1 with hv
  -- the derivative of `t ↦ Mₙ(β̂ + t v)` at `0`
  have hd : HasDerivAt (fun t : ℝ => qrCrit τ Y X (βh + t • v))
      ((n : ℝ)⁻¹ * ∑ i, psiTau τ (Y i - X i ⬝ᵥ βh) * (-(X i ⬝ᵥ v))) 0 := by
    unfold qrCrit
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => ?_)
    have hlin : HasDerivAt (fun t : ℝ => Y i - X i ⬝ᵥ (βh + t • v)) (-(X i ⬝ᵥ v)) 0 := by
      have e : (fun t : ℝ => Y i - X i ⬝ᵥ (βh + t • v)) =
          fun t => (Y i - X i ⬝ᵥ βh) + t * (-(X i ⬝ᵥ v)) := by
        funext t
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-(X i ⬝ᵥ v))).const_add (Y i - X i ⬝ᵥ βh)
    have h0 : Y i - X i ⬝ᵥ (βh + (0 : ℝ) • v) = Y i - X i ⬝ᵥ βh := by simp
    have hc := hasDerivAt_checkFn τ (hne i)
    rw [← h0] at hc
    have hcomp := hc.comp 0 hlin
    rwa [h0] at hcomp
  have hloc : IsLocalMin (fun t : ℝ => qrCrit τ Y X (βh + t • v)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simpa using hmin (Set.mem_univ (βh + t • v))
  have hz := hloc.hasDerivAt_eq_zero hd
  have hsum : ∑ i, psiTau τ (Y i - X i ⬝ᵥ βh) * (X i ⬝ᵥ v) = 0 := by
    rcases eq_or_ne (n : ℝ)⁻¹ 0 with h | h
    · have hn : n = 0 := by simpa using h
      subst hn
      simp
    · have := (mul_eq_zero.1 hz).resolve_left h
      simp only [mul_neg, sum_neg_distrib, neg_eq_zero] at this
      exact this
  have hdot : ∀ i, X i ⬝ᵥ v = X i j := fun i => by
    rw [hv, dotProduct_single, mul_one]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply]
  simp only [hdot] at hsum
  rw [hsum, mul_zero]

end Hansen.QuantileRegression
