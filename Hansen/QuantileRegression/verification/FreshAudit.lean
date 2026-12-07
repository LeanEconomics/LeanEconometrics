import HANMEstimators.Examples
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import EMFSamplingDistributions.Quantile
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.Prod
import HANNonparametricRegression.FiniteSample
import HANNonparametricRegression.KernelTable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import HANMEstimators.Consistency
import EMFExtremumEstimators.ConcaveConsistency
import EMFAsymptotics.LLN
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Normed.Module.FiniteDimension
import EMFAsymptotics.CLT
import EMFAsymptotics.StochasticOrder
import EMFAsymptotics.Slutsky
import EMFAsymptotics.Modes
import EMFExtremumEstimators.ConvexityLemma
import Mathlib.Probability.Moments.Variance
import EMFExtremumEstimators.MeasurableArgmax
import Mathlib.Probability.ProductMeasure
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The median and quantiles as minimisers (Hansen, Theorems 24.1–24.2, pp. 790–795, 807–808)

For a probability law `μ` on `ℝ` (the law of `Y`) with distribution function `F = cdf μ` and
`F(θ−) = μ(−∞, θ)`:

* `E ψ_τ(Y − θ) = τ − F(θ−)` (`pop_integral_psi`) and `E sgn(Y − θ) = P(Y > θ) − P(Y < θ)`
  (`pop_integral_sgn`), `= 1 − 2F(θ)` without atoms (`pop_integral_sgn_noatom`);
* the two subgradient bounds (`pop_bound_left`, `pop_bound_right`) give the exact
  characterisation of the minimisers of `θ ↦ E ρ_τ(Y − θ)` (`E|Y| < ∞`): `q` is a minimiser iff
  `F(q−) ≤ τ ≤ F(q)` (`pop_isMinOn_iff`). The generalised inverse `q_τ = inf {x : F(x) ≥ τ}`
  (F3's `quantile`) is always one (`quantile_isMinOn`);
* **Theorem 24.2** (24.11)–(24.12) (`theorem_24_2_eq_24_11`, `theorem_24_2_eq_24_12`) and
  **Theorem 24.1** (24.2)–(24.3) (`theorem_24_1_eq_24_2`, `theorem_24_1_eq_24_3`), for a random
  variable `Y` on a probability space, with "continuously distributed" read as "no atoms";
* the derivative: `d/dθ E ρ_τ(Y − θ) = F(θ) − τ = −E ψ_τ(Y − θ)` at every `θ` without an atom
  (`pop_hasDerivAt`), and `d/dθ E|Y − θ| = 2F(θ) − 1 = −E sgn(Y − θ)`
  (`pop_hasDerivAt_abs`).

**Corrections.** (i) The proofs on p. 808 state `d/dθ E|Y − θ| = E sgn(Y − θ)` and
`d/dθ E ρ_τ(Y − θ) = E ψ_τ(Y − θ)`: the sign is wrong (`pop_deriv_printed_false`,
`pop_deriv_abs_printed_false`). (ii) "`m` (`q_τ`) is the unique minimiser" does not follow from
continuity of `Y`: every point of a flat stretch of `F` at level `τ` minimises
(`theorem_24_1_unique_printed_false`, a law without atoms whose minimisers of `E|Y − θ|` include
`1` and `2`). Uniqueness holds when `F < τ` to the left of `q` and `F > τ` to its right
(`theorem_24_2_unique`, `theorem_24_1_unique`).
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology
open Hansen.MEstimators (checkFn example_lad)
open Econometrics.SamplingDistributions (quantile quantile_le_cdf lt_quantile_iff cdf_quantile_eq
  quantile_cdf_continuous quantile_measureReal_Iio)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- `ψ_τ(y − θ) = τ − 1{y < θ}`. -/
theorem psiTau_sub_eq (τ θ y : ℝ) :
    psiTau τ (y - θ) = τ - (Set.Iio θ).indicator (fun _ => (1 : ℝ)) y := by
  simp only [psiTau, Set.indicator, Set.mem_Iio, sub_neg]

/-- `ψ_τ(Y − θ)` is integrable (it is bounded and measurable). -/
theorem pop_integrable_psi (τ θ : ℝ) : Integrable (fun y => psiTau τ (y - θ)) μ := by
  simp only [psiTau_sub_eq]
  exact (integrable_const τ).sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)

/-- Hansen, proof of Theorem 24.2 (p. 808): `E ψ_τ(Y − θ) = τ − P(Y < θ)`. -/
theorem pop_integral_psi (τ θ : ℝ) : ∫ y, psiTau τ (y - θ) ∂μ = τ - μ.real (Set.Iio θ) := by
  simp only [psiTau_sub_eq]
  rw [integral_sub (integrable_const τ)
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iio), integral_const,
    integral_indicator_const _ measurableSet_Iio]
  simp

/-- The other end of the subdifferential: `E[τ − 1{Y ≤ θ}] = τ − P(Y ≤ θ)`. -/
theorem pop_integral_psi' (τ θ : ℝ) :
    ∫ y, (τ - if y - θ ≤ 0 then 1 else 0) ∂μ = τ - μ.real (Set.Iic θ) := by
  have e : ∀ y, (τ - if y - θ ≤ 0 then (1 : ℝ) else 0) =
      τ - (Set.Iic θ).indicator (fun _ => (1 : ℝ)) y := by
    intro y
    simp only [Set.indicator, Set.mem_Iic, sub_nonpos]
  simp only [e]
  rw [integral_sub (integrable_const τ)
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iic), integral_const,
    integral_indicator_const _ measurableSet_Iic]
  simp

/-- Hansen, proof of Theorem 24.1 (p. 807): `E sgn(Y − θ) = P(Y > θ) − P(Y < θ)`. -/
theorem pop_integral_sgn (θ : ℝ) :
    ∫ y, sgnH (y - θ) ∂μ = μ.real (Set.Ioi θ) - μ.real (Set.Iio θ) := by
  have e : ∀ y, sgnH (y - θ) = (Set.Ioi θ).indicator (fun _ => (1 : ℝ)) y -
      (Set.Iio θ).indicator (fun _ => (1 : ℝ)) y := by
    intro y
    simp only [sgnH_eq, Set.indicator, Set.mem_Ioi, Set.mem_Iio, sub_pos, sub_neg]
  simp only [e]
  rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iio),
    integral_indicator_const _ measurableSet_Ioi, integral_indicator_const _ measurableSet_Iio]
  simp

/-- Hansen, p. 808: without an atom at `θ`, `E sgn(Y − θ) = 1 − 2P(Y < θ)`, a nonincreasing
function of `θ`. -/
theorem pop_integral_sgn_noatom {θ : ℝ} (hθ : μ {θ} = 0) :
    ∫ y, sgnH (y - θ) ∂μ = 1 - 2 * μ.real (Set.Iio θ) := by
  rw [pop_integral_sgn]
  have h := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iic (a := θ))
  rw [Set.compl_Iic, probReal_univ] at h
  have h2 : μ.real (Set.Iic θ) = μ.real (Set.Iio θ) := by
    rw [measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' hθ)]
  linarith

/-- `ρ_τ(Y − θ)` is integrable when `E|Y| < ∞`. -/
theorem pop_integrable_check (hμ : Integrable id μ) (τ θ : ℝ) :
    Integrable (fun y => checkFn τ (y - θ)) μ := by
  refine Integrable.mono' ((hμ.sub (integrable_const θ)).norm.const_mul (|τ| + 1))
    ((continuous_checkFn τ).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  simpa [Real.norm_eq_abs] using abs_checkFn_le τ (y - θ)

/-- Hansen, proof of Theorem 24.2 (p. 808), first subgradient bound:
`E ρ_τ(Y − θ) ≥ E ρ_τ(Y − q) + (q − θ)(τ − P(Y < q))`. -/
theorem pop_bound_left (hμ : Integrable id μ) (τ θ q : ℝ) :
    ∫ y, checkFn τ (y - q) ∂μ + (q - θ) * (τ - μ.real (Set.Iio q)) ≤
      ∫ y, checkFn τ (y - θ) ∂μ := by
  have hle : ∀ y, checkFn τ (y - q) + psiTau τ (y - q) * (q - θ) ≤ checkFn τ (y - θ) := by
    intro y
    have := checkFn_subgrad τ (y - q) (y - θ)
    rwa [show y - θ - (y - q) = q - θ by ring] at this
  have hi : ∫ y, (checkFn τ (y - q) + psiTau τ (y - q) * (q - θ)) ∂μ ≤
      ∫ y, checkFn τ (y - θ) ∂μ := integral_mono ((pop_integrable_check hμ τ q).add
    ((pop_integrable_psi τ q).mul_const (q - θ))) (pop_integrable_check hμ τ θ) hle
  rw [integral_add (pop_integrable_check hμ τ q) ((pop_integrable_psi τ q).mul_const (q - θ)),
    integral_mul_const, pop_integral_psi] at hi
  linarith

/-- Hansen, proof of Theorem 24.2 (p. 808), second subgradient bound:
`E ρ_τ(Y − θ) ≥ E ρ_τ(Y − q) + (q − θ)(τ − P(Y ≤ q))`. -/
theorem pop_bound_right (hμ : Integrable id μ) (τ θ q : ℝ) :
    ∫ y, checkFn τ (y - q) ∂μ + (q - θ) * (τ - μ.real (Set.Iic q)) ≤
      ∫ y, checkFn τ (y - θ) ∂μ := by
  have hint : Integrable (fun y => (τ - if y - q ≤ 0 then (1 : ℝ) else 0)) μ := by
    have e : ∀ y, (τ - if y - q ≤ 0 then (1 : ℝ) else 0) =
        τ - (Set.Iic q).indicator (fun _ => (1 : ℝ)) y := by
      intro y
      simp only [Set.indicator, Set.mem_Iic, sub_nonpos]
    simp only [e]
    exact (integrable_const τ).sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
  have hle : ∀ y, checkFn τ (y - q) + (τ - if y - q ≤ 0 then 1 else 0) * (q - θ) ≤
      checkFn τ (y - θ) := by
    intro y
    have := checkFn_subgrad' τ (y - q) (y - θ)
    rwa [show y - θ - (y - q) = q - θ by ring] at this
  have hi : ∫ y, (checkFn τ (y - q) + (τ - if y - q ≤ 0 then 1 else 0) * (q - θ)) ∂μ ≤
      ∫ y, checkFn τ (y - θ) ∂μ := integral_mono ((pop_integrable_check hμ τ q).add
    (hint.mul_const (q - θ))) (pop_integrable_check hμ τ θ) hle
  rw [integral_add (pop_integrable_check hμ τ q) (hint.mul_const (q - θ)), integral_mul_const,
    pop_integral_psi'] at hi
  linarith

/-- Sufficiency: if `F(q−) ≤ τ ≤ F(q)` then `q` minimises `θ ↦ E ρ_τ(Y − θ)` (`E|Y| < ∞`). -/
theorem pop_isMinOn_of_le (hμ : Integrable id μ) {τ q : ℝ} (h1 : μ.real (Set.Iio q) ≤ τ)
    (h2 : τ ≤ μ.real (Set.Iic q)) :
    IsMinOn (fun θ => ∫ y, checkFn τ (y - θ) ∂μ) Set.univ q := by
  intro θ _
  simp only [Set.mem_ofPred_eq]
  rcases le_total θ q with h | h
  · have := pop_bound_left hμ τ θ q
    nlinarith
  · have := pop_bound_right hμ τ θ q
    nlinarith

/-- Measure continuity from below: if `P(Y ≤ q − 1/(n+1)) ≤ c` for every `n` then
`P(Y < q) ≤ c`. -/
theorem pop_Iio_le_of_forall (q c : ℝ)
    (h : ∀ n : ℕ, μ.real (Set.Iic (q - 1 / ((n : ℝ) + 1))) ≤ c) : μ.real (Set.Iio q) ≤ c := by
  set s : ℕ → Set ℝ := fun n => Set.Iic (q - 1 / ((n : ℝ) + 1)) with hs
  have hmono : Monotone s := by
    intro m n hmn
    refine Set.Iic_subset_Iic.2 ?_
    have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hU : (⋃ n, s n) = Set.Iio q := by
    ext x
    simp only [Set.mem_iUnion, hs, Set.mem_Iic, Set.mem_Iio]
    constructor
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact ⟨n, by linarith⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at ht
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
  exact le_of_tendsto' ht' fun n => h n

/-- Measure continuity from above: if `c ≤ P(Y < q + 1/(n+1))` for every `n` then
`c ≤ P(Y ≤ q)`. -/
theorem pop_le_Iic_of_forall (q c : ℝ)
    (h : ∀ n : ℕ, c ≤ μ.real (Set.Iio (q + 1 / ((n : ℝ) + 1)))) : c ≤ μ.real (Set.Iic q) := by
  set s : ℕ → Set ℝ := fun n => Set.Iio (q + 1 / ((n : ℝ) + 1)) with hs
  have hmono : Antitone s := by
    intro m n hmn
    refine Set.Iio_subset_Iio ?_
    have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hI : (⋂ n, s n) = Set.Iic q := by
    ext x
    simp only [Set.mem_iInter, hs, Set.mem_Iic, Set.mem_Iio]
    constructor
    · intro hx
      by_contra hc
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hc))
      have := hx n
      linarith
    · intro hx n
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun n => measurableSet_Iio.nullMeasurableSet)
    hmono ⟨0, measure_ne_top μ _⟩
  rw [hI] at ht
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
  exact ge_of_tendsto' ht' fun n => h n

/-- Necessity: every minimiser `q` of `θ ↦ E ρ_τ(Y − θ)` satisfies `F(q−) ≤ τ ≤ F(q)`. -/
theorem pop_le_of_isMinOn (hμ : Integrable id μ) {τ q : ℝ}
    (hq : IsMinOn (fun θ => ∫ y, checkFn τ (y - θ) ∂μ) Set.univ q) :
    μ.real (Set.Iio q) ≤ τ ∧ τ ≤ μ.real (Set.Iic q) := by
  -- `0 ≤ E ρ(Y − θ) − E ρ(Y − q) ≤ (q − θ)(τ − P(Y < θ))`
  have key : ∀ θ, 0 ≤ (q - θ) * (τ - μ.real (Set.Iio θ)) := by
    intro θ
    have h1 := pop_bound_left hμ τ q θ
    have h2 : ∫ y, checkFn τ (y - q) ∂μ ≤ ∫ y, checkFn τ (y - θ) ∂μ := hq (Set.mem_univ θ)
    nlinarith
  constructor
  · refine pop_Iio_le_of_forall q τ fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h := key (q - 1 / ((n : ℝ) + 1) / 2)
    have hlt : μ.real (Set.Iic (q - 1 / ((n : ℝ) + 1))) ≤
        μ.real (Set.Iio (q - 1 / ((n : ℝ) + 1) / 2)) :=
      measureReal_mono (Set.Iic_subset_Iio.2 (by linarith))
    nlinarith
  · refine pop_le_Iic_of_forall q τ fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h := key (q + 1 / ((n : ℝ) + 1))
    nlinarith

/-- **The minimisers of the expected check loss**: for `E|Y| < ∞`, `q` minimises
`θ ↦ E ρ_τ(Y − θ)` iff `F(q−) ≤ τ ≤ F(q)` (the `τ`-quantiles of `Y`). -/
theorem pop_isMinOn_iff (hμ : Integrable id μ) (τ q : ℝ) :
    IsMinOn (fun θ => ∫ y, checkFn τ (y - θ) ∂μ) Set.univ q ↔
      μ.real (Set.Iio q) ≤ τ ∧ τ ≤ μ.real (Set.Iic q) :=
  ⟨pop_le_of_isMinOn hμ, fun h => pop_isMinOn_of_le hμ h.1 h.2⟩

/-- The generalised inverse `q_τ = inf {x : F(x) ≥ τ}` satisfies `F(q_τ−) ≤ τ ≤ F(q_τ)` for every
law and `0 < τ < 1`. -/
theorem quantile_bracket {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    μ.real (Set.Iio (quantile (cdf μ) τ)) ≤ τ ∧ τ ≤ μ.real (Set.Iic (quantile (cdf μ) τ)) := by
  have h0 := tendsto_cdf_atBot μ
  have h1 := tendsto_cdf_atTop μ
  set q := quantile (cdf μ) τ
  refine ⟨?_, ?_⟩
  · refine pop_Iio_le_of_forall q τ fun n => ?_
    have hlt : q - 1 / ((n : ℝ) + 1) < q := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [← cdf_eq_real]
    exact ((lt_quantile_iff h0 h1 hτ0 hτ1 _).1 hlt).le
  · rw [← cdf_eq_real]
    exact quantile_le_cdf h0 h1 hτ0 hτ1

/-- The generalised-inverse quantile minimises the expected check loss, for every law with
`E|Y| < ∞` and `0 < τ < 1` (no continuity needed). -/
theorem quantile_isMinOn (hμ : Integrable id μ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    IsMinOn (fun θ => ∫ y, checkFn τ (y - θ) ∂μ) Set.univ (quantile (cdf μ) τ) :=
  pop_isMinOn_of_le hμ (quantile_bracket hτ0 hτ1).1 (quantile_bracket hτ0 hτ1).2

/-- Without atoms, `F(q_τ−) = F(q_τ) = τ`. -/
theorem quantile_Iio_eq (hatom : ∀ x, μ {x} = 0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    μ.real (Set.Iio (quantile (cdf μ) τ)) = τ := by
  rw [quantile_measureReal_Iio μ hatom]
  exact cdf_quantile_eq (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ)
    (quantile_cdf_continuous μ hatom) hτ0 hτ1

/-- (24.11) for a law: without atoms `E ψ_τ(Y − q_τ) = 0`. -/
theorem pop_eq_24_11 (hatom : ∀ x, μ {x} = 0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∫ y, psiTau τ (y - quantile (cdf μ) τ) ∂μ = 0 := by
  rw [pop_integral_psi, quantile_Iio_eq hatom hτ0 hτ1, sub_self]

/-- **Uniqueness, corrected** (Hansen, Theorem 24.2, "unique minimizer"): if `F < τ` to the left
of `q` and `F > τ` to the right (e.g. `F` continuous and strictly increasing at `q`), then `q` is
the only minimiser of `θ ↦ E ρ_τ(Y − θ)`. -/
theorem theorem_24_2_unique (hμ : Integrable id μ) {τ q : ℝ}
    (hlt : ∀ x < q, cdf μ x < τ) (hgt : ∀ x, q < x → τ < cdf μ x) {θ : ℝ}
    (hθ : IsMinOn (fun θ => ∫ y, checkFn τ (y - θ) ∂μ) Set.univ θ) : θ = q := by
  obtain ⟨h1, h2⟩ := pop_le_of_isMinOn hμ hθ
  rcases lt_trichotomy θ q with h | h | h
  · have := hlt θ h
    rw [cdf_eq_real] at this
    linarith
  · exact h
  · have hm : q < (q + θ) / 2 := by linarith
    have := hgt _ hm
    rw [cdf_eq_real] at this
    have hle : μ.real (Set.Iic ((q + θ) / 2)) ≤ μ.real (Set.Iio θ) :=
      measureReal_mono (Set.Iic_subset_Iio.2 (by linarith))
    linarith

/-! ### The derivative of the expected check loss -/

/-- Without an atom at `θ`, the distribution function is continuous at `θ`. -/
theorem cdf_continuousAt_of_noatom {θ : ℝ} (hθ : μ {θ} = 0) : ContinuousAt (cdf μ) θ := by
  rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have h := (cdf μ).measure_singleton θ
  rw [measure_cdf, hθ, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) h

/-- **The derivative of the expected check loss** (Hansen, proof of Theorem 24.2, p. 808,
corrected sign): if `E|Y| < ∞` and `P(Y = θ) = 0`, then
`d/dθ E ρ_τ(Y − θ) = F(θ) − τ`. -/
theorem pop_hasDerivAt (hμ : Integrable id μ) (τ : ℝ) {θ : ℝ} (hθ : μ {θ} = 0) :
    HasDerivAt (fun t => ∫ y, checkFn τ (y - t) ∂μ) (cdf μ θ - τ) θ := by
  set G : ℝ → ℝ := fun t => ∫ y, checkFn τ (y - t) ∂μ with hG
  have hIio : μ.real (Set.Iio θ) = cdf μ θ := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' hθ)]
  have hc := cdf_continuousAt_of_noatom hθ
  -- two-sided bounds on the slope
  have hlow : ∀ s, (s - θ) * (cdf μ θ - τ) ≤ G s - G θ := by
    intro s
    have := pop_bound_left hμ τ s θ
    rw [hIio] at this
    simp only [hG]
    nlinarith
  have hup : ∀ s, G s - G θ ≤ (s - θ) * (μ.real (Set.Iio s) - τ) := by
    intro s
    have := pop_bound_left hμ τ θ s
    simp only [hG]
    nlinarith
  rw [hasDerivAt_iff_tendsto_slope]
  set L : ℝ → ℝ := fun s => min (cdf μ θ) (cdf μ (2 * s - θ)) - τ with hL
  set U : ℝ → ℝ := fun s => max (cdf μ θ) (cdf μ s) - τ with hU
  have hLt : Tendsto L (𝓝[≠] θ) (𝓝 (cdf μ θ - τ)) := by
    have hlin : Tendsto (fun s : ℝ => 2 * s - θ) (𝓝 θ) (𝓝 θ) := by
      have : Tendsto (fun s : ℝ => 2 * s - θ) (𝓝 θ) (𝓝 (2 * θ - θ)) :=
        ((continuous_const.mul continuous_id).sub continuous_const).tendsto θ
      rwa [show 2 * θ - θ = θ by ring] at this
    have h2 := (hc.tendsto.comp hlin).mono_left (nhdsWithin_le_nhds (s := {θ}ᶜ))
    have := (tendsto_const_nhds (x := cdf μ θ)).min h2
    rw [min_self] at this
    exact this.sub_const τ
  have hUt : Tendsto U (𝓝[≠] θ) (𝓝 (cdf μ θ - τ)) := by
    have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {θ}ᶜ))
    have := (tendsto_const_nhds (x := cdf μ θ)).max h2
    rw [max_self] at this
    exact this.sub_const τ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLt hUt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ θ := hs
    rw [slope_def_field]
    rcases hs'.lt_or_gt with h | h
    · -- `s < θ`: slope ≥ F(2s − θ) − τ ≥ L s
      have hneg : s - θ < 0 := by linarith
      have hb := hup s
      have hF : cdf μ (2 * s - θ) ≤ μ.real (Set.Iio s) := by
        rw [cdf_eq_real]
        exact measureReal_mono (Set.Iic_subset_Iio.2 (by linarith))
      rw [le_div_iff_of_neg hneg]
      have : L s ≤ cdf μ (2 * s - θ) - τ := by
        simp only [hL]
        linarith [min_le_right (cdf μ θ) (cdf μ (2 * s - θ))]
      nlinarith
    · have hpos : 0 < s - θ := by linarith
      rw [le_div_iff₀ hpos]
      have : L s ≤ cdf μ θ - τ := by
        simp only [hL]
        linarith [min_le_left (cdf μ θ) (cdf μ (2 * s - θ))]
      nlinarith [hlow s]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ θ := hs
    rw [slope_def_field]
    rcases hs'.lt_or_gt with h | h
    · have hneg : s - θ < 0 := by linarith
      rw [div_le_iff_of_neg hneg]
      have : cdf μ θ - τ ≤ U s := by
        simp only [hU]
        linarith [le_max_left (cdf μ θ) (cdf μ s)]
      nlinarith [hlow s]
    · have hpos : 0 < s - θ := by linarith
      rw [div_le_iff₀ hpos]
      have hF : μ.real (Set.Iio s) ≤ cdf μ s := by
        rw [cdf_eq_real]
        exact measureReal_mono Set.Iio_subset_Iic_self
      have : cdf μ s - τ ≤ U s := by
        simp only [hU]
        linarith [le_max_right (cdf μ θ) (cdf μ s)]
      nlinarith [hup s]

/-- The derivative equals `−E ψ_τ(Y − θ)` (the correctly signed form of p. 808). -/
theorem pop_hasDerivAt_neg_psi (hμ : Integrable id μ) (τ : ℝ) {θ : ℝ} (hθ : μ {θ} = 0) :
    HasDerivAt (fun t => ∫ y, checkFn τ (y - t) ∂μ) (-∫ y, psiTau τ (y - θ) ∂μ) θ := by
  have h := pop_hasDerivAt hμ τ hθ
  have hIio : μ.real (Set.Iio θ) = cdf μ θ := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' hθ)]
  rwa [pop_integral_psi, hIio, neg_sub]

/-- **Printed error** (Hansen, proof of Theorem 24.2, p. 808): the displayed
`d/dθ E ρ_τ(Y − θ) = E ψ_τ(Y − θ)` is false wherever `F(θ) ≠ τ` (the true derivative is
`−E ψ_τ(Y − θ) = F(θ) − τ`, `pop_hasDerivAt`). -/
theorem pop_deriv_printed_false (hμ : Integrable id μ) (τ : ℝ) {θ : ℝ} (hθ : μ {θ} = 0)
    (hne : cdf μ θ ≠ τ) :
    ¬ HasDerivAt (fun t => ∫ y, checkFn τ (y - t) ∂μ) (∫ y, psiTau τ (y - θ) ∂μ) θ := by
  intro h
  have h' := (pop_hasDerivAt_neg_psi hμ τ hθ).unique h
  have h'' := pop_hasDerivAt hμ τ hθ
  rw [pop_integral_psi] at h'
  have hIio : μ.real (Set.Iio θ) = cdf μ θ := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' hθ)]
  rw [hIio] at h'
  exact hne (by linarith)

omit [IsProbabilityMeasure μ] in
/-- `E|Y − θ| = 2 E ρ_{1/2}(Y − θ)`. -/
theorem pop_abs_eq (θ : ℝ) :
    ∫ y, |y - θ| ∂μ = 2 * ∫ y, checkFn (1 / 2) (y - θ) ∂μ := by
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => example_lad (y - θ))

/-- Hansen, proof of Theorem 24.1 (p. 808), corrected sign: without an atom at `θ`,
`d/dθ E|Y − θ| = 2F(θ) − 1 = −E sgn(Y − θ)`. -/
theorem pop_hasDerivAt_abs (hμ : Integrable id μ) {θ : ℝ} (hθ : μ {θ} = 0) :
    HasDerivAt (fun t => ∫ y, |y - t| ∂μ) (2 * cdf μ θ - 1) θ ∧
      2 * cdf μ θ - 1 = -∫ y, sgnH (y - θ) ∂μ := by
  have e : (fun t => ∫ y, |y - t| ∂μ) = fun t => 2 * ∫ y, checkFn (1 / 2) (y - t) ∂μ :=
    funext pop_abs_eq
  refine ⟨?_, ?_⟩
  · rw [e]
    have := (pop_hasDerivAt hμ (1 / 2) hθ).const_mul 2
    convert this using 1
    ring
  · rw [pop_integral_sgn_noatom hθ]
    have hIio : μ.real (Set.Iio θ) = cdf μ θ := by
      rw [cdf_eq_real, measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' hθ)]
    rw [hIio]
    ring

/-- **Printed error** (Hansen, proof of Theorem 24.1, p. 808): the displayed
`d/dθ E|Y − θ| = E sgn(Y − θ)` is false wherever `F(θ) ≠ 1/2`. -/
theorem pop_deriv_abs_printed_false (hμ : Integrable id μ) {θ : ℝ} (hθ : μ {θ} = 0)
    (hne : cdf μ θ ≠ 1 / 2) :
    ¬ HasDerivAt (fun t => ∫ y, |y - t| ∂μ) (∫ y, sgnH (y - θ) ∂μ) θ := by
  intro h
  obtain ⟨hd, he⟩ := pop_hasDerivAt_abs hμ hθ
  have := hd.unique h
  exact hne (by linarith)

/-! ### Theorems 24.1 and 24.2 for a random variable -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}

/-- **Theorem 24.2**, (24.11) (Hansen, p. 795): if `Y` is continuously distributed (no atoms),
the quantile `q_τ` (`0 < τ < 1`) satisfies `E ψ_τ(Y − q_τ) = 0`. -/
theorem theorem_24_2_eq_24_11 (hY : Measurable Y) (hatom : ∀ x, P {ω | Y ω = x} = 0) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∫ ω, psiTau τ (Y ω - quantile (cdf (P.map Y)) τ) ∂P = 0 := by
  have hatom' : ∀ x, P.map Y {x} = 0 := fun x => by
    rw [Measure.map_apply hY (measurableSet_singleton x)]
    exact hatom x
  have hm : Measurable fun y => psiTau τ (y - quantile (cdf (P.map Y)) τ) := by
    simp only [psiTau_sub_eq]
    exact measurable_const.sub (measurable_const.indicator measurableSet_Iio)
  rw [← integral_map hY.aemeasurable hm.aestronglyMeasurable]
  exact pop_eq_24_11 hatom' hτ0 hτ1

/-- **Theorem 24.2**, (24.12) (Hansen, p. 795): if in addition `E|Y| < ∞`, `q_τ` minimises
`θ ↦ E ρ_τ(Y − θ)`. (No continuity is needed for this part: `quantile_isMinOn`.) -/
theorem theorem_24_2_eq_24_12 (hY : Measurable Y) (hint : Integrable Y P) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    IsMinOn (fun θ => ∫ ω, checkFn τ (Y ω - θ) ∂P) Set.univ (quantile (cdf (P.map Y)) τ) := by
  have hμ : Integrable id (P.map Y) := (integrable_map_measure
    aestronglyMeasurable_id hY.aemeasurable).2 hint
  have e : ∀ θ, ∫ ω, checkFn τ (Y ω - θ) ∂P = ∫ y, checkFn τ (y - θ) ∂(P.map Y) := fun θ =>
    (integral_map hY.aemeasurable
      ((continuous_checkFn τ).comp (continuous_id.sub continuous_const)).aestronglyMeasurable).symm
  simp only [e]
  exact quantile_isMinOn hμ hτ0 hτ1

/-- **Theorem 24.1**, (24.2) (Hansen, p. 790): if `Y` is continuously distributed (no atoms), the
median `m = q_{1/2}` satisfies `E sgn(Y − m) = 0`. -/
theorem theorem_24_1_eq_24_2 (hY : Measurable Y) (hatom : ∀ x, P {ω | Y ω = x} = 0) :
    ∫ ω, sgnH (Y ω - quantile (cdf (P.map Y)) (1 / 2)) ∂P = 0 := by
  have hatom' : ∀ x, P.map Y {x} = 0 := fun x => by
    rw [Measure.map_apply hY (measurableSet_singleton x)]
    exact hatom x
  have hm : Measurable fun y => sgnH (y - quantile (cdf (P.map Y)) (1 / 2)) := by
    have : Measurable sgnH := by
      have e : sgnH = fun x => (Set.Ioi 0).indicator (fun _ => (1 : ℝ)) x -
          (Set.Iio 0).indicator (fun _ => (1 : ℝ)) x :=
        funext fun x => by simp only [sgnH_eq, Set.indicator, Set.mem_Ioi, Set.mem_Iio]
      rw [e]
      exact (measurable_const.indicator measurableSet_Ioi).sub
        (measurable_const.indicator measurableSet_Iio)
    exact this.comp (measurable_id.sub measurable_const)
  rw [← integral_map hY.aemeasurable hm.aestronglyMeasurable,
    pop_integral_sgn_noatom (hatom' _), quantile_Iio_eq hatom' (by norm_num) (by norm_num)]
  norm_num

/-- **Theorem 24.1**, (24.3) (Hansen, p. 790): if `E|Y| < ∞`, the median minimises
`θ ↦ E|Y − θ|`. -/
theorem theorem_24_1_eq_24_3 (hY : Measurable Y) (hint : Integrable Y P) :
    IsMinOn (fun θ => ∫ ω, |Y ω - θ| ∂P) Set.univ (quantile (cdf (P.map Y)) (1 / 2)) := by
  have h := theorem_24_2_eq_24_12 hY hint (τ := 1 / 2) (by norm_num) (by norm_num)
  intro θ _
  have h1 := h (Set.mem_univ θ)
  simp only [Set.mem_ofPred_eq] at h1 ⊢
  have e : ∀ t, ∫ ω, |Y ω - t| ∂P = 2 * ∫ ω, checkFn (1 / 2) (Y ω - t) ∂P := fun t => by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => example_lad (Y ω - t))
  rw [e, e]
  linarith

/-- **Theorem 24.1, uniqueness, corrected**: if `F < 1/2` to the left of `m` and `F > 1/2` to
the right, `m` is the only minimiser of `θ ↦ E|Y − θ|`. -/
theorem theorem_24_1_unique (hμ : Integrable id μ) {m : ℝ}
    (hlt : ∀ x < m, cdf μ x < 1 / 2) (hgt : ∀ x, m < x → 1 / 2 < cdf μ x) {θ : ℝ}
    (hθ : IsMinOn (fun θ => ∫ y, |y - θ| ∂μ) Set.univ θ) : θ = m := by
  refine theorem_24_2_unique hμ hlt hgt fun t _ => ?_
  have h := hθ (Set.mem_univ t)
  simp only [Set.mem_ofPred_eq, pop_abs_eq] at h ⊢
  linarith

/-! ### The printed uniqueness claim -/

/-- A law without atoms with a flat distribution function at level `1/2`: half the mass uniform
on `[0, 1]`, half uniform on `[2, 3]` (`F = 1/2` on `[1, 2]`). -/
noncomputable def flatLaw : Measure ℝ :=
  (1 / 2 : ENNReal) • volume.restrict (Set.Icc 0 1) +
    (1 / 2 : ENNReal) • volume.restrict (Set.Icc 2 3)

/-- `flatLaw` is a probability measure. -/
theorem flatLaw_isProb : IsProbabilityMeasure flatLaw := by
  constructor
  simp only [flatLaw, Measure.add_apply, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Icc, smul_eq_mul]
  norm_num
  exact ENNReal.inv_two_add_inv_two

/-- `flatLaw` has no atoms. -/
theorem flatLaw_noatom (x : ℝ) : flatLaw {x} = 0 := by
  have h : ∀ s : Set ℝ, volume.restrict s {x} = 0 := fun s => by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  simp [flatLaw, h]

/-- `flatLaw` has a finite mean. -/
theorem flatLaw_integrable : Integrable id flatLaw :=
  ((show Integrable id (volume.restrict (Set.Icc (0 : ℝ) 1)) from
      continuous_id.integrableOn_Icc).smul_measure (by simp)).add_measure
    ((show Integrable id (volume.restrict (Set.Icc (2 : ℝ) 3)) from
      continuous_id.integrableOn_Icc).smul_measure (by simp))

/-- `F(1) = 1/2` and `P(Y < 2) ≤ 1/2` for `flatLaw`. -/
theorem flatLaw_cdf : flatLaw (Set.Iic 1) = 1 / 2 ∧ flatLaw (Set.Iio 2) ≤ 1 / 2 := by
  have e1 : Set.Iic (1 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 1 := Set.inter_eq_right.2 fun x hx => hx.2
  have e2 : Set.Iic (1 : ℝ) ∩ Set.Icc 2 3 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
    intro h
    linarith [h.1, h.2.1]
  have e3 : Set.Iio (2 : ℝ) ∩ Set.Icc 2 3 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
    intro h
    linarith [h.1, h.2.1]
  refine ⟨?_, ?_⟩
  · simp only [flatLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Iic, e1, e2, Real.volume_Icc, measure_empty]
    norm_num
  · simp only [flatLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Iio, e3, measure_empty, mul_zero, add_zero]
    calc (1 / 2 : ENNReal) * volume (Set.Iio (2 : ℝ) ∩ Set.Icc (0 : ℝ) 1)
        ≤ 1 / 2 * volume (Set.Icc (0 : ℝ) 1) := by
          exact mul_le_mul_right (measure_mono Set.inter_subset_right) _
      _ = 1 / 2 := by simp

/-- **Printed error** (Hansen, Theorems 24.1–24.2 and their proofs, pp. 790, 795, 808: "`m` is
the unique minimizer" for continuously distributed `Y`): `flatLaw` has no atoms and a finite
mean, yet both `1` and `2` minimise `θ ↦ E|Y − θ|`. Uniqueness needs `F` strictly increasing at
the median (`theorem_24_1_unique`). -/
theorem theorem_24_1_unique_printed_false :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ x, μ {x} = 0) ∧ Integrable id μ ∧
      IsMinOn (fun θ => ∫ y, |y - θ| ∂μ) Set.univ 1 ∧
      IsMinOn (fun θ => ∫ y, |y - θ| ∂μ) Set.univ 2 := by
  have hP := flatLaw_isProb
  obtain ⟨h1, h2⟩ := flatLaw_cdf
  have hr1 : flatLaw.real (Set.Iic 1) = 1 / 2 := by
    rw [measureReal_def, h1]
    norm_num
  have hr2 : flatLaw.real (Set.Iio 2) ≤ 1 / 2 := by
    rw [measureReal_def]
    have := ENNReal.toReal_mono (by norm_num) h2
    simpa using this
  have hle1 : flatLaw.real (Set.Iio 1) ≤ flatLaw.real (Set.Iic 1) :=
    measureReal_mono Set.Iio_subset_Iic_self
  have hle2 : flatLaw.real (Set.Iic 1) ≤ flatLaw.real (Set.Iic 2) :=
    measureReal_mono (Set.Iic_subset_Iic.2 (by norm_num))
  have habs : ∀ q, IsMinOn (fun θ => ∫ y, checkFn (1 / 2) (y - θ) ∂flatLaw) Set.univ q →
      IsMinOn (fun θ => ∫ y, |y - θ| ∂flatLaw) Set.univ q := by
    intro q hq t _
    have h := hq (Set.mem_univ t)
    simp only [Set.mem_ofPred_eq, pop_abs_eq] at h ⊢
    linarith
  refine ⟨flatLaw, hP, flatLaw_noatom, flatLaw_integrable, habs _ ?_, habs _ ?_⟩
  · exact pop_isMinOn_of_le flatLaw_integrable (by linarith) (by linarith)
  · exact pop_isMinOn_of_le flatLaw_integrable hr2 (by linarith)

end Hansen.QuantileRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Equivariance and quantile shapes (Hansen §24.4, p. 794, and §24.5, pp. 796–797)

* **Equivariance** (p. 794): for a nondecreasing, left-continuous `φ` and `0 < τ < 1`,
  `Q_τ[φ(Y)] = φ(Q_τ[Y])` with the generalised-inverse quantile (`quantile_map_eq`), for every
  law of `Y`. The proof is the Galois connection `τ ≤ P(φ(Y) ≤ z) ↔ φ(q_τ) ≤ z`
  (`quantile_map_galois`).
* **Correction.** Hansen asks only that `φ` be nondecreasing. That is not enough:
  `φ = 1{y ≥ 1/2}` (nondecreasing, right-continuous) and `Y ~ U[0, 1]` give
  `Q_{1/2}[φ(Y)] = 0 ≠ 1 = φ(Q_{1/2}[Y])` (`equivariance_printed_false`).
* Monotonicity in `τ` (p. 793) is F3's `quantile_mono` (`quantile_mono_tau`).
* §24.5 shapes. Location model: `Y = m(x) + e`, `e` independent of `X`, has parallel quantile
  functions `q_τ(x) = m(x) + z_τ` (`quantile_location`, `quantiles_parallel`). Coefficient
  heterogeneity: if `Y | X = x ~ N(x'β, x'Σx)` then `q_τ(x) = x'β + z_τ √(x'Σx)`
  (`quantile_gaussian`, `quantile_random_coef`). These are **not** parabolas, as printed: with
  `β = 0`, `Σ = 1` they are `z_τ|x|` (`random_coef_not_parabolic`), and in general they satisfy
  the hyperbola equation `(q − x'β)² = z_τ² x'Σx` (`random_coef_hyperbola`).
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.SamplingDistributions (quantile quantile_le_cdf lt_quantile_iff quantile_le_iff
  quantile_mono)
open scoped NNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The Galois connection behind equivariance: for nondecreasing, left-continuous, measurable
`φ` and `0 < τ < 1`, `τ ≤ P(φ(Y) ≤ z) ↔ φ(q_τ) ≤ z`. -/
theorem quantile_map_galois {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ : Monotone φ)
    (hlc : ∀ x, ContinuousWithinAt φ (Set.Iio x) x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (z : ℝ) : τ ≤ cdf (μ.map φ) z ↔ φ (quantile (cdf μ) τ) ≤ z := by
  have h0 := tendsto_cdf_atBot μ
  have h1 := tendsto_cdf_atTop μ
  set q := quantile (cdf μ) τ with hq
  rw [cdf_eq_real, map_measureReal_apply hφm measurableSet_Iic]
  constructor
  · intro h
    by_contra hz
    push Not at hz
    have hev : ∀ᶠ y in 𝓝[<] q, φ y ∈ Set.Ioi z := (hlc q).eventually (Ioi_mem_nhds hz)
    obtain ⟨y₀, hy₀, hy₀q⟩ := (hev.and self_mem_nhdsWithin).exists
    have hsub : φ ⁻¹' Set.Iic z ⊆ Set.Iic y₀ := by
      intro y hy
      by_contra hc
      have := hφ (not_le.1 hc).le
      exact absurd (lt_of_lt_of_le hy₀ this) (not_lt.2 hy)
    have hlt : cdf μ y₀ < τ := (lt_quantile_iff h0 h1 hτ0 hτ1 y₀).1 hy₀q
    rw [cdf_eq_real] at hlt
    have := measureReal_mono (μ := μ) hsub
    linarith
  · intro h
    have hsub : Set.Iic q ⊆ φ ⁻¹' Set.Iic z := fun y hy => (hφ hy).trans h
    have hq' := quantile_le_cdf h0 h1 hτ0 hτ1
    rw [cdf_eq_real] at hq'
    exact hq'.trans (measureReal_mono hsub)

/-- **Equivariance** (Hansen, p. 794): for nondecreasing, left-continuous, measurable `φ` and
`0 < τ < 1`, `Q_τ[φ(Y)] = φ(Q_τ[Y])`, for every law of `Y`. -/
theorem quantile_map_eq {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ : Monotone φ)
    (hlc : ∀ x, ContinuousWithinAt φ (Set.Iio x) x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantile (cdf (μ.map φ)) τ = φ (quantile (cdf μ) τ) := by
  have e : {z | τ ≤ cdf (μ.map φ) z} = Set.Ici (φ (quantile (cdf μ) τ)) := by
    ext z
    exact quantile_map_galois hφm hφ hlc hτ0 hτ1 z
  change sInf {z | τ ≤ cdf (μ.map φ) z} = _
  rw [e, csInf_Ici]

/-- Equivariance for continuous nondecreasing `φ` (the case of the log transformation). -/
theorem quantile_map_eq_of_continuous {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ : Monotone φ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantile (cdf (μ.map φ)) τ = φ (quantile (cdf μ) τ) :=
  quantile_map_eq hφc.measurable hφ (fun _ => hφc.continuousWithinAt) hτ0 hτ1

omit [IsProbabilityMeasure μ] in
/-- Hansen, p. 793: the quantile function is monotone in `τ` (F3 `quantile_mono`). -/
theorem quantile_mono_tau {τ τ' : ℝ} (hτ0 : 0 < τ) (hτ' : τ' < 1) (h : τ ≤ τ') :
    quantile (cdf μ) τ ≤ quantile (cdf μ) τ' :=
  quantile_mono (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ) hτ0 hτ' h

/-- The uniform law on `[0, 1]` is a probability measure. -/
theorem unifIcc_isProb : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

/-- **Printed error** (Hansen, p. 794, "if `φ(y)` is nondecreasing then
`Q_τ[Y₂ | X = x] = φ(Q_τ[Y₁ | X = x])`"): with `Y ~ U[0, 1]`, `τ = 1/2` and the nondecreasing
(right-continuous) `φ = 1{y ≥ 1/2}`, `Q_{1/2}[φ(Y)] ≤ 0` while `φ(Q_{1/2}[Y]) = 1`. Left
continuity of `φ` is needed (`quantile_map_eq`). -/
theorem equivariance_printed_false :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (φ : ℝ → ℝ), Measurable φ ∧ Monotone φ ∧
      quantile (cdf (μ.map φ)) (1 / 2) ≤ 0 ∧ φ (quantile (cdf μ) (1 / 2)) = 1 := by
  have hP := unifIcc_isProb
  set ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1) with hν
  set φ : ℝ → ℝ := (Set.Ici (1 / 2 : ℝ)).indicator (fun _ => 1) with hφ
  have hφm : Measurable φ := measurable_const.indicator measurableSet_Ici
  have hφmono : Monotone φ := by
    intro a b hab
    simp only [hφ, Set.indicator, Set.mem_Ici]
    split_ifs with h1 h2 <;> first | exact absurd (h1.trans hab) h2 | norm_num
  refine ⟨ν, hP, φ, hφm, hφmono, ?_, ?_⟩
  · -- `P(φ(Y) ≤ 0) = P(Y < 1/2) = 1/2`
    have hpre : φ ⁻¹' Set.Iic 0 = Set.Iio (1 / 2) := by
      ext y
      simp only [hφ, Set.mem_preimage, Set.indicator, Set.mem_Ici, Set.mem_Iic, Set.mem_Iio]
      split_ifs with h <;> constructor <;> intro h' <;> linarith
    have hG : cdf (ν.map φ) 0 = 1 / 2 := by
      rw [cdf_eq_real, map_measureReal_apply hφm measurableSet_Iic, hpre, measureReal_def,
        hν, Measure.restrict_apply measurableSet_Iio]
      have e : Set.Iio (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ico 0 (1 / 2) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
      rw [e, Real.volume_Ico]
      norm_num
    exact (quantile_le_iff (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) (by norm_num)
      (by norm_num) 0).2 hG.ge
  · -- `Q_{1/2}[Y] ≥ 1/2`, so `φ(Q_{1/2}[Y]) = 1`
    set q := quantile (cdf ν) (1 / 2)
    have hq := quantile_le_cdf (tendsto_cdf_atBot ν) (tendsto_cdf_atTop ν)
      (τ := 1 / 2) (by norm_num) (by norm_num)
    have hq2 : 1 / 2 ≤ q := by
      by_contra hc
      push Not at hc
      rw [cdf_eq_real, measureReal_def, hν, Measure.restrict_apply measurableSet_Iic] at hq
      have hsub : Set.Iic q ∩ Set.Icc 0 1 ⊆ Set.Icc 0 q := fun y hy => ⟨hy.2.1, hy.1⟩
      have hle := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono (μ := volume) hsub)
      rw [Real.volume_Icc, ENNReal.toReal_ofReal'] at hle
      have : max (q - 0) 0 < 1 / 2 := max_lt (by linarith) (by norm_num)
      linarith
    simp only [hφ, Set.indicator, Set.mem_Ici, hq2, ↓reduceIte]

/-! ### Quantile shapes (§24.5) -/

/-- Hansen, §24.5, p. 797 (location model): the quantiles of `m + e` are `m + z_τ`, with `z_τ`
the quantile of `e`. -/
theorem quantile_location (m : ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantile (cdf (μ.map (fun u => m + u))) τ = m + quantile (cdf μ) τ :=
  quantile_map_eq_of_continuous (φ := fun u => m + u) (by fun_prop)
    (fun a b h => by simp only; linarith) hτ0 hτ1

/-- Hansen, §24.5, p. 797 (parallel quantile functions): in the model `Y = m(X) + e` with `e`
independent of `X` (law `μ`), `q_τ(x) = m(x) + z_τ`, so `q_{τ₁}(x) − q_{τ₂}(x) = z_{τ₁} − z_{τ₂}`
does not depend on `x`. -/
theorem quantiles_parallel (m : ℝ → ℝ) {τ₁ τ₂ : ℝ} (h1 : 0 < τ₁) (h1' : τ₁ < 1) (h2 : 0 < τ₂)
    (h2' : τ₂ < 1) (x : ℝ) :
    quantile (cdf (μ.map (fun u => m x + u))) τ₁ - quantile (cdf (μ.map (fun u => m x + u))) τ₂ =
      quantile (cdf μ) τ₁ - quantile (cdf μ) τ₂ := by
  rw [quantile_location _ h1 h1', quantile_location _ h2 h2']
  ring

/-- Hansen, §24.5, p. 797: the quantiles of `N(m, v)` are `m + z_τ √v`, with `z_τ` the quantile
of `N(0, 1)`. -/
theorem quantile_gaussian (m : ℝ) (v : ℝ≥0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantile (cdf (gaussianReal m v)) τ =
      m + quantile (cdf (gaussianReal 0 1)) τ * Real.sqrt v := by
  have e : gaussianReal m v =
      (gaussianReal 0 1).map (fun y => m + y * Real.sqrt v) := by
    have h1 : (gaussianReal 0 1).map (fun y => y * Real.sqrt v) = gaussianReal 0 v := by
      rw [gaussianReal_map_mul_const]
      congr 1
      · ring
      · ext
        simp
    have h2 : (gaussianReal 0 v).map (fun y => m + y) = gaussianReal m v := by
      rw [gaussianReal_map_const_add]
      simp
    rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [e]
  exact quantile_map_eq_of_continuous (φ := fun y => m + y * Real.sqrt v) (by fun_prop)
    (fun a b h => by
      simp only
      nlinarith [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (v : ℝ))]) hτ0 hτ1

/-- Hansen, §24.5, p. 797 (coefficient heterogeneity): if `Y | X = x ~ N(x'β, x'Σx)` (`Σ`
positive semidefinite) then `q_τ(x) = x'β + z_τ √(x'Σx)`. -/
theorem quantile_random_coef {k : ℕ} (β x : Fin k → ℝ) {Sg : Matrix (Fin k) (Fin k) ℝ}
    (hSg : Sg.PosSemidef) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantile (cdf (gaussianReal (x ⬝ᵥ β) ⟨x ⬝ᵥ Sg.mulVec x, hSg.dotProduct_mulVec_nonneg x⟩)) τ =
      x ⬝ᵥ β + quantile (cdf (gaussianReal 0 1)) τ * Real.sqrt (x ⬝ᵥ Sg.mulVec x) :=
  quantile_gaussian _ _ hτ0 hτ1

/-- Hansen, §24.5, p. 797: the random-coefficient quantile curves `q = x'β + z√(x'Σx)` satisfy the
conic equation `(q − x'β)² = z² x'Σx` (a hyperbola when `z ≠ 0` and `Σ ≻ 0`). -/
theorem random_coef_hyperbola {k : ℕ} (β x : Fin k → ℝ) {Sg : Matrix (Fin k) (Fin k) ℝ}
    (hSg : Sg.PosSemidef) (z : ℝ) :
    (x ⬝ᵥ β + z * Real.sqrt (x ⬝ᵥ Sg.mulVec x) - x ⬝ᵥ β) ^ 2 = z ^ 2 * (x ⬝ᵥ Sg.mulVec x) := by
  have h := hSg.dotProduct_mulVec_nonneg x
  simp only [star_trivial] at h
  rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt h]

/-- **Printed wording** (Hansen, §24.5, p. 797: "These quantile functions are parabolic"): with
one regressor, `β = 0` and `Σ = 1` the quantile function is `x ↦ z√(x²) = z|x|`, which for
`z ≠ 0` is not of the form `ax² + bx + c`. -/
theorem random_coef_not_parabolic {z : ℝ} (hz : z ≠ 0) :
    ¬ ∃ a b c : ℝ, ∀ x : ℝ, z * Real.sqrt (x * 1 * x) = a * x ^ 2 + b * x + c := by
  rintro ⟨a, b, c, h⟩
  have e : ∀ x : ℝ, Real.sqrt (x * 1 * x) = |x| := fun x => by
    rw [mul_one, ← Real.sqrt_sq_eq_abs, sq]
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  have h2 := h 2
  simp only [e] at h0 h1 hm h2
  norm_num at h0 h1 hm h2
  apply hz
  nlinarith

end Hansen.QuantileRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Conditional medians and quantiles (Hansen §§24.2, 24.4, pp. 789–796)

The conditional distribution of `Y` given `X = x` is Mathlib's regular conditional distribution
`condDistrib Y X P x` (`κ x`); `E[g(Y) | X = x] = ∫ g dκ(x)`, and the conditional expectation
`E[g(X, Y) | X]` is a.e. `ω ↦ ∫ g(X ω, y) dκ(X ω)(y)` (`condExp_prod_ae_eq_integral_condDistrib`).

* **Definitions 24.1–24.2**: the conditional quantile `q_τ(x) = Q_τ[Y | X = x]`
  (`condQuantile`, the generalised inverse of `F(· | x)`), measurable in `x`
  (`measurable_condQuantile`); `P(Y ≤ q_τ(x) | X = x) = τ` when `F(· | x)` is continuous
  (`def_24_2`); monotone in `τ` (`condQuantile_mono`); equivariant
  (`condQuantile_comp`).
* **(24.13)** `E[ψ_τ(e) | X] = 0` and **(24.4)** `E[sgn(e) | X] = 0` (`theorem_24_2_eq_24_13`,
  `theorem_24_1_eq_24_4`); **(24.14)**, **(24.5)**: `q_τ(x)` minimises `E[ρ_τ(Y − θ) | X = x]`
  (`theorem_24_2_eq_24_14`, `theorem_24_1_eq_24_5`); **(24.15)**, **(24.6)**: in the linear
  model `Q_τ[Y | X] = X'β`, `β` minimises `E ρ_τ(Y − X'b)` (`theorem_24_2_eq_24_15`,
  `theorem_24_1_eq_24_6`). These hold for every conditional law (no continuity) once `E|Y| < ∞`
  and, for the linear case, `E‖X‖ < ∞` (corrections: Hansen assumes only `E|Y| < ∞`, under
  which `E ρ_τ(Y − X'b)` can be infinite).
* **First-order condition** (24.8)/(p. 796): if `β` minimises `E ρ_τ(Y − X'b)` and
  `P(Y = X'β) = 0`, then `E[Xψ_τ(e)] = 0` (`eq_24_16_foc`, `eq_24_8`); without the no-atom
  condition it fails (`eq_24_16_foc_needs_noatom`).
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology
open Hansen.MEstimators (checkFn example_lad)
open Econometrics.SamplingDistributions (quantile quantile_le_iff)

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → ℝ}

/-- **Definitions 24.1–24.2** (Hansen, pp. 789, 793): the conditional quantile
`q_τ(x) = Q_τ[Y | X = x]`, the generalised inverse of the conditional distribution function
`F(y | x)` (`condDistrib Y X P x`); the conditional median is `τ = 1/2`. -/
noncomputable def condQuantile (Y : Ω → ℝ) (X : Ω → E) (P : Measure Ω) [IsFiniteMeasure P]
    (τ : ℝ) (x : E) : ℝ :=
  quantile (cdf (condDistrib Y X P x)) τ

/-- The conditional quantile is measurable in `x` (`0 < τ < 1`). -/
theorem measurable_condQuantile {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Measurable (condQuantile Y X P τ) := by
  refine measurable_of_Iic fun z => ?_
  have e : condQuantile Y X P τ ⁻¹' Set.Iic z =
      {x | τ ≤ (condDistrib Y X P x).real (Set.Iic z)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, condQuantile]
    rw [quantile_le_iff (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) hτ0 hτ1, cdf_eq_real]
  rw [e]
  exact measurableSet_le measurable_const
    ((condDistrib Y X P).measurable_coe measurableSet_Iic).ennreal_toReal

/-- **Definition 24.2** (Hansen, p. 793): if `F(· | x)` has no atoms then
`P(Y ≤ q_τ(x) | X = x) = τ`. -/
theorem def_24_2 {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {x : E}
    (hatom : ∀ y, condDistrib Y X P x {y} = 0) :
    (condDistrib Y X P x).real (Set.Iic (condQuantile Y X P τ x)) = τ := by
  rw [← cdf_eq_real]
  exact Econometrics.SamplingDistributions.cdf_quantile_eq (tendsto_cdf_atBot _)
    (tendsto_cdf_atTop _) (Econometrics.SamplingDistributions.quantile_cdf_continuous _ hatom)
    hτ0 hτ1

/-- Hansen, p. 793: `q_τ(x)` is monotonically increasing in `τ`. -/
theorem condQuantile_mono {τ τ' : ℝ} (hτ0 : 0 < τ) (hτ' : τ' < 1) (h : τ ≤ τ') (x : E) :
    condQuantile Y X P τ x ≤ condQuantile Y X P τ' x :=
  quantile_mono_tau hτ0 hτ' h

/-- **Equivariance** (Hansen, p. 794), conditional form: for nondecreasing, left-continuous,
measurable `φ`, `Q_τ[φ(Y) | X = x] = φ(Q_τ[Y | X = x])` for `P_X`-almost every `x` (the
conditional law of `φ(Y)` is the image of that of `Y`). -/
theorem condQuantile_comp (hX : Measurable X) (hY : Measurable Y) {φ : ℝ → ℝ}
    (hφm : Measurable φ) (hφ : Monotone φ) (hlc : ∀ x, ContinuousWithinAt φ (Set.Iio x) x)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∀ᵐ x ∂(P.map X), condQuantile (φ ∘ Y) X P τ x = φ (condQuantile Y X P τ x) := by
  filter_upwards [condDistrib_comp hX.aemeasurable hY.aemeasurable hφm] with x hx
  unfold condQuantile
  rw [hx, Kernel.map_apply _ hφm]
  exact quantile_map_eq hφm hφ hlc hτ0 hτ1

/-- `ψ_τ` is measurable. -/
theorem measurable_psiTau (τ : ℝ) : Measurable (psiTau τ) := by
  unfold psiTau
  exact measurable_const.sub (Measurable.ite measurableSet_Iio measurable_const measurable_const)

/-- `sgn` is measurable. -/
theorem measurable_sgnH : Measurable sgnH := by
  have e : sgnH = fun x => (Set.Ioi 0).indicator (fun _ => (1 : ℝ)) x -
      (Set.Iio 0).indicator (fun _ => (1 : ℝ)) x :=
    funext fun x => by simp only [sgnH_eq, Set.indicator, Set.mem_Ioi, Set.mem_Iio]
  rw [e]
  exact (measurable_const.indicator measurableSet_Ioi).sub
    (measurable_const.indicator measurableSet_Iio)

/-- `|sgn(x)| ≤ 1`. -/
theorem abs_sgnH_le (x : ℝ) : |sgnH x| ≤ 1 := by
  unfold sgnH
  rcases lt_trichotomy x 0 with h | h | h
  · simp [h]
  · simp [h]
  · simp [h]

/-- **Theorem 24.2**, (24.13) (Hansen, p. 795; Exercise 24.6): if the conditional distribution
`F(y | x)` is continuous in `y` (for `P_X`-a.e. `x`), the conditional quantile error
`e = Y − q_τ(X)` satisfies `E[ψ_τ(e) | X] = 0` almost surely. -/
theorem theorem_24_2_eq_24_13 (hX : Measurable X) (hY : Measurable Y) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hatom : ∀ᵐ x ∂(P.map X), ∀ y, condDistrib Y X P x {y} = 0) :
    P[fun ω => psiTau τ (Y ω - condQuantile Y X P τ (X ω)) | MeasurableSpace.comap X ‹_›]
      =ᵐ[P] 0 := by
  have hq := measurable_condQuantile (Y := Y) (X := X) (P := P) hτ0 hτ1
  set f : E × ℝ → ℝ := fun p => psiTau τ (p.2 - condQuantile Y X P τ p.1) with hf
  have hfm : Measurable f :=
    (measurable_psiTau τ).comp (measurable_snd.sub (hq.comp measurable_fst))
  have hfi : Integrable (fun ω => f (X ω, Y ω)) P := by
    refine Integrable.of_bound (hfm.comp (hX.prodMk hY)).aestronglyMeasurable (|τ| + 1)
      (Eventually.of_forall fun ω => ?_)
    simp only [hf, Real.norm_eq_abs, psiTau]
    split_ifs
    · exact (abs_sub _ _).trans (by simp)
    · simp
  filter_upwards [condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable
    hfm.stronglyMeasurable hfi, ae_of_ae_map hX.aemeasurable hatom] with ω h1 h2
  rw [h1]
  exact pop_eq_24_11 h2 hτ0 hτ1

/-- **Theorem 24.1**, (24.4) (Hansen, p. 790; Exercise 24.1): if `F(y | x)` is continuous in
`y`, the conditional median error `e = Y − m(X)` satisfies `E[sgn(e) | X] = 0` almost surely. -/
theorem theorem_24_1_eq_24_4 (hX : Measurable X) (hY : Measurable Y)
    (hatom : ∀ᵐ x ∂(P.map X), ∀ y, condDistrib Y X P x {y} = 0) :
    P[fun ω => sgnH (Y ω - condQuantile Y X P (1 / 2) (X ω)) | MeasurableSpace.comap X ‹_›]
      =ᵐ[P] 0 := by
  have hq := measurable_condQuantile (Y := Y) (X := X) (P := P) (τ := 1 / 2) (by norm_num)
    (by norm_num)
  set f : E × ℝ → ℝ := fun p => sgnH (p.2 - condQuantile Y X P (1 / 2) p.1) with hf
  have hfm : Measurable f :=
    measurable_sgnH.comp (measurable_snd.sub (hq.comp measurable_fst))
  have hfi : Integrable (fun ω => f (X ω, Y ω)) P := by
    refine Integrable.of_bound (hfm.comp (hX.prodMk hY)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    simp only [hf, Real.norm_eq_abs]
    exact abs_sgnH_le _
  filter_upwards [condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable
    hfm.stronglyMeasurable hfi, ae_of_ae_map hX.aemeasurable hatom] with ω h1 h2
  rw [h1]
  simp only [hf, Pi.zero_apply]
  rw [pop_integral_sgn_noatom (h2 _), condQuantile, quantile_Iio_eq h2 (by norm_num)
    (by norm_num)]
  norm_num

/-- `E|Y| < ∞` gives `E[|Y| | X = x] < ∞` for `P_X`-almost every `x`. -/
theorem condDistrib_integrable_id (hX : Measurable X) (hY : Measurable Y) (hint : Integrable Y P) :
    ∀ᵐ x ∂(P.map X), Integrable id (condDistrib Y X P x) := by
  have h : Integrable (fun p : E × ℝ => p.2) (P.map fun ω => (X ω, Y ω)) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable
      (hX.prodMk hY).aemeasurable).2 hint
  filter_upwards [h.condDistrib_ae_map hX.aemeasurable hY.aemeasurable] with x hx
  exact hx

/-- The conditional expected check loss: `E[ρ_τ(Y − θ) | X] = ∫ ρ_τ(y − θ) dF(y | X)` a.s. -/
theorem cond_check_condExp (hX : Measurable X) (hY : Measurable Y) (hint : Integrable Y P)
    (τ θ : ℝ) :
    P[fun ω => checkFn τ (Y ω - θ) | MeasurableSpace.comap X ‹_›] =ᵐ[P]
      fun ω => ∫ y, checkFn τ (y - θ) ∂(condDistrib Y X P (X ω)) := by
  have hc : Continuous fun y => checkFn τ (y - θ) :=
    (continuous_checkFn τ).comp (continuous_id.sub continuous_const)
  refine condExp_ae_eq_integral_condDistrib hX hY.aemeasurable hc.measurable.stronglyMeasurable ?_
  refine Integrable.mono' ((hint.sub (integrable_const θ)).norm.const_mul (|τ| + 1))
    (hc.comp_aestronglyMeasurable hY.aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
  simpa [Real.norm_eq_abs] using abs_checkFn_le τ (Y ω - θ)

/-- **Theorem 24.2**, (24.14) (Hansen, p. 795; Exercise 24.7): if `E|Y| < ∞`, the conditional
quantile `q_τ(x)` minimises `θ ↦ E[ρ_τ(Y − θ) | X = x]` for `P_X`-almost every `x`. -/
theorem theorem_24_2_eq_24_14 (hX : Measurable X) (hY : Measurable Y) (hint : Integrable Y P)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∀ᵐ x ∂(P.map X), IsMinOn (fun θ => ∫ y, checkFn τ (y - θ) ∂(condDistrib Y X P x)) Set.univ
      (condQuantile Y X P τ x) := by
  filter_upwards [condDistrib_integrable_id hX hY hint] with x hx
  exact quantile_isMinOn hx hτ0 hτ1

/-- **Theorem 24.1**, (24.5) (Hansen, p. 790; Exercise 24.2): if `E|Y| < ∞`, the conditional
median minimises `θ ↦ E[|Y − θ| | X = x]` for `P_X`-almost every `x`. -/
theorem theorem_24_1_eq_24_5 (hX : Measurable X) (hY : Measurable Y) (hint : Integrable Y P) :
    ∀ᵐ x ∂(P.map X), IsMinOn (fun θ => ∫ y, |y - θ| ∂(condDistrib Y X P x)) Set.univ
      (condQuantile Y X P (1 / 2) x) := by
  filter_upwards [theorem_24_2_eq_24_14 hX hY hint (τ := 1 / 2) (by norm_num) (by norm_num)]
    with x hx
  intro θ _
  have h := hx (Set.mem_univ θ)
  simp only [Set.mem_ofPred_eq, pop_abs_eq] at h ⊢
  linarith

/-! ### Linear quantile regression -/

variable {k : ℕ} {Xk : Ω → Fin k → ℝ}

omit [IsProbabilityMeasure P] in
/-- `ρ_τ(Y − X'b)` is integrable when `E|Y| < ∞` and `E‖X‖ < ∞`. -/
theorem integrable_check_lin (hXk : Measurable Xk) (hY : Measurable Y) (hint : Integrable Y P)
    (hXi : ∀ j, Integrable (fun ω => Xk ω j) P) (τ : ℝ) (b : Fin k → ℝ) :
    Integrable (fun ω => checkFn τ (Y ω - Xk ω ⬝ᵥ b)) P := by
  have hlin : Integrable (fun ω => Xk ω ⬝ᵥ b) P := by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun j _ => (hXi j).mul_const (b j)
  have hm : Measurable fun ω => Y ω - Xk ω ⬝ᵥ b :=
    hY.sub (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j |>.comp hXk).mul_const _)
  refine Integrable.mono' ((hint.sub hlin).norm.const_mul (|τ| + 1))
    ((continuous_checkFn τ).measurable.comp hm).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  simpa [Real.norm_eq_abs] using abs_checkFn_le τ (Y ω - Xk ω ⬝ᵥ b)

/-- The law of total expectation for the check loss:
`E ρ_τ(Y − X'b) = E[ ∫ ρ_τ(y − X'b) dF(y | X) ]`. -/
theorem check_lin_eq_iterated (hXk : Measurable Xk) (hY : Measurable Y) (hint : Integrable Y P)
    (hXi : ∀ j, Integrable (fun ω => Xk ω j) P) (τ : ℝ) (b : Fin k → ℝ) :
    ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ b) ∂P =
      ∫ x, ∫ y, checkFn τ (y - x ⬝ᵥ b) ∂(condDistrib Y Xk P x) ∂(P.map Xk) := by
  have hfm : Measurable fun p : (Fin k → ℝ) × ℝ => checkFn τ (p.2 - p.1 ⬝ᵥ b) :=
    (continuous_checkFn τ).measurable.comp (measurable_snd.sub
      (Finset.measurable_sum _ fun j _ =>
        ((measurable_pi_apply j).comp measurable_fst).mul_const _))
  have hi : Integrable (fun p : (Fin k → ℝ) × ℝ => checkFn τ (p.2 - p.1 ⬝ᵥ b))
      (P.map fun ω => (Xk ω, Y ω)) :=
    (integrable_map_measure hfm.aestronglyMeasurable (hXk.prodMk hY).aemeasurable).2
      (integrable_check_lin hXk hY hint hXi τ b)
  rw [← integral_map (hXk.prodMk hY).aemeasurable hfm.aestronglyMeasurable,
    ← compProd_map_condDistrib hXk.aemeasurable hY.aemeasurable]
  rw [← compProd_map_condDistrib hXk.aemeasurable hY.aemeasurable] at hi
  exact Measure.integral_compProd hi

/-- **Theorem 24.2**, (24.15) (Hansen, p. 795): in the linear quantile regression model
`Q_τ[Y | X] = X'β` (for `P_X`-a.e. `x`), with `E|Y| < ∞` and `E‖X‖ < ∞`, `β` minimises
`b ↦ E ρ_τ(Y − X'b)`. No continuity of `Y` is needed. -/
theorem theorem_24_2_eq_24_15 (hXk : Measurable Xk) (hY : Measurable Y) (hint : Integrable Y P)
    (hXi : ∀ j, Integrable (fun ω => Xk ω j) P) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {β : Fin k → ℝ} (hlin : ∀ᵐ x ∂(P.map Xk), condQuantile Y Xk P τ x = x ⬝ᵥ β) :
    IsMinOn (fun b => ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ b) ∂P) Set.univ β := by
  intro b _
  simp only [Set.mem_ofPred_eq]
  rw [check_lin_eq_iterated hXk hY hint hXi, check_lin_eq_iterated hXk hY hint hXi]
  have hint' : ∀ b : Fin k → ℝ, Integrable
      (fun x => ∫ y, checkFn τ (y - x ⬝ᵥ b) ∂(condDistrib Y Xk P x)) (P.map Xk) := by
    intro b
    have hfm : Measurable fun p : (Fin k → ℝ) × ℝ => checkFn τ (p.2 - p.1 ⬝ᵥ b) :=
      (continuous_checkFn τ).measurable.comp (measurable_snd.sub
        (Finset.measurable_sum _ fun j _ =>
          ((measurable_pi_apply j).comp measurable_fst).mul_const _))
    exact ((integrable_map_measure hfm.aestronglyMeasurable (hXk.prodMk hY).aemeasurable).2
      (integrable_check_lin hXk hY hint hXi τ b)).integral_condDistrib_map hXk.aemeasurable
      hY.aemeasurable
  refine integral_mono_ae (hint' β) (hint' b) ?_
  filter_upwards [hlin, theorem_24_2_eq_24_14 hXk hY hint hτ0 hτ1] with x hx hmin
  rw [hx] at hmin
  exact hmin (Set.mem_univ (x ⬝ᵥ b))

/-- **Theorem 24.1**, (24.6) (Hansen, p. 790): in the linear median regression model
`med[Y | X] = X'β`, with `E|Y| < ∞` and `E‖X‖ < ∞`, `β` minimises `b ↦ E|Y − X'b|`. -/
theorem theorem_24_1_eq_24_6 (hXk : Measurable Xk) (hY : Measurable Y) (hint : Integrable Y P)
    (hXi : ∀ j, Integrable (fun ω => Xk ω j) P) {β : Fin k → ℝ}
    (hlin : ∀ᵐ x ∂(P.map Xk), condQuantile Y Xk P (1 / 2) x = x ⬝ᵥ β) :
    IsMinOn (fun b => ∫ ω, |Y ω - Xk ω ⬝ᵥ b| ∂P) Set.univ β := by
  have h := theorem_24_2_eq_24_15 hXk hY hint hXi (τ := 1 / 2) (by norm_num) (by norm_num) hlin
  intro b _
  have h1 := h (Set.mem_univ b)
  simp only [Set.mem_ofPred_eq] at h1 ⊢
  have e : ∀ c : Fin k → ℝ, ∫ ω, |Y ω - Xk ω ⬝ᵥ c| ∂P =
      2 * ∫ ω, checkFn (1 / 2) (Y ω - Xk ω ⬝ᵥ c) ∂P := fun c => by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => example_lad _)
  rw [e, e]
  linarith

/-! ### The first-order condition of the best linear quantile predictor -/

omit [IsProbabilityMeasure P] in
/-- **First-order condition** (Hansen, (24.16) and p. 796, "`E[Xψ_τ(e)] = 0`"; (24.8) for the
median): if `β` minimises `b ↦ E ρ_τ(Y − X'b)` (`E|Y|, E‖X‖ < ∞`) and the error
`e = Y − X'β` has no atom at zero, then `E[X ψ_τ(e)] = 0`. -/
theorem eq_24_16_foc (hXk : Measurable Xk) (hY : Measurable Y) (hint : Integrable Y P)
    (hXi : ∀ j, Integrable (fun ω => Xk ω j) P) (τ : ℝ) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ b) ∂P) Set.univ β)
    (hatom : P {ω | Y ω - Xk ω ⬝ᵥ β = 0} = 0) (j : Fin k) :
    ∫ ω, Xk ω j * psiTau τ (Y ω - Xk ω ⬝ᵥ β) ∂P = 0 := by
  set e : Ω → ℝ := fun ω => Y ω - Xk ω ⬝ᵥ β with he
  set M : ℝ → ℝ := fun t => ∫ ω, checkFn τ (Y ω - Xk ω ⬝ᵥ (β + t • Pi.single j 1)) ∂P with hM
  have hdot : ∀ ω t, Y ω - Xk ω ⬝ᵥ (β + t • Pi.single j 1) = e ω - t * Xk ω j := by
    intro ω t
    simp only [he, dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    ring
  have hXjm : Measurable fun ω => Xk ω j := (measurable_pi_apply j).comp hXk
  have hem : Measurable e :=
    hY.sub (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i |>.comp hXk).mul_const _)
  have hint_c : ∀ t : ℝ, Integrable (fun ω => checkFn τ (e ω - t * Xk ω j)) P := by
    intro t
    have := integrable_check_lin hXk hY hint hXi τ (β + t • Pi.single j 1)
    simpa only [hdot] using this
  have hpsi_int : ∀ t : ℝ, Integrable (fun ω => Xk ω j * psiTau τ (e ω - t * Xk ω j)) P := by
    intro t
    refine Integrable.mono' ((hXi j).norm.const_mul (|τ| + 1))
      ((hXjm.mul ((measurable_psiTau τ).comp
        (hem.sub (measurable_const.mul hXjm)))).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm (|τ| + 1)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold psiTau
    split_ifs
    · exact (abs_sub _ _).trans (by simp)
    · simp
  -- the upper bound `M(t) − M(0) ≤ −t E[X_j ψ(e − tX_j)]`
  have hup : ∀ t : ℝ, 0 ≤ -t * ∫ ω, Xk ω j * psiTau τ (e ω - t * Xk ω j) ∂P := by
    intro t
    have hmt : ∫ ω, checkFn τ (e ω) ∂P ≤ ∫ ω, checkFn τ (e ω - t * Xk ω j) ∂P := by
      have h := hmin (Set.mem_univ (β + t • Pi.single j 1))
      simp only [Set.mem_ofPred_eq, hdot] at h
      simpa [he] using h
    have hle : ∀ ω, checkFn τ (e ω - t * Xk ω j) +
        psiTau τ (e ω - t * Xk ω j) * (t * Xk ω j) ≤ checkFn τ (e ω) := by
      intro ω
      have := checkFn_subgrad τ (e ω - t * Xk ω j) (e ω)
      rwa [show e ω - (e ω - t * Xk ω j) = t * Xk ω j by ring] at this
    have hi : ∫ ω, (checkFn τ (e ω - t * Xk ω j) + psiTau τ (e ω - t * Xk ω j) * (t * Xk ω j)) ∂P
        ≤ ∫ ω, checkFn τ (e ω) ∂P := by
      refine integral_mono ((hint_c t).add ?_) (by simpa using hint_c 0) hle
      have := (hpsi_int t).const_mul t
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp only
      ring
    rw [integral_add (hint_c t)] at hi
    · have e2 : ∫ ω, psiTau τ (e ω - t * Xk ω j) * (t * Xk ω j) ∂P =
          t * ∫ ω, Xk ω j * psiTau τ (e ω - t * Xk ω j) ∂P := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
      rw [e2] at hi
      nlinarith
    · have := (hpsi_int t).const_mul t
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp only
      ring
  -- dominated convergence along `t = ±1/(n+1)`
  have hlim : ∀ s : ℝ, s ≠ 0 →
      Tendsto (fun n : ℕ => ∫ ω, Xk ω j * psiTau τ (e ω - s / ((n : ℝ) + 1) * Xk ω j) ∂P)
        atTop (𝓝 (∫ ω, Xk ω j * psiTau τ (e ω) ∂P)) := by
    intro s _
    refine tendsto_integral_of_dominated_convergence (fun ω => (|τ| + 1) * ‖Xk ω j‖)
      (fun n => (hpsi_int _).aestronglyMeasurable) ((hXi j).norm.const_mul _)
      (fun n => Eventually.of_forall fun ω => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, mul_comm (|τ| + 1), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold psiTau
      split_ifs
      · exact (abs_sub _ _).trans (by simp)
      · simp
    · have hae : ∀ᵐ ω ∂P, e ω ≠ 0 := by
        rw [ae_iff]
        simpa [he] using hatom
      filter_upwards [hae] with ω hω
      have ht : Tendsto (fun n : ℕ => e ω - s / ((n : ℝ) + 1) * Xk ω j) atTop (𝓝 (e ω)) := by
        have h0 : Tendsto (fun n : ℕ => s / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat s |>.comp (tendsto_add_atTop_nat 1) |>.congr
            (fun n => by simp)
        have := (tendsto_const_nhds (x := e ω)).sub (h0.mul_const (Xk ω j))
        simpa using this
      have hev : ∀ᶠ n : ℕ in atTop,
          psiTau τ (e ω - s / ((n : ℝ) + 1) * Xk ω j) = psiTau τ (e ω) := by
        rcases hω.lt_or_gt with h | h
        · filter_upwards [ht.eventually (Iio_mem_nhds h)] with n hn
          rw [psiTau_of_neg hn, psiTau_of_neg h]
        · filter_upwards [ht.eventually (Ioi_mem_nhds h)] with n hn
          rw [psiTau_of_nonneg (le_of_lt hn), psiTau_of_nonneg h.le]
      exact (tendsto_const_nhds.congr' (hev.mono fun n hn => by rw [hn])).const_mul _
  have hpos : 0 ≤ ∫ ω, Xk ω j * psiTau τ (e ω) ∂P := by
    refine ge_of_tendsto (hlim (-1) (by norm_num)) (Eventually.of_forall fun n => ?_)
    have h := hup (-1 / ((n : ℝ) + 1))
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [show -(-1 / ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) by ring] at h
    exact (mul_nonneg_iff_of_pos_left hp).1 h
  have hneg : ∫ ω, Xk ω j * psiTau τ (e ω) ∂P ≤ 0 := by
    refine le_of_tendsto (hlim 1 one_ne_zero) (Eventually.of_forall fun n => ?_)
    have h := hup (1 / ((n : ℝ) + 1))
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_contra hc
    push Not at hc
    have := mul_pos hp hc
    simp only [neg_mul] at h
    linarith
  exact le_antisymm hneg hpos

omit [IsProbabilityMeasure P] in
/-- Hansen, (24.8), p. 791: the best linear median predictor satisfies `E[X sgn(e)] = 0` when
`P(e = 0) = 0` (from `eq_24_16_foc` with `ψ_{1/2} = sgn/2` off zero). -/
theorem eq_24_8 (hXk : Measurable Xk) (hY : Measurable Y) (hint : Integrable Y P)
    (hXi : ∀ j, Integrable (fun ω => Xk ω j) P) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, |Y ω - Xk ω ⬝ᵥ b| ∂P) Set.univ β)
    (hatom : P {ω | Y ω - Xk ω ⬝ᵥ β = 0} = 0) (j : Fin k) :
    ∫ ω, Xk ω j * sgnH (Y ω - Xk ω ⬝ᵥ β) ∂P = 0 := by
  have hmin' : IsMinOn (fun b => ∫ ω, checkFn (1 / 2) (Y ω - Xk ω ⬝ᵥ b) ∂P) Set.univ β := by
    intro b _
    have h := hmin (Set.mem_univ b)
    have e : ∀ c : Fin k → ℝ, ∫ ω, |Y ω - Xk ω ⬝ᵥ c| ∂P =
        2 * ∫ ω, checkFn (1 / 2) (Y ω - Xk ω ⬝ᵥ c) ∂P := fun c => by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω => example_lad _)
    simp only [Set.mem_ofPred_eq, e] at h ⊢
    linarith
  have h := eq_24_16_foc hXk hY hint hXi (1 / 2) hmin' hatom j
  have hae : ∀ᵐ ω ∂P, Xk ω j * sgnH (Y ω - Xk ω ⬝ᵥ β) =
      2 * (Xk ω j * psiTau (1 / 2) (Y ω - Xk ω ⬝ᵥ β)) := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hatom
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hne
    rw [psiTau_half hne] at hω
    exact hω (by ring)
  rw [integral_congr_ae hae, integral_const_mul, h, mul_zero]

/-- The no-atom condition of `eq_24_16_foc` is needed: with `Y = 0`, `X = 1` (a point mass) and
`τ = 1/4`, `β = 0` minimises `E ρ_τ(Y − Xb) = ρ_τ(−b)` but `E[Xψ_τ(Y − Xβ)] = ψ_τ(0) = 1/4`. -/
theorem eq_24_16_foc_needs_noatom :
    IsMinOn (fun b : Fin 1 → ℝ => ∫ _ω, checkFn (1 / 4) (0 - (fun _ => (1 : ℝ)) ⬝ᵥ b)
      ∂(Measure.dirac ())) Set.univ 0 ∧
    ∫ _ω, (1 : ℝ) * psiTau (1 / 4) (0 - (fun _ => (1 : ℝ)) ⬝ᵥ (0 : Fin 1 → ℝ))
      ∂(Measure.dirac ()) = 1 / 4 := by
  refine ⟨fun b _ => ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, integral_const, probReal_univ, one_smul]
    simp only [dotProduct_zero, sub_zero]
    rw [show checkFn (1 / 4) 0 = 0 by simp [Hansen.MEstimators.checkFn]]
    exact Hansen.MEstimators.example_quantile_nonneg (τ := 1 / 4) (by norm_num) (by norm_num) _
  · simp [psiTau]

end Hansen.QuantileRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Quantile causal effects and the random-coefficient representation (Hansen §§24.11–24.12)

Treatment response model `Y = h(D, X, U)` with `U` real (Assumption 24.1.1), causal effect
`C(x, u) = h(d₁, x, u) − h(d₀, x, u)` (Hansen takes `D` binary, `d₁ = 1`, `d₀ = 0`).

* `condDistrib_comp_dep`: the conditional law of `g(X, U)` given `X = x` is the image of that of
  `U` under `g(x, ·)`.
* `causal_core`: if `h(d₁, x, ·)`, `h(d₀, x, ·)` and `C(x, ·)` are nondecreasing and
  left-continuous (Assumptions 24.1.2–24.1.3), then for every law of `U`,
  `Q_τ[C(x, U)] = Q_τ[h(d₁, x, U)] − Q_τ[h(d₀, x, U)]`.
* **Theorem 24.5** (`theorem_24_5`, with the two steps `theorem_24_5_qreg` and
  `theorem_24_5_qte`): under Assumption 24.1, `D_τ(x) = q_τ(d₁, x) − q_τ(d₀, x)` equals the
  quantile treatment effect `Q_τ(x) = Q_τ[C(X, U) | X = x]`. Assumption 24.1.4 (`D ⊥ U | X`,
  stated as: the conditional law of `U` given `(D, X)` is that given `X`) is used explicitly, in
  `theorem_24_5_qreg`, for the step `Q_τ[h(d, X, U) | D = d, X = x] = Q_τ[h(d, X, U) | X = x]`
  that Hansen's proof (p. 809) passes over (corrections). The monotonicity assumptions need left
  continuity (as for equivariance, `equivariance_printed_false`).
* Exercise 24.12 (`exercise_24_12`): if `h(d₀, x, ·) = 0` then Assumption 24.1.3 is not needed
  (`h(d₁, x, ·) = C(x, ·)` is then nondecreasing by 24.1.2).
* §24.12 (`random_coef_repr`, `random_coef_repr_linear`): if `F(· | x)` has no atoms then
  `U = F(Y | x)` is uniform on `[0, 1]` for every `x` (so `U` is independent of `X`), and
  `q_U(x)` has the conditional law of `Y`; in the linear model, `Y = x'β_U` in law.
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.SamplingDistributions (quantile quantile_pit quantile_inverse_pit)

variable {Ω E T : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- The conditional law of `g(X, U)` given `X = x` is the image of the conditional law of `U`
given `X = x` under `g(x, ·)`, for `P_X`-almost every `x`. -/
theorem condDistrib_comp_dep {X : Ω → E} {U : Ω → ℝ} (hX : Measurable X) (hU : Measurable U)
    {g : E × ℝ → ℝ} (hg : Measurable g) :
    ∀ᵐ x ∂(P.map X), condDistrib (fun ω => g (X ω, U ω)) X P x =
      (condDistrib U X P x).map (fun u => g (x, u)) := by
  set κ := condDistrib U X P with hκ
  set κ' : Kernel E ℝ := (Kernel.deterministic id measurable_id ×ₖ κ).map g with hκ'
  have happ : ∀ x, κ' x = (κ x).map (fun u => g (x, u)) := by
    intro x
    rw [hκ', Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.deterministic_apply,
      Measure.dirac_prod, Measure.map_map hg measurable_prodMk_left]
    rfl
  have hF : Measurable fun p : E × ℝ => (p.1, g p) := measurable_fst.prodMk hg
  have hmeas : P.map (fun ω => (X ω, g (X ω, U ω))) = P.map X ⊗ₘ κ' := by
    ext s hs
    rw [show (fun ω => (X ω, g (X ω, U ω))) = (fun p : E × ℝ => (p.1, g p)) ∘
      (fun ω => (X ω, U ω)) from rfl, ← Measure.map_map hF (hX.prodMk hU),
      ← compProd_map_condDistrib hX.aemeasurable hU.aemeasurable, Measure.map_apply hF hs,
      Measure.compProd_apply (hF hs), Measure.compProd_apply hs]
    refine lintegral_congr fun x => ?_
    rw [happ x, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    rfl
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable
    (hg.comp (hX.prodMk hU)).aemeasurable hmeas] with x hx
  exact hx.trans (happ x)

/-- The core of Theorem 24.5: for every law `μ` of `U` and nondecreasing, left-continuous
`h₁ = h(d₁, x, ·)`, `h₀ = h(d₀, x, ·)` and `C = h₁ − h₀`,
`Q_τ[C(U)] = Q_τ[h₁(U)] − Q_τ[h₀(U)]`. -/
theorem causal_core {μ : Measure ℝ} [IsProbabilityMeasure μ] {h₁ h₀ : ℝ → ℝ}
    (hm₁ : Measurable h₁) (hm₀ : Measurable h₀) (hC : Monotone (h₁ - h₀))
    (hCl : ∀ u, ContinuousWithinAt (h₁ - h₀) (Set.Iio u) u) (h1 : Monotone h₁)
    (h1l : ∀ u, ContinuousWithinAt h₁ (Set.Iio u) u) (h0 : Monotone h₀)
    (h0l : ∀ u, ContinuousWithinAt h₀ (Set.Iio u) u) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantile (cdf (μ.map (h₁ - h₀))) τ =
      quantile (cdf (μ.map h₁)) τ - quantile (cdf (μ.map h₀)) τ := by
  rw [quantile_map_eq (hm₁.sub hm₀) hC hCl hτ0 hτ1, quantile_map_eq hm₁ h1 h1l hτ0 hτ1,
    quantile_map_eq hm₀ h0 h0l hτ0 hτ1, Pi.sub_apply]

variable {D : Ω → T} {X : Ω → E} {U : Ω → ℝ}

/-- **Theorem 24.5**, the quantile-regression step: in the treatment response model
`Y = h(D, X, U)` with `U` real (24.1.1), `h(d, x, ·)` nondecreasing and left-continuous
(24.1.3), and `D ⊥ U | X` (24.1.4: the conditional law of `U` given `(D, X) = (d, x)` is that
given `X = x`), the quantile regression function is
`q_τ(d, x) = Q_τ[Y | D = d, X = x] = h(d, x, Q_τ[U | X = x])` for almost every `(d, x)`. -/
theorem theorem_24_5_qreg (hD : Measurable D) (hX : Measurable X) (hU : Measurable U)
    {h : T → E → ℝ → ℝ} (hh : Measurable fun p : (T × E) × ℝ => h p.1.1 p.1.2 p.2)
    (h3 : ∀ d x, Monotone (h d x)) (h3l : ∀ d x u, ContinuousWithinAt (h d x) (Set.Iio u) u)
    (h4 : ∀ᵐ p ∂(P.map fun ω => (D ω, X ω)),
      condDistrib U (fun ω => (D ω, X ω)) P p = condDistrib U X P p.2)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∀ᵐ p ∂(P.map fun ω => (D ω, X ω)),
      condQuantile (fun ω => h (D ω) (X ω) (U ω)) (fun ω => (D ω, X ω)) P τ p =
        h p.1 p.2 (condQuantile U X P τ p.2) := by
  have hDX : Measurable fun ω => (D ω, X ω) := hD.prodMk hX
  filter_upwards [condDistrib_comp_dep (P := P) hDX hU hh, h4] with p hp hp4
  have hmeas : Measurable (h p.1 p.2) := hh.comp (measurable_const.prodMk measurable_id)
  unfold condQuantile
  rw [hp, hp4]
  exact quantile_map_eq hmeas (h3 p.1 p.2) (h3l p.1 p.2) hτ0 hτ1

/-- **Theorem 24.5**, the treatment-effect step: if `C(x, ·)` is nondecreasing and
left-continuous (24.1.2), the quantile treatment effect is
`Q_τ(x) = Q_τ[C(X, U) | X = x] = C(x, Q_τ[U | X = x])` for `P_X`-almost every `x`. -/
theorem theorem_24_5_qte (hX : Measurable X) (hU : Measurable U) {C : E → ℝ → ℝ}
    (hCm : Measurable fun p : E × ℝ => C p.1 p.2) (h2 : ∀ x, Monotone (C x))
    (h2l : ∀ x u, ContinuousWithinAt (C x) (Set.Iio u) u) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∀ᵐ x ∂(P.map X), condQuantile (fun ω => C (X ω) (U ω)) X P τ x =
      C x (condQuantile U X P τ x) := by
  filter_upwards [condDistrib_comp_dep (P := P) hX hU hCm] with x hx
  have hmeas : Measurable (C x) := hCm.comp (measurable_const.prodMk measurable_id)
  unfold condQuantile
  rw [hx]
  exact quantile_map_eq hmeas (h2 x) (h2l x) hτ0 hτ1

omit [MeasurableSpace E] [MeasurableSpace T] in
/-- **Theorem 24.5** (Hansen, p. 804): **quantile causal effect.** Under Assumption 24.1, at
every `x` where the quantile regression function at `(d₁, x)` and `(d₀, x)` and the quantile
treatment effect at `x` are given by `theorem_24_5_qreg` and `theorem_24_5_qte` (almost every
`(d, x)`, resp. `x`), the quantile regression derivative equals the quantile treatment effect:
`D_τ(x) = q_τ(d₁, x) − q_τ(d₀, x) = Q_τ(x)`, where `C(x, u) = h(d₁, x, u) − h(d₀, x, u)`. -/
theorem theorem_24_5 {h : T → E → ℝ → ℝ} {d₁ d₀ : T} {x : E} {qU q₁ q₀ Qτ : ℝ}
    (hq₁ : q₁ = h d₁ x qU) (hq₀ : q₀ = h d₀ x qU) (hQ : Qτ = h d₁ x qU - h d₀ x qU) :
    q₁ - q₀ = Qτ := by
  rw [hq₁, hq₀, hQ]

/-- **Theorem 24.5**, assembled (Hansen, p. 804): under Assumption 24.1 (U real; `C(x, ·)`,
`h(d, x, ·)` nondecreasing and left-continuous; `D ⊥ U | X`), for almost every `x` and almost
every pair of treatment values at `x`, `q_τ(d₁, x) − q_τ(d₀, x) = Q_τ[C(X, U) | X = x]`, where
`C(x, u) = h(d₁, x, u) − h(d₀, x, u)`: the quantile regression derivative is the quantile
treatment effect. -/
theorem theorem_24_5_ae (hD : Measurable D) (hX : Measurable X) (hU : Measurable U)
    {h : T → E → ℝ → ℝ} (hh : Measurable fun p : (T × E) × ℝ => h p.1.1 p.1.2 p.2)
    (d₁ d₀ : T) (h2 : ∀ x, Monotone (fun u => h d₁ x u - h d₀ x u))
    (h2l : ∀ x u, ContinuousWithinAt (fun u => h d₁ x u - h d₀ x u) (Set.Iio u) u)
    (h3 : ∀ d x, Monotone (h d x)) (h3l : ∀ d x u, ContinuousWithinAt (h d x) (Set.Iio u) u)
    (h4 : ∀ᵐ p ∂(P.map fun ω => (D ω, X ω)),
      condDistrib U (fun ω => (D ω, X ω)) P p = condDistrib U X P p.2)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (∀ᵐ p ∂(P.map fun ω => (D ω, X ω)),
      condQuantile (fun ω => h (D ω) (X ω) (U ω)) (fun ω => (D ω, X ω)) P τ p =
        h p.1 p.2 (condQuantile U X P τ p.2)) ∧
    ∀ᵐ x ∂(P.map X), ∀ q₁ q₀ : ℝ, q₁ = h d₁ x (condQuantile U X P τ x) →
      q₀ = h d₀ x (condQuantile U X P τ x) →
      q₁ - q₀ = condQuantile (fun ω => h d₁ (X ω) (U ω) - h d₀ (X ω) (U ω)) X P τ x := by
  refine ⟨theorem_24_5_qreg hD hX hU hh h3 h3l h4 hτ0 hτ1, ?_⟩
  have hCm : Measurable fun p : E × ℝ => h d₁ p.1 p.2 - h d₀ p.1 p.2 :=
    (hh.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).sub
      (hh.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  filter_upwards [theorem_24_5_qte (P := P) hX hU (C := fun x u => h d₁ x u - h d₀ x u) hCm h2
    h2l hτ0 hτ1] with x hx q₁ q₀ hq₁ hq₀
  rw [hx]
  exact theorem_24_5 hq₁ hq₀ rfl

/-- **Exercise 24.12** (Hansen, p. 810): if `h(d₀, x, ·) = 0` (no response without treatment),
Assumption 24.1.3 is not needed: `h(d₁, x, ·) = C(x, ·)` is nondecreasing and left-continuous by
24.1.2 and `h(d₀, x, ·) = 0` trivially is, so the conclusion of Theorem 24.5 holds under 24.1.2
and 24.1.4 alone. -/
theorem exercise_24_12 {μ : Measure ℝ} [IsProbabilityMeasure μ] {h₁ h₀ : ℝ → ℝ}
    (hm₁ : Measurable h₁) (hzero : h₀ = 0) (hC : Monotone (h₁ - h₀))
    (hCl : ∀ u, ContinuousWithinAt (h₁ - h₀) (Set.Iio u) u) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) :
    quantile (cdf (μ.map (h₁ - h₀))) τ =
      quantile (cdf (μ.map h₁)) τ - quantile (cdf (μ.map h₀)) τ := by
  subst hzero
  have hC' : Monotone h₁ := fun a b hab => by simpa using hC hab
  have hCl' : ∀ u, ContinuousWithinAt h₁ (Set.Iio u) u := fun u => by simpa using hCl u
  exact causal_core hm₁ measurable_const hC hCl hC' hCl' (fun _ _ _ => le_rfl)
    (fun _ => continuousWithinAt_const) hτ0 hτ1

/-- **§24.12, random-coefficient representation** (Hansen, p. 804): if the conditional law
`F(· | x)` of `Y` has no atoms, `U = F(Y | x)` is uniform on `[0, 1]` whatever `x` is (so the
relative rank `U` is independent of `X`), and `q_U(x)` has the conditional law of `Y`:
`Y = q_U(X)` in law. -/
theorem random_coef_repr {μ : Measure ℝ} [IsProbabilityMeasure μ] (hatom : ∀ y, μ {y} = 0) :
    μ.map (cdf μ) = volume.restrict (Set.Icc 0 1) ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun u => quantile (cdf μ) u) = μ := by
  have hP := unifIcc_isProb
  refine ⟨(quantile_pit (X := id) (P := μ) ⟨aemeasurable_id, by simp⟩ hatom).map_eq, ?_⟩
  exact (quantile_inverse_pit (U := id) ⟨aemeasurable_id, by simp⟩ μ).map_eq

/-- §24.12 (Hansen, p. 804), the linear case: if `Q_u[Y | X = x] = x'β(u)` for every
`u ∈ (0, 1)`, then `Y = X'β_U` in law, with `U ~ U[0, 1]` independent of `X`. -/
theorem random_coef_repr_linear {k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (x : Fin k → ℝ) (β : ℝ → Fin k → ℝ) (hlin : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      quantile (cdf μ) u = x ⬝ᵥ β u) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun u => x ⬝ᵥ β u) = μ := by
  have hP := unifIcc_isProb
  have h := (quantile_inverse_pit (U := id) (P := volume.restrict (Set.Icc (0 : ℝ) 1))
    ⟨aemeasurable_id, by simp⟩ μ).map_eq
  rw [← h]
  refine Measure.map_congr ?_
  have hae : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0 : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 0 := by
      simp [ae_iff]
    have h1 : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 1 := by
      simp [ae_iff]
    filter_upwards [h0, h1] with u hu0 hu1 hu
    exact ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩
  filter_upwards [hae] with u hu
  exact (hlin u hu).symm

end Hansen.QuantileRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Covariance matrices of quantile regression (Hansen §§24.7–24.9, pp. 798–801)

Population matrices `Ω_τ = E[XX'ψ_τ²]`, `Q = E[XX']`, `Q_τ = E[XX' f_τ(0 | X)]`
(`omegaTau`, `qMat`, `qTau`, with the conditional density at zero a function `f₀` of `x`).

* **Correct specification** (p. 799, Exercise 24.11): if `Q_τ[Y | X] = X'β_τ` and `F(· | x)` has
  no atoms then `E[ψ_τ² | X = x] = τ(1 − τ)` (`psi_sq_integral`, `psi_sq_cond`) and
  `Ω_τ = τ(1 − τ)Q` (`exercise_24_11`).
* **Quantile independence** (24.19) (Exercise 24.10): `f_τ(0 | x) = f_τ(0)` gives
  `Q_τ = E[XX'] f_τ(0)` (`eq_24_19`), positive definite when `E[XX'] ≻ 0` and `f_τ(0) > 0`
  (`eq_24_19_posDef`); the weaker sufficient condition of p. 798 (`qTau_posDef_of_set`).
* The three levels `V_τ = Q_τ⁻¹Ω_τQ_τ⁻¹`, `V_τᶜ = τ(1 − τ)Q_τ⁻¹QQ_τ⁻¹`,
  `V_τ⁰ = τ(1 − τ)f_τ(0)⁻²Q⁻¹` (`vTau`, `vTau_correct`, `vTau_indep`), and the rescaling by `σ`
  (`vTau_indep_sigma`).
* Estimators (§24.8): `Q̂ = n⁻¹ Σ XᵢXᵢ'`, the uniform-kernel `Q̂_τ = (2nh)⁻¹ Σ XᵢXᵢ'1{|êᵢ| < h}`,
  which for `X = 1` is Chapter 19's kernel density estimator `f̂(0)` of the residuals with the
  rescaled rectangular kernel (`qHat_tau_scalar`), and `Ω̂_τ = n⁻¹ Σ XᵢXᵢ'ψ̂ᵢ²`. **Printed
  error** (p. 800): `Ω̂_τ` is printed with `1/h`; the printed matrix is `(n/h)Ω̂_τ`
  (`omegaHat_printed_eq`) and differs from the sample analogue of `Ω_τ` (`omegaHat_printed_false`).
  All are positive semidefinite (`omegaHat_posSemidef`, `qHatTau_posSemidef`).
* Clustering (§24.9): `Ω̂^cluster` (`omegaHatCluster`), positive semidefinite, and equal to `Ω̂_τ`
  with one observation per cluster (`omegaHatCluster_singletons`).
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Hansen.MEstimators (checkFn)
open Hansen.NonparametricRegression (fHat kernRescale rectKernel)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}

/-- Hansen, Theorem 24.4 (p. 798): `Ω_τ = E[XX'ψ_τ²]`, `ψ_τ = τ − 1{Y < X'β_τ}`. -/
noncomputable def omegaTau (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → Fin k → ℝ) (τ : ℝ)
    (β : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ∫ ω, X ω i * X ω j * psiTau τ (Y ω - X ω ⬝ᵥ β) ^ 2 ∂P

/-- Hansen, p. 799: `Q = E[XX']`. -/
noncomputable def qMat (P : Measure Ω) (X : Ω → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ∫ ω, X ω i * X ω j ∂P

/-- Hansen, (24.18), p. 798: `Q_τ = E[XX' f_τ(0 | X)]`, with `f₀(x) = f_τ(0 | x)`. -/
noncomputable def qTau (P : Measure Ω) (X : Ω → Fin k → ℝ) (f₀ : (Fin k → ℝ) → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ∫ ω, X ω i * X ω j * f₀ (X ω) ∂P

/-- Hansen, Theorem 24.4 (p. 798): the sandwich `V_τ = Q_τ⁻¹Ω_τQ_τ⁻¹`. -/
noncomputable def vTau (Qτ Ωτ : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Qτ⁻¹ * Ωτ * Qτ⁻¹

/-- `ψ_τ(y − θ)² = τ² + (1 − 2τ)1{y < θ}`. -/
theorem psiTau_sq (τ θ y : ℝ) :
    psiTau τ (y - θ) ^ 2 = τ ^ 2 + (1 - 2 * τ) * (Set.Iio θ).indicator (fun _ => (1 : ℝ)) y := by
  rw [psiTau_sub_eq]
  by_cases h : y < θ
  · simp only [Set.indicator, Set.mem_Iio, h, ↓reduceIte]
    ring
  · simp only [Set.indicator, Set.mem_Iio, h, ↓reduceIte]
    ring

/-- `E ψ_τ(Y − θ)² = τ² + (1 − 2τ)P(Y < θ)`. -/
theorem psi_sq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] (τ θ : ℝ) :
    ∫ y, psiTau τ (y - θ) ^ 2 ∂μ = τ ^ 2 + (1 - 2 * τ) * μ.real (Set.Iio θ) := by
  simp only [psiTau_sq]
  rw [integral_add (integrable_const _)
    (((integrable_const (1 : ℝ)).indicator measurableSet_Iio).const_mul _), integral_const,
    integral_const_mul, integral_indicator_const _ measurableSet_Iio]
  simp

/-- Hansen, p. 799: at the `τ`-quantile of a law without atoms, `E ψ_τ² = τ(1 − τ)`. -/
theorem psi_sq_cond {μ : Measure ℝ} [IsProbabilityMeasure μ] (hatom : ∀ y, μ {y} = 0)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∫ y, psiTau τ (y - Econometrics.SamplingDistributions.quantile (cdf μ) τ) ^ 2 ∂μ =
      τ * (1 - τ) := by
  rw [psi_sq_integral, quantile_Iio_eq hatom hτ0 hτ1]
  ring

/-- **Exercise 24.11** (Hansen, pp. 799, 810): under correct specification `Q_τ[Y | X] = X'β`
with `F(· | x)` continuous, `Ω_τ = E[XX'ψ_τ²] = τ(1 − τ)Q` (`E‖X‖² < ∞`). -/
theorem exercise_24_11 {Y : Ω → ℝ} {X : Ω → Fin k → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXX : ∀ i j, Integrable (fun ω => X ω i * X ω j) P) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {β : Fin k → ℝ} (hcorrect : ∀ᵐ x ∂(P.map X), condQuantile Y X P τ x = x ⬝ᵥ β)
    (hatom : ∀ᵐ x ∂(P.map X), ∀ y, condDistrib Y X P x {y} = 0) :
    omegaTau P Y X τ β = (τ * (1 - τ)) • qMat P X := by
  ext i j
  simp only [omegaTau, qMat, Matrix.smul_apply, smul_eq_mul]
  set f : (Fin k → ℝ) × ℝ → ℝ := fun p => p.1 i * p.1 j * psiTau τ (p.2 - p.1 ⬝ᵥ β) ^ 2 with hf
  have hlinm : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hfm : Measurable f :=
    (((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply j).comp
      measurable_fst)).mul (((measurable_psiTau τ).comp
        (measurable_snd.sub (hlinm.comp measurable_fst))).pow_const 2)
  have hfi : Integrable f (P.map fun ω => (X ω, Y ω)) := by
    rw [integrable_map_measure hfm.aestronglyMeasurable (hX.prodMk hY).aemeasurable]
    refine Integrable.mono' ((hXX i j).norm.const_mul ((|τ| + 1) ^ 2))
      (hfm.comp (hX.prodMk hY)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, hf, Real.norm_eq_abs, abs_mul]
    rw [mul_comm ((|τ| + 1) ^ 2), abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    unfold psiTau
    split_ifs
    · exact (abs_sub _ _).trans (by simp)
    · simp
  have h1 : ∫ ω, X ω i * X ω j * psiTau τ (Y ω - X ω ⬝ᵥ β) ^ 2 ∂P =
      ∫ x, ∫ y, f (x, y) ∂(condDistrib Y X P x) ∂(P.map X) := by
    rw [← Measure.integral_compProd (by rwa [compProd_map_condDistrib hX.aemeasurable
      hY.aemeasurable]), compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
      integral_map (hX.prodMk hY).aemeasurable hfm.aestronglyMeasurable]
  have h2 : ∫ x, ∫ y, f (x, y) ∂(condDistrib Y X P x) ∂(P.map X) =
      ∫ x, τ * (1 - τ) * (x i * x j) ∂(P.map X) := by
    refine integral_congr_ae ?_
    filter_upwards [hcorrect, hatom] with x hx hxa
    simp only [hf]
    rw [integral_const_mul, ← hx]
    unfold condQuantile
    rw [psi_sq_cond hxa hτ0 hτ1]
    ring
  have hm : Measurable fun a : Fin k → ℝ => a i * a j := by fun_prop
  rw [h1, h2, integral_const_mul, integral_map hX.aemeasurable hm.aestronglyMeasurable]

omit [IsProbabilityMeasure P] in
/-- **(24.19)**, Exercise 24.10 (Hansen, pp. 798, 810): under quantile independence
`f_τ(0 | x) = f_τ(0)` for all `x`, `Q_τ = E[XX'] f_τ(0)`. -/
theorem eq_24_19 (X : Ω → Fin k → ℝ) (c : ℝ) :
    qTau P X (fun _ => c) = c • qMat P X := by
  ext i j
  simp only [qTau, qMat, Matrix.smul_apply, smul_eq_mul, integral_mul_const]
  ring

omit [IsProbabilityMeasure P] in
/-- Hansen, p. 798: under quantile independence, (24.18) holds if `E[XX'] ≻ 0` and
`f_τ(0) > 0`. -/
theorem eq_24_19_posDef (X : Ω → Fin k → ℝ) {c : ℝ} (hc : 0 < c) (hQ : (qMat P X).PosDef) :
    (qTau P X (fun _ => c)).PosDef := by
  rw [eq_24_19]
  exact hQ.smul hc

omit [IsProbabilityMeasure P] in
/-- The quadratic form of `qTau`: for bounded measurable `g` and `E‖X‖² < ∞`,
`v'E[XX'g(X)]v = E[(X'v)²g(X)]` (and the integrand is integrable). -/
theorem qTau_quadForm {X : Ω → Fin k → ℝ} (hX : Measurable X)
    (hXX : ∀ i j, Integrable (fun ω => X ω i * X ω j) P) (v : Fin k → ℝ)
    {g : (Fin k → ℝ) → ℝ} (hg : Measurable g) (hB : ∃ B, ∀ x, |g x| ≤ B) :
    Integrable (fun ω => (X ω ⬝ᵥ v) ^ 2 * g (X ω)) P ∧
      v ⬝ᵥ (qTau P X g).mulVec v = ∫ ω, (X ω ⬝ᵥ v) ^ 2 * g (X ω) ∂P := by
  obtain ⟨B, hB⟩ := hB
  have hint : ∀ i j, Integrable (fun ω => v i * (X ω i * X ω j * g (X ω) * v j)) P := by
    intro i j
    refine Integrable.const_mul (Integrable.mul_const ?_ _) _
    refine Integrable.mono' ((hXX i j).norm.const_mul B)
      ((hXX i j).1.mul (hg.comp hX).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  have hpt : ∀ ω, (X ω ⬝ᵥ v) ^ 2 * g (X ω) =
      ∑ i, ∑ j, v i * (X ω i * X ω j * g (X ω) * v j) := by
    intro ω
    simp only [dotProduct]
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hI : Integrable (fun ω => ∑ i, ∑ j, v i * (X ω i * X ω j * g (X ω) * v j)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j
  simp only [hpt]
  refine ⟨hI, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [dotProduct, Matrix.mulVec, qTau]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_mul_const]

omit [IsProbabilityMeasure P] in
/-- Hansen, p. 798, the weaker sufficient condition for (24.18): if `f₀ ≥ 0`, `f₀ ≤ D`,
`f₀ ≥ c > 0` on a set `S` and `E[XX' 1{X ∈ S}] ≻ 0` (`E‖X‖² < ∞`), then `Q_τ ≻ 0`. -/
theorem qTau_posDef_of_set {X : Ω → Fin k → ℝ} (hX : Measurable X)
    (hXX : ∀ i j, Integrable (fun ω => X ω i * X ω j) P) {f₀ : (Fin k → ℝ) → ℝ}
    (hf₀ : Measurable f₀) {D : ℝ} (hfD : ∀ x, f₀ x ≤ D) (hf0 : ∀ x, 0 ≤ f₀ x) {S : Set (Fin k → ℝ)}
    (hS : MeasurableSet S) {c : ℝ} (hc : 0 < c) (hfc : ∀ x ∈ S, c ≤ f₀ x)
    (hQS : (qTau P X (S.indicator fun _ => 1)).PosDef) : (qTau P X f₀).PosDef := by
  have hsymm : (qTau P X f₀).IsHermitian := by
    ext i j
    simp only [qTau, Matrix.conjTranspose_apply, star_trivial]
    congr 1
    funext ω
    ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv => ?_
  simp only [star_trivial]
  have hquad := fun g hg hB => qTau_quadForm (P := P) hX hXX v (g := g) hg hB
  obtain ⟨hi1, he1⟩ := hquad f₀ hf₀ ⟨max D 0, fun x => by
    rw [abs_of_nonneg (hf0 x)]
    exact (hfD x).trans (le_max_left _ _)⟩
  obtain ⟨hi2, he2⟩ := hquad (S.indicator fun _ => 1) (measurable_const.indicator hS)
    ⟨1, fun x => by
      simp only [Set.indicator]
      split_ifs <;> simp⟩
  have hpos := hQS.dotProduct_mulVec_pos hv
  simp only [star_trivial] at hpos
  rw [he2] at hpos
  rw [he1]
  have hle : ∫ ω, c * ((X ω ⬝ᵥ v) ^ 2 * (S.indicator (fun _ => (1 : ℝ)) (X ω))) ∂P ≤
      ∫ ω, (X ω ⬝ᵥ v) ^ 2 * f₀ (X ω) ∂P := by
    refine integral_mono (hi2.const_mul c) hi1 fun ω => ?_
    simp only [Set.indicator]
    split_ifs with h
    · nlinarith [hfc _ h, sq_nonneg (X ω ⬝ᵥ v)]
    · simp only [mul_zero]
      exact mul_nonneg (sq_nonneg _) (hf0 _)
  rw [integral_const_mul] at hle
  nlinarith

/-! ### The three asymptotic covariance matrices -/

/-- Hansen, p. 799, correct specification: with `Ω_τ = τ(1 − τ)Q`,
`V_τ = V_τᶜ = τ(1 − τ)Q_τ⁻¹QQ_τ⁻¹`. -/
theorem vTau_correct (Qτ Q : Matrix (Fin k) (Fin k) ℝ) (τ : ℝ) :
    vTau Qτ ((τ * (1 - τ)) • Q) = (τ * (1 - τ)) • (Qτ⁻¹ * Q * Qτ⁻¹) := by
  simp only [vTau, Matrix.mul_smul, Matrix.smul_mul]

/-- Hansen, p. 799, quantile independence: with `Q_τ = f_τ(0)Q` (`f_τ(0) ≠ 0`, `Q` invertible)
and `Ω_τ = τ(1 − τ)Q`, `V_τ = V_τ⁰ = τ(1 − τ)f_τ(0)⁻²Q⁻¹`. -/
theorem vTau_indep (Q : Matrix (Fin k) (Fin k) ℝ) (hQ : IsUnit Q.det) {f : ℝ} (hf : f ≠ 0)
    (τ : ℝ) : vTau (f • Q) ((τ * (1 - τ)) • Q) = (τ * (1 - τ) / f ^ 2) • Q⁻¹ := by
  have hinv : (f • Q)⁻¹ = f⁻¹ • Q⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hQ, smul_smul,
      inv_mul_cancel₀ hf, one_smul]
  simp only [vTau, hinv, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  congr 1
  field_simp

/-- Hansen, p. 799: with `u = e/σ` and `g_τ(0) = σf_τ(0)`,
`V_τ⁰ = τ(1 − τ)g_τ(0)⁻²σ²Q⁻¹`, a scale multiple of the homoskedastic least-squares matrix
`σ²Q⁻¹`. -/
theorem vTau_indep_sigma (Q : Matrix (Fin k) (Fin k) ℝ) {f σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ) :
    (τ * (1 - τ) / f ^ 2) • Q⁻¹ = (τ * (1 - τ) / (σ * f) ^ 2) • (σ ^ 2 • Q⁻¹) := by
  rw [smul_smul]
  congr 1
  by_cases hf : f = 0
  · simp [hf]
  · field_simp

/-! ### Estimators (§24.8) and clustering (§24.9) -/

variable {n : ℕ}

/-- Hansen, p. 799: `Q̂ = n⁻¹ Σ XᵢXᵢ'`. -/
noncomputable def qHat (X : Fin n → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (n : ℝ)⁻¹ • ∑ i, Matrix.vecMulVec (X i) (X i)

/-- Hansen, p. 799: `Q̂_τ = (2nh)⁻¹ Σ XᵢXᵢ' 1{|êᵢ| < h}` (uniform kernel, bandwidth `h`). -/
noncomputable def qHatTau (X : Fin n → Fin k → ℝ) (e : Fin n → ℝ) (h : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (2 * n * h)⁻¹ • ∑ i, (if |e i| < h then (1 : ℝ) else 0) • Matrix.vecMulVec (X i) (X i)

/-- Hansen, p. 800 (corrected): `Ω̂_τ = n⁻¹ Σ XᵢXᵢ'ψ̂ᵢ²`. -/
noncomputable def omegaHat (X : Fin n → Fin k → ℝ) (ψ : Fin n → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (n : ℝ)⁻¹ • ∑ i, ψ i ^ 2 • Matrix.vecMulVec (X i) (X i)

/-- Hansen, p. 800, as printed: `Ω̂_τ = h⁻¹ Σ XᵢXᵢ'ψ̂ᵢ²`. -/
noncomputable def omegaHatPrinted (X : Fin n → Fin k → ℝ) (ψ : Fin n → ℝ) (h : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  h⁻¹ • ∑ i, ψ i ^ 2 • Matrix.vecMulVec (X i) (X i)

/-- **Printed error** (Hansen, p. 800): the printed `Ω̂_τ` is `(n/h)` times the sample analogue
`n⁻¹ Σ XᵢXᵢ'ψ̂ᵢ²` of `Ω_τ = E[XX'ψ_τ²]`; no bandwidth enters `Ω̂_τ`. -/
theorem omegaHat_printed_eq (X : Fin n → Fin k → ℝ) (ψ : Fin n → ℝ) {h : ℝ} (hn : n ≠ 0) :
    omegaHatPrinted X ψ h = ((n : ℝ) / h) • omegaHat X ψ := by
  simp only [omegaHatPrinted, omegaHat, smul_smul]
  congr 1
  field_simp

/-- **Printed error** (Hansen, p. 800): one observation `X = 1`, `ψ̂ = 1`, bandwidth `h = 1/2`:
the printed `Ω̂_τ` is `2`, the sample second moment `E_n[X²ψ̂²]` is `1`. -/
theorem omegaHat_printed_false :
    omegaHatPrinted (n := 1) (k := 1) (fun _ _ => 1) (fun _ => 1) (1 / 2) 0 0 = 2 ∧
      omegaHat (n := 1) (k := 1) (fun _ _ => 1) (fun _ => 1) 0 0 = 1 := by
  simp [omegaHatPrinted, omegaHat, Matrix.vecMulVec]

/-- `aa'` is positive semidefinite. -/
theorem psd_vecMulVec_self (a : Fin k → ℝ) : (Matrix.vecMulVec a a).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star a

/-- `Ω̂_τ` is positive semidefinite. -/
theorem omegaHat_posSemidef (X : Fin n → Fin k → ℝ) (ψ : Fin n → ℝ) :
    (omegaHat X ψ).PosSemidef := by
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  exact (psd_vecMulVec_self (X i)).smul (sq_nonneg _)

/-- `Q̂_τ` is positive semidefinite (`h > 0`). -/
theorem qHatTau_posSemidef (X : Fin n → Fin k → ℝ) (e : Fin n → ℝ) {h : ℝ} (hh : 0 < h) :
    (qHatTau X e h).PosSemidef := by
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.2 (by positivity))
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  refine (psd_vecMulVec_self (X i)).smul ?_
  split_ifs <;> norm_num

/-- Hansen, p. 799: with a single regressor `X = 1`, the uniform-kernel `Q̂_τ` is Chapter 19's
kernel density estimator (19.19) of the residuals at `0`, `f̂(0) = (nh)⁻¹ Σ K(êᵢ/h)`, with the
uniform kernel `K(u) = ½1{|u| < 1}` = the rectangular kernel of Table 19.1 rescaled by `√3`. -/
theorem qHat_tau_scalar (e : Fin n → ℝ) {h : ℝ} (hh : 0 < h) :
    qHatTau (k := 1) (fun _ _ => 1) e h 0 0 =
      fHat (kernRescale rectKernel (Real.sqrt 3)) e 0 h := by
  have hK : ∀ u : ℝ, kernRescale rectKernel (Real.sqrt 3) u = if |u| < 1 then 1 / 2 else 0 := by
    intro u
    have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
    simp only [kernRescale, rectKernel, Set.indicator, Set.mem_Ioo]
    have e1 : (-Real.sqrt 3 < Real.sqrt 3 * u ∧ Real.sqrt 3 * u < Real.sqrt 3) ↔ |u| < 1 := by
      rw [abs_lt]
      constructor
      · rintro ⟨a, b⟩
        constructor <;> nlinarith
      · rintro ⟨a, b⟩
        constructor <;> nlinarith
    by_cases hu : |u| < 1
    · simp only [e1, hu, ↓reduceIte]
      field_simp
    · simp only [e1, hu, ↓reduceIte, mul_zero]
  simp only [qHatTau, fHat, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, mul_one, sub_zero, hK]
  have he : ∀ i, (|e i / h| < 1) ↔ |e i| < h := by
    intro i
    rw [abs_div, abs_of_pos hh, div_lt_one hh]
  simp only [he]
  rw [div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · field_simp
  · simp

/-- Hansen, §24.9, p. 800: the cluster-robust `Ω̂^cluster = n⁻¹ Σ_g (Σ_{ℓ ∈ g} X_ℓψ̂_ℓ)(Σ_{ℓ ∈ g}
X_ℓψ̂_ℓ)'`, for clusters `g : Fin n → Fin G` (observation `i` lies in cluster `g i`). -/
noncomputable def omegaHatCluster {G : ℕ} (X : Fin n → Fin k → ℝ) (ψ : Fin n → ℝ)
    (g : Fin n → Fin G) : Matrix (Fin k) (Fin k) ℝ :=
  (n : ℝ)⁻¹ • ∑ c, Matrix.vecMulVec (∑ i ∈ Finset.univ.filter (fun i => g i = c), ψ i • X i)
    (∑ i ∈ Finset.univ.filter (fun i => g i = c), ψ i • X i)

/-- `Ω̂^cluster` is positive semidefinite. -/
theorem omegaHatCluster_posSemidef {G : ℕ} (X : Fin n → Fin k → ℝ) (ψ : Fin n → ℝ)
    (g : Fin n → Fin G) : (omegaHatCluster X ψ g).PosSemidef := by
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
  exact Matrix.posSemidef_sum _ fun c _ => psd_vecMulVec_self _

/-- Hansen, §24.9: with one observation per cluster (`g` a bijection), `Ω̂^cluster = Ω̂_τ`. -/
theorem omegaHatCluster_singletons (X : Fin n → Fin k → ℝ) (ψ : Fin n → ℝ)
    (g : Fin n ≃ Fin n) : omegaHatCluster X ψ g = omegaHat X ψ := by
  unfold omegaHatCluster omegaHat
  congr 1
  rw [← Equiv.sum_comp g]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : Finset.univ.filter (fun j => g j = g i) = {i} := by
    ext j
    simp [g.injective.eq_iff]
  rw [hf, Finset.sum_singleton, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul, sq]

end Hansen.QuantileRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency of quantile regression (Hansen, Theorem 24.3, p. 798, proof pp. 808–809)

Observations `Wᵢ = (Yᵢ, Xᵢ)` form a random sample (F4 `RandomSample`); the m-estimator criterion
`ρ(w, β) = ρ_τ(y − x'β)` (`qrRho`) has sample mean `Mₙ(β; τ)` (`mObjective_qrRho`, = §24.6's
`qrCrit`).

* **Theorem 24.3** (`theorem_24_3`), Hansen's route: Theorem 22.3 (Chapter 22's
  `theorem_22_3`) with a compact parameter space. Its conditions are checked here: continuity of
  `ρ`, the envelope `|ρ_τ(Y − X'β)| ≤ (|τ| + 1)(|Y| + C Σⱼ|Xⱼ|)` on the compact set
  (`qrRho_dominated`), and identification (`beta_tau_unique`).
* **Convexity route** (`theorem_24_3_convex`, F6 `prop_7_2_min`, the convexity lemma): no compact
  parameter space; `Mₙ` is convex (`mObjective_qrRho_convex`) and converges pointwise by the law
  of large numbers (F4 `theorem_6_2`), so a minimiser exists with probability approaching one and
  every minimiser is consistent.

**Departures** (corrections): the density conditions of Theorem 24.3 (`f_τ(e | x) ≤ D`) are
replaced by what the proof uses: no conditional atoms and a derivative `f_τ(0 | x)` (bounded)
of the conditional distribution function at the quantile, with `Q_τ ≻ 0` (24.18). Moments:
`E|Y| < ∞` and `E‖X‖² < ∞`, as printed.
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology
open Hansen.MEstimators (checkFn example_quantile_convex IsIdentifiedBy)
open Econometrics.ExtremumEstimators (mObjective IsMEstimatorMin prop_7_2_min)
open Econometrics.Asymptotics (RandomSample sampleMean theorem_6_2)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}

/-- Hansen, §24.6: the quantile-regression m-estimator criterion `ρ(w, β) = ρ_τ(y − x'β)` for
`w = (y, x)`. -/
noncomputable def qrRho (τ : ℝ) (w : ℝ × (Fin k → ℝ)) (b : Fin k → ℝ) : ℝ :=
  checkFn τ (w.1 - w.2 ⬝ᵥ b)

omit [MeasurableSpace Ω] in
/-- The m-estimator objective of `qrRho` is the sample criterion `Mₙ(β; τ)` of §24.6. -/
theorem mObjective_qrRho (τ : ℝ) (W : ℕ → Ω → ℝ × (Fin k → ℝ)) (n : ℕ) (ω : Ω)
    (b : Fin k → ℝ) :
    mObjective (qrRho τ) W n ω b = qrCrit τ (fun i : Fin n => (W i ω).1)
      (fun i : Fin n => (W i ω).2) b := by
  simp only [mObjective, qrCrit, qrRho]
  rw [Finset.sum_range (fun i => checkFn τ ((W i ω).1 - (W i ω).2 ⬝ᵥ b))]

/-- `ρ(w, ·)` is continuous. -/
theorem continuous_qrRho (τ : ℝ) (w : ℝ × (Fin k → ℝ)) : Continuous (qrRho τ w) := by
  unfold qrRho
  exact (continuous_checkFn τ).comp (continuous_const.sub (by fun_prop))

/-- `ρ(·, β)` is measurable. -/
theorem measurable_qrRho (τ : ℝ) (b : Fin k → ℝ) :
    Measurable fun w : ℝ × (Fin k → ℝ) => qrRho τ w b := by
  unfold qrRho
  exact (continuous_checkFn τ).measurable.comp (measurable_fst.sub
    (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_snd).mul_const _))

/-- Hansen, proof of Theorem 24.3 (p. 808), condition 3: on a parameter set with `|βⱼ| ≤ C`,
`|ρ_τ(Y − X'β)| ≤ (|τ| + 1)(|Y| + C Σⱼ |Xⱼ|)`. -/
theorem qrRho_dominated (τ : ℝ) {C : ℝ} (w : ℝ × (Fin k → ℝ)) (b : Fin k → ℝ)
    (hb : ∀ j, |b j| ≤ C) :
    |qrRho τ w b| ≤ (|τ| + 1) * (|w.1| + C * ∑ j, |w.2 j|) := by
  unfold qrRho
  refine (abs_checkFn_le τ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)

omit [MeasurableSpace Ω] in
/-- `Mₙ(·; τ)` is convex. -/
theorem mObjective_qrRho_convex (τ : ℝ) (W : ℕ → Ω → ℝ × (Fin k → ℝ)) (n : ℕ) (ω : Ω) :
    ConvexOn ℝ Set.univ (mObjective (qrRho τ) W n ω) := by
  have e : mObjective (qrRho τ) W n ω = qrCrit τ (fun i : Fin n => (W i ω).1)
      (fun i : Fin n => (W i ω).2) := funext (mObjective_qrRho τ W n ω)
  rw [e]
  exact qrCrit_convex τ _ _

/-- **Theorem 24.3** (Hansen, p. 798): **consistency of the quantile regression estimator.**
Let `(Yᵢ, Xᵢ)` be i.i.d. with `E|Y| < ∞` and `E‖X‖² < ∞`, let `β_τ` be the best linear quantile
predictor (24.16) (a minimiser of `E ρ_τ(Y − X'b)`), let the conditional law of `Y` given `X`
have no atoms and a distribution function with bounded derivative `f_τ(0 | x)` at `x'β_τ`, and let
(24.18) `Q_τ = E[XX'f_τ(0 | X)] ≻ 0` hold. If the parameter space `B ∋ β_τ` is compact, every
quantile regression estimator `β̂_τ` (a minimiser of `Mₙ(·; τ)` over `B`) satisfies
`β̂_τ →p β_τ`. (Proof: Theorem 22.3, as in Hansen.) -/
theorem theorem_24_3 {W : ℕ → Ω → ℝ × (Fin k → ℝ)} (hW : RandomSample P W)
    (hY1 : Integrable (fun ω => (W 0 ω).1) P) (hX2 : ∀ j, MemLp (fun ω => (W 0 ω).2 j) 2 P)
    (τ : ℝ) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, checkFn τ ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ b) ∂P) Set.univ β)
    (hatom : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2),
      ∀ y, condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x {y} = 0)
    {f₀ : (Fin k → ℝ) → ℝ} (hf₀m : Measurable f₀) {D : ℝ} (hf₀b : ∀ x, |f₀ x| ≤ D)
    (hderiv : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), HasDerivAt
      (cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x)) (f₀ x) (x ⬝ᵥ β))
    (hQ : (qTau P (fun ω => (W 0 ω).2) f₀).PosDef) {B : Set (Fin k → ℝ)} (hB : IsCompact B)
    (hβB : β ∈ B) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : IsMEstimatorMin (mObjective (qrRho τ) W) B θh) :
    TendstoInMeasure P θh atTop (fun _ => β) := by
  have hW0 := hW.measurable 0
  have hYm : Measurable fun ω => (W 0 ω).1 := measurable_fst.comp hW0
  have hXm : Measurable fun ω => (W 0 ω).2 := measurable_snd.comp hW0
  have hXi : ∀ j, Integrable (fun ω => (W 0 ω).2 j) P := fun j =>
    (hX2 j).integrable one_le_two
  have hXX : ∀ i j, Integrable (fun ω => (W 0 ω).2 i * (W 0 ω).2 j) P := fun i j =>
    (hX2 i).integrable_mul (hX2 j)
  obtain ⟨C, hC⟩ := hB.isBounded.exists_norm_le
  have hbC : ∀ b ∈ B, ∀ j, |b j| ≤ C := fun b hb j =>
    (norm_le_pi_norm b j).trans (hC b hb)
  set G : ℝ × (Fin k → ℝ) → ℝ := fun w => (|τ| + 1) * (|w.1| + C * ∑ j, |w.2 j|) with hG
  have hGi : Integrable (fun ω => G (W 0 ω)) P :=
    (hY1.abs.add ((integrable_finsetSum _ fun j _ => (hXi j).abs).const_mul C)).const_mul _
  have hid : IsIdentifiedBy (fun θ => ∫ ω, qrRho τ (W 0 ω) θ ∂P) B β :=
    ⟨hβB, fun θ _ hne => beta_tau_unique hXm hYm hY1 hXi hXX τ hmin hatom hf₀m hf₀b hderiv hQ
      θ hne⟩
  exact Hansen.MEstimators.theorem_22_3 hW
    (Eventually.of_forall fun w => (continuous_qrRho τ w).continuousOn) hGi
    (fun w θ hθ => qrRho_dominated τ w θ (hbC θ hθ)) hB (fun θ _ => measurable_qrRho τ θ) hid
    hθh

/-- **Theorem 24.3 by the convexity lemma** (Hansen §24.7 route; F6 `prop_7_2_min`): under the
assumptions of `theorem_24_3` but with no compact parameter space (`β ∈ ℝᵏ`), a minimiser of
`Mₙ(·; τ)` exists with probability approaching one, and every estimator that minimises
`Mₙ(·; τ)` whenever a minimiser exists is consistent for `β_τ`. -/
theorem theorem_24_3_convex {W : ℕ → Ω → ℝ × (Fin k → ℝ)} (hW : RandomSample P W)
    (hY1 : Integrable (fun ω => (W 0 ω).1) P) (hX2 : ∀ j, MemLp (fun ω => (W 0 ω).2 j) 2 P)
    (τ : ℝ) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, checkFn τ ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ b) ∂P) Set.univ β)
    (hatom : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2),
      ∀ y, condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x {y} = 0)
    {f₀ : (Fin k → ℝ) → ℝ} (hf₀m : Measurable f₀) {D : ℝ} (hf₀b : ∀ x, |f₀ x| ≤ D)
    (hderiv : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), HasDerivAt
      (cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x)) (f₀ x) (x ⬝ᵥ β))
    (hQ : (qTau P (fun ω => (W 0 ω).2) f₀).PosDef) :
    Tendsto (fun n => P {ω | ¬ ∃ θ ∈ Set.univ, IsMinOn (mObjective (qrRho τ) W n ω) Set.univ θ})
      atTop (𝓝 0) ∧
    ∀ θh : ℕ → Ω → (Fin k → ℝ), (∀ n ω, (∃ θ ∈ Set.univ,
        IsMinOn (mObjective (qrRho τ) W n ω) Set.univ θ) →
        θh n ω ∈ Set.univ ∧ IsMinOn (mObjective (qrRho τ) W n ω) Set.univ (θh n ω)) →
      TendstoInMeasure P θh atTop (fun _ => β) := by
  have hW0 := hW.measurable 0
  have hYm : Measurable fun ω => (W 0 ω).1 := measurable_fst.comp hW0
  have hXm : Measurable fun ω => (W 0 ω).2 := measurable_snd.comp hW0
  have hXi : ∀ j, Integrable (fun ω => (W 0 ω).2 j) P := fun j =>
    (hX2 j).integrable one_le_two
  have hXX : ∀ i j, Integrable (fun ω => (W 0 ω).2 i * (W 0 ω).2 j) P := fun i j =>
    (hX2 i).integrable_mul (hX2 j)
  refine prop_7_2_min convex_univ (by simp) (fun n ω => mObjective_qrRho_convex τ W n ω)
    (fun n θ _ => ?_) (S₀ := fun θ => ∫ ω, qrRho τ (W 0 ω) θ ∂P) (θ₀ := β)
    (fun θ _ hne => beta_tau_unique hXm hYm hY1 hXi hXX τ hmin hatom hf₀m hf₀b hderiv hQ
      θ hne) (fun θ _ => ?_)
  · simp only [mObjective]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (measurable_qrRho τ θ).comp (hW.measurable i))
  · have hint : Integrable (fun ω => qrRho τ (W 0 ω) θ) P :=
      integrable_check_lin hXm hYm hY1 hXi τ θ
    have h := (theorem_6_2 hW (measurable_qrRho τ θ) hint).1
    have e : sampleMean (fun i ω => qrRho τ (W i ω) θ) =
        fun n ω => mObjective (qrRho τ) W n ω θ := by
      funext n ω
      simp [sampleMean, mObjective, smul_eq_mul]
    rwa [e] at h

end Hansen.QuantileRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic normality of quantile regression (Hansen, Theorem 24.4, p. 798)

Hansen proves Theorem 24.4 through Theorem 22.6 (stochastic equicontinuity for a discontinuous
score), which is deferred (proposal decision 6). Here the theorem is proved by the convexity
route (Pollard 1991; Hjort and Pollard 1993), with F6's convexity lemma. With
`eᵢ = Yᵢ − Xᵢ'β_τ` and Knight's remainder `r` (`knightR`):

* `Rₙ(u) = Σ_{i<n} r(eᵢ, Xᵢ'u/√n)` (`knightSum`) is convex in `u` (`knightSum_convex`) and
  `Rₙ(u) − u'Wₙ = n(Mₙ(β_τ + u/√n) − Mₙ(β_τ))` with `Wₙ = n^{-1/2} Σ Xᵢψ_τ(eᵢ)`
  (`knightSum_identity`), so `√n(β̂_τ − β_τ)` minimises `Rₙ(u) − u'Wₙ`;
* `E Rₙ(u) → ½u'Q_τu` (`knight_mean_tendsto`, the Hessian (24.22) through L'Hôpital and
  dominated convergence) and `Var Rₙ(u) → 0` (`knight_sq_tendsto`), so `Rₙ(u) →p ½u'Q_τu`
  (`knightSum_tendsto`), uniformly on compacts by the convexity lemma;
* `Wₙ →d N(0, Ω_τ)` by the CLT (F4 `theorem_6_3`) and the first-order condition (`wn_clt`);
* the argmin lemma (`argmin_close`) gives `√n(β̂_τ − β_τ) − Q_τ⁻¹Wₙ →p 0` (`theorem_24_4_bahadur`),
  hence **Theorem 24.4** (`theorem_24_4`): `√n(β̂_τ − β_τ) →d N(0, Q_τ⁻¹Ω_τQ_τ⁻¹)`.

Assumptions (corrections 9): i.i.d. `(Yᵢ, Xᵢ)`, `E|Y| < ∞`, `E‖X‖² < ∞`; `β_τ` the best linear
quantile predictor; the conditional distribution function `F(· | x)` of `Y` is `D`-Lipschitz (a
conditional density bounded by `D`) and differentiable at `x'β_τ` with derivative `f_τ(0 | x)`
(continuity of the density at `0`), `|f_τ(0 | x)| ≤ D`; `Q_τ ≻ 0`. The estimator minimises
`Mₙ(·; τ)` over `ℝᵏ` (`β_τ` interior) and is measurable.
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Hansen.MEstimators (checkFn)
open Econometrics.ExtremumEstimators (mObjective convexity_lemma_convex UnifTendstoInProb)
open Econometrics.Asymptotics (RandomSample sampleMean theorem_6_3 covMat IsOpOne
  stochorder_isOpOne_of_tendstoInDistribution mulVecE lemma_2_4_c_gaussian PlimMat
  modes_tendstoInMeasure_comp_lipschitz clt_integral_euclidean_apply
  slutsky_norm_le_sum_abs_euclidean clt_covMat_posSemidef)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}

/-- Hansen, proof of Theorem 24.4 (convexity route): `Rₙ(u) = Σ_{i<n} r(eᵢ, Xᵢ'u/√n)`,
`eᵢ = Yᵢ − Xᵢ'β`. -/
noncomputable def knightSum (τ : ℝ) (W : ℕ → Ω → ℝ × (Fin k → ℝ)) (β : Fin k → ℝ) (n : ℕ)
    (ω : Ω) (u : Fin k → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, knightR τ ((W i ω).1 - (W i ω).2 ⬝ᵥ β) ((W i ω).2 ⬝ᵥ u / Real.sqrt n)

/-- The score `Xψ_τ(Y − X'β)` as a vector of `ℝᵏ` with the Euclidean norm. -/
noncomputable def scoreVec (τ : ℝ) (β : Fin k → ℝ) (w : ℝ × (Fin k → ℝ)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (psiTau τ (w.1 - w.2 ⬝ᵥ β) • w.2)

omit [MeasurableSpace Ω] in
/-- `Rₙ` is convex in `u`. -/
theorem knightSum_convex (τ : ℝ) (W : ℕ → Ω → ℝ × (Fin k → ℝ)) (β : Fin k → ℝ) (n : ℕ)
    (ω : Ω) : ConvexOn ℝ Set.univ (knightSum τ W β n ω) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  simp only [knightSum, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : (W i ω).2 ⬝ᵥ (s • a + t • b) / Real.sqrt n =
      s * ((W i ω).2 ⬝ᵥ a / Real.sqrt n) + t * ((W i ω).2 ⬝ᵥ b / Real.sqrt n) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [e]
  exact (knightR_convex τ _).2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst

/-- The measurability of `w ↦ r(y − x'β, x'u/√n)`. -/
theorem measurable_knight_term (τ : ℝ) (β u : Fin k → ℝ) (c : ℝ) :
    Measurable fun w : ℝ × (Fin k → ℝ) => knightR τ (w.1 - w.2 ⬝ᵥ β) (w.2 ⬝ᵥ u / c) := by
  have hl : ∀ v : Fin k → ℝ, Measurable fun x : Fin k → ℝ => x ⬝ᵥ v := fun v =>
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  exact (measurable_knightR τ).comp ((measurable_fst.sub ((hl β).comp measurable_snd)).prodMk
    (((hl u).comp measurable_snd).div_const c))

/-- `|r(e, x'u/√n)| ≤ |x'u|`. -/
theorem abs_knight_term_le (τ e a : ℝ) (n : ℕ) : |knightR τ e (a / Real.sqrt n)| ≤ |a| := by
  rw [abs_of_nonneg (knightR_nonneg _ _ _)]
  refine (knightR_le τ e _).trans ?_
  have h1 : |a / Real.sqrt n| ≤ |a| := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · rw [abs_div, abs_of_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))]
      exact div_le_self (abs_nonneg a) (Real.one_le_sqrt.2 (by exact_mod_cast hn))
  split_ifs <;> nlinarith [abs_nonneg (a / Real.sqrt n)]

/-- A `D`-Lipschitz distribution function has no atoms. -/
theorem noatom_of_lipschitz {μ : Measure ℝ} [IsProbabilityMeasure μ] {D : ℝ}
    (hlip : ∀ a b, |cdf μ a - cdf μ b| ≤ D * |a - b|) (y : ℝ) : μ {y} = 0 := by
  have hc : ContinuousAt (cdf μ) y := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (|D| + 1), by positivity, fun x hx => ?_⟩
    rw [Real.dist_eq] at hx ⊢
    calc |cdf μ x - cdf μ y| ≤ D * |x - y| := hlip x y
      _ ≤ (|D| + 1) * |x - y| := mul_le_mul_of_nonneg_right
          ((le_abs_self D).trans (by linarith)) (abs_nonneg _)
      _ < (|D| + 1) * (ε / (|D| + 1)) := mul_lt_mul_of_pos_left hx (by positivity)
      _ = ε := by field_simp
  have hl := (cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim.1 hc
  rw [(cdf μ).rightLim_eq] at hl
  have h := (cdf μ).measure_singleton y
  rw [measure_cdf, hl, sub_self, ENNReal.ofReal_zero] at h
  exact h

variable {W : ℕ → Ω → ℝ × (Fin k → ℝ)}

omit [IsProbabilityMeasure P] in
/-- `X'u ∈ L²` when every coordinate of `X` is. -/
theorem memLp_dot {X : Ω → Fin k → ℝ} (hX2 : ∀ j, MemLp (fun ω => X ω j) 2 P)
    (u : Fin k → ℝ) : MemLp (fun ω => X ω ⬝ᵥ u) 2 P := by
  simp only [dotProduct]
  exact memLp_finsetSum _ fun j _ => (hX2 j).mul_const (u j)

/-- **The mean of `Rₙ(u)`** (the Hessian (24.22) at `β_τ`, p. 808):
`n E r(e, X'u/√n) → ½u'Q_τu`. -/
theorem knight_mean_tendsto (hW : RandomSample P W) (hY1 : Integrable (fun ω => (W 0 ω).1) P)
    (hX2 : ∀ j, MemLp (fun ω => (W 0 ω).2 j) 2 P) (τ : ℝ) (β : Fin k → ℝ)
    {f₀ : (Fin k → ℝ) → ℝ} (hf₀m : Measurable f₀) {D : ℝ} (hf₀b : ∀ x, |f₀ x| ≤ D)
    (hlip : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), ∀ a b,
      |cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) a -
        cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) b| ≤ D * |a - b|)
    (hderiv : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), HasDerivAt
      (cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x)) (f₀ x) (x ⬝ᵥ β))
    (u : Fin k → ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, knightR τ ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ β)
      ((W 0 ω).2 ⬝ᵥ u / Real.sqrt n) ∂P) atTop
      (𝓝 (1 / 2 * (u ⬝ᵥ (qTau P (fun ω => (W 0 ω).2) f₀).mulVec u))) := by
  set X0 : Ω → Fin k → ℝ := fun ω => (W 0 ω).2 with hX0
  set Y0 : Ω → ℝ := fun ω => (W 0 ω).1 with hY0
  set κ := condDistrib Y0 X0 P with hκ
  have hW0 := hW.measurable 0
  have hXm : Measurable X0 := measurable_snd.comp hW0
  have hYm : Measurable Y0 := measurable_fst.comp hW0
  have hXX : ∀ i j, Integrable (fun ω => X0 ω i * X0 ω j) P := fun i j =>
    (hX2 i).integrable_mul (hX2 j)
  have hD : 0 ≤ D := (abs_nonneg _).trans (hf₀b 0)
  have hlu : Measurable fun x : Fin k → ℝ => x ⬝ᵥ u :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hXu := memLp_dot hX2 u
  have hXu2 : Integrable (fun ω => (X0 ω ⬝ᵥ u) ^ 2) P := hXu.integrable_sq
  -- the inner conditional integrals
  set inner : ℕ → (Fin k → ℝ) → ℝ := fun n x =>
    ∫ y, knightR τ (y - x ⬝ᵥ β) (x ⬝ᵥ u / Real.sqrt n) ∂(κ x) with hinner
  have hiter : ∀ n : ℕ, ∫ ω, knightR τ (Y0 ω - X0 ω ⬝ᵥ β) (X0 ω ⬝ᵥ u / Real.sqrt n) ∂P =
      ∫ x, inner n x ∂(P.map X0) ∧ Integrable (inner n) (P.map X0) := by
    intro n
    have hfm : Measurable fun p : (Fin k → ℝ) × ℝ =>
        knightR τ (p.2 - p.1 ⬝ᵥ β) (p.1 ⬝ᵥ u / Real.sqrt n) :=
      (measurable_knight_term τ β u (Real.sqrt n)).comp (measurable_snd.prodMk measurable_fst)
    have hfi : Integrable (fun ω => knightR τ (Y0 ω - X0 ω ⬝ᵥ β) (X0 ω ⬝ᵥ u / Real.sqrt n)) P :=
      Integrable.mono' (hXu.integrable one_le_two).norm
        ((hfm.comp (hXm.prodMk hYm)).aestronglyMeasurable)
        (Eventually.of_forall fun ω => by
          simpa [Real.norm_eq_abs] using abs_knight_term_le τ _ (X0 ω ⬝ᵥ u) n)
    exact cond_iterated hXm hYm hfm hfi
  have hlim : Tendsto (fun n : ℕ => ∫ x, (n : ℝ) * inner n x ∂(P.map X0)) atTop
      (𝓝 (∫ x, (x ⬝ᵥ u) ^ 2 * f₀ x / 2 ∂(P.map X0))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => D * (x ⬝ᵥ u) ^ 2)
      (fun n => ((hiter n).2.const_mul _).aestronglyMeasurable) ?_ ?_ ?_
    · have hm : Measurable fun x : Fin k → ℝ => D * (x ⬝ᵥ u) ^ 2 :=
        (hlu.pow_const 2).const_mul D
      exact (integrable_map_measure hm.aestronglyMeasurable hXm.aemeasurable).2
        (hXu2.const_mul D)
    · intro n
      filter_upwards [hlip, condDistrib_integrable_id hXm hYm hY1] with x hx hxi
      have hb := knightR_integral_le hxi τ (noatom_of_lipschitz hx) hx (x ⬝ᵥ β)
        (x ⬝ᵥ u / Real.sqrt n)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hb.1)]
      have hsq : (n : ℝ) * (x ⬝ᵥ u / Real.sqrt n) ^ 2 ≤ (x ⬝ᵥ u) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simp [sq_nonneg]
        · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          rw [div_pow, Real.sq_sqrt hn'.le]
          field_simp
          exact le_refl _
      calc (n : ℝ) * inner n x ≤ (n : ℝ) * (D * (x ⬝ᵥ u / Real.sqrt n) ^ 2) :=
            mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg n)
        _ = D * ((n : ℝ) * (x ⬝ᵥ u / Real.sqrt n) ^ 2) := by ring
        _ ≤ D * (x ⬝ᵥ u) ^ 2 := mul_le_mul_of_nonneg_left hsq hD
    · filter_upwards [hlip, hderiv, condDistrib_integrable_id hXm hYm hY1] with x hx hxd hxi
      exact knightR_integral_seq hxi τ (noatom_of_lipschitz hx) hx hxd (x ⬝ᵥ u)
  have hval : ∫ x, (x ⬝ᵥ u) ^ 2 * f₀ x / 2 ∂(P.map X0) =
      1 / 2 * (u ⬝ᵥ (qTau P X0 f₀).mulVec u) := by
    have hm2 : Measurable fun x : Fin k → ℝ => (x ⬝ᵥ u) ^ 2 * f₀ x / 2 :=
      ((hlu.pow_const 2).mul hf₀m).div_const 2
    rw [integral_map hXm.aemeasurable hm2.aestronglyMeasurable,
      (qTau_quadForm (P := P) hXm hXX u hf₀m ⟨D, hf₀b⟩).2]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  rw [hval] at hlim
  refine hlim.congr fun n => ?_
  rw [(hiter n).1, integral_const_mul]

omit [IsProbabilityMeasure P] in
/-- **The variance of `Rₙ(u)` vanishes**: `n E[r(e, X'u/√n)²] → 0` when `P(e = 0) = 0`
(`E‖X‖² < ∞`). -/
theorem knight_sq_tendsto {X : Ω → Fin k → ℝ} {Y : Ω → ℝ} (hXm : Measurable X)
    (hYm : Measurable Y) (hX2 : ∀ j, MemLp (fun ω => X ω j) 2 P) (τ : ℝ) (β u : Fin k → ℝ)
    (hatom_e : P {ω | Y ω - X ω ⬝ᵥ β = 0} = 0) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, knightR τ (Y ω - X ω ⬝ᵥ β)
      (X ω ⬝ᵥ u / Real.sqrt n) ^ 2 ∂P) atTop (𝓝 0) := by
  have hlu : Measurable fun x : Fin k → ℝ => x ⬝ᵥ u :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hlb : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hXu2 : Integrable (fun ω => (X ω ⬝ᵥ u) ^ 2) P := (memLp_dot hX2 u).integrable_sq
  set e : Ω → ℝ := fun ω => Y ω - X ω ⬝ᵥ β with he
  have hem : Measurable e := hYm.sub (hlb.comp hXm)
  set h : ℕ → Ω → ℝ := fun n ω =>
    (X ω ⬝ᵥ u) ^ 2 * (if |e ω| ≤ |X ω ⬝ᵥ u / Real.sqrt n| then 1 else 0) with hh
  have hhm : ∀ n, Measurable (h n) := fun n =>
    ((hlu.comp hXm).pow_const 2).mul (Measurable.ite (measurableSet_le
      (continuous_abs.measurable.comp hem)
      (continuous_abs.measurable.comp ((hlu.comp hXm).div_const _))) measurable_const
      measurable_const)
  have hhb : ∀ n ω, ‖h n ω‖ ≤ (X ω ⬝ᵥ u) ^ 2 := by
    intro n ω
    simp only [hh]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num))]
    split_ifs
    · simp
    · simp [sq_nonneg]
  have hhi : ∀ n, Integrable (h n) P := fun n =>
    hXu2.mono' (hhm n).aestronglyMeasurable (Eventually.of_forall (hhb n))
  have hlim : Tendsto (fun n => ∫ ω, h n ω ∂P) atTop (𝓝 (∫ _ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => (X ω ⬝ᵥ u) ^ 2)
      (fun n => (hhm n).aestronglyMeasurable) hXu2 (fun n => Eventually.of_forall (hhb n)) ?_
    have hae : ∀ᵐ ω ∂P, e ω ≠ 0 := by
      rw [ae_iff]
      simpa [he] using hatom_e
    filter_upwards [hae] with ω hω
    have hs : Tendsto (fun n : ℕ => |X ω ⬝ᵥ u / Real.sqrt n|) atTop (𝓝 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (X ω ⬝ᵥ u)
      have := h0.abs
      simpa [div_eq_mul_inv] using this
    have hev : ∀ᶠ n : ℕ in atTop, |X ω ⬝ᵥ u / Real.sqrt n| < |e ω| :=
      hs.eventually (Iio_mem_nhds (abs_pos.2 hω))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    simp only [hh, not_le.2 hn, ↓reduceIte, mul_zero]
  simp only [integral_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => ?_)
    (fun n => ?_)
  · exact mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun ω => sq_nonneg _)
  · rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) (hhi n)
      (Eventually.of_forall fun ω => ?_)
    · exact mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    · simp only [hh]
      have h1 := knightR_le τ (e ω) (X ω ⬝ᵥ u / Real.sqrt n)
      have h0 := knightR_nonneg τ (e ω) (X ω ⬝ᵥ u / Real.sqrt n)
      have hsq : (n : ℝ) * (X ω ⬝ᵥ u / Real.sqrt n) ^ 2 ≤ (X ω ⬝ᵥ u) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simp [sq_nonneg]
        · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          rw [div_pow, Real.sq_sqrt hn'.le]
          field_simp
          exact le_refl _
      rw [show Y ω - X ω ⬝ᵥ β = e ω from rfl]
      by_cases hc : |e ω| ≤ |X ω ⬝ᵥ u / Real.sqrt n|
      · simp only [hc, ↓reduceIte, mul_one] at h1 ⊢
        have : knightR τ (e ω) (X ω ⬝ᵥ u / Real.sqrt n) ^ 2 ≤
            (X ω ⬝ᵥ u / Real.sqrt n) ^ 2 := by
          rw [← sq_abs (X ω ⬝ᵥ u / Real.sqrt n)]
          exact pow_le_pow_left₀ h0 h1 2
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      · simp only [hc, ↓reduceIte, mul_zero] at h1 ⊢
        have : knightR τ (e ω) (X ω ⬝ᵥ u / Real.sqrt n) = 0 := le_antisymm h1 h0
        rw [this]
        simp

/-- **`Rₙ(u) →p ½u'Q_τu`** for every `u` (mean `knight_mean_tendsto`, variance
`knight_sq_tendsto`, Chebyshev's inequality). -/
theorem knightSum_tendsto (hW : RandomSample P W) (hY1 : Integrable (fun ω => (W 0 ω).1) P)
    (hX2 : ∀ j, MemLp (fun ω => (W 0 ω).2 j) 2 P) (τ : ℝ) (β : Fin k → ℝ)
    {f₀ : (Fin k → ℝ) → ℝ} (hf₀m : Measurable f₀) {D : ℝ} (hf₀b : ∀ x, |f₀ x| ≤ D)
    (hlip : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), ∀ a b,
      |cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) a -
        cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) b| ≤ D * |a - b|)
    (hderiv : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), HasDerivAt
      (cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x)) (f₀ x) (x ⬝ᵥ β))
    (u : Fin k → ℝ) :
    TendstoInMeasure P (fun n ω => knightSum τ W β n ω u) atTop
      (fun _ => 1 / 2 * (u ⬝ᵥ (qTau P (fun ω => (W 0 ω).2) f₀).mulVec u)) := by
  set c := 1 / 2 * (u ⬝ᵥ (qTau P (fun ω => (W 0 ω).2) f₀).mulVec u) with hc
  have hW0 := hW.measurable 0
  have hXm : Measurable fun ω => (W 0 ω).2 := measurable_snd.comp hW0
  have hYm : Measurable fun ω => (W 0 ω).1 := measurable_fst.comp hW0
  have hlu : Measurable fun x : Fin k → ℝ => x ⬝ᵥ u :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hlb : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  set G : ℕ → ℝ × (Fin k → ℝ) → ℝ := fun n w =>
    knightR τ (w.1 - w.2 ⬝ᵥ β) (w.2 ⬝ᵥ u / Real.sqrt n) with hG
  have hGm : ∀ n, Measurable (G n) := fun n => measurable_knight_term τ β u _
  have hS : ∀ n ω, knightSum τ W β n ω u = ∑ i ∈ Finset.range n, G n (W i ω) :=
    fun n ω => rfl
  have hXu0 : MemLp (fun ω => (W 0 ω).2 ⬝ᵥ u) 2 P := memLp_dot hX2 u
  have hmem : ∀ n i, MemLp (fun ω => G n (W i ω)) 2 P := by
    intro n i
    have hid := (hW.identDistrib i).comp (hlu.comp measurable_snd)
    have hXui : MemLp (fun ω => (W i ω).2 ⬝ᵥ u) 2 P := hid.symm.memLp_snd hXu0
    refine hXui.of_le ((hGm n).comp (hW.measurable i)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simpa [Real.norm_eq_abs, hG] using abs_knight_term_le τ _ ((W i ω).2 ⬝ᵥ u) n
  have hmemS : ∀ n, MemLp (fun ω => knightSum τ W β n ω u) 2 P := by
    intro n
    simp only [hS]
    exact memLp_finsetSum _ fun i _ => hmem n i
  have hmean : ∀ n, ∫ ω, knightSum τ W β n ω u ∂P = (n : ℝ) * ∫ ω, G n (W 0 ω) ∂P := by
    intro n
    simp only [hS]
    rw [integral_finsetSum _ fun i _ => (hmem n i).integrable one_le_two]
    rw [Finset.sum_congr rfl fun i _ => by exact ((hW.identDistrib i).comp (hGm n)).integral_eq]
    simp
  have hvar : ∀ n, variance (fun ω => knightSum τ W β n ω u) P ≤
      (n : ℝ) * ∫ ω, G n (W 0 ω) ^ 2 ∂P := by
    intro n
    have e : (fun ω => knightSum τ W β n ω u) = ∑ i ∈ Finset.range n, fun ω => G n (W i ω) := by
      funext ω
      simp [hS, Finset.sum_apply]
    rw [e, IndepFun.variance_sum (fun i _ => hmem n i)]
    · rw [Finset.sum_congr rfl fun i _ => by exact ((hW.identDistrib i).comp (hGm n)).variance_eq]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (variance_le_expectation_sq ((hGm n).comp hW0).aestronglyMeasurable) (Nat.cast_nonneg n)
    · intro i _ j _ hij
      exact (hW.indep.comp (fun _ => G n) (fun _ => hGm n)).indepFun hij
  have hatom : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2),
      ∀ y, condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x {y} = 0 := by
    filter_upwards [hlip] with x hx
    exact noatom_of_lipschitz hx
  have hatom_e := noatom_resid hXm hYm hlb hatom
  have hm := knight_mean_tendsto hW hY1 hX2 τ β hf₀m hf₀b hlip hderiv u
  have hv := knight_sq_tendsto hXm hYm hX2 τ β u hatom_e
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have hup : Tendsto (fun n : ℕ => ENNReal.ofReal
      (((n : ℝ) * ∫ ω, G n (W 0 ω) ^ 2 ∂P) / (ε / 2) ^ 2)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hv.div_const ((ε / 2) ^ 2))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hm.eventually (Metric.ball_mem_nhds c hε2)] with n hn
  rw [Real.dist_eq] at hn
  change |(n : ℝ) * ∫ ω, G n (W 0 ω) ∂P - c| < ε / 2 at hn
  calc P {ω | ε ≤ dist (knightSum τ W β n ω u) c}
      ≤ P {ω | ε / 2 ≤ |knightSum τ W β n ω u - ∫ ω', knightSum τ W β n ω' u ∂P|} := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
        rw [hmean n]
        have := abs_sub_abs_le_abs_sub (knightSum τ W β n ω u - c)
          ((n : ℝ) * ∫ ω, G n (W 0 ω) ∂P - c)
        rw [show knightSum τ W β n ω u - c - ((n : ℝ) * ∫ ω, G n (W 0 ω) ∂P - c) =
          knightSum τ W β n ω u - (n : ℝ) * ∫ ω, G n (W 0 ω) ∂P by ring] at this
        linarith
    _ ≤ ENNReal.ofReal (variance (fun ω => knightSum τ W β n ω u) P / (ε / 2) ^ 2) :=
        meas_ge_le_variance_div_sq (hmemS n) hε2
    _ ≤ ENNReal.ofReal (((n : ℝ) * ∫ ω, G n (W 0 ω) ^ 2 ∂P) / (ε / 2) ^ 2) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hvar n) (sq_nonneg _))

/-- `Wₙ = n^{-1/2} Σ_{i<n} Xᵢψ_τ(eᵢ)`, written `(√n · n⁻¹) Σ ψ_τ(eᵢ)Xᵢ`. -/
noncomputable def wnVec (τ : ℝ) (W : ℕ → Ω → ℝ × (Fin k → ℝ)) (β : Fin k → ℝ) (n : ℕ)
    (ω : Ω) : Fin k → ℝ :=
  (Real.sqrt n * (n : ℝ)⁻¹) • ∑ i ∈ Finset.range n,
    psiTau τ ((W i ω).1 - (W i ω).2 ⬝ᵥ β) • (W i ω).2

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- The basic identity: `Rₙ(u) − u'Wₙ = n(Mₙ(β + u/√n) − Mₙ(β))` for `n ≥ 1`. -/
theorem knightSum_identity (τ : ℝ) (W : ℕ → Ω → ℝ × (Fin k → ℝ)) (β : Fin k → ℝ) {n : ℕ}
    (hn : 0 < n) (ω : Ω) (u : Fin k → ℝ) :
    knightSum τ W β n ω u - u ⬝ᵥ wnVec τ W β n ω =
      (n : ℝ) * (mObjective (qrRho τ) W n ω (β + (Real.sqrt n)⁻¹ • u) -
        mObjective (qrRho τ) W n ω β) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    have h := Real.sq_sqrt hn'.le
    have hsp : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    field_simp
    nlinarith [h]
  simp only [knightSum, wnVec, mObjective, qrRho, knightR, hs, dotProduct_smul,
    dotProduct_sum, smul_eq_mul]
  rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm u]
  ring_nf

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- If `β̂` minimises `Mₙ`, then `û = √n(β̂ − β)` minimises `u ↦ Rₙ(u) − u'Wₙ` (`n ≥ 1`). -/
theorem knightSum_isMinOn (τ : ℝ) (W : ℕ → Ω → ℝ × (Fin k → ℝ)) (β : Fin k → ℝ) {n : ℕ}
    (hn : 0 < n) (ω : Ω) {θ : Fin k → ℝ}
    (hθ : IsMinOn (mObjective (qrRho τ) W n ω) Set.univ θ) :
    IsMinOn (fun u => knightSum τ W β n ω u - u ⬝ᵥ wnVec τ W β n ω) Set.univ
      (Real.sqrt n • (θ - β)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsp : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  intro u _
  simp only [Set.mem_ofPred_eq]
  rw [knightSum_identity τ W β hn ω, knightSum_identity τ W β hn ω]
  have e : β + (Real.sqrt n)⁻¹ • (Real.sqrt n • (θ - β)) = θ := by
    rw [smul_smul, inv_mul_cancel₀ hsp.ne', one_smul, add_sub_cancel]
  rw [e]
  have h := hθ (Set.mem_univ (β + (Real.sqrt n)⁻¹ • u))
  simp only [Set.mem_ofPred_eq] at h
  nlinarith

omit [IsProbabilityMeasure P] in
/-- The score vector is measurable. -/
theorem measurable_scoreVec (τ : ℝ) (β : Fin k → ℝ) :
    Measurable (scoreVec (k := k) τ β) := by
  have hlb : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  unfold scoreVec
  exact (WithLp.measurable_toLp 2 _).comp (((measurable_psiTau τ).comp
    (measurable_fst.sub (hlb.comp measurable_snd))).smul measurable_snd)

/-- **The score CLT** (F4 `theorem_6_3`): with the first-order condition `E[Xψ_τ(e)] = 0`,
`Wₙ = n^{-1/2} Σ Xᵢψ_τ(eᵢ) →d N(0, Ω_τ)`, `Ω_τ = E[XX'ψ_τ²]` positive semidefinite. -/
theorem wn_clt (hW : RandomSample P W) (hY1 : Integrable (fun ω => (W 0 ω).1) P)
    (hX2 : ∀ j, MemLp (fun ω => (W 0 ω).2 j) 2 P) (τ : ℝ) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, checkFn τ ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ b) ∂P) Set.univ β)
    (hatom_e : P {ω | (W 0 ω).1 - (W 0 ω).2 ⬝ᵥ β = 0} = 0) :
    (∀ (n : ℕ) (ω : Ω), WithLp.ofLp (Real.sqrt n •
      (sampleMean (fun i ω => scoreVec τ β (W i ω)) n ω -
        ∫ ω', scoreVec τ β (W 0 ω') ∂P)) = wnVec τ W β n ω) ∧
    (omegaTau P (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) τ β).PosSemidef ∧
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n •
      (sampleMean (fun i ω => scoreVec τ β (W i ω)) n ω - ∫ ω', scoreVec τ β (W 0 ω') ∂P))
      atTop id (fun _ => P)
      (multivariateGaussian 0 (omegaTau P (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) τ β)) := by
  have hW0 := hW.measurable 0
  have hXm : Measurable fun ω => (W 0 ω).2 := measurable_snd.comp hW0
  have hYm : Measurable fun ω => (W 0 ω).1 := measurable_fst.comp hW0
  have hXi : ∀ j, Integrable (fun ω => (W 0 ω).2 j) P := fun j => (hX2 j).integrable one_le_two
  have hV := hW.comp (measurable_scoreVec (k := k) τ β)
  have happ : ∀ w : ℝ × (Fin k → ℝ), ∀ j,
      scoreVec τ β w j = psiTau τ (w.1 - w.2 ⬝ᵥ β) * w.2 j := fun w j => rfl
  have hL : MemLp (fun ω => scoreVec τ β (W 0 ω)) 2 P := by
    have hg : MemLp (fun ω => (|τ| + 1) * ∑ j, |(W 0 ω).2 j|) 2 P :=
      (memLp_finsetSum _ fun j _ => (hX2 j).abs).const_mul _
    refine hg.of_le ((measurable_scoreVec τ β).comp hW0).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    refine (slutsky_norm_le_sum_abs_euclidean _).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [happ, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    unfold psiTau
    split_ifs
    · exact (abs_sub _ _).trans (by simp)
    · simp
  have hfoc : ∀ j, ∫ ω, scoreVec τ β (W 0 ω) j ∂P = 0 := by
    intro j
    simp only [happ]
    have := eq_24_16_foc hXm hYm hY1 hXi τ hmin hatom_e j
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
  have h0 : ∫ ω, scoreVec τ β (W 0 ω) ∂P = 0 := by
    ext j
    rw [clt_integral_euclidean_apply (hL.integrable one_le_two) j, hfoc j]
    rfl
  have hcov : covMat P (fun ω => scoreVec τ β (W 0 ω)) =
      omegaTau P (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) τ β := by
    ext j l
    simp only [covMat, omegaTau, Matrix.of_apply, hfoc, sub_zero]
    simp only [happ]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
  refine ⟨fun n ω => ?_, hcov ▸ clt_covMat_posSemidef hL, hcov ▸ theorem_6_3 hV hL⟩
  rw [h0, sub_zero]
  ext j
  simp only [sampleMean, wnVec, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, happ]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The sup norm of `ofLp x` is at most the Euclidean norm of `x`. -/
theorem norm_ofLp_le (x : EuclideanSpace ℝ (Fin k)) : ‖WithLp.ofLp x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun j => PiLp.norm_apply_le x j

/-- `toLp : (ℝᵏ, sup) → (ℝᵏ, Euclidean)` is Lipschitz. -/
theorem lipschitz_toLp : LipschitzWith (k : NNReal) (WithLp.toLp 2 : (Fin k → ℝ) →
    EuclideanSpace ℝ (Fin k)) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm, ← WithLp.toLp_sub]
  refine (slutsky_norm_le_sum_abs_euclidean _).trans ?_
  calc ∑ j, |(WithLp.toLp 2 (a - b) : EuclideanSpace ℝ (Fin k)) j| ≤ ∑ _j : Fin k, ‖a - b‖ :=
        Finset.sum_le_sum fun j _ => by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm (a - b) j
    _ = (k : NNReal) * ‖a - b‖ := by simp

/-- **Bahadur representation** (Hansen, proof of Theorem 24.4, by the convexity route): under
the assumptions of `theorem_24_4`, `√n(β̂_τ − β_τ) − Q_τ⁻¹Wₙ →p 0`. -/
theorem theorem_24_4_bahadur (hW : RandomSample P W) (hY1 : Integrable (fun ω => (W 0 ω).1) P)
    (hX2 : ∀ j, MemLp (fun ω => (W 0 ω).2 j) 2 P) (τ : ℝ) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, checkFn τ ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ b) ∂P) Set.univ β)
    {f₀ : (Fin k → ℝ) → ℝ} (hf₀m : Measurable f₀) {D : ℝ} (hf₀b : ∀ x, |f₀ x| ≤ D)
    (hlip : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), ∀ a b,
      |cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) a -
        cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) b| ≤ D * |a - b|)
    (hderiv : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), HasDerivAt
      (cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x)) (f₀ x) (x ⬝ᵥ β))
    (hQ : (qTau P (fun ω => (W 0 ω).2) f₀).PosDef) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : ∀ n ω, IsMinOn (mObjective (qrRho τ) W n ω) Set.univ (θh n ω)) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n • (θh n ω - β) -
      (qTau P (fun ω => (W 0 ω).2) f₀)⁻¹.mulVec (wnVec τ W β n ω)) atTop (fun _ => 0) := by
  set Q := qTau P (fun ω => (W 0 ω).2) f₀ with hQdef
  have hW0 := hW.measurable 0
  have hXm : Measurable fun ω => (W 0 ω).2 := measurable_snd.comp hW0
  have hYm : Measurable fun ω => (W 0 ω).1 := measurable_fst.comp hW0
  have hlb : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hatom : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2),
      ∀ y, condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x {y} = 0 := by
    filter_upwards [hlip] with x hx
    exact noatom_of_lipschitz hx
  have hatom_e := noatom_resid hXm hYm hlb hatom
  obtain ⟨hwn, -, hclt⟩ := wn_clt hW hY1 hX2 τ hmin hatom_e
  have hOp := stochorder_isOpOne_of_tendstoInDistribution hclt
  obtain ⟨lam, hlam, hlamb⟩ := quad_lower_bound hQ
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have hQα : ∀ w : Fin k → ℝ, Q.mulVec (Q⁻¹.mulVec w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  set L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Q⁻¹) with hLdef
  have hLb : ∀ w : Fin k → ℝ, ‖Q⁻¹.mulVec w‖ ≤ ‖L‖ * ‖w‖ := fun w => by
    simpa [hLdef] using L.le_opNorm w
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨M, hM⟩ := hOp (η / 2) hη2
  set M' := max M 0 with hM'
  set δ := ε / 2 with hδ
  have hδpos : 0 < δ := by positivity
  set Δ := lam * δ ^ 2 / 8 with hΔ
  have hΔpos : 0 < Δ := by positivity
  set K : Set (Fin k → ℝ) := closedBall 0 (‖L‖ * M' + δ) with hK
  have hU := (convexity_lemma_convex isOpen_univ convex_univ
    (fun n ω => knightSum_convex τ W β n ω) (S₀ := fun u => 1 / 2 * (u ⬝ᵥ Q.mulVec u))
    (fun u _ => knightSum_tendsto hW hY1 hX2 τ β hf₀m hf₀b hlip hderiv u)
    (isCompact_closedBall (0 : Fin k → ℝ) (‖L‖ * M' + δ)) (Set.subset_univ _)).1
  have hU' := ENNReal.tendsto_nhds_zero.1 (hU Δ hΔpos) (η / 2) hη2
  filter_upwards [hM, hU', eventually_gt_atTop 0] with n hn1 hn2 hn3
  calc P {ω | ε ≤ dist (Real.sqrt n • (θh n ω - β) - Q⁻¹.mulVec (wnVec τ W β n ω)) 0}
      ≤ P ({ω | M < ‖Real.sqrt n • (sampleMean (fun i ω => scoreVec τ β (W i ω)) n ω -
          ∫ ω', scoreVec τ β (W 0 ω') ∂P)‖} ∪
        {ω | ∃ u ∈ K, Δ ≤ dist (knightSum τ W β n ω u) (1 / 2 * (u ⬝ᵥ Q.mulVec u))}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_and,
          not_le] at hcon
        obtain ⟨hW1, hK1⟩ := hcon
        simp only [Set.mem_ofPred_eq, dist_zero_right] at hω
        set wn := wnVec τ W β n ω with hwndef
        set α := Q⁻¹.mulVec wn with hαdef
        have hwnM : ‖wn‖ ≤ M' := by
          rw [hwndef, ← hwn n ω]
          exact (norm_ofLp_le _).trans (hW1.trans (le_max_left _ _))
        have hαM : ‖α‖ ≤ ‖L‖ * M' :=
          (hLb wn).trans (mul_le_mul_of_nonneg_left hwnM (norm_nonneg _))
        have hball : closedBall α δ ⊆ K := by
          intro u hu
          rw [hK, mem_closedBall, dist_zero_right]
          rw [mem_closedBall, dist_eq_norm] at hu
          calc ‖u‖ = ‖(u - α) + α‖ := by rw [sub_add_cancel]
            _ ≤ ‖u - α‖ + ‖α‖ := norm_add_le _ _
            _ ≤ δ + ‖L‖ * M' := add_le_add hu hαM
            _ = ‖L‖ * M' + δ := add_comm _ _
        -- the convex criterion `u ↦ Rₙ(u) − u'Wₙ`
        set lin : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun u => u ⬝ᵥ wn
            map_add' := fun a b => add_dotProduct a b wn
            map_smul' := fun c a => smul_dotProduct c a wn } with hlin
        have hconv : ConvexOn ℝ Set.univ (fun u => knightSum τ W β n ω u - u ⬝ᵥ wn) :=
          (knightSum_convex τ W β n ω).sub (lin.concaveOn convex_univ)
        have hclose : ∀ u ∈ closedBall α δ, |(knightSum τ W β n ω u - u ⬝ᵥ wn) -
            (1 / 2 * (u ⬝ᵥ Q.mulVec u) - u ⬝ᵥ wn)| ≤ Δ := by
          intro u hu
          have := hK1 u (hball hu)
          rw [Real.dist_eq] at this
          rw [show knightSum τ W β n ω u - u ⬝ᵥ wn - (1 / 2 * (u ⬝ᵥ Q.mulVec u) - u ⬝ᵥ wn) =
            knightSum τ W β n ω u - 1 / 2 * (u ⬝ᵥ Q.mulVec u) by ring]
          exact this.le
        have h4 : 4 * Δ < lam * δ ^ 2 := by
          rw [hΔ]
          nlinarith [mul_pos hlam (pow_pos hδpos 2)]
        have hd := argmin_close hconv hQ.isHermitian hlamb (hQα wn) hδpos h4 hclose
          (knightSum_isMinOn τ W β hn3 ω (hθh n ω))
        rw [dist_eq_norm] at hd
        linarith
    _ ≤ P {ω | M < ‖Real.sqrt n • (sampleMean (fun i ω => scoreVec τ β (W i ω)) n ω -
          ∫ ω', scoreVec τ β (W 0 ω') ∂P)‖} +
        P {ω | ∃ u ∈ K, Δ ≤ dist (knightSum τ W β n ω u) (1 / 2 * (u ⬝ᵥ Q.mulVec u))} :=
        measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hn1 hn2
    _ = η := ENNReal.add_halves η

/-- **Theorem 24.4** (Hansen, p. 798): **asymptotic distribution of the quantile regression
estimator.** Let `(Yᵢ, Xᵢ)` be i.i.d. with `E|Y| < ∞`, `E‖X‖² < ∞`; let `β_τ` be the best linear
quantile predictor (24.16); let the conditional distribution function of `Y` given `X = x` be
`D`-Lipschitz (a conditional density bounded by `D`) and differentiable at `x'β_τ` with
derivative `f_τ(0 | x)` (`|f_τ(0 | x)| ≤ D`), and let `Q_τ = E[XX'f_τ(0 | X)] ≻ 0` (24.18). If
`β̂_τ` is a measurable minimiser of `Mₙ(·; τ)` over `ℝᵏ`, then
`√n(β̂_τ − β_τ) →d N(0, V_τ)`, `V_τ = Q_τ⁻¹Ω_τQ_τ⁻¹`, `Ω_τ = E[XX'ψ_τ²]`. -/
theorem theorem_24_4 (hW : RandomSample P W) (hY1 : Integrable (fun ω => (W 0 ω).1) P)
    (hX2 : ∀ j, MemLp (fun ω => (W 0 ω).2 j) 2 P) (τ : ℝ) {β : Fin k → ℝ}
    (hmin : IsMinOn (fun b => ∫ ω, checkFn τ ((W 0 ω).1 - (W 0 ω).2 ⬝ᵥ b) ∂P) Set.univ β)
    {f₀ : (Fin k → ℝ) → ℝ} (hf₀m : Measurable f₀) {D : ℝ} (hf₀b : ∀ x, |f₀ x| ≤ D)
    (hlip : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), ∀ a b,
      |cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) a -
        cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x) b| ≤ D * |a - b|)
    (hderiv : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2), HasDerivAt
      (cdf (condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x)) (f₀ x) (x ⬝ᵥ β))
    (hQ : (qTau P (fun ω => (W 0 ω).2) f₀).PosDef) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : ∀ n ω, IsMinOn (mObjective (qrRho τ) W n ω) Set.univ (θh n ω))
    (hθm : ∀ n, Measurable (θh n)) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - β)))
      atTop id (fun _ => P)
      (multivariateGaussian 0 ((qTau P (fun ω => (W 0 ω).2) f₀)⁻¹ *
        omegaTau P (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) τ β *
          ((qTau P (fun ω => (W 0 ω).2) f₀)⁻¹).transpose)) := by
  set Q := qTau P (fun ω => (W 0 ω).2) f₀ with hQdef
  have hW0 := hW.measurable 0
  have hXm : Measurable fun ω => (W 0 ω).2 := measurable_snd.comp hW0
  have hYm : Measurable fun ω => (W 0 ω).1 := measurable_fst.comp hW0
  have hlb : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hatom : ∀ᵐ x ∂(P.map fun ω => (W 0 ω).2),
      ∀ y, condDistrib (fun ω => (W 0 ω).1) (fun ω => (W 0 ω).2) P x {y} = 0 := by
    filter_upwards [hlip] with x hx
    exact noatom_of_lipschitz hx
  have hatom_e := noatom_resid hXm hYm hlb hatom
  obtain ⟨hwn, hpsd, hclt⟩ := wn_clt hW hY1 hX2 τ hmin hatom_e
  have hA : PlimMat P (fun _ _ => Q⁻¹) Q⁻¹ := fun i j =>
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hα := lemma_2_4_c_gaussian hpsd hclt hA (fun n =>
    ((Econometrics.Asymptotics.slutsky_continuous_mulVecE Q⁻¹).measurable.comp_aemeasurable
      (hclt.forall_aemeasurable n)))
  have hbah := theorem_24_4_bahadur hW hY1 hX2 τ hmin hf₀m hf₀b hlip hderiv hQ hθh
  have hdiff := modes_tendstoInMeasure_comp_lipschitz lipschitz_toLp hbah
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hα ?_ fun n =>
    (show Measurable fun ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - β)) from
      (WithLp.measurable_toLp 2 _).comp (((hθm n).sub_const β).const_smul
        (Real.sqrt (n : ℝ)))).aemeasurable
  convert hdiff using 1
  · funext n ω
    simp only [Pi.sub_apply, mulVecE, ← hwn n ω, WithLp.toLp_sub]
    rfl
  · funext ω
    simp

end Hansen.QuantileRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Non-vacuity instances for Theorems 24.3 and 24.4

One concrete model discharges every hypothesis of `beta_tau_unique`, `theorem_24_3` and
`theorem_24_4`: the median regression (`τ = 1/2`) of `Yᵢ ~ U[0, 1]` i.i.d. on the intercept
`Xᵢ = 1` (`k = 1`). Here `Yᵢ = c(ωᵢ)` with `c(t) = max 0 (min t 1)` on the product space of
uniform laws (F4 `randomSample_coord`), so every `Yᵢ ∈ [0, 1]`. The conditional law of `Y` given
the constant `X` is `U[0, 1]` (`instCondDistrib`), whose distribution function is `1`-Lipschitz
(`instCdf_lipschitz`) with derivative `1` at the median `β = 1/2` (`instCdf_deriv`), so
`Q_τ = [1] ≻ 0`; `β = 1/2` minimises `E ρ_{1/2}(Y − b)` (`instMin`). The estimator is a
measurable minimiser over `[0, 1]` (F6 `lemma_7_1_min`), which is a global minimiser because the
data lie in `[0, 1]` (`instGlobal`).
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Hansen.MEstimators (checkFn)
open Econometrics.ExtremumEstimators (mObjective IsMEstimatorMin lemma_7_1_min)
open Econometrics.Asymptotics (RandomSample randomSample_coord)

/-- The uniform law on `[0, 1]`. -/
noncomputable abbrev instU : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The sample space: sequences of independent uniforms. -/
noncomputable def instP : Measure (ℕ → ℝ) := by
  haveI := unifIcc_isProb
  exact Measure.infinitePi fun _ => instU

/-- `c(t) = max 0 (min t 1)`. -/
noncomputable def instClamp (t : ℝ) : ℝ := max 0 (min t 1)

/-- The observations `Wᵢ = (c(ωᵢ), 1)`. -/
noncomputable def instW (i : ℕ) (ω : ℕ → ℝ) : ℝ × (Fin 1 → ℝ) := (instClamp (ω i), fun _ => 1)

/-- The median `β = 1/2`. -/
noncomputable def instβ : Fin 1 → ℝ := fun _ => 1 / 2

theorem instP_isProb : IsProbabilityMeasure instP := by
  have := unifIcc_isProb
  unfold instP
  infer_instance

theorem measurable_instClamp : Measurable instClamp :=
  (measurable_const.max (measurable_id.min measurable_const))

theorem instClamp_mem (t : ℝ) : instClamp t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- The model is a random sample. -/
theorem instW_randomSample : RandomSample instP instW := by
  have := unifIcc_isProb
  have h := (randomSample_coord instU).1
  unfold instP
  exact h.comp (f := fun t : ℝ => (instClamp t, fun _ : Fin 1 => (1 : ℝ)))
    (measurable_instClamp.prodMk measurable_const)

/-- The law of `Y₀ = c(ω₀)` is `U[0, 1]`. -/
theorem instY_law : instP.map (fun ω => (instW 0 ω).1) = instU := by
  have := unifIcc_isProb
  have := instP_isProb
  have h0 : instP.map (fun ω : ℕ → ℝ => ω 0) = instU := by
    unfold instP
    exact ((randomSample_coord instU).2 0).map_eq
  have e : (fun ω => (instW 0 ω).1) = instClamp ∘ fun ω : ℕ → ℝ => ω 0 := rfl
  rw [e, ← Measure.map_map measurable_instClamp (measurable_pi_apply 0), h0]
  have hae : instClamp =ᵐ[instU] id := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht => ?_
    simp [instClamp, ht.1, ht.2]
  rw [Measure.map_congr hae, Measure.map_id]

/-- The conditional law of `Y` given the constant regressor is `U[0, 1]`. -/
theorem instCondDistrib [IsProbabilityMeasure instP] :
    ∀ᵐ x ∂(instP.map fun ω => (instW 0 ω).2),
    x = (fun _ => 1) ∧ condDistrib (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) instP x =
      instU := by
  have hU := unifIcc_isProb
  have hmapX : instP.map (fun _ : ℕ → ℝ => fun _ : Fin 1 => (1 : ℝ)) =
      Measure.dirac (fun _ : Fin 1 => (1 : ℝ)) := by
    rw [Measure.map_const, measure_univ, one_smul]
  have hYm : Measurable fun ω => (instW 0 ω).1 :=
    measurable_instClamp.comp (measurable_pi_apply 0)
  have hκ : condDistrib (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) instP =ᵐ[instP.map
      fun ω => (instW 0 ω).2] Kernel.const _ instU := by
    refine condDistrib_ae_eq_of_measure_eq_compProd (measurable_const.aemeasurable)
      hYm.aemeasurable ?_
    rw [hmapX, Measure.compProd_const, Measure.dirac_prod, ← instY_law,
      Measure.map_map (measurable_prodMk_left) hYm]
    rfl
  have hpt : ∀ᵐ x ∂(instP.map fun ω => (instW 0 ω).2), x = (fun _ => 1) := by
    change ∀ᵐ x ∂(instP.map fun _ : ℕ → ℝ => fun _ : Fin 1 => (1 : ℝ)), x = (fun _ => 1)
    rw [hmapX, ae_dirac_eq]
    exact eventually_pure.2 rfl
  filter_upwards [hκ, hpt] with x hx hx1
  exact ⟨hx1, by rw [hx, Kernel.const_apply]⟩

/-- The distribution function of `U[0, 1]` is `F(x) = x` on `[0, 1]`. -/
theorem instCdf_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : cdf instU x = x := by
  have := unifIcc_isProb
  rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic]
  have e : Set.Iic x ∩ Set.Icc 0 1 = Set.Icc 0 x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hx.2⟩
  rw [e, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hx.1]

/-- The distribution function of `U[0, 1]` is `1`-Lipschitz. -/
theorem instCdf_lipschitz (a b : ℝ) : |cdf instU a - cdf instU b| ≤ 1 * |a - b| := by
  have := unifIcc_isProb
  have key : ∀ a b : ℝ, a ≤ b → cdf instU b - cdf instU a ≤ b - a := by
    intro a b hab
    have h1 := (cdf instU).measure_Ioc a b
    rw [measure_cdf] at h1
    have hle : instU (Set.Ioc a b) ≤ volume (Set.Ioc a b) := Measure.restrict_apply_le _ _
    rw [Real.volume_Ioc, h1] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hab)).1 hle
  rw [one_mul]
  rcases le_total a b with h | h
  · have k := key a b h
    have m := monotone_cdf instU h
    rw [abs_sub_comm (cdf instU a), abs_of_nonneg (by linarith), abs_sub_comm a,
      abs_of_nonneg (by linarith)]
    exact k
  · have k := key b a h
    have m := monotone_cdf instU h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact k

/-- The distribution function of `U[0, 1]` has derivative `1` at `1/2`. -/
theorem instCdf_deriv : HasDerivAt (cdf instU) 1 (1 / 2) := by
  have hev : (cdf instU : ℝ → ℝ) =ᶠ[𝓝 (1 / 2)] id := by
    filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
    exact instCdf_eq hx
  exact (hasDerivAt_id _).congr_of_eventuallyEq hev

/-- `β = 1/2` minimises `b ↦ E ρ_{1/2}(Y − X'b)`. -/
theorem instMin : IsMinOn (fun b => ∫ ω, checkFn (1 / 2) ((instW 0 ω).1 - (instW 0 ω).2 ⬝ᵥ b)
    ∂instP) Set.univ instβ := by
  have := instP_isProb
  have hU := unifIcc_isProb
  have hYm : Measurable fun ω => (instW 0 ω).1 :=
    measurable_instClamp.comp (measurable_pi_apply 0)
  have hdot : ∀ ω (b : Fin 1 → ℝ), (instW 0 ω).2 ⬝ᵥ b = b 0 := fun ω b => by
    simp [instW, dotProduct]
  have e : ∀ b : Fin 1 → ℝ, ∫ ω, checkFn (1 / 2) ((instW 0 ω).1 - (instW 0 ω).2 ⬝ᵥ b) ∂instP =
      ∫ y, checkFn (1 / 2) (y - b 0) ∂instU := by
    intro b
    simp only [hdot]
    rw [← instY_law]
    exact (integral_map (μ := instP) hYm.aemeasurable (f := fun y => checkFn (1 / 2) (y - b 0))
      ((continuous_checkFn _).comp (continuous_id.sub continuous_const)).aestronglyMeasurable).symm
  have hint : Integrable id instU := (continuous_id.integrableOn_Icc (a := 0) (b := 1))
  have hhalf : instU.real (Set.Iic (1 / 2)) = 1 / 2 := by
    rw [← cdf_eq_real, instCdf_eq ⟨by norm_num, by norm_num⟩]
  have hmin := pop_isMinOn_of_le hint (τ := 1 / 2) (q := 1 / 2)
    ((measureReal_mono Set.Iio_subset_Iic_self).trans hhalf.le) hhalf.ge
  intro b _
  simp only [Set.mem_ofPred_eq, e]
  exact hmin (Set.mem_univ (b 0))

/-- `Q_τ = E[XX'·1] = [1]`, positive definite. -/
theorem instQ : (qTau instP (fun ω => (instW 0 ω).2) (fun _ => 1)).PosDef := by
  have := instP_isProb
  have e : qTau instP (fun ω => (instW 0 ω).2) (fun _ => 1) = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    simp [qTau, instW]
  rw [e]
  exact Matrix.PosDef.one

/-- The conditional hypotheses of Theorems 24.3–24.4 in the model. -/
theorem instHyps [IsProbabilityMeasure instP] :
    (∀ᵐ x ∂(instP.map fun ω => (instW 0 ω).2), ∀ a b,
      |cdf (condDistrib (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) instP x) a -
        cdf (condDistrib (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) instP x) b| ≤
          1 * |a - b|) ∧
    (∀ᵐ x ∂(instP.map fun ω => (instW 0 ω).2), HasDerivAt
      (cdf (condDistrib (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) instP x))
        ((fun _ => (1 : ℝ)) x) (x ⬝ᵥ instβ)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [instCondDistrib] with x hx
    rw [hx.2]
    exact instCdf_lipschitz
  · filter_upwards [instCondDistrib] with x hx
    rw [hx.2, hx.1]
    have : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ instβ = 1 / 2 := by simp [instβ, dotProduct]
    rw [this]
    exact instCdf_deriv

/-- The moment conditions of the model. -/
theorem instMoments : Integrable (fun ω => (instW 0 ω).1) instP ∧
    ∀ j, MemLp (fun ω => (instW 0 ω).2 j) 2 instP := by
  have := instP_isProb
  refine ⟨?_, fun j => memLp_const 1⟩
  refine Integrable.of_bound
    (measurable_instClamp.comp (measurable_pi_apply 0)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => ?_)
  have h := instClamp_mem (ω 0)
  simp only [instW, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- **Non-vacuity of identification** (`beta_tau_unique`): in the model, `β = 1/2` is the unique
minimiser of `E ρ_{1/2}(Y − X'b)`. -/
theorem beta_tau_unique_instance (b : Fin 1 → ℝ) (hb : b ≠ instβ) :
    ∫ ω, checkFn (1 / 2) ((instW 0 ω).1 - (instW 0 ω).2 ⬝ᵥ instβ) ∂instP <
      ∫ ω, checkFn (1 / 2) ((instW 0 ω).1 - (instW 0 ω).2 ⬝ᵥ b) ∂instP := by
  have := instP_isProb
  have hW0 := instW_randomSample.measurable 0
  obtain ⟨hY1, hX2⟩ := instMoments
  obtain ⟨hlip, hderiv⟩ := instHyps
  have hatom : ∀ᵐ x ∂(instP.map fun ω => (instW 0 ω).2),
      ∀ y, condDistrib (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) instP x {y} = 0 := by
    filter_upwards [hlip] with x hx
    exact noatom_of_lipschitz hx
  exact beta_tau_unique (measurable_snd.comp hW0) (measurable_fst.comp hW0) hY1
    (fun j => (hX2 j).integrable one_le_two) (fun i j => (hX2 i).integrable_mul (hX2 j))
    (1 / 2) instMin hatom measurable_const (D := 1) (fun _ => by norm_num) hderiv instQ b hb

/-- The parameter set `[0, 1]` (sup-norm ball around `1/2`). -/
theorem instB_compact : IsCompact (closedBall instβ (1 / 2)) := isCompact_closedBall _ _

/-- Clamping to `[0, 1]` moves a point closer to every `y ∈ [0, 1]`. -/
theorem instClamp_dist (y z : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |y - instClamp z| ≤ |y - z| := by
  unfold instClamp
  rcases le_total z 0 with h0 | h0
  · rw [min_eq_left (by linarith), max_eq_left h0, sub_zero, abs_of_nonneg hy.1,
      abs_of_nonneg (by linarith [hy.1])]
    linarith
  · rcases le_total z 1 with h1 | h1
    · rw [min_eq_left h1, max_eq_right h0]
    · rw [min_eq_right h1, max_eq_right zero_le_one, abs_of_nonpos (by linarith [hy.2]),
        abs_of_nonpos (by linarith [hy.2])]
      linarith

/-- In the model every minimiser of `Mₙ` over `[0, 1]` is a global minimiser (the data lie in
`[0, 1]`). -/
theorem instGlobal (n : ℕ) (ω : ℕ → ℝ) {θ : Fin 1 → ℝ}
    (hθ : IsMinOn (mObjective (qrRho (1 / 2)) instW n ω) (closedBall instβ (1 / 2)) θ) :
    IsMinOn (mObjective (qrRho (1 / 2)) instW n ω) Set.univ θ := by
  intro b _
  set c : Fin 1 → ℝ := fun _ => instClamp (b 0) with hc
  have hcB : c ∈ closedBall instβ (1 / 2) := by
    rw [mem_closedBall, dist_pi_le_iff (by norm_num)]
    intro i
    have h := instClamp_mem (b 0)
    rw [Real.dist_eq]
    simp only [hc, instβ, abs_le]
    constructor <;> linarith [h.1, h.2]
  have h1 : mObjective (qrRho (1 / 2)) instW n ω θ ≤ mObjective (qrRho (1 / 2)) instW n ω c :=
    hθ hcB
  simp only [Set.mem_ofPred_eq]
  refine h1.trans ?_
  simp only [mObjective, qrRho]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  have hdot : ∀ v : Fin 1 → ℝ, (instW i ω).2 ⬝ᵥ v = v 0 := fun v => by
    simp [instW, dotProduct]
  rw [hdot, hdot, checkFn_half, checkFn_half]
  exact div_le_div_of_nonneg_right (instClamp_dist _ (b 0) (instClamp_mem _)) (by norm_num)

/-- Measurable minimisers of `Mₙ` over `[0, 1]` (F6 `lemma_7_1_min`). -/
theorem instEstimator : ∃ θh : ℕ → (ℕ → ℝ) → (Fin 1 → ℝ), (∀ n, Measurable (θh n)) ∧
    IsMEstimatorMin (mObjective (qrRho (1 / 2)) instW) (closedBall instβ (1 / 2)) θh := by
  have hsel : ∀ n, ∃ θh : (ℕ → ℝ) → (Fin 1 → ℝ), Measurable θh ∧ ∀ ω,
      θh ω ∈ closedBall instβ (1 / 2) ∧
        IsMinOn (mObjective (qrRho (1 / 2)) instW n ω) (closedBall instβ (1 / 2)) (θh ω) := by
    intro n
    refine lemma_7_1_min instB_compact ⟨instβ, mem_closedBall_self (by norm_num)⟩
      (fun ω => ?_) (fun θ _ => ?_)
    · refine (Continuous.continuousOn ?_)
      unfold mObjective
      exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_qrRho _ _)
    · unfold mObjective
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (measurable_qrRho _ θ).comp (instW_randomSample.measurable i))
  choose θh hm hθ using hsel
  exact ⟨θh, hm, fun n ω => hθ n ω⟩

/-- **Non-vacuity of Theorem 24.3**: in the model, the quantile regression estimator over the
compact `[0, 1]` is consistent for the median `1/2`. -/
theorem theorem_24_3_instance : ∃ θh : ℕ → (ℕ → ℝ) → (Fin 1 → ℝ),
    IsMEstimatorMin (mObjective (qrRho (1 / 2)) instW) (closedBall instβ (1 / 2)) θh ∧
      TendstoInMeasure instP θh atTop (fun _ => instβ) := by
  have := instP_isProb
  obtain ⟨θh, -, hθ⟩ := instEstimator
  obtain ⟨hY1, hX2⟩ := instMoments
  obtain ⟨hlip, hderiv⟩ := instHyps
  have hatom : ∀ᵐ x ∂(instP.map fun ω => (instW 0 ω).2),
      ∀ y, condDistrib (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) instP x {y} = 0 := by
    filter_upwards [hlip] with x hx
    exact noatom_of_lipschitz hx
  exact ⟨θh, hθ, theorem_24_3 instW_randomSample hY1 hX2 (1 / 2) instMin hatom measurable_const
    (D := 1) (fun _ => by norm_num) hderiv instQ instB_compact
    (mem_closedBall_self (by norm_num)) hθ⟩

/-- **Non-vacuity of Theorem 24.4**: in the model, `√n(β̂ − 1/2)` converges in distribution to
`N(0, Q_τ⁻¹Ω_τQ_τ⁻¹)` (which is `N(0, 1/4)`); the instance argument is `instP_isProb`. -/
theorem theorem_24_4_instance [IsProbabilityMeasure instP] : ∃ θh : ℕ → (ℕ → ℝ) → (Fin 1 → ℝ),
    (∀ n ω, IsMinOn (mObjective (qrRho (1 / 2)) instW n ω) Set.univ (θh n ω)) ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - instβ)))
      atTop id (fun _ => instP)
      (multivariateGaussian 0 ((qTau instP (fun ω => (instW 0 ω).2) (fun _ => 1))⁻¹ *
        omegaTau instP (fun ω => (instW 0 ω).1) (fun ω => (instW 0 ω).2) (1 / 2) instβ *
          ((qTau instP (fun ω => (instW 0 ω).2) (fun _ => 1))⁻¹).transpose)) := by
  obtain ⟨θh, hm, hθ⟩ := instEstimator
  obtain ⟨hY1, hX2⟩ := instMoments
  obtain ⟨hlip, hderiv⟩ := instHyps
  have hglob : ∀ n ω, IsMinOn (mObjective (qrRho (1 / 2)) instW n ω) Set.univ (θh n ω) :=
    fun n ω => instGlobal n ω (hθ n ω).2
  exact ⟨θh, hglob, theorem_24_4 instW_randomSample hY1 hX2 (1 / 2) instMin measurable_const
    (D := 1) (fun _ => by norm_num) hlip hderiv instQ hglob hm⟩

end Hansen.QuantileRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Hansen Chapter 24 (pp. 809–810)

Exercises 24.1, 24.2, 24.6, 24.7 are (24.4), (24.5), (24.13), (24.14) (`theorem_24_1_eq_24_4`,
`theorem_24_1_eq_24_5`, `theorem_24_2_eq_24_13`, `theorem_24_2_eq_24_14`); Exercise 24.10 is
`eq_24_19`, Exercise 24.11 `exercise_24_11`, Exercise 24.12 `exercise_24_12`. Here:

* **24.3**: `E ψ_τ(Y − θ) = 0` makes `θ` a `τ`-quantile (`F(θ−) = τ ≤ F(θ)`, a minimiser of
  `E ρ_τ(Y − θ)`, `θ ≥ q_τ`) (`exercise_24_3`); with atoms the equation can have no solution
  (`exercise_24_3_atoms`).
* **24.4**: for `e | X` symmetric about zero, `E[Y | X = x] = x'β` and `x'β` is a conditional
  median (`exercise_24_4_a`); OLS and LAD both estimate `β`: `E[X(Y − X'β)] = 0`
  (`exercise_24_4_b_ols`) and `β` minimises `E|Y − X'b|` (`exercise_24_4_b_lad`); (c) at
  `τ = 1/2`, `V⁰ = (4f(0)²)⁻¹Q⁻¹`, smaller than `σ²Q⁻¹` iff `2f(0)σ > 1` (`exercise_24_4_c`).
* **24.5**: OLS maximises `R²` over all coefficient vectors, so a higher `R²` for OLS than for
  LAD is automatic and no argument for OLS (`exercise_24_5`).
* **24.8–24.9**: with binary regressors the conditional quantile is linear in `X`
  (`exercise_24_8`), and saturated with an interaction for two binary regressors
  (`exercise_24_9`).
* 24.13–24.16 are empirical (not formalised).
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology
open Hansen.MEstimators (checkFn example_lad)
open Econometrics.SamplingDistributions (quantile lt_quantile_iff)

/-- **Exercise 24.3** (Hansen, p. 809): if `E|Y| < ∞` and `E ψ_τ(Y − θ) = 0` (`0 < τ < 1`), then
`P(Y < θ) = τ ≤ P(Y ≤ θ)`: `θ` is a `τ`-quantile of `Y`, it minimises `E ρ_τ(Y − θ')`, and it
is at least the generalised-inverse quantile `q_τ`. -/
theorem exercise_24_3 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {τ θ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (h : ∫ y, psiTau τ (y - θ) ∂μ = 0) :
    μ.real (Set.Iio θ) = τ ∧ τ ≤ μ.real (Set.Iic θ) ∧
      IsMinOn (fun t => ∫ y, checkFn τ (y - t) ∂μ) Set.univ θ ∧
      quantile (cdf μ) τ ≤ θ := by
  rw [pop_integral_psi] at h
  have h1 : μ.real (Set.Iio θ) = τ := by linarith
  have h2 : τ ≤ μ.real (Set.Iic θ) := h1 ▸ measureReal_mono Set.Iio_subset_Iic_self
  refine ⟨h1, h2, pop_isMinOn_of_le hμ h1.le h2, ?_⟩
  by_contra hc
  push Not at hc
  have := (lt_quantile_iff (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ) hτ0 hτ1 θ).1 hc
  rw [cdf_eq_real] at this
  linarith

/-- **Exercise 24.3**, the case with atoms: for `Y` equal to `0` or `1` with probability `1/2`
each and `τ = 1/4`, no `θ` solves `E ψ_τ(Y − θ) = 0`. -/
theorem exercise_24_3_atoms (θ : ℝ) :
    ∫ y, psiTau (1 / 4) (y - θ) ∂((1 / 2 : ENNReal) • Measure.dirac (0 : ℝ) +
      (1 / 2 : ENNReal) • Measure.dirac 1) ≠ 0 := by
  have hP : IsProbabilityMeasure ((1 / 2 : ENNReal) • Measure.dirac (0 : ℝ) +
      (1 / 2 : ENNReal) • Measure.dirac 1) := ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
      one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  rw [pop_integral_psi]
  simp only [measureReal_def, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iio, Set.indicator, Set.mem_Iio, Pi.one_apply]
  split_ifs <;> norm_num [ENNReal.inv_two_add_inv_two, ENNReal.toReal_inv]

/-- **Exercise 24.4 (a)** (Hansen, p. 810): if the conditional law of `e` given `X = x` is
symmetric about zero (`ν = ν ∘ (−)`) with a finite mean, then for `Y = x'β + e`,
`E[Y | X = x] = x'β` and `x'β` is a conditional median (it minimises `E[|Y − θ| | X = x]`). -/
theorem exercise_24_4_a {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Integrable id ν)
    (hsym : ν.map (fun e => -e) = ν) (m : ℝ) :
    ∫ y, y ∂(ν.map (fun e => m + e)) = m ∧
      IsMinOn (fun θ => ∫ y, |y - θ| ∂(ν.map (fun e => m + e))) Set.univ m := by
  have hmeas : Measurable fun e : ℝ => m + e := measurable_const.add measurable_id
  have hmean : ∫ e, e ∂ν = 0 := by
    have h := integral_map (μ := ν) (measurable_neg.aemeasurable) (f := fun e : ℝ => e)
      aestronglyMeasurable_id
    rw [hsym, integral_neg] at h
    linarith
  have hμ : Integrable id (ν.map fun e => m + e) :=
    (integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable).2
      ((integrable_const m).add hν)
  refine ⟨?_, ?_⟩
  · have h := integral_map (μ := ν) hmeas.aemeasurable (f := fun y : ℝ => y)
      aestronglyMeasurable_id
    rw [h]
    have h2 : ∫ e, (m + e) ∂ν = ∫ _e, m ∂ν + ∫ e, e ∂ν := integral_add (integrable_const m) hν
    rw [h2, hmean]
    simp
  · -- `P(Y < m) = P(e < 0) = P(e > 0) ≤ 1/2 ≤ P(e ≤ 0) = P(Y ≤ m)`
    have hlt : (ν.map fun e => m + e).real (Set.Iio m) = ν.real (Set.Iio 0) := by
      rw [map_measureReal_apply hmeas measurableSet_Iio]
      congr 1
      ext e
      simp
    have hle : (ν.map fun e => m + e).real (Set.Iic m) = ν.real (Set.Iic 0) := by
      rw [map_measureReal_apply hmeas measurableSet_Iic]
      congr 1
      ext e
      simp
    have hneg : ν.real (Set.Iio 0) = ν.real (Set.Ioi 0) := by
      conv_lhs => rw [← hsym]
      rw [map_measureReal_apply measurable_neg measurableSet_Iio]
      congr 1
      ext e
      simp
    have htot := measureReal_add_measureReal_compl (μ := ν) (measurableSet_Iic (a := (0 : ℝ)))
    rw [Set.compl_Iic, probReal_univ] at htot
    have hsub : ν.real (Set.Iio 0) ≤ ν.real (Set.Iic 0) := measureReal_mono Set.Iio_subset_Iic_self
    have hm := pop_isMinOn_of_le hμ (τ := 1 / 2) (q := m) (by rw [hlt]; linarith)
      (by rw [hle]; linarith)
    intro θ _
    have h := hm (Set.mem_univ θ)
    simp only [Set.mem_ofPred_eq, pop_abs_eq] at h ⊢
    linarith

/-- **Exercise 24.4 (b)**, OLS (Hansen, p. 810): if the conditional mean of `Y` given `X = x` is
`x'β`, then `E[X(Y − X'β)] = 0`, so OLS (the linear projection) estimates `β`. -/
theorem exercise_24_4_b_ols {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {X : Ω → Fin k → ℝ} {Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) {β : Fin k → ℝ} (j : Fin k)
    (hint : Integrable (fun ω => X ω j * (Y ω - X ω ⬝ᵥ β)) P)
    (hmean : ∀ᵐ x ∂(P.map X), ∫ y, y ∂(condDistrib Y X P x) = x ⬝ᵥ β)
    (hcint : ∀ᵐ x ∂(P.map X), Integrable id (condDistrib Y X P x)) :
    ∫ ω, X ω j * (Y ω - X ω ⬝ᵥ β) ∂P = 0 := by
  have hlin : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hfm : Measurable fun p : (Fin k → ℝ) × ℝ => p.1 j * (p.2 - p.1 ⬝ᵥ β) :=
    ((measurable_pi_apply j).comp measurable_fst).mul
      (measurable_snd.sub (hlin.comp measurable_fst))
  rw [(cond_iterated hX hY hfm hint).1]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hmean, hcint] with x hx hxi
  simp only [Pi.zero_apply]
  have h2 : ∫ y, (y - x ⬝ᵥ β) ∂(condDistrib Y X P x) =
      ∫ y, y ∂(condDistrib Y X P x) - ∫ _y, x ⬝ᵥ β ∂(condDistrib Y X P x) :=
    integral_sub hxi (integrable_const _)
  rw [integral_const_mul, h2, integral_const, hx]
  simp

/-- **Exercise 24.4 (b)**, LAD (Hansen, p. 810): if `x'β` is a conditional median of `Y` given
`X = x` for `P_X`-a.e. `x` (`F(x'β− | x) ≤ 1/2 ≤ F(x'β | x)`), with `E|Y|, E‖X‖ < ∞`, then `β`
minimises `E|Y − X'b|`: LAD estimates `β` too. -/
theorem exercise_24_4_b_lad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {X : Ω → Fin k → ℝ} {Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hint : Integrable Y P) (hXi : ∀ j, Integrable (fun ω => X ω j) P)
    {β : Fin k → ℝ}
    (hmed : ∀ᵐ x ∂(P.map X), (condDistrib Y X P x).real (Set.Iio (x ⬝ᵥ β)) ≤ 1 / 2 ∧
      1 / 2 ≤ (condDistrib Y X P x).real (Set.Iic (x ⬝ᵥ β))) :
    IsMinOn (fun b => ∫ ω, |Y ω - X ω ⬝ᵥ b| ∂P) Set.univ β := by
  have hlin : ∀ b : Fin k → ℝ,
      Measurable fun p : (Fin k → ℝ) × ℝ => checkFn (1 / 2) (p.2 - p.1 ⬝ᵥ b) :=
    fun b => (continuous_checkFn _).measurable.comp (measurable_snd.sub
      ((Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _).comp
        measurable_fst))
  have e : ∀ c : Fin k → ℝ, ∫ ω, |Y ω - X ω ⬝ᵥ c| ∂P =
      2 * ∫ ω, checkFn (1 / 2) (Y ω - X ω ⬝ᵥ c) ∂P := fun c => by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => example_lad _)
  intro b _
  simp only [Set.mem_ofPred_eq, e]
  obtain ⟨h1, h1i⟩ := cond_iterated hX hY (hlin β) (integrable_check_lin hX hY hint hXi _ β)
  obtain ⟨h2, h2i⟩ := cond_iterated hX hY (hlin b) (integrable_check_lin hX hY hint hXi _ b)
  rw [h1, h2]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae h1i h2i ?_) (by norm_num)
  filter_upwards [hmed, condDistrib_integrable_id hX hY hint] with x hx hxi
  exact pop_isMinOn_of_le hxi hx.1 hx.2 (Set.mem_univ (x ⬝ᵥ b))

/-- **Exercise 24.4 (c)** (Hansen, p. 810; p. 799): at `τ = 1/2` the quantile-independence
variance of LAD is `τ(1 − τ)f(0)⁻²Q⁻¹ = (4f(0)²)⁻¹Q⁻¹`, against `σ²Q⁻¹` for OLS: LAD has the
smaller scale exactly when `2f(0)σ > 1` (for `f(0), σ > 0`). -/
theorem exercise_24_4_c {f σ : ℝ} (hf : 0 < f) (hσ : 0 < σ) :
    (1 / 2 * (1 - 1 / 2) / f ^ 2 = 1 / (4 * f ^ 2)) ∧
      (1 / (4 * f ^ 2) < σ ^ 2 ↔ 1 < 2 * f * σ) := by
  refine ⟨by ring, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  constructor
  · intro h
    nlinarith [mul_pos hf hσ]
  · intro h
    nlinarith [mul_pos hf hσ]

/-- **Exercise 24.5** (Hansen, p. 810): OLS maximises `R² = 1 − SSR/SST` over all coefficient
vectors: if `β̂` solves the normal equations `Σᵢ Xᵢ(Yᵢ − Xᵢ'β̂) = 0` and `SST > 0`, every `b`
(the LAD estimate included) has `R²(b) ≤ R²(β̂)`. A higher `R²` for OLS is automatic and is no
reason to prefer OLS: the colleague is not correct. -/
theorem exercise_24_5 {n k : ℕ} (Y : Fin n → ℝ) (X : Fin n → Fin k → ℝ) {βh : Fin k → ℝ}
    (hNE : ∀ j, ∑ i, X i j * (Y i - X i ⬝ᵥ βh) = 0) {SST : ℝ} (hSST : 0 < SST)
    (b : Fin k → ℝ) :
    1 - (∑ i, (Y i - X i ⬝ᵥ b) ^ 2) / SST ≤ 1 - (∑ i, (Y i - X i ⬝ᵥ βh) ^ 2) / SST := by
  have hcross : ∑ i, (Y i - X i ⬝ᵥ βh) * (X i ⬝ᵥ (βh - b)) = 0 := by
    have e : ∀ i, (Y i - X i ⬝ᵥ βh) * (X i ⬝ᵥ (βh - b)) =
        ∑ j, (βh - b) j * (X i j * (Y i - X i ⬝ᵥ βh)) := by
      intro i
      rw [show X i ⬝ᵥ (βh - b) = ∑ j, X i j * (βh - b) j from rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, hNE j, mul_zero]
  have hdecomp : ∑ i, (Y i - X i ⬝ᵥ b) ^ 2 =
      ∑ i, (Y i - X i ⬝ᵥ βh) ^ 2 + ∑ i, (X i ⬝ᵥ (βh - b)) ^ 2 := by
    have e : ∀ i, (Y i - X i ⬝ᵥ b) ^ 2 = (Y i - X i ⬝ᵥ βh) ^ 2 +
        2 * ((Y i - X i ⬝ᵥ βh) * (X i ⬝ᵥ (βh - b))) + (X i ⬝ᵥ (βh - b)) ^ 2 := by
      intro i
      rw [dotProduct_sub]
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  have hnn : 0 ≤ ∑ i, (X i ⬝ᵥ (βh - b)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [hdecomp]
  have : (∑ i, (Y i - X i ⬝ᵥ βh) ^ 2) / SST ≤
      (∑ i, (Y i - X i ⬝ᵥ βh) ^ 2 + ∑ i, (X i ⬝ᵥ (βh - b)) ^ 2) / SST :=
    div_le_div_of_nonneg_right (by linarith) hSST.le
  linarith

/-- **Exercise 24.8** (Hansen, p. 810): with a binary regressor the conditional quantile is
linear: `Q_τ[Y | X = x] = q(0) + (q(1) − q(0))x` for `x ∈ {0, 1}`. -/
theorem exercise_24_8 (q : ℝ → ℝ) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    q x = q 0 + (q 1 - q 0) * x := by
  rcases hx with rfl | rfl <;> ring

/-- **Exercise 24.9** (Hansen, p. 810): with two binary regressors the conditional quantile is
the saturated model `Q_τ[Y | X₁, X₂] = a + bX₁ + cX₂ + dX₁X₂` with `a = q(0,0)`,
`b = q(1,0) − q(0,0)`, `c = q(0,1) − q(0,0)`, `d = q(1,1) − q(1,0) − q(0,1) + q(0,0)`. -/
theorem exercise_24_9 (q : ℝ → ℝ → ℝ) {x₁ x₂ : ℝ} (h₁ : x₁ = 0 ∨ x₁ = 1)
    (h₂ : x₂ = 0 ∨ x₂ = 1) :
    q x₁ x₂ = q 0 0 + (q 1 0 - q 0 0) * x₁ + (q 0 1 - q 0 0) * x₂ +
      (q 1 1 - q 1 0 - q 0 1 + q 0 0) * (x₁ * x₂) := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> ring

end Hansen.QuantileRegression

set_option linter.style.longLine false
#print axioms Hansen.QuantileRegression.sgnH
#print axioms Hansen.QuantileRegression.psiTau
#print axioms Hansen.QuantileRegression.sgnH_eq
#print axioms Hansen.QuantileRegression.hasDerivAt_abs_sgn
#print axioms Hansen.QuantileRegression.checkFn_eq_mul_psi
#print axioms Hansen.QuantileRegression.eq_24_10
#print axioms Hansen.QuantileRegression.checkFn_half
#print axioms Hansen.QuantileRegression.psiTau_of_neg
#print axioms Hansen.QuantileRegression.psiTau_of_nonneg
#print axioms Hansen.QuantileRegression.psiTau_abs_le
#print axioms Hansen.QuantileRegression.psiTau_half
#print axioms Hansen.QuantileRegression.hasDerivAt_checkFn
#print axioms Hansen.QuantileRegression.continuous_checkFn
#print axioms Hansen.QuantileRegression.abs_checkFn_le
#print axioms Hansen.QuantileRegression.checkFn_le_abs
#print axioms Hansen.QuantileRegression.checkFn_lipschitz
#print axioms Hansen.QuantileRegression.checkFn_subgrad
#print axioms Hansen.QuantileRegression.checkFn_subgrad'
#print axioms Hansen.QuantileRegression.check_tilt_iff
#print axioms Hansen.QuantileRegression.check_tilt_printed_false
#print axioms Hansen.QuantileRegression.qrCrit
#print axioms Hansen.QuantileRegression.ladCrit
#print axioms Hansen.QuantileRegression.ladCrit_eq
#print axioms Hansen.QuantileRegression.qrCrit_convex
#print axioms Hansen.QuantileRegression.qrCrit_continuous
#print axioms Hansen.QuantileRegression.qrCrit_argmin_convex
#print axioms Hansen.QuantileRegression.qrCrit_affine_of_sign
#print axioms Hansen.QuantileRegression.lad_nonunique
#print axioms Hansen.QuantileRegression.qr_lp_le
#print axioms Hansen.QuantileRegression.qr_lp_attained
#print axioms Hansen.QuantileRegression.eq_24_17
#print axioms Hansen.QuantileRegression.psiTau_sub_eq
#print axioms Hansen.QuantileRegression.pop_integrable_psi
#print axioms Hansen.QuantileRegression.pop_integral_psi
#print axioms Hansen.QuantileRegression.pop_integral_psi'
#print axioms Hansen.QuantileRegression.pop_integral_sgn
#print axioms Hansen.QuantileRegression.pop_integral_sgn_noatom
#print axioms Hansen.QuantileRegression.pop_integrable_check
#print axioms Hansen.QuantileRegression.pop_bound_left
#print axioms Hansen.QuantileRegression.pop_bound_right
#print axioms Hansen.QuantileRegression.pop_isMinOn_of_le
#print axioms Hansen.QuantileRegression.pop_Iio_le_of_forall
#print axioms Hansen.QuantileRegression.pop_le_Iic_of_forall
#print axioms Hansen.QuantileRegression.pop_le_of_isMinOn
#print axioms Hansen.QuantileRegression.pop_isMinOn_iff
#print axioms Hansen.QuantileRegression.quantile_bracket
#print axioms Hansen.QuantileRegression.quantile_isMinOn
#print axioms Hansen.QuantileRegression.quantile_Iio_eq
#print axioms Hansen.QuantileRegression.pop_eq_24_11
#print axioms Hansen.QuantileRegression.theorem_24_2_unique
#print axioms Hansen.QuantileRegression.cdf_continuousAt_of_noatom
#print axioms Hansen.QuantileRegression.pop_hasDerivAt
#print axioms Hansen.QuantileRegression.pop_hasDerivAt_neg_psi
#print axioms Hansen.QuantileRegression.pop_deriv_printed_false
#print axioms Hansen.QuantileRegression.pop_abs_eq
#print axioms Hansen.QuantileRegression.pop_hasDerivAt_abs
#print axioms Hansen.QuantileRegression.pop_deriv_abs_printed_false
#print axioms Hansen.QuantileRegression.theorem_24_2_eq_24_11
#print axioms Hansen.QuantileRegression.theorem_24_2_eq_24_12
#print axioms Hansen.QuantileRegression.theorem_24_1_eq_24_2
#print axioms Hansen.QuantileRegression.theorem_24_1_eq_24_3
#print axioms Hansen.QuantileRegression.theorem_24_1_unique
#print axioms Hansen.QuantileRegression.flatLaw
#print axioms Hansen.QuantileRegression.flatLaw_isProb
#print axioms Hansen.QuantileRegression.flatLaw_noatom
#print axioms Hansen.QuantileRegression.flatLaw_integrable
#print axioms Hansen.QuantileRegression.flatLaw_cdf
#print axioms Hansen.QuantileRegression.theorem_24_1_unique_printed_false
#print axioms Hansen.QuantileRegression.quantile_map_galois
#print axioms Hansen.QuantileRegression.quantile_map_eq
#print axioms Hansen.QuantileRegression.quantile_map_eq_of_continuous
#print axioms Hansen.QuantileRegression.quantile_mono_tau
#print axioms Hansen.QuantileRegression.unifIcc_isProb
#print axioms Hansen.QuantileRegression.equivariance_printed_false
#print axioms Hansen.QuantileRegression.quantile_location
#print axioms Hansen.QuantileRegression.quantiles_parallel
#print axioms Hansen.QuantileRegression.quantile_gaussian
#print axioms Hansen.QuantileRegression.quantile_random_coef
#print axioms Hansen.QuantileRegression.random_coef_hyperbola
#print axioms Hansen.QuantileRegression.random_coef_not_parabolic
#print axioms Hansen.QuantileRegression.condQuantile
#print axioms Hansen.QuantileRegression.measurable_condQuantile
#print axioms Hansen.QuantileRegression.def_24_2
#print axioms Hansen.QuantileRegression.condQuantile_mono
#print axioms Hansen.QuantileRegression.condQuantile_comp
#print axioms Hansen.QuantileRegression.measurable_psiTau
#print axioms Hansen.QuantileRegression.measurable_sgnH
#print axioms Hansen.QuantileRegression.abs_sgnH_le
#print axioms Hansen.QuantileRegression.theorem_24_2_eq_24_13
#print axioms Hansen.QuantileRegression.theorem_24_1_eq_24_4
#print axioms Hansen.QuantileRegression.condDistrib_integrable_id
#print axioms Hansen.QuantileRegression.cond_check_condExp
#print axioms Hansen.QuantileRegression.theorem_24_2_eq_24_14
#print axioms Hansen.QuantileRegression.theorem_24_1_eq_24_5
#print axioms Hansen.QuantileRegression.integrable_check_lin
#print axioms Hansen.QuantileRegression.check_lin_eq_iterated
#print axioms Hansen.QuantileRegression.theorem_24_2_eq_24_15
#print axioms Hansen.QuantileRegression.theorem_24_1_eq_24_6
#print axioms Hansen.QuantileRegression.eq_24_16_foc
#print axioms Hansen.QuantileRegression.eq_24_8
#print axioms Hansen.QuantileRegression.eq_24_16_foc_needs_noatom
#print axioms Hansen.QuantileRegression.condDistrib_comp_dep
#print axioms Hansen.QuantileRegression.causal_core
#print axioms Hansen.QuantileRegression.theorem_24_5_qreg
#print axioms Hansen.QuantileRegression.theorem_24_5_qte
#print axioms Hansen.QuantileRegression.theorem_24_5
#print axioms Hansen.QuantileRegression.theorem_24_5_ae
#print axioms Hansen.QuantileRegression.exercise_24_12
#print axioms Hansen.QuantileRegression.random_coef_repr
#print axioms Hansen.QuantileRegression.random_coef_repr_linear
#print axioms Hansen.QuantileRegression.omegaTau
#print axioms Hansen.QuantileRegression.qMat
#print axioms Hansen.QuantileRegression.qTau
#print axioms Hansen.QuantileRegression.vTau
#print axioms Hansen.QuantileRegression.psiTau_sq
#print axioms Hansen.QuantileRegression.psi_sq_integral
#print axioms Hansen.QuantileRegression.psi_sq_cond
#print axioms Hansen.QuantileRegression.exercise_24_11
#print axioms Hansen.QuantileRegression.eq_24_19
#print axioms Hansen.QuantileRegression.eq_24_19_posDef
#print axioms Hansen.QuantileRegression.qTau_quadForm
#print axioms Hansen.QuantileRegression.qTau_posDef_of_set
#print axioms Hansen.QuantileRegression.vTau_correct
#print axioms Hansen.QuantileRegression.vTau_indep
#print axioms Hansen.QuantileRegression.vTau_indep_sigma
#print axioms Hansen.QuantileRegression.qHat
#print axioms Hansen.QuantileRegression.qHatTau
#print axioms Hansen.QuantileRegression.omegaHat
#print axioms Hansen.QuantileRegression.omegaHatPrinted
#print axioms Hansen.QuantileRegression.omegaHat_printed_eq
#print axioms Hansen.QuantileRegression.omegaHat_printed_false
#print axioms Hansen.QuantileRegression.psd_vecMulVec_self
#print axioms Hansen.QuantileRegression.omegaHat_posSemidef
#print axioms Hansen.QuantileRegression.qHatTau_posSemidef
#print axioms Hansen.QuantileRegression.qHat_tau_scalar
#print axioms Hansen.QuantileRegression.omegaHatCluster
#print axioms Hansen.QuantileRegression.omegaHatCluster_posSemidef
#print axioms Hansen.QuantileRegression.omegaHatCluster_singletons
#print axioms Hansen.QuantileRegression.knightR
#print axioms Hansen.QuantileRegression.knightR_nonneg
#print axioms Hansen.QuantileRegression.knightR_le
#print axioms Hansen.QuantileRegression.measurable_knightR
#print axioms Hansen.QuantileRegression.abs_knightR_le
#print axioms Hansen.QuantileRegression.knightR_integral
#print axioms Hansen.QuantileRegression.knightR_integral_ge
#print axioms Hansen.QuantileRegression.cond_iterated
#print axioms Hansen.QuantileRegression.noatom_resid
#print axioms Hansen.QuantileRegression.beta_tau_unique
#print axioms Hansen.QuantileRegression.eq_24_22_bound
#print axioms Hansen.QuantileRegression.eq_24_22_printed_false
#print axioms Hansen.QuantileRegression.qrRho
#print axioms Hansen.QuantileRegression.mObjective_qrRho
#print axioms Hansen.QuantileRegression.continuous_qrRho
#print axioms Hansen.QuantileRegression.measurable_qrRho
#print axioms Hansen.QuantileRegression.qrRho_dominated
#print axioms Hansen.QuantileRegression.mObjective_qrRho_convex
#print axioms Hansen.QuantileRegression.theorem_24_3
#print axioms Hansen.QuantileRegression.theorem_24_3_convex
#print axioms Hansen.QuantileRegression.dot_mulVec_symm
#print axioms Hansen.QuantileRegression.quad_lower_bound
#print axioms Hansen.QuantileRegression.quad_expand
#print axioms Hansen.QuantileRegression.argmin_close
#print axioms Hansen.QuantileRegression.knightR_convex
#print axioms Hansen.QuantileRegression.knightR_integral_le
#print axioms Hansen.QuantileRegression.knightR_integral_tendsto
#print axioms Hansen.QuantileRegression.knightR_integral_seq
#print axioms Hansen.QuantileRegression.knightSum
#print axioms Hansen.QuantileRegression.scoreVec
#print axioms Hansen.QuantileRegression.knightSum_convex
#print axioms Hansen.QuantileRegression.measurable_knight_term
#print axioms Hansen.QuantileRegression.abs_knight_term_le
#print axioms Hansen.QuantileRegression.noatom_of_lipschitz
#print axioms Hansen.QuantileRegression.memLp_dot
#print axioms Hansen.QuantileRegression.knight_mean_tendsto
#print axioms Hansen.QuantileRegression.knight_sq_tendsto
#print axioms Hansen.QuantileRegression.knightSum_tendsto
#print axioms Hansen.QuantileRegression.wnVec
#print axioms Hansen.QuantileRegression.knightSum_identity
#print axioms Hansen.QuantileRegression.knightSum_isMinOn
#print axioms Hansen.QuantileRegression.measurable_scoreVec
#print axioms Hansen.QuantileRegression.wn_clt
#print axioms Hansen.QuantileRegression.norm_ofLp_le
#print axioms Hansen.QuantileRegression.lipschitz_toLp
#print axioms Hansen.QuantileRegression.theorem_24_4_bahadur
#print axioms Hansen.QuantileRegression.theorem_24_4
#print axioms Hansen.QuantileRegression.instU
#print axioms Hansen.QuantileRegression.instP
#print axioms Hansen.QuantileRegression.instClamp
#print axioms Hansen.QuantileRegression.instW
#print axioms Hansen.QuantileRegression.instβ
#print axioms Hansen.QuantileRegression.instP_isProb
#print axioms Hansen.QuantileRegression.measurable_instClamp
#print axioms Hansen.QuantileRegression.instClamp_mem
#print axioms Hansen.QuantileRegression.instW_randomSample
#print axioms Hansen.QuantileRegression.instY_law
#print axioms Hansen.QuantileRegression.instCondDistrib
#print axioms Hansen.QuantileRegression.instCdf_eq
#print axioms Hansen.QuantileRegression.instCdf_lipschitz
#print axioms Hansen.QuantileRegression.instCdf_deriv
#print axioms Hansen.QuantileRegression.instMin
#print axioms Hansen.QuantileRegression.instQ
#print axioms Hansen.QuantileRegression.instHyps
#print axioms Hansen.QuantileRegression.instMoments
#print axioms Hansen.QuantileRegression.beta_tau_unique_instance
#print axioms Hansen.QuantileRegression.instB_compact
#print axioms Hansen.QuantileRegression.instClamp_dist
#print axioms Hansen.QuantileRegression.instGlobal
#print axioms Hansen.QuantileRegression.instEstimator
#print axioms Hansen.QuantileRegression.theorem_24_3_instance
#print axioms Hansen.QuantileRegression.theorem_24_4_instance
#print axioms Hansen.QuantileRegression.exercise_24_3
#print axioms Hansen.QuantileRegression.exercise_24_3_atoms
#print axioms Hansen.QuantileRegression.exercise_24_4_a
#print axioms Hansen.QuantileRegression.exercise_24_4_b_ols
#print axioms Hansen.QuantileRegression.exercise_24_4_b_lad
#print axioms Hansen.QuantileRegression.exercise_24_4_c
#print axioms Hansen.QuantileRegression.exercise_24_5
#print axioms Hansen.QuantileRegression.exercise_24_8
#print axioms Hansen.QuantileRegression.exercise_24_9
