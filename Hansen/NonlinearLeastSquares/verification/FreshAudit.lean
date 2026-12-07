import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Exponential
import HANMEstimators.Consistency
import HANConditionalExpectation.CEF
import HANMEstimators.Normality
import HANMEstimators.Examples
import HAYExtremumEstimators.NLSGMM
import HANMEstimators.Covariance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import EMFAsymptotics.DeltaMethod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Nonlinear regression models: Box–Cox, CES, regression kink, concentration (Hansen §§23.1, 23.3)

Hansen, *Econometrics* (2022), §23.1, pp. 772–773, and the concentration (profiling) remark of
§23.3, pp. 774–775.

* **Box–Cox** (23.1): `boxCox λ x = (x^λ − 1)/λ` (`λ ≠ 0`), `log x` (`λ = 0`). It nests the
  linear (`boxCox_one`: `x − 1`) and logarithmic (`boxCox_zero`) cases and is continuous in `λ`
  at `0` (`boxCox_continuousAt_zero`). Its `λ`-derivative is `(x^λ log x − x^(λ))/λ` for
  `λ ≠ 0` (`boxCox_hasDerivAt`, also in Hansen's estimated form
  `(1 − x^λ + λ x^λ log x)/λ²`, `boxCox_deriv_alt`) and `(log x)²/2` at `λ = 0`
  (`boxCox_hasDerivAt_zero`): these are the third entry of `m_θ` in §23.5.
* **CES** (23.3): `ces`, the regression form `log Y = β + (ν/ρ) log(αX₁^ρ + (1 − α)X₂^ρ) + e`
  when `log A = β + e` (`eq_23_3`, and `eq_23_3_cobbDouglas` at `ρ = 0`); continuity at `ρ = 0`
  (the Cobb–Douglas case is the limit, `ces_tendsto_cobbDouglas`); the linear case `ρ = ν = 1`
  (`ces_linear`); the Leontief limit `ρ → −∞` (`ces_tendsto_leontief`); the elasticity
  `σ = 1/(1 − ρ)` exceeds `1` iff `ρ > 0` and is below `1` iff `ρ < 0` (`ces_sigma_gt_one`,
  `ces_sigma_lt_one`).
* **Regression kink** (23.4): `kinkFn`, linear in `(β₁, …, β₄)` (`kink_linear`), continuous in
  `X` (`kink_continuous`), with slope `β₁` below and `β₂` above the kink `c` (`kink_slope_left`,
  `kink_slope_right`). Hansen's negative part `(a)₋` is `min(a, 0)`, the reading under which
  "the slopes are `β₁` and `β₂` on the two sides of the kink".
* **Concentration** (§23.3): minimising `S(β, λ)` jointly is minimising the concentrated
  criterion `S*(λ) = S(β*(λ), λ)` (`concentration`, `concentration_converse`).
-/

namespace Hansen.NonlinearLeastSquares

open Filter Topology

/-! ### The Box–Cox transformation (23.1) -/

/-- Hansen, (23.1), p. 772: the **Box–Cox transformation** of `x > 0`,
`x^(λ) = (x^λ − 1)/λ` if `λ ≠ 0` and `log x` if `λ = 0`. -/
noncomputable def boxCox (lam x : ℝ) : ℝ := if lam = 0 then Real.log x else (x ^ lam - 1) / lam

/-- Hansen, (23.1): at `λ = 0` the Box–Cox transformation is the logarithm. -/
theorem boxCox_zero (x : ℝ) : boxCox 0 x = Real.log x := by simp [boxCox]

/-- Hansen, (23.1): for `λ ≠ 0`, `x^(λ) = (x^λ − 1)/λ`. -/
theorem boxCox_of_ne {lam : ℝ} (h : lam ≠ 0) (x : ℝ) : boxCox lam x = (x ^ lam - 1) / lam := by
  simp [boxCox, h]

/-- Hansen, p. 772: "The Box–Cox transformation continuously nests linear (`λ = 1`)":
`x^(1) = x − 1`. -/
theorem boxCox_one (x : ℝ) : boxCox 1 x = x - 1 := by simp [boxCox]

/-- Hansen, p. 772: the Box–Cox transformation for `λ ≠ 0` as `(exp(λ log x) − 1)/λ`. -/
theorem boxCox_eq_exp {lam x : ℝ} (hx : 0 < x) (h : lam ≠ 0) :
    boxCox lam x = (Real.exp (lam * Real.log x) - 1) / lam := by
  rw [boxCox_of_ne h, Real.rpow_def_of_pos hx, mul_comm]

/-- Hansen, p. 772: the Box–Cox transformation *continuously* nests the logarithm:
`x^(λ) → log x` as `λ → 0` (for `x > 0`). -/
theorem boxCox_continuousAt_zero {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun lam => boxCox lam x) 0 := by
  have hd : HasDerivAt (fun l : ℝ => x ^ l) (x ^ (0 : ℝ) * Real.log x) 0 :=
    (Real.hasStrictDerivAt_const_rpow hx 0).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  simp only [Real.rpow_zero, one_mul] at hd
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, boxCox_zero]
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [boxCox_of_ne ht, zero_add, smul_eq_mul, div_eq_inv_mul]

/-- Hansen, §23.5, p. 778: for `λ ≠ 0`,
`∂x^(λ)/∂λ = (x^λ log x − x^(λ))/λ` (`x > 0`). -/
theorem boxCox_hasDerivAt {lam x : ℝ} (hx : 0 < x) (hl : lam ≠ 0) :
    HasDerivAt (fun l => boxCox l x) ((x ^ lam * Real.log x - boxCox lam x) / lam) lam := by
  have h1 : HasDerivAt (fun l : ℝ => (x ^ l - 1) / l)
      (((x ^ lam * Real.log x) * lam - (x ^ lam - 1) * 1) / lam ^ 2) lam :=
    ((Real.hasStrictDerivAt_const_rpow hx lam).hasDerivAt.sub_const 1).div (hasDerivAt_id lam) hl
  have heq : (fun l => boxCox l x) =ᶠ[𝓝 lam] fun l : ℝ => (x ^ l - 1) / l := by
    filter_upwards [isOpen_ne.mem_nhds hl] with l hl'
    exact boxCox_of_ne hl' x
  refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [boxCox_of_ne hl]
  field_simp

/-- Hansen, §23.5, p. 778: the estimated third entry `(1 − x^λ + λ x^λ log x)/λ²` equals
`(x^λ log x − x^(λ))/λ` (`λ ≠ 0`). -/
theorem boxCox_deriv_alt {lam x : ℝ} (hl : lam ≠ 0) :
    (x ^ lam * Real.log x - boxCox lam x) / lam =
      (1 - x ^ lam + lam * x ^ lam * Real.log x) / lam ^ 2 := by
  rw [boxCox_of_ne hl]
  field_simp
  ring

/-- The second-order exponential bound behind `boxCox_hasDerivAt_zero`:
`|(e^{tL} − 1 − tL)/t² − L²/2| ≤ |L|³|t|` when `|tL| ≤ 1`, `t ≠ 0`. -/
theorem boxCox_exp_bound {t L : ℝ} (ht : t ≠ 0) (h1 : |t * L| ≤ 1) :
    |(Real.exp (t * L) - 1 - t * L) / t ^ 2 - L ^ 2 / 2| ≤ |L| ^ 3 * |t| := by
  have hb : |Real.exp (t * L) - (1 + t * L + (t * L) ^ 2 / 2)| ≤ |t * L| ^ 3 * (2 / 9) := by
    have h := Real.exp_bound h1 (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    convert h using 2
    rw [abs_mul, mul_pow]
  have ht2 : 0 < t ^ 2 := by positivity
  have hid : (Real.exp (t * L) - 1 - t * L) / t ^ 2 - L ^ 2 / 2 =
      (Real.exp (t * L) - (1 + t * L + (t * L) ^ 2 / 2)) / t ^ 2 := by
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
  refine hb.trans ?_
  rw [abs_mul, mul_pow]
  have : |t| ^ 3 = |t| * t ^ 2 := by rw [pow_succ, sq_abs]; ring
  rw [this]
  have hL : 0 ≤ |L| ^ 3 := by positivity
  have hT : 0 ≤ |t| * t ^ 2 := by positivity
  nlinarith

/-- Hansen, §23.5, p. 778, "for `λ = 0` the third entry is `log²(x)/2`": the Box–Cox
transformation (23.1) is differentiable in `λ` at `λ = 0` with derivative `(log x)²/2`. -/
theorem boxCox_hasDerivAt_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun lam => boxCox lam x) (Real.log x ^ 2 / 2) 0 := by
  set L := Real.log x with hL
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_dist_tendsto_zero]
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t * L| ≤ 1 := by
    have hc : Tendsto (fun t : ℝ => |t * L|) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => |t * L| := by fun_prop
      simpa using this.tendsto 0
    exact nhdsWithin_le_nhds (hc.eventually (ge_mem_nhds one_pos))
  have hg : Tendsto (fun t : ℝ => |L| ^ 3 * |t|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ => |L| ^ 3 * |t|) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => |L| ^ 3 * |t| := by fun_prop
      simpa using this.tendsto 0
    exact tendsto_nhdsWithin_of_tendsto_nhds hc
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hg
  filter_upwards [hsmall, self_mem_nhdsWithin] with t h1 ht
  have ht' : t ≠ 0 := ht
  rw [Real.dist_eq, zero_add, boxCox_zero, boxCox_eq_exp hx ht', smul_eq_mul]
  have e : t⁻¹ * ((Real.exp (t * L) - 1) / t - L) = (Real.exp (t * L) - 1 - t * L) / t ^ 2 := by
    field_simp
  rw [e]
  exact boxCox_exp_bound ht h1

/-! ### The CES production function (23.3) -/

/-- Hansen, p. 773: the **CES production function**
`A(αX₁^ρ + (1 − α)X₂^ρ)^{ν/ρ}` for `ρ ≠ 0` and `A(X₁^α X₂^{1−α})^ν` for `ρ = 0`. -/
noncomputable def ces (A α ν ρ X₁ X₂ : ℝ) : ℝ :=
  if ρ = 0 then A * (X₁ ^ α * X₂ ^ (1 - α)) ^ ν else A * (α * X₁ ^ ρ + (1 - α) * X₂ ^ ρ) ^ (ν / ρ)

/-- The CES aggregate `αX₁^ρ + (1 − α)X₂^ρ` is positive for positive inputs and `α ∈ (0, 1)`. -/
theorem ces_inner_pos {α ρ X₁ X₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (h1 : 0 < X₁) (h2 : 0 < X₂) :
    0 < α * X₁ ^ ρ + (1 - α) * X₂ ^ ρ := by
  have := Real.rpow_pos_of_pos h1 ρ
  have := Real.rpow_pos_of_pos h2 ρ
  have : 0 < 1 - α := by linarith
  positivity

/-- Hansen, (23.3), p. 773: with `log A = β + e`, the CES function gives the regression model
`log Y = β + (ν/ρ) log(αX₁^ρ + (1 − α)X₂^ρ) + e` (`ρ ≠ 0`). -/
theorem eq_23_3 {β e α ν ρ X₁ X₂ : ℝ} (hρ : ρ ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (h1 : 0 < X₁)
    (h2 : 0 < X₂) :
    Real.log (ces (Real.exp (β + e)) α ν ρ X₁ X₂) =
      β + ν / ρ * Real.log (α * X₁ ^ ρ + (1 - α) * X₂ ^ ρ) + e := by
  have hs := ces_inner_pos (ρ := ρ) hα0 hα1 h1 h2
  simp only [ces, hρ, ↓reduceIte]
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hs _).ne',
    Real.log_exp, Real.log_rpow hs]
  ring

/-- Hansen, (23.3) at `ρ = 0` (Cobb–Douglas):
`log Y = β + ν(α log X₁ + (1 − α) log X₂) + e`. -/
theorem eq_23_3_cobbDouglas {β e α ν X₁ X₂ : ℝ} (h1 : 0 < X₁) (h2 : 0 < X₂) :
    Real.log (ces (Real.exp (β + e)) α ν 0 X₁ X₂) =
      β + ν * (α * Real.log X₁ + (1 - α) * Real.log X₂) + e := by
  have ha := Real.rpow_pos_of_pos h1 α
  have hb := Real.rpow_pos_of_pos h2 (1 - α)
  simp only [ces, ↓reduceIte]
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (mul_pos ha hb) _).ne',
    Real.log_exp, Real.log_rpow (mul_pos ha hb), Real.log_mul ha.ne' hb.ne', Real.log_rpow h1,
    Real.log_rpow h2]
  ring

/-- Hansen, p. 773, "setting `ρ = 1` and `ν = 1` we obtain a linear production function". -/
theorem ces_linear (A α X₁ X₂ : ℝ) :
    ces A α 1 1 X₁ X₂ = A * (α * X₁ + (1 - α) * X₂) := by
  simp [ces]

/-- Hansen, p. 773, "at `ρ = 0` we obtain the unit elastic Cobb–Douglas function": the CES
function is continuous in `ρ` at `0`, i.e. Cobb–Douglas is the limit of CES as `ρ → 0`. -/
theorem ces_tendsto_cobbDouglas {A α ν X₁ X₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (h1 : 0 < X₁)
    (h2 : 0 < X₂) :
    ContinuousAt (fun ρ => ces A α ν ρ X₁ X₂) 0 := by
  set c := α * Real.log X₁ + (1 - α) * Real.log X₂ with hc
  -- `g(ρ) = log(αX₁^ρ + (1 − α)X₂^ρ)` has `g(0) = 0` and `g'(0) = c`
  have hs : HasDerivAt (fun ρ : ℝ => α * X₁ ^ ρ + (1 - α) * X₂ ^ ρ)
      (α * (X₁ ^ (0 : ℝ) * Real.log X₁) + (1 - α) * (X₂ ^ (0 : ℝ) * Real.log X₂)) 0 :=
    ((Real.hasStrictDerivAt_const_rpow h1 0).hasDerivAt.const_mul α).add
      ((Real.hasStrictDerivAt_const_rpow h2 0).hasDerivAt.const_mul (1 - α))
  have hs0 : α * X₁ ^ (0 : ℝ) + (1 - α) * X₂ ^ (0 : ℝ) = 1 := by simp
  have hg := hs.log (by simp)
  rw [hs0, div_one] at hg
  simp only [Real.rpow_zero, one_mul] at hg
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg
  simp only [zero_add, Real.rpow_zero, mul_one, add_sub_cancel, Real.log_one, sub_zero,
    smul_eq_mul] at hg
  -- `ces ρ = A exp(ν ρ⁻¹ g(ρ))` for `ρ ≠ 0`
  have hlim : Tendsto (fun ρ : ℝ => A * Real.exp (ν * (ρ⁻¹ * Real.log (α * X₁ ^ ρ +
      (1 - α) * X₂ ^ ρ)))) (𝓝[≠] 0) (𝓝 (A * Real.exp (ν * c))) :=
    ((Real.continuous_exp.tendsto _).comp (hg.const_mul ν)).const_mul A
  have hval : ces A α ν 0 X₁ X₂ = A * Real.exp (ν * c) := by
    have ha := Real.rpow_pos_of_pos h1 α
    have hb := Real.rpow_pos_of_pos h2 (1 - α)
    simp only [ces, ↓reduceIte]
    rw [Real.rpow_def_of_pos (mul_pos ha hb), Real.log_mul ha.ne' hb.ne',
      Real.log_rpow h1, Real.log_rpow h2, hc]
    ring_nf
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hval]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ' : ρ ≠ 0 := hρ
  simp only [ces, hρ', ↓reduceIte]
  rw [Real.rpow_def_of_pos (ces_inner_pos hα0 hα1 h1 h2)]
  ring_nf

/-- Hansen, p. 773, "taking the limit `ρ → −∞` we obtain the Leontief production function":
`A(αX₁^ρ + (1 − α)X₂^ρ)^{ν/ρ} → A min(X₁, X₂)^ν` as `ρ → −∞`. -/
theorem ces_tendsto_leontief {A α ν X₁ X₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (h1 : 0 < X₁)
    (h2 : 0 < X₂) :
    Tendsto (fun ρ => ces A α ν ρ X₁ X₂) atBot (𝓝 (A * min X₁ X₂ ^ ν)) := by
  set m := min X₁ X₂ with hm
  have hm0 : 0 < m := lt_min h1 h2
  set w := min α (1 - α) with hw
  have hw0 : 0 < w := lt_min hα0 (by linarith)
  have hbounds : ∀ ρ : ℝ, ρ < 0 → w * m ^ ρ ≤ α * X₁ ^ ρ + (1 - α) * X₂ ^ ρ ∧
      α * X₁ ^ ρ + (1 - α) * X₂ ^ ρ ≤ m ^ ρ := by
    intro ρ hρ
    have e1 : X₁ ^ ρ ≤ m ^ ρ := Real.rpow_le_rpow_of_nonpos hm0 (min_le_left _ _) hρ.le
    have e2 : X₂ ^ ρ ≤ m ^ ρ := Real.rpow_le_rpow_of_nonpos hm0 (min_le_right _ _) hρ.le
    have p1 := Real.rpow_pos_of_pos h1 ρ
    have p2 := Real.rpow_pos_of_pos h2 ρ
    have hα1' : 0 < 1 - α := by linarith
    refine ⟨?_, by nlinarith⟩
    rcases le_total X₁ X₂ with h | h
    · have hmx : m = X₁ := min_eq_left h
      have : w ≤ α := min_le_left _ _
      rw [hmx]
      nlinarith
    · have hmx : m = X₂ := min_eq_right h
      have : w ≤ 1 - α := min_le_right _ _
      rw [hmx]
      nlinarith
  have hlim : Tendsto (fun ρ : ℝ => ρ⁻¹ * Real.log (α * X₁ ^ ρ + (1 - α) * X₂ ^ ρ)) atBot
      (𝓝 (Real.log m)) := by
    have hup : Tendsto (fun ρ : ℝ => Real.log m + Real.log w * ρ⁻¹) atBot (𝓝 (Real.log m)) := by
      have := (tendsto_inv_atBot_zero (𝕜 := ℝ)).const_mul (Real.log w)
      simpa using this.const_add (Real.log m)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_lt_atBot 0] with ρ hρ
      obtain ⟨-, hb⟩ := hbounds ρ hρ
      have hl : Real.log (α * X₁ ^ ρ + (1 - α) * X₂ ^ ρ) ≤ ρ * Real.log m := by
        rw [← Real.log_rpow hm0]
        exact Real.log_le_log (ces_inner_pos hα0 hα1 h1 h2) hb
      have hi : ρ⁻¹ ≤ 0 := inv_nonpos.2 hρ.le
      have := mul_le_mul_of_nonpos_left hl hi
      rwa [← mul_assoc, inv_mul_cancel₀ hρ.ne, one_mul] at this
    · filter_upwards [eventually_lt_atBot 0] with ρ hρ
      obtain ⟨hb, -⟩ := hbounds ρ hρ
      have hl : Real.log w + ρ * Real.log m ≤ Real.log (α * X₁ ^ ρ + (1 - α) * X₂ ^ ρ) := by
        rw [← Real.log_rpow hm0, ← Real.log_mul hw0.ne' (Real.rpow_pos_of_pos hm0 ρ).ne']
        exact Real.log_le_log (mul_pos hw0 (Real.rpow_pos_of_pos hm0 ρ)) hb
      have hi : ρ⁻¹ ≤ 0 := inv_nonpos.2 hρ.le
      have := mul_le_mul_of_nonpos_left hl hi
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hρ.ne, one_mul] at this
      linarith
  have hexp : Tendsto (fun ρ : ℝ => A * Real.exp (ν * (ρ⁻¹ *
      Real.log (α * X₁ ^ ρ + (1 - α) * X₂ ^ ρ)))) atBot (𝓝 (A * Real.exp (ν * Real.log m))) :=
    ((Real.continuous_exp.tendsto _).comp (hlim.const_mul ν)).const_mul A
  rw [Real.rpow_def_of_pos hm0, mul_comm (Real.log m)]
  refine hexp.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with ρ hρ
  simp only [ces, hρ.ne, ↓reduceIte]
  rw [Real.rpow_def_of_pos (ces_inner_pos hα0 hα1 h1 h2)]
  ring_nf

/-- Hansen, p. 773: the elasticity of substitution `σ = 1/(1 − ρ)` satisfies `σ > 1` iff
`ρ > 0` (for `ρ < 1`). -/
theorem ces_sigma_gt_one {ρ : ℝ} (h : ρ < 1) : 1 < 1 / (1 - ρ) ↔ 0 < ρ := by
  have h' : 0 < 1 - ρ := by linarith
  rw [lt_div_iff₀ h']
  constructor <;> intro <;> linarith

/-- Hansen, p. 773: `σ = 1/(1 − ρ) < 1` iff `ρ < 0` (for `ρ < 1`). -/
theorem ces_sigma_lt_one {ρ : ℝ} (h : ρ < 1) : 1 / (1 - ρ) < 1 ↔ ρ < 0 := by
  have h' : 0 < 1 - ρ := by linarith
  rw [div_lt_iff₀ h']
  constructor <;> intro <;> linarith

/-! ### The regression kink model (23.4) -/

/-- Hansen, (23.4), p. 773: the regression kink function
`β₁(X − c)₋ + β₂(X − c)₊ + β₃ Y_{t−1} + β₄` with `(a)₋ = min(a, 0)`, `(a)₊ = max(a, 0)`. -/
noncomputable def kinkFn (β₁ β₂ β₃ β₄ c x y : ℝ) : ℝ :=
  β₁ * min (x - c) 0 + β₂ * max (x - c) 0 + β₃ * y + β₄

/-- Hansen, p. 773: the kink regression function is linear in `(β₁, β₂, β₃, β₄)`: it is the inner
product of the coefficients with the regressor `((X − c)₋, (X − c)₊, Y_{t−1}, 1)`. -/
theorem kink_linear (β₁ β₂ β₃ β₄ c x y : ℝ) :
    kinkFn β₁ β₂ β₃ β₄ c x y =
      β₁ * min (x - c) 0 + β₂ * max (x - c) 0 + β₃ * y + β₄ * 1 := by
  rw [kinkFn, mul_one]

/-- Hansen, p. 773: the regression kink function is a continuous (piecewise linear) function of
the regressor. -/
theorem kink_continuous (β₁ β₂ β₃ β₄ c y : ℝ) :
    Continuous fun x => kinkFn β₁ β₂ β₃ β₄ c x y := by
  unfold kinkFn
  fun_prop

/-- Hansen, p. 773: below the kink (`X < c`) the slope is `β₁`. -/
theorem kink_slope_left {β₁ β₂ β₃ β₄ c x : ℝ} (y : ℝ) (hx : x < c) :
    HasDerivAt (fun x => kinkFn β₁ β₂ β₃ β₄ c x y) β₁ x := by
  have h : (fun x => kinkFn β₁ β₂ β₃ β₄ c x y) =ᶠ[𝓝 x] fun x => β₁ * (x - c) + β₃ * y + β₄ := by
    filter_upwards [Iio_mem_nhds hx] with z hz
    have hz' : z - c ≤ 0 := by linarith [Set.mem_Iio.1 hz]
    rw [kinkFn, min_eq_left hz', max_eq_right hz', mul_zero, add_zero]
  have hd : HasDerivAt (fun x => β₁ * (x - c) + β₃ * y + β₄) β₁ x := by
    have := (((hasDerivAt_id x).sub_const c).const_mul β₁).add_const (β₃ * y + β₄)
    simpa [add_assoc] using this
  exact hd.congr_of_eventuallyEq h

/-- Hansen, p. 773: above the kink (`X > c`) the slope is `β₂`. -/
theorem kink_slope_right {β₁ β₂ β₃ β₄ c x : ℝ} (y : ℝ) (hx : c < x) :
    HasDerivAt (fun x => kinkFn β₁ β₂ β₃ β₄ c x y) β₂ x := by
  have h : (fun x => kinkFn β₁ β₂ β₃ β₄ c x y) =ᶠ[𝓝 x] fun x => β₂ * (x - c) + β₃ * y + β₄ := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    have hz' : 0 ≤ z - c := by linarith [Set.mem_Ioi.1 hz]
    rw [kinkFn, min_eq_right hz', max_eq_left hz', mul_zero, zero_add]
  have hd : HasDerivAt (fun x => β₂ * (x - c) + β₃ * y + β₄) β₂ x := by
    have := (((hasDerivAt_id x).sub_const c).const_mul β₂).add_const (β₃ * y + β₄)
    simpa [add_assoc] using this
  exact hd.congr_of_eventuallyEq h

/-! ### Concentration (§23.3) -/

/-- Hansen, §23.3, pp. 774–775 (concentration or profiling): if `β*(λ)` minimises `S(·, λ)` over
`Θ_β` for each `λ ∈ Θ_λ` and `λ̂` minimises the concentrated criterion `S*(λ) = S(β*(λ), λ)`,
then `(β*(λ̂), λ̂)` minimises `S` jointly over `Θ_β × Θ_λ`. -/
theorem concentration {B L : Type*} {S : B → L → ℝ} {Θβ : Set B} {ΘL : Set L} {bs : L → B}
    (hbs : ∀ l ∈ ΘL, IsMinOn (fun b => S b l) Θβ (bs l)) {lh : L}
    (hmin : IsMinOn (fun l => S (bs l) l) ΘL lh) :
    IsMinOn (fun θ : B × L => S θ.1 θ.2) (Θβ ×ˢ ΘL) (bs lh, lh) := by
  rw [isMinOn_iff] at hmin ⊢
  rintro ⟨b, l⟩ ⟨hb, hl⟩
  exact (hmin l hl).trans (isMinOn_iff.1 (hbs l hl) b hb)

/-- Hansen, §23.3: conversely, a joint minimiser `(β̂, λ̂)` has `λ̂` minimising the concentrated
criterion, and `S(β̂, λ̂) = S*(λ̂)`. -/
theorem concentration_converse {B L : Type*} {S : B → L → ℝ} {Θβ : Set B} {ΘL : Set L}
    {bs : L → B} (hbs' : ∀ l ∈ ΘL, bs l ∈ Θβ) (hbs : ∀ l ∈ ΘL, IsMinOn (fun b => S b l) Θβ (bs l))
    {bh : B} {lh : L} (hbh : bh ∈ Θβ) (hlh : lh ∈ ΘL)
    (hmin : IsMinOn (fun θ : B × L => S θ.1 θ.2) (Θβ ×ˢ ΘL) (bh, lh)) :
    IsMinOn (fun l => S (bs l) l) ΘL lh ∧ S bh lh = S (bs lh) lh := by
  have h1 : S (bs lh) lh ≤ S bh lh := isMinOn_iff.1 (hbs lh hlh) bh hbh
  have h2 : ∀ l ∈ ΘL, S bh lh ≤ S (bs l) l := fun l hl =>
    isMinOn_iff.1 hmin (bs l, l) ⟨hbs' l hl, hl⟩
  refine ⟨isMinOn_iff.2 fun l hl => h1.trans (h2 l hl), le_antisymm (h2 lh hlh) h1⟩

end Hansen.NonlinearLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Identification, estimation and consistency of NLLS (Hansen §§23.2–23.4, 23.10)

Hansen, *Econometrics* (2022), §§23.2–23.4, pp. 773–777, and the proof of Theorem 23.1 in §23.10,
pp. 786–787. An observation `W` (in any measurable space `E`) carries the dependent variable
`Y = yF W` and the regressors `X = xF W`; the regression function is `m(x, θ)`,
`θ ∈ ℝᵖ`. The general m-estimator theory is Hansen's Chapter 22 (`Hansen.MEstimators`, proved in
F6); following decision 1 of the programme, Chapter 23 verifies its conditions for NLLS.

* `nllsRho`, `nlls_Sn` (§23.3): NLLS is the m-estimator with `ρ = (Y − m(X, θ))²`; with a
  linear `m` it is OLS (`nlls_ols`).
* (23.5), §23.2: under correct specification `m(X, θ₀) = E[Y | X]` and `E Y² < ∞`, `θ₀`
  minimises `S(θ) = E(Y − m(X, θ))²` (`eq_23_5`, from Theorem 2.7, the CEF is the best
  predictor; `eq_23_5_decomp`: `S(θ) = S(θ₀) + E(m(X, θ₀) − m(X, θ))²`), and it is the unique
  minimiser on `Θ` iff `m(X, θ) ≠ m(X, θ₀)` with positive probability for every `θ ≠ θ₀`
  (`eq_23_5_identified`, F6 `review_7_2_2`).
* Proof of Theorem 23.1, the `c_r` step: `(Y − m(X, θ))² ≤ 2Y² + 2 m̄(X)²` (`theorem_23_1_cr`).
* **Theorem 23.1** (`theorem_23_1`): under Assumption 23.1 the NLLS estimator is consistent, a
  corollary of Theorem 22.3 (`Hansen.MEstimators.theorem_22_3`). Assumption 23.1 is stated as
  hypotheses (no bundle); measurability of `m(·, θ)`, `Y` and `X`, implicit in Hansen, is
  explicit. Non-vacuity: `theorem_23_1_instance` (i.i.d. fair coin tosses, `m(x, θ) = θ`,
  `Θ = [0, 1]`).
-/

namespace Hansen.NonlinearLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics (RandomSample)
open Econometrics.ExtremumEstimators (mObjective IsMEstimatorMin)
open Hansen.MEstimators (IsIdentifiedBy)

/-! ### The NLLS criterion -/

/-- Hansen, §23.3, p. 774: the NLLS loss `ρ(W, θ) = (Y − m(X, θ))²` of an observation `W` with
`Y = yF W` and `X = xF W`. -/
def nllsRho {E Xs T : Type*} (yF : E → ℝ) (xF : E → Xs) (m : Xs → T → ℝ) (w : E) (θ : T) : ℝ :=
  (yF w - m (xF w) θ) ^ 2

/-- Hansen, §23.3, p. 774: the sample criterion `Sₙ(θ) = (1/n) Σ (Yᵢ − m(Xᵢ, θ))²`; NLLS is the
m-estimator (F6 `mObjective`, `IsMEstimatorMin`) with `ρ = (Y − m(X, θ))²`. -/
theorem nlls_Sn {Ω E Xs T : Type*} (yF : E → ℝ) (xF : E → Xs) (m : Xs → T → ℝ)
    (W : ℕ → Ω → E) (n : ℕ) (ω : Ω) (θ : T) :
    mObjective (nllsRho yF xF m) W n ω θ =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (yF (W t ω) - m (xF (W t ω)) θ) ^ 2 := rfl

/-- Hansen, §23.3, p. 774: "It includes OLS as the special case when `m(Xᵢ, θ)` is linear in
`θ`": with `m(x, θ) = x'θ` the NLLS criterion is the OLS criterion `(1/n) Σ (Yᵢ − Xᵢ'θ)²`. -/
theorem nlls_ols {Ω E : Type*} {p : ℕ} (yF : E → ℝ) (xF : E → Fin p → ℝ) (W : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) (θ : Fin p → ℝ) :
    mObjective (nllsRho yF xF fun x θ => x ⬝ᵥ θ) W n ω θ =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (yF (W t ω) - xF (W t ω) ⬝ᵥ θ) ^ 2 := rfl

/-! ### Identification (23.5) -/

/-- Hansen, §23.2, p. 773–774: the decomposition behind (23.5): under correct specification
`E[Y | X] = m(X, θ₀)`, `S(θ) = E(Y − m(X, θ))² = S(θ₀) + E(m(X, θ₀) − m(X, θ))²`
(F6 `eq_7_2_8`). -/
theorem eq_23_5_decomp {Ω Xs T : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace Xs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → Xs} (hX : Measurable X)
    {m : Xs → T → ℝ} {θ₀ θ : T} (hm₀ : Measurable fun x => m x θ₀) (hm : Measurable fun x => m x θ)
    (hcm : P[Y | MeasurableSpace.comap X mX] =ᵐ[P] fun ω => m (X ω) θ₀) (hY : MemLp Y 2 P)
    (hL₀ : MemLp (fun ω => m (X ω) θ₀) 2 P) (hL : MemLp (fun ω => m (X ω) θ) 2 P) :
    ∫ ω, (Y ω - m (X ω) θ) ^ 2 ∂P =
      ∫ ω, (Y ω - m (X ω) θ₀) ^ 2 ∂P + ∫ ω, (m (X ω) θ₀ - m (X ω) θ) ^ 2 ∂P :=
  Econometrics.ExtremumEstimators.eq_7_2_8 hX hm₀ hm hcm hY hL₀ hL

/-- Hansen, (23.5), p. 773: "Since the conditional expectation is the best mean-squared
predictor it follows that the true parameter `θ₀` satisfies `θ₀ = argmin_Θ S(θ)`": under correct
specification and `E Y² < ∞`, `θ₀` minimises `S(θ) = E(Y − m(X, θ))²` over every `Θ ∋ θ₀`
(Hansen's Theorem 2.7, `Hansen.ConditionalExpectation.theorem_2_7_sigma`). -/
theorem eq_23_5 {Ω Xs T : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace Xs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → Xs} (hX : Measurable X)
    {m : Xs → T → ℝ} {Θ : Set T} {θ₀ : T} (hm : ∀ θ ∈ Θ, Measurable fun x => m x θ)
    (hcm : P[Y | MeasurableSpace.comap X mX] =ᵐ[P] fun ω => m (X ω) θ₀) (hY : MemLp Y 2 P)
    (hL : ∀ θ ∈ Θ, MemLp (fun ω => m (X ω) θ) 2 P) :
    IsMinOn (fun θ => ∫ ω, (Y ω - m (X ω) θ) ^ 2 ∂P) Θ θ₀ := by
  rw [isMinOn_iff]
  intro θ hθ
  have h := Hansen.ConditionalExpectation.theorem_2_7_sigma hX.comap_le hY
    (((hm θ hθ).comp (comap_measurable X)).stronglyMeasurable) (hL θ hθ)
  have e : ∫ ω, (Y ω - P[Y | MeasurableSpace.comap X mX] ω) ^ 2 ∂P =
      ∫ ω, (Y ω - m (X ω) θ₀) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hcm] with ω hω
    rw [hω]
  rwa [e] at h

/-- Hansen, §23.2, pp. 773–774: "the parameter is point identified if `θ₀` is unique": under
correct specification `θ₀ ∈ Θ` is the unique minimiser of `S` on `Θ` iff `m(X, θ) ≠ m(X, θ₀)`
with positive probability for every `θ ≠ θ₀` in `Θ` (F6 `review_7_2_2`). -/
theorem eq_23_5_identified {Ω Xs T : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace Xs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → Xs} (hX : Measurable X)
    {m : Xs → T → ℝ} {Θ : Set T} {θ₀ : T} (hθ₀ : θ₀ ∈ Θ) (hm : ∀ θ, Measurable fun x => m x θ)
    (hcm : P[Y | MeasurableSpace.comap X mX] =ᵐ[P] fun ω => m (X ω) θ₀) (hY : MemLp Y 2 P)
    (hL : ∀ θ, MemLp (fun ω => m (X ω) θ) 2 P) :
    IsIdentifiedBy (fun θ => ∫ ω, (Y ω - m (X ω) θ) ^ 2 ∂P) Θ θ₀ ↔
      ∀ θ ∈ Θ, θ ≠ θ₀ → P {ω | m (X ω) θ ≠ m (X ω) θ₀} ≠ 0 := by
  rw [← Econometrics.ExtremumEstimators.review_7_2_2 hX hm hcm hY hL]
  exact ⟨fun h => h.2, fun h => ⟨hθ₀, h⟩⟩

/-! ### Theorem 23.1 -/

/-- Hansen, proof of Theorem 23.1, p. 786: by the `c_r` inequality (B.5) and `|m(X, θ)| ≤ m̄(X)`,
`(Y − m(X, θ))² ≤ 2Y² + 2m̄(X)²`. -/
theorem theorem_23_1_cr {y μ mb : ℝ} (h : |μ| ≤ mb) : (y - μ) ^ 2 ≤ 2 * y ^ 2 + 2 * mb ^ 2 := by
  have h1 : μ ^ 2 ≤ mb ^ 2 := by
    rw [← sq_abs μ]
    exact pow_le_pow_left₀ (abs_nonneg μ) h 2
  nlinarith [sq_nonneg (y + μ)]

/-- **Theorem 23.1** (Hansen, p. 777), consistency of NLLS. Under Assumption 23.1: (1) the
observations `Wᵢ` (with `Yᵢ = yF Wᵢ`, `Xᵢ = xF Wᵢ`) are i.i.d.; (2) `m(X, θ)` is continuous in
`θ ∈ Θ` with probability one; (3) `E Y² < ∞`; (4) `|m(X, θ)| ≤ m̄(X)` on `Θ` with `E m̄(X)² < ∞`;
(5) `Θ` is compact; (6) `S(θ) > S(θ₀)` for all `θ ≠ θ₀` (with `θ₀ ∈ Θ`); and measurability of
`Y`, `X` and each `m(·, θ)`: every NLLS estimator `θ̂ = argmin_Θ Sₙ(θ)` satisfies `θ̂ →p θ₀`.
The proof verifies the conditions of Theorem 22.3 (`Hansen.MEstimators.theorem_22_3`), the
envelope being `2Y² + 2m̄(X)²` (`theorem_23_1_cr`). -/
theorem theorem_23_1 {Ω E Xs : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace Xs] {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E}
    (hW : RandomSample P W) {yF : E → ℝ} {xF : E → Xs} (hyF : Measurable yF)
    (hxF : Measurable xF) {p : ℕ} {Θ : Set (Fin p → ℝ)} {m : Xs → (Fin p → ℝ) → ℝ}
    (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (m (xF w)) Θ)
    (hY : Integrable (fun ω => yF (W 0 ω) ^ 2) P) {mb : Xs → ℝ}
    (hmb : ∀ x, ∀ θ ∈ Θ, |m x θ| ≤ mb x) (hmbi : Integrable (fun ω => mb (xF (W 0 ω)) ^ 2) P)
    (hΘ : IsCompact Θ) (hmθ : ∀ θ ∈ Θ, Measurable fun x => m x θ) {θ₀ : Fin p → ℝ}
    (hid : IsIdentifiedBy (fun θ => ∫ ω, nllsRho yF xF m (W 0 ω) θ ∂P) Θ θ₀)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsMEstimatorMin (mObjective (nllsRho yF xF m) W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  refine Hansen.MEstimators.theorem_22_3 hW (G := fun w => 2 * yF w ^ 2 + 2 * mb (xF w) ^ 2)
    ?_ ?_ ?_ hΘ ?_ hid hθh
  · filter_upwards [hc] with w hw
    exact (continuousOn_const.sub hw).pow 2
  · exact (hY.const_mul 2).add (hmbi.const_mul 2)
  · intro w θ hθ
    rw [nllsRho, abs_of_nonneg (sq_nonneg _)]
    exact theorem_23_1_cr (hmb (xF w) θ hθ)
  · intro θ hθ
    exact (hyF.sub ((hmθ θ hθ).comp hxF)).pow_const 2

/-! ### Non-vacuity: i.i.d. fair coin tosses -/

open Econometrics.ExtremumEstimators (instP instW instY instΘ) in
/-- The coin model (F6 `instP`, `instW`): a measurable NLLS estimator of the constant regression
`m(x, θ) = θ` on `Θ = [0, 1]` exists (from F6 `inst_mest`, since `−2(Y − θ)²` is F6's
criterion `instM`). -/
theorem nlls_inst_estimator : ∃ θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ),
    (∀ n, Measurable (θh n)) ∧
      IsMEstimatorMin (mObjective (nllsRho instY Prod.snd fun _ θ => θ 0) instW) instΘ θh := by
  obtain ⟨⟨θh, hm, hθh⟩, -⟩ := Econometrics.ExtremumEstimators.inst_mest
  have hobj : ∀ n ω θ, mObjective Econometrics.ExtremumEstimators.instM instW n ω θ =
      -2 * mObjective (nllsRho instY Prod.snd fun _ θ => θ 0) instW n ω θ := by
    intro n ω θ
    simp only [mObjective, nllsRho, Econometrics.ExtremumEstimators.instM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  refine ⟨θh, hm, fun n ω => ?_⟩
  obtain ⟨hmem, hmax⟩ := hθh n ω
  refine ⟨hmem, isMinOn_iff.2 fun θ hθ => ?_⟩
  have := isMaxOn_iff.1 hmax θ hθ
  rw [hobj, hobj] at this
  linarith

open Econometrics.ExtremumEstimators (instP instW instY instΘ mlbθ₀) in
/-- The coin model: `S(θ) = E(Y − θ)² = ((1 − θ)² + θ²)/2` is uniquely minimised on `[0, 1]` at
`θ₀ = 1/2` (Assumption 23.1.6). -/
theorem nlls_inst_identified : IsIdentifiedBy
    (fun θ => ∫ ω, nllsRho instY Prod.snd (fun _ θ => θ 0) (instW 0 ω) θ ∂instP) instΘ mlbθ₀ := by
  have hS : ∀ θ : Fin 1 → ℝ, ∫ ω, nllsRho instY Prod.snd (fun _ θ => θ 0) (instW 0 ω) θ ∂instP =
      ((1 - θ 0) ^ 2 + θ 0 ^ 2) / 2 := by
    intro θ
    rw [Econometrics.ExtremumEstimators.inst_integral
      (fun w => nllsRho instY Prod.snd (fun _ θ => θ 0) w θ)]
    simp [nllsRho, instY]
  refine ⟨Econometrics.ExtremumEstimators.inst_θ₀_mem, fun θ _ hne => ?_⟩
  simp only
  rw [hS, hS]
  have h : θ 0 - 1 / 2 ≠ 0 := fun h =>
    hne (Econometrics.ExtremumEstimators.inst_θ_eq (by linarith))
  have := sq_pos_of_ne_zero h
  simp only [mlbθ₀]
  nlinarith

open Econometrics.ExtremumEstimators (instP instW instY instΘ) in
/-- The coin model: `|m(x, θ)| = |θ| ≤ 1` on `Θ = [0, 1]` (Assumption 23.1.4 with `m̄ = 1`). -/
theorem nlls_inst_bound : ∀ (x : Unit), ∀ θ ∈ instΘ,
    |(fun (_ : Unit) (θ : Fin 1 → ℝ) => θ 0) x θ| ≤ (fun _ => (1 : ℝ)) x := by
  intro x θ hθ
  obtain ⟨h0, h1⟩ := Econometrics.ExtremumEstimators.inst_mem hθ
  simp only
  rw [abs_le]
  constructor <;> linarith

open Econometrics.ExtremumEstimators (instP instW instY instΘ mlbθ₀) in
/-- Non-vacuity of **Theorem 23.1** (`theorem_23_1`): i.i.d. fair coin tosses `Y ∈ {0, 1}` with
no regressor (`X` is the unit) and the constant regression `m(x, θ) = θ` on `Θ = [0, 1]`
(`S(θ) = ((1 − θ)² + θ²)/2`, uniquely minimised at `θ₀ = 1/2`); a measurable NLLS estimator
exists and Theorem 23.1 applies to it. -/
theorem theorem_23_1_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)), (∀ n, Measurable (θh n)) ∧
      IsMEstimatorMin (mObjective (nllsRho instY Prod.snd fun _ θ => θ 0) instW) instΘ θh ∧
      TendstoInMeasure instP θh atTop (fun _ => mlbθ₀) := by
  have hP := Econometrics.ExtremumEstimators.inst_isProbabilityMeasure
  obtain ⟨θh, hm, hmin⟩ := nlls_inst_estimator
  have hy : Measurable instY := measurable_of_countable _
  have hW := Econometrics.ExtremumEstimators.inst_randomSample
  have hY : Integrable (fun ω => instY (instW 0 ω) ^ 2) instP := by
    refine Integrable.of_bound ((hy.comp (hW.measurable 0)).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    obtain ⟨h0, h1⟩ := Econometrics.ExtremumEstimators.inst_y (instW 0 ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hc : ∀ᵐ w ∂(instP.map (instW 0)),
      ContinuousOn ((fun (_ : Unit) (θ : Fin 1 → ℝ) => θ 0) (Prod.snd w)) instΘ :=
    ae_of_all _ fun _ => (continuous_apply 0).continuousOn
  have hcons := theorem_23_1 (yF := instY) (xF := Prod.snd) (m := fun _ θ => θ 0)
    (mb := fun _ => 1) hW hy measurable_snd hc hY nlls_inst_bound (integrable_const _)
    (isCompact_univ_pi fun _ => isCompact_Icc) (fun _ _ => measurable_const)
    nlls_inst_identified hmin
  exact ⟨hP, θh, hm, hmin, hcons⟩

end Hansen.NonlinearLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic normality of NLLS (Hansen §§23.4, 23.10)

Hansen, *Econometrics* (2022), §23.4, pp. 777–778, and the proof of Theorem 23.2 in §23.10,
p. 787. The derivatives of the regression function are `m_θ(x, θ)` (`Dm x θ`, a linear
functional on `ℝᵖ`) and the rows of `m_θθ(x, θ)` (`D2m x θ i`, the derivative of the `i`-th
partial derivative).

* `nllsQ`, `nllsOmega`: `Q = E[m_θi m_θi']`, `Ω = E[m_θi m_θi' eᵢ²]`.
* `nllsDrho`, `nllsD2rho`: the score `−2(Y − m)m_θ` and the Hessian rows
  `2 m_θ,i m_θ − 2(Y − m) m_θθ,i` of `ρ = (Y − m(X, θ))²` (`nlls_hasFDerivAt_rho`,
  `nlls_hasFDerivAt_score`, `nlls_jac`).
* **Theorem 23.2** (`theorem_23_2`): `√n(θ̂ − θ₀) →d N(0, Q⁻¹ΩQ⁻¹)`, a corollary of Theorem 22.4
  (`Hansen.MEstimators.theorem_22_4`). The population Hessian of `ρ` is `2Q` because
  `E[e m_θθ(X, θ₀)] = 0` under `E[e | X] = 0` (Hayashi `ngmm_orth_of_condMean`), the score
  variance is `4Ω`, and `(2Q)⁻¹(4Ω)(2Q)⁻¹ = Q⁻¹ΩQ⁻¹` (`Hansen.MEstimators.example_ols_V`).
  **Departure** (as in Chapter 22, F6 corrections 27): Hansen's pointwise moment bounds
  (Assumption 23.2.4) are taken as envelopes on the neighbourhood `N = B(θ₀, r)`:
  `|m| ≤ m̄`, `‖m_θ‖ ≤ M₁`, `|m_θθ,ij| ≤ M₂` with `E m̄⁴, E M₁⁴, E M₂⁴ < ∞`, and `m_θθ` continuous
  on `N` (Hansen's "this exists and is continuous", p. 787). Non-vacuity: `theorem_23_2_instance`.
* p. 778, the homoskedastic case: `E[e² | X] = σ²` gives `Ω = σ²Q` (`theorem_23_2_omega_homo`)
  and `V = σ²Q⁻¹` (`theorem_23_2_homoskedastic`).
-/

namespace Hansen.NonlinearLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Econometrics.Asymptotics (RandomSample)
open Econometrics.ExtremumEstimators (mObjective IsMEstimatorMin)
open Hansen.MEstimators (IsIdentifiedBy)
open Miao.StructuralEstimation (gm_popJac gm_covMat gm_jacobian)
open scoped ENNReal

/-! ### Population matrices, score and Hessian -/

/-- Hansen, p. 777: `Q = E[m_θi m_θi']`, `m_θi = m_θ(Xᵢ, θ₀)`. -/
noncomputable def nllsQ {Ω E Xs : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    (W : ℕ → Ω → E) (xF : E → Xs) (Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ)
    (θ₀ : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => ∫ ω, Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) *
    Dm (xF (W 0 ω)) θ₀ (Pi.single j 1) ∂P

/-- Hansen, p. 777: `Ω = E[m_θi m_θi' eᵢ²]`, `eᵢ = Yᵢ − m(Xᵢ, θ₀)`. -/
noncomputable def nllsOmega {Ω E Xs : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    (W : ℕ → Ω → E) (yF : E → ℝ) (xF : E → Xs) (m : Xs → (Fin p → ℝ) → ℝ)
    (Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ) (θ₀ : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => ∫ ω, Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) *
    Dm (xF (W 0 ω)) θ₀ (Pi.single j 1) * (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2 ∂P

/-- The score of the NLLS loss: `∂ρ/∂θ = −2(Y − m(X, θ)) m_θ(X, θ)`. -/
noncomputable def nllsDrho {E Xs : Type*} {p : ℕ} (yF : E → ℝ) (xF : E → Xs)
    (m : Xs → (Fin p → ℝ) → ℝ) (Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ) (w : E)
    (θ : Fin p → ℝ) : (Fin p → ℝ) →L[ℝ] ℝ :=
  (-(2 * (yF w - m (xF w) θ))) • Dm (xF w) θ

/-- The Hessian rows of the NLLS loss:
`∂²ρ/∂θᵢ∂θ' = 2 m_θ,i m_θ' − 2(Y − m(X, θ)) m_θθ,i`. -/
noncomputable def nllsD2rho {E Xs : Type*} {p : ℕ} (yF : E → ℝ) (xF : E → Xs)
    (m : Xs → (Fin p → ℝ) → ℝ) (Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ)
    (D2m : Xs → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ) (w : E) (θ : Fin p → ℝ)
    (i : Fin p) : (Fin p → ℝ) →L[ℝ] ℝ :=
  (2 * Dm (xF w) θ (Pi.single i 1)) • Dm (xF w) θ +
    (-(2 * (yF w - m (xF w) θ))) • D2m (xF w) θ i

/-- The score of the NLLS loss in coordinates: `−2(Y − m) m_θ,i`. -/
theorem nlls_score_apply {E Xs : Type*} {p : ℕ} (yF : E → ℝ) (xF : E → Xs)
    (m : Xs → (Fin p → ℝ) → ℝ) (Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ) (w : E)
    (θ : Fin p → ℝ) (i : Fin p) :
    nllsDrho yF xF m Dm w θ (Pi.single i 1) =
      -2 * (yF w - m (xF w) θ) * Dm (xF w) θ (Pi.single i 1) := by
  simp only [nllsDrho, smul_apply, smul_eq_mul]
  ring

/-- The Hessian of the NLLS loss in coordinates: `2 m_θ,i m_θ,j − 2(Y − m) m_θθ,ij`. -/
theorem nlls_jac {E Xs : Type*} {p : ℕ} (yF : E → ℝ) (xF : E → Xs)
    (m : Xs → (Fin p → ℝ) → ℝ) (Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ)
    (D2m : Xs → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ) (w : E) (θ : Fin p → ℝ)
    (i j : Fin p) :
    gm_jacobian (nllsD2rho yF xF m Dm D2m w θ) i j =
      2 * Dm (xF w) θ (Pi.single i 1) * Dm (xF w) θ (Pi.single j 1) -
        2 * (yF w - m (xF w) θ) * D2m (xF w) θ i (Pi.single j 1) := by
  simp only [gm_jacobian, nllsD2rho, Matrix.of_apply, add_apply,
    smul_apply, smul_eq_mul]
  ring

/-- Hansen, §22.2 example 2 for the NLLS loss: `ρ = (Y − m(X, θ))²` has derivative
`nllsDrho` (`Hansen.MEstimators.example_nlls`). -/
theorem nlls_hasFDerivAt_rho {E Xs : Type*} {p : ℕ} (yF : E → ℝ) (xF : E → Xs)
    {m : Xs → (Fin p → ℝ) → ℝ} {Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ} (w : E)
    {θ : Fin p → ℝ} (hm : HasFDerivAt (m (xF w)) (Dm (xF w) θ) θ) :
    HasFDerivAt (nllsRho yF xF m w) (nllsDrho yF xF m Dm w θ) θ :=
  Hansen.MEstimators.example_nlls (yF w) (xF w) θ hm

/-- The derivative of the NLLS score `θ ↦ −2(Y − m(X, θ)) m_θ,i(X, θ)` is the Hessian row
`nllsD2rho`. -/
theorem nlls_hasFDerivAt_score {E Xs : Type*} {p : ℕ} (yF : E → ℝ) (xF : E → Xs)
    {m : Xs → (Fin p → ℝ) → ℝ} {Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2m : Xs → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ} (w : E) {θ : Fin p → ℝ}
    (i : Fin p) (hm : HasFDerivAt (m (xF w)) (Dm (xF w) θ) θ)
    (hD : HasFDerivAt (fun θ' => Dm (xF w) θ' (Pi.single i 1)) (D2m (xF w) θ i) θ) :
    HasFDerivAt (fun θ' => nllsDrho yF xF m Dm w θ' (Pi.single i 1))
      (nllsD2rho yF xF m Dm D2m w θ i) θ := by
  have hc : HasFDerivAt (fun θ' => -(2 * (yF w - m (xF w) θ'))) ((2 : ℝ) • Dm (xF w) θ) θ := by
    have := (((hasFDerivAt_const (yF w) θ).sub hm).const_mul 2).neg
    refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  have h := hc.mul hD
  have e : (fun θ' => nllsDrho yF xF m Dm w θ' (Pi.single i 1)) =
      fun θ' => -(2 * (yF w - m (xF w) θ')) * Dm (xF w) θ' (Pi.single i 1) := by
    funext θ'
    simp only [nllsDrho, smul_apply, smul_eq_mul]
  rw [e]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [nllsD2rho, add_apply, smul_apply,
    smul_eq_mul]
  ring

/-- `1/4 + 1/4 = 1/2`: Hölder's inequality with exponents `(4, 4, 2)`, used for
`E[(m_θ e)²] < ∞` from `E‖m_θ‖⁴ < ∞` and `E e⁴ < ∞`. -/
theorem nlls_holder : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- A random linear functional on `ℝᵖ` is a.e.-strongly measurable when its coordinates are. -/
theorem nlls_clm_aesm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {L : Ω → (Fin p → ℝ) →L[ℝ] ℝ}
    (hL : ∀ j, AEStronglyMeasurable (fun ω => L ω (Pi.single j 1)) P) :
    AEStronglyMeasurable L P := by
  have e : L = fun ω => ∑ j, L ω (Pi.single j 1) •
      (ContinuousLinearMap.proj j : (Fin p → ℝ) →L[ℝ] ℝ) := by
    funext ω
    refine ContinuousLinearMap.ext fun v => ?_
    rw [Miao.StructuralEstimation.gm_clm_apply_eq_sum (L ω) v, sum_apply]
    rfl
  rw [e]
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hL j).smul_const _

/-- A coordinate of a linear functional on `ℝᵖ` is bounded by its norm:
`|L(eᵢ)| ≤ ‖L‖`. -/
theorem nlls_coord_le {p : ℕ} (L : (Fin p → ℝ) →L[ℝ] ℝ) (i : Fin p) :
    |L (Pi.single i 1)| ≤ ‖L‖ := by
  have h := L.le_opNorm (Pi.single i 1)
  rw [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h

/-! ### Theorem 23.2 -/

/-- **Theorem 23.2** (Hansen, p. 778), asymptotic normality of NLLS. Under Assumption 23.1
(as in `theorem_23_1`, with `E Y² < ∞` and `E m̄(X)² < ∞` implied by the fourth moments below)
and Assumption 23.2 with `N = B(θ₀, r) ⊆ Θ`: (1) `E[e | X] = 0`, i.e. `E[Y | X] = m(X, θ₀)`;
(2) `E Y⁴ < ∞`; (3) `m` and `m_θ` differentiable on `N` (`Dm`, `D2m`), `m_θθ` continuous on `N`;
(4) envelopes `|m| ≤ m̄`, `‖m_θ‖ ≤ M₁`, `|m_θθ,ij| ≤ M₂` on `N` with `E m̄⁴, E M₁⁴, E M₂⁴ < ∞`;
(5) `Q = E[m_θi m_θi'] > 0`; (6) `θ₀` interior: for every measurable NLLS estimator,
`√n(θ̂ − θ₀) →d N(0, V)`, `V = Q⁻¹ΩQ⁻¹`. Proof: Theorem 22.4 with `ρ = (Y − m)²`, whose Hessian
has mean `2Q` and score variance `4Ω`. -/
theorem theorem_23_2 {Ω E Xs : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [mX : MeasurableSpace Xs] {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E}
    (hW : RandomSample P W) {yF : E → ℝ} {xF : E → Xs} (hyF : Measurable yF)
    (hxF : Measurable xF) {p : ℕ} {Θ : Set (Fin p → ℝ)} {m : Xs → (Fin p → ℝ) → ℝ}
    (hc : ∀ᵐ w ∂(P.map (W 0)), ContinuousOn (m (xF w)) Θ) {mb : Xs → ℝ}
    (hmb : ∀ x, ∀ θ ∈ Θ, |m x θ| ≤ mb x) (hΘ : IsCompact Θ)
    (hmθ : ∀ θ ∈ Θ, Measurable fun x => m x θ) {θ₀ : Fin p → ℝ}
    (hid : IsIdentifiedBy (fun θ => ∫ ω, nllsRho yF xF m (W 0 ω) θ ∂P) Θ θ₀)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsMEstimatorMin (mObjective (nllsRho yF xF m) W) Θ θh)
    (hθm : ∀ n, Measurable (θh n))
    (hcm : P[fun ω => yF (W 0 ω) | MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX] =ᵐ[P]
      fun ω => m (xF (W 0 ω)) θ₀)
    (hY4 : MemLp (fun ω => yF (W 0 ω)) 4 P) (hmb4 : MemLp (fun ω => mb (xF (W 0 ω))) 4 P)
    {r : ℝ} (hr : 0 < r) (hball : ball θ₀ r ⊆ Θ)
    {Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2m : Xs → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i,
      HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2m x θ i) θ)
    (hD2c : ∀ x i j, ContinuousOn (fun θ => D2m x θ i (Pi.single j 1)) (ball θ₀ r))
    (hDmm : ∀ θ ∈ ball θ₀ r, ∀ i, Measurable fun x => Dm x θ (Pi.single i 1))
    (hD2mm : ∀ θ ∈ ball θ₀ r, ∀ i j, Measurable fun x => D2m x θ i (Pi.single j 1))
    {M₁ M₂ : Xs → ℝ} (hM₁ : ∀ x, ∀ θ ∈ ball θ₀ r, ‖Dm x θ‖ ≤ M₁ x)
    (hM₂ : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i j, |D2m x θ i (Pi.single j 1)| ≤ M₂ x)
    (hM₁4 : MemLp (fun ω => M₁ (xF (W 0 ω))) 4 P) (hM₂4 : MemLp (fun ω => M₂ (xF (W 0 ω))) 4 P)
    (hQ : (nllsQ P W xF Dm θ₀).PosDef) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      id (fun _ => P) (multivariateGaussian 0 ((nllsQ P W xF Dm θ₀)⁻¹ *
        nllsOmega P W yF xF m Dm θ₀ * (nllsQ P W xF Dm θ₀)⁻¹)) := by
  have hH : ENNReal.HolderTriple 4 4 2 := nlls_holder
  have hW0 := hW.measurable 0
  have hYm : Measurable fun ω => yF (W 0 ω) := hyF.comp hW0
  have hXm : Measurable fun ω => xF (W 0 ω) := hxF.comp hW0
  have hθ₀Θ : θ₀ ∈ Θ := hid.1
  have hθ₀b : θ₀ ∈ ball θ₀ r := mem_ball_self hr
  have h42 : (2 : ℝ≥0∞) ≤ 4 := by norm_num
  -- moments
  have hYL2 : MemLp (fun ω => yF (W 0 ω)) 2 P := hY4.mono_exponent h42
  have hmbL2 : MemLp (fun ω => mb (xF (W 0 ω))) 2 P := hmb4.mono_exponent h42
  have hM₁L2 : MemLp (fun ω => M₁ (xF (W 0 ω))) 2 P := hM₁4.mono_exponent h42
  have hM₂L2 : MemLp (fun ω => M₂ (xF (W 0 ω))) 2 P := hM₂4.mono_exponent h42
  have hmL4 : ∀ θ ∈ Θ, MemLp (fun ω => m (xF (W 0 ω)) θ) 4 P := fun θ hθ =>
    hmb4.of_le ((hmθ θ hθ).comp hXm).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hmb _ θ hθ).trans (le_abs_self _))
  have heL4 : MemLp (fun ω => yF (W 0 ω) - m (xF (W 0 ω)) θ₀) 4 P := hY4.sub (hmL4 θ₀ hθ₀Θ)
  have heL2 : MemLp (fun ω => yF (W 0 ω) - m (xF (W 0 ω)) θ₀) 2 P := heL4.mono_exponent h42
  have hDiL4 : ∀ i, MemLp (fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1)) 4 P := fun i =>
    hM₁4.of_le ((hDmm θ₀ hθ₀b i).comp hXm).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (nlls_coord_le _ i).trans ((hM₁ _ θ₀ hθ₀b).trans (le_abs_self _)))
  have hD2L2 : ∀ i j, MemLp (fun ω => D2m (xF (W 0 ω)) θ₀ i (Pi.single j 1)) 2 P := fun i j =>
    hM₂L2.of_le ((hD2mm θ₀ hθ₀b i j).comp hXm).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hM₂ _ θ₀ hθ₀b i j).trans (le_abs_self _))
  -- consistency (Theorem 23.1)
  have hcons := theorem_23_1 hW hyF hxF hc hYL2.integrable_sq hmb hmbL2.integrable_sq hΘ hmθ hid
    hθh
  -- the minimum
  have hmin : ∀ θ ∈ Θ, ∫ ω, nllsRho yF xF m (W 0 ω) θ₀ ∂P ≤ ∫ ω, nllsRho yF xF m (W 0 ω) θ ∂P := by
    intro θ hθ
    by_cases he : θ = θ₀
    · rw [he]
    · exact (hid.2 θ hθ he).le
  -- derivatives on the ball
  have hd1' : ∀ w, ∀ θ ∈ ball θ₀ r,
      HasFDerivAt (nllsRho yF xF m w) (nllsDrho yF xF m Dm w θ) θ := fun w θ hθ =>
    nlls_hasFDerivAt_rho yF xF w (hd1 (xF w) θ hθ)
  have hd2' : ∀ w, ∀ θ ∈ ball θ₀ r, ∀ i, HasFDerivAt
      (fun θ' => nllsDrho yF xF m Dm w θ' (Pi.single i 1)) (nllsD2rho yF xF m Dm D2m w θ i) θ :=
    fun w θ hθ i => nlls_hasFDerivAt_score yF xF w i (hd1 (xF w) θ hθ) (hd2 (xF w) θ hθ i)
  -- integrability of the criterion on the ball
  have hG : Integrable (fun ω => 2 * yF (W 0 ω) ^ 2 + 2 * mb (xF (W 0 ω)) ^ 2) P :=
    (hYL2.integrable_sq.const_mul 2).add (hmbL2.integrable_sq.const_mul 2)
  have hρi : ∀ θ ∈ ball θ₀ r, Integrable (fun ω => nllsRho yF xF m (W 0 ω) θ) P := by
    intro θ hθ
    refine hG.mono' ((hYm.sub ((hmθ θ (hball hθ)).comp hXm)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, nllsRho, abs_of_nonneg (sq_nonneg _)]
    exact theorem_23_1_cr (hmb _ θ (hball hθ))
  -- measurability of the score at `θ₀`
  have hscore : ∀ i, Measurable fun w => nllsDrho yF xF m Dm w θ₀ (Pi.single i 1) := by
    intro i
    simp only [nlls_score_apply]
    exact (measurable_const.mul (hyF.sub ((hmθ θ₀ hθ₀Θ).comp hxF))).mul
      ((hDmm θ₀ hθ₀b i).comp hxF)
  have hDm' : AEStronglyMeasurable (fun ω => nllsDrho yF xF m Dm (W 0 ω) θ₀) P :=
    nlls_clm_aesm fun j => ((hscore j).comp hW0).aestronglyMeasurable
  have hsm : Measurable fun w => fun i => nllsDrho yF xF m Dm w θ₀ (Pi.single i 1) :=
    Measurable.of_eval hscore
  -- the score bound
  have hbi : Integrable (fun ω => 2 * ((|yF (W 0 ω)| + mb (xF (W 0 ω))) * M₁ (xF (W 0 ω)))) P :=
    ((hYL2.abs.add hmbL2).integrable_mul hM₁L2).const_mul 2
  have hb : ∀ ω, ∀ θ ∈ ball θ₀ r, ‖nllsDrho yF xF m Dm (W 0 ω) θ‖ ≤
      2 * ((|yF (W 0 ω)| + mb (xF (W 0 ω))) * M₁ (xF (W 0 ω))) := by
    intro ω θ hθ
    have h1 := hmb (xF (W 0 ω)) θ (hball hθ)
    have h2 := hM₁ (xF (W 0 ω)) θ hθ
    have h3 : |yF (W 0 ω) - m (xF (W 0 ω)) θ| ≤ |yF (W 0 ω)| + mb (xF (W 0 ω)) :=
      (abs_sub _ _).trans (add_le_add le_rfl h1)
    rw [nllsDrho, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (norm_nonneg _) ?_) zero_le_two
    exact (abs_nonneg _).trans h3
  -- the Hessian bound on the closed ball of radius `r/2`
  have hr2 : 0 < r / 2 := half_pos hr
  have hrr : r / 2 < r := half_lt_self hr
  have hcb : closedBall θ₀ (r / 2) ⊆ ball θ₀ r := closedBall_subset_ball hrr
  have hdi : Integrable (fun ω => 2 * M₁ (xF (W 0 ω)) ^ 2 +
      2 * ((|yF (W 0 ω)| + mb (xF (W 0 ω))) * M₂ (xF (W 0 ω)))) P :=
    (hM₁L2.integrable_sq.const_mul 2).add
      (((hYL2.abs.add hmbL2).integrable_mul hM₂L2).const_mul 2)
  have hdom : ∀ w, ∀ θ ∈ closedBall θ₀ (r / 2), ∀ i j,
      |gm_jacobian (nllsD2rho yF xF m Dm D2m w θ) i j| ≤
        2 * M₁ (xF w) ^ 2 + 2 * ((|yF w| + mb (xF w)) * M₂ (xF w)) := by
    intro w θ hθ i j
    have hθ' := hcb hθ
    rw [nlls_jac]
    have hi := (nlls_coord_le (Dm (xF w) θ) i).trans (hM₁ (xF w) θ hθ')
    have hj := (nlls_coord_le (Dm (xF w) θ) j).trans (hM₁ (xF w) θ hθ')
    have h1 := hmb (xF w) θ (hball hθ')
    have h3 : |yF w - m (xF w) θ| ≤ |yF w| + mb (xF w) :=
      (abs_sub _ _).trans (add_le_add le_rfl h1)
    have h4 := hM₂ (xF w) θ hθ' i j
    have hM1n : 0 ≤ M₁ (xF w) := (abs_nonneg _).trans hi
    calc |2 * Dm (xF w) θ (Pi.single i 1) * Dm (xF w) θ (Pi.single j 1) -
          2 * (yF w - m (xF w) θ) * D2m (xF w) θ i (Pi.single j 1)|
        ≤ 2 * (|Dm (xF w) θ (Pi.single i 1)| * |Dm (xF w) θ (Pi.single j 1)|) +
          2 * (|yF w - m (xF w) θ| * |D2m (xF w) θ i (Pi.single j 1)|) := by
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
          ring
      _ ≤ 2 * M₁ (xF w) ^ 2 + 2 * ((|yF w| + mb (xF w)) * M₂ (xF w)) := by
          have e1 : |Dm (xF w) θ (Pi.single i 1)| * |Dm (xF w) θ (Pi.single j 1)| ≤
              M₁ (xF w) ^ 2 := by
            rw [sq]
            exact mul_le_mul hi hj (abs_nonneg _) hM1n
          have e2 : |yF w - m (xF w) θ| * |D2m (xF w) θ i (Pi.single j 1)| ≤
              (|yF w| + mb (xF w)) * M₂ (xF w) :=
            mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3)
          linarith
  -- continuity and measurability of the Hessian entries
  have hHc : ∀ w i j, ContinuousOn (fun θ => gm_jacobian (nllsD2rho yF xF m Dm D2m w θ) i j)
      (closedBall θ₀ (r / 2)) := by
    intro w i j
    simp only [nlls_jac]
    have hmc : ContinuousOn (fun θ => m (xF w) θ) (ball θ₀ r) := fun θ hθ =>
      (hd1 (xF w) θ hθ).continuousAt.continuousWithinAt
    have hDc : ∀ k, ContinuousOn (fun θ => Dm (xF w) θ (Pi.single k 1)) (ball θ₀ r) :=
      fun k θ hθ => (hd2 (xF w) θ hθ k).continuousAt.continuousWithinAt
    refine ContinuousOn.mono ?_ hcb
    exact ((continuousOn_const.mul (hDc i)).mul (hDc j)).sub
      ((continuousOn_const.mul (continuousOn_const.sub hmc)).mul (hD2c (xF w) i j))
  have hHm : ∀ θ ∈ closedBall θ₀ (r / 2), ∀ i j,
      Measurable fun w => gm_jacobian (nllsD2rho yF xF m Dm D2m w θ) i j := by
    intro θ hθ i j
    have hθ' := hcb hθ
    simp only [nlls_jac]
    exact ((measurable_const.mul ((hDmm θ hθ' i).comp hxF)).mul ((hDmm θ hθ' j).comp hxF)).sub
      ((measurable_const.mul (hyF.sub ((hmθ θ (hball hθ')).comp hxF))).mul
        ((hD2mm θ hθ' i j).comp hxF))
  -- the score is square integrable
  have hL2 : ∀ i, MemLp (fun ω => nllsDrho yF xF m Dm (W 0 ω) θ₀ (Pi.single i 1)) 2 P := by
    intro i
    simp only [nlls_score_apply]
    exact (heL4.const_mul (-2)).fun_mul (hDiL4 i)
  -- `E[e | X] = 0`
  have hYi : Integrable (fun ω => yF (W 0 ω)) P := hYL2.integrable one_le_two
  have hmi : Integrable (fun ω => m (xF (W 0 ω)) θ₀) P :=
    ((hmL4 θ₀ hθ₀Θ).mono_exponent h42).integrable one_le_two
  have hce : P[fun ω => yF (W 0 ω) - m (xF (W 0 ω)) θ₀ |
      MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX] =ᵐ[P] fun _ => 0 := by
    have hself : P[fun ω => m (xF (W 0 ω)) θ₀ | MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX] =
        fun ω => m (xF (W 0 ω)) θ₀ :=
      condExp_of_stronglyMeasurable hXm.comap_le
        (((hmθ θ₀ hθ₀Θ).comp (comap_measurable _)).stronglyMeasurable) hmi
    have hsub := condExp_sub hYi hmi (MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX)
    filter_upwards [hsub, hcm] with ω h1 h2
    have e : (fun ω => yF (W 0 ω) - m (xF (W 0 ω)) θ₀) =
        (fun ω => yF (W 0 ω)) - fun ω => m (xF (W 0 ω)) θ₀ := rfl
    rw [e, h1, Pi.sub_apply, h2, hself, sub_self]
  -- the population Hessian is `2Q`
  have hpop : gm_popJac P W (nllsD2rho yF xF m Dm D2m) θ₀ = (2 : ℝ) • nllsQ P W xF Dm θ₀ := by
    ext i j
    simp only [gm_popJac, nlls_jac, Matrix.of_apply, nllsQ, Matrix.smul_apply, smul_eq_mul]
    have hab : Integrable (fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) *
        Dm (xF (W 0 ω)) θ₀ (Pi.single j 1)) P :=
      ((hDiL4 i).mono_exponent h42).integrable_mul ((hDiL4 j).mono_exponent h42)
    have hec : Integrable (fun ω => D2m (xF (W 0 ω)) θ₀ i (Pi.single j 1) *
        (yF (W 0 ω) - m (xF (W 0 ω)) θ₀)) P := (hD2L2 i j).integrable_mul heL2
    have horth := Hayashi.ExtremumEstimators.ngmm_orth_of_condMean hXm (heL2.integrable one_le_two)
      hce ((hD2mm θ₀ hθ₀b i j)) hec
    have e : (fun ω => 2 * Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) * Dm (xF (W 0 ω)) θ₀ (Pi.single j 1) -
        2 * (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) * D2m (xF (W 0 ω)) θ₀ i (Pi.single j 1)) =
        fun ω => 2 * (Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) * Dm (xF (W 0 ω)) θ₀ (Pi.single j 1)) -
          2 * (D2m (xF (W 0 ω)) θ₀ i (Pi.single j 1) * (yF (W 0 ω) - m (xF (W 0 ω)) θ₀)) := by
      funext ω
      ring
    rw [e, integral_sub (hab.const_mul 2) (hec.const_mul 2), integral_const_mul,
      integral_const_mul, horth, mul_zero, sub_zero]
  -- the score variance is `4Ω`
  have hcov : gm_covMat P W (fun w i => nllsDrho yF xF m Dm w θ₀ (Pi.single i 1)) =
      (4 : ℝ) • nllsOmega P W yF xF m Dm θ₀ := by
    ext i j
    simp only [gm_covMat, nlls_score_apply, Matrix.of_apply, nllsOmega, Matrix.smul_apply,
      smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    ring
  have hQ' : (gm_popJac P W (nllsD2rho yF xF m Dm D2m) θ₀).PosDef := by
    rw [hpop]
    exact hQ.smul two_pos
  have h := Hansen.MEstimators.theorem_22_4 hW hθh hθm hcons hmin hr hball hd1' hd2' hρi hDm'
    hbi hb hr2 hrr hHc hHm hdi hdom hsm hL2 hQ'
  have hQu : IsUnit (nllsQ P W xF Dm θ₀).det := isUnit_iff_ne_zero.2 hQ.det_pos.ne'
  rwa [hpop, hcov, Hansen.MEstimators.example_ols_V _ _ hQu] at h


/-! ### The homoskedastic case (p. 778) -/

/-- Hansen, p. 778: "If `E[e² | X] = σ²` then the asymptotic variance is `V = σ²Q⁻¹`": with
`Ω = σ²Q` and `Q` invertible, `Q⁻¹ΩQ⁻¹ = σ²Q⁻¹`. -/
theorem theorem_23_2_homoskedastic {p : ℕ} {Q Om : Matrix (Fin p) (Fin p) ℝ} {σ2 : ℝ}
    (hQ : IsUnit Q.det) (h : Om = σ2 • Q) : Q⁻¹ * Om * Q⁻¹ = σ2 • Q⁻¹ := by
  rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]

/-- Hansen, p. 778: under conditional homoskedasticity `E[e² | X] = σ²` (with `E e⁴ < ∞` and
`E‖m_θ‖⁴ < ∞`), `Ω = E[m_θi m_θi' eᵢ²] = σ² E[m_θi m_θi'] = σ²Q`. -/
theorem theorem_23_2_omega_homo {Ω E Xs : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace Xs]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E} {yF : E → ℝ} {xF : E → Xs}
    (hXm : Measurable fun ω => xF (W 0 ω)) {p : ℕ} {m : Xs → (Fin p → ℝ) → ℝ}
    {Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ} {θ₀ : Fin p → ℝ}
    (hDmm : ∀ i, Measurable fun x => Dm x θ₀ (Pi.single i 1))
    (hDi : ∀ i, MemLp (fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1)) 4 P)
    (he : MemLp (fun ω => yF (W 0 ω) - m (xF (W 0 ω)) θ₀) 4 P) {σ2 : ℝ}
    (hhomo : P[fun ω => (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2 |
      MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX] =ᵐ[P] fun _ => σ2) :
    nllsOmega P W yF xF m Dm θ₀ = σ2 • nllsQ P W xF Dm θ₀ := by
  have hH : ENNReal.HolderTriple 4 4 2 := nlls_holder
  have he2 : MemLp (fun ω => (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2) 2 P := by
    simpa [sq] using he.fun_mul he
  have he2i : Integrable (fun ω => (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2) P :=
    he2.integrable one_le_two
  have hc : P[fun ω => (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2 - σ2 |
      MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX] =ᵐ[P] fun _ => 0 := by
    have hsub := condExp_sub he2i (integrable_const σ2)
      (MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX)
    have hcst : P[fun _ => σ2 | MeasurableSpace.comap (fun ω => xF (W 0 ω)) mX] =
        fun _ => σ2 := condExp_const hXm.comap_le σ2
    filter_upwards [hsub, hhomo] with ω h1 h2
    have e : (fun ω => (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2 - σ2) =
        (fun ω => (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2) - fun _ => σ2 := rfl
    rw [e, h1, Pi.sub_apply, h2, hcst, sub_self]
  ext i j
  simp only [nllsOmega, nllsQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hab : MemLp (fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) *
      Dm (xF (W 0 ω)) θ₀ (Pi.single j 1)) 2 P := (hDi i).fun_mul (hDi j)
  have habi : Integrable (fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) *
      Dm (xF (W 0 ω)) θ₀ (Pi.single j 1)) P := hab.integrable one_le_two
  have hi : Integrable (fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) *
      Dm (xF (W 0 ω)) θ₀ (Pi.single j 1) *
        ((yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2 - σ2)) P :=
    hab.integrable_mul (he2.sub (memLp_const σ2))
  have horth := Hayashi.ExtremumEstimators.ngmm_orth_of_condMean hXm
    (he2i.sub (integrable_const σ2)) hc ((hDmm i).mul (hDmm j)) hi
  have e : (fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) * Dm (xF (W 0 ω)) θ₀ (Pi.single j 1) *
      (yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2) = fun ω => Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) *
        Dm (xF (W 0 ω)) θ₀ (Pi.single j 1) * ((yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2 - σ2) +
          σ2 * (Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) * Dm (xF (W 0 ω)) θ₀ (Pi.single j 1)) := by
    funext ω
    ring
  have horth' : ∫ ω, Dm (xF (W 0 ω)) θ₀ (Pi.single i 1) * Dm (xF (W 0 ω)) θ₀ (Pi.single j 1) *
      ((yF (W 0 ω) - m (xF (W 0 ω)) θ₀) ^ 2 - σ2) ∂P = 0 := horth
  rw [e, integral_add hi (habi.const_mul σ2), integral_const_mul, horth', zero_add]

/-! ### The proof of Theorem 23.2 (§23.10) -/

/-- Hansen, proof of Theorem 23.2, p. 787: with the rescaled criterion `ρ = ½(Y − m(X, θ))²` the
score is `ψ = −m_θ e`: `∂ρ/∂θ = −(Y − m(X, θ)) m_θ(X, θ)`. -/
theorem theorem_23_2_psi {p : ℕ} {f : (Fin p → ℝ) → ℝ} {Df : (Fin p → ℝ) →L[ℝ] ℝ} (y : ℝ)
    {θ : Fin p → ℝ} (hf : HasFDerivAt f Df θ) :
    HasFDerivAt (fun θ => 1 / 2 * (y - f θ) ^ 2) ((-(y - f θ)) • Df) θ := by
  have h := (((hasFDerivAt_const y θ).sub hf).pow 2).const_mul (1 / 2)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [smul_apply, smul_eq_mul, sub_apply,
    zero_apply]
  simp
  ring

/-- Hansen, proof of Theorem 23.2, condition 1 (p. 787), by the Cauchy–Schwarz inequality (B.32):
`E[(a e)²] ≤ (E a⁴ · E e⁴)^{1/2}` (with `a = ‖m_θi‖`, `e = eᵢ`), finite under
Assumption 23.2.2 and 23.2.4. -/
theorem theorem_23_2_cs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a e : Ω → ℝ}
    (ha : MemLp a 4 P) (he : MemLp e 4 P) :
    ∫ ω, (a ω * e ω) ^ 2 ∂P ≤ Real.sqrt ((∫ ω, a ω ^ 4 ∂P) * ∫ ω, e ω ^ 4 ∂P) := by
  have hH : ENNReal.HolderTriple 4 4 2 := nlls_holder
  have ha2 : MemLp (fun ω => a ω ^ 2) (ENNReal.ofReal 2) P := by
    rw [ENNReal.ofReal_ofNat]
    simpa [sq] using ha.fun_mul ha
  have he2 : MemLp (fun ω => e ω ^ 2) (ENNReal.ofReal 2) P := by
    rw [ENNReal.ofReal_ofNat]
    simpa [sq] using he.fun_mul he
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun ω => sq_nonneg (a ω)) (ae_of_all _ fun ω => sq_nonneg (e ω)) ha2 he2
  have hp : ∀ f : Ω → ℝ, (∫ ω, (f ω ^ 2) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ ω, f ω ^ 4 ∂P) := by
    intro f
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [Real.rpow_two]
    ring
  rw [hp, hp, ← Real.sqrt_mul (integral_nonneg fun ω => by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  ring

/-- Hansen, proof of Theorem 23.2, p. 787: under `E[e | X] = 0`,
`S(θ) = E ρᵢ(θ) = ½E e² + ½E(m(X, θ₀) − m(X, θ))²` for `ρ = ½(Y − m(X, θ))²`
(from `eq_23_5_decomp`). -/
theorem theorem_23_2_S {Ω Xs T : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace Xs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → Xs} (hX : Measurable X)
    {m : Xs → T → ℝ} {θ₀ θ : T} (hm₀ : Measurable fun x => m x θ₀) (hm : Measurable fun x => m x θ)
    (hcm : P[Y | MeasurableSpace.comap X mX] =ᵐ[P] fun ω => m (X ω) θ₀) (hY : MemLp Y 2 P)
    (hL₀ : MemLp (fun ω => m (X ω) θ₀) 2 P) (hL : MemLp (fun ω => m (X ω) θ) 2 P) :
    ∫ ω, (Y ω - m (X ω) θ) ^ 2 / 2 ∂P =
      (∫ ω, (Y ω - m (X ω) θ₀) ^ 2 ∂P) / 2 + (∫ ω, (m (X ω) θ₀ - m (X ω) θ) ^ 2 ∂P) / 2 := by
  rw [integral_div, eq_23_5_decomp hX hm₀ hm hcm hY hL₀ hL, add_div]

/-- Hansen, (23.10), p. 787, **corrected**, in the integrand: the derivative of
`−m_θ,i(X, θ)(m(X, θ₀) − m(X, θ))` is `m_θ,i(X, θ) m_θ(X, θ)' − m_θθ,i(X, θ)(m(X, θ₀) − m(X, θ))`,
with `m_θθ` evaluated at `θ` (Hansen prints `m_θθ(X, θ₀)`). -/
theorem eq_23_10_pointwise {p : ℕ} {f : (Fin p → ℝ) → ℝ} {Df : (Fin p → ℝ) →L[ℝ] ℝ}
    {g : (Fin p → ℝ) → ℝ} {Dg : (Fin p → ℝ) →L[ℝ] ℝ} {θ : Fin p → ℝ} (c : ℝ)
    (hf : HasFDerivAt f Df θ) (hg : HasFDerivAt g Dg θ) :
    HasFDerivAt (fun θ => -(g θ * (c - f θ))) (g θ • Df - (c - f θ) • Dg) θ := by
  have h := (hg.mul ((hasFDerivAt_const c θ).sub hf)).neg
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, sub_apply, zero_apply,
    Pi.sub_apply]
  ring

/-- Hansen, (23.10), p. 787, **corrected**: under the envelopes of Theorem 23.2 on `N = B(θ₀, r)`
(`|m| ≤ m̄`, `‖m_θ‖ ≤ M₁`, `‖m_θθ,i‖ ≤ M₂` with `E m̄², E M₁², E M₂² < ∞`), the `i`-th score
`ψᵢ(θ) = −E[m_θ,i(X, θ)(m(X, θ₀) − m(X, θ))]` is differentiable on `N` with derivative
`E[m_θ,i(X, θ) m_θ(X, θ)'] − E[m_θθ,i(X, θ)(m(X, θ₀) − m(X, θ))]` (differentiation under the
integral sign). The printed formula evaluates `m_θθ` at `θ₀` (`eq_23_10_printed_false`). -/
theorem eq_23_10 {Ω Xs : Type*} [MeasurableSpace Ω] [MeasurableSpace Xs] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Xs} (hX : Measurable X) {p : ℕ}
    {m : Xs → (Fin p → ℝ) → ℝ} {Dm : Xs → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2m : Xs → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ} {θ₀ : Fin p → ℝ} {r : ℝ}
    (i : Fin p) (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2m x θ i) θ)
    (hmm : ∀ θ ∈ ball θ₀ r, Measurable fun x => m x θ) (hm₀ : Measurable fun x => m x θ₀)
    (hDmm : ∀ θ ∈ ball θ₀ r, ∀ j, Measurable fun x => Dm x θ (Pi.single j 1))
    (hD2mm : ∀ θ ∈ ball θ₀ r, ∀ j, Measurable fun x => D2m x θ i (Pi.single j 1))
    {mb M₁ M₂ : Xs → ℝ} (hmb : ∀ x, ∀ θ ∈ ball θ₀ r, |m x θ| ≤ mb x) (hmb₀ : ∀ x, |m x θ₀| ≤ mb x)
    (hM₁ : ∀ x, ∀ θ ∈ ball θ₀ r, ‖Dm x θ‖ ≤ M₁ x) (hM₂ : ∀ x, ∀ θ ∈ ball θ₀ r, ‖D2m x θ i‖ ≤ M₂ x)
    (hmb2 : MemLp (fun ω => mb (X ω)) 2 P) (hM₁2 : MemLp (fun ω => M₁ (X ω)) 2 P)
    (hM₂2 : MemLp (fun ω => M₂ (X ω)) 2 P) {θ : Fin p → ℝ} (hθ : θ ∈ ball θ₀ r) :
    HasFDerivAt (fun θ => -∫ ω, Dm (X ω) θ (Pi.single i 1) * (m (X ω) θ₀ - m (X ω) θ) ∂P)
      (∫ ω, (Dm (X ω) θ (Pi.single i 1) • Dm (X ω) θ -
        (m (X ω) θ₀ - m (X ω) θ) • D2m (X ω) θ i) ∂P) θ := by
  set F : (Fin p → ℝ) → Ω → ℝ := fun θ ω => -(Dm (X ω) θ (Pi.single i 1) *
    (m (X ω) θ₀ - m (X ω) θ)) with hF
  set F' : (Fin p → ℝ) → Ω → (Fin p → ℝ) →L[ℝ] ℝ := fun θ ω =>
    Dm (X ω) θ (Pi.single i 1) • Dm (X ω) θ - (m (X ω) θ₀ - m (X ω) θ) • D2m (X ω) θ i with hF'
  have hs : ball θ₀ r ∈ 𝓝 θ := isOpen_ball.mem_nhds hθ
  have hmeasF : ∀ θ' ∈ ball θ₀ r, AEStronglyMeasurable (F θ') P := fun θ' h' =>
    ((((hDmm θ' h' i).comp hX).mul ((hm₀.comp hX).sub ((hmm θ' h').comp hX))).neg)
      |>.aestronglyMeasurable
  have hbound : ∀ ω, ∀ θ' ∈ ball θ₀ r,
      ‖F' θ' ω‖ ≤ M₁ (X ω) * M₁ (X ω) + 2 * mb (X ω) * M₂ (X ω) := by
    intro ω θ' h'
    have h1 := (nlls_coord_le (Dm (X ω) θ') i).trans (hM₁ (X ω) θ' h')
    have h2 := hM₁ (X ω) θ' h'
    have h3 : |m (X ω) θ₀ - m (X ω) θ'| ≤ 2 * mb (X ω) := by
      have := (abs_sub _ _).trans (add_le_add (hmb₀ (X ω)) (hmb (X ω) θ' h'))
      linarith
    have h4 := hM₂ (X ω) θ' h'
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul h1 h2 (norm_nonneg _) ((abs_nonneg _).trans h1)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul h3 h4 (norm_nonneg _) ((abs_nonneg _).trans h3)
  have hbi : Integrable (fun ω => M₁ (X ω) * M₁ (X ω) + 2 * mb (X ω) * M₂ (X ω)) P :=
    (hM₁2.integrable_mul hM₁2).add (((hmb2.const_mul 2).integrable_mul hM₂2))
  have hF'meas : AEStronglyMeasurable (F' θ) P := by
    refine nlls_clm_aesm fun j => ?_
    simp only [hF', sub_apply, smul_apply, smul_eq_mul]
    exact ((((hDmm θ hθ i).comp hX).mul ((hDmm θ hθ j).comp hX)).sub
      (((hm₀.comp hX).sub ((hmm θ hθ).comp hX)).mul ((hD2mm θ hθ j).comp hX))).aestronglyMeasurable
  have hFi : Integrable (F θ) P := by
    refine Integrable.mono' ((hM₁2.integrable_mul (hmb2.const_mul 2))) (hmeasF θ hθ)
      (ae_of_all _ fun ω => ?_)
    have h1 := (nlls_coord_le (Dm (X ω) θ) i).trans (hM₁ (X ω) θ hθ)
    have h3 : |m (X ω) θ₀ - m (X ω) θ| ≤ 2 * mb (X ω) := by
      have := (abs_sub _ _).trans (add_le_add (hmb₀ (X ω)) (hmb (X ω) θ hθ))
      linarith
    simp only [hF, Real.norm_eq_abs, abs_neg, abs_mul, Pi.mul_apply]
    exact mul_le_mul h1 h3 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F') hs
    (Filter.eventually_of_mem hs hmeasF) hFi hF'meas
    (ae_of_all _ fun ω θ' h' => hbound ω θ' h') hbi
    (ae_of_all _ fun ω θ' h' => eq_23_10_pointwise (m (X ω) θ₀) (hd1 (X ω) θ' h') (hd2 (X ω) θ' h'))
  have e : (fun θ => -∫ ω, Dm (X ω) θ (Pi.single i 1) * (m (X ω) θ₀ - m (X ω) θ) ∂P) =
      fun θ => ∫ ω, F θ ω ∂P := by
    funext θ
    simp only [hF, integral_neg]
  rw [e]
  exact h

/-- Hansen, (23.10), p. 787: the printed Hessian, with `m_θθ` evaluated at `θ₀`, is false as a
function of `θ`. For the scalar model `m(θ) = θ³` with `θ₀ = 0` (no regressor),
`ψ(θ) = −m_θ(θ)(m(θ₀) − m(θ)) = 3θ⁵` has derivative `15` at `θ = 1`, which the corrected formula
`m_θ(θ)² − m_θθ(θ)(m(θ₀) − m(θ)) = 9 + 6 = 15` gives, while the printed
`m_θ(θ)² − m_θθ(θ₀)(m(θ₀) − m(θ)) = 9`. -/
theorem eq_23_10_printed_false :
    HasDerivAt (fun θ : ℝ => -(3 * θ ^ 2 * ((0 : ℝ) ^ 3 - θ ^ 3))) 15 1 ∧
      (3 * (1 : ℝ) ^ 2) ^ 2 - 6 * 1 * ((0 : ℝ) ^ 3 - 1 ^ 3) = 15 ∧
      ¬ HasDerivAt (fun θ : ℝ => -(3 * θ ^ 2 * ((0 : ℝ) ^ 3 - θ ^ 3)))
        ((3 * (1 : ℝ) ^ 2) ^ 2 - 6 * 0 * ((0 : ℝ) ^ 3 - 1 ^ 3)) 1 := by
  have hd : HasDerivAt (fun θ : ℝ => -(3 * θ ^ 2 * ((0 : ℝ) ^ 3 - θ ^ 3))) 15 1 := by
    have e : (fun θ : ℝ => -(3 * θ ^ 2 * ((0 : ℝ) ^ 3 - θ ^ 3))) = fun θ => 3 * θ ^ 5 := by
      funext θ
      ring
    rw [e]
    have := (hasDerivAt_pow 5 (1 : ℝ)).const_mul 3
    convert this using 1
    norm_num
  refine ⟨hd, by norm_num, fun h => ?_⟩
  have := h.unique hd
  norm_num at this

/-! ### Non-vacuity of Theorem 23.2 -/

/-- The regression-function derivative of the coin model `m(x, θ) = θ`: `m_θ = e₁'`. -/
noncomputable def nllsInstDm (_x : Unit) (_θ : Fin 1 → ℝ) : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0

open Econometrics.ExtremumEstimators (instP instW instY instΘ mlbθ₀) in
/-- Non-vacuity of **Theorem 23.2** (`theorem_23_2`): the coin model of `theorem_23_1_instance`
(`m(x, θ) = θ`, `m_θ = 1`, `m_θθ = 0`, `X` the unit so `E[Y | X] = E Y = 1/2`, `Q = 1`) satisfies
Assumptions 23.1 and 23.2, and Theorem 23.2 applies to a measurable NLLS estimator. -/
theorem theorem_23_2_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)), (∀ n, Measurable (θh n)) ∧
      IsMEstimatorMin (mObjective (nllsRho instY Prod.snd fun _ θ => θ 0) instW) instΘ θh ∧
      TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀)))
        atTop id (fun _ => instP) (multivariateGaussian 0
          ((nllsQ instP instW Prod.snd nllsInstDm mlbθ₀)⁻¹ *
            nllsOmega instP instW instY Prod.snd (fun _ θ => θ 0) nllsInstDm mlbθ₀ *
              (nllsQ instP instW Prod.snd nllsInstDm mlbθ₀)⁻¹)) := by
  have hP := Econometrics.ExtremumEstimators.inst_isProbabilityMeasure
  obtain ⟨θh, hm, hmin⟩ := nlls_inst_estimator
  have hy : Measurable instY := measurable_of_countable _
  have hW := Econometrics.ExtremumEstimators.inst_randomSample
  have hc : ∀ᵐ w ∂(instP.map (instW 0)),
      ContinuousOn ((fun (_ : Unit) (θ : Fin 1 → ℝ) => θ 0) (Prod.snd w)) instΘ :=
    ae_of_all _ fun _ => (continuous_apply 0).continuousOn
  have hY4 : MemLp (fun ω => instY (instW 0 ω)) 4 instP := by
    refine MemLp.of_bound (hy.comp (hW.measurable 0)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    obtain ⟨h0, h1⟩ := Econometrics.ExtremumEstimators.inst_y (instW 0 ω)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hcm : instP[fun ω => instY (instW 0 ω) |
      MeasurableSpace.comap (fun ω => Prod.snd (instW 0 ω)) inferInstance] =ᵐ[instP]
        fun ω => (fun (_ : Unit) (θ : Fin 1 → ℝ) => θ 0) (Prod.snd (instW 0 ω)) mlbθ₀ := by
    have hf : (fun ω : ℕ → Bool × Unit => Prod.snd (instW 0 ω)) = fun _ => () := rfl
    rw [hf, MeasurableSpace.comap_const, condExp_bot']
    refine ae_of_all _ fun ω => ?_
    rw [Econometrics.ExtremumEstimators.inst_integral (fun w => instY w)]
    simp [instY, mlbθ₀]
  have hball : ball mlbθ₀ (1 / 2) ⊆ instΘ := Econometrics.ExtremumEstimators.inst_ball_sub
  have hproj : ‖(ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa using norm_le_pi_norm x 0
  have hQ : (nllsQ instP instW Prod.snd nllsInstDm mlbθ₀).PosDef := by
    have e : nllsQ instP instW Prod.snd nllsInstDm mlbθ₀ = 1 := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [nllsQ, nllsInstDm]
    rw [e]
    exact Matrix.PosDef.one
  have h := theorem_23_2 (yF := instY) (xF := Prod.snd) (m := fun _ θ => θ 0)
    (mb := fun _ => 1) (Dm := nllsInstDm) (D2m := fun _ _ _ => 0) (M₁ := fun _ => 1)
    (M₂ := fun _ => 0) hW hy measurable_snd hc nlls_inst_bound
    (isCompact_univ_pi fun _ => isCompact_Icc) (fun _ _ => measurable_const)
    nlls_inst_identified hmin hm hcm hY4 (memLp_const 1) (by norm_num : (0 : ℝ) < 1 / 2) hball
    (fun _ θ _ => hasFDerivAt_apply 0 θ) (fun _ θ _ _ => hasFDerivAt_const _ θ)
    (fun _ _ _ => continuousOn_const) (fun _ _ _ => measurable_const)
    (fun _ _ _ _ => measurable_const) (fun _ _ _ => hproj) (fun _ _ _ _ _ => by simp)
    (memLp_const 1) (memLp_const 0) hQ
  exact ⟨hP, θh, hm, hmin, h⟩

end Hansen.NonlinearLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Covariance matrix estimation for NLLS (Hansen §23.5)

Hansen, *Econometrics* (2022), §23.5, pp. 778–779.

* The Box–Cox regression `m(x, β₀, β₁, λ) = β₀ + β₁x^(λ)` (`boxCoxReg`) and its linearised
  regressor `m_θ = (1, x^(λ), β₁(x^λ log x − x^(λ))/λ)` for `λ ≠ 0`, with third entry
  `β₁ log²(x)/2` at `λ = 0` (`boxCox_mtheta_b0`, `boxCox_mtheta_b1`, `boxCox_mtheta_lam`,
  `boxCox_mtheta_lam_zero`). **Printed error** (p. 778): the third entry is printed without the
  factor `β₁` (both for `λ ≠ 0` and, as `log²(x)/2`, for `λ = 0`, and in the estimate
  `(1 − x^λ̂ + λ̂x^λ̂ log x)/λ̂²`); the printed entries are not the derivatives
  (`boxCox_mtheta_printed_false`, at `β₁ = 2`, `x = e`).
* (23.6): `Q̂ = (1/n) Σ m̂_θi m̂_θi'` (`nllsQhat`), `Ω̂ = (1/n) Σ m̂_θi m̂_θi' êᵢ²` (`nllsOmegaHat`,
  `nllsOmegaHat_eq`), `V̂ = Q̂⁻¹Ω̂Q̂⁻¹` (`nllsVhat`), all positive semidefinite
  (`nllsQhat_posSemidef`, `nllsOmegaHat_posSemidef`, `nllsVhat_posSemidef`), built on
  Chapter 22's `omegaHat`; the homoskedastic estimator `V̂⁰ = Q̂⁻¹σ̂²`, `σ̂² = (1/n) Σ êᵢ²`
  (`nllsVhat0`, `nllsVhat0_posSemidef`). Standard errors are Chapter 22's `stdErr`
  (`Hansen.MEstimators.stdErr_sq`), cluster-robust `Ω̂` is `Hansen.MEstimators.omegaCluster` with
  `m̂_θi êᵢ` as scores.
-/

namespace Hansen.NonlinearLeastSquares

open Matrix

/-! ### The Box–Cox linearised regressor -/

/-- Hansen, §23.5, p. 778: the Box–Cox regression function `m(x, β₀, β₁, λ) = β₀ + β₁ x^(λ)`. -/
noncomputable def boxCoxReg (β₀ β₁ lam x : ℝ) : ℝ := β₀ + β₁ * boxCox lam x

/-- Hansen, p. 778: the first entry of `m_θ`, `∂m/∂β₀ = 1`. -/
theorem boxCox_mtheta_b0 (β₀ β₁ lam x : ℝ) :
    HasDerivAt (fun b => boxCoxReg b β₁ lam x) 1 β₀ := by
  simpa [boxCoxReg] using (hasDerivAt_id β₀).add_const (β₁ * boxCox lam x)

/-- Hansen, p. 778: the second entry of `m_θ`, `∂m/∂β₁ = x^(λ)`. -/
theorem boxCox_mtheta_b1 (β₀ β₁ lam x : ℝ) :
    HasDerivAt (fun b => boxCoxReg β₀ b lam x) (boxCox lam x) β₁ := by
  simpa [boxCoxReg] using ((hasDerivAt_id β₁).mul_const (boxCox lam x)).const_add β₀

/-- Hansen, p. 778, **corrected**: the third entry of `m_θ` for `λ ≠ 0` is
`∂m/∂λ = β₁(x^λ log x − x^(λ))/λ` (printed without `β₁`). -/
theorem boxCox_mtheta_lam {β₀ β₁ lam x : ℝ} (hx : 0 < x) (hl : lam ≠ 0) :
    HasDerivAt (fun l => boxCoxReg β₀ β₁ l x)
      (β₁ * ((x ^ lam * Real.log x - boxCox lam x) / lam)) lam := by
  simpa [boxCoxReg] using ((boxCox_hasDerivAt hx hl).const_mul β₁).const_add β₀

/-- Hansen, p. 778, **corrected**: for `λ = 0` the third entry is `β₁ log²(x)/2` (printed
`log²(x)/2`). -/
theorem boxCox_mtheta_lam_zero {β₀ β₁ x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun l => boxCoxReg β₀ β₁ l x) (β₁ * (Real.log x ^ 2 / 2)) 0 := by
  simpa [boxCoxReg] using ((boxCox_hasDerivAt_zero hx).const_mul β₁).const_add β₀

/-- Hansen, p. 778, **printed error**: the printed third entries of `m_θ`,
`(x^λ log x − x^(λ))/λ` and (at `λ = 0`) `log²(x)/2`, are not `∂m/∂λ`. At `β₁ = 2`, `x = e`:
`∂m/∂λ = 2` at `λ = 1` (printed `1`) and `∂m/∂λ = 1` at `λ = 0` (printed `1/2`). -/
theorem boxCox_mtheta_printed_false :
    ¬ HasDerivAt (fun l => boxCoxReg 0 2 l (Real.exp 1))
        ((Real.exp 1 ^ (1 : ℝ) * Real.log (Real.exp 1) - boxCox 1 (Real.exp 1)) / 1) 1 ∧
      ¬ HasDerivAt (fun l => boxCoxReg 0 2 l (Real.exp 1)) (Real.log (Real.exp 1) ^ 2 / 2) 0 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := boxCox_mtheta_lam (β₀ := 0) (β₁ := 2) he one_ne_zero
    have := h.unique h2
    rw [boxCox_one, Real.rpow_one, Real.log_exp] at this
    norm_num at this
  · have h2 := boxCox_mtheta_lam_zero (β₀ := 0) (β₁ := 2) he
    have := h.unique h2
    rw [Real.log_exp] at this
    norm_num at this

/-! ### The covariance matrix estimators (23.6) -/

/-- Hansen, (23.6), p. 778: `Q̂ = (1/n) Σ m̂_θi m̂_θi'` (Chapter 22's `omegaHat` of `m̂_θi`). -/
noncomputable def nllsQhat {n p : ℕ} (mh : Fin n → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Hansen.MEstimators.omegaHat mh

/-- Hansen, (23.6), p. 778: `Ω̂ = (1/n) Σ m̂_θi m̂_θi' êᵢ²`, the `omegaHat` of the scores
`m̂_θi êᵢ`. -/
noncomputable def nllsOmegaHat {n p : ℕ} (mh : Fin n → Fin p → ℝ) (eh : Fin n → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Hansen.MEstimators.omegaHat fun i => eh i • mh i

/-- Hansen, (23.6): `Ω̂ = (1/n) Σ êᵢ² m̂_θi m̂_θi'`. -/
theorem nllsOmegaHat_eq {n p : ℕ} (mh : Fin n → Fin p → ℝ) (eh : Fin n → ℝ) :
    nllsOmegaHat mh eh = (n : ℝ)⁻¹ • ∑ i, eh i ^ 2 • vecMulVec (mh i) (mh i) := by
  simp only [nllsOmegaHat, Hansen.MEstimators.omegaHat]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ext j k
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

/-- Hansen, (23.6): `V̂ = Q̂⁻¹Ω̂Q̂⁻¹`. -/
noncomputable def nllsVhat {n p : ℕ} (mh : Fin n → Fin p → ℝ) (eh : Fin n → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (nllsQhat mh)⁻¹ * nllsOmegaHat mh eh * (nllsQhat mh)⁻¹

/-- Hansen, p. 779: the homoskedastic estimator `V̂⁰ = Q̂⁻¹σ̂²`, `σ̂² = (1/n) Σ êᵢ²`. -/
noncomputable def nllsVhat0 {n p : ℕ} (mh : Fin n → Fin p → ℝ) (eh : Fin n → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  ((n : ℝ)⁻¹ * ∑ i, eh i ^ 2) • (nllsQhat mh)⁻¹

/-- `Q̂` is positive semidefinite. -/
theorem nllsQhat_posSemidef {n p : ℕ} (mh : Fin n → Fin p → ℝ) : (nllsQhat mh).PosSemidef :=
  Hansen.MEstimators.omegaHat_posSemidef mh

/-- `Ω̂` is positive semidefinite. -/
theorem nllsOmegaHat_posSemidef {n p : ℕ} (mh : Fin n → Fin p → ℝ) (eh : Fin n → ℝ) :
    (nllsOmegaHat mh eh).PosSemidef :=
  Hansen.MEstimators.omegaHat_posSemidef _

/-- `V̂ = Q̂⁻¹Ω̂Q̂⁻¹` is positive semidefinite (so the standard errors `√(V̂ⱼⱼ/n)` of
`Hansen.MEstimators.stdErr` are well defined). -/
theorem nllsVhat_posSemidef {n p : ℕ} (mh : Fin n → Fin p → ℝ) (eh : Fin n → ℝ) :
    (nllsVhat mh eh).PosSemidef := by
  have hH := (nllsQhat_posSemidef mh).1
  have h := (nllsOmegaHat_posSemidef mh eh).mul_mul_conjTranspose_same (nllsQhat mh)⁻¹
  rwa [conjTranspose_nonsing_inv, hH.eq] at h

/-- `V̂⁰ = Q̂⁻¹σ̂²` is positive semidefinite. -/
theorem nllsVhat0_posSemidef {n p : ℕ} (mh : Fin n → Fin p → ℝ) (eh : Fin n → ℝ) :
    (nllsVhat0 mh eh).PosSemidef := by
  refine (nllsQhat_posSemidef mh).inv.smul ?_
  positivity

end Hansen.NonlinearLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Nonlinear panel models (Hansen §23.6)

Hansen, *Econometrics* (2022), §23.6, p. 779: the nonlinear regression with an additive individual
effect, `Yᵢₜ = m(Xᵢₜ, θ) + uᵢ + εᵢₜ`, observed for one individual at `T` periods (Hansen's `Sᵢ`
with `Tᵢ` elements; the transformations act individual by individual).

* `withinTr`: the within transformation `ḟₜ = fₜ − (1/T) Σₛ fₛ`; (23.7)
  `Ẏᵢₜ = ṁ(Xᵢₜ, θ) + ε̇ᵢₜ`: the individual effect is eliminated (`eq_23_7`).
* p. 779, "`ṁ(Xᵢₜ, θ)` … is not `m(Ẋᵢₜ, θ)`": `eq_23_7_not_within_regressor`
  (`m(x, θ) = x²`, `X = (0, 2)`).
* (23.8): `ΔYᵢₜ = Δm(Xᵢₜ, θ) + Δεᵢₜ` (`eq_23_8`).
* The remarks on strict exogeneity and on GMM for dynamic panels are not formalised (discussion).
-/

namespace Hansen.NonlinearLeastSquares

/-- Hansen, §23.6, p. 779: the within transformation `ḟₜ = fₜ − (1/T) Σₛ fₛ` of a series observed
at `T` periods. -/
noncomputable def withinTr {T : ℕ} (f : Fin T → ℝ) (t : Fin T) : ℝ :=
  f t - (T : ℝ)⁻¹ * ∑ s, f s

/-- Hansen, (23.7), p. 779: applying the within transformation to
`Yᵢₜ = m(Xᵢₜ, θ) + uᵢ + εᵢₜ` gives `Ẏᵢₜ = ṁ(Xᵢₜ, θ) + ε̇ᵢₜ`: the individual effect `uᵢ`
drops out. -/
theorem eq_23_7 {T : ℕ} (hT : 0 < T) {Y mθ ε : Fin T → ℝ} {u : ℝ}
    (hY : ∀ t, Y t = mθ t + u + ε t) (t : Fin T) :
    withinTr Y t = withinTr mθ t + withinTr ε t := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hs : ∑ s, Y s = ∑ s, mθ s + T * u + ∑ s, ε s := by
    simp only [hY, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp only [withinTr, hs, hY t]
  field_simp
  ring

/-- Hansen, p. 779: "`ṁ(Xᵢₜ, θ)` is the within transformation applied to `m(Xᵢₜ, θ)`. It is not
`m(Ẋᵢₜ, θ)`": for `m(x, θ) = x²` and `X = (0, 2)`, the within transform of `m(Xₜ)` at `t = 1` is
`−2`, while `m(Ẋ₁) = (−1)² = 1`. -/
theorem eq_23_7_not_within_regressor :
    withinTr (fun t => (![0, 2] t : ℝ) ^ 2) 0 ≠ (withinTr ![(0 : ℝ), 2] 0) ^ 2 := by
  simp only [withinTr, Fin.sum_univ_two]
  norm_num

/-- Hansen, (23.8), p. 779: first differencing `Yᵢₜ = m(Xᵢₜ, θ) + uᵢ + εᵢₜ` gives
`ΔYᵢₜ = Δm(Xᵢₜ, θ) + Δεᵢₜ`, `Δm(Xᵢₜ, θ) = m(Xᵢₜ, θ) − m(Xᵢ,ₜ₋₁, θ)`. -/
theorem eq_23_8 {Y mθ ε : ℕ → ℝ} {u : ℝ} (hY : ∀ t, Y t = mθ t + u + ε t) (t : ℕ) :
    Y (t + 1) - Y t = (mθ (t + 1) - mθ t) + (ε (t + 1) - ε t) := by
  rw [hY, hY]
  ring

end Hansen.NonlinearLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Threshold models and testing for nonlinear components (Hansen §§23.7–23.8)

Hansen, *Econometrics* (2022), §§23.7–23.8, pp. 780–786.

* `thresholdFn`: `Y = β₁'X₁ + β₂'X₂ 1{Q ≥ γ} + e`; the full threshold specification is
  `θ₁'X` below and `θ₂'X` above the threshold with `θ₁ = β₁`, `θ₂ = β₁ + β₂`
  (`threshold_full`).
* `simpleThr`: `α₁ + β₁X + α₂1{X ≥ γ} + β₂X1{X ≥ γ}`. It is continuous at `γ` iff
  `α₂ + β₂γ = 0` (`threshold_continuousAt_iff`), which is the regression kink restriction; the
  kink function (23.4) (with `β₃ = 0`) is a simple threshold function satisfying it
  (`kink_eq_threshold`). **Printed error** (p. 780): the restriction is printed `α + βγ = 0`; read
  as `α₁ + β₁γ = 0` it is neither necessary nor sufficient (`threshold_printed_false`).
* p. 783: the limit law of the threshold `F` statistic, `P[ξ ≤ x] = (1 − e^{−x/2})²` (`xiCdf`),
  is a distribution function on `[0, ∞)` (`xiCdf_zero`, `xiCdf_mono`, `xiCdf_lt_one`,
  `xiCdf_tendsto_one`); its `1 − α` quantile solves `(1 − e^{−c/2})² = 1 − α` uniquely and is
  `c₁₋α = −2 log(1 − √(1 − α))` (`xiQuantile`, `xiQuantile_spec`, `xiQuantile_unique`,
  `xiQuantile_pos`); `7.35 < c.95 < 7.36` and `10.59 < c.99 < 10.6` (`xi_c95`, `xi_c99`: the
  printed `7.35` and `10.6` are correct roundings).
* p. 783: the test-inversion confidence set
  `{γ : n(S*ₙ(γ) − S*ₙ(γ̂))/S*ₙ(γ̂) ≤ c} = {γ : S*ₙ(γ) ≤ S*ₙ(γ̂)(1 + c/n)}` (`ci_threshold_eq`).
* §23.8: `Fₙ(γ) = n(S̃ₙ − S*ₙ(γ))/S*ₙ(γ)` (`fStat`) is an affine function of `1/S*ₙ(γ)`
  (`fStat_affine`), so `F = max_γ Fₙ(γ) = Fₙ(γ̂)` (`fStat_max`, `fStat_iSup`).
* §23.8, p. 786: the `F` statistic is unchanged when `X'b` is added to `Y` (`ssrMin_shift`,
  `ssrMin₂_shift`, `fStat_shift_invariant`): this is why the bootstrap may use
  `Yᵢ* = β̂'Xᵢ + êᵢξᵢ*`. **Printed slip**: Hansen writes "invariant to the bootstrap value of `δ`"
  (and `β̂'Zᵢ`); the invariance is in `β`.
* The asymptotic theory (Chan 1993, Hansen 2000, Andrews–Ploberger 1994, Hansen 1996) is
  deferred (proposal decision 6, empirical-process results); the multiplier bootstrap algorithm
  and the Card–Mas–Rothstein application are not formalised (algorithm, empirical).
-/

namespace Hansen.NonlinearLeastSquares

open Filter Topology

/-! ### Threshold regression functions -/

/-- Hansen, §23.7, p. 780: the threshold regression function `β₁'X₁ + β₂'X₂ 1{Q ≥ γ}`. -/
noncomputable def thresholdFn {k₁ k₂ : ℕ} (β₁ : Fin k₁ → ℝ) (β₂ : Fin k₂ → ℝ) (γ : ℝ)
    (x₁ : Fin k₁ → ℝ) (x₂ : Fin k₂ → ℝ) (q : ℝ) : ℝ :=
  β₁ ⬝ᵥ x₁ + (β₂ ⬝ᵥ x₂) * if γ ≤ q then 1 else 0

/-- Hansen, p. 780: the full threshold specification (`X₁ = X₂ = X`) is `θ₁'X` for `Q < γ` and
`θ₂'X` for `Q ≥ γ`, with `θ₁ = β₁` and `θ₂ = β₁ + β₂`. -/
theorem threshold_full {k : ℕ} (β₁ β₂ : Fin k → ℝ) (γ : ℝ) (x : Fin k → ℝ) (q : ℝ) :
    thresholdFn β₁ β₂ γ x x q = if q < γ then β₁ ⬝ᵥ x else (β₁ + β₂) ⬝ᵥ x := by
  unfold thresholdFn
  split_ifs with h1 h2 h2
  · exact absurd h1 (not_le.2 h2)
  · rw [mul_one, add_dotProduct]
  · rw [mul_zero, add_zero]
  · exact absurd (not_lt.1 h2) h1

/-- Hansen, p. 780: the simple full threshold model with one regressor,
`α₁ + β₁X + α₂1{X ≥ γ} + β₂X1{X ≥ γ}`. -/
noncomputable def simpleThr (α₁ β₁ α₂ β₂ γ x : ℝ) : ℝ :=
  α₁ + β₁ * x + α₂ * (if γ ≤ x then 1 else 0) + β₂ * x * (if γ ≤ x then 1 else 0)

/-- Hansen, p. 780, **corrected**: the simple threshold function is continuous at `X = γ` (no
discontinuity, the regression kink model) iff `α₂ + β₂γ = 0`. -/
theorem threshold_continuousAt_iff (α₁ β₁ α₂ β₂ γ : ℝ) :
    ContinuousAt (simpleThr α₁ β₁ α₂ β₂ γ) γ ↔ α₂ + β₂ * γ = 0 := by
  constructor
  · intro h
    have h1 : Tendsto (simpleThr α₁ β₁ α₂ β₂ γ) (𝓝[<] γ) (𝓝 (simpleThr α₁ β₁ α₂ β₂ γ γ)) :=
      h.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (simpleThr α₁ β₁ α₂ β₂ γ) (𝓝[<] γ) (𝓝 (α₁ + β₁ * γ)) := by
      have hc : Tendsto (fun x => α₁ + β₁ * x) (𝓝[<] γ) (𝓝 (α₁ + β₁ * γ)) :=
        ((continuous_const.add (continuous_const.mul continuous_id)).tendsto γ).mono_left
          nhdsWithin_le_nhds
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : ¬ γ ≤ x := not_le.2 hx
      simp only [simpleThr, hx', ↓reduceIte, mul_zero, add_zero]
    have := tendsto_nhds_unique h1 h2
    simp only [simpleThr, le_refl, ↓reduceIte, mul_one] at this
    linarith
  · intro h
    have e : simpleThr α₁ β₁ α₂ β₂ γ = fun x => α₁ + β₁ * x + β₂ * max (x - γ) 0 := by
      funext x
      have hα : α₂ = -(β₂ * γ) := by linarith
      by_cases hx : γ ≤ x
      · simp only [simpleThr, hx, ↓reduceIte, max_eq_left (sub_nonneg.2 hx), hα]
        ring
      · simp only [simpleThr, hx, ↓reduceIte, max_eq_right (by linarith [not_le.1 hx] :
          x - γ ≤ 0)]
        ring
    rw [e]
    exact (by fun_prop : Continuous fun x => α₁ + β₁ * x + β₂ * max (x - γ) 0).continuousAt

/-- Hansen, p. 780, **printed error**: "The Regression Kink model imposes the restriction
`α + βγ = 0`". Read as `α₁ + β₁γ = 0` it is neither sufficient (`α₁ = β₁ = β₂ = 0`, `α₂ = 1`,
`γ = 0`: a jump) nor necessary (`α₁ = 1`, `β₁ = α₂ = β₂ = 0`, `γ = 0`: continuous); the
restriction is `α₂ + β₂γ = 0` (`threshold_continuousAt_iff`). -/
theorem threshold_printed_false :
    ((0 : ℝ) + 0 * 0 = 0 ∧ ¬ ContinuousAt (simpleThr 0 0 1 0 0) 0) ∧
      (ContinuousAt (simpleThr 1 0 0 0 0) 0 ∧ (1 : ℝ) + 0 * 0 ≠ 0) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨?_, by norm_num⟩⟩
  · rw [threshold_continuousAt_iff]
    norm_num
  · rw [threshold_continuousAt_iff]
    norm_num

/-- Hansen, pp. 773 and 780: the regression kink function (23.4) (with `β₃ = 0`) is the simple
threshold function with `α₁ = β₄ − β₁c`, slope `β₁`, `α₂ = −(β₂ − β₁)c`, slope change
`β₂ − β₁` and `γ = c`; it satisfies the kink restriction `α₂ + (β₂ − β₁)c = 0`. -/
theorem kink_eq_threshold (β₁ β₂ β₄ c x y : ℝ) :
    kinkFn β₁ β₂ 0 β₄ c x y = simpleThr (β₄ - β₁ * c) β₁ (-((β₂ - β₁) * c)) (β₂ - β₁) c x ∧
      -((β₂ - β₁) * c) + (β₂ - β₁) * c = 0 := by
  refine ⟨?_, by ring⟩
  by_cases hx : c ≤ x
  · simp only [kinkFn, simpleThr, hx, ↓reduceIte, min_eq_right (sub_nonneg.2 hx),
      max_eq_left (sub_nonneg.2 hx)]
    ring
  · have h' : x - c ≤ 0 := by linarith [not_le.1 hx]
    simp only [kinkFn, simpleThr, hx, ↓reduceIte, min_eq_left h', max_eq_right h']
    ring

/-! ### The limit law `ξ` and its quantiles (p. 783) -/

/-- Hansen, p. 783: `P[ξ ≤ x] = (1 − exp(−x/2))²`. -/
noncomputable def xiCdf (x : ℝ) : ℝ := (1 - Real.exp (-x / 2)) ^ 2

/-- `P[ξ ≤ 0] = 0`. -/
theorem xiCdf_zero : xiCdf 0 = 0 := by simp [xiCdf]

/-- The distribution function of `ξ` is nondecreasing on `[0, ∞)`. -/
theorem xiCdf_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : xiCdf x ≤ xiCdf y := by
  unfold xiCdf
  have h1 : Real.exp (-y / 2) ≤ Real.exp (-x / 2) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- `P[ξ ≤ x] < 1`. -/
theorem xiCdf_lt_one {x : ℝ} (hx : 0 ≤ x) : xiCdf x < 1 := by
  unfold xiCdf
  have h1 := Real.exp_pos (-x / 2)
  have h2 : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith

/-- `P[ξ ≤ x] → 1` as `x → ∞`. -/
theorem xiCdf_tendsto_one : Tendsto xiCdf atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => Real.exp (-x / 2)) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => -x / 2) atTop atBot := by
      have h0 := tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      refine h0.congr fun x => ?_
      simp [neg_div]
    exact Real.tendsto_exp_atBot.comp this
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).pow 2
  simp only [sub_zero, one_pow] at this
  exact this

/-- Hansen, p. 783: the `1 − α` quantile of `ξ`, `c₁₋α = −2 log(1 − √(1 − α))`. -/
noncomputable def xiQuantile (α : ℝ) : ℝ := -2 * Real.log (1 - Real.sqrt (1 - α))

/-- For `0 < α < 1`, `0 < √(1 − α) < 1`. -/
theorem xi_sqrt_bounds {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    0 < Real.sqrt (1 - α) ∧ Real.sqrt (1 - α) < 1 := by
  refine ⟨Real.sqrt_pos.2 (by linarith), ?_⟩
  rw [Real.sqrt_lt' one_pos]
  linarith

/-- Hansen, p. 783: `c₁₋α = −2 log(1 − √(1 − α))` solves `(1 − exp(−c₁₋α/2))² = 1 − α`. -/
theorem xiQuantile_spec {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : xiCdf (xiQuantile α) = 1 - α := by
  obtain ⟨hs0, hs1⟩ := xi_sqrt_bounds h0 h1
  have he : Real.exp (-xiQuantile α / 2) = 1 - Real.sqrt (1 - α) := by
    have : -xiQuantile α / 2 = Real.log (1 - Real.sqrt (1 - α)) := by
      unfold xiQuantile
      ring
    rw [this, Real.exp_log (by linarith)]
  rw [xiCdf, he, sub_sub_cancel, Real.sq_sqrt (by linarith)]

/-- Hansen, p. 783: `c₁₋α > 0`. -/
theorem xiQuantile_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < xiQuantile α := by
  obtain ⟨hs0, hs1⟩ := xi_sqrt_bounds h0 h1
  unfold xiQuantile
  have : Real.log (1 - Real.sqrt (1 - α)) < 0 := Real.log_neg (by linarith) (by linarith)
  linarith

/-- Hansen, p. 783: the solution of `(1 − exp(−c/2))² = 1 − α` with `c ≥ 0` is unique, so it is
the `1 − α` quantile `c₁₋α`. -/
theorem xiQuantile_unique {α c : ℝ} (h0 : 0 < α) (h1 : α < 1) (hc : 0 ≤ c)
    (h : xiCdf c = 1 - α) : c = xiQuantile α := by
  obtain ⟨hs0, hs1⟩ := xi_sqrt_bounds h0 h1
  have hn : 0 ≤ 1 - Real.exp (-c / 2) := by
    have : Real.exp (-c / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hs : 1 - Real.exp (-c / 2) = Real.sqrt (1 - α) := by
    rw [← h, xiCdf, Real.sqrt_sq hn]
  have he : Real.exp (-c / 2) = 1 - Real.sqrt (1 - α) := by linarith
  have hl : -c / 2 = Real.log (1 - Real.sqrt (1 - α)) := by
    rw [← he, Real.log_exp]
  unfold xiQuantile
  linarith

/-- Upper bound `exp x ≤ Σ_{m<10} x^m/m! + x^10·11/(10!·10)` for `0 ≤ x ≤ 1`. -/
theorem xi_exp_upper {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ (∑ m ∈ Finset.range 10, x ^ m / m.factorial) +
      x ^ 10 * (10 + 1) / (Nat.factorial 10 * 10) :=
  Real.exp_bound' h0 h1 (by norm_num)

/-- Hansen, p. 783: `c.95 = −2 log(1 − √.95) ∈ (7.35, 7.36)`: the printed `7.35` is correct. -/
theorem xi_c95 : 7.35 < xiQuantile 0.05 ∧ xiQuantile 0.05 < 7.36 := by
  have hs1 : (0.974679 : ℝ) < Real.sqrt (1 - 0.05) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2 : Real.sqrt (1 - 0.05) < (0.97468 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < 1 - Real.sqrt (1 - 0.05) := by linarith
  have he3 : ∀ y : ℝ, Real.exp (3 + y) = Real.exp 1 ^ 3 * Real.exp y := by
    intro y
    rw [Real.exp_add]
    congr 1
    rw [← Real.exp_nat_mul]
    norm_num
  have hel := Real.exp_one_gt_d9
  have heu := Real.exp_one_lt_d9
  unfold xiQuantile
  constructor
  · -- `1 − √.95 < exp(−3.675)`, i.e. `(1 − √.95) exp(3.675) < 1`
    have hu := xi_exp_upper (x := 0.675) (by norm_num) (by norm_num)
    have hE : Real.exp 3.675 < 2.7182818286 ^ 3 * 1.9641 := by
      rw [show (3.675 : ℝ) = 3 + 0.675 by norm_num, he3]
      have h3 : Real.exp 1 ^ 3 < 2.7182818286 ^ 3 :=
        pow_lt_pow_left₀ heu (by positivity) (by norm_num)
      have h4 : Real.exp 0.675 ≤ 1.9641 :=
        hu.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      calc Real.exp 1 ^ 3 * Real.exp 0.675 ≤ Real.exp 1 ^ 3 * 1.9641 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ < 2.7182818286 ^ 3 * 1.9641 := by nlinarith
    have hlog : Real.log (1 - Real.sqrt (1 - 0.05)) < -3.675 := by
      rw [Real.log_lt_iff_lt_exp hpos, Real.exp_neg, lt_inv_comm₀ hpos (Real.exp_pos _)]
      calc Real.exp 3.675 < 2.7182818286 ^ 3 * 1.9641 := hE
        _ < (1 - 0.974679)⁻¹ := by norm_num
        _ < (1 - Real.sqrt (1 - 0.05))⁻¹ := by
            rw [inv_lt_inv₀ (by norm_num) hpos]
            linarith
    linarith
  · -- `exp(−3.68) < 1 − √.95`
    have hl := Real.sum_le_exp_of_nonneg (x := 0.68) (by norm_num) 8
    have hE : 2.7182818283 ^ 3 * 1.9738 < Real.exp 3.68 := by
      rw [show (3.68 : ℝ) = 3 + 0.68 by norm_num, he3]
      have h3 : 2.7182818283 ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ hel (by positivity) (by norm_num)
      have h4 : 1.9738 ≤ Real.exp 0.68 :=
        le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) hl
      calc (2.7182818283 : ℝ) ^ 3 * 1.9738 < Real.exp 1 ^ 3 * 1.9738 := by nlinarith
        _ ≤ Real.exp 1 ^ 3 * Real.exp 0.68 := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hlog : -3.68 < Real.log (1 - Real.sqrt (1 - 0.05)) := by
      rw [Real.lt_log_iff_exp_lt hpos, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hpos]
      calc (1 - Real.sqrt (1 - 0.05))⁻¹ < (1 - 0.97468)⁻¹ := by
            rw [inv_lt_inv₀ hpos (by norm_num)]
            linarith
        _ < 2.7182818283 ^ 3 * 1.9738 := by norm_num
        _ < Real.exp 3.68 := hE
    linarith

/-- Hansen, p. 783: `c.99 = −2 log(1 − √.99) ∈ (10.59, 10.6)`: the printed `10.6` is the
rounding of `10.59…`. -/
theorem xi_c99 : 10.59 < xiQuantile 0.01 ∧ xiQuantile 0.01 < 10.6 := by
  have hs1 : (0.994987 : ℝ) < Real.sqrt (1 - 0.01) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2 : Real.sqrt (1 - 0.01) < (0.9949875 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < 1 - Real.sqrt (1 - 0.01) := by linarith
  have he5 : ∀ y : ℝ, Real.exp (5 + y) = Real.exp 1 ^ 5 * Real.exp y := by
    intro y
    rw [Real.exp_add]
    congr 1
    rw [← Real.exp_nat_mul]
    norm_num
  have hel := Real.exp_one_gt_d9
  have heu := Real.exp_one_lt_d9
  unfold xiQuantile
  constructor
  · -- `(1 − √.99) exp(5.295) < 1`
    have hu := xi_exp_upper (x := 0.295) (by norm_num) (by norm_num)
    have hE : Real.exp 5.295 < 2.7182818286 ^ 5 * 1.34313 := by
      rw [show (5.295 : ℝ) = 5 + 0.295 by norm_num, he5]
      have h3 : Real.exp 1 ^ 5 < 2.7182818286 ^ 5 :=
        pow_lt_pow_left₀ heu (by positivity) (by norm_num)
      have h4 : Real.exp 0.295 ≤ 1.34313 :=
        hu.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      calc Real.exp 1 ^ 5 * Real.exp 0.295 ≤ Real.exp 1 ^ 5 * 1.34313 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ < 2.7182818286 ^ 5 * 1.34313 := by nlinarith
    have hlog : Real.log (1 - Real.sqrt (1 - 0.01)) < -5.295 := by
      rw [Real.log_lt_iff_lt_exp hpos, Real.exp_neg, lt_inv_comm₀ hpos (Real.exp_pos _)]
      calc Real.exp 5.295 < 2.7182818286 ^ 5 * 1.34313 := hE
        _ < (1 - 0.994987)⁻¹ := by norm_num
        _ < (1 - Real.sqrt (1 - 0.01))⁻¹ := by
            rw [inv_lt_inv₀ (by norm_num) hpos]
            linarith
    linarith
  · -- `exp(−5.3) < 1 − √.99`
    have hl := Real.sum_le_exp_of_nonneg (x := 0.3) (by norm_num) 8
    have hE : 2.7182818283 ^ 5 * 1.34985 < Real.exp 5.3 := by
      rw [show (5.3 : ℝ) = 5 + 0.3 by norm_num, he5]
      have h3 : 2.7182818283 ^ 5 < Real.exp 1 ^ 5 :=
        pow_lt_pow_left₀ hel (by positivity) (by norm_num)
      have h4 : 1.34985 ≤ Real.exp 0.3 :=
        le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) hl
      calc (2.7182818283 : ℝ) ^ 5 * 1.34985 < Real.exp 1 ^ 5 * 1.34985 := by nlinarith
        _ ≤ Real.exp 1 ^ 5 * Real.exp 0.3 := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hlog : -5.3 < Real.log (1 - Real.sqrt (1 - 0.01)) := by
      rw [Real.lt_log_iff_exp_lt hpos, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hpos]
      calc (1 - Real.sqrt (1 - 0.01))⁻¹ < (1 - 0.9949875)⁻¹ := by
            rw [inv_lt_inv₀ hpos (by norm_num)]
            linarith
        _ < 2.7182818283 ^ 5 * 1.34985 := by norm_num
        _ < Real.exp 5.3 := hE
    linarith

/-! ### Confidence sets and the `F` statistic -/

/-- Hansen, p. 783: the test-inversion confidence set for the threshold,
`{γ : n(S*ₙ(γ) − S*ₙ(γ̂))/S*ₙ(γ̂) ≤ c} = {γ : S*ₙ(γ) ≤ S*ₙ(γ̂)(1 + c/n)}`
(for `S*ₙ(γ̂) > 0`, `n > 0`). -/
theorem ci_threshold_eq {Γ : Type*} (S : Γ → ℝ) {γh : Γ} (hS : 0 < S γh) {n : ℝ} (hn : 0 < n)
    (c : ℝ) : {γ | n * (S γ - S γh) / S γh ≤ c} = {γ | S γ ≤ S γh * (1 + c / n)} := by
  ext γ
  simp only [Set.mem_ofPred_eq]
  have e : S γh * (1 + c / n) = (n * S γh + c * S γh) / n := by
    field_simp
  rw [div_le_iff₀ hS, e, le_div_iff₀ hn]
  constructor <;> intro h <;> linarith

/-- Hansen, §23.8, p. 784: `Fₙ(γ) = n(S̃ₙ − S*ₙ(γ))/S*ₙ(γ)`, the classical `F` statistic for
`H₀ : δ = 0` at a known `γ`. -/
noncomputable def fStat (n St Ss : ℝ) : ℝ := n * (St - Ss) / Ss

/-- Hansen, p. 785: "`Fₙ(γ)` is an affine function of the inverse of `S*ₙ(γ)`":
`Fₙ(γ) = nS̃ₙ · S*ₙ(γ)⁻¹ − n`. -/
theorem fStat_affine (n St : ℝ) {Ss : ℝ} (hS : Ss ≠ 0) : fStat n St Ss = n * St * Ss⁻¹ - n := by
  unfold fStat
  field_simp

/-- Hansen, p. 784: `F = max_γ Fₙ(γ) = Fₙ(γ̂)`: if `γ̂` minimises the concentrated criterion
`S*ₙ > 0` and `nS̃ₙ ≥ 0`, then `γ̂` maximises `Fₙ`. -/
theorem fStat_max {Γ : Type*} (S : Γ → ℝ) {γh : Γ} (hpos : ∀ γ, 0 < S γ)
    (hmin : ∀ γ, S γh ≤ S γ) {n St : ℝ} (hn : 0 ≤ n * St) (γ : Γ) :
    fStat n St (S γ) ≤ fStat n St (S γh) := by
  rw [fStat_affine n St (hpos γ).ne', fStat_affine n St (hpos γh).ne']
  have : n * St * (S γ)⁻¹ ≤ n * St * (S γh)⁻¹ :=
    mul_le_mul_of_nonneg_left ((inv_le_inv₀ (hpos γ) (hpos γh)).2 (hmin γ)) hn
  linarith

/-- Hansen, p. 784: `F = sup_γ Fₙ(γ) = Fₙ(γ̂)`. -/
theorem fStat_iSup {Γ : Type*} (S : Γ → ℝ) {γh : Γ} (hpos : ∀ γ, 0 < S γ)
    (hmin : ∀ γ, S γh ≤ S γ) {n St : ℝ} (hn : 0 ≤ n * St) :
    ⨆ γ, fStat n St (S γ) = fStat n St (S γh) := by
  have hb : BddAbove (Set.range fun γ => fStat n St (S γ)) :=
    ⟨fStat n St (S γh), by rintro _ ⟨γ, rfl⟩; exact fStat_max S hpos hmin hn γ⟩
  have : Nonempty Γ := ⟨γh⟩
  exact le_antisymm (ciSup_le (fStat_max S hpos hmin hn)) (le_ciSup hb γh)

/-! ### Invariance of the `F` statistic (the bootstrap remark, p. 786) -/

/-- The least-squares criterion minimised over the coefficients: `S̃(Y) = inf_β Σ (Yᵢ − Xᵢ'β)²`. -/
noncomputable def ssrMin {n k : ℕ} (X : Fin n → Fin k → ℝ) (Y : Fin n → ℝ) : ℝ :=
  ⨅ β : Fin k → ℝ, ∑ i, (Y i - X i ⬝ᵥ β) ^ 2

/-- The criterion of the alternative, `S*(Y) = inf_{β,δ} Σ (Yᵢ − Xᵢ'β − Zᵢ'δ)²`
(with `Zᵢ = Xᵢ(γ)` at a given `γ`). -/
noncomputable def ssrMin₂ {n k l : ℕ} (X : Fin n → Fin k → ℝ) (Z : Fin n → Fin l → ℝ)
    (Y : Fin n → ℝ) : ℝ :=
  ⨅ θ : (Fin k → ℝ) × (Fin l → ℝ), ∑ i, (Y i - X i ⬝ᵥ θ.1 - Z i ⬝ᵥ θ.2) ^ 2

/-- Adding `Xᵢ'b` to `Yᵢ` does not change `S̃`. -/
theorem ssrMin_shift {n k : ℕ} (X : Fin n → Fin k → ℝ) (Y : Fin n → ℝ) (b : Fin k → ℝ) :
    ssrMin X (fun i => Y i + X i ⬝ᵥ b) = ssrMin X Y := by
  unfold ssrMin
  refine Equiv.iInf_congr (Equiv.subRight b) fun β => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.subRight_apply, dotProduct_sub]
  ring

/-- Adding `Xᵢ'b` to `Yᵢ` does not change `S*`. -/
theorem ssrMin₂_shift {n k l : ℕ} (X : Fin n → Fin k → ℝ) (Z : Fin n → Fin l → ℝ)
    (Y : Fin n → ℝ) (b : Fin k → ℝ) :
    ssrMin₂ X Z (fun i => Y i + X i ⬝ᵥ b) = ssrMin₂ X Z Y := by
  unfold ssrMin₂
  refine Equiv.iInf_congr ((Equiv.subRight b).prodCongr (Equiv.refl _)) fun θ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.prodCongr_apply, Equiv.subRight_apply, Equiv.refl_apply, Prod.map_fst,
    Prod.map_snd, dotProduct_sub]
  ring

/-- Hansen, §23.8, p. 786: "In step 2b you can alternatively set `Yᵢ* = β̂'Zᵢ + êᵢξᵢ*`. Tests on
`δ` are invariant to the bootstrap value of [`β`]": the `F` statistic `n(S̃ − S*)/S*` is unchanged
when `Xᵢ'b` is added to every `Yᵢ`. -/
theorem fStat_shift_invariant {n k l : ℕ} (X : Fin n → Fin k → ℝ) (Z : Fin n → Fin l → ℝ)
    (Y : Fin n → ℝ) (b : Fin k → ℝ) (N : ℝ) :
    fStat N (ssrMin X (fun i => Y i + X i ⬝ᵥ b)) (ssrMin₂ X Z (fun i => Y i + X i ⬝ᵥ b)) =
      fStat N (ssrMin X Y) (ssrMin₂ X Z Y) := by
  rw [ssrMin_shift, ssrMin₂_shift]

end Hansen.NonlinearLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises (Hansen §23.11)

Hansen, *Econometrics* (2022), Exercises 23.1–23.10, pp. 787–788 (analytic parts).

* **23.1** `Y = exp(θ) + e`: the CEF is nonlinear in `θ` (`exercise_23_1_a`); with `μ = e^θ` the
  model is linear and least squares gives `μ̂ = Ȳ`, `θ̂ = log Ȳ` (`exercise_23_1_b`); NLLS gives the
  same `θ̂` when `Ȳ > 0` (unique minimiser), and has no minimiser when `Ȳ ≤ 0`
  (`exercise_23_1_c`, `exercise_23_1_c_none`).
* **23.2** `Y^(λ) = β₀ + β₁X + e`: not a nonlinear regression for `Y`. With `λ = 0` and a
  Rademacher error, `E[Y | X] = cosh(1) e^{β₀+β₁X} ≠ e^{β₀+β₁X}` (`exercise_23_2_jensen`); and the
  least-squares criterion in `(λ, β)` is degenerate: when all `Yᵢ > 1`,
  `Σ (Yᵢ^(λ))² → 0` as `λ → −∞`, so `inf = 0` whatever the data (`exercise_23_2_degenerate`).
* **23.3** `β₁/(β₂ + β₃X)`: not identified (scale invariance, `exercise_23_3_a`); identified are
  `γ = (β₁/β₂, β₃/β₂)` (`exercise_23_3_b_reparam`, `exercise_23_3_b`).
* **23.4** `β₁ exp(β₂X)`: identified when `β₁ ≠ 0` and `X` takes two values
  (`exercise_23_4_a`), not when `β₁ = 0` (`exercise_23_4_a_zero`); `m_θ = (e^{β₂X}, β₁Xe^{β₂X})`
  (`exercise_23_4_b`), so `V = Q⁻¹ΩQ⁻¹` of Theorem 23.2 with this `m_θ`.
* **23.5** normal errors: the log density (`exercise_23_5_logpdf`); the concentrated likelihood
  (`exercise_23_5_profile`); the MLE is `θ̂ = argmin Sₙ` (NLLS) and `σ̂² = Sₙ(θ̂)`
  (`exercise_23_5`).
* **23.6** GMM for `exp(X'θ)` with `E[Ze] = 0`: the order condition `ℓ ≥ k` is necessary for the
  rank condition (`exercise_23_6_a`); estimation and covariance are F6's GMM (`gmmObjective`,
  `prop_7_10`, `eq_7_3_36`; not restated).
* **23.7** the delta method for `m(x, θ̂)` (`exercise_23_7`, F4 `theorem_6_8_gaussian`) and the
  interval `m(x, θ̂) ± 1.96 s(x)` (`exercise_23_7_ci`).
* **23.8–23.9** empirical (not formalised). **23.10** the smooth threshold model (23.11): the
  slope in `log Q` tends to `β₂` below and `β₂ + β₄` above `γ` (`exercise_23_10_deriv`,
  `exercise_23_10_below`, `exercise_23_10_above`); printed "`β₇`" should be `γ`; parts (a)–(d)
  are empirical.
-/

namespace Hansen.NonlinearLeastSquares

open Filter Topology MeasureTheory ProbabilityTheory
open Econometrics.Asymptotics (mulVecE)

/-! ### Exercise 23.1 -/

/-- Hansen, Exercise 23.1(a), p. 787: the CEF `E[Y] = exp(θ)` is nonlinear in `θ`: it is not of
the form `a + bθ`. -/
theorem exercise_23_1_a : ¬ ∃ a b : ℝ, ∀ θ, Real.exp θ = a + b * θ := by
  rintro ⟨a, b, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [Real.exp_zero] at h0
  have he : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have : (Real.exp 1 - 1) ^ 2 = 0 := by nlinarith
  have h1' : Real.exp 1 - 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have : (0 : ℝ) < 1 := one_pos
  have := Real.add_one_lt_exp (x := 1) one_ne_zero
  linarith

/-- The sum of squares about `μ`: `Σ (yᵢ − μ)² = Σ (yᵢ − ȳ)² + n(ȳ − μ)²`. -/
theorem exercise_23_1_decomp {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (μ : ℝ) :
    ∑ i, (y i - μ) ^ 2 =
      ∑ i, (y i - (n : ℝ)⁻¹ * ∑ j, y j) ^ 2 + n * ((n : ℝ)⁻¹ * ∑ j, y j - μ) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set ybar := (n : ℝ)⁻¹ * ∑ j, y j with hy
  have hs : ∑ j, y j = n * ybar := by rw [hy]; field_simp
  have e : ∀ i, (y i - μ) ^ 2 = (y i - ybar) ^ 2 + 2 * (ybar - μ) * (y i - ybar) +
      (ybar - μ) ^ 2 := fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs]
  ring

/-- Hansen, Exercise 23.1(b), p. 787: with `μ = exp(θ)` the model `Y = μ + e` is linear; least
squares gives `μ̂ = Ȳ` (the unique minimiser of `Σ(Yᵢ − μ)²`), and `θ̂ = log Ȳ` when `Ȳ > 0`
(`exp θ̂ = μ̂`). -/
theorem exercise_23_1_b {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    (∀ μ, ∑ i, (y i - (n : ℝ)⁻¹ * ∑ j, y j) ^ 2 ≤ ∑ i, (y i - μ) ^ 2) ∧
      (∀ μ, ∑ i, (y i - μ) ^ 2 = ∑ i, (y i - (n : ℝ)⁻¹ * ∑ j, y j) ^ 2 →
        μ = (n : ℝ)⁻¹ * ∑ j, y j) ∧
      (0 < (n : ℝ)⁻¹ * ∑ j, y j →
        Real.exp (Real.log ((n : ℝ)⁻¹ * ∑ j, y j)) = (n : ℝ)⁻¹ * ∑ j, y j) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun μ => ?_, fun μ h => ?_, fun h => Real.exp_log h⟩
  · rw [exercise_23_1_decomp hn y μ]
    have := sq_nonneg ((n : ℝ)⁻¹ * ∑ j, y j - μ)
    nlinarith
  · rw [exercise_23_1_decomp hn y μ] at h
    have h0 : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j, y j - μ) ^ 2 = 0 := by linarith
    have := (mul_eq_zero.1 h0).resolve_left hn'.ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith

/-- Hansen, Exercise 23.1(c), p. 787: when `Ȳ > 0` the NLLS estimator exists, is unique and equals
the estimator of part (b): `θ̂ = log Ȳ` minimises `Σ(Yᵢ − exp θ)²`, and no other `θ` does. -/
theorem exercise_23_1_c {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (hpos : 0 < (n : ℝ)⁻¹ * ∑ j, y j) :
    (∀ θ, ∑ i, (y i - Real.exp (Real.log ((n : ℝ)⁻¹ * ∑ j, y j))) ^ 2 ≤
      ∑ i, (y i - Real.exp θ) ^ 2) ∧
      ∀ θ, ∑ i, (y i - Real.exp θ) ^ 2 =
        ∑ i, (y i - Real.exp (Real.log ((n : ℝ)⁻¹ * ∑ j, y j))) ^ 2 →
          θ = Real.log ((n : ℝ)⁻¹ * ∑ j, y j) := by
  obtain ⟨h1, h2, h3⟩ := exercise_23_1_b hn y
  rw [h3 hpos]
  refine ⟨fun θ => h1 _, fun θ h => ?_⟩
  have := h2 _ h
  rw [← this, Real.log_exp]

/-- Hansen, Exercise 23.1(c): when `Ȳ ≤ 0` the NLLS criterion `Σ(Yᵢ − exp θ)²` has no
minimiser (it decreases as `θ` decreases), while `log Ȳ` is undefined: the two estimators differ
on this event. -/
theorem exercise_23_1_c_none {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (hneg : (n : ℝ)⁻¹ * ∑ j, y j ≤ 0) (θ : ℝ) :
    ∑ i, (y i - Real.exp (θ - 1)) ^ 2 < ∑ i, (y i - Real.exp θ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [exercise_23_1_decomp hn y (Real.exp (θ - 1)), exercise_23_1_decomp hn y (Real.exp θ)]
  have h1 : Real.exp (θ - 1) < Real.exp θ := Real.exp_lt_exp.2 (by linarith)
  have h2 := Real.exp_pos (θ - 1)
  have : ((n : ℝ)⁻¹ * ∑ j, y j - Real.exp (θ - 1)) ^ 2 <
      ((n : ℝ)⁻¹ * ∑ j, y j - Real.exp θ) ^ 2 := by nlinarith
  nlinarith

/-! ### Exercise 23.2 -/

/-- Hansen, Exercise 23.2, p. 787 ("careful, this is tricky"): `Y^(λ) = β₀ + β₁X + e` with
`E[e | X] = 0` is not a regression model `E[Y | X] = m(X, θ)` with
`m = (1 + λ(β₀ + β₁X))^{1/λ}`. At `λ = 0` (`log Y = v + e`, `v = β₀ + β₁X`) with a Rademacher
error `e = ±1`, `E[Y | X] = (e^{v+1} + e^{v−1})/2 = cosh(1)e^v ≠ e^v` (Jensen). -/
theorem exercise_23_2_jensen (v : ℝ) :
    (Real.exp (v + 1) + Real.exp (v - 1)) / 2 = Real.cosh 1 * Real.exp v ∧
      Real.cosh 1 * Real.exp v ≠ Real.exp v := by
  refine ⟨?_, fun h => ?_⟩
  · rw [Real.cosh_eq, Real.exp_add, Real.exp_sub]
    field_simp
    rw [Real.exp_neg]
    field_simp
  · have h1 : 1 < Real.cosh 1 := Real.one_lt_cosh.2 one_ne_zero
    have h2 := Real.exp_pos v
    nlinarith

/-- `x^(λ) → 0` as `λ → −∞` for `x > 1`. -/
theorem boxCox_tendsto_atBot {x : ℝ} (hx : 1 < x) :
    Tendsto (fun lam => boxCox lam x) atBot (𝓝 0) := by
  have h1 : Tendsto (fun lam : ℝ => (x ^ lam - 1) * lam⁻¹) atBot (𝓝 ((0 - 1) * 0)) :=
    ((tendsto_rpow_atBot_of_base_gt_one x hx).sub_const 1).mul tendsto_inv_atBot_zero
  rw [zero_sub, mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with lam hl
  rw [boxCox_of_ne hl.ne, div_eq_mul_inv]

/-- Hansen, Exercise 23.2: least squares in `(λ, β₀, β₁)` is degenerate. If every `Yᵢ > 1`, then
with `β₀ = β₁ = 0`, `Σᵢ (Yᵢ^(λ))² → 0` as `λ → −∞`, so the infimum of the criterion over `λ`
is `0` whatever the data: the criterion is not comparable across `λ`. -/
theorem exercise_23_2_degenerate {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, 1 < y i) :
    Tendsto (fun lam => ∑ i, (boxCox lam (y i) - 0 - 0 * 0) ^ 2) atBot (𝓝 0) ∧
      ⨅ lam : ℝ, ∑ i, (boxCox lam (y i) - 0 - 0 * 0) ^ 2 = 0 := by
  have ht : Tendsto (fun lam => ∑ i, (boxCox lam (y i) - 0 - 0 * 0) ^ 2) atBot (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      ((boxCox_tendsto_atBot (hy i)).sub_const 0 |>.sub_const (0 * 0)).pow 2
    simpa using this
  refine ⟨ht, le_antisymm ?_ ?_⟩
  · have hb : BddBelow (Set.range fun lam => ∑ i, (boxCox lam (y i) - 0 - 0 * 0) ^ 2) :=
      ⟨0, by rintro _ ⟨lam, rfl⟩; exact Finset.sum_nonneg fun i _ => sq_nonneg _⟩
    exact ge_of_tendsto ht (Eventually.of_forall fun lam => ciInf_le hb lam)
  · exact le_ciInf fun lam => Finset.sum_nonneg fun i _ => sq_nonneg _

/-! ### Exercise 23.3 -/

/-- Hansen, Exercise 23.3(a), p. 788: `(β₁, β₂, β₃)` is not identified: `(cβ₁, cβ₂, cβ₃)`, `c ≠ 0`,
gives the same regression function `β₁/(β₂ + β₃X)`. -/
theorem exercise_23_3_a (β₁ β₂ β₃ : ℝ) {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    β₁ / (β₂ + β₃ * x) = (c * β₁) / (c * β₂ + c * β₃ * x) := by
  rw [mul_assoc, ← mul_add, mul_div_mul_left _ _ hc]

/-- Hansen, Exercise 23.3(b): for `β₂ ≠ 0` the regression function depends on `β` only through
`γ = (β₁/β₂, β₃/β₂)`: `β₁/(β₂ + β₃X) = γ₁/(1 + γ₂X)`. -/
theorem exercise_23_3_b_reparam {β₁ β₂ β₃ : ℝ} (h : β₂ ≠ 0) (x : ℝ) :
    β₁ / (β₂ + β₃ * x) = (β₁ / β₂) / (1 + β₃ / β₂ * x) := by
  have e : 1 + β₃ / β₂ * x = (β₂ + β₃ * x) / β₂ := by field_simp
  rw [e, div_div_div_cancel_right₀ h]

/-- Hansen, Exercise 23.3(b): `γ = (γ₁, γ₂)` is identified (for `γ₁ ≠ 0`) when `X` takes the
values `0` and `x₁ ≠ 0` (at which the regression function is defined): equal regression
functions `γ₁/(1 + γ₂X)` force equal `γ`. It is estimated by NLLS in `γ`. -/
theorem exercise_23_3_b {γ₁ γ₂ γ₁' γ₂' x₁ : ℝ} (hγ : γ₁ ≠ 0) (hx : x₁ ≠ 0)
    (hd : 1 + γ₂ * x₁ ≠ 0) (hd' : 1 + γ₂' * x₁ ≠ 0)
    (h0 : γ₁ / (1 + γ₂ * 0) = γ₁' / (1 + γ₂' * 0))
    (h1 : γ₁ / (1 + γ₂ * x₁) = γ₁' / (1 + γ₂' * x₁)) : γ₁ = γ₁' ∧ γ₂ = γ₂' := by
  simp only [mul_zero, add_zero, div_one] at h0
  subst h0
  rw [div_eq_div_iff hd hd'] at h1
  have : γ₁ * (x₁ * (γ₂' - γ₂)) = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_left hγ
  have := (mul_eq_zero.1 this).resolve_left hx
  exact ⟨rfl, by linarith⟩

/-! ### Exercise 23.4 -/

/-- Hansen, Exercise 23.4(a), p. 788: `(β₁, β₂)` is identified when `β₁ ≠ 0` and `X` takes two
distinct values `a ≠ b`: `β₁e^{β₂X} = β₁'e^{β₂'X}` at `a` and `b` forces `β = β'`. -/
theorem exercise_23_4_a {β₁ β₂ β₁' β₂' a b : ℝ} (hβ : β₁ ≠ 0) (hab : a ≠ b)
    (ha : β₁ * Real.exp (β₂ * a) = β₁' * Real.exp (β₂' * a))
    (hb : β₁ * Real.exp (β₂ * b) = β₁' * Real.exp (β₂' * b)) : β₁ = β₁' ∧ β₂ = β₂' := by
  have hβ' : β₁' ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ha
    exact hβ ((mul_eq_zero.1 ha).resolve_right (Real.exp_pos _).ne')
  -- dividing the two equations
  have h1 : Real.exp (β₂ * a) * Real.exp (β₂' * b) = Real.exp (β₂' * a) * Real.exp (β₂ * b) := by
    have := congrArg₂ (· * ·) ha hb.symm
    have e : β₁ * Real.exp (β₂ * a) * (β₁' * Real.exp (β₂' * b)) =
        β₁' * Real.exp (β₂' * a) * (β₁ * Real.exp (β₂ * b)) := this
    have hp : β₁ * β₁' ≠ 0 := mul_ne_zero hβ hβ'
    have e' : (β₁ * β₁') * (Real.exp (β₂ * a) * Real.exp (β₂' * b)) =
        (β₁ * β₁') * (Real.exp (β₂' * a) * Real.exp (β₂ * b)) := by
      calc (β₁ * β₁') * (Real.exp (β₂ * a) * Real.exp (β₂' * b))
          = β₁ * Real.exp (β₂ * a) * (β₁' * Real.exp (β₂' * b)) := by ring
        _ = β₁' * Real.exp (β₂' * a) * (β₁ * Real.exp (β₂ * b)) := e
        _ = (β₁ * β₁') * (Real.exp (β₂' * a) * Real.exp (β₂ * b)) := by ring
    exact mul_left_cancel₀ hp e'
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_exp] at h1
  have h2 : (β₂ - β₂') * (a - b) = 0 := by linarith
  have hb2 : β₂ = β₂' := by
    have := (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hab)
    linarith
  subst hb2
  exact ⟨mul_right_cancel₀ (Real.exp_pos _).ne' ha, rfl⟩

/-- Hansen, Exercise 23.4(a): with `β₁ = 0`, `β₂` is not identified (every `β₂` gives the zero
regression function). -/
theorem exercise_23_4_a_zero (β₂ β₂' x : ℝ) :
    0 * Real.exp (β₂ * x) = 0 * Real.exp (β₂' * x) := by
  rw [zero_mul, zero_mul]

/-- Hansen, Exercise 23.4(b), p. 788: the linearised regressor of `m = β₁ exp(β₂X)` is
`m_θ = (e^{β₂X}, β₁Xe^{β₂X})`; the covariance matrix of `(β̂₁, β̂₂)` is then `V = Q⁻¹ΩQ⁻¹`
(Theorem 23.2, `theorem_23_2`) with `Q = E[m_θm_θ']`, `Ω = E[m_θm_θ'e²]`, estimated by (23.6). -/
theorem exercise_23_4_b (β₁ β₂ x : ℝ) :
    HasDerivAt (fun b => b * Real.exp (β₂ * x)) (Real.exp (β₂ * x)) β₁ ∧
      HasDerivAt (fun b => β₁ * Real.exp (b * x)) (β₁ * x * Real.exp (β₂ * x)) β₂ := by
  refine ⟨by simpa using (hasDerivAt_id β₁).mul_const (Real.exp (β₂ * x)), ?_⟩
  have h := (((hasDerivAt_id β₂).mul_const x).exp).const_mul β₁
  refine h.congr_deriv ?_
  simp only [id, one_mul]
  ring

/-! ### Exercise 23.5 -/

/-- Hansen, Exercise 23.5, p. 788: for `e | X ∼ N(0, σ²)` the log density of `Y` given `X` is
`−½ log(2πσ²) − (Y − m(X, θ))²/(2σ²)`. -/
theorem exercise_23_5_logpdf {σ2 : ℝ} (hσ : 0 < σ2) (μ y : ℝ) :
    Real.log (gaussianPDFReal μ (Real.toNNReal σ2) y) =
      -(1 / 2) * Real.log (2 * Real.pi * σ2) - (y - μ) ^ 2 / (2 * σ2) := by
  have hv : ((Real.toNNReal σ2 : NNReal) : ℝ) = σ2 := Real.coe_toNNReal _ hσ.le
  have h2 : 0 < 2 * Real.pi * σ2 := by positivity
  rw [gaussianPDFReal, hv, Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 h2).ne')
    (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt h2.le, Real.log_exp]
  ring

/-- The concentration step of Exercise 23.5: for `a > 0`, `s ↦ −log s − a/s` is maximised over
`s > 0` uniquely at `s = a`: `log s + a/s ≥ log a + 1`, with equality iff `s = a`. -/
theorem exercise_23_5_profile {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    Real.log a + 1 ≤ Real.log s + a / s ∧ (Real.log s + a / s = Real.log a + 1 → s = a) := by
  have hx : 0 < a / s := div_pos ha hs
  have h1 := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div ha.ne' hs.ne'] at h1
  refine ⟨by linarith, fun h => ?_⟩
  by_contra hne
  have hx1 : a / s ≠ 1 := by
    intro h1
    rw [div_eq_one_iff_eq hs.ne'] at h1
    exact hne h1.symm
  have h2 := Real.log_lt_sub_one_of_pos hx hx1
  rw [Real.log_div ha.ne' hs.ne'] at h2
  linarith

/-- The normal log likelihood of `n` observations as a function of `(θ, σ²)`:
`ℓₙ(θ, σ²) = −(n/2) log(2πσ²) − nSₙ(θ)/(2σ²)`, `Sₙ(θ) = (1/n) Σ (Yᵢ − m(Xᵢ, θ))²`
(the sum of `exercise_23_5_logpdf`). -/
noncomputable def nllsLogLik {T : Type*} (n : ℝ) (Sn : T → ℝ) (θ : T) (σ2 : ℝ) : ℝ :=
  -(n / 2) * Real.log (2 * Real.pi * σ2) - n * Sn θ / (2 * σ2)

/-- Hansen, Exercise 23.5, p. 788: with normal errors, `(θ̂, σ̂²)` maximises the likelihood over
`Θ × (0, ∞)` iff `θ̂` is the NLLS estimator (minimises `Sₙ` on `Θ`) and `σ̂² = Sₙ(θ̂)` (for
`n > 0` and `Sₙ > 0` on `Θ`). -/
theorem exercise_23_5 {T : Type*} {n : ℝ} (hn : 0 < n) {Sn : T → ℝ} {Θ : Set T}
    (hS : ∀ θ ∈ Θ, 0 < Sn θ) {θh : T} (hθh : θh ∈ Θ) {s : ℝ} (hs : 0 < s) :
    (∀ θ ∈ Θ, ∀ σ2, 0 < σ2 → nllsLogLik n Sn θ σ2 ≤ nllsLogLik n Sn θh s) ↔
      (∀ θ ∈ Θ, Sn θh ≤ Sn θ) ∧ s = Sn θh := by
  have hπ : 0 < 2 * Real.pi := by positivity
  -- `ℓ(θ, σ²) = −(n/2)(log(2π) + log σ² + Sₙ(θ)/σ²)`
  have e : ∀ θ σ2, 0 < σ2 → nllsLogLik n Sn θ σ2 =
      -(n / 2) * (Real.log (2 * Real.pi) + (Real.log σ2 + Sn θ / σ2)) := by
    intro θ σ2 hσ
    unfold nllsLogLik
    rw [Real.log_mul hπ.ne' hσ.ne']
    field_simp
    ring
  have hn2 : 0 < n / 2 := half_pos hn
  constructor
  · intro h
    have hle : ∀ θ ∈ Θ, ∀ σ2, 0 < σ2 →
        Real.log s + Sn θh / s ≤ Real.log σ2 + Sn θ / σ2 := by
      intro θ hθ σ2 hσ
      have := h θ hθ σ2 hσ
      rw [e θ σ2 hσ, e θh s hs] at this
      nlinarith
    have hpθh := hS θh hθh
    have hs_eq : s = Sn θh := by
      have h1 := hle θh hθh (Sn θh) hpθh
      have h2 := (exercise_23_5_profile hpθh hs).1
      rw [div_self hpθh.ne'] at h1
      exact (exercise_23_5_profile hpθh hs).2 (by linarith)
    refine ⟨fun θ hθ => ?_, hs_eq⟩
    have h1 := hle θ hθ (Sn θ) (hS θ hθ)
    rw [hs_eq, div_self hpθh.ne', div_self (hS θ hθ).ne'] at h1
    have := Real.log_le_log_iff hpθh (hS θ hθ) |>.1 (by linarith)
    exact this
  · rintro ⟨hmin, rfl⟩ θ hθ σ2 hσ
    rw [e θ σ2 hσ, e θh (Sn θh) hs]
    have h1 := (exercise_23_5_profile (hS θ hθ) hσ).1
    have h2 : Real.log (Sn θh) ≤ Real.log (Sn θ) := Real.log_le_log hs (hmin θ hθ)
    rw [div_self hs.ne']
    nlinarith

/-! ### Exercise 23.6 -/

/-- Hansen, Exercise 23.6(a), p. 788: with `ℓ < k` moments the `ℓ × k` Jacobian
`G = E[Z X' exp(X'θ)]` cannot have full column rank `k` (`Gv = 0` for some `v ≠ 0`), so `θ` is
not (locally) identified: `ℓ ≥ k` is necessary. -/
theorem exercise_23_6_a {ℓ k : ℕ} (hlk : ℓ < k) (G : Matrix (Fin ℓ) (Fin k) ℝ) :
    ¬ Function.Injective G.mulVec := by
  intro h
  have := LinearMap.finrank_le_finrank_of_injective (f := Matrix.mulVecLin G) h
  simp only [Module.finrank_fin_fun] at this
  omega

/-! ### Exercise 23.7 -/

/-- Hansen, Exercise 23.7, p. 788: by the delta method (F4 `theorem_6_8_gaussian`), if
`√n(θ̂ − θ₀) →d N(0, V)` (Theorem 23.2) and `g = m(x, ·)` (as a map into `ℝ¹`) is differentiable at
`θ₀` with Jacobian `m_θ(x, θ₀)'` (`Gt`), then `√n(m(x, θ̂) − m(x, θ₀)) →d N(0, m_θ'Vm_θ)`. With
`V̂` consistent, the asymptotic 95% interval is `m(x, θ̂) ± 1.96 √(m̂_θ'V̂m̂_θ/n)`
(`exercise_23_7_ci`). -/
theorem exercise_23_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {θh : ℕ → Ω → (Fin p → ℝ)} {θ₀ : Fin p → ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosSemidef)
    (h : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)))
      atTop id (fun _ => P) (multivariateGaussian 0 V))
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 1)}
    {G : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    (hg : HasFDerivAt g G (WithLp.toLp 2 θ₀)) {Gt : Matrix (Fin 1) (Fin p) ℝ}
    (hG : ∀ x, G x = mulVecE Gt x)
    (hm : ∀ n, AEMeasurable (fun ω => g (WithLp.toLp 2 (θh n ω))) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n • (g (WithLp.toLp 2 (θh n ω)) - g (WithLp.toLp 2 θ₀)))
      atTop id (fun _ => P) (multivariateGaussian 0 (Gt * V * Gt.transpose)) :=
  Econometrics.Asymptotics.theorem_6_8_gaussian hV h hg hG hm

/-- Hansen, Exercise 23.7: the interval `m(x, θ̂) ± 1.96 s` contains `m(x)` iff
`|m(x, θ̂) − m(x)| ≤ 1.96 s`. -/
theorem exercise_23_7_ci (mhat mx s : ℝ) :
    mx ∈ Set.Icc (mhat - 1.96 * s) (mhat + 1.96 * s) ↔ |mhat - mx| ≤ 1.96 * s := by
  rw [Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### Exercise 23.10: the smooth threshold model (23.11) -/

/-- Hansen, (23.11), p. 788: the logistic transition `G(q) = 1/(1 + exp(−(q − γ)))`. -/
noncomputable def stLogistic (γ q : ℝ) : ℝ := 1 / (1 + Real.exp (-(q - γ)))

/-- `G' = G(1 − G)`. -/
theorem stLogistic_hasDerivAt (γ q : ℝ) :
    HasDerivAt (stLogistic γ) (stLogistic γ q * (1 - stLogistic γ q)) q := by
  have hd : 0 < 1 + Real.exp (-(q - γ)) := by positivity
  have h1 : HasDerivAt (fun q => 1 + Real.exp (-(q - γ))) (Real.exp (-(q - γ)) * (-1)) q := by
    have := (((hasDerivAt_id q).sub_const γ).neg).exp.const_add 1
    simpa using this
  have h2 := (hasDerivAt_const q (1 : ℝ)).div h1 hd.ne'
  refine h2.congr_deriv ?_
  unfold stLogistic
  field_simp
  ring

/-- Hansen, Exercise 23.10, (23.11): the slope of `β₂ log Q + β₄ log Q · G(log Q)` in `q = log Q`
is `β₂ + β₄(G(q) + q G(q)(1 − G(q)))`. -/
theorem exercise_23_10_deriv (β₂ β₄ γ q : ℝ) :
    HasDerivAt (fun q => β₂ * q + β₄ * (q * stLogistic γ q))
      (β₂ + β₄ * (stLogistic γ q + q * (stLogistic γ q * (1 - stLogistic γ q)))) q := by
  have h := ((hasDerivAt_id q).const_mul β₂).add
    (((hasDerivAt_id q).mul (stLogistic_hasDerivAt γ q)).const_mul β₄)
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- `0 < G < 1` and `G(1 − G) ≤ e^{−|q − γ|}`. -/
theorem stLogistic_bounds (γ q : ℝ) :
    0 < stLogistic γ q ∧ stLogistic γ q < 1 ∧
      stLogistic γ q * (1 - stLogistic γ q) ≤ Real.exp (-|q - γ|) := by
  set u := q - γ
  have he := Real.exp_pos (-u)
  have hG : stLogistic γ q = 1 / (1 + Real.exp (-u)) := rfl
  have h1G : 1 - stLogistic γ q = Real.exp (-u) / (1 + Real.exp (-u)) := by
    rw [hG]
    field_simp
    ring
  refine ⟨by rw [hG]; positivity, ?_, ?_⟩
  · rw [hG, div_lt_one (by positivity)]
    linarith
  · rw [h1G, hG]
    have hprod : 1 / (1 + Real.exp (-u)) * (Real.exp (-u) / (1 + Real.exp (-u))) =
        Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 := by
      field_simp
    rw [hprod, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ (1 + Real.exp (-u)) ^ 2 := by nlinarith
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
      exact le_mul_of_one_le_right he.le h1
    · rw [abs_of_nonpos hu, neg_neg]
      have hm : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp (-u) = Real.exp u * Real.exp (-u) ^ 2 := by
            rw [sq, ← mul_assoc, hm, one_mul]
        _ ≤ Real.exp u * (1 + Real.exp (-u)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le (by linarith) 2)
              (Real.exp_pos u).le

/-- `|q| e^{−|q − γ|} → 0` as `q → ±∞`. -/
theorem stLogistic_decay (γ : ℝ) :
    Tendsto (fun q : ℝ => q * Real.exp (-|q - γ|)) atTop (𝓝 0) ∧
      Tendsto (fun q : ℝ => q * Real.exp (-|q - γ|)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun q : ℝ => q * Real.exp (-q)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hpos : Tendsto (fun q : ℝ => Real.exp γ * (q * Real.exp (-q))) atTop
      (𝓝 (Real.exp γ * 0)) := h1.const_mul (Real.exp γ)
  rw [mul_zero] at hpos
  constructor
  · refine hpos.congr' ?_
    filter_upwards [eventually_ge_atTop γ] with q hq
    rw [abs_of_nonneg (by linarith), neg_sub, sub_eq_add_neg, Real.exp_add]
    ring
  · have hneg : Tendsto (fun q : ℝ => -(Real.exp (-γ) * (-q * Real.exp (-(-q))))) atBot
        (𝓝 (-(Real.exp (-γ) * 0))) := by
      have h2 : Tendsto (fun q : ℝ => -q * Real.exp (-(-q))) atBot (𝓝 0) := by
        have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_neg_atBot_atTop
        simpa [Function.comp_def] using this
      exact (h2.const_mul (Real.exp (-γ))).neg
    rw [mul_zero, neg_zero] at hneg
    refine hneg.congr' ?_
    filter_upwards [eventually_le_atBot γ] with q hq
    rw [abs_of_nonpos (by linarith), neg_neg, neg_neg, sub_eq_add_neg, Real.exp_add]
    ring

/-- Hansen, Exercise 23.10, p. 788: "for values of `log Q` much below `γ`, the variable `log Q`
has a regression slope of `β₂`": the slope tends to `β₂` as `log Q → −∞`. -/
theorem exercise_23_10_below (β₂ β₄ γ : ℝ) :
    Tendsto (fun q => β₂ + β₄ * (stLogistic γ q + q * (stLogistic γ q * (1 - stLogistic γ q))))
      atBot (𝓝 (β₂ + β₄ * (0 + 0))) := by
  have hG : Tendsto (stLogistic γ) atBot (𝓝 0) := by
    have h : Tendsto (fun q => 1 + Real.exp (-(q - γ))) atBot atTop := by
      refine tendsto_atTop_add_const_left _ 1 ?_
      refine Real.tendsto_exp_atTop.comp ?_
      exact tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right _ (-γ) tendsto_id)
    have e : stLogistic γ = fun q => (1 + Real.exp (-(q - γ)))⁻¹ := funext fun q => one_div _
    rw [e]
    exact h.inv_tendsto_atTop
  have hq : Tendsto (fun q => q * (stLogistic γ q * (1 - stLogistic γ q))) atBot (𝓝 0) := by
    have hn : Tendsto (fun q : ℝ => |q| * Real.exp (-|q - γ|)) atBot (𝓝 0) := by
      have := (stLogistic_decay γ).2.abs
      simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using this
    refine squeeze_zero_norm' (Eventually.of_forall fun q => ?_) hn
    obtain ⟨h0, h1, h2⟩ := stLogistic_bounds γ q
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg h0.le (by linarith))]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  exact tendsto_const_nhds.add ((hG.add hq).const_mul β₄)

/-- Hansen, Exercise 23.10, p. 788, "for values much above `β₇` [read: `γ`], the regression slope
is `β₂ + β₄`": the slope tends to `β₂ + β₄` as `log Q → ∞`. -/
theorem exercise_23_10_above (β₂ β₄ γ : ℝ) :
    Tendsto (fun q => β₂ + β₄ * (stLogistic γ q + q * (stLogistic γ q * (1 - stLogistic γ q))))
      atTop (𝓝 (β₂ + β₄ * (1 + 0))) := by
  have hG : Tendsto (stLogistic γ) atTop (𝓝 1) := by
    have h : Tendsto (fun q => Real.exp (-(q - γ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ (-γ) tendsto_id))
    have := (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := (1 : ℝ))).add h)
      (by norm_num)
    rw [add_zero, div_one] at this
    exact this
  have hq : Tendsto (fun q => q * (stLogistic γ q * (1 - stLogistic γ q))) atTop (𝓝 0) := by
    have hn : Tendsto (fun q : ℝ => |q| * Real.exp (-|q - γ|)) atTop (𝓝 0) := by
      have := (stLogistic_decay γ).1.abs
      simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using this
    refine squeeze_zero_norm' (Eventually.of_forall fun q => ?_) hn
    obtain ⟨h0, h1, h2⟩ := stLogistic_bounds γ q
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg h0.le (by linarith))]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  exact tendsto_const_nhds.add ((hG.add hq).const_mul β₄)

end Hansen.NonlinearLeastSquares

set_option linter.style.longLine false
#print axioms Hansen.NonlinearLeastSquares.boxCox
#print axioms Hansen.NonlinearLeastSquares.boxCox_zero
#print axioms Hansen.NonlinearLeastSquares.boxCox_of_ne
#print axioms Hansen.NonlinearLeastSquares.boxCox_one
#print axioms Hansen.NonlinearLeastSquares.boxCox_eq_exp
#print axioms Hansen.NonlinearLeastSquares.boxCox_continuousAt_zero
#print axioms Hansen.NonlinearLeastSquares.boxCox_hasDerivAt
#print axioms Hansen.NonlinearLeastSquares.boxCox_deriv_alt
#print axioms Hansen.NonlinearLeastSquares.boxCox_exp_bound
#print axioms Hansen.NonlinearLeastSquares.boxCox_hasDerivAt_zero
#print axioms Hansen.NonlinearLeastSquares.ces
#print axioms Hansen.NonlinearLeastSquares.ces_inner_pos
#print axioms Hansen.NonlinearLeastSquares.eq_23_3
#print axioms Hansen.NonlinearLeastSquares.eq_23_3_cobbDouglas
#print axioms Hansen.NonlinearLeastSquares.ces_linear
#print axioms Hansen.NonlinearLeastSquares.ces_tendsto_cobbDouglas
#print axioms Hansen.NonlinearLeastSquares.ces_tendsto_leontief
#print axioms Hansen.NonlinearLeastSquares.ces_sigma_gt_one
#print axioms Hansen.NonlinearLeastSquares.ces_sigma_lt_one
#print axioms Hansen.NonlinearLeastSquares.kinkFn
#print axioms Hansen.NonlinearLeastSquares.kink_linear
#print axioms Hansen.NonlinearLeastSquares.kink_continuous
#print axioms Hansen.NonlinearLeastSquares.kink_slope_left
#print axioms Hansen.NonlinearLeastSquares.kink_slope_right
#print axioms Hansen.NonlinearLeastSquares.concentration
#print axioms Hansen.NonlinearLeastSquares.concentration_converse
#print axioms Hansen.NonlinearLeastSquares.nllsRho
#print axioms Hansen.NonlinearLeastSquares.nlls_Sn
#print axioms Hansen.NonlinearLeastSquares.nlls_ols
#print axioms Hansen.NonlinearLeastSquares.eq_23_5_decomp
#print axioms Hansen.NonlinearLeastSquares.eq_23_5
#print axioms Hansen.NonlinearLeastSquares.eq_23_5_identified
#print axioms Hansen.NonlinearLeastSquares.theorem_23_1_cr
#print axioms Hansen.NonlinearLeastSquares.theorem_23_1
#print axioms Hansen.NonlinearLeastSquares.nlls_inst_estimator
#print axioms Hansen.NonlinearLeastSquares.nlls_inst_identified
#print axioms Hansen.NonlinearLeastSquares.nlls_inst_bound
#print axioms Hansen.NonlinearLeastSquares.theorem_23_1_instance
#print axioms Hansen.NonlinearLeastSquares.nllsQ
#print axioms Hansen.NonlinearLeastSquares.nllsOmega
#print axioms Hansen.NonlinearLeastSquares.nllsDrho
#print axioms Hansen.NonlinearLeastSquares.nllsD2rho
#print axioms Hansen.NonlinearLeastSquares.nlls_score_apply
#print axioms Hansen.NonlinearLeastSquares.nlls_jac
#print axioms Hansen.NonlinearLeastSquares.nlls_hasFDerivAt_rho
#print axioms Hansen.NonlinearLeastSquares.nlls_hasFDerivAt_score
#print axioms Hansen.NonlinearLeastSquares.nlls_holder
#print axioms Hansen.NonlinearLeastSquares.nlls_clm_aesm
#print axioms Hansen.NonlinearLeastSquares.nlls_coord_le
#print axioms Hansen.NonlinearLeastSquares.theorem_23_2
#print axioms Hansen.NonlinearLeastSquares.theorem_23_2_homoskedastic
#print axioms Hansen.NonlinearLeastSquares.theorem_23_2_omega_homo
#print axioms Hansen.NonlinearLeastSquares.theorem_23_2_psi
#print axioms Hansen.NonlinearLeastSquares.theorem_23_2_cs
#print axioms Hansen.NonlinearLeastSquares.theorem_23_2_S
#print axioms Hansen.NonlinearLeastSquares.eq_23_10_pointwise
#print axioms Hansen.NonlinearLeastSquares.eq_23_10
#print axioms Hansen.NonlinearLeastSquares.eq_23_10_printed_false
#print axioms Hansen.NonlinearLeastSquares.nllsInstDm
#print axioms Hansen.NonlinearLeastSquares.theorem_23_2_instance
#print axioms Hansen.NonlinearLeastSquares.boxCoxReg
#print axioms Hansen.NonlinearLeastSquares.boxCox_mtheta_b0
#print axioms Hansen.NonlinearLeastSquares.boxCox_mtheta_b1
#print axioms Hansen.NonlinearLeastSquares.boxCox_mtheta_lam
#print axioms Hansen.NonlinearLeastSquares.boxCox_mtheta_lam_zero
#print axioms Hansen.NonlinearLeastSquares.boxCox_mtheta_printed_false
#print axioms Hansen.NonlinearLeastSquares.nllsQhat
#print axioms Hansen.NonlinearLeastSquares.nllsOmegaHat
#print axioms Hansen.NonlinearLeastSquares.nllsOmegaHat_eq
#print axioms Hansen.NonlinearLeastSquares.nllsVhat
#print axioms Hansen.NonlinearLeastSquares.nllsVhat0
#print axioms Hansen.NonlinearLeastSquares.nllsQhat_posSemidef
#print axioms Hansen.NonlinearLeastSquares.nllsOmegaHat_posSemidef
#print axioms Hansen.NonlinearLeastSquares.nllsVhat_posSemidef
#print axioms Hansen.NonlinearLeastSquares.nllsVhat0_posSemidef
#print axioms Hansen.NonlinearLeastSquares.withinTr
#print axioms Hansen.NonlinearLeastSquares.eq_23_7
#print axioms Hansen.NonlinearLeastSquares.eq_23_7_not_within_regressor
#print axioms Hansen.NonlinearLeastSquares.eq_23_8
#print axioms Hansen.NonlinearLeastSquares.thresholdFn
#print axioms Hansen.NonlinearLeastSquares.threshold_full
#print axioms Hansen.NonlinearLeastSquares.simpleThr
#print axioms Hansen.NonlinearLeastSquares.threshold_continuousAt_iff
#print axioms Hansen.NonlinearLeastSquares.threshold_printed_false
#print axioms Hansen.NonlinearLeastSquares.kink_eq_threshold
#print axioms Hansen.NonlinearLeastSquares.xiCdf
#print axioms Hansen.NonlinearLeastSquares.xiCdf_zero
#print axioms Hansen.NonlinearLeastSquares.xiCdf_mono
#print axioms Hansen.NonlinearLeastSquares.xiCdf_lt_one
#print axioms Hansen.NonlinearLeastSquares.xiCdf_tendsto_one
#print axioms Hansen.NonlinearLeastSquares.xiQuantile
#print axioms Hansen.NonlinearLeastSquares.xi_sqrt_bounds
#print axioms Hansen.NonlinearLeastSquares.xiQuantile_spec
#print axioms Hansen.NonlinearLeastSquares.xiQuantile_pos
#print axioms Hansen.NonlinearLeastSquares.xiQuantile_unique
#print axioms Hansen.NonlinearLeastSquares.xi_exp_upper
#print axioms Hansen.NonlinearLeastSquares.xi_c95
#print axioms Hansen.NonlinearLeastSquares.xi_c99
#print axioms Hansen.NonlinearLeastSquares.ci_threshold_eq
#print axioms Hansen.NonlinearLeastSquares.fStat
#print axioms Hansen.NonlinearLeastSquares.fStat_affine
#print axioms Hansen.NonlinearLeastSquares.fStat_max
#print axioms Hansen.NonlinearLeastSquares.fStat_iSup
#print axioms Hansen.NonlinearLeastSquares.ssrMin
#print axioms Hansen.NonlinearLeastSquares.ssrMin₂
#print axioms Hansen.NonlinearLeastSquares.ssrMin_shift
#print axioms Hansen.NonlinearLeastSquares.ssrMin₂_shift
#print axioms Hansen.NonlinearLeastSquares.fStat_shift_invariant
#print axioms Hansen.NonlinearLeastSquares.exercise_23_1_a
#print axioms Hansen.NonlinearLeastSquares.exercise_23_1_decomp
#print axioms Hansen.NonlinearLeastSquares.exercise_23_1_b
#print axioms Hansen.NonlinearLeastSquares.exercise_23_1_c
#print axioms Hansen.NonlinearLeastSquares.exercise_23_1_c_none
#print axioms Hansen.NonlinearLeastSquares.exercise_23_2_jensen
#print axioms Hansen.NonlinearLeastSquares.boxCox_tendsto_atBot
#print axioms Hansen.NonlinearLeastSquares.exercise_23_2_degenerate
#print axioms Hansen.NonlinearLeastSquares.exercise_23_3_a
#print axioms Hansen.NonlinearLeastSquares.exercise_23_3_b_reparam
#print axioms Hansen.NonlinearLeastSquares.exercise_23_3_b
#print axioms Hansen.NonlinearLeastSquares.exercise_23_4_a
#print axioms Hansen.NonlinearLeastSquares.exercise_23_4_a_zero
#print axioms Hansen.NonlinearLeastSquares.exercise_23_4_b
#print axioms Hansen.NonlinearLeastSquares.exercise_23_5_logpdf
#print axioms Hansen.NonlinearLeastSquares.exercise_23_5_profile
#print axioms Hansen.NonlinearLeastSquares.nllsLogLik
#print axioms Hansen.NonlinearLeastSquares.exercise_23_5
#print axioms Hansen.NonlinearLeastSquares.exercise_23_6_a
#print axioms Hansen.NonlinearLeastSquares.exercise_23_7
#print axioms Hansen.NonlinearLeastSquares.exercise_23_7_ci
#print axioms Hansen.NonlinearLeastSquares.stLogistic
#print axioms Hansen.NonlinearLeastSquares.stLogistic_hasDerivAt
#print axioms Hansen.NonlinearLeastSquares.exercise_23_10_deriv
#print axioms Hansen.NonlinearLeastSquares.stLogistic_bounds
#print axioms Hansen.NonlinearLeastSquares.stLogistic_decay
#print axioms Hansen.NonlinearLeastSquares.exercise_23_10_below
#print axioms Hansen.NonlinearLeastSquares.exercise_23_10_above
