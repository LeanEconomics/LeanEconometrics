/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Exponential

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
