/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANDifferenceInDifferences.Basics

/-!
# Multiple units: the exclusion tests of §18.4 (Hansen, Exercise 18.4)

Hansen, *Econometrics* (2022), §18.4, pp. 658–659, and Exercise 18.4, p. 667. Units `i` (e.g.
restaurants) belong to regions `reg(i)`; a region is treated or a control region; there are two
periods. The regression `Yᵢₜ = θDᵢₜ + uᵢ + vₜ + εᵢₜ` (unit dummies, the time dummy `Timeₜ` and
`D = Treated·Time`) is augmented with region-by-time interactions `Hᵣ = 1{reg(i) = r}·Timeₜ`.

* Homogeneous treatment effects: with all `N₂` treated-region interactions the regressors are
  linearly dependent, `D = Σ_{r treated} Hᵣ` (`mlt_treated_dependent`); dropping one treated
  region `r₀` leaves them linearly independent (`mlt_treated_independent`), so the test has
  `N₂ − 1` restrictions (`mlt_card_erase`).
* Equal control effects: with all `N₁` control-region interactions,
  `Time − D = Σ_{r control} Hᵣ` (`mlt_control_dependent`); dropping one control region gives
  linear independence (`mlt_control_independent`): `N₁ − 1` restrictions.

Linear (in)dependence is stated with coefficient functions supported on the admissible
interactions; the regressors are functions on the balanced panel `U × {before, after}`.
-/

namespace Hansen.DifferenceInDifferences

variable {U R : Type*} [Fintype U] [DecidableEq U] [Fintype R] [DecidableEq R]

/-- The linear combination `Σᵢ cᵤ(i)dᵢ + c_T·Time + c_D·D + Σᵣ c_H(r)Hᵣ` of the unit dummies, the
time dummy, the treatment `D = Treated·Time` and the region-by-time interactions. -/
noncomputable def mltComb (reg : U → R) (tr : R → Bool) (cU : U → ℝ) (cT cD : ℝ) (cH : R → ℝ)
    (o : U × Bool) : ℝ :=
  ∑ i, cU i * (if o.1 = i then 1 else 0) + cT * bscDummy o.2 +
    cD * (bscDummy (tr (reg o.1)) * bscDummy o.2) +
    ∑ r, cH r * ((if reg o.1 = r then 1 else 0) * bscDummy o.2)

/-- The combination at unit `i` in period `t`:
`cᵤ(i) + (c_T + c_D·Treated(i) + c_H(reg(i)))·Time(t)`. -/
theorem mlt_comb_eval (reg : U → R) (tr : R → Bool) (cU : U → ℝ) (cT cD : ℝ) (cH : R → ℝ)
    (i : U) (t : Bool) :
    mltComb reg tr cU cT cD cH (i, t) =
      cU i + (cT + cD * bscDummy (tr (reg i)) + cH (reg i)) * bscDummy t := by
  simp only [mltComb]
  have h1 : ∑ j, cU j * (if i = j then (1 : ℝ) else 0) = cU i := by simp
  have h2 : ∑ r, cH r * ((if reg i = r then (1 : ℝ) else 0) * bscDummy t) =
      cH (reg i) * bscDummy t := by simp
  rw [h1, h2]
  ring

/-- Hansen, §18.4, p. 659, and Exercise 18.4: including the interactions of **all** `N₂` treated
regions with time makes the regressors linearly dependent (the dummy-variable trap):
`D = Σ_{r treated} Hᵣ`, i.e. the nonzero combination `D − Σ_{r treated} Hᵣ` vanishes. -/
theorem mlt_treated_dependent (reg : U → R) (tr : R → Bool) :
    ∀ o, mltComb reg tr 0 0 1 (fun r => if tr r then -1 else 0) o = 0 := by
  rintro ⟨i, t⟩
  rw [mlt_comb_eval]
  simp only [Pi.zero_apply, bscDummy]
  split_ifs <;> simp_all

/-- Hansen, §18.4, p. 659, and Exercise 18.4: with the interaction of one treated region `r₀`
dropped, the regressors (unit dummies, time, `D`, and the interactions of the other treated
regions) are linearly independent, provided there is a control unit and every treated region has
a unit. -/
theorem mlt_treated_independent (reg : U → R) (tr : R → Bool) (r₀ : R) (hr₀ : tr r₀ = true)
    (hctrl : ∃ i, tr (reg i) = false) (hreg : ∀ r, tr r = true → ∃ i, reg i = r)
    {cU : U → ℝ} {cT cD : ℝ} {cH : R → ℝ} (hH₀ : cH r₀ = 0)
    (hHc : ∀ r, tr r = false → cH r = 0) (h : ∀ o, mltComb reg tr cU cT cD cH o = 0) :
    cU = 0 ∧ cT = 0 ∧ cD = 0 ∧ cH = 0 := by
  have hU : ∀ i, cU i = 0 := fun i => by
    have := h (i, false)
    rwa [mlt_comb_eval, bsc_dummy_false, mul_zero, add_zero] at this
  have h1 : ∀ i, cT + cD * bscDummy (tr (reg i)) + cH (reg i) = 0 := fun i => by
    have := h (i, true)
    rwa [mlt_comb_eval, hU, bsc_dummy_true, mul_one, zero_add] at this
  obtain ⟨c, hc⟩ := hctrl
  have hT : cT = 0 := by
    have := h1 c
    rwa [hc, hHc _ hc, bsc_dummy_false, mul_zero, add_zero, add_zero] at this
  obtain ⟨i₀, hi₀⟩ := hreg r₀ hr₀
  have hD : cD = 0 := by
    have := h1 i₀
    rwa [hi₀, hr₀, hT, hH₀, bsc_dummy_true, mul_one, zero_add, add_zero] at this
  refine ⟨funext hU, hT, hD, funext fun r => ?_⟩
  rcases hr : tr r
  · exact hHc r hr
  · obtain ⟨i, hi⟩ := hreg r hr
    have := h1 i
    rwa [hi, hT, hD, zero_mul, zero_add, zero_add] at this

/-- Hansen, §18.4, p. 659, and Exercise 18.4: including the interactions of **all** `N₁` control
regions with time makes the regressors linearly dependent:
`Time − D = Σ_{r control} Hᵣ`. -/
theorem mlt_control_dependent (reg : U → R) (tr : R → Bool) :
    ∀ o, mltComb reg tr 0 1 (-1) (fun r => if tr r then 0 else -1) o = 0 := by
  rintro ⟨i, t⟩
  rw [mlt_comb_eval]
  simp only [Pi.zero_apply, bscDummy]
  split_ifs <;> simp_all

/-- Hansen, §18.4, p. 659, and Exercise 18.4: with the interaction of one control region `r₁`
dropped, the regressors (unit dummies, time, `D`, and the interactions of the other control
regions) are linearly independent, provided there is a treated unit and every control region
has a unit. -/
theorem mlt_control_independent (reg : U → R) (tr : R → Bool) (r₁ : R) (hr₁ : tr r₁ = false)
    (htr : ∃ i, tr (reg i) = true) (hreg : ∀ r, tr r = false → ∃ i, reg i = r)
    {cU : U → ℝ} {cT cD : ℝ} {cH : R → ℝ} (hH₁ : cH r₁ = 0)
    (hHt : ∀ r, tr r = true → cH r = 0) (h : ∀ o, mltComb reg tr cU cT cD cH o = 0) :
    cU = 0 ∧ cT = 0 ∧ cD = 0 ∧ cH = 0 := by
  have hU : ∀ i, cU i = 0 := fun i => by
    have := h (i, false)
    rwa [mlt_comb_eval, bsc_dummy_false, mul_zero, add_zero] at this
  have h1 : ∀ i, cT + cD * bscDummy (tr (reg i)) + cH (reg i) = 0 := fun i => by
    have := h (i, true)
    rwa [mlt_comb_eval, hU, bsc_dummy_true, mul_one, zero_add] at this
  obtain ⟨i₁, hi₁⟩ := hreg r₁ hr₁
  have hT : cT = 0 := by
    have := h1 i₁
    rwa [hi₁, hr₁, hH₁, bsc_dummy_false, mul_zero, add_zero,
      add_zero] at this
  obtain ⟨j, hj⟩ := htr
  have hD : cD = 0 := by
    have := h1 j
    rwa [hj, hHt _ hj, hT, bsc_dummy_true, mul_one, zero_add, add_zero] at this
  refine ⟨funext hU, hT, hD, funext fun r => ?_⟩
  rcases hr : tr r
  · obtain ⟨i, hi⟩ := hreg r hr
    have := h1 i
    rwa [hi, hr, hT, hD, zero_mul, zero_add, zero_add] at this
  · exact hHt r hr

/-- Hansen, §18.4, p. 659: dropping one of the `N₂` treated regions leaves `N₂ − 1` interactions
(the number of restrictions of the exclusion test); likewise `N₁ − 1` for the control regions. -/
theorem mlt_card_erase (p : R → Prop) [DecidablePred p] (r₀ : R) (h : p r₀) :
    (Finset.univ.filter fun r => p r ∧ r ≠ r₀).card = (Finset.univ.filter p).card - 1 := by
  have : (Finset.univ.filter fun r => p r ∧ r ≠ r₀) = (Finset.univ.filter p).erase r₀ := by
    ext r
    simp [and_comm]
  rw [this, Finset.card_erase_of_mem (by simpa using h)]

end Hansen.DifferenceInDifferences
