/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.Inference

/-!
# Problems with tests of nonlinear hypotheses

Hansen, *Econometrics* (2022), §9.17, pp. 238–241 (Lafontaine–White and Gregory–Veall).

Proved:
* the Wald statistic for `H₀(s) : βˢ = 1` (`r(β) = βˢ`, `R = sβ^{s−1}`, `V̂ = σ̂²`) is
  `W_s = n(β̂ˢ − 1)²/(σ̂²s²β̂^{2s−2})` (`nonlin_wald_s`);
* it depends on `s` although the hypothesis does not (for odd `s`): with `n/σ̂² = 10` and
  `β̂ = 0.8` (Figure 9.2), `W₁ = 0.4` is insignificant at the 5% level (`3.84`) while
  `W₁₀ > 3.84` is significant (`nonlin_fig_9_2`);
* the minimum distance statistic is invariant to the formulation (for odd `s`):
  `min_{βˢ = 1} n(β̂ − β)²/σ̂² = n(β̂ − 1)²/σ̂² = W₁` (`nonlin_md_odd`);
* Gregory–Veall: the t-statistics `T₁` (for `θ = β₁/β₂`) and `T₂` (for `β₁ − θ₀β₂ = 0`) differ
  (`nonlin_gregory_veall`); the minimum distance statistic for the linear form is `T₂²`
  (`nonlin_md_eq_T2_sq`).

Corrections:
* p. 238: "`H₀ : β = 1` is equivalent to `H₀(s) : βˢ = 1` for any positive integer `s`" is false
  for even `s` (`β = −1`): `nonlin_equiv_printed_false`; it holds for odd `s`
  (`nonlin_pow_eq_one_odd`), and for even `s` the hypothesis is `β = ±1`
  (`nonlin_pow_eq_one_even`), so the minimum distance statistic is then
  `n·min((β̂ − 1)², (β̂ + 1)²)/σ̂²` (`nonlin_md_even`), not `W₁`.
* p. 238: "in each case there are values of `s` for which the test statistic is significant"
  fails for `β̂ = 1.6`: `W_s ≤ 3.6 < 3.84` for every `s ≥ 1` (`nonlin_fig_9_2_printed_false`).
* p. 241: the minimum distance statistic "equals `|T₂|`" — it equals `T₂²`
  (`nonlin_md_eq_T2_sq`, `nonlin_md_abs_printed_false`); the tests coincide, the statistics do
  not. (Also on p. 241: "`W` with `r = 1`" should read `s = 1`.)

The Monte Carlo Tables 9.2–9.3 are not formalised.
-/

namespace Hansen.HypothesisTesting

open Matrix

/-! ### Lafontaine and White (1986) -/

/-- Hansen, p. 238, corrected: for odd `s`, `βˢ = 1` iff `β = 1`. -/
theorem nonlin_pow_eq_one_odd {s : ℕ} (hs : Odd s) (β : ℝ) : β ^ s = 1 ↔ β = 1 := by
  constructor
  · intro h
    have := hs.strictMono_pow (R := ℝ)
    exact this.injective (by simpa using h)
  · rintro rfl
    exact one_pow s

/-- Hansen, p. 238, corrected: for even `s ≥ 2`, `βˢ = 1` iff `β = ±1`. -/
theorem nonlin_pow_eq_one_even {s : ℕ} (hs : Even s) (hs0 : s ≠ 0) (β : ℝ) :
    β ^ s = 1 ↔ β = 1 ∨ β = -1 := by
  rw [← hs.pow_abs, pow_eq_one_iff_of_nonneg (abs_nonneg β) hs0, abs_eq zero_le_one]

/-- Hansen, p. 238, **as printed**: "`H₀ : β = 1` is equivalent to `H₀(s) : βˢ = 1` for any
positive integer `s`" is false (`s = 2`, `β = −1`). -/
theorem nonlin_equiv_printed_false : ¬ ∀ s : ℕ, 0 < s → ∀ β : ℝ, (β ^ s = 1 ↔ β = 1) := by
  intro h
  have := (h 2 (by norm_num) (-1)).1 (by norm_num)
  norm_num at this

/-- Hansen, p. 238: the Wald statistic for `H₀(s)` with `r(β) = βˢ`, `R = sβ^{s−1}` and
`V̂_β = σ̂²` is `W_s = n(β̂ˢ − 1)(Rσ̂²R)⁻¹(β̂ˢ − 1) = n(β̂ˢ − 1)²/(σ̂²s²β̂^{2s−2})`. -/
theorem nonlin_wald_s (nn b v : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    nn * ((b ^ s - 1) * (((s : ℝ) * b ^ (s - 1) * v * ((s : ℝ) * b ^ (s - 1)))⁻¹ *
      (b ^ s - 1))) = nn * (b ^ s - 1) ^ 2 / (v * (s : ℝ) ^ 2 * b ^ (2 * s - 2)) := by
  have h2 : 2 * s - 2 = (s - 1) + (s - 1) := by omega
  rw [h2, pow_add]
  rw [div_eq_mul_inv]
  ring

/-- `W_s` as a function of `a = n/σ̂²`, `β̂` and `s` (Figure 9.2). -/
noncomputable def waldS (a b : ℝ) (s : ℕ) : ℝ :=
  a * (b ^ s - 1) ^ 2 / ((s : ℝ) ^ 2 * b ^ (2 * s - 2))

/-- Hansen, p. 238 and Figure 9.2: with `n/σ̂² = 10` and `β̂ = 0.8`, `W₁ = 0.4 < 3.84` (not
significant at the asymptotic 5% level) but `W₁₀ > 3.84` (significant): the Wald test of the
same hypothesis (`s` odd or not, `β̂ > 0`) reaches opposite decisions. -/
theorem nonlin_fig_9_2 : waldS 10 (4 / 5) 1 = 2 / 5 ∧ waldS 10 (4 / 5) 1 < 3.84 ∧
    3.84 < waldS 10 (4 / 5) 10 := by
  refine ⟨by norm_num [waldS], by norm_num [waldS], by norm_num [waldS]⟩

/-- `b^s − 1 ≤ s·b^{s−1}(b − 1)` for `b ≥ 1` (a geometric sum bound). -/
theorem nonlin_pow_sub_one_le {b : ℝ} (hb : 1 ≤ b) {s : ℕ} (hs : 1 ≤ s) :
    b ^ s - 1 ≤ s * b ^ (s - 1) * (b - 1) := by
  have hg := geom_sum_mul b s
  have hle : ∑ i ∈ Finset.range s, b ^ i ≤ s * b ^ (s - 1) := by
    have h1 : ∀ i ∈ Finset.range s, b ^ i ≤ b ^ (s - 1) := fun i hi =>
      pow_le_pow_right₀ hb (by simp at hi; omega)
    calc ∑ i ∈ Finset.range s, b ^ i ≤ ∑ _i ∈ Finset.range s, b ^ (s - 1) :=
          Finset.sum_le_sum h1
      _ = s * b ^ (s - 1) := by simp
  rw [← hg]
  exact mul_le_mul_of_nonneg_right hle (by linarith)

/-- Hansen, p. 238, **as printed**: "in each case there are values of `s` for which the test
statistic is significant relative to asymptotic critical values" fails for `β̂ = 1.6` (with
`n/σ̂² = 10`): `W_s ≤ 3.6 < 3.84` for every `s ≥ 1`. -/
theorem nonlin_fig_9_2_printed_false (s : ℕ) (hs : 1 ≤ s) :
    waldS 10 (8 / 5) s ≤ 18 / 5 ∧ waldS 10 (8 / 5) s < 3.84 := by
  have hb : (1 : ℝ) ≤ 8 / 5 := by norm_num
  have h1 := nonlin_pow_sub_one_le hb hs
  have h0 : 0 ≤ (8 / 5 : ℝ) ^ s - 1 := by
    have := one_le_pow₀ (n := s) hb
    linarith
  have hpos : 0 < (s : ℝ) * (8 / 5 : ℝ) ^ (s - 1) := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    positivity
  have h2 : 2 * s - 2 = (s - 1) + (s - 1) := by omega
  have hsq : ((8 / 5 : ℝ) ^ s - 1) ^ 2 ≤ ((s : ℝ) * (8 / 5 : ℝ) ^ (s - 1)) ^ 2 * (3 / 5) ^ 2 := by
    have : (8 / 5 : ℝ) ^ s - 1 ≤ (s : ℝ) * (8 / 5 : ℝ) ^ (s - 1) * (3 / 5) := by
      have := h1
      norm_num at this ⊢
      linarith
    rw [← mul_pow]
    exact pow_le_pow_left₀ h0 this 2
  have hden : (s : ℝ) ^ 2 * (8 / 5 : ℝ) ^ (2 * s - 2) = ((s : ℝ) * (8 / 5 : ℝ) ^ (s - 1)) ^ 2 := by
    rw [h2, pow_add]
    ring
  have hW : waldS 10 (8 / 5) s ≤ 18 / 5 := by
    rw [waldS, hden, div_le_iff₀ (by positivity)]
    nlinarith
  exact ⟨hW, by linarith⟩

/-- Hansen, p. 241 (minimum distance invariance, odd `s`): the restricted set `{β : βˢ = 1}` is
`{1}`, so the minimum distance statistic `min_{βˢ=1} a(β̂ − β)²` (`a = n/σ̂²`) is `a(β̂ − 1)² = W₁`
whatever the (odd) `s`. -/
theorem nonlin_md_odd {s : ℕ} (hs : Odd s) (a b : ℝ) :
    IsLeast ((fun β => a * (b - β) ^ 2) '' {β : ℝ | β ^ s = 1}) (a * (b - 1) ^ 2) := by
  have hset : {β : ℝ | β ^ s = 1} = {1} := by
    ext β
    simp [nonlin_pow_eq_one_odd hs]
  rw [hset, Set.image_singleton]
  exact isLeast_singleton

/-- Hansen, p. 241, corrected for even `s`: the restricted set is `{1, −1}`, and the minimum
distance statistic is `a·min((β̂ − 1)², (β̂ + 1)²)` (`a ≥ 0`), which differs from `W₁ = a(β̂ − 1)²`
when `β̂ < 0` and `a > 0`. -/
theorem nonlin_md_even {s : ℕ} (hs : Even s) (hs0 : s ≠ 0) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsLeast ((fun β => a * (b - β) ^ 2) '' {β : ℝ | β ^ s = 1})
      (a * min ((b - 1) ^ 2) ((b + 1) ^ 2)) := by
  have hset : {β : ℝ | β ^ s = 1} = {1, -1} := by
    ext β
    simp [nonlin_pow_eq_one_even hs hs0]
  rw [hset, Set.image_pair]
  constructor
  · rcases min_choice ((b - 1) ^ 2) ((b + 1) ^ 2) with h | h
    · rw [h]
      exact Or.inl rfl
    · rw [h, show b - -1 = b + 1 by ring]
      exact Or.inr rfl
  · rintro z (rfl | rfl)
    · exact mul_le_mul_of_nonneg_left (min_le_left _ _) ha
    · rw [show b - -1 = b + 1 by ring]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) ha

/-! ### Gregory and Veall (1985) -/

/-- Hansen, p. 240: `T₁ = (β̂₁/β̂₂ − θ₀)/s(θ̂)` with `s(θ̂) = √(R̂₁'V̂R̂₁)`,
`R̂₁ = (0, 1/β̂₂, −β̂₁/β̂₂²)'`. -/
noncomputable def gvT1 (b : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℝ) (θ₀ : ℝ) : ℝ :=
  (b 1 / b 2 - θ₀) / √(![0, 1 / b 2, -b 1 / b 2 ^ 2] ⬝ᵥ (V *ᵥ ![0, 1 / b 2, -b 1 / b 2 ^ 2]))

/-- Hansen, p. 240: `T₂ = (β̂₁ − θ₀β̂₂)/√(R₂'V̂R₂)` with `R₂ = (0, 1, −θ₀)'`. -/
noncomputable def gvT2 (b : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℝ) (θ₀ : ℝ) : ℝ :=
  (b 1 - θ₀ * b 2) / √(![0, 1, -θ₀] ⬝ᵥ (V *ᵥ ![0, 1, -θ₀]))

/-- Hansen, p. 240: `T₁` and `T₂` test the same hypothesis but are different statistics: with
`β̂ = (0, 2, 1)`, `V̂ = I` and `θ₀ = 1`, `T₁ = 1/√5` and `T₂ = 1/√2`. -/
theorem nonlin_gregory_veall :
    gvT1 ![0, 2, 1] 1 1 = 1 / √5 ∧ gvT2 ![0, 2, 1] 1 1 = 1 / √2 ∧
      gvT1 ![0, 2, 1] 1 1 ≠ gvT2 ![0, 2, 1] 1 1 := by
  have h1 : gvT1 ![0, 2, 1] 1 1 = 1 / √5 := by
    simp [gvT1, dotProduct, Fin.sum_univ_three]
    norm_num
  have h2 : gvT2 ![0, 2, 1] 1 1 = 1 / √2 := by
    simp [gvT2, dotProduct, Fin.sum_univ_three]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro h
  have := congrArg (fun z => 1 / z) h
  simp at this

/-- Hansen, p. 241, corrected: for the scalar linear hypothesis `β₁ − θ₀β₂ = 0` the (efficient)
minimum distance statistic `n·d(R₂'V̂R₂)⁻¹d` (`d = β̂₁ − θ₀β̂₂`, Theorem 9.4's `J* = W`) equals
`T₂²` with `T₂ = d/√(n⁻¹R₂'V̂R₂)` (Hansen Ch 7's `inf_wald_eq_tsq`). -/
theorem nonlin_md_eq_T2_sq (d D : ℝ) (n : ℕ) (hD : 0 ≤ D) :
    (n : ℝ) * (d * (D⁻¹ * d)) = (d / √((n : ℝ)⁻¹ * D)) ^ 2 :=
  Hansen.AsymptoticLeastSquares.inf_wald_eq_tsq d D n hD

/-- Hansen, p. 241, **as printed**: "the minimum distance statistic `J` equals `|T₂|`" is false:
with `n = 1`, `d = 2`, `R₂'V̂R₂ = 1`, `J = T₂² = 4` but `|T₂| = 2`. -/
theorem nonlin_md_abs_printed_false :
    ¬ ∀ (d D : ℝ) (n : ℕ), 0 < D →
      (n : ℝ) * (d * (D⁻¹ * d)) = |d / √((n : ℝ)⁻¹ * D)| := by
  intro h
  have := h 2 1 1 one_pos
  norm_num at this

end Hansen.HypothesisTesting
