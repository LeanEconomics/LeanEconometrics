/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultivariateTimeSeries.Projection
import EMFErgodicStationary.AlmostSure
import EMFErgodicStationary.VARHAC
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Vector moving averages, the MA/AR recursion and impulse responses (Hansen §§15.4–15.5,
pp. 514–517)

Bruce E. Hansen, *Econometrics* (2022), §§15.4–15.5.

* Hansen, **Theorem 15.4** (p. 514) (`theorem_15_4`): if `e_t ∈ ℝ^ι` is strictly stationary,
  ergodic, `E‖e_t‖ < ∞` and `Σ_ℓ ‖Θ_ℓ‖ < ∞` (entrywise absolute summability), then
  `Y_t = Σ_ℓ Θ_ℓ e_{t−ℓ}` converges absolutely almost surely and is strictly stationary and
  ergodic. The process `vlinProc` is a measurable function of the past path, so this is F5's
  `theorem_14_5` (Hansen's Theorem 14.5 for any state space); the convergence is F5's
  `theorem_14_3` coordinate by coordinate.
* Hansen, **Theorem 15.5** (p. 515) for a general (VAR(∞)) lag polynomial
  `A(z) = I − Σ_{ℓ≥1} A_ℓz^ℓ`: the coefficients `maCoef A` defined by `Θ_0 = I`,
  `Θ_j = Σ_{ℓ=1}^j A_ℓΘ_{j−ℓ}` (`theorem_15_5`) satisfy `A(z)Θ(z) = I` and `Θ(z)A(z) = I` as
  formal power series with matrix coefficients (`ma_mul_left`, `ma_mul_right`), i.e.
  `Θ(z) = A(z)⁻¹` (two-sided), so also `Θ_j = Σ_{ℓ=1}^j Θ_{j−ℓ}A_ℓ` (`ma_coef_succ_right`). For
  a VAR(p) they are F5's `varPsi` (`ma_coef_eq_varPsi`). The worked illustration on p. 515
  prints `Θ_3 = A_1Θ_2 + A_2Θ_2 + A_2Θ_0`; the correct value is `ma_coef_three`, and the printed
  one is refuted by `ma_coef_three_printed_false` (F5's correction 27).
* §15.5 impulse responses: the projection `P_t[Y_{t+h}] = μ + Σ_{ℓ≥0} Θ_{h+ℓ}e_{t−ℓ}`
  (`irf_projection`, the reindexing on p. 516), the forecast-error split
  `Y_{t+h} = P_t[Y_{t+h}] + Σ_{ℓ<h} Θ_ℓe_{t+h−ℓ}` (`irf_forecast_split`), and
  `IRF(h) = ∂P_t[Y_{t+h}]/∂e_t' = Θ_h` (`irf_eq_theta`: changing `e_t` by `v` changes the
  projection by `Θ_h v`). The cumulative response `CIRF(h) = Σ_{ℓ=0}^h Θ_ℓ` and the long-run
  matrix `C = Σ_{ℓ≥0} Θ_ℓ = A(1)⁻¹` for a stable VAR(p) (`cirf_tendsto_longRun`, from F5's
  `varhac_psi_sum_mul`).

**Correction (p. 516, also p. 538).** Hansen writes `CIRF(h) = Σ_{ℓ=1}^h Θ_ℓ` and
`C = Σ_{ℓ=1}^∞ Θ_ℓ = Θ(1) = A(1)⁻¹`. Since `Θ(1) = Σ_{ℓ≥0} Θ_ℓ` with `Θ_0 = I`, the sums must
start at `ℓ = 0` (the response of `Y_t` itself to `e_t` is `Θ_0 = I`); with `ℓ = 1` the sum is
`A(1)⁻¹ − I` (`longRun_from_one`), which differs from `A(1)⁻¹` (`longRun_from_one_ne`). The
levels interpretation of the cumulative response for a VAR in differences (p. 516) also needs
`ℓ = 0` (`cirf_levels`).
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
  Econometrics.Asymptotics
open scoped Matrix

variable {ι : Type*} [Fintype ι]

/-! ### Theorem 15.4 -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, (15.3)/(Theorem 15.4), p. 514: the vector linear process `Y_t = Σ_ℓ Θ_ℓ e_{t−ℓ}`,
defined pathwise coordinate by coordinate (`Y_{a,t} = Σ_b Σ_ℓ Θ_{ℓ,ab} e_{b,t−ℓ}` with F5's
pathwise series `asFilt`). -/
noncomputable def vlinProc (Θ : ℕ → Matrix ι ι ℝ) (e : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ)
    (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun a => ∑ b, asFilt (fun ℓ => Θ ℓ a b) (fun s ω => e s ω b) t ω

/-- The map of the past path defining `vlinProc`. -/
noncomputable def vlinMap (Θ : ℕ → Matrix ι ι ℝ) (z : ℕ → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun a => ∑ b, ∑' ℓ, Θ ℓ a b * z ℓ b

/-- The map of the past path defining `vlinProc` is measurable. -/
theorem vlin_measurable_map (Θ : ℕ → Matrix ι ι ℝ) : Measurable (vlinMap Θ) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun a => ?_)
  refine Finset.measurable_sum _ fun b _ => ?_
  have hb : Measurable fun z : ℕ → EuclideanSpace ℝ ι => fun ℓ => z ℓ b :=
    measurable_pi_iff.2 fun ℓ => (covstat_measurable_coord b).comp (measurable_pi_apply ℓ)
  exact (as_measurable_coeff fun ℓ => Θ ℓ a b).comp hb

omit [MeasurableSpace Ω] in
/-- `vlinProc` is the function `vlinMap` of the past path. -/
theorem vlin_eq_map (Θ : ℕ → Matrix ι ι ℝ) (e : ℤ → Ω → EuclideanSpace ℝ ι) :
    vlinProc Θ e = fun t ω => vlinMap Θ (pastPath (procPath e ω) t) := rfl

/-- Hansen, **Theorem 15.4** (p. 514): if `e_t ∈ ℝ^ι` is strictly stationary, ergodic,
`E‖e_t‖ < ∞` and the coefficient matrices are absolutely summable, then
`Y_t = Σ_{ℓ≥0} Θ_ℓ e_{t−ℓ}` converges absolutely almost surely and is strictly stationary and
ergodic. -/
theorem theorem_15_4 {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → EuclideanSpace ℝ ι}
    (he : ∀ t, Measurable (e t)) (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hint : Integrable (e 0) P) {Θ : ℕ → Matrix ι ι ℝ}
    (hΘ : ∀ a b, Summable fun ℓ => |Θ ℓ a b|) :
    (∀ t, ∀ᵐ ω ∂P, ∀ a b, Summable fun ℓ : ℕ => |Θ ℓ a b * e (t - ℓ) ω b|) ∧
      IsStrictlyStationary P (vlinProc Θ e) ∧ IsErgodicProc P (vlinProc Θ e) := by
  refine ⟨fun t => ?_, ?_⟩
  · rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro b
    have hc : ∀ s, Measurable fun ω => e s ω b := fun s =>
      (covstat_measurable_coord b).comp (he s)
    have hsc := stat_comp he hst (covstat_measurable_coord b)
    have hic : Integrable (fun ω => e 0 ω b) P :=
      (EuclideanSpace.proj (𝕜 := ℝ) b).integrable_comp hint
    exact (theorem_14_3 hc hsc hic (hΘ a b)).1 t
  · rw [vlin_eq_map]
    exact theorem_14_5 he hst herg (vlin_measurable_map Θ)

/-! ### Theorem 15.5: the MA/AR recursion -/

variable [DecidableEq ι]

/-- Hansen, **Theorem 15.5** (p. 515): the moving-average coefficients of `A(z)⁻¹`,
`A(z) = I − Σ_{ℓ≥1} A_ℓz^ℓ`: `Θ_0 = I`, `Θ_{j+1} = Σ_{ℓ=0}^{j} A_{ℓ+1}Θ_{j−ℓ}`. -/
noncomputable def maCoef (A : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | j + 1 => ∑ ℓ ∈ Finset.range (j + 1), A (ℓ + 1) * maCoef A (j - ℓ)

/-- The coefficients of the left inverse: `Θ'_0 = I`, `Θ'_{j+1} = Σ_ℓ Θ'_{j−ℓ}A_{ℓ+1}`. -/
noncomputable def maCoefL (A : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | j + 1 => ∑ ℓ ∈ Finset.range (j + 1), maCoefL A (j - ℓ) * A (ℓ + 1)

/-- The lag polynomial `A(z) = I − Σ_{ℓ≥1} A_ℓz^ℓ` as a formal power series. -/
noncomputable def arPoly (A : ℕ → Matrix ι ι ℝ) : PowerSeries (Matrix ι ι ℝ) :=
  PowerSeries.mk fun ℓ => if ℓ = 0 then 1 else -A ℓ

/-- Hansen, **Theorem 15.5** (p. 515): `Θ_0 = I` and `Θ_j = Σ_{ℓ=1}^j A_ℓΘ_{j−ℓ}` for `j ≥ 1`. -/
theorem theorem_15_5 (A : ℕ → Matrix ι ι ℝ) :
    maCoef A 0 = 1 ∧ ∀ j, 1 ≤ j →
      maCoef A j = ∑ ℓ ∈ Finset.Ico 1 (j + 1), A ℓ * maCoef A (j - ℓ) := by
  refine ⟨by rw [maCoef], fun j hj => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [maCoef, Finset.sum_Ico_eq_sum_range, show k + 1 + 1 - 1 = k + 1 by omega]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [add_comm 1 ℓ, show k + 1 - (ℓ + 1) = k - ℓ by omega]

/-- The coefficient `j` of a product of two power series, as a sum over the first index. -/
theorem ma_coeff_mul_range (f g : PowerSeries (Matrix ι ι ℝ)) (j : ℕ) :
    PowerSeries.coeff j (f * g) =
      ∑ i ∈ Finset.range (j + 1), PowerSeries.coeff i f * PowerSeries.coeff (j - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => PowerSeries.coeff i f * PowerSeries.coeff k g) j

/-- The coefficient `j` of a product of two power series, as a sum over the second index. -/
theorem ma_coeff_mul_range' (f g : PowerSeries (Matrix ι ι ℝ)) (j : ℕ) :
    PowerSeries.coeff j (f * g) =
      ∑ i ∈ Finset.range (j + 1), PowerSeries.coeff (j - i) f * PowerSeries.coeff i g := by
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => PowerSeries.coeff k f * PowerSeries.coeff i g) j

/-- Hansen, p. 515: `A(z)Θ(z) = I` as formal power series. -/
theorem ma_mul_left (A : ℕ → Matrix ι ι ℝ) :
    arPoly A * PowerSeries.mk (maCoef A) = 1 := by
  ext1 j
  rw [ma_coeff_mul_range, PowerSeries.coeff_one]
  rcases j with _ | k
  · simp [arPoly, maCoef]
  · rw [Finset.sum_range_succ']
    simp only [arPoly, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, neg_mul, Finset.sum_neg_distrib, Nat.sub_zero, one_mul]
    have e : ∀ i ∈ Finset.range (k + 1), A (i + 1) * maCoef A (k + 1 - (i + 1)) =
        A (i + 1) * maCoef A (k - i) := fun i _ => by
      rw [show k + 1 - (i + 1) = k - i by omega]
    rw [Finset.sum_congr rfl e, maCoef]
    abel

/-- `Θ'(z)A(z) = I` for the left recursion. -/
theorem ma_mul_left_inv (A : ℕ → Matrix ι ι ℝ) :
    PowerSeries.mk (maCoefL A) * arPoly A = 1 := by
  ext1 j
  rw [ma_coeff_mul_range', PowerSeries.coeff_one]
  rcases j with _ | k
  · simp [arPoly, maCoefL]
  · rw [Finset.sum_range_succ']
    simp only [arPoly, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, mul_neg, Finset.sum_neg_distrib, Nat.sub_zero, mul_one]
    have e : ∀ i ∈ Finset.range (k + 1), maCoefL A (k + 1 - (i + 1)) * A (i + 1) =
        maCoefL A (k - i) * A (i + 1) := fun i _ => by
      rw [show k + 1 - (i + 1) = k - i by omega]
    rw [Finset.sum_congr rfl e, maCoefL]
    abel

/-- The left and right recursions give the same coefficients: `A(z)⁻¹` is two-sided. -/
theorem ma_coefL_eq (A : ℕ → Matrix ι ι ℝ) : maCoefL A = maCoef A := by
  have h : PowerSeries.mk (maCoefL A) = PowerSeries.mk (maCoef A) := by
    calc PowerSeries.mk (maCoefL A) = PowerSeries.mk (maCoefL A) *
          (arPoly A * PowerSeries.mk (maCoef A)) := by rw [ma_mul_left, mul_one]
      _ = (PowerSeries.mk (maCoefL A) * arPoly A) * PowerSeries.mk (maCoef A) := by
          rw [mul_assoc]
      _ = PowerSeries.mk (maCoef A) := by rw [ma_mul_left_inv, one_mul]
  funext j
  have := congrArg (PowerSeries.coeff j) h
  simpa using this

/-- Hansen, p. 515: `Θ(z) = A(z)⁻¹` is also a right inverse, `Θ(z)A(z) = I`. -/
theorem ma_mul_right (A : ℕ → Matrix ι ι ℝ) :
    PowerSeries.mk (maCoef A) * arPoly A = 1 := by
  rw [← ma_coefL_eq]
  exact ma_mul_left_inv A

/-- The recursion in the other order, `Θ_{j+1} = Σ_{ℓ=0}^j Θ_{j−ℓ}A_{ℓ+1}` (from
`Θ(z)A(z) = I`). -/
theorem ma_coef_succ_right (A : ℕ → Matrix ι ι ℝ) (j : ℕ) :
    maCoef A (j + 1) = ∑ ℓ ∈ Finset.range (j + 1), maCoef A (j - ℓ) * A (ℓ + 1) := by
  rw [← ma_coefL_eq, maCoefL]

/-- The VAR(p) lag coefficients (`p = q + 1`): `A_ℓ = Φ_ℓ` for `ℓ ≤ p` and `0` beyond. -/
noncomputable def varLag (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (ℓ : ℕ) : Matrix ι ι ℝ :=
  if ℓ ≤ q + 1 then Φ ℓ else 0

/-- For a VAR(p) the coefficients of Theorem 15.5 are F5's companion-form MA coefficients
`varPsi` (the top-left block of `F^j`). -/
theorem ma_coef_eq_varPsi (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (j : ℕ) :
    maCoef (varLag q Φ) j = varPsi q Φ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | k
    · rw [maCoef, var_psi_zero]
    · rw [maCoef, var_psi_succ]
      have hext : ∀ (N n : ℕ) (f : ℕ → Matrix ι ι ℝ), N ≤ n → (∀ i, N ≤ i → f i = 0) →
          ∑ i ∈ Finset.range N, f i = ∑ i ∈ Finset.range n, f i := fun N n f hNn hf =>
        Finset.sum_subset (Finset.range_subset_range.2 hNn) fun i hi hni => hf i (by
          simp only [Finset.mem_range, not_lt] at hni; exact hni)
      set g : ℕ → Matrix ι ι ℝ := fun i =>
        if i ≤ q ∧ i ≤ k then Φ (i + 1) * varPsi q Φ (k - i) else 0 with hg
      have h1 : ∑ ℓ ∈ Finset.range (k + 1), varLag q Φ (ℓ + 1) * maCoef (varLag q Φ) (k - ℓ) =
          ∑ i ∈ Finset.range (k + 1), g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [ih (k - i) (by omega), hg, varLag]
        by_cases hq : i ≤ q
        · simp [hq, show i ≤ k by omega, show i + 1 ≤ q + 1 by omega]
        · simp [hq, show ¬ i + 1 ≤ q + 1 by omega]
      have h2 : ∑ i ∈ Finset.range (q + 1),
          (if i ≤ k then Φ (i + 1) * varPsi q Φ (k - i) else 0) =
          ∑ i ∈ Finset.range (q + 1), g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp only [hg, show i ≤ q by omega, true_and]
      rw [h1, h2, hext (k + 1) (q + k + 2) g (by omega) (fun i hi => by simp [hg]; omega),
        hext (q + 1) (q + k + 2) g (by omega) (fun i hi => by simp [hg]; omega)]

/-- Hansen, p. 515, the third coefficient: `Θ_3 = A_1Θ_2 + A_2Θ_1 + A_3Θ_0`. -/
theorem ma_coef_three (A : ℕ → Matrix ι ι ℝ) :
    maCoef A 3 = A 1 * maCoef A 2 + A 2 * maCoef A 1 + A 3 * maCoef A 0 := by
  conv_lhs => rw [maCoef]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

/-- Hansen prints `Θ_3 = A_1Θ_2 + A_2Θ_2 + A_2Θ_0` (p. 515); this is false: for `m = 1`,
`A_1 = A_2 = 0`, `A_3 = 1` the printed expression is `0` but `Θ_3 = 1`. -/
theorem ma_coef_three_printed_false : ∃ A : ℕ → Matrix (Fin 1) (Fin 1) ℝ,
    maCoef A 3 ≠ A 1 * maCoef A 2 + A 2 * maCoef A 2 + A 2 * maCoef A 0 := by
  refine ⟨fun ℓ => if ℓ = 3 then 1 else 0, fun h => ?_⟩
  have h3 := ma_coef_three (fun ℓ : ℕ => if ℓ = 3 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0)
  have hm : maCoef (fun ℓ : ℕ => if ℓ = 3 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0) 0 = 1 := by
    rw [maCoef]
  rw [h3, hm] at h
  have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) h
  simp at this

/-! ### Impulse responses (§15.5) -/

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]

omit [Fintype ι] [DecidableEq ι] in
/-- Changing one term of a summable series by `w` changes the sum by `w`. -/
theorem irf_tsum_change {f f' : ℕ → V} (hf : Summable f) (k : ℕ) (w : V)
    (hk : f' k = f k + w) (hne : ∀ ℓ, ℓ ≠ k → f' ℓ = f ℓ) :
    Summable f' ∧ ∑' ℓ, f' ℓ - ∑' ℓ, f ℓ = w := by
  have e : f' = fun ℓ => f ℓ + if ℓ = k then w else 0 := by
    funext ℓ
    by_cases h : ℓ = k
    · subst h
      simp [hk]
    · simp [hne ℓ h, h]
  have hs : Summable fun ℓ => if ℓ = k then w else 0 :=
    summable_of_ne_finset_zero (s := {k}) fun ℓ hℓ => by
      simp only [Finset.mem_singleton] at hℓ
      simp [hℓ]
  rw [e]
  refine ⟨hf.add hs, ?_⟩
  rw [hf.tsum_add hs]
  simp

/-- Hansen, p. 516: the projection `P_t[Y_{t+h}] = μ + Σ_{ℓ≥0} Θ_{h+ℓ}e_{t−ℓ}` of the Wold
representation, for a path of innovations `e`. -/
noncomputable def maForecast (Θ : ℕ → Matrix ι ι ℝ) (μ : ι → ℝ) (e : ℤ → ι → ℝ) (h : ℕ)
    (t : ℤ) : ι → ℝ :=
  μ + ∑' ℓ : ℕ, Θ (h + ℓ) *ᵥ e (t - ℓ)

omit [DecidableEq ι] in
/-- Hansen, p. 516, the forecast split: `Σ_{ℓ≥0} Θ_ℓe_{t+h−ℓ} = Σ_{ℓ<h} Θ_ℓe_{t+h−ℓ} +
Σ_{ℓ≥0} Θ_{h+ℓ}e_{t−ℓ}`, so `Y_{t+h} = P_t[Y_{t+h}] + Σ_{ℓ<h} Θ_ℓe_{t+h−ℓ}` and the
projection is `Σ_{ℓ≥h} Θ_ℓe_{t+h−ℓ}` reindexed (`irf_projection`). -/
theorem irf_forecast_split {Θ : ℕ → Matrix ι ι ℝ} (μ : ι → ℝ) {e : ℤ → ι → ℝ} (t : ℤ) (h : ℕ)
    (hS : Summable fun ℓ : ℕ => Θ ℓ *ᵥ e (t + h - ℓ)) :
    μ + ∑' ℓ : ℕ, Θ ℓ *ᵥ e (t + h - ℓ) =
      maForecast Θ μ e h t + ∑ ℓ ∈ Finset.range h, Θ ℓ *ᵥ e (t + h - ℓ) := by
  rw [maForecast, ← hS.sum_add_tsum_nat_add h]
  have e1 : (fun ℓ : ℕ => Θ (ℓ + h) *ᵥ e (t + h - ((ℓ + h : ℕ) : ℤ))) =
      fun ℓ : ℕ => Θ (h + ℓ) *ᵥ e (t - ℓ) := by
    funext ℓ
    rw [add_comm ℓ h]
    congr 2
    push_cast
    ring
  rw [e1]
  abel

omit [DecidableEq ι] in
/-- Hansen, p. 516: `P_t[Y_{t+h}] = μ + Σ_{ℓ=h}^∞ Θ_ℓe_{t+h−ℓ} = μ + Σ_{ℓ=0}^∞ Θ_{h+ℓ}e_{t−ℓ}`. -/
theorem irf_projection (Θ : ℕ → Matrix ι ι ℝ) (μ : ι → ℝ) (e : ℤ → ι → ℝ) (t : ℤ) (h : ℕ) :
    μ + ∑' ℓ : ℕ, Θ (ℓ + h) *ᵥ e (t + h - ((ℓ + h : ℕ) : ℤ)) = maForecast Θ μ e h t := by
  rw [maForecast]
  congr 1
  refine tsum_congr fun ℓ => ?_
  rw [add_comm ℓ h]
  congr 2
  push_cast
  ring

omit [DecidableEq ι] in
/-- Hansen, p. 516, **`IRF(h) = Θ_h`**: `∂P_t[Y_{t+h}]/∂e_t' = Θ_h`. Changing the innovation
`e_t` by `v` (all other innovations fixed) changes the projection `P_t[Y_{t+h}]` by exactly
`Θ_hv`; the response is linear and symmetric in `v` (p. 516). -/
theorem irf_eq_theta {Θ : ℕ → Matrix ι ι ℝ} (μ : ι → ℝ) {e : ℤ → ι → ℝ} (t : ℤ) (h : ℕ)
    (hS : Summable fun ℓ : ℕ => Θ (h + ℓ) *ᵥ e (t - ℓ)) (v : ι → ℝ) :
    maForecast Θ μ (Function.update e t (e t + v)) h t - maForecast Θ μ e h t = Θ h *ᵥ v := by
  have hc := irf_tsum_change hS 0 (Θ h *ᵥ v)
    (f' := fun ℓ : ℕ => Θ (h + ℓ) *ᵥ Function.update e t (e t + v) (t - ℓ))
    (by simp [Matrix.mulVec_add]) (fun ℓ hℓ => by
      have : t - (ℓ : ℤ) ≠ t := by omega
      simp [Function.update_of_ne this])
  rw [maForecast, maForecast, add_sub_add_left_eq_sub]
  exact hc.2

/-- Hansen, p. 516 (corrected): the cumulative impulse response
`CIRF(h) = Σ_{ℓ=0}^h ∂P_t[Y_{t+ℓ}]/∂e_t' = Σ_{ℓ=0}^h Θ_ℓ`. -/
noncomputable def cirf (Θ : ℕ → Matrix ι ι ℝ) (h : ℕ) : Matrix ι ι ℝ :=
  ∑ ℓ ∈ Finset.range (h + 1), Θ ℓ

omit [Fintype ι] [DecidableEq ι] in
/-- Hansen, p. 516, levels and differences: `Y_{t+h} − Y_{t−1} = Σ_{k=0}^h ΔY_{t+k}`, so the
response of the level `Y_{t+h}` to `e_t` is the cumulative response of `ΔY` from `k = 0`. -/
theorem cirf_levels (Y : ℤ → ι → ℝ) (t : ℤ) (h : ℕ) :
    Y (t + h) - Y (t - 1) = ∑ k ∈ Finset.range (h + 1), (Y (t + k) - Y (t + k - 1)) := by
  have := Finset.sum_range_sub (fun k : ℕ => Y (t + k - 1)) (h + 1)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at this
  have e1 : ∀ k : ℕ, Y (t + (k + 1) - 1) = Y (t + k) := fun k => by
    congr 1
    ring
  simp only [e1] at this
  rw [this, add_zero]

omit [DecidableEq ι] in
/-- The response of `Σ_{k=0}^h ΔY_{t+k}` to `e_t`, when `ΔY_s = Σ_ℓ Θ_ℓe_{s−ℓ}`, is
`CIRF(h) = Σ_{ℓ=0}^h Θ_ℓ` (Hansen p. 516, corrected; with the sum from `ℓ = 1` it would miss the
impact response `Θ_0`). -/
theorem cirf_response {Θ : ℕ → Matrix ι ι ℝ} {e : ℤ → ι → ℝ} (t : ℤ) (h : ℕ)
    (hS : ∀ s : ℤ, Summable fun ℓ : ℕ => Θ ℓ *ᵥ e (s - ℓ)) (v : ι → ℝ) :
    ∑ k ∈ Finset.range (h + 1), ∑' ℓ : ℕ, Θ ℓ *ᵥ Function.update e t (e t + v) (t + k - ℓ) -
      ∑ k ∈ Finset.range (h + 1), ∑' ℓ : ℕ, Θ ℓ *ᵥ e (t + k - ℓ) = cirf Θ h *ᵥ v := by
  rw [← Finset.sum_sub_distrib, cirf, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc := irf_tsum_change (hS (t + k)) k (Θ k *ᵥ v)
    (f' := fun ℓ : ℕ => Θ ℓ *ᵥ Function.update e t (e t + v) (t + k - ℓ))
    (by simp [Matrix.mulVec_add]) (fun ℓ hℓ => by
      have : t + (k : ℤ) - ℓ ≠ t := by omega
      simp [Function.update_of_ne this])
  exact hc.2

/-- Hansen, p. 516 (corrected): for a VAR(p) with stable companion matrix the cumulative
responses converge to the long-run matrix `C = Σ_{ℓ≥0} Θ_ℓ = Θ(1) = A(1)⁻¹`,
`A(1) = I − Σ_{i=1}^p Φ_i` (F5's `varhac_psi_sum_mul`). -/
theorem cirf_tendsto_longRun {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hst : LS.TimeSeries.lss_IsStable (varCompanion q Φ)) :
    Tendsto (cirf (varPsi q Φ)) atTop
      (𝓝 (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1))⁻¹) := by
  have hΨ : ∀ a b, Summable fun j => |varPsi q Φ j a b| := fun a b =>
    (var_psi_summable hst a b).choose_spec.choose_spec.2.2.2
  rw [(varhac_psi_sum_mul hΨ).2]
  have h := (varhac_psi_summable hΨ).hasSum.tendsto_sum_nat
  exact h.comp (tendsto_add_atTop_nat 1)

/-- Hansen prints `C = Σ_{ℓ=1}^∞ Θ_ℓ` (pp. 516, 538); this sum is `A(1)⁻¹ − I`. -/
theorem longRun_from_one {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hst : LS.TimeSeries.lss_IsStable (varCompanion q Φ)) :
    ∑' ℓ : ℕ, varPsi q Φ (ℓ + 1) = (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1))⁻¹ - 1 := by
  have hΨ : ∀ a b, Summable fun j => |varPsi q Φ j a b| := fun a b =>
    (var_psi_summable hst a b).choose_spec.choose_spec.2.2.2
  rw [(varhac_psi_sum_mul hΨ).2, (varhac_psi_summable hΨ).tsum_eq_zero_add, var_psi_zero]
  abel

/-- The printed long-run sum from `ℓ = 1` is not `A(1)⁻¹` (for `m ≥ 1`), e.g. for any stable
VAR (F5's `var_stable_zero` is one). -/
theorem longRun_from_one_ne [Nonempty ι] {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hst : LS.TimeSeries.lss_IsStable (varCompanion q Φ)) :
    ∑' ℓ : ℕ, varPsi q Φ (ℓ + 1) ≠ (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1))⁻¹ := by
  rw [longRun_from_one hst]
  intro h
  have h1 : (1 : Matrix ι ι ℝ) = 0 := by
    have := congrArg (fun M => (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1))⁻¹ - M) h
    simpa using this.symm
  obtain ⟨a⟩ := ‹Nonempty ι›
  have := congrArg (fun M : Matrix ι ι ℝ => M a a) h1
  simp at this

end Hansen.MultivariateTimeSeries
