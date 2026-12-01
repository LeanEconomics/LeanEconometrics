/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.ErgodicTheorem
import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Order.Chebyshev

/-!
# The variance of the sample mean and the Cesàro mean of autocovariances (Hansen §§14.7–14.8,
pp. 451–453)

* Hansen, **(14.8)** (p. 453): for a covariance-stationary scalar process,
  `var(Ȳ) = σ²/n + (2/n) Σ_{ℓ=1}^{n} (1 − ℓ/n) γ(ℓ)` (`eq_14_8`), from the counting identity
  `Σ_{t,s<n} γ(|t − s|) = n γ(0) + 2 Σ_{ℓ=1}^{n} (n − ℓ) γ(ℓ)` (`varmean_double_sum`).
* The ergodic theorem in mean square (Hayashi's `→m.s.`, Hansen's proof of Theorem 14.9 under
  `var Y < ∞`): for a strictly stationary ergodic process with `E Y² < ∞`, `E(Ȳ − μ)² → 0`
  (`varmean_tendsto_sq`). The proof bounds `(Ȳ − μ)² ≤ (1/n) Σ (Y_t − μ)²` and combines the
  almost sure ergodic theorem for `Ȳ` with the `L¹` ergodic theorem for `(Y_t − μ)²`.
* Hansen, **Theorem 14.7** (p. 451): `(1/n) Σ_{ℓ=1}^n cov(Y_t, Y_{t+ℓ}) → 0` (`theorem_14_7`).
  Hansen proves it for discrete `Y` from Theorem 14.8 and says that "this can be extended to the
  case of continuous distributions using the monotone convergence theorem". Here it is proved
  for every square-integrable `Y` from the mean-square ergodic theorem:
  `|(1/n) Σ_{ℓ=1}^n γ(ℓ)| = |E[(Y_0 − μ)(Ȳ'_n − μ)]| ≤ (δ σ² + E(Ȳ'_n − μ)²/δ)/2` for every
  `δ > 0`, where `Ȳ'_n` is the mean of `Y_1, …, Y_n`.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Hansen (14.8) -/

/-- The counting identity behind Hansen (14.8): the `n × n` matrix `(γ(|t − s|))_{t,s}` has `n`
diagonal entries `γ(0)` and `2(n − ℓ)` entries `γ(ℓ)` for `ℓ = 1, …, n` (indexed `ℓ + 1`,
`ℓ < n`). -/
theorem varmean_double_sum (γ : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, γ (Int.natAbs ((t : ℤ) - s)) =
      n * γ 0 + 2 * ∑ l ∈ Finset.range n, ((n : ℝ) - (l + 1)) * γ (l + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow : ∑ t ∈ Finset.range n, γ (Int.natAbs ((t : ℤ) - n)) =
        ∑ l ∈ Finset.range n, γ (l + 1) := by
      rw [← Finset.sum_range_reflect (fun l => γ (l + 1)) n]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.1 ht
      congr 1
      omega
    have hcol : ∑ s ∈ Finset.range n, γ (Int.natAbs ((n : ℤ) - s)) =
        ∑ l ∈ Finset.range n, γ (l + 1) := by
      rw [← hrow]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      omega
    have hsplit : ∑ t ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        γ (Int.natAbs ((t : ℤ) - s)) =
        ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, γ (Int.natAbs ((t : ℤ) - s)) +
          ∑ t ∈ Finset.range n, γ (Int.natAbs ((t : ℤ) - n)) +
          ∑ s ∈ Finset.range n, γ (Int.natAbs ((n : ℤ) - s)) + γ 0 := by
      rw [Finset.sum_range_succ]
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib, sub_self, Int.natAbs_zero]
      ring
    rw [hsplit, ih, hrow, hcol, Finset.sum_range_succ (fun l => ((↑(n + 1) : ℝ) - (l + 1)) *
      γ (l + 1))]
    have e : ∀ l ∈ Finset.range n, ((↑(n + 1) : ℝ) - (l + 1)) * γ (l + 1) =
        ((n : ℝ) - (l + 1)) * γ (l + 1) + γ (l + 1) := by
      intro l _
      push_cast
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    push_cast
    ring

/-- Hansen, **(14.8)** (p. 453): for a covariance-stationary scalar process,
`var(Ȳ) = σ²/n + (2/n) Σ_{ℓ=1}^{n} (1 − ℓ/n) γ(ℓ)` (here `ℓ + 1` runs over `1, …, n`). -/
theorem eq_14_8 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h : IsCovStationary P X) {n : ℕ} (hn : 0 < n) :
    Var[sampleMean X n; P] = autocov P X 0 / n +
      2 / n * ∑ l ∈ Finset.range n, (1 - ((l : ℝ) + 1) / n) * autocov P X (l + 1) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hcov : ∀ t s : ℕ, cov[X t, X s; P] = autocov P X (Int.natAbs ((t : ℤ) - s)) := by
    intro t s
    have h1 := congrFun (congrFun (covstat_toeplitz h 0 (max t s + 1)) ⟨t, by omega⟩)
      ⟨s, by omega⟩
    simpa using h1
  have e : sampleMean X n = fun ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, X t ω := by
    funext ω
    simp [sampleMean]
  rw [e, variance_const_mul, variance_fun_sum' fun t _ => h.1 t]
  simp only [hcov]
  rw [varmean_double_sum (autocov P X) n]
  have hs : ∑ l ∈ Finset.range n, (1 - ((l : ℝ) + 1) / n) * autocov P X (l + 1) =
      (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, ((n : ℝ) - (l + 1)) * autocov P X (l + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  rw [hs]
  field_simp

/-! ### The ergodic theorem in mean square -/

/-- `(n⁻¹ Σ_{t<n} a_t)² ≤ n⁻¹ Σ_{t<n} a_t²` (Cauchy–Schwarz). -/
theorem varmean_sq_avg_le (a : ℕ → ℝ) (n : ℕ) :
    ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, a t) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, a t ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  have hn : (0 : ℝ) < n := by exact_mod_cast hpos
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := a)
  rw [Finset.card_range] at hcs
  rw [mul_pow, inv_pow]
  calc ((n : ℝ) ^ 2)⁻¹ * (∑ t ∈ Finset.range n, a t) ^ 2
      ≤ ((n : ℝ) ^ 2)⁻¹ * (n * ∑ t ∈ Finset.range n, a t ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, a t ^ 2 := by
        field_simp

/-- The mean-square ergodic theorem for a mean-zero process: if `W` is strictly stationary and
ergodic with `E W = 0` and `E W² < ∞`, then `E(W̄_n)² → 0`. -/
theorem varmean_tendsto_sq_zero {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ}
    (hWm : ∀ t, Measurable (W t)) (hWst : IsStrictlyStationary P W)
    (hWerg : IsErgodicProc P W) (hWL : MemLp (W 0) 2 P) (hW0 : ∫ ω, W 0 ω ∂P = 0) :
    Tendsto (fun n : ℕ => ∫ ω, ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, W t ω) ^ 2 ∂P) atTop
      (𝓝 0) := by
  have hWL' : ∀ t, MemLp (W t) 2 P := fun t => (stat_identDistrib hWm hWst t).memLp_iff.2 hWL
  set σ2 := ∫ ω, W 0 ω ^ 2 ∂P with hσ2
  set A : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, W t ω with hA
  set B : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, W t ω ^ 2 with hB
  have hAm : ∀ n, Measurable (A n) := fun n =>
    measurable_const.mul (Finset.measurable_fun_sum _ fun t _ => hWm t)
  have hAL : ∀ n, MemLp (A n) 2 P := fun n =>
    (memLp_finsetSum _ fun t _ => hWL' t).const_mul _
  have hBi : ∀ n, Integrable (B n) P := fun n =>
    (integrable_finsetSum _ fun t _ => (hWL' t).integrable_sq).const_mul _
  -- almost sure convergence of `A` and `L¹` convergence of `B`
  have hAae : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 0) := by
    filter_upwards [ergthm_ae hWm hWst hWerg (hWL.integrable one_le_two)] with ω hω
    rw [hW0] at hω
    exact hω.congr fun n => by simp [A, sampleMean]
  have hsqm : Measurable fun x : ℝ => x ^ 2 := measurable_id.pow_const 2
  have hBL1 : Tendsto (fun n => ∫ ω, |B n ω - σ2| ∂P) atTop (𝓝 0) := by
    have h := ergthm_L1 (fun t => hsqm.comp (hWm t)) (stat_comp hWm hWst hsqm)
      (erg_comp hWerg hsqm) hWL.integrable_sq
    exact h.congr fun n => by simp [B, sampleMean, ← hσ2]
  -- the bound `A² ≤ min(A², σ²) + |B − σ²|`
  have hpt : ∀ n ω, A n ω ^ 2 ≤ min (A n ω ^ 2) σ2 + |B n ω - σ2| := by
    intro n ω
    have hle : A n ω ^ 2 ≤ B n ω := varmean_sq_avg_le (fun t => W t ω) n
    rcases le_total (A n ω ^ 2) σ2 with h | h
    · rw [min_eq_left h]
      linarith [abs_nonneg (B n ω - σ2)]
    · rw [min_eq_right h]
      linarith [le_abs_self (B n ω - σ2)]
  have hmin : Tendsto (fun n => ∫ ω, min (A n ω ^ 2) σ2 ∂P) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ ω, min (0 ^ 2) σ2 ∂P := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [min_eq_left (integral_nonneg fun ω => sq_nonneg (W 0 ω)), integral_zero]
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => σ2)
      (fun n => (((hAm n).pow_const 2).min measurable_const).aestronglyMeasurable)
      (integrable_const σ2) (fun n => Eventually.of_forall fun ω => ?_) ?_
    · have hσ0 : 0 ≤ σ2 := integral_nonneg fun ω => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hσ0)]
      exact min_le_right _ _
    · filter_upwards [hAae] with ω hω
      exact ((hω.pow 2).min tendsto_const_nhds)
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun ω => sq_nonneg _
  have hmi : ∀ n, Integrable (fun ω => min (A n ω ^ 2) σ2) P := by
    intro n
    refine (hAL n).integrable_sq.mono'
      ((((hAm n).pow_const 2).min measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hσ0)]
    exact min_le_left _ _
  have hsum := hmin.add hBL1
  rw [add_zero] at hsum
  refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_) hsum
  have hB' : Integrable (fun ω => |B n ω - σ2|) P := ((hBi n).sub (integrable_const σ2)).abs
  calc ∫ ω, A n ω ^ 2 ∂P ≤ ∫ ω, (min (A n ω ^ 2) σ2 + |B n ω - σ2|) ∂P :=
        integral_mono (hAL n).integrable_sq ((hmi n).add hB') (hpt n)
    _ = _ := integral_add (hmi n) hB'

/-- The ergodic theorem in mean square (Hansen's proof of Theorem 14.9 under `var Y < ∞`,
p. 453; Hayashi's `→m.s.`, p. 89): if `Y` is strictly stationary and ergodic with `E Y² < ∞`
and `μ = E Y`, then `E(Ȳ_n − μ)² → 0`. -/
theorem varmean_tendsto_sq {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y)
    (hL : MemLp (Y 0) 2 P) :
    Tendsto (fun n => ∫ ω, (sampleMean Y n ω - ∫ ω, Y 0 ω ∂P) ^ 2 ∂P) atTop (𝓝 0) := by
  set μ := ∫ ω, Y 0 ω ∂P with hμ
  have hWm : ∀ t, Measurable fun ω => Y t ω - μ := fun t => (hY t).sub_const μ
  have hW0 : ∫ ω, Y 0 ω - μ ∂P = 0 := by
    rw [integral_sub (hL.integrable one_le_two) (integrable_const μ), integral_const]
    simp [hμ]
  have h := varmean_tendsto_sq_zero hWm (stat_comp hY hst (measurable_id.sub_const μ))
    (erg_comp herg (measurable_id.sub_const μ)) (hL.sub (memLp_const μ)) hW0
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [sampleMean, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  congr 1
  field_simp

/-! ### Theorem 14.7 -/

/-- `2|ab| ≤ δ a² + b²/δ` for `δ > 0`. -/
theorem varmean_two_abs_mul_le {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    2 * |a * b| ≤ δ * a ^ 2 + b ^ 2 / δ := by
  rw [abs_mul]
  have h : δ * a ^ 2 + b ^ 2 / δ - 2 * (|a| * |b|) = (δ * |a| - |b|) ^ 2 / δ := by
    field_simp
    nlinarith [sq_abs a, sq_abs b]
  have : 0 ≤ (δ * |a| - |b|) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
  linarith

/-- Hansen, **Theorem 14.7** (p. 451): if `Y_t ∈ ℝ` is strictly stationary, ergodic and
`E Y² < ∞`, then `lim_n (1/n) Σ_{ℓ=1}^n cov(Y_t, Y_{t+ℓ}) = 0` (here at `t = 0`, `ℓ + 1` running
over `1, …, n`). -/
theorem theorem_14_7 {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y)
    (hL : MemLp (Y 0) 2 P) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, cov[Y 0, Y (l + 1); P]) atTop
      (𝓝 0) := by
  set μ := ∫ ω, Y 0 ω ∂P with hμ
  set W : ℕ → Ω → ℝ := fun t ω => Y t ω - μ with hWdef
  have hWm : ∀ t, Measurable (W t) := fun t => (hY t).sub_const μ
  have hWst : IsStrictlyStationary P W := stat_comp hY hst (measurable_id.sub_const μ)
  have hWerg : IsErgodicProc P W := erg_comp herg (measurable_id.sub_const μ)
  have hWL : MemLp (W 0) 2 P := hL.sub (memLp_const μ)
  have hWL' : ∀ t, MemLp (W t) 2 P := fun t => (stat_identDistrib hWm hWst t).memLp_iff.2 hWL
  have hW0 : ∫ ω, W 0 ω ∂P = 0 := by
    simp only [hWdef]
    rw [integral_sub (hL.integrable one_le_two) (integrable_const μ), integral_const]
    simp [hμ]
  set σ2 := ∫ ω, W 0 ω ^ 2 ∂P with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun ω => sq_nonneg _
  -- the covariances as `E[W_0 W_{ℓ+1}]`
  have hcov : ∀ l, cov[Y 0, Y (l + 1); P] = ∫ ω, W 0 ω * W (l + 1) ω ∂P := by
    intro l
    have hm : ∫ ω, Y (l + 1) ω ∂P = μ := (stat_identDistrib hY hst (l + 1)).integral_eq
    rw [covariance, hm]
  set A' : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, W (l + 1) ω with hA'
  have hA'L : ∀ n, MemLp (A' n) 2 P := fun n =>
    (memLp_finsetSum _ fun t _ => hWL' (t + 1)).const_mul _
  have hc : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, cov[Y 0, Y (l + 1); P] =
      ∫ ω, W 0 ω * A' n ω ∂P := by
    intro n
    simp only [hcov, hA']
    rw [← integral_finsetSum (f := fun l ω => W 0 ω * W (l + 1) ω) _
      fun l _ => (hWL' 0).integrable_mul (hWL' (l + 1)), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  -- `E A'_n² = E A_n²` by stationarity, and `E A_n² → 0`
  have he := varmean_tendsto_sq_zero hWm hWst hWerg hWL hW0
  have hshift : ∀ n : ℕ, ∫ ω, A' n ω ^ 2 ∂P =
      ∫ ω, ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, W t ω) ^ 2 ∂P := by
    intro n
    set φ : (ℕ → ℝ) → ℝ := fun x => ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t) ^ 2 with hφ
    have hφm : Measurable φ :=
      (measurable_const.mul
        (Finset.measurable_fun_sum _ fun t _ => measurable_pi_apply t)).pow_const 2
    have hΦ := measurable_procPath hWm
    have h1 : ∫ ω, A' n ω ^ 2 ∂P = ∫ x, φ (tshift 1 x) ∂(procLaw P W) := by
      rw [procLaw, integral_map (f := fun x => φ (tshift 1 x)) hΦ.aemeasurable
        (hφm.comp (measurable_tshift 1)).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [hA', hφ, tshift_apply, procPath_apply, add_comm 1]
    have h2 : ∫ ω, ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, W t ω) ^ 2 ∂P = ∫ x, φ x ∂(procLaw P W) := by
      rw [procLaw, integral_map hΦ.aemeasurable hφm.aestronglyMeasurable]
      rfl
    rw [h1, h2, ← integral_map (f := φ) (measurable_tshift 1).aemeasurable
      hφm.aestronglyMeasurable,
      (measurePreserving_tshift hWm hWst 1).map_eq]
  -- the bound `|c_n| ≤ (δ σ² + E A'_n² / δ) / 2`
  have hbound : ∀ δ : ℝ, 0 < δ → ∀ n : ℕ,
      |∫ ω, W 0 ω * A' n ω ∂P| ≤ (δ * σ2 + (∫ ω, A' n ω ^ 2 ∂P) / δ) / 2 := by
    intro δ hδ n
    have hint : Integrable (fun ω => (δ * W 0 ω ^ 2 + A' n ω ^ 2 / δ) / 2) P :=
      ((hWL.integrable_sq.const_mul δ).add ((hA'L n).integrable_sq.div_const δ)).div_const 2
    calc |∫ ω, W 0 ω * A' n ω ∂P| ≤ ∫ ω, |W 0 ω * A' n ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (δ * W 0 ω ^ 2 + A' n ω ^ 2 / δ) / 2 ∂P := by
          refine integral_mono ((hWL.integrable_mul (hA'L n)).abs) hint fun ω => ?_
          have := varmean_two_abs_mul_le hδ (W 0 ω) (A' n ω)
          linarith
      _ = (δ * σ2 + (∫ ω, A' n ω ^ 2 ∂P) / δ) / 2 := by
          rw [integral_div, integral_add (hWL.integrable_sq.const_mul δ)
            ((hA'L n).integrable_sq.div_const δ), integral_const_mul, integral_div]
  -- conclusion
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (σ2 + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδσ : δ * σ2 < ε := by
    rw [hδdef, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have hev := (Metric.tendsto_atTop.1 he) (δ * ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero, hc n]
  refine (hbound δ hδ n).trans_lt ?_
  rw [hshift n]
  have h2 : (∫ ω, ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, W t ω) ^ 2 ∂P) / δ < ε / 2 := by
    rw [div_lt_iff₀ hδ]
    linarith
  linarith

end Econometrics.ErgodicStationary
