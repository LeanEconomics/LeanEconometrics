/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.PartialSums
import HAYUnitRoots.Proposition92
import HAYUnitRoots.DickeyFullerTrend
import LimitTheorems.BrownianMotion
import EMFAsymptotics.ContinuousMapping
import EMFAsymptotics.Modes
import HAYUnitRoots.LinearI1
import EMFErgodicStationary.LinearCLT
import Mathlib.Probability.Moments.Variance

/-!
# Stochastic integrals

Hansen, *Econometrics*, §16.8, pp. 558–560, Theorem 16.8 (p. 561) and the proof of Theorem 16.8
(p. 593): Definition 16.4 (the stochastic integral as the probability limit of left
Riemann–Stieltjes sums), Itô's integral `∫₀¹ W dW = ½(W(1)² − 1)`, the stochastic integrals of
the demeaned and detrended Brownian motion used on pp. 562–564, and the scalar cases of
Theorems 16.6 and 16.7 that the Dickey–Fuller theory uses.

Setting. Paths are elements of `C([0,1], ℝ)` evaluated off the unit interval through Hayashi's
`pathExt`; the standard Brownian motion `W` is the identity process under Meyn–Tweedie's
`wienerMeasure = gaussSeq.map levyPath` (Lévy–Ciesielski construction).

* Definition 16.4 (scalar): `sti_riemann` (the left Riemann–Stieltjes sum), `def_16_4` (the
  sums converge in probability to a given random variable).
* Theorem 16.8: `theorem_16_8`. Hansen's proof: the pathwise telescoping identity
  `2 Σ W_i ΔW_i = W(1)² − W(0)² − Σ (ΔW_i)²` (`sti_riemann_self`), `W(0) = 0` a.s., and the
  quadratic variation `Σ_{i<N} (ΔW_i)² → 1` in probability (`sti_qv_tendsto`). The increments are
  `N(0, 1/N)` and pairwise independent (Meyn–Tweedie's `indepFun_brownian_increment`), so the
  quadratic variation has mean `1` and variance at most `E Z⁴/N`; Chebyshev's inequality.
* The integrals `∫ W* dW`, `∫ W** dW` (pp. 562–564): `sti_riemann_lin` (any integrand
  `W − a − d r`), `sti_demean_int`, `sti_detrend_int`, and their identification with Hayashi's
  numerators `½(W^μ(1)² − W^μ(0)² − 1)`, `½(W^τ(1)² − W^τ(0)² − 1)` (`sti_demean_eq`,
  `sti_detrend_eq`).
* Theorem 16.6 (scalar, the basic application `X_n = S_n`, p. 559): `theorem_16_6`, jointly
  with the denominator `n⁻² Σ S_t²` in `theorem_16_6_joint`; `sti_incrSq` is the ergodic theorem
  for the squared increments. The general Theorem 16.6 (Kurtz–Protter weak convergence of
  stochastic integrals) is not formalised.
* Theorem 16.7 (scalar, linear process `Z = ψ(L)ε` with i.i.d. `ε`, Hayashi's Proposition 9.2):
  `theorem_16_7`, with `Λ = Σ_{j≥1} γ_j` and `ω² = Σ + 2Λ` in `theorem_16_7_lambda`. Hansen
  assumes the mixing conditions of Theorem 16.4 (not formalised).

Departures: scalar processes; the integrand of Definition 16.4 is a path functional (the
integrals Hansen needs are all of this form); Theorem 16.6 only for `X_n = S_n`; Theorem 16.7
for linear processes in i.i.d. innovations instead of mixing processes.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal

/-! ### Definition 16.4 -/

/-- The grid point `i/N`. -/
noncomputable def sti_grid (N i : ℕ) : ℝ := (i : ℝ) / N

/-- Hansen, p. 559: the left Riemann–Stieltjes sum `Σ_{i<N} X(i/N) (Z((i+1)/N) − Z(i/N))` of a
path `X` with respect to a path `Z`. -/
noncomputable def sti_riemann (N : ℕ) (X Z : C(unitInterval, ℝ)) : ℝ :=
  ∑ i ∈ range N, pathExt X (sti_grid N i) *
    (pathExt Z (sti_grid N (i + 1)) - pathExt Z (sti_grid N i))

/-- The realised quadratic variation `Σ_{i<N} (Z((i+1)/N) − Z(i/N))²`. -/
noncomputable def sti_qv (N : ℕ) (Z : C(unitInterval, ℝ)) : ℝ :=
  ∑ i ∈ range N, (pathExt Z (sti_grid N (i + 1)) - pathExt Z (sti_grid N i)) ^ 2

/-- Hansen, **Definition 16.4** (p. 559), scalar case: the stochastic integral `∫₀¹ X dZ` of the
random path `X` with respect to the random path `Z` (both functions of the outcome `ω` under `μ`)
equals the random variable `I` when the left Riemann–Stieltjes sums converge in probability to
`I`, `∫₀¹ X dZ = plim_{N→∞} Σ_{i<N} X(i/N)(Z((i+1)/N) − Z(i/N))`. -/
def def_16_4 {E : Type*} [MeasurableSpace E] (μ : Measure E) (X Z : E → C(unitInterval, ℝ))
    (I : E → ℝ) : Prop :=
  TendstoInMeasure μ (fun (N : ℕ) ω => sti_riemann N (X ω) (Z ω)) atTop I

/-- Itô's integral `½(W(1)² − 1)` as a function of the path. -/
noncomputable def sti_ito (f : C(unitInterval, ℝ)) : ℝ := (f 1 ^ 2 - 1) / 2

/-- The stochastic integral of `W − a − d·r` with respect to `W` (pp. 562–564):
`½(W(1)² − 1) − a W(1) − d (W(1) − ∫₀¹ W)`. -/
noncomputable def sti_itoLin (a d : ℝ) (f : C(unitInterval, ℝ)) : ℝ :=
  sti_ito f - a * f 1 - d * (f 1 - wInt f)

/-! ### Pathwise algebra -/

/-- The grid points lie in `[0,1]`. -/
theorem sti_grid_mem {N i : ℕ} (hi : i ≤ N) : sti_grid N i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sti_grid
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact ⟨by positivity, (div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hi)⟩

/-- `pathExt f 1 = f(1)`. -/
theorem sti_pathExt_one (f : C(unitInterval, ℝ)) : pathExt f 1 = f 1 := by
  simpa using pathExt_coe f 1

/-- `pathExt f 0 = f(0)`. -/
theorem sti_pathExt_zero (f : C(unitInterval, ℝ)) : pathExt f 0 = f 0 := by
  simpa using pathExt_coe f 0

/-- The last grid point is `1`. -/
theorem sti_grid_self {N : ℕ} (hN : 0 < N) : sti_grid N N = 1 := by
  unfold sti_grid
  exact div_self (by exact_mod_cast hN.ne')

/-- The first grid point is `0`. -/
theorem sti_grid_zero (N : ℕ) : sti_grid N 0 = 0 := by
  simp [sti_grid]

/-- Hansen, p. 593: the telescoping identity
`2 Σ_{i<N} W(i/N)(W((i+1)/N) − W(i/N)) = W(1)² − W(0)² − Σ_{i<N} (W((i+1)/N) − W(i/N))²`. -/
theorem sti_riemann_self {N : ℕ} (hN : 0 < N) (f : C(unitInterval, ℝ)) :
    2 * sti_riemann N f f = f 1 ^ 2 - f 0 ^ 2 - sti_qv N f := by
  have h := Finset.sum_range_sub (fun i => pathExt f (sti_grid N i) ^ 2) N
  simp only [sti_grid_self hN, sti_grid_zero, sti_pathExt_one, sti_pathExt_zero] at h
  rw [← h]
  unfold sti_riemann sti_qv
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Summation by parts: `Σ_{i<N} i (a_{i+1} − a_i) = N a_N − Σ_{i<N} a_{i+1}`. -/
theorem sti_abel (a : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range N, (i : ℝ) * (a (i + 1) - a i) = N * a N - ∑ i ∈ range N, a (i + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The Riemann sum of the deterministic integrand `r`:
`Σ_{i<N} (i/N)(a_{i+1} − a_i) = a_N − N⁻¹ Σ_{i<N} a_{i+1}`. -/
theorem sti_lin_sum {N : ℕ} (hN : 0 < N) (a : ℕ → ℝ) :
    ∑ i ∈ range N, sti_grid N i * (a (i + 1) - a i) =
      a N - (1 / (N : ℝ)) * ∑ i ∈ range N, a (i + 1) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h : ∑ i ∈ range N, sti_grid N i * (a (i + 1) - a i) =
      (1 / (N : ℝ)) * ∑ i ∈ range N, (i : ℝ) * (a (i + 1) - a i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold sti_grid; ring
  rw [h, sti_abel]
  field_simp

/-- Left Riemann sums of a continuous path converge:
`N⁻¹ Σ_{k<N} f(k/N) → ∫₀¹ f`. -/
theorem sti_left_sum_tendsto (f : C(unitInterval, ℝ)) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ k ∈ range N, pathExt f (sti_grid N k)) atTop
      (𝓝 (wInt f)) := by
  have hU : UniformContinuousOn (pathExt f) (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuous_pathExt f).continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδU⟩ := Metric.uniformContinuousOn_iff.1 hU (ε / 2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n + 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hNδ : 1 / (N : ℝ) < δ := by
    refine lt_of_le_of_lt ?_ hn
    gcongr
    exact_mod_cast hN
  have hb := psum_riemann_bound (continuous_pathExt f) hNpos
    (fun k => pathExt f (sti_grid N k)) (fun _ => ε / 2) fun k hk r hr => by
      have hk1 : k ≤ N := hk.le
      have hgm := sti_grid_mem hk1
      have hr0 : r ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨le_trans hgm.1 hr.1, hr.2.trans ?_⟩
        rw [div_le_one hNr]
        exact_mod_cast hk
      have hd : dist r (sti_grid N k) < δ := by
        have h1 : (k : ℝ) / N ≤ r := hr.1
        have h2 : r ≤ ((k : ℝ) + 1) / N := hr.2
        have h3 : ((k : ℝ) + 1) / N = k / N + 1 / N := by ring
        rw [Real.dist_eq, sti_grid, abs_of_nonneg (by linarith)]
        linarith
      have := hδU r hr0 _ hgm hd
      rw [Real.dist_eq] at this
      exact this.le
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt hb ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (1 / (N : ℝ)) * ((N : ℝ) * (ε / 2)) = ε / 2 := by field_simp
  linarith

/-- Right Riemann sums of a continuous path converge:
`N⁻¹ Σ_{k<N} f((k+1)/N) → ∫₀¹ f`. -/
theorem sti_right_sum_tendsto (f : C(unitInterval, ℝ)) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ k ∈ range N, pathExt f (sti_grid N (k + 1)))
      atTop (𝓝 (wInt f)) := by
  have h1 : Tendsto (fun N : ℕ => (1 / (N : ℝ)) * (f 1 - f 0)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat).mul_const (f 1 - f 0)
  have h2 := (sti_left_sum_tendsto f).add h1
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := Finset.sum_range_sub (fun i => pathExt f (sti_grid N i)) N
  simp only [sti_grid_self hN, sti_grid_zero, sti_pathExt_one, sti_pathExt_zero] at h
  rw [← h, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The quadratic variation of Brownian motion -/

/-- On the Lévy–Ciesielski space, the extended path is Brownian motion at the projected time. -/
theorem sti_pathExt_levyPath (ω : ℕ → ℝ) (r : ℝ) :
    pathExt (levyPath ω) r = brownian (Set.projIcc 0 1 zero_le_one r) ω := rfl

/-- The grid increment `B((i+1)/N) − B(i/N)` of the Lévy–Ciesielski Brownian motion. -/
noncomputable def sti_incr (N i : ℕ) (ω : ℕ → ℝ) : ℝ :=
  pathExt (levyPath ω) (sti_grid N (i + 1)) - pathExt (levyPath ω) (sti_grid N i)

/-- The grid increments are measurable. -/
theorem measurable_sti_incr (N i : ℕ) : Measurable (sti_incr N i) := by
  unfold sti_incr
  simp only [sti_pathExt_levyPath]
  exact (measurable_brownian _).sub (measurable_brownian _)

/-- `E X² = v` for `X ∼ N(0, v)`. -/
theorem sti_gauss_sq (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have hv := variance_of_integral_eq_zero (μ := gaussianReal 0 v) (X := id) aemeasurable_id
    (by simp [integral_id_gaussianReal])
  rw [variance_id_gaussianReal] at hv
  simpa using hv.symm

/-- `E X⁴ = v² E Z⁴` for `X ∼ N(0, v)` and `Z ∼ N(0, 1)` (scaling). -/
theorem sti_gauss_four (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal 0 v = (v : ℝ) ^ 2 * ∫ x, x ^ 4 ∂gaussianReal 0 1 := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(v : ℝ))
  have h' : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => √(v : ℝ) * x) := by
    rw [h, mul_zero]
    congr 1
    apply NNReal.eq
    simp
  rw [h', integral_map (by fun_prop) (by fun_prop)]
  have h4 : ∀ x : ℝ, (√(v : ℝ) * x) ^ 4 = (v : ℝ) ^ 2 * x ^ 4 := fun x => by
    rw [mul_pow, show √(v : ℝ) ^ 4 = (√(v : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt v.coe_nonneg]
  simp_rw [h4]
  exact integral_const_mul _ _

/-- `x ↦ x⁴` is integrable under `N(0, v)`. -/
theorem sti_integrable_four (v : ℝ≥0) : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
  have hm : MemLp id ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 v) := by
    exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := v) 4
  refine (hm.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun x => ?_)
  simp only [id, Real.norm_eq_abs]
  rw [← abs_pow, abs_of_nonneg (by positivity)]

/-- The grid increments are `N(0, 1/N)`. -/
theorem sti_map_incr {N i : ℕ} (hi : i < N) :
    gaussSeq.map (sti_incr N i) = gaussianReal 0 (1 / (N : ℝ)).toNNReal := by
  have h := gaussSeq_map_brownian_sub (Set.projIcc 0 1 zero_le_one (sti_grid N i))
    (Set.projIcc 0 1 zero_le_one (sti_grid N (i + 1)))
  have e : sti_incr N i = fun ω => brownian (Set.projIcc 0 1 zero_le_one (sti_grid N (i + 1))) ω
      - brownian (Set.projIcc 0 1 zero_le_one (sti_grid N i)) ω := rfl
  rw [e, h]
  have e1 : ((Set.projIcc 0 1 zero_le_one (sti_grid N (i + 1)) : unitInterval) : ℝ) =
      sti_grid N (i + 1) := by rw [Set.projIcc_of_mem _ (sti_grid_mem hi)]
  have e0 : ((Set.projIcc 0 1 zero_le_one (sti_grid N i) : unitInterval) : ℝ) =
      sti_grid N i := by rw [Set.projIcc_of_mem _ (sti_grid_mem hi.le)]
  rw [e1, e0]
  congr 2
  unfold sti_grid
  push_cast
  rw [show ((i : ℝ) + 1) / N - i / N = 1 / N by ring, abs_of_nonneg (by positivity)]

/-- The moments of the squared grid increments: `E (ΔB_i)² = 1/N`,
`E (ΔB_i)⁴ = N⁻² E Z⁴`, with the integrability needed for Chebyshev's inequality. -/
theorem sti_incr_moments {N i : ℕ} (hi : i < N) :
    Integrable (fun ω => sti_incr N i ω ^ 2) gaussSeq ∧
      ∫ ω, sti_incr N i ω ^ 2 ∂gaussSeq = 1 / (N : ℝ) ∧
      MemLp (fun ω => sti_incr N i ω ^ 2) 2 gaussSeq ∧
      ∫ ω, (sti_incr N i ω ^ 2) ^ 2 ∂gaussSeq =
        (1 / (N : ℝ)) ^ 2 * ∫ x, x ^ 4 ∂gaussianReal 0 1 := by
  have hm := measurable_sti_incr N i
  have hmap := sti_map_incr hi
  have hv : (((1 / (N : ℝ)).toNNReal : ℝ≥0) : ℝ) = 1 / (N : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hint2 : Integrable (fun ω => sti_incr N i ω ^ 2) gaussSeq := by
    have h := (integrable_map_measure (g := fun x : ℝ => x ^ 2) (by fun_prop)
      hm.aemeasurable).1 (by rw [hmap]; exact (memLp_id_gaussianReal 2).integrable_sq)
    exact h
  have e4 : (fun ω => (sti_incr N i ω ^ 2) ^ 2) = (fun x : ℝ => x ^ 4) ∘ sti_incr N i := by
    funext ω
    simp only [Function.comp_apply]
    ring
  have hint4 : Integrable (fun ω => (sti_incr N i ω ^ 2) ^ 2) gaussSeq := by
    rw [e4]
    exact (integrable_map_measure (by fun_prop) hm.aemeasurable).1
      (by rw [hmap]; exact sti_integrable_four _)
  refine ⟨hint2, ?_, (memLp_two_iff_integrable_sq (hm.pow_const 2).aestronglyMeasurable).2
    hint4, ?_⟩
  · calc ∫ ω, sti_incr N i ω ^ 2 ∂gaussSeq
          = ∫ x, x ^ 2 ∂(gaussSeq.map (sti_incr N i)) :=
            (integral_map hm.aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)).symm
      _ = 1 / (N : ℝ) := by rw [hmap, sti_gauss_sq, hv]
  · calc ∫ ω, (sti_incr N i ω ^ 2) ^ 2 ∂gaussSeq
          = ∫ x, x ^ 4 ∂(gaussSeq.map (sti_incr N i)) := by
            rw [integral_map hm.aemeasurable (by fun_prop)]
            exact integral_congr_ae (ae_of_all _ fun ω => by ring)
      _ = (1 / (N : ℝ)) ^ 2 * ∫ x, x ^ 4 ∂gaussianReal 0 1 := by
            rw [hmap, sti_gauss_four, hv]

/-- Distinct squared grid increments are independent (Meyn–Tweedie's
`indepFun_brownian_increment`: an increment is independent of the earlier values). -/
theorem sti_incr_indep (N : ℕ) {i j : ℕ} (hij : i < j) :
    IndepFun (fun ω => sti_incr N i ω ^ 2) (fun ω => sti_incr N j ω ^ 2) gaussSeq := by
  set p : ℕ → unitInterval := fun k => Set.projIcc 0 1 zero_le_one (sti_grid N k) with hp
  have hmono : ∀ a b : ℕ, a ≤ b → p a ≤ p b := fun a b hab => by
    refine Set.monotone_projIcc zero_le_one ?_
    unfold sti_grid
    exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (Nat.cast_nonneg _)
  have h := indepFun_brownian_increment (r := ![p i, p (i + 1)]) (s := p j) (t := p (j + 1))
    (fun k => by
      fin_cases k
      · exact hmono _ _ hij.le
      · exact hmono _ _ hij)
    (hmono _ _ (Nat.le_succ j))
  have h2 := h.comp (φ := fun x : ℝ => x ^ 2) (ψ := fun v : Fin 2 → ℝ => (v 1 - v 0) ^ 2)
    (measurable_id.pow_const 2) (by fun_prop)
  have ei : (fun ω => sti_incr N i ω ^ 2) = (fun v : Fin 2 → ℝ => (v 1 - v 0) ^ 2) ∘
      (fun ω k => brownian (![p i, p (i + 1)] k) ω) := by
    funext ω
    simp [sti_incr, sti_pathExt_levyPath, hp]
  have ej : (fun ω => sti_incr N j ω ^ 2) = (fun x : ℝ => x ^ 2) ∘
      (fun ω => brownian (p (j + 1)) ω - brownian (p j) ω) := by
    funext ω
    simp [sti_incr, sti_pathExt_levyPath, hp]
  rw [ei, ej]
  exact h2.symm

/-- The quadratic variation of the Lévy–Ciesielski Brownian motion: `Σ_{i<N} (ΔB_i)² → 1` in
probability (mean `1`, variance at most `E Z⁴ / N`, Chebyshev). -/
theorem sti_qv_gaussSeq_tendsto :
    TendstoInMeasure gaussSeq (fun (N : ℕ) ω => sti_qv N (levyPath ω)) atTop (fun _ => 1) := by
  have := isProbabilityMeasure_gaussSeq
  set g4 := ∫ x, x ^ 4 ∂gaussianReal 0 1 with hg4
  have hg4nn : 0 ≤ g4 := integral_nonneg fun x => by positivity
  rw [tendstoInMeasure_iff_norm]
  intro c hc
  have hup : Tendsto (fun N : ℕ => ENNReal.ofReal (g4 * (1 / (N : ℝ)) / c ^ 2)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := (tendsto_one_div_atTop_nhds_zero_nat.const_mul g4).div_const (c ^ 2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => sti_incr N i ω ^ 2 with hX
  have hmem : ∀ i ∈ range N, MemLp (X i) 2 gaussSeq := fun i hi =>
    (sti_incr_moments (mem_range.1 hi)).2.2.1
  have hQe : (fun ω => sti_qv N (levyPath ω)) = ∑ i ∈ range N, X i := by
    funext ω
    rw [Finset.sum_apply]
    rfl
  have hQ : MemLp (∑ i ∈ range N, X i) 2 gaussSeq := memLp_finsetSum' _ hmem
  have hEQ : ∫ ω, (∑ i ∈ range N, X i) ω ∂gaussSeq = 1 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i hi => (sti_incr_moments (mem_range.1 hi)).1]
    rw [Finset.sum_congr rfl fun i hi => (sti_incr_moments (mem_range.1 hi)).2.1,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hpair : Set.Pairwise (↑(range N)) fun i j => X i ⟂ᵢ[gaussSeq] X j := by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact sti_incr_indep N h
    · exact (sti_incr_indep N h).symm
  have hVar : variance (∑ i ∈ range N, X i) gaussSeq ≤ g4 * (1 / (N : ℝ)) := by
    rw [IndepFun.variance_sum hmem hpair]
    calc ∑ i ∈ range N, variance (X i) gaussSeq
        ≤ ∑ _i ∈ range N, (1 / (N : ℝ)) ^ 2 * g4 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h := variance_le_expectation_sq (μ := gaussSeq)
            (hmem i hi).aestronglyMeasurable
          simp only [Pi.pow_apply] at h
          exact h.trans_eq (sti_incr_moments (mem_range.1 hi)).2.2.2
      _ = g4 * (1 / (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  have hcheb := meas_ge_le_variance_div_sq hQ hc
  rw [hEQ] at hcheb
  refine (measure_mono fun ω hω => ?_).trans (hcheb.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right hVar (sq_nonneg c))))
  have hω' : c ≤ ‖sti_qv N (levyPath ω) - 1‖ := hω
  have hval : (∑ i ∈ range N, X i) ω = sti_qv N (levyPath ω) := by rw [← hQe]
  change c ≤ |(∑ i ∈ range N, X i) ω - 1|
  rw [hval, ← Real.norm_eq_abs]
  exact hω'

/-- **The quadratic variation of Brownian motion** (Hansen, p. 593):
`Σ_{i<N} (W((i+1)/N) − W(i/N))² → 1` in probability under Wiener measure. -/
theorem sti_qv_tendsto [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    TendstoInMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) (fun (N : ℕ) f => sti_qv N f)
      atTop (fun _ => 1) := by
  have h := sti_qv_gaussSeq_tendsto
  intro ε hε
  have hc : ∀ N : ℕ, Continuous (sti_qv N) := fun N => by
    unfold sti_qv
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_pathExt_uncurry.comp (continuous_id.prodMk continuous_const)).sub
        (continuous_pathExt_uncurry.comp (continuous_id.prodMk continuous_const))).pow 2
  refine (h ε hε).congr fun N => ?_
  rw [wienerMeasure, Measure.map_apply measurable_levyPath
    (isClosed_le continuous_const ((hc N).edist continuous_const)).measurableSet]
  rfl

/-! ### Theorem 16.8 -/

/-- Hansen, **Theorem 16.8** (Itô's integral, p. 561; proof p. 593): under Wiener measure the
stochastic integral of Definition 16.4 exists and `∫₀¹ W dW = ½(W(1)² − 1)`: the left
Riemann–Stieltjes sums `Σ_{i<N} W(i/N)(W((i+1)/N) − W(i/N))` converge in probability to
`½(W(1)² − 1)`. -/
theorem theorem_16_8 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    def_16_4 (wienerMeasure : Measure C(unitInterval, ℝ)) id id sti_ito := by
  unfold def_16_4
  have hq : TendstoInMeasure (wienerMeasure : Measure C(unitInterval, ℝ))
      (fun (N : ℕ) f => sti_qv N f) atTop (fun _ => 1) := sti_qv_tendsto
  rw [tendstoInMeasure_iff_norm] at hq ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hq ε hε)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  refine measure_mono_ae ?_
  filter_upwards [def_9_3_zero] with f hf0 hf
  have hf' : ε ≤ ‖sti_riemann N f f - sti_ito f‖ := hf
  change ε ≤ ‖sti_qv N f - 1‖
  have h2 := sti_riemann_self hN f
  rw [hf0] at h2
  have e : sti_riemann N f f - sti_ito f = (1 - sti_qv N f) / 2 := by
    unfold sti_ito
    linarith
  rw [e, Real.norm_eq_abs, abs_div, abs_two, abs_sub_comm] at hf'
  rw [Real.norm_eq_abs]
  linarith [abs_nonneg (sti_qv N f - 1)]

/-! ### Integrands `W − a − d r`: the demeaned and detrended Brownian motion -/

/-- Pathwise, for an integrand `X(r) = f(r) − a − d r`,
`Σ X(i/N) ΔW_i = Σ W(i/N) ΔW_i − a (W(1) − W(0)) − d (W(1) − N⁻¹ Σ_{i<N} W((i+1)/N))`. -/
theorem sti_riemann_lin_eq {N : ℕ} (hN : 0 < N) {X f : C(unitInterval, ℝ)} {a d : ℝ}
    (hX : ∀ r ∈ Set.Icc (0 : ℝ) 1, pathExt X r = pathExt f r - a - d * r) :
    sti_riemann N X f = sti_riemann N f f - a * (f 1 - f 0) -
      d * (f 1 - (1 / (N : ℝ)) * ∑ i ∈ range N, pathExt f (sti_grid N (i + 1))) := by
  have hs := sti_lin_sum hN (fun i => pathExt f (sti_grid N i))
  have ht := Finset.sum_range_sub (fun i => pathExt f (sti_grid N i)) N
  simp only [sti_grid_self hN, sti_grid_zero, sti_pathExt_one, sti_pathExt_zero] at hs ht
  rw [← hs, ← ht]
  unfold sti_riemann
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hX _ (sti_grid_mem (Finset.mem_range.1 hi).le)]
  ring

/-- Hansen, pp. 562–564: for an integrand `X = W − a − d·r` whose coefficients `a, d` are
functionals of the path, `d` measurable (e.g. `∫₀¹ W`, or Hayashi's detrending coefficients), the
stochastic integral exists and
`∫₀¹ (W − a − d r) dW = ½(W(1)² − 1) − a W(1) − d (W(1) − ∫₀¹ W)`. The deterministic part is
summation by parts and the convergence of Riemann sums, `Σ (i/N) ΔW_i → W(1) − ∫₀¹ W`
pathwise. -/
theorem sti_riemann_lin [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    {X : C(unitInterval, ℝ) → C(unitInterval, ℝ)} {a d : C(unitInterval, ℝ) → ℝ}
    (hd : Measurable d)
    (hX : ∀ f, ∀ r ∈ Set.Icc (0 : ℝ) 1, pathExt (X f) r = pathExt f r - a f - d f * r) :
    def_16_4 (wienerMeasure : Measure C(unitInterval, ℝ)) X id
      (fun f => sti_itoLin (a f) (d f) f) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  unfold def_16_4
  set c : ℕ → C(unitInterval, ℝ) → ℝ := fun N f =>
    f 1 - (1 / (N : ℝ)) * ∑ i ∈ range N, pathExt f (sti_grid N (i + 1)) with hc
  have hcc : ∀ N, Continuous (c N) := fun N => by
    simp only [hc]
    exact (continuous_eval_const 1).sub (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_pathExt_uncurry.comp (continuous_id.prodMk continuous_const)))
  have h0 : def_16_4 (wienerMeasure : Measure C(unitInterval, ℝ)) id id sti_ito := theorem_16_8
  have h1 := modes_tendstoInMeasure_iff_sub.1 h0
  have h2 : TendstoInMeasure (wienerMeasure : Measure C(unitInterval, ℝ))
      (fun (N : ℕ) f => -(d f * (c N f - (f 1 - wInt f)))) atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun N => ?_) (ae_of_all _ fun f => ?_)
    · exact (hd.mul ((hcc N).measurable.sub ((continuous_eval_const 1).measurable.sub
        continuous_wInt.measurable))).neg.aestronglyMeasurable
    · have hlim : Tendsto (fun N => c N f) atTop (𝓝 (f 1 - wInt f)) :=
        (sti_right_sum_tendsto f).const_sub (f 1)
      rw [show (0 : ℝ) = -(d f * ((f 1 - wInt f) - (f 1 - wInt f))) by ring]
      exact ((hlim.sub_const (f 1 - wInt f)).const_mul (d f)).neg
  have h3 := cmt_plim_add h1 h2
  rw [add_zero] at h3
  refine modes_tendstoInMeasure_iff_sub.2 (h3.congr' ?_ (ae_of_all _ fun _ => rfl))
  filter_upwards [eventually_gt_atTop 0] with N hN
  filter_upwards [def_9_3_zero] with f hf0
  simp only [id]
  rw [sti_riemann_lin_eq hN (hX f), hf0]
  simp only [hc, sti_itoLin]
  ring

/-- Hansen, p. 562: the stochastic integral of the demeaned Brownian motion
`W*(r) = W(r) − ∫₀¹ W`: `∫₀¹ W* dW = ½(W(1)² − 1) − W(1) ∫₀¹ W`. -/
theorem sti_demean_int [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    def_16_4 (wienerMeasure : Measure C(unitInterval, ℝ)) demeanPath id
      (fun f => sti_itoLin (wInt f) 0 f) :=
  sti_riemann_lin (a := wInt) measurable_const fun f r _ => by
    rw [pathExt_demeanPath]
    ring

/-- The detrending intercept `a = 4∫W − 6∫rW` is a continuous functional of the path. -/
theorem sti_continuous_detrendA : Continuous detrendA := by
  unfold detrendA
  exact (continuous_const.mul continuous_wInt).sub (continuous_const.mul continuous_wLinInt)

/-- The detrending slope `d = −6∫W + 12∫rW` is a continuous functional of the path. -/
theorem sti_continuous_detrendD : Continuous detrendD := by
  unfold detrendD
  exact (continuous_const.mul continuous_wInt).add (continuous_const.mul continuous_wLinInt)

/-- Hansen, p. 563: the stochastic integral of the detrended Brownian motion
`W**(r) = W(r) − a − d r` (Hayashi's `detrendPath`, the residual of the projection of `W` on
`(1, r)`): `∫₀¹ W** dW = ½(W(1)² − 1) − a W(1) − d (W(1) − ∫₀¹ W)`. -/
theorem sti_detrend_int [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    def_16_4 (wienerMeasure : Measure C(unitInterval, ℝ)) detrendPath id
      (fun f => sti_itoLin (detrendA f) (detrendD f) f) :=
  sti_riemann_lin sti_continuous_detrendD.measurable fun f _ hr => pathExt_detrendPath f hr

/-- The integral `∫₀¹ W* dW` is Hayashi's numerator `½([W^μ(1)]² − [W^μ(0)]² − 1)` of (9.3.13),
almost surely (`W(0) = 0`). -/
theorem sti_demean_eq [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), sti_itoLin (wInt f) 0 f =
      1 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1) := by
  filter_upwards [def_9_3_zero] with f hf0
  simp only [sti_itoLin, sti_ito, demeanPath_apply, hf0]
  ring

/-- The integral `∫₀¹ W** dW` is Hayashi's numerator `½([W^τ(1)]² − [W^τ(0)]² − 1)` of (9.3.19),
almost surely (`W(0) = 0` and `∫₀¹ W = a + d/2`). -/
theorem sti_detrend_eq [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)] :
    ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)),
      sti_itoLin (detrendA f) (detrendD f) f =
        1 / 2 * (detrendPath f 1 ^ 2 - detrendPath f 0 ^ 2 - 1) := by
  filter_upwards [def_9_3_zero] with f hf0
  simp only [sti_itoLin, sti_ito, detrendPath_apply, hf0, Set.Icc.coe_one, Set.Icc.coe_zero]
  rw [wInt_eq_detrendA_add]
  ring

/-! ### Theorem 16.6: the random-walk application -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The ergodic theorem for the squared increments: for `Y_k = Y_0 + e_0 + ⋯ + e_{k−1}` with
`e` strictly stationary, ergodic and square integrable, `T⁻¹ Σ_{k<T} (ΔY_k)² → E e_0²` in
probability (F5's `ergthm_comp`). -/
theorem sti_incrSq [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : ∀ k, Measurable (e k))
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    {Y : ℕ → Ω → ℝ} (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ range k, e i ω) :
    TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => Y k ω)) atTop
      (fun _ => ∫ ω, e 0 ω ^ 2 ∂P) := by
  have h := (ergthm_comp he hst herg (f := fun x : ℝ => x ^ 2) (measurable_id.pow_const 2)
    hL.integrable_sq).2
  refine h.congr_left fun T => ae_of_all _ fun ω => ?_
  simp only [sampleMean, incrSq, smul_eq_mul, one_div]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [hY (k + 1), hY k, sum_range_succ]
  ring

/-- Hansen, p. 559, the basic application of **Theorem 16.6** jointly with the denominator of
§16.9 (scalar): for `S_k = e_0 + ⋯ + e_{k−1}` with `(e_t, ℱ_t)` a strictly stationary and ergodic
martingale difference sequence, `σ² = E e_t² ∈ (0, ∞)`,
`(n⁻² Σ_{k<n} S_k², n⁻¹ Σ_{k<n} S_k e_k) →d (σ² ∫₀¹ W², σ² ∫₀¹ W dW)` with
`∫₀¹ W dW = ½(W(1)² − 1)` (Theorem 16.8). The proof is the exact identity
`n⁻¹ Σ S_k e_k = ½(S_n²/n − n⁻¹ Σ e_k²)`, the FCLT (`theorem_16_1`), the ergodic theorem for
`e_k²` and Slutsky (Hayashi's `prop_9_2_of_fclt`). -/
theorem theorem_16_6_joint [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      ((1 / (n : ℝ) ^ 2) * ∑ k ∈ range n, (∑ i ∈ range k, e i ω) ^ 2,
        (1 / (n : ℝ)) * ∑ k ∈ range n, (∑ i ∈ range k, e i ω) * e k ω)) atTop
      (fun f => ((∫ ω, e 0 ω ^ 2 ∂P) * wSqInt f, (∫ ω, e 0 ω ^ 2 ∂P) * sti_ito f))
      (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hgm : ∀ k, Measurable (e k) := fun k =>
    (hmds.1 k).measurable.mono (ℱ.le (k + 1)) le_rfl
  have hSm : ∀ k, Measurable fun ω => ∑ i ∈ range k, e i ω := fun k =>
    Finset.measurable_sum _ fun i _ => hgm i
  have hF := theorem_16_1 hmds hst herg hL hσ
  have hq := sti_incrSq hgm hst herg hL (Y := fun k ω => ∑ i ∈ range k, e i ω)
    (fun k ω => by simp)
  have h := (prop_9_2_of_fclt hSm _ _ hF hq).continuous_comp
    (g := fun x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => (x.1, x.2.1)) (by fun_prop)
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun f => ?_)
  · simp only [Function.comp_apply, prop92Stats, urSq]
    refine Prod.ext rfl ?_
    simp only [urCross]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [sum_range_succ]
    ring
  · simp only [Function.comp_apply, prop92Limit, Real.sq_sqrt hσ.le, sti_ito]
    refine Prod.ext rfl ?_
    simp only
    ring

/-- Hansen, p. 559, the basic application of **Theorem 16.6** (scalar): for the random walk
`S_k = e_0 + ⋯ + e_{k−1}` of a strictly stationary and ergodic martingale difference sequence
with `σ² = E e_t² ∈ (0, ∞)`, `n⁻¹ Σ_{k<n} S_k e_k →d ∫₀¹ B dB = σ² ∫₀¹ W dW = σ²(W(1)² − 1)/2`.
The general Theorem 16.6 (Kurtz–Protter weak convergence of stochastic integrals) is not
formalised. -/
theorem theorem_16_6 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      (1 / (n : ℝ)) * ∑ k ∈ range n, (∑ i ∈ range k, e i ω) * e k ω) atTop
      (fun f => (∫ ω, e 0 ω ^ 2 ∂P) * sti_ito f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  exact (theorem_16_6_joint hmds hst herg hL hσ).continuous_comp continuous_snd

/-! ### Theorem 16.7: serially correlated increments -/

/-- Hansen, **Theorem 16.7** (p. 559; proof p. 592), scalar, for a linear process: let
`Z_t = Σ_j ψ_j ε_{t−j}` with one-summable `ψ` and i.i.d. white noise `ε`, `σ² = E ε_t² > 0`, and
`S_k = Z_1 + ⋯ + Z_k`. Then `n⁻¹ Σ_{k<n} S_k Z_{k+1} →d ω² ∫₀¹ W dW + Λ` with the long-run
variance `ω² = ψ(1)²σ²` and `Λ = (ω² − Σ)/2`, `Σ = E Z_t²`; `theorem_16_7_lambda` identifies
`Λ = Σ_{j ≥ 1} E[Z_{t−j} Z_t]`, so `ω² = Σ + 2Λ`. The proof is the identity
`n⁻¹ Σ S_k Z_{k+1} = ½(S_n²/n − n⁻¹ Σ Z_k²)` and Hayashi's Proposition 9.2(b) (`prop_9_2`).
Hansen assumes the mixing conditions of Theorem 16.4; the linear-process case is formalised. -/
theorem theorem_16_7 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => (1 / (n : ℝ)) * ∑ k ∈ range n,
        (∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω) * asFilt ψ ε ((k : ℤ) + 1) ω) atTop
      (fun f => (psiOne ψ * √(∫ ω, ε 0 ω ^ 2 ∂P)) ^ 2 * sti_ito f +
        ((psiOne ψ * √(∫ ω, ε 0 ω ^ 2 ∂P)) ^ 2 - ∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P) / 2)
      (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have h := (prop_9_2 hε hind hid hwn hσ hψ
    (ξ := fun k ω => ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω)
    (Finset.measurable_sum _ fun s _ => li1_measurable_asFilt hε ψ _)
    (fun t ω => by simp)).continuous_comp
    (g := fun x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => x.2.1) (by fun_prop)
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun f => ?_)
  · simp only [Function.comp_apply, prop92Stats, urCross]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [sum_range_succ]
    ring
  · simp only [Function.comp_apply, prop92Limit, sti_ito]
    ring

/-- Hansen, **Theorem 16.7** (p. 559), the one-sided long-run covariance: for the linear process
of `theorem_16_7`, `Λ = (ω² − Σ)/2 = Σ_{j ≥ 1} γ_j`, where `γ_j = Cov(Z_{t+j}, Z_t)` are the
autocovariances of the MA(∞) process (F5's `maInf`, almost surely equal to `Z`), i.e.
`ω² = Σ + Λ + Λ'` (scalar (16.5)). Proof: `γ_j = σ² Σ_k ψ_{j+k}ψ_k` (Hayashi's (6.1.7),
`prop_6_1_b`) and `Σ_k ψ_k² + 2 Σ_{ℓ ≥ 0} Σ_k ψ_{ℓ+1+k}ψ_k = ψ(1)²` (`lclt_lrv_identity`). -/
theorem theorem_16_7_lambda [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) :
    ((psiOne ψ * √(∫ ω, ε 0 ω ^ 2 ∂P)) ^ 2 - ∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P) / 2 =
      ∑' l : ℕ, autocov P (maInf P 0 ψ ε hwn.1.1) ((l + 1 : ℕ) : ℤ) := by
  have hs := bn_abs_summable hψ
  have hσ2 : autocov P ε 0 = ∫ ω, ε 0 ω ^ 2 ∂P := by
    unfold autocov
    rw [covariance_self (hε 0).aemeasurable,
      variance_of_integral_eq_zero (hε 0).aemeasurable (hwn.2.1 0)]
  have hma := prop_6_1_a hwn hs 0
  have hmb := prop_6_1_b hwn hs 0
  have hm0 : AEMeasurable (maInf P 0 ψ ε hwn.1.1 0) P :=
    (hma.1.1 0).aestronglyMeasurable.aemeasurable
  have hγ0 : ∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P =
      (∫ ω, ε 0 ω ^ 2 ∂P) * ∑' k, ψ (0 + k) * ψ k := by
    have hae := (prop_6_1_d hε hind hid hwn hs 0).2.2 0
    have h1 : ∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P = ∫ ω, maInf P 0 ψ ε hwn.1.1 0 ω ^ 2 ∂P :=
      integral_congr_ae (hae.mono fun ω hω => by
        simp only at hω ⊢
        rw [← hω, zero_add])
    have h2 := hmb.2 0
    rw [hσ2] at h2
    unfold autocov at h2
    rw [Nat.cast_zero, covariance_self hm0,
      variance_of_integral_eq_zero hm0 (hmb.1 0)] at h2
    rw [h1, h2]
  have hΛ : ∑' l : ℕ, autocov P (maInf P 0 ψ ε hwn.1.1) ((l + 1 : ℕ) : ℤ) =
      (∫ ω, ε 0 ω ^ 2 ∂P) * ∑' l : ℕ, ∑' k, ψ (l + 1 + k) * ψ k := by
    rw [← tsum_mul_left]
    exact tsum_congr fun l => by rw [hmb.2 (l + 1), hσ2]
  rw [hγ0, hΛ, mul_pow, Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)]
  have hl := lclt_lrv_identity hs
  unfold psiOne
  linear_combination (-(∫ ω, ε 0 ω ^ 2 ∂P) / 2) * hl

end Hansen.NonStationaryTimeSeries
