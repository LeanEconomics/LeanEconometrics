/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonparametricRegression.Kernels
import EMFAsymptotics.Modes
import EMFAsymptotics.RandomSample
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Variance

/-!
# Kernel averages: the analytic and probabilistic engine of §19.26

Hansen, *Econometrics* (2022), §19.26, pp. 699–704, and the kernel density facts the chapter
cites from *Probability and Statistics for Economists* (PSE, Theorems 17.1, 17.6).

* `ka_wlln`: a weak law of large numbers for triangular arrays `n⁻¹ Σ_{i<n} gₙ(Zᵢ)` of an
  i.i.d. sample, from `E gₙ(Z₀) → c` and `E gₙ(Z₀)²/n → 0` (Chebyshev, through F4's
  `modes_chebychev_wlln`).
* `ka_integral_law`, `ka_change_var`, `ka_kernel_mean`: if `X` has density `f`,
  `E[h⁻¹L((X − x)/h)ψ(X)] = ∫ L(u)ψ(x + hu)f(x + hu)du` (the change of variables `v = x + hu`
  of (19.29)).
* `ka_approx`: the approximate-identity limit `∫ L(u)g(x + hu)du → g(x)∫L` as `h ↓ 0`, for
  `L` integrable with bounded support and `g` continuous at `x` and bounded near `x`. With
  bounded support (the book's own simplifying assumption, p. 699) continuity of `g` near `x`
  suffices: this is how the gap of the printed proofs (continuity only in a neighbourhood,
  dominated convergence over the whole line) is closed.
* `ka_consistent`: `(nhₙ)⁻¹ Σ_{i<n} L((Xᵢ − x)/hₙ)ψ(Xᵢ) →p ψ(x)f(x)∫L` under `hₙ → 0`,
  `nhₙ → ∞`; in particular PSE Theorem 17.6, `f̂(x) →p f(x)` (`ka_density_consistent`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.Asymptotics

namespace Hansen.NonparametricRegression

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A weak law of large numbers for triangular arrays built from an i.i.d. sample: if
`E gₙ(Z₀) → c` and `E[gₙ(Z₀)²]/n → 0` then `n⁻¹ Σ_{i<n} gₙ(Zᵢ) →p c`. -/
theorem ka_wlln {E : Type*} [MeasurableSpace E] {Z : ℕ → Ω → E} (hZ : RandomSample P Z)
    {g : ℕ → E → ℝ} (hg : ∀ n, Measurable (g n)) (hL2 : ∀ n, MemLp (fun ω => g n (Z 0 ω)) 2 P)
    {c : ℝ} (hmean : Tendsto (fun n => ∫ ω, g n (Z 0 ω) ∂P) atTop (𝓝 c))
    (hsq : Tendsto (fun n : ℕ => (∫ ω, g n (Z 0 ω) ^ 2 ∂P) / n) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, g n (Z i ω)) atTop
      (fun _ => c) := by
  have hid : ∀ n i, IdentDistrib (fun ω => g n (Z i ω)) (fun ω => g n (Z 0 ω)) P P :=
    fun n i => (hZ.identDistrib i).comp (hg n)
  have hmem : ∀ n i, MemLp (fun ω => g n (Z i ω)) 2 P := fun n i => (hid n i).memLp_iff.2 (hL2 n)
  have hsum : ∀ n, MemLp (fun ω => ∑ i ∈ range n, g n (Z i ω)) 2 P := fun n =>
    memLp_finsetSum _ fun i _ => hmem n i
  refine (modes_chebychev_wlln (fun n => (hsum n).const_mul _) ?_ ?_).2
  · refine hmean.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hmem n i).integrable one_le_two]
    simp only [fun i => (hid n i).integral_eq, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp
  · -- `Var(n⁻¹ Σ gₙ(Zᵢ)) = Var(gₙ(Z₀))/n ≤ E[gₙ(Z₀)²]/n`
    have hvar : ∀ n : ℕ, 0 < n → Var[fun ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, g n (Z i ω); P] =
        Var[fun ω => g n (Z 0 ω); P] / n := fun n hn => by
      rw [variance_const_mul]
      have hind : Set.Pairwise ↑(range n) fun i j =>
          (fun ω => g n (Z i ω)) ⟂ᵢ[P] (fun ω => g n (Z j ω)) :=
        fun i _ j _ hij => (hZ.pairwise_indep hij).comp (hg n) (hg n)
      have h := IndepFun.variance_sum (fun i _ => hmem n i) hind
      have e : (∑ i ∈ range n, fun ω => g n (Z i ω)) = fun ω => ∑ i ∈ range n, g n (Z i ω) := by
        funext ω; simp [Finset.sum_apply]
      rw [e] at h
      rw [h]
      simp only [fun i => (hid n i).variance_eq, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      have : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp
    have hle : ∀ n : ℕ, 0 < n → Var[fun ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, g n (Z i ω); P] ≤
        (∫ ω, g n (Z 0 ω) ^ 2 ∂P) / n := fun n hn => by
      rw [hvar n hn]
      exact div_le_div_of_nonneg_right
        (variance_le_expectation_sq (hL2 n).aestronglyMeasurable) (Nat.cast_nonneg n)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
      (Eventually.of_forall fun n => variance_nonneg _ _) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn using hle n hn

omit [IsProbabilityMeasure P] in
/-- If `X₀` has density `f` then `E φ(X₀) = ∫ f(v)φ(v)dv`. -/
theorem ka_integral_law {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map X₀ = volume.withDensity (fun v => ENNReal.ofReal (f v))) {φ : ℝ → ℝ}
    (hφ : Measurable φ) : ∫ ω, φ (X₀ ω) ∂P = ∫ v, f v * φ v := by
  rw [← integral_map hX₀.aemeasurable hφ.aestronglyMeasurable, hlaw,
    integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf0 _), smul_eq_mul]

/-- The change of variables `v = x + hu`: `∫ F(v)dv = h ∫ F(x + hu)du` for `h > 0`. -/
theorem ka_change_var (F : ℝ → ℝ) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ v, F v = h * ∫ u, F (x + h * u) := by
  have h1 := Measure.integral_comp_mul_left (fun w => F (x + w)) h
  have h2 : ∫ w, F (x + w) = ∫ v, F v := integral_add_left_eq_self F x
  rw [h1, h2, abs_of_pos (inv_pos.2 hh), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh.ne',
    one_mul]

omit [IsProbabilityMeasure P] in
/-- Hansen, (19.29), p. 700: if `X₀` has density `f` then for `h > 0`
`E[h⁻¹L((X₀ − x)/h)ψ(X₀)] = ∫ L(u)ψ(x + hu)f(x + hu)du`. -/
theorem ka_kernel_mean {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map X₀ = volume.withDensity (fun v => ENNReal.ofReal (f v))) {L ψ : ℝ → ℝ}
    (hL : Measurable L) (hψ : Measurable ψ) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ ω, h⁻¹ * L ((X₀ ω - x) / h) * ψ (X₀ ω) ∂P = ∫ u, L u * (ψ (x + h * u) * f (x + h * u)) := by
  have hm : Measurable fun v => h⁻¹ * L ((v - x) / h) * ψ v :=
    (measurable_const.mul (hL.comp ((measurable_id.sub_const x).div_const h))).mul hψ
  rw [ka_integral_law hX₀ hfm hf0 hlaw hm, ka_change_var _ x hh, ← integral_const_mul]
  congr 1
  funext u
  have : (x + h * u - x) / h = u := by field_simp; ring
  rw [this]
  field_simp

/-- The approximate-identity limit: for `L` integrable with `L(u) = 0` for `|u| > a`, and `g`
measurable, continuous at `x` and bounded near `x`, `∫ L(u)g(x + hu)du → g(x)∫L` as `h ↓ 0`. -/
theorem ka_approx {L : ℝ → ℝ} (hL : Integrable L) {a : ℝ} (ha : 0 ≤ a)
    (hsupp : ∀ u, a < |u| → L u = 0) {g : ℝ → ℝ} (hgm : Measurable g) {x : ℝ}
    (hg : ContinuousAt g x) {δ M : ℝ} (hδ : 0 < δ) (hM : ∀ v, |v - x| < δ → |g v| ≤ M) :
    Tendsto (fun h => ∫ u, L u * g (x + h * u)) (𝓝[>] 0) (𝓝 ((∫ u, L u) * g x)) := by
  rw [← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => |L u| * M) ?_ ?_
    (hL.abs.mul_const M) ?_
  · exact Eventually.of_forall fun h => hL.aestronglyMeasurable.mul
      (hgm.comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable
  · have hpos : (0 : ℝ) < δ / (a + 1) := div_pos hδ (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hu : a < |u|
    · rw [hsupp u hu, abs_zero, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (hM _ ?_) (abs_nonneg _)
      rw [not_lt] at hu
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hh.1]
      have h2 := hh.2
      rw [lt_div_iff₀ (by linarith)] at h2
      nlinarith [abs_nonneg u, hh.1]
  · refine Eventually.of_forall fun u => ?_
    refine (tendsto_const_nhds.mul ?_)
    have : Tendsto (fun h : ℝ => x + h * u) (𝓝[>] 0) (𝓝 x) := by
      have h1 : Tendsto (fun h : ℝ => x + h * u) (𝓝 0) (𝓝 (x + 0 * u)) :=
        (tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds))
      simpa using h1.mono_left nhdsWithin_le_nhds
    exact hg.tendsto.comp this

/-- A sequence `hₙ > 0` with `hₙ → 0` tends to `0` within `(0, ∞)`. -/
theorem ka_tendsto_nhdsGT {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (h0 : Tendsto hs atTop (𝓝 0)) :
    Tendsto hs atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hpos⟩

/-- A bounded measurable function with bounded support is integrable. -/
theorem ka_integrable_of_bdd {L : ℝ → ℝ} (hLm : Measurable L) {C : ℝ} (hLb : ∀ u, |L u| ≤ C)
    {a : ℝ} (hsupp : ∀ u, a < |u| → L u = 0) : Integrable L := by
  have hI : Integrable (Set.indicator (Set.Icc (-a) a) fun _ => C) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  refine hI.mono' hLm.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  by_cases hu : a < |u|
  · rw [hsupp u hu, abs_zero]
    exact Set.indicator_nonneg (fun _ _ => (abs_nonneg _).trans (hLb 0)) u
  · rw [Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 (not_lt.1 hu)))]
    exact hLb u

/-- A function continuous at `x` is bounded near `x`. -/
theorem ka_local_bound {g : ℝ → ℝ} {x : ℝ} (hg : ContinuousAt g x) :
    ∃ δ > 0, ∀ v, |v - x| < δ → |g v| ≤ |g x| + 1 := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hg 1 one_pos
  refine ⟨δ, hδ, fun v hv => ?_⟩
  have := h (show dist v x < δ by rwa [Real.dist_eq])
  rw [Real.dist_eq] at this
  have := abs_sub_abs_le_abs_sub (g v) (g x)
  linarith

/-- Kernel averages are consistent: for an i.i.d. sample `Xᵢ` with density `f` continuous at
`x`, `L` bounded measurable with bounded support, `ψ` bounded measurable and continuous at `x`,
`hₙ → 0` and `nhₙ → ∞`,
`(nhₙ)⁻¹ Σ_{i<n} L((Xᵢ − x)/hₙ)ψ(Xᵢ) →p (∫L) ψ(x)f(x)`. -/
theorem ka_consistent {X : ℕ → Ω → ℝ} (hX : RandomSample P X) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map (X 0) = volume.withDensity (fun v => ENNReal.ofReal (f v))) {x : ℝ}
    (hfc : ContinuousAt f x) {L : ℝ → ℝ} (hLm : Measurable L) {CL : ℝ} (hLb : ∀ u, |L u| ≤ CL)
    {a : ℝ} (ha : 0 ≤ a) (hsupp : ∀ u, a < |u| → L u = 0) {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    {Cψ : ℝ} (hψb : ∀ v, |ψ v| ≤ Cψ) (hψc : ContinuousAt ψ x) {hs : ℕ → ℝ}
    (hpos : ∀ n, 0 < hs n) (h0 : Tendsto hs atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => n * hs n) atTop atTop) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n * hs n)⁻¹ * ∑ i ∈ range n, L ((X i ω - x) / hs n) * ψ (X i ω)) atTop
      (fun _ => (∫ u, L u) * (ψ x * f x)) := by
  set g : ℕ → ℝ → ℝ := fun n v => (hs n)⁻¹ * L ((v - x) / hs n) * ψ v with hgdef
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (measurable_const.mul (hLm.comp ((measurable_id.sub_const x).div_const _))).mul hψm
  have hgb : ∀ n v, |g n v| ≤ (hs n)⁻¹ * CL * Cψ := fun n v => by
    simp only [hgdef, abs_mul, abs_inv, abs_of_pos (hpos n)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hLb _) (inv_nonneg.2 (hpos n).le)) (hψb v)
      (abs_nonneg _) (mul_nonneg (inv_nonneg.2 (hpos n).le) ((abs_nonneg _).trans (hLb 0)))
  have hL2 : ∀ n, MemLp (fun ω => g n (X 0 ω)) 2 P := fun n =>
    MemLp.of_bound ((hgm n).comp (hX.measurable 0)).aestronglyMeasurable _
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hgb n _)
  have hLi := ka_integrable_of_bdd hLm hLb hsupp
  have hL2i : Integrable fun u => L u ^ 2 := by
    refine ka_integrable_of_bdd (hLm.pow_const 2) (C := CL ^ 2) (fun u => ?_) (a := a)
      (fun u hu => by rw [hsupp u hu]; ring)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hLb u) 2
  obtain ⟨δ, hδ, hfδ⟩ := ka_local_bound hfc
  have hseq := ka_tendsto_nhdsGT hpos h0
  -- the mean
  have hmean : Tendsto (fun n => ∫ ω, g n (X 0 ω) ∂P) atTop (𝓝 ((∫ u, L u) * (ψ x * f x))) := by
    have hlim := (ka_approx hLi ha hsupp (hψm.mul hfm) (hψc.mul hfc) hδ
      (M := Cψ * (|f x| + 1)) (fun v hv => by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (hψb v) (hfδ v hv) (abs_nonneg _)
          ((abs_nonneg _).trans (hψb v)))).comp hseq
    refine hlim.congr fun n => ?_
    simp only [Function.comp_apply, hgdef]
    exact (ka_kernel_mean (hX.measurable 0) hfm hf0 hlaw hLm hψm x (hpos n)).symm
  -- the second moment over `n`
  have hsq : Tendsto (fun n : ℕ => (∫ ω, g n (X 0 ω) ^ 2 ∂P) / n) atTop (𝓝 0) := by
    have hlim := (ka_approx hL2i ha (fun u hu => by rw [hsupp u hu]; ring)
      ((hψm.pow_const 2).mul hfm) ((hψc.pow 2).mul hfc) hδ (M := Cψ ^ 2 * (|f x| + 1))
      (fun v hv => by
        rw [Pi.mul_apply, abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hψb v) 2) (hfδ v hv) (abs_nonneg _)
          (by positivity))).comp hseq
    have hinv : Tendsto (fun n : ℕ => (n * hs n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnh
    have := hinv.mul hlim
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm := ka_kernel_mean (hX.measurable 0) hfm hf0 hlaw (hLm.pow_const 2)
      (hψm.pow_const 2) x (hpos n)
    have e : ∀ ω, g n (X 0 ω) ^ 2 =
        (hs n)⁻¹ * ((hs n)⁻¹ * L ((X 0 ω - x) / hs n) ^ 2 * ψ (X 0 ω) ^ 2) := fun ω => by
      simp only [hgdef]; ring
    simp only [Function.comp_apply, e, integral_const_mul, hm]
    field_simp
    simp only [Pi.mul_apply, mul_assoc]
  have h := ka_wlln hX hgm hL2 hmean hsq
  refine TendstoInMeasure.congr_left (fun n => Eventually.of_forall fun ω => ?_) h
  simp only [hgdef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_inv]; ring

/-- PSE Theorem 17.6 (cited on pp. 700–702): the kernel density estimator
`f̂(x) = (nhₙ)⁻¹ Σ_{i<n} K((Xᵢ − x)/hₙ)` is consistent, `f̂(x) →p f(x)`, for a bounded
measurable kernel with bounded support and `∫K = 1`, `f` continuous at `x`, `hₙ → 0`,
`nhₙ → ∞`. -/
theorem ka_density_consistent {X : ℕ → Ω → ℝ} (hX : RandomSample P X) {f : ℝ → ℝ}
    (hfm : Measurable f) (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map (X 0) = volume.withDensity (fun v => ENNReal.ofReal (f v))) {x : ℝ}
    (hfc : ContinuousAt f x) {K : ℝ → ℝ} (hKm : Measurable K) {CK : ℝ} (hKb : ∀ u, |K u| ≤ CK)
    {a : ℝ} (ha : 0 ≤ a) (hsupp : ∀ u, a < |u| → K u = 0) (hK1 : ∫ u, K u = 1)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (h0 : Tendsto hs atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => n * hs n) atTop atTop) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n * hs n)⁻¹ * ∑ i ∈ range n, K ((X i ω - x) / hs n))
      atTop (fun _ => f x) := by
  have h := ka_consistent hX hfm hf0 hlaw hfc hKm hKb ha hsupp (ψ := fun _ => 1) measurable_const
    (Cψ := 1) (fun _ => by simp) continuousAt_const hpos h0 hnh
  simp only [mul_one, hK1, one_mul] at h
  exact h

end Hansen.NonparametricRegression
