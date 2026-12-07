/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonparametricRegression.Model
import HANNonparametricRegression.FiniteSample
import EMFAsymptotics.ContinuousMapping
import EMFAsymptotics.StochasticOrder

/-!
# Consistency of the Nadaraya–Watson estimator and its conditional variance

Hansen, *Econometrics* (2022), Theorem 19.8 (p. 687), Theorem 19.2.1 (p. 679), and their
proofs in §19.26 (pp. 701–703). Throughout, `NPModel` is the regression model, the kernel has
bounded support (`IsBSKernel`, the book's assumption for its proofs, p. 699) and the bandwidth
satisfies Assumption 19.1.1–19.1.2 (`IsBandwidth`). Only continuity *at* `x` of `m`, `f` and
`σ²` is used (Assumption 19.1.3 asks for continuity on a neighbourhood).

* `ka_consistent_local`: kernel averages of `ψ(Xᵢ)` for `ψ` only measurable and continuous at
  `x` (the truncation `ψ·1{|v − x| ≤ δ}` agrees with `ψ` inside the kernel window once
  `hₙa < δ`).
* `cons_error_avg`: `(nhₙ)⁻¹ Σ L((Xᵢ − x)/hₙ)eᵢ →p 0` (mean zero, `nh·var → ∫L²σ²f`), the
  `ĝ(x) →p 0` step of the proof of Theorem 19.8.
* **Theorem 19.8** (`theorem_19_8`): `m̂_nw(x) →p m(x)`.
* **Theorem 19.2.1** (`theorem_19_2`): `nhₙ var[m̂_nw(x) | X] →p R_Kσ²(x)/f(x)`, i.e.
  `var[m̂_nw(x) | X] = R_Kσ²(x)/(f(x)nh) + o_p(1/(nh))` (`theorem_19_2_isop`, with F4's `Isop`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.Asymptotics

namespace Hansen.NonparametricRegression

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The NW estimator computed from the first `n` observations `(Xᵢ, Yᵢ)`, `Yᵢ = m(Xᵢ) + eᵢ`,
with bandwidth `hₙ`. -/
noncomputable def nwSample (K : ℝ → ℝ) (Z : ℕ → Ω → ℝ × ℝ) (m : ℝ → ℝ) (x : ℝ) (hs : ℕ → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  nw K (fun i : Fin n => (Z i ω).1) (fun i : Fin n => m (Z i ω).1 + (Z i ω).2) x (hs n)

/-- Hansen, (19.4): the conditional variance `Σ Kᵢ²σ²(Xᵢ)/(Σ Kᵢ)²` of the NW estimator,
computed from the first `n` regressors. -/
noncomputable def nwCondVar (K : ℝ → ℝ) (Z : ℕ → Ω → ℝ × ℝ) (σ2 : ℝ → ℝ) (x : ℝ)
    (hs : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) ^ 2 * σ2 (Z i ω).1) /
    (∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) ^ 2

/-- Kernel averages for `ψ` measurable and continuous at `x` (not necessarily bounded):
`(nhₙ)⁻¹ Σ_{i<n} L((Xᵢ − x)/hₙ)ψ(Xᵢ) →p (∫L)ψ(x)f(x)`. -/
theorem ka_consistent_local {X : ℕ → Ω → ℝ} (hX : RandomSample P X) {f : ℝ → ℝ}
    (hfm : Measurable f) (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map (X 0) = volume.withDensity (fun v => ENNReal.ofReal (f v))) {x : ℝ}
    (hfc : ContinuousAt f x) {L : ℝ → ℝ} (hLm : Measurable L) {CL : ℝ} (hLb : ∀ u, |L u| ≤ CL)
    {a : ℝ} (ha : 0 ≤ a) (hsupp : ∀ u, a < |u| → L u = 0) {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    (hψc : ContinuousAt ψ x) {hs : ℕ → ℝ} (hb : IsBandwidth hs) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n * hs n)⁻¹ * ∑ i ∈ range n, L ((X i ω - x) / hs n) * ψ (X i ω)) atTop
      (fun _ => (∫ u, L u) * (ψ x * f x)) := by
  obtain ⟨δ, hδ, hbd⟩ := ka_local_bound hψc
  set S := Set.Icc (x - δ / 2) (x + δ / 2) with hS
  set ψδ := Set.indicator S ψ with hψδ
  have hψδm : Measurable ψδ := hψm.indicator measurableSet_Icc
  have hψδb : ∀ v, |ψδ v| ≤ |ψ x| + 1 := fun v => by
    by_cases hv : v ∈ S
    · rw [hψδ, Set.indicator_of_mem hv]
      exact hbd v (by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2])
    · rw [hψδ, Set.indicator_of_notMem hv, abs_zero]; positivity
  have hnear : ψδ =ᶠ[𝓝 x] ψ := by
    filter_upwards [Ioo_mem_nhds (show x - δ / 2 < x by linarith)
      (show x < x + δ / 2 by linarith)] with v hv
    exact Set.indicator_of_mem (Set.Ioo_subset_Icc_self hv) _
  have hψδc : ContinuousAt ψδ x := (continuousAt_congr hnear).2 hψc
  have hψδx : ψδ x = ψ x := hnear.eq_of_nhds
  have h := ka_consistent hX hfm hf0 hlaw hfc hLm hLb ha hsupp hψδm hψδb hψδc hb.pos hb.to_zero
    hb.nh_top
  rw [hψδx] at h
  refine TendstoInMeasure.congr' ?_ (EventuallyEq.refl _ _) h
  have hpos : (0 : ℝ) < δ / 2 / (a + 1) := by positivity
  filter_upwards [hb.to_zero.eventually (gt_mem_nhds hpos)] with n hn
  refine Eventually.of_forall fun ω => ?_
  refine congrArg (fun s => ((n : ℝ) * hs n)⁻¹ * s) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hv : X i ω ∈ S
  · rw [hψδ, Set.indicator_of_mem hv]
  · rw [hψδ, Set.indicator_of_notMem hv, hsupp, zero_mul, zero_mul]
    have hp := hb.pos n
    rw [abs_div, abs_of_pos hp, lt_div_iff₀ hp]
    have : δ / 2 < |X i ω - x| := by
      by_contra hc
      exact hv ⟨by linarith [neg_abs_le (X i ω - x), not_lt.1 hc],
        by linarith [le_abs_self (X i ω - x), not_lt.1 hc]⟩
    rw [lt_div_iff₀ (by linarith)] at hn
    nlinarith

/-- The error average of the proof of Theorem 19.8 (p. 702): `(nhₙ)⁻¹ Σ_{i<n} L((Xᵢ − x)/hₙ)eᵢ
→p 0`, since it has mean zero and `n hₙ · var = ∫ L(u)²σ²(x + hu)f(x + hu)du → (∫L²)σ²(x)f(x)`
(19.38). -/
theorem cons_error_avg {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2) {x : ℝ}
    (hfc : ContinuousAt f x) (hσc : ContinuousAt σ2 x) {L : ℝ → ℝ} (hLm : Measurable L)
    {CL : ℝ} (hLb : ∀ u, |L u| ≤ CL) {a : ℝ} (ha : 0 ≤ a) (hsupp : ∀ u, a < |u| → L u = 0)
    {hs : ℕ → ℝ} (hb : IsBandwidth hs) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n * hs n)⁻¹ * ∑ i ∈ range n, L (((Z i ω).1 - x) / hs n) * (Z i ω).2) atTop
      (fun _ => 0) := by
  set g : ℕ → ℝ × ℝ → ℝ := fun n z => (hs n)⁻¹ * L ((z.1 - x) / hs n) * z.2 with hgdef
  have hφm : ∀ n, Measurable fun v : ℝ => L ((v - x) / hs n) := fun n =>
    hLm.comp ((measurable_id.sub_const x).div_const _)
  have hCL : 0 ≤ CL := (abs_nonneg _).trans (hLb 0)
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (measurable_const.mul ((hφm n).comp measurable_fst)).mul measurable_snd
  have hL2 : ∀ n, MemLp (fun ω => g n (Z 0 ω)) 2 P := fun n => by
    refine (hM.err_sq.const_mul ((hs n)⁻¹ * CL)).of_le
      ((hgm n).comp (hM.sample.measurable 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [hgdef, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hb.pos n),
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 (hb.pos n).le) hCL)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLb _)
      (inv_nonneg.2 (hb.pos n).le)) (abs_nonneg _)
  have hmean : ∀ n, ∫ ω, g n (Z 0 ω) ∂P = 0 := fun n => by
    simp only [hgdef, mul_assoc]
    rw [integral_const_mul, hM.cond_mean _ (hφm n) ⟨CL, fun v => hLb _⟩, mul_zero]
  have hLi2 : Integrable fun u => L u ^ 2 :=
    ka_integrable_of_bdd (hLm.pow_const 2) (C := CL ^ 2)
      (fun u => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hLb u) 2)
      (a := a) (fun u hu => by rw [hsupp u hu]; ring)
  obtain ⟨δ, hδ, hσf⟩ := ka_local_bound (hσc.mul hfc)
  have hsq : Tendsto (fun n : ℕ => (∫ ω, g n (Z 0 ω) ^ 2 ∂P) / n) atTop (𝓝 0) := by
    have hlim := (ka_approx hLi2 ha (fun u hu => by rw [hsupp u hu]; ring)
      (hM.σ2_meas.mul hM.f_meas) (hσc.mul hfc) hδ hσf).comp
      (ka_tendsto_nhdsGT hb.pos hb.to_zero)
    have := (tendsto_inv_atTop_zero.comp hb.nh_top).mul hlim
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hp := hb.pos n
    have e1 : ∀ ω, g n (Z 0 ω) ^ 2 =
        (hs n)⁻¹ ^ 2 * (L (((Z 0 ω).1 - x) / hs n) ^ 2 * (Z 0 ω).2 ^ 2) := fun ω => by
      simp only [hgdef]; ring
    have hcv := hM.cond_var (fun v => L ((v - x) / hs n) ^ 2) ((hφm n).pow_const 2)
      ⟨CL ^ 2, fun v => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hLb _) 2⟩
    have hkm := ka_kernel_mean (hM.sample.measurable 0 |>.fst) hM.f_meas hM.f_nonneg hM.density
      (hLm.pow_const 2) hM.σ2_meas x hp
    have e2 : ∫ ω, L (((Z 0 ω).1 - x) / hs n) ^ 2 * σ2 (Z 0 ω).1 ∂P =
        hs n * ∫ ω, (hs n)⁻¹ * L (((Z 0 ω).1 - x) / hs n) ^ 2 * σ2 (Z 0 ω).1 ∂P := by
      rw [← integral_const_mul]; congr 1; funext ω; field_simp
    simp only [Function.comp_apply, e1, integral_const_mul]
    rw [hcv, e2, hkm]
    simp only [Pi.mul_apply]
    field_simp
  have h := ka_wlln hM.sample hgm hL2 (by simp only [hmean]; exact tendsto_const_nhds) hsq
  refine TendstoInMeasure.congr_left (fun n => Eventually.of_forall fun ω => ?_) h
  simp only [hgdef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_inv]; ring

/-- The NW estimator as a ratio of kernel averages, `m̂ = T̂/f̂` with
`T̂ = m(x)f̂ + b̂ + ĝ` ((19.36), p. 702). -/
theorem cons_nw_decomp (K : ℝ → ℝ) (Z : ℕ → Ω → ℝ × ℝ) (m : ℝ → ℝ) (x : ℝ) (hs : ℕ → ℝ)
    (n : ℕ) (hp : 0 < hs n) (ω : Ω) :
    nwSample K Z m x hs n ω =
      (m x * ((n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) +
        (n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (m (Z i ω).1 - m x) +
        (n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (Z i ω).2) /
      ((n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) := by
  unfold nwSample nw
  rw [Fin.sum_univ_eq_sum_range (fun i => K (((Z i ω).1 - x) / hs n) *
      (m (Z i ω).1 + (Z i ω).2)),
    Fin.sum_univ_eq_sum_range (fun i => K (((Z i ω).1 - x) / hs n))]
  have e : m x * ((n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) +
      (n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (m (Z i ω).1 - m x) +
      (n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (Z i ω).2 =
      (n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (m (Z i ω).1 + (Z i ω).2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  by_cases hc : (n * hs n)⁻¹ = 0
  · rw [hc, zero_mul, zero_mul, div_zero]
    have : (n : ℝ) * hs n = 0 := inv_eq_zero.1 hc
    rcases mul_eq_zero.1 this with h1 | h1
    · have hn : n = 0 := by exact_mod_cast h1
      subst hn; simp
    · exact absurd h1 hp.ne'
  · rw [mul_div_mul_left _ _ hc]

/-- **Theorem 19.8** (Hansen, p. 687), Nadaraya–Watson part: under the model, a kernel with
bounded support, `hₙ → 0`, `nhₙ → ∞`, `m`, `f`, `σ²` continuous at `x` and `f(x) > 0`,
`m̂_nw(x) →p m(x)`. -/
theorem theorem_19_8 {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2) {K : ℝ → ℝ}
    {a : ℝ} (hK : IsBSKernel K a) {hs : ℕ → ℝ} (hb : IsBandwidth hs) {m : ℝ → ℝ}
    (hm : Measurable m) {x : ℝ} (hmc : ContinuousAt m x) (hfc : ContinuousAt f x)
    (hσc : ContinuousAt σ2 x) (hfx : 0 < f x) :
    TendstoInMeasure P (nwSample K Z m x hs) atTop (fun _ => m x) := by
  obtain ⟨CK, hCK⟩ := hK.isKernel.bdd
  have hKb : ∀ u, |K u| ≤ CK := fun u => by rw [abs_of_nonneg (hK.isKernel.nonneg u)]; exact hCK u
  have hX := hM.xSample
  have hlaw : P.map ((fun i ω => (Z i ω).1) 0) = _ := hM.density
  have hf := ka_density_consistent hX hM.f_meas hM.f_nonneg hlaw hfc hK.meas hKb hK.a_nonneg
    hK.supp hK.isKernel.integral_one hb.pos hb.to_zero hb.nh_top
  have hbias := ka_consistent_local hX hM.f_meas hM.f_nonneg hlaw hfc hK.meas hKb hK.a_nonneg
    hK.supp (hm.sub_const (m x)) (hmc.sub continuousAt_const) hb
  simp only [sub_self, zero_mul, mul_zero] at hbias
  have herr := cons_error_avg hM hfc hσc hK.meas hKb hK.a_nonneg hK.supp hb
  have hconst : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => m x) atTop (fun _ => m x) :=
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have hT := cmt_plim_add (cmt_plim_add (cmt_plim_mul hconst hf) hbias) herr
  have hR := cmt_plim_div hT hf hfx.ne'
  rw [add_zero, add_zero, mul_div_cancel_right₀ _ hfx.ne'] at hR
  refine TendstoInMeasure.congr_left (fun n => Eventually.of_forall fun ω => ?_) hR
  exact (cons_nw_decomp K Z m x hs n (hb.pos n) ω).symm

/-- `nh · (19.4) = v̂/f̂²` with `v̂ = (nh)⁻¹ Σ Kᵢ²σ²(Xᵢ)` and `f̂ = (nh)⁻¹ Σ Kᵢ` (p. 701). -/
theorem cons_condVar_eq (K : ℝ → ℝ) (Z : ℕ → Ω → ℝ × ℝ) (σ2 : ℝ → ℝ) (x : ℝ) (hs : ℕ → ℝ)
    (n : ℕ) (hn : 0 < n) (hp : 0 < hs n) (ω : Ω) :
    n * hs n * nwCondVar K Z σ2 x hs n ω =
      ((n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) ^ 2 * σ2 (Z i ω).1) /
        ((n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) ^ 2 := by
  have hc : (0 : ℝ) < n * hs n := mul_pos (by exact_mod_cast hn) hp
  unfold nwCondVar
  rw [mul_pow]
  by_cases hS : ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) = 0
  · simp [hS]
  · field_simp

/-- **Theorem 19.2.1** (Hansen, p. 679), in the form proved on p. 701:
`nhₙ var[m̂_nw(x) | X] →p R_Kσ²(x)/f(x)`. -/
theorem theorem_19_2 {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2) {K : ℝ → ℝ}
    {a : ℝ} (hK : IsBSKernel K a) {hs : ℕ → ℝ} (hb : IsBandwidth hs) {x : ℝ}
    (hfc : ContinuousAt f x) (hσc : ContinuousAt σ2 x) (hfx : 0 < f x) :
    TendstoInMeasure P (fun n ω => n * hs n * nwCondVar K Z σ2 x hs n ω) atTop
      (fun _ => roughness K * σ2 x / f x) := by
  obtain ⟨CK, hCK⟩ := hK.isKernel.bdd
  have hKb : ∀ u, |K u| ≤ CK := fun u => by rw [abs_of_nonneg (hK.isKernel.nonneg u)]; exact hCK u
  have hX := hM.xSample
  have hlaw : P.map ((fun i ω => (Z i ω).1) 0) = _ := hM.density
  have hf := ka_density_consistent hX hM.f_meas hM.f_nonneg hlaw hfc hK.meas hKb hK.a_nonneg
    hK.supp hK.isKernel.integral_one hb.pos hb.to_zero hb.nh_top
  have hv := ka_consistent_local hX hM.f_meas hM.f_nonneg hlaw hfc (hK.meas.pow_const 2)
    (CL := CK ^ 2) (fun u => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hKb u) 2)
    hK.a_nonneg (fun u hu => by rw [hK.supp u hu]; ring) hM.σ2_meas hσc hb
  have hf2 : TendstoInMeasure P (fun (n : ℕ) ω =>
      ((n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) ^ 2) atTop
      (fun _ => f x ^ 2) := by
    have := cmt_plim_mul hf hf
    simpa [sq] using this
  have hR := cmt_plim_div hv hf2 (pow_ne_zero 2 hfx.ne')
  have e : (∫ u, K u ^ 2) * (σ2 x * f x) / f x ^ 2 = roughness K * σ2 x / f x := by
    rw [roughness]; field_simp
  rw [e] at hR
  refine TendstoInMeasure.congr' ?_ (EventuallyEq.refl _ _) hR
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Eventually.of_forall fun ω => (cons_condVar_eq K Z σ2 x hs n hn (hb.pos n) ω).symm

/-- **Theorem 19.2.1** (Hansen, p. 679), as printed: `var[m̂_nw(x) | X] = R_Kσ²(x)/(f(x)nh) +
o_p(1/(nh))`, with F4's `Isop` (`Zₙ = o_p(aₙ)` iff `aₙ⁻¹Zₙ →p 0`). -/
theorem theorem_19_2_isop {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2)
    {K : ℝ → ℝ} {a : ℝ} (hK : IsBSKernel K a) {hs : ℕ → ℝ} (hb : IsBandwidth hs) {x : ℝ}
    (hfc : ContinuousAt f x) (hσc : ContinuousAt σ2 x) (hfx : 0 < f x) :
    Isop P (fun n ω => nwCondVar K Z σ2 x hs n ω - roughness K * σ2 x / (f x * (n * hs n)))
      (fun n => (n * hs n)⁻¹) := by
  have h := theorem_19_2 hM hK hb hfc hσc hfx
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => roughness K * σ2 x / f x) atTop
      (fun _ => roughness K * σ2 x / f x) :=
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have hd := (modes_tendstoInMeasure_iff_sub).1 h
  unfold Isop
  refine TendstoInMeasure.congr' ?_ (EventuallyEq.refl _ _) hd
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hc0 : (0 : ℝ) < n * hs n := mul_pos (by exact_mod_cast hn) (hb.pos n)
  simp only [inv_inv, smul_eq_mul]
  rw [mul_sub, mul_div_assoc', mul_comm (f x) (n * hs n),
    mul_div_mul_left _ _ hc0.ne']

end Hansen.NonparametricRegression
