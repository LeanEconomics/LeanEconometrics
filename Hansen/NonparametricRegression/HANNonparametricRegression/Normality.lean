/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonparametricRegression.Consistency
import HANNonparametricRegression.BiasExpansion
import EMFAsymptotics.Lindeberg
import EMFAsymptotics.Slutsky

/-!
# Asymptotic normality of the Nadaraya–Watson estimator

Hansen, *Econometrics* (2022), Theorem 19.9 (p. 688), Theorem 19.10 (p. 689) and the proof of
Theorem 19.9 in §19.26 (pp. 703–704).

* `norm_bias_step`: `√(nh)(b̂(x) − h²B_nw(x)f̂(x)) →p 0` when `nh⁵ = O(1)` (19.15): its mean is
  `√(nh⁵)·o(1)` by the bias expansion (`bias_integral`) and its variance is
  `∫ K²(m(x + hu) − m(x) − h²B)²f(x + hu)du → 0`.
* `norm_clt`: `√(nh) ĝ(x) = Σᵢ (nh)^{−1/2}K((Xᵢ − x)/h)eᵢ →d N(0, R_Kσ²(x)f(x))`, by F4's
  Lindeberg–Feller theorem `lindeberg_clt` (the book's Theorem 6.4), the Lindeberg condition
  following from the conditional moment bound (19.14) as on p. 704.
* **Theorem 19.9** (`theorem_19_9`): `√(nh)(m̂_nw(x) − m(x) − h²B_nw(x)) →d N(0, R_Kσ²(x)/f(x))`.
* **Theorem 19.10** (`theorem_19_10`): with `nh⁵ → 0`, `√(nh)(m̂_nw(x) − m(x)) →d
  N(0, R_Kσ²(x)/f(x))`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.Asymptotics

namespace Hansen.NonparametricRegression

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A bounded `L` with support in `[−a, a]` times a function bounded near `x`, at scale
`h < δ/(a + 1)`, is integrable. -/
theorem norm_local_integrable {L : ℝ → ℝ} (hLm : Measurable L) {CL : ℝ} (hLb : ∀ u, |L u| ≤ CL)
    {a : ℝ} (ha : 0 ≤ a) (hsupp : ∀ u, a < |u| → L u = 0) {g : ℝ → ℝ} (hgm : Measurable g)
    {x δ M : ℝ} (hgb : ∀ v, |v - x| < δ → |g v| ≤ M) {h : ℝ} (hh : 0 < h)
    (hhδ : h * (a + 1) < δ) : Integrable fun u => L u * g (x + h * u) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hgb x (by
    rw [sub_self, abs_zero]; nlinarith))
  have hCL : 0 ≤ CL := (abs_nonneg _).trans (hLb 0)
  refine ka_integrable_of_bdd (hLm.mul (hgm.comp (measurable_const.add
    (measurable_const.mul measurable_id)))) (C := CL * M) (fun u => ?_) (a := a) (fun u hu => ?_)
  · by_cases hu : a < |u|
    · rw [hsupp u hu, zero_mul, abs_zero]; positivity
    · rw [abs_mul]
      refine mul_le_mul (hLb u) (hgb _ ?_) (abs_nonneg _) hCL
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hh]
      nlinarith [not_lt.1 hu, abs_nonneg u]
  · rw [hsupp u hu, zero_mul]

/-- The bias step of the proof of Theorem 19.9 (p. 703): with `nhₙ⁵ ≤ C` (19.15),
`√(nh)(b̂(x) − h²B_nw(x)f̂(x)) = (nh)^{−1/2} Σ K((Xᵢ − x)/h)(m(Xᵢ) − m(x) − h²B_nw(x)) →p 0`. -/
theorem norm_bias_step {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2) {K : ℝ → ℝ}
    {a : ℝ} (hK : IsBSKernel K a) (hKn : IsNormalizedKernel K) {hs : ℕ → ℝ} (hb : IsBandwidth hs)
    {C5 : ℝ} (hnh5 : ∀ᶠ n : ℕ in atTop, (n : ℝ) * hs n ^ 5 ≤ C5) {m m' : ℝ → ℝ} (hm : Measurable m)
    {x m₂ f₁ : ℝ} (hd : ∀ᶠ v in 𝓝 x, HasDerivAt m (m' v) v) (hd2 : HasDerivAt m' m₂ x)
    (hf1 : HasDerivAt f f₁ x) (hfx : 0 < f x) :
    TendstoInMeasure P (fun (n : ℕ) ω => (√(n * hs n))⁻¹ * ∑ i ∈ range n,
      K (((Z i ω).1 - x) / hs n) * (m (Z i ω).1 - m x - hs n ^ 2 * biasNW (m' x) m₂ (f x) f₁))
      atTop (fun _ => 0) := by
  set B := biasNW (m' x) m₂ (f x) f₁ with hB
  have hmc : ContinuousAt m x := (hd.self_of_nhds).continuousAt
  have hfc : ContinuousAt f x := hf1.continuousAt
  obtain ⟨CK, hCK⟩ := hK.isKernel.bdd
  have hKb : ∀ u, |K u| ≤ CK := fun u => by rw [abs_of_nonneg (hK.isKernel.nonneg u)]; exact hCK u
  have hCK0 : 0 ≤ CK := (abs_nonneg _).trans (hKb 0)
  -- truncation of `m − m(x)` near `x`
  obtain ⟨δ0, hδ0, hmδ⟩ := ka_local_bound (hmc.sub continuousAt_const :
    ContinuousAt (fun v => m v - m x) x)
  replace hmδ : ∀ v, |v - x| < δ0 → |m v - m x| ≤ 1 := fun v hv => by simpa using hmδ v hv
  obtain ⟨δf, hδf, hfδ⟩ := ka_local_bound hfc
  set δ := min (δ0 / 2) δf with hδdef
  have hδ : 0 < δ := lt_min (by positivity) hδf
  set S := Set.Icc (x - δ) (x + δ) with hS
  set mT : ℝ → ℝ := Set.indicator S fun v => m v - m x with hmT
  have hmTm : Measurable mT := (hm.sub_const _).indicator measurableSet_Icc
  have hmTb : ∀ v, |mT v| ≤ 1 := fun v => by
    by_cases hv : v ∈ S
    · rw [hmT, Set.indicator_of_mem hv]
      exact hmδ v (by
        rw [abs_lt]; constructor <;> linarith [hv.1, hv.2, min_le_left (δ0 / 2) δf])
    · rw [hmT, Set.indicator_of_notMem hv, abs_zero]; exact zero_le_one
  have hmTeq : ∀ v, |v - x| ≤ δ → mT v = m v - m x := fun v hv => by
    rw [hmT, Set.indicator_of_mem (show v ∈ S from ⟨by linarith [neg_abs_le (v - x)],
      by linarith [le_abs_self (v - x)]⟩)]
  have hnear : mT =ᶠ[𝓝 x] fun v => m v - m x := by
    filter_upwards [Ioo_mem_nhds (show x - δ < x by linarith) (show x < x + δ by linarith)]
      with v hv
    exact hmTeq v (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have hmTc : ContinuousAt mT x := (continuousAt_congr hnear).2 (hmc.sub continuousAt_const)
  have hmTx : mT x = 0 := by rw [hmTeq x (by simp [hδ.le]), sub_self]
  -- the kernel window eventually lies inside `[x − δ, x + δ]`
  have hwin : ∀ᶠ n in atTop, hs n * (a + 1) < δ := by
    have := hb.to_zero.eventually (gt_mem_nhds (show (0 : ℝ) < δ / (a + 1) by
      have := hK.a_nonneg; positivity))
    filter_upwards [this] with n hn
    rwa [lt_div_iff₀ (by linarith [hK.a_nonneg])] at hn
  have hKwin : ∀ n, hs n * (a + 1) < δ → ∀ v, K ((v - x) / hs n) * (mT v - hs n ^ 2 * B) =
      K ((v - x) / hs n) * (m v - m x - hs n ^ 2 * B) := fun n hn v => by
    by_cases hv : |v - x| ≤ δ
    · rw [hmTeq v hv]
    · rw [hK.supp, zero_mul, zero_mul]
      have hp := hb.pos n
      rw [abs_div, abs_of_pos hp, lt_div_iff₀ hp]
      nlinarith [hK.a_nonneg, not_le.1 hv]
  -- the array
  set g : ℕ → ℝ → ℝ := fun n v =>
    (n / √(n * hs n)) * K ((v - x) / hs n) * (mT v - hs n ^ 2 * B) with hgdef
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (measurable_const.mul (hK.meas.comp ((measurable_id.sub_const x).div_const _))).mul
      (hmTm.sub measurable_const)
  have hX := hM.xSample
  have hlaw : P.map ((fun i ω => (Z i ω).1) 0) = _ := hM.density
  have hL2 : ∀ n, MemLp (fun ω => g n ((Z 0 ω).1)) 2 P := fun n => by
    refine MemLp.of_bound ((hgm n).comp (hX.measurable 0)).aestronglyMeasurable
      (|n / √(n * hs n)| * CK * (1 + hs n ^ 2 * |B|)) (Eventually.of_forall fun ω => ?_)
    simp only [hgdef, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hKb _) (abs_nonneg _)) ?_ (abs_nonneg _)
      (by positivity)
    calc |mT _ - hs n ^ 2 * B| ≤ |mT _| + |hs n ^ 2 * B| := abs_sub _ _
      _ ≤ 1 + hs n ^ 2 * |B| := by
        rw [abs_mul (hs n ^ 2) B, abs_of_nonneg (sq_nonneg (hs n))]; linarith [hmTb (Z 0 ω).1]
  have hseq := ka_tendsto_nhdsGT hb.pos hb.to_zero
  -- mean: `E gₙ = √(nh) A(h)` with `A(h)/h² → 0`
  set A : ℝ → ℝ := fun h => ∫ u, K u * ((mT (x + h * u) - h ^ 2 * B) * f (x + h * u)) with hA
  have hAmean : ∀ n, 0 < n → ∫ ω, g n ((Z 0 ω).1) ∂P = √(n * hs n) * A (hs n) := fun n hn => by
    have hp := hb.pos n
    have hnh : (0 : ℝ) < n * hs n := mul_pos (by exact_mod_cast hn) hp
    have hkm := ka_kernel_mean (hX.measurable 0) hM.f_meas hM.f_nonneg hlaw hK.meas
      (hmTm.sub (measurable_const (a := hs n ^ 2 * B))) x hp
    have e : ∀ ω, g n ((Z 0 ω).1) = (n / √(n * hs n) * hs n) *
        ((hs n)⁻¹ * K (((Z 0 ω).1 - x) / hs n) * (mT (Z 0 ω).1 - hs n ^ 2 * B)) := fun ω => by
      simp only [hgdef]; field_simp
    have hkm' : ∫ ω, (hs n)⁻¹ * K (((Z 0 ω).1 - x) / hs n) * (mT (Z 0 ω).1 - hs n ^ 2 * B) ∂P =
        A (hs n) := hkm
    have hsp : 0 < √(n * hs n) := Real.sqrt_pos.2 hnh
    simp only [e, integral_const_mul]
    rw [hkm']
    congr 1
    rw [div_mul_eq_mul_div, div_eq_iff hsp.ne', Real.mul_self_sqrt hnh.le]
  have hJ : Tendsto (fun h => ∫ u, K u * f (x + h * u)) (𝓝[>] 0) (𝓝 (f x)) := by
    have := ka_approx hK.isKernel.integrable hK.a_nonneg hK.supp hM.f_meas hfc hδf hfδ
    rwa [hK.isKernel.integral_one, one_mul] at this
  have hI := bias_integral hKn hK.meas hK.a_nonneg hK.supp hm hM.f_meas hd hd2 hf1
  have hAh : Tendsto (fun h => A h / h ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : m₂ / 2 * f x + m' x * f₁ = f x * B := bias_integral_eq_B hfx.ne'
    have hlim := hI.add ((hJ.const_mul B).const_sub (f x * B))
    rw [show (0 : ℝ) + (f x * B - B * f x) = 0 by ring] at hlim
    refine hlim.congr' ?_
    have hpos : (0 : ℝ) < δ / (a + 1) := by have := hK.a_nonneg; positivity
    filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
    have hh0 : 0 < h := hh.1
    have hhw : h * (a + 1) < δ := by
      have := hh.2; rwa [lt_div_iff₀ (by linarith [hK.a_nonneg])] at this
    have hgb : ∀ v, |v - x| < δ → |(m v - m x) * f v| ≤ 1 * (|f x| + 1) := fun v hv => by
      rw [abs_mul]
      exact mul_le_mul (hmδ v (by linarith [min_le_left (δ0 / 2) δf]))
        (hfδ v (hv.trans_le (min_le_right _ _))) (abs_nonneg _) zero_le_one
    have hi1 : Integrable fun u => K u * ((m (x + h * u) - m x) * f (x + h * u)) :=
      norm_local_integrable hK.meas hKb hK.a_nonneg hK.supp
      ((hm.sub_const (m x)).mul hM.f_meas) hgb hh0 hhw
    have hi2 := norm_local_integrable hK.meas hKb hK.a_nonneg hK.supp hM.f_meas
      (fun v hv => hfδ v (hv.trans_le (min_le_right _ _))) hh0 hhw
    have hAeq : A h = (∫ u, K u * ((m (x + h * u) - m x) * f (x + h * u))) -
        h ^ 2 * B * ∫ u, K u * f (x + h * u) := by
      rw [← integral_const_mul, ← integral_sub hi1 (hi2.const_mul (h ^ 2 * B))]
      change (∫ u, K u * ((mT (x + h * u) - h ^ 2 * B) * f (x + h * u))) = _
      congr 1; funext u
      by_cases hu : a < |u|
      · rw [hK.supp u hu]; ring
      · have : |x + h * u - x| ≤ δ := by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hh0]
          nlinarith [not_lt.1 hu, abs_nonneg u]
        rw [hmTeq _ this]; ring
    rw [hAeq, hc]
    generalize (∫ u, K u * ((m (x + h * u) - m x) * f (x + h * u))) = I
    generalize (∫ u, K u * f (x + h * u)) = J
    have hh2 : h ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hmean : Tendsto (fun n => ∫ ω, g n ((Z 0 ω).1) ∂P) atTop (𝓝 0) := by
    have hAn := hAh.comp hseq
    have hb5 : ∀ n : ℕ, (n : ℝ) * hs n ^ 5 ≤ C5 →
        |√(n * hs n) * A (hs n)| ≤ √C5 * |(A ∘ hs) n / hs n ^ 2| := fun n h5 => by
      have hp := hb.pos n
      have e : √(n * hs n) * A (hs n) = √(n * hs n ^ 5) * (A (hs n) / hs n ^ 2) := by
        rw [show (n : ℝ) * hs n ^ 5 = (n * hs n) * (hs n ^ 2) ^ 2 by ring,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ n * hs n) ((hs n ^ 2) ^ 2),
          Real.sqrt_sq (by positivity)]
        field_simp
      rw [e, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h5) (abs_nonneg _)
    have hz : Tendsto (fun n : ℕ => √C5 * |(A ∘ hs) n / hs n ^ 2|) atTop (𝓝 0) := by
      have := (hAn.abs.const_mul (√C5))
      simpa using this
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_gt_atTop 0, hnh5] with n hn h5
    rw [hAmean n hn, Real.norm_eq_abs]
    exact hb5 n h5
  -- second moment: `E gₙ²/n = ∫ K²(mT(x + hu) − h²B)²f(x + hu)du → 0`
  have hA2 : Tendsto (fun h => ∫ u, K u ^ 2 * ((mT (x + h * u) - h ^ 2 * B) ^ 2 * f (x + h * u)))
      (𝓝[>] 0) (𝓝 0) := by
    have hK2 : Integrable fun u => K u ^ 2 := hK.isKernel.integrable_sq
    suffices hlim0 : Tendsto (fun h => ∫ u, K u ^ 2 * ((mT (x + h * u) - h ^ 2 * B) ^ 2 *
        f (x + h * u))) (𝓝[>] 0) (𝓝 (∫ u, K u ^ 2 * ((0 : ℝ) * f x))) by simpa using hlim0
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => K u ^ 2 * ((1 + |B|) ^ 2 * (|f x| + 1))) ?_ ?_ (hK2.mul_const _) ?_
    · exact Eventually.of_forall fun h => ((hK.meas.pow_const 2).mul
        (((hmTm.comp (measurable_const.add (measurable_const.mul measurable_id))).sub
          measurable_const).pow_const 2 |>.mul (hM.f_meas.comp (measurable_const.add
            (measurable_const.mul measurable_id))))).aestronglyMeasurable
    · have hpos : (0 : ℝ) < min 1 (δ / (a + 1)) := lt_min one_pos (by
        have := hK.a_nonneg; positivity)
      filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
      refine Eventually.of_forall fun u => ?_
      have hh0 : 0 < h := hh.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      by_cases hu : a < |u|
      · rw [hK.supp u hu]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hhu : |x + h * u - x| < δ := by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hh0]
          have h2 := hh.2.trans_le (min_le_right _ _)
          rw [lt_div_iff₀ (by linarith [hK.a_nonneg])] at h2
          nlinarith [not_lt.1 hu, abs_nonneg u]
        have hh1 : h ≤ 1 := (hh.2.trans_le (min_le_left _ _)).le
        rw [abs_mul, abs_pow]
        refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
          (hfδ _ (hhu.trans_le (min_le_right _ _))) (abs_nonneg _) (by positivity)
        calc |mT (x + h * u) - h ^ 2 * B| ≤ |mT (x + h * u)| + |h ^ 2 * B| := abs_sub _ _
          _ ≤ 1 + |B| := by
            rw [abs_mul (h ^ 2) B, abs_of_nonneg (sq_nonneg h)]
            have : h ^ 2 ≤ 1 := by nlinarith
            nlinarith [hmTb (x + h * u), abs_nonneg B]
    · refine Eventually.of_forall fun u => ?_
      have hxu : Tendsto (fun h : ℝ => x + h * u) (𝓝[>] 0) (𝓝 x) := by
        have h1 : Tendsto (fun h : ℝ => x + h * u) (𝓝 0) (𝓝 (x + 0 * u)) :=
          tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
        simpa using h1.mono_left nhdsWithin_le_nhds
      have hh2 : Tendsto (fun h : ℝ => h ^ 2 * B) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun h : ℝ => h ^ 2 * B) (𝓝 0) (𝓝 (0 ^ 2 * B)) :=
          (tendsto_id.pow 2).mul_const B
        simpa using this.mono_left nhdsWithin_le_nhds
      have h1 := ((hmTc.tendsto.comp hxu).sub hh2).pow 2
      rw [hmTx, sub_zero] at h1
      have := tendsto_const_nhds (x := K u ^ 2) |>.mul (h1.mul (hfc.tendsto.comp hxu))
      simpa using this
  have hsq : Tendsto (fun n : ℕ => (∫ ω, g n ((Z 0 ω).1) ^ 2 ∂P) / n) atTop (𝓝 0) := by
    refine (hA2.comp hseq).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp := hb.pos n
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hnh : (0 : ℝ) < n * hs n := mul_pos hn' hp
    have hkm := ka_kernel_mean (hX.measurable 0) hM.f_meas hM.f_nonneg hlaw (hK.meas.pow_const 2)
      ((hmTm.sub (measurable_const (a := hs n ^ 2 * B))).pow_const 2) x hp
    have hsq : √(n * hs n) ^ 2 = n * hs n := Real.sq_sqrt hnh.le
    have e : ∀ ω, g n ((Z 0 ω).1) ^ 2 = (n / √(n * hs n)) ^ 2 * hs n *
        ((hs n)⁻¹ * K (((Z 0 ω).1 - x) / hs n) ^ 2 * (mT (Z 0 ω).1 - hs n ^ 2 * B) ^ 2) :=
      fun ω => by simp only [hgdef]; field_simp
    have hkm' : ∫ ω, (hs n)⁻¹ * K (((Z 0 ω).1 - x) / hs n) ^ 2 *
        (mT (Z 0 ω).1 - hs n ^ 2 * B) ^ 2 ∂P = ∫ u, K u ^ 2 *
          ((mT (x + hs n * u) - hs n ^ 2 * B) ^ 2 * f (x + hs n * u)) := hkm
    simp only [Function.comp_apply, e, integral_const_mul]
    rw [hkm', div_pow, hsq]
    field_simp
  have h := ka_wlln hM.xSample hgm hL2 hmean hsq
  refine TendstoInMeasure.congr' ?_ (EventuallyEq.refl _ _) h
  filter_upwards [hwin, eventually_gt_atTop 0] with n hn hn0
  refine Eventually.of_forall fun ω => ?_
  have hp := hb.pos n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnh : (0 : ℝ) < n * hs n := mul_pos hn' hp
  simp only [hgdef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hKwin n hn ((Z i ω).1)
  rw [mul_assoc (_ / _), this]
  field_simp

/-- The Lindeberg truncation bound used on p. 704: `1{ε ≤ |y|}y² ≤ ε^{2−r}|y|^r` for `r > 2`. -/
theorem norm_lind_ineq {ε r : ℝ} (hε : 0 < ε) (hr : 2 < r) (y : ℝ) :
    {z : ℝ | ε ≤ |z|}.indicator (fun z => z ^ 2) y ≤ ε ^ (2 - r) * |y| ^ r := by
  by_cases hy : ε ≤ |y|
  · rw [Set.indicator_of_mem (show y ∈ {z : ℝ | ε ≤ |z|} from hy)]
    have hy0 : 0 < |y| := hε.trans_le hy
    have h1 : |y| ^ (2 - r) ≤ ε ^ (2 - r) := Real.rpow_le_rpow_of_nonpos hε hy (by linarith)
    have h2 : y ^ 2 = |y| ^ r * |y| ^ (2 - r) := by
      rw [← Real.rpow_add hy0, show r + (2 - r) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        sq_abs]
    rw [h2, mul_comm (ε ^ (2 - r))]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (abs_nonneg _) _)
  · rw [Set.indicator_of_notMem (show y ∉ {z : ℝ | ε ≤ |z|} from hy)]
    exact mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- The CLT step of the proof of Theorem 19.9 (pp. 703–704): under (19.14),
`√(nh)ĝ(x) = Σ_{i<n} (nh)^{−1/2}K((Xᵢ − x)/h)eᵢ →d N(0, R_Kσ²(x)f(x))`, by F4's Lindeberg–Feller
theorem (the book's Theorem 6.4). -/
theorem norm_clt {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2) {K : ℝ → ℝ}
    {a : ℝ} (hK : IsBSKernel K a) {hs : ℕ → ℝ} (hb : IsBandwidth hs) {x : ℝ}
    (hfc : ContinuousAt f x) (hσc : ContinuousAt σ2 x) {r σb : ℝ}
    (hmb : CondMomentBound P Z x r σb) :
    TendstoInDistribution (fun (n : ℕ) ω => ∑ k : Fin n,
      (√(n * hs n))⁻¹ * (K (((Z k ω).1 - x) / hs n) * (Z k ω).2)) atTop id (fun _ => P)
      (gaussianReal 0 (roughness K * σ2 x * f x).toNNReal) := by
  obtain ⟨CK, hCK⟩ := hK.isKernel.bdd
  have hKb : ∀ u, |K u| ≤ CK := fun u => by rw [abs_of_nonneg (hK.isKernel.nonneg u)]; exact hCK u
  have hCK0 : 0 ≤ CK := (abs_nonneg _).trans (hKb 0)
  have hr := hmb.r_gt
  obtain ⟨δm, hδm, hmom⟩ := hmb.bound
  set c : ℕ → ℝ := fun n => (√(n * hs n))⁻¹ with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => inv_nonneg.2 (Real.sqrt_nonneg _)
  set φ : ℕ → ℝ × ℝ → ℝ := fun n z => c n * (K ((z.1 - x) / hs n) * z.2) with hφ
  have hKx : ∀ n, Measurable fun v : ℝ => K ((v - x) / hs n) := fun n =>
    hK.meas.comp ((measurable_id.sub_const x).div_const _)
  have hφm : ∀ n, Measurable (φ n) := fun n =>
    measurable_const.mul (((hKx n).comp measurable_fst).mul measurable_snd)
  have hid : ∀ n (k : ℕ), IdentDistrib (fun ω => φ n (Z k ω)) (fun ω => φ n (Z 0 ω)) P P :=
    fun n k => (hM.sample.identDistrib k).comp (hφm n)
  have hL20 : ∀ n, MemLp (fun ω => φ n (Z 0 ω)) 2 P := fun n => by
    refine (hM.err_sq.const_mul (c n * CK)).of_le
      ((hφm n).comp (hM.sample.measurable 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [hφ, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 n),
      abs_of_nonneg (mul_nonneg (hc0 n) hCK0)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKb _) (hc0 n)) (abs_nonneg _)
  have hL2 : ∀ n (k : ℕ), MemLp (fun ω => φ n (Z k ω)) 2 P := fun n k =>
    (hid n k).memLp_iff.2 (hL20 n)
  have hmean0 : ∀ n, ∫ ω, φ n (Z 0 ω) ∂P = 0 := fun n => by
    simp only [hφ]
    rw [integral_const_mul]
    have := hM.cond_mean _ (hKx n) ⟨CK, fun v => hKb _⟩
    rw [this, mul_zero]
  have hseq := ka_tendsto_nhdsGT hb.pos hb.to_zero
  refine lindeberg_clt (P := fun _ => P) (X := fun n (k : Fin n) ω => φ n (Z k ω))
    (fun n k => (hφm n).comp (hM.sample.measurable k)) (fun n => ?_) (fun n k => hL2 n k)
    (fun n k => by rw [(hid n k).integral_eq]; exact hmean0 n) ?_ ?_
  · exact (hM.sample.indep.precomp (g := fun k : Fin n => (k : ℕ)) Fin.val_injective).comp
      (fun _ => φ n) (fun _ => hφm n)
  · -- the variance condition
    have hLi2 : Integrable fun u => K u ^ 2 := hK.isKernel.integrable_sq
    obtain ⟨δ, hδ, hσf⟩ := ka_local_bound (hσc.mul hfc)
    have hlim := (ka_approx hLi2 hK.a_nonneg (fun u hu => by rw [hK.supp u hu]; ring)
      (hM.σ2_meas.mul hM.f_meas) (hσc.mul hfc) hδ hσf).comp hseq
    have hR : 0 ≤ roughness K * σ2 x * f x ∨ roughness K * σ2 x * f x < 0 := le_or_gt 0 _
    have hval : (∫ u, K u ^ 2) * ((σ2 * f) x) = roughness K * σ2 x * f x := by
      rw [roughness, Pi.mul_apply]; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp := hb.pos n
    have hnh : (0 : ℝ) < n * hs n := mul_pos (by exact_mod_cast hn) hp
    have hc2 : c n ^ 2 = (n * hs n)⁻¹ := by
      rw [hc, inv_pow, Real.sq_sqrt hnh.le]
    have hterm : ∀ k : Fin n, ∫ ω, φ n (Z k ω) ^ 2 ∂P = ∫ ω, φ n (Z 0 ω) ^ 2 ∂P := fun k =>
      ((hid n k).comp (measurable_id.pow_const 2)).integral_eq
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcv := hM.cond_var (fun v => K ((v - x) / hs n) ^ 2) ((hKx n).pow_const 2)
      ⟨CK ^ 2, fun v => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hKb _) 2⟩
    have hkm := ka_kernel_mean (hM.sample.measurable 0 |>.fst) hM.f_meas hM.f_nonneg hM.density
      (hK.meas.pow_const 2) hM.σ2_meas x hp
    have e1 : ∀ ω, φ n (Z 0 ω) ^ 2 = c n ^ 2 * (K (((Z 0 ω).1 - x) / hs n) ^ 2 * (Z 0 ω).2 ^ 2) :=
      fun ω => by simp only [hφ]; ring
    have e2 : ∫ ω, K (((Z 0 ω).1 - x) / hs n) ^ 2 * σ2 (Z 0 ω).1 ∂P =
        hs n * ∫ ω, (hs n)⁻¹ * K (((Z 0 ω).1 - x) / hs n) ^ 2 * σ2 (Z 0 ω).1 ∂P := by
      rw [← integral_const_mul]; congr 1; funext ω; field_simp
    simp only [Function.comp_apply, e1, integral_const_mul]
    rw [hcv, e2, hkm, hc2]
    simp only [Pi.mul_apply]
    field_simp
  · -- the Lindeberg condition, from (19.14)
    intro ε hε
    have hKr : Measurable fun u => K u ^ r := hK.meas.pow_const r
    have hKrb : ∀ u, |K u ^ r| ≤ CK ^ r := fun u => by
      rw [abs_of_nonneg (Real.rpow_nonneg (hK.isKernel.nonneg u) _)]
      exact Real.rpow_le_rpow (hK.isKernel.nonneg u) (hCK u) (by linarith)
    have hKrs : ∀ u, a < |u| → K u ^ r = 0 := fun u hu => by
      rw [hK.supp u hu, Real.zero_rpow (by linarith)]
    have hKri := ka_integrable_of_bdd hKr hKrb hKrs
    obtain ⟨δf, hδf, hfδ⟩ := ka_local_bound hfc
    have hJ := (ka_approx hKri hK.a_nonneg hKrs hM.f_meas hfc hδf hfδ).comp hseq
    -- the bound `(nh)^{1 − r/2} · ε^{2−r} σ̄ J(h) → 0`
    have hpow : Tendsto (fun n : ℕ => ((n : ℝ) * hs n) ^ (-(r / 2 - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp hb.nh_top
    have hbound := (hpow.mul ((hJ.const_mul (σb * ε ^ (2 - r)))))
    rw [zero_mul] at hbound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun n => Finset.sum_nonneg fun k _ => integral_nonneg fun ω =>
        Set.indicator_nonneg (fun z _ => sq_nonneg z) _) ?_
    have hwin : ∀ᶠ n in atTop, hs n * (a + 1) < δm := by
      have := hb.to_zero.eventually (gt_mem_nhds (show (0 : ℝ) < δm / (a + 1) by
        have := hK.a_nonneg; positivity))
      filter_upwards [this] with n hn
      rwa [lt_div_iff₀ (by linarith [hK.a_nonneg])] at hn
    filter_upwards [hwin, eventually_gt_atTop 0] with n hn hn0
    have hp := hb.pos n
    have hnh : (0 : ℝ) < n * hs n := mul_pos (by exact_mod_cast hn0) hp
    -- the test function `ψ(v) = K((v − x)/h)^r`, supported in `|v − x| < δm`
    set ψ : ℝ → ℝ := fun v => K ((v - x) / hs n) ^ r with hψ
    have hψm : Measurable ψ := hKr.comp ((measurable_id.sub_const x).div_const _)
    have hψ0 : ∀ v, 0 ≤ ψ v := fun v => Real.rpow_nonneg (hK.isKernel.nonneg _) _
    have hψb : ∃ C, ∀ v, ψ v ≤ C := ⟨CK ^ r, fun v => (le_abs_self _).trans (hKrb _)⟩
    have hψs : ∀ v, δm ≤ |v - x| → ψ v = 0 := fun v hv => by
      refine hKrs _ ?_
      rw [abs_div, abs_of_pos hp, lt_div_iff₀ hp]
      nlinarith [hK.a_nonneg]
    obtain ⟨hint, hle⟩ := hmom ψ hψm hψ0 hψb hψs
    have hterm : ∀ k : Fin n, ∫ ω, {z : ℝ | ε ≤ |z|}.indicator (fun z => z ^ 2) (φ n (Z k ω)) ∂P
        = ∫ ω, {z : ℝ | ε ≤ |z|}.indicator (fun z => z ^ 2) (φ n (Z 0 ω)) ∂P := fun k =>
      ((hid n k).comp ((measurable_id.pow_const 2).indicator
        (measurableSet_le measurable_const continuous_abs.measurable))).integral_eq
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- pointwise bound and integration
    have hpt : ∀ ω, {z : ℝ | ε ≤ |z|}.indicator (fun z => z ^ 2) (φ n (Z 0 ω)) ≤
        ε ^ (2 - r) * (c n ^ r * (ψ (Z 0 ω).1 * |(Z 0 ω).2| ^ r)) := fun ω => by
      refine (norm_lind_ineq hε hr _).trans (le_of_eq ?_)
      simp only [hφ, hψ, abs_mul, abs_of_nonneg (hc0 n),
        abs_of_nonneg (hK.isKernel.nonneg _)]
      rw [Real.mul_rpow (hc0 n) (mul_nonneg (hK.isKernel.nonneg _) (abs_nonneg _)),
        Real.mul_rpow (hK.isKernel.nonneg _) (abs_nonneg _)]
    have hLint : Integrable (fun ω => {z : ℝ | ε ≤ |z|}.indicator (fun z => z ^ 2)
        (φ n (Z 0 ω))) P := by
      refine (hL20 n).integrable_sq.mono' ?_ (Eventually.of_forall fun ω => ?_)
      · exact (((measurable_id.pow_const 2).indicator (measurableSet_le measurable_const
          continuous_abs.measurable)).comp
            ((hφm n).comp (hM.sample.measurable 0))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun z _ => sq_nonneg z) _)]
        by_cases h : φ n (Z 0 ω) ∈ {z : ℝ | ε ≤ |z|}
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact sq_nonneg _
    have hint2 := (hint.const_mul (c n ^ r)).const_mul (ε ^ (2 - r))
    have hmono := integral_mono hLint hint2 hpt
    rw [integral_const_mul, integral_const_mul] at hmono
    have hkm := ka_kernel_mean (hM.sample.measurable 0 |>.fst) hM.f_meas hM.f_nonneg hM.density
      hKr (measurable_const (a := (1 : ℝ))) x hp
    have hEψ : ∫ ω, ψ (Z 0 ω).1 ∂P = hs n * ∫ u, K u ^ r * (1 * f (x + hs n * u)) := by
      rw [← hkm, ← integral_const_mul]; congr 1; funext ω; simp only [hψ]; field_simp
    have hcr : (n : ℝ) * c n ^ r * hs n = ((n : ℝ) * hs n) ^ (-(r / 2 - 1)) := by
      change (n : ℝ) * ((√(n * hs n))⁻¹) ^ r * hs n = _
      rw [Real.sqrt_eq_rpow, Real.inv_rpow (Real.rpow_nonneg hnh.le _),
        ← Real.rpow_mul hnh.le, ← Real.rpow_neg hnh.le]
      rw [show (n : ℝ) * ((n * hs n) ^ (-(1 / 2 * r))) * hs n =
        (n * hs n) ^ (1 : ℝ) * (n * hs n) ^ (-(1 / 2 * r)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hnh]
      congr 1; ring
    have hσb0 : 0 ≤ σb * ∫ ω, ψ (Z 0 ω).1 ∂P := (integral_nonneg fun ω =>
      mul_nonneg (hψ0 _) (Real.rpow_nonneg (abs_nonneg _) _)).trans hle
    calc (n : ℝ) * ∫ ω, {z : ℝ | ε ≤ |z|}.indicator (fun z => z ^ 2) (φ n (Z 0 ω)) ∂P
        ≤ n * (ε ^ (2 - r) * (c n ^ r * (σb * ∫ ω, ψ (Z 0 ω).1 ∂P))) := by
          refine mul_le_mul_of_nonneg_left (hmono.trans ?_) (Nat.cast_nonneg n)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle
            (Real.rpow_nonneg (hc0 n) _)) (Real.rpow_nonneg hε.le _)
      _ = ((n : ℝ) * hs n) ^ (-(r / 2 - 1)) * (σb * ε ^ (2 - r) *
          ((fun h => ∫ u, K u ^ r * f (x + h * u)) ∘ hs) n) := by
          rw [hEψ, ← hcr]
          simp only [Function.comp_apply, one_mul]
          ring

/-- The NW estimator from the first `n` observations is measurable. -/
theorem nwSample_measurable {Z : ℕ → Ω → ℝ × ℝ} (hZ : ∀ i, Measurable (Z i)) {K : ℝ → ℝ}
    (hK : Measurable K) {m : ℝ → ℝ} (hm : Measurable m) (x : ℝ) (hs : ℕ → ℝ) (n : ℕ) :
    Measurable (nwSample K Z m x hs n) := by
  unfold nwSample nw
  refine (Finset.measurable_sum _ fun i _ => ?_).div (Finset.measurable_sum _ fun i _ => ?_)
  · exact (hK.comp (((hZ i).fst.sub_const x).div_const _)).mul
      ((hm.comp (hZ i).fst).add (hZ i).snd)
  · exact hK.comp (((hZ i).fst.sub_const x).div_const _)

omit [IsProbabilityMeasure P] in
/-- Two sequences that agree wherever `Fₙ ≠ 0`, with `Fₙ →p c ≠ 0`, differ by `o_p(1)`. -/
theorem norm_eq_off_null {T V F : ℕ → Ω → ℝ} {c : ℝ}
    (hF : TendstoInMeasure P F atTop (fun _ => c)) (hc : c ≠ 0)
    (hTV : ∀ᶠ n in atTop, ∀ ω, F n ω ≠ 0 → T n ω = V n ω) :
    TendstoInMeasure P (T - V) atTop 0 := by
  rw [tendstoInMeasure_iff_dist] at hF ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hF |c| (abs_pos.2 hc))
    (Eventually.of_forall fun n => bot_le) ?_
  filter_upwards [hTV] with n hn
  refine measure_mono fun ω hω => ?_
  by_cases h : F n ω = 0
  · change |c| ≤ dist (F n ω) c
    rw [h, dist_comm, dist_zero_right, Real.norm_eq_abs]
  · exfalso
    have hω' : ε ≤ dist ((T - V) n ω) ((0 : Ω → ℝ) ω) := hω
    rw [Pi.sub_apply, Pi.sub_apply, hn ω h, sub_self, Pi.zero_apply, dist_self] at hω'
    linarith

/-- **Theorem 19.9** (Hansen, p. 688), Nadaraya–Watson part: under the model, a normalized
kernel with bounded support, `hₙ → 0`, `nhₙ → ∞`, `nhₙ⁵ = O(1)` (19.15), the conditional moment
bound (19.14), `m` differentiable near `x` with `m'` differentiable at `x`, `f` differentiable
at `x` with `f(x) > 0`, and `σ²` continuous at `x`,
`√(nh)(m̂_nw(x) − m(x) − h²B_nw(x)) →d N(0, R_Kσ²(x)/f(x))`. -/
theorem theorem_19_9 {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2) {K : ℝ → ℝ}
    {a : ℝ} (hK : IsBSKernel K a) (hKn : IsNormalizedKernel K) {hs : ℕ → ℝ} (hb : IsBandwidth hs)
    {C5 : ℝ} (hnh5 : ∀ᶠ n : ℕ in atTop, (n : ℝ) * hs n ^ 5 ≤ C5) {m m' : ℝ → ℝ} (hm : Measurable m)
    {x m₂ f₁ : ℝ} (hd : ∀ᶠ v in 𝓝 x, HasDerivAt m (m' v) v) (hd2 : HasDerivAt m' m₂ x)
    (hf1 : HasDerivAt f f₁ x) (hfx : 0 < f x) (hσc : ContinuousAt σ2 x) {r σb : ℝ}
    (hmb : CondMomentBound P Z x r σb) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n * hs n) *
      (nwSample K Z m x hs n ω - m x - hs n ^ 2 * biasNW (m' x) m₂ (f x) f₁)) atTop id
      (fun _ => P) (gaussianReal 0 (roughness K * σ2 x / f x).toNNReal) := by
  set B := biasNW (m' x) m₂ (f x) f₁ with hB
  have hfc : ContinuousAt f x := hf1.continuousAt
  obtain ⟨CK, hCK⟩ := hK.isKernel.bdd
  have hKb : ∀ u, |K u| ≤ CK := fun u => by rw [abs_of_nonneg (hK.isKernel.nonneg u)]; exact hCK u
  have hZm := hM.sample.measurable
  have hKx : ∀ n, Measurable fun v : ℝ => K ((v - x) / hs n) := fun n =>
    hK.meas.comp ((measurable_id.sub_const x).div_const _)
  have hS := norm_clt hM hK hb hfc hσc hmb
  have hD := norm_bias_step hM hK hKn hb hnh5 hm hd hd2 hf1 hfx
  set S : ℕ → Ω → ℝ := fun n ω => ∑ k : Fin n,
    (√(n * hs n))⁻¹ * (K (((Z k ω).1 - x) / hs n) * (Z k ω).2) with hSdef
  set D : ℕ → Ω → ℝ := fun n ω => (√(n * hs n))⁻¹ * ∑ i ∈ range n,
    K (((Z i ω).1 - x) / hs n) * (m (Z i ω).1 - m x - hs n ^ 2 * B) with hDdef
  have hDm : ∀ n, AEMeasurable (D n) P := fun n =>
    (measurable_const.mul (Finset.measurable_sum _ fun i _ => ((hKx n).comp (hZm i).fst).mul
      (((hm.comp (hZm i).fst).sub_const _).sub_const _))).aemeasurable
  have hW := eq_2_1_7 hS hD hDm
  -- `f̂⁻¹ →p f(x)⁻¹`
  set F : ℕ → Ω → ℝ := fun n ω => (n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)
    with hFdef
  have hF : TendstoInMeasure P F atTop (fun _ => f x) :=
    ka_density_consistent hM.xSample hM.f_meas hM.f_nonneg hM.density hfc hK.meas hKb
      hK.a_nonneg hK.supp hK.isKernel.integral_one hb.pos hb.to_zero hb.nh_top
  have hFm : ∀ n, Measurable (F n) := fun n =>
    measurable_const.mul (Finset.measurable_sum _ fun i _ => (hKx n).comp (hZm i).fst)
  have hinv : TendstoInMeasure P (fun n ω => (F n ω)⁻¹) atTop (fun _ => (f x)⁻¹) := by
    have h1 := cmt_plim_div (modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_const_nhds (x := (1 : ℝ)))) hF hfx.ne'
    simpa [one_div] using h1
  have hV := hW.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun p : ℝ × ℝ => p.1 * p.2)
    continuous_mul hinv (fun n => ((hFm n).inv).aemeasurable)
  -- `T − V →p 0`
  have hTV : ∀ᶠ n in atTop, ∀ ω, F n ω ≠ 0 →
      √(n * hs n) * (nwSample K Z m x hs n ω - m x - hs n ^ 2 * B) =
        (S n ω + D n ω) * (F n ω)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    intro ω hF0
    have hp := hb.pos n
    have hnh : (0 : ℝ) < n * hs n := mul_pos (by exact_mod_cast hn) hp
    have hsp : 0 < √(n * hs n) := Real.sqrt_pos.2 hnh
    have hsq : √(n * hs n) * √(n * hs n) = n * hs n := Real.mul_self_sqrt hnh.le
    rw [cons_nw_decomp K Z m x hs n hp ω]
    have eS : S n ω = (√(n * hs n))⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (Z i ω).2 :=
      by simp only [hSdef]; rw [Fin.sum_univ_eq_sum_range (fun i => (√(n * hs n))⁻¹ *
        (K (((Z i ω).1 - x) / hs n) * (Z i ω).2)), Finset.mul_sum]
    have eD : D n ω = (√(n * hs n))⁻¹ * ((∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) *
        (m (Z i ω).1 - m x)) - hs n ^ 2 * B * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) := by
      simp only [hDdef]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [eS, eD]
    simp only [hFdef] at hF0 ⊢
    generalize (∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) = S1 at hF0 ⊢
    generalize (∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (m (Z i ω).1 - m x)) = S2
    generalize (∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (Z i ω).2) = S3
    have hS1 : S1 ≠ 0 := fun h => hF0 (by rw [h, mul_zero])
    field_simp
    rw [Real.sq_sqrt hnh.le]
    ring
  have hdiff := norm_eq_off_null hF hfx.ne' (T := fun n ω => √(n * hs n) *
      (nwSample K Z m x hs n ω - m x - hs n ^ 2 * B))
    (V := fun n ω => (S n ω + D n ω) * (F n ω)⁻¹) hTV
  have hT := tendstoInDistribution_of_tendstoInMeasure_sub _ _ hV hdiff (fun n =>
    (measurable_const.mul (((nwSample_measurable hZm hK.meas hm x hs n).sub_const _).sub_const
      _)).aemeasurable)
  -- identify the limit law
  have hlaw : (gaussianReal 0 (roughness K * σ2 x * f x).toNNReal).map (fun z => z * (f x)⁻¹) =
      (gaussianReal 0 (roughness K * σ2 x / f x).toNNReal).map id := by
    rw [Measure.map_id, gaussianReal_map_mul_const, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    rw [show roughness K * σ2 x / f x = (f x)⁻¹ ^ 2 * (roughness K * σ2 x * f x) by
      field_simp, Real.toNNReal_mul (sq_nonneg _), NNReal.coe_mul,
      Real.coe_toNNReal _ (sq_nonneg _)]
  refine ⟨hT.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert hT.tendsto using 3
  congr 1
  exact Subtype.ext hlaw.symm

/-- **Theorem 19.10** (Hansen, p. 689), Nadaraya–Watson part: under the conditions of
Theorem 19.9 and the undersmoothing condition `nhₙ⁵ → 0`,
`√(nh)(m̂_nw(x) − m(x)) →d N(0, R_Kσ²(x)/f(x))`. -/
theorem theorem_19_10 {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2) {K : ℝ → ℝ}
    {a : ℝ} (hK : IsBSKernel K a) (hKn : IsNormalizedKernel K) {hs : ℕ → ℝ} (hb : IsBandwidth hs)
    (hus : Tendsto (fun n : ℕ => (n : ℝ) * hs n ^ 5) atTop (𝓝 0)) {m m' : ℝ → ℝ}
    (hm : Measurable m) {x m₂ f₁ : ℝ} (hd : ∀ᶠ v in 𝓝 x, HasDerivAt m (m' v) v)
    (hd2 : HasDerivAt m' m₂ x) (hf1 : HasDerivAt f f₁ x) (hfx : 0 < f x)
    (hσc : ContinuousAt σ2 x) {r σb : ℝ} (hmb : CondMomentBound P Z x r σb) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n * hs n) * (nwSample K Z m x hs n ω - m x))
      atTop id (fun _ => P) (gaussianReal 0 (roughness K * σ2 x / f x).toNNReal) := by
  have hC5 : ∀ᶠ n : ℕ in atTop, (n : ℝ) * hs n ^ 5 ≤ 1 :=
    (hus.eventually (gt_mem_nhds one_pos)).mono fun n hn => hn.le
  have h9 := theorem_19_9 hM hK hKn hb hC5 hm hd hd2 hf1 hfx hσc hmb
  set B := biasNW (m' x) m₂ (f x) f₁
  -- the bias term `√(nh)h²B = √(nh⁵)B → 0`
  have hbias : Tendsto (fun n : ℕ => √(n * hs n) * (hs n ^ 2 * B)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => √((n : ℝ) * hs n ^ 5) * B) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hus).mul_const B
      simpa using this
    refine h1.congr fun n => ?_
    have hp := hb.pos n
    rw [show (n : ℝ) * hs n ^ 5 = (n * hs n) * (hs n ^ 2) ^ 2 by ring,
      Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
    · ring
  have hY := modes_tendstoInMeasure_of_tendsto_const (P := P) hbias
  have h := eq_2_1_7 h9 hY (fun n => aemeasurable_const)
  have e : (fun (n : ℕ) ω => √(n * hs n) * (nwSample K Z m x hs n ω - m x)) =
      fun (n : ℕ) ω => √(n * hs n) * (nwSample K Z m x hs n ω - m x - hs n ^ 2 * B) +
        √(n * hs n) * (hs n ^ 2 * B) := by
    funext n ω; ring
  rw [e]
  exact h

end Hansen.NonparametricRegression
