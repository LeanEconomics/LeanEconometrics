/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.VectorStochIntLimit
import HANNonStationaryTimeSeries.VectorGram
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Non-stationary VARs and the Johansen trace statistic: vector limits

Hansen, *Econometrics*, §16.16, Theorem 16.16 (p. 577), and §16.21, Theorem 16.22 (p. 588), for
an `m`-dimensional random walk `Y_k = S_k = e_0 + ⋯ + e_{k−1}` driven by a strictly stationary
ergodic vector martingale difference sequence with `Σ = E e_t e_t' = AAᵀ`, `det A ≠ 0`.

* Joint sample moments (`vur_moments_tendsto`): `(S_n(·), n⁻¹ Σ S_k e_k', n⁻² Σ S_k S_k')
  ⇒ (B, ∫B dB', ∫BB')` with `B = AW` (Theorem 16.6, vector case `theorem_16_6_vec`, and the
  polygonal approximation of the sample second moments).
* Theorem 16.16 for `p = 1` (`theorem_16_16_p1`): the least squares coefficient `Â` of the levels
  VAR `ΔY_t = AY_{t−1} + e_t` with `A = 0` satisfies `nÂ ⇒ (∫dB B')(∫BB')⁻¹
  = A(∫dW W')(∫WW')⁻¹A⁻¹`; Hansen's `Σ^{1/2}(∫dW W')(∫WW')⁻¹Σ^{−1/2}` for `A = Σ^{1/2}`.
* Theorem 16.22 for `r = 0`, Trend Model 1, no lagged differences (`theorem_16_22_trace`): the
  trace statistic `n tr(S₀₀⁻¹S₀₁S₁₁⁻¹S₁₀) = n Σ_j λ̂_j`, the first-order form of
  `LR(0) = −n Σ_j log(1 − λ̂_j)` (Hansen's proof sketch, p. 597, `joh_log_approx`), converges in
  distribution to `tr[∫dW W'(∫WW')⁻¹∫W dW']`, free of `Σ`.

The continuous mapping theorem is applied with a null discontinuity set (F4's `theorem_6_7`):
`∫WW'` is almost surely invertible (`vgr_ae_det_lin_ne_zero`).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal Matrix

variable {ι : Type*} {Ω : Type*} [MeasurableSpace Ω]

/-- `∫₀¹ F F'`, the Gram matrix of a vector path. -/
noncomputable def vurGram (F : ι → C(unitInterval, ℝ)) : ι → ι → ℝ :=
  fun a b => spr_cross (F a) (F b)

/-- `n⁻² Σ_{k<n} S_k S_k'`. -/
noncomputable def vurSS (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : ι → ι → ℝ :=
  fun a b => (1 / (n : ℝ) ^ 2) * ∑ k ∈ range n, (∑ i ∈ range k, e i ω a) * ∑ i ∈ range k, e i ω b

/-- `n⁻¹ Σ_{k<n} e_k e_k'`. -/
noncomputable def vurS00 (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : ι → ι → ℝ :=
  fun a b => (1 / (n : ℝ)) * ∑ k ∈ range n, e k ω a * e k ω b

/-- The Gram matrix is a continuous functional of the path. -/
theorem vur_continuous_gram : Continuous (vurGram (ι := ι)) := by
  unfold vurGram
  refine continuous_pi fun a => continuous_pi fun b => ?_
  have h := spr_continuous_cross.comp
    ((continuous_apply (A := fun _ : ι => C(unitInterval, ℝ)) a).prodMk (continuous_apply b))
  exact h

omit [MeasurableSpace Ω] in
/-- Polygonal approximation of a sample cross moment: for `n > 0` and increments of `s`, `t`
bounded by `μ`, `|∫₀¹ X_s X_t − n⁻¹ Σ_{k<n} s_k t_k| ≤ 2μ(‖X_s‖ + ‖X_t‖)`, `X = polygonal n ·`. -/
theorem vur_cross_sub_le {n : ℕ} (hn : 0 < n) (s t : ℕ → ℝ) {μ : ℝ}
    (hs : ∀ k < n, |s (k + 1) - s k| ≤ μ) (ht : ∀ k < n, |t (k + 1) - t k| ≤ μ) :
    |spr_cross (polygonal n s) (polygonal n t) - (1 / (n : ℝ)) * ∑ k ∈ range n, s k * t k| ≤
      2 * μ * (‖polygonal n s‖ + ‖polygonal n t‖) := by
  have hμ0 : 0 ≤ μ := (abs_nonneg _).trans (hs 0 hn)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := psum_wSqInt_sub hn (s + t)
  have hm := psum_wSqInt_sub hn (s - t)
  rw [polygonal_add] at hp
  rw [polygonal_sub] at hm
  have hD : ∀ u : ℕ → ℝ, (∀ k < n, |u (k + 1) - u k| ≤ 2 * μ) →
      (1 / (n : ℝ)) * ∑ k ∈ range n, |u (k + 1) - u k| ≤ 2 * μ := by
    intro u hu
    rw [one_div, inv_mul_le_iff₀ hnr]
    calc ∑ k ∈ range n, |u (k + 1) - u k| ≤ ∑ _k ∈ range n, 2 * μ :=
          Finset.sum_le_sum fun k hk => hu k (mem_range.1 hk)
      _ = n * (2 * μ) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
  have hDp := hD (s + t) fun k hk => by
    simp only [Pi.add_apply]
    calc |s (k + 1) + t (k + 1) - (s k + t k)| = |(s (k + 1) - s k) + (t (k + 1) - t k)| := by
          ring_nf
      _ ≤ 2 * μ := (abs_add_le _ _).trans (by linarith [hs k hk, ht k hk])
  have hDm := hD (s - t) fun k hk => by
    simp only [Pi.sub_apply]
    calc |s (k + 1) - t (k + 1) - (s k - t k)| = |(s (k + 1) - s k) - (t (k + 1) - t k)| := by
          ring_nf
      _ ≤ 2 * μ := (abs_sub _ _).trans (by linarith [hs k hk, ht k hk])
  have hNp : ‖polygonal n s + polygonal n t‖ ≤ ‖polygonal n s‖ + ‖polygonal n t‖ := norm_add_le _ _
  have hNm : ‖polygonal n s - polygonal n t‖ ≤ ‖polygonal n s‖ + ‖polygonal n t‖ := norm_sub_le _ _
  have e1 : spr_cross (polygonal n s) (polygonal n t) - (1 / (n : ℝ)) * ∑ k ∈ range n, s k * t k
      = ((wSqInt (polygonal n s + polygonal n t) - (1 / (n : ℝ)) * ∑ k ∈ range n, (s + t) k ^ 2)
        - (wSqInt (polygonal n s - polygonal n t) -
          (1 / (n : ℝ)) * ∑ k ∈ range n, (s - t) k ^ 2)) / 4 := by
    rw [spr_cross_polar]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show ∑ k ∈ range n, s k * t k = (∑ k ∈ range n, (s k + t k) ^ 2 -
      ∑ k ∈ range n, (s k - t k) ^ 2) / 4 by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by ring]
    ring
  rw [e1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
  refine (abs_sub _ _).trans ?_
  have h1 : 2 * ‖polygonal n s + polygonal n t‖ *
      ((1 / (n : ℝ)) * ∑ k ∈ range n, |(s + t) (k + 1) - (s + t) k|) ≤
      2 * (‖polygonal n s‖ + ‖polygonal n t‖) * (2 * μ) :=
    mul_le_mul (by linarith) hDp (by positivity) (by positivity)
  have h2 : 2 * ‖polygonal n s - polygonal n t‖ *
      ((1 / (n : ℝ)) * ∑ k ∈ range n, |(s - t) (k + 1) - (s - t) k|) ≤
      2 * (‖polygonal n s‖ + ‖polygonal n t‖) * (2 * μ) :=
    mul_le_mul (by linarith) hDm (by positivity) (by positivity)
  linarith

/-- The largest normalised innovation `μ_n = n^{−1/2} max_{k≤n} ‖e_k‖` tends to zero in
probability. -/
theorem vur_mu_tendsto [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℕ → Ω → ι → ℝ} (he : ∀ k, Measurable (e k)) (hst : IsStrictlyStationary P e)
    (herg : IsErgodicProc P e) (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      (range (n + 1)).sup' nonempty_range_add_one (fun k => ‖e k ω‖)) atTop 0 := by
  have hμm : ∀ n : ℕ, Measurable fun ω => (√(n : ℝ))⁻¹ *
      (range (n + 1)).sup' nonempty_range_add_one (fun k => ‖e k ω‖) := fun n =>
    measurable_const.mul (by
      have := Finset.measurable_sup' (s := range (n + 1)) nonempty_range_add_one
        (f := fun k ω => ‖e k ω‖) fun k _ => (he k).norm
      convert this using 1
      funext ω
      rw [Finset.sup'_apply])
  refine tendstoInMeasure_of_tendsto_ae (fun n => (hμm n).aestronglyMeasurable) ?_
  filter_upwards [vfc_max_small he hst herg hL] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hω (ε / 2) (by positivity)).and
    (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hb, hn0⟩ := hN n hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  rw [Pi.zero_apply, Real.dist_eq, sub_zero]
  rw [abs_of_nonneg (mul_nonneg (by positivity) ((norm_nonneg _).trans
    (le_sup' (fun k => ‖e k ω‖) (mem_range.2 (Nat.succ_pos n)))))]
  have hsup : (range (n + 1)).sup' nonempty_range_add_one (fun k => ‖e k ω‖) ≤
      ε / 2 * √(n : ℝ) := by
    refine sup'_le _ _ fun k hk => ?_
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => by
      rw [Real.norm_eq_abs]; exact hb c k (Nat.lt_succ_iff.1 (mem_range.1 hk))
  calc (√(n : ℝ))⁻¹ * (range (n + 1)).sup' nonempty_range_add_one (fun k => ‖e k ω‖)
      ≤ (√(n : ℝ))⁻¹ * (ε / 2 * √(n : ℝ)) := mul_le_mul_of_nonneg_left hsup (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

omit [MeasurableSpace Ω] in
/-- Domination for real sequences, from some index on. -/
theorem vur_tendstoInMeasure_of_abs_le [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℝ} (hg : TendstoInMeasure P g atTop 0)
    (hfg : ∀ n, 0 < n → ∀ ω, |f n ω| ≤ g n ω) : TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg ε hε)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
  exact hω.trans ((hfg n hn ω).trans (le_abs_self _))

/-- **The sample second moments are close to the path functional**:
`n⁻² Σ S_k S_k' − ∫₀¹ S_n S_n' →p 0`. -/
theorem vur_SS_sub_tendsto [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℕ → Ω → ι → ℝ} (he : ∀ k, Measurable (e k)) (hst : IsStrictlyStationary P e)
    (herg : IsErgodicProc P e) (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P)
    (hOp : IsOpOne P (vfcPsp e)) :
    TendstoInMeasure P (fun n ω => vurSS e n ω - vurGram (vfcPsp e n ω)) atTop 0 := by
  set μ : ℕ → Ω → ℝ := fun n ω => (√(n : ℝ))⁻¹ *
    (range (n + 1)).sup' nonempty_range_add_one (fun k => ‖e k ω‖) with hμ
  have hμ0 := vur_mu_tendsto he hst herg hL
  have hv : IsOpOne P (fun n ω => ‖vfcPsp e n ω‖) := fun ε hε =>
    (hOp ε hε).imp fun M h => by simpa using h
  have hprod := stochorder_isop_mul_isOpOne hμ0 hv
  have hprod4 : TendstoInMeasure P (fun n ω => 4 * (μ n ω * ‖vfcPsp e n ω‖)) atTop 0 := by
    have h := theorem_6_6 (c := (0 : ℝ)) hprod (g := fun x => 4 * x) (by fun_prop)
    simp only [mul_zero] at h
    exact h
  refine vsl_tendstoInMeasure_pi fun a => vsl_tendstoInMeasure_pi fun b => ?_
  refine vur_tendstoInMeasure_of_abs_le hprod4 fun n hn ω => ?_
  have hinc : ∀ (c : ι), ∀ k < n, |(∑ i ∈ range (k + 1), e i ω c) / √(n : ℝ) -
      (∑ i ∈ range k, e i ω c) / √(n : ℝ)| ≤ μ n ω := by
    intro c k hk
    rw [← sub_div, sum_range_succ, add_sub_cancel_left, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul, hμ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_le_pi_norm (e k ω) c).trans ?_
    exact le_sup' (fun k => ‖e k ω‖) (mem_range.2 (by omega))
  have h := vur_cross_sub_le hn (fun k => (∑ i ∈ range k, e i ω a) / √(n : ℝ))
    (fun k => (∑ i ∈ range k, e i ω b) / √(n : ℝ)) (hinc a) (hinc b)
  have hSS : vurSS e n ω a b = (1 / (n : ℝ)) * ∑ k ∈ range n,
      (∑ i ∈ range k, e i ω a) / √(n : ℝ) * ((∑ i ∈ range k, e i ω b) / √(n : ℝ)) := by
    unfold vurSS
    rw [show (1 : ℝ) / (n : ℝ) ^ 2 = 1 / n * (1 / n) by ring, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    ring
  have hna : ‖vfcPsp e n ω a‖ ≤ ‖vfcPsp e n ω‖ := norm_le_pi_norm (vfcPsp e n ω) a
  have hnb : ‖vfcPsp e n ω b‖ ≤ ‖vfcPsp e n ω‖ := norm_le_pi_norm (vfcPsp e n ω) b
  have hμn : 0 ≤ μ n ω := mul_nonneg (by positivity) ((norm_nonneg _).trans
    (le_sup' (fun k => ‖e k ω‖) (mem_range.2 (Nat.succ_pos n))))
  simp only [Pi.sub_apply, vurGram]
  rw [hSS, abs_sub_comm]
  refine h.trans ?_
  change 2 * μ n ω * (‖vfcPsp e n ω a‖ + ‖vfcPsp e n ω b‖) ≤ 4 * (μ n ω * ‖vfcPsp e n ω‖)
  nlinarith

/-- Hansen, §16.16 (p. 577) and §16.21: **joint convergence of the sample moments** of a vector
random walk: `(S_n(·), n⁻¹ Σ S_k e_k', n⁻² Σ S_k S_k') ⇒ (B, ∫B dB', ∫BB')`, `B = AW`,
`AAᵀ = Σ`. -/
theorem vur_moments_tendsto [Fintype ι] [DecidableEq ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {e : ℕ → Ω → ι → ℝ}
    (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a) (hst : IsStrictlyStationary P e)
    (herg : IsErgodicProc P e) (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {A : Matrix ι ι ℝ}
    (hA : A * Aᵀ = vfcCov P e) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun n ω => (vfcPsp e n ω, vslSxe e n ω, vurSS e n ω)) atTop
      (fun W => (vfcLin A W, vslIto A W, vurGram (vfcLin A W))) (fun _ => P) (vfcWiener ι) := by
  have := vfc_isProbabilityMeasure_wiener ι
  have he := vfc_measurable_of_mds hmds
  have h6 := theorem_16_6_vec hmds hst herg hL hA
  have hOp : IsOpOne P (vfcPsp e) :=
    stochorder_isOpOne_of_tendstoInDistribution (theorem_16_1_vec hmds hst herg hL hA)
  have hT := h6.continuous_comp (g := fun x => (x.1, x.2, vurGram x.1))
    (continuous_fst.prodMk (continuous_snd.prodMk (vur_continuous_gram.comp continuous_fst)))
  have hSSm : ∀ n, Measurable (vurSS e n) := fun n =>
    measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b =>
      measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        (Finset.measurable_sum _ fun i _ => (measurable_pi_apply a).comp (he i)).mul
          (Finset.measurable_sum _ fun i _ => (measurable_pi_apply b).comp (he i)))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hT ?_ fun n =>
    ((vfc_measurable_psp he n).prodMk ((vsl_measurable_sxe he n).prodMk (hSSm n))).aemeasurable
  have h := vur_SS_sub_tendsto he hst herg hL hOp
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  refine (h ε hε).congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Function.comp_apply, Prod.mk_sub_mk, sub_self,
    Pi.zero_apply]
  rw [sub_zero, sub_zero, Prod.norm_mk, Prod.norm_mk, norm_zero, norm_zero,
    max_eq_right (norm_nonneg _), max_eq_right (norm_nonneg _)]

/-! ### Matrix inversion -/

omit [MeasurableSpace Ω] in
/-- `(cM)⁻¹ = c⁻¹M⁻¹` for `c ≠ 0` (both sides vanish when `M` is singular). -/
theorem vur_inv_smul [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) (M : Matrix ι ι ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases h : IsUnit M.det
  · have : Invertible c := invertibleOfNonzero hc
    rw [Matrix.inv_smul M c h, invOf_eq_inv]
  · have h' : ¬IsUnit (c • M).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero]
      rw [isUnit_iff_ne_zero, not_not] at h
      simp [h]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      smul_zero]

omit [MeasurableSpace Ω] in
/-- Matrix inversion is continuous at every invertible matrix. -/
theorem vur_continuousAt_inv [Fintype ι] [DecidableEq ι] {G₀ : Matrix ι ι ℝ}
    (h : G₀.det ≠ 0) : ContinuousAt (fun G : Matrix ι ι ℝ => G⁻¹) G₀ := by
  have e : (fun G : Matrix ι ι ℝ => G⁻¹) = fun G => G.det⁻¹ • G.adjugate := by
    funext G
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact ((continuous_id.matrix_det).continuousAt.inv₀ h).smul
    (continuous_id.matrix_adjugate).continuousAt

omit [MeasurableSpace Ω] in
/-- Matrix inversion is measurable. -/
theorem vur_measurable_inv [Fintype ι] [DecidableEq ι] :
    Measurable (fun G : Matrix ι ι ℝ => G⁻¹) := by
  have e : (fun G : Matrix ι ι ℝ => G⁻¹) = fun G => G.det⁻¹ • G.adjugate := by
    funext G
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (continuous_id.matrix_det).measurable.inv.smul (continuous_id.matrix_adjugate).measurable

/-! ### Theorem 16.16 -/

/-- `∫₀¹ W dW'` as a matrix. -/
noncomputable def vurIto [DecidableEq ι] (W : ι → C(unitInterval, ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun a b => vsiIto W a b

/-- Hansen, (16.15) with `p = 1`: the least squares coefficient of `ΔY_t` on `Y_{t−1}`,
`Â = (Σ_t ΔY_t Y_{t−1}')(Σ_t Y_{t−1}Y_{t−1}')⁻¹`, for `Y_k = S_k`, `ΔY_{k+1} = e_k`. -/
noncomputable def vurAhat [Fintype ι] [DecidableEq ι] (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    Matrix ι ι ℝ :=
  (Matrix.of fun a b => ∑ k ∈ range n, e k ω a * ∑ i ∈ range k, e i ω b) *
    (Matrix.of fun a b => ∑ k ∈ range n, (∑ i ∈ range k, e i ω a) * ∑ i ∈ range k, e i ω b)⁻¹

omit [MeasurableSpace Ω] in
/-- `nÂ = (n⁻¹ Σ S_k e_k')ᵀ (n⁻² Σ S_k S_k')⁻¹`. -/
theorem vur_nAhat_eq [Fintype ι] [DecidableEq ι] (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    (n : ℝ) • vurAhat e n ω =
      (Matrix.of (vslSxe e n ω))ᵀ * (Matrix.of (vurSS e n ω))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have : (Matrix.of (vslSxe e 0 ω))ᵀ = 0 := by
      ext a b; simp [vslSxe]
    rw [this, Matrix.zero_mul]
    simp
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (Matrix.of fun a b => ∑ k ∈ range n, e k ω a * ∑ i ∈ range k, e i ω b) =
      (n : ℝ) • (Matrix.of (vslSxe e n ω))ᵀ := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.transpose_apply, vslSxe, smul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel hnr, one_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h2 : (Matrix.of fun a b => ∑ k ∈ range n, (∑ i ∈ range k, e i ω a) * ∑ i ∈ range k, e i ω b)
      = ((n : ℝ) ^ 2) • Matrix.of (vurSS e n ω) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, vurSS, smul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel (pow_ne_zero 2 hnr), one_mul]
  rw [vurAhat, h1, h2, vur_inv_smul (pow_ne_zero 2 hnr), Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul]
  rw [show (n : ℝ) * n * ((n : ℝ) ^ 2)⁻¹ = 1 by field_simp, one_smul]

omit [MeasurableSpace Ω] in
/-- The algebra of the limit: for `B = AW` with `A` invertible,
`(∫dB B')(∫BB')⁻¹ = A(∫dW W')(∫WW')⁻¹A⁻¹`. -/
theorem vur_limit_eq [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.det ≠ 0)
    (W : ι → C(unitInterval, ℝ)) :
    (Matrix.of (vslIto A W))ᵀ * (Matrix.of (vurGram (vfcLin A W)))⁻¹ =
      A * (vurIto W)ᵀ * (Matrix.of (vurGram W))⁻¹ * A⁻¹ := by
  have hI : Matrix.of (vslIto A W) = A * vurIto W * Aᵀ := by
    ext a b
    simp only [Matrix.of_apply, vslIto, vurIto, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have hG : Matrix.of (vurGram (vfcLin A W)) = A * Matrix.of (vurGram W) * Aᵀ :=
    vgr_gram_lin A W
  have hAu : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hA
  rw [hI, hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᵀ Aᵀ⁻¹, Matrix.mul_nonsing_inv _ hAu, Matrix.one_mul]

/-- The map `(J, G) ↦ Jᵀ G⁻¹` is measurable. -/
theorem vur_measurable_g16 [Fintype ι] [DecidableEq ι] :
    Measurable fun x : (ι → ι → ℝ) × (ι → ι → ℝ) =>
      (Matrix.of x.1)ᵀ * (Matrix.of x.2)⁻¹ := by
  have : SecondCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))
  have hmul : Continuous fun y : Matrix ι ι ℝ × Matrix ι ι ℝ => y.1 * y.2 :=
    continuous_fst.matrix_mul continuous_snd
  have hT : Continuous fun x : (ι → ι → ℝ) × (ι → ι → ℝ) => (Matrix.of x.1)ᵀ :=
    (continuous_matrixOf.2 continuous_fst).matrix_transpose
  have hS : Continuous fun x : (ι → ι → ℝ) × (ι → ι → ℝ) => Matrix.of x.2 :=
    continuous_matrixOf.2 continuous_snd
  exact hmul.measurable.comp (hT.measurable.prodMk (vur_measurable_inv.comp hS.measurable))

/-- Hansen, **Theorem 16.16** (p. 577) for `p = 1` (the VAR in levels `ΔY_t = AY_{t−1} + e_t`
with `A = 0` and no lagged differences): if `(e_t, ℱ_t)` is a strictly stationary ergodic vector
martingale difference sequence with `Σ = E e_t e_t' = AAᵀ`, `det A ≠ 0` (`Σ > 0`), then
`nÂ →d (∫dB B')(∫BB')⁻¹ = A(∫₀¹ dW W')(∫₀¹ WW')⁻¹A⁻¹`, Hansen's
`Σ^{1/2}(∫dW W')(∫WW')⁻¹Σ^{−1/2}` for `A = Σ^{1/2}`. Hansen's fourth-moment condition is not
needed; the lagged differences (`p > 1`) and the normal bottom block are not formalised. -/
theorem theorem_16_16_p1 [Fintype ι] [DecidableEq ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {e : ℕ → Ω → ι → ℝ}
    (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a) (hst : IsStrictlyStationary P e)
    (herg : IsErgodicProc P e) (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {A : Matrix ι ι ℝ}
    (hA : A * Aᵀ = vfcCov P e) (hAd : A.det ≠ 0) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) • vurAhat e n ω) atTop
      (fun W => A * (vurIto W)ᵀ * (Matrix.of (vurGram W))⁻¹ * A⁻¹) (fun _ => P)
      (vfcWiener ι) := by
  have := vfc_isProbabilityMeasure_wiener ι
  have hM := (vur_moments_tendsto hmds hst herg hL hA).continuous_comp
    (g := fun x => x.2) continuous_snd
  have hcont : ∀ x : (ι → ι → ℝ) × (ι → ι → ℝ), (Matrix.of x.2).det ≠ 0 →
      ContinuousAt (fun x : (ι → ι → ℝ) × (ι → ι → ℝ) =>
        (Matrix.of x.1)ᵀ * (Matrix.of x.2)⁻¹) x := by
    intro x hx
    have hmul : Continuous fun y : Matrix ι ι ℝ × Matrix ι ι ℝ => y.1 * y.2 :=
      continuous_fst.matrix_mul continuous_snd
    have hT : Continuous fun x : (ι → ι → ℝ) × (ι → ι → ℝ) => (Matrix.of x.1)ᵀ :=
      (continuous_matrixOf.2 continuous_fst).matrix_transpose
    have hS : Continuous fun x : (ι → ι → ℝ) × (ι → ι → ℝ) => Matrix.of x.2 :=
      continuous_matrixOf.2 continuous_snd
    have hi : ContinuousAt (fun x : (ι → ι → ℝ) × (ι → ι → ℝ) => (Matrix.of x.2)⁻¹) x := by
      have h := ContinuousAt.comp (f := fun x : (ι → ι → ℝ) × (ι → ι → ℝ) => Matrix.of x.2)
        (vur_continuousAt_inv hx) hS.continuousAt
      exact h
    exact hmul.continuousAt.comp (hT.continuousAt.prodMk hi)
  have h := theorem_6_7 hM vur_measurable_g16 ?_
  · refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun W => ?_)
    · exact (vur_nAhat_eq e n ω).symm
    · exact vur_limit_eq hAd W
  · refine measure_mono_null (fun W hW => ?_) (ae_iff.1 (vgr_ae_det_lin_ne_zero hAd))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply] at hW ⊢
    intro hne
    exact hW (hcont _ hne)

/-! ### Theorem 16.22: the trace statistic for `r = 0` -/

/-- `S₀₁ = n⁻¹ Σ_t ΔY_t Y_{t−1}'`. -/
noncomputable def vurS01 (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  Matrix.of fun a b => (1 / (n : ℝ)) * ∑ k ∈ range n, e k ω a * ∑ i ∈ range k, e i ω b

/-- `S₁₁ = n⁻¹ Σ_t Y_{t−1}Y_{t−1}'`. -/
noncomputable def vurS11 (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  Matrix.of fun a b => (1 / (n : ℝ)) * ∑ k ∈ range n,
    (∑ i ∈ range k, e i ω a) * ∑ i ∈ range k, e i ω b

/-- Hansen, §16.21 (p. 588) with `r = 0`, Trend Model 1 and no lagged differences: the trace
statistic `n tr(S₀₀⁻¹S₀₁S₁₁⁻¹S₁₀) = n Σ_j λ̂_j`, the first-order form of
`LR(0) = −n Σ_j log(1 − λ̂_j)` (`−log(1 − λ) = λ + O(λ²)`, `joh_log_approx`). -/
noncomputable def vurTrace [Fintype ι] [DecidableEq ι] (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    ℝ :=
  (n : ℝ) * ((Matrix.of (vurS00 e n ω))⁻¹ * vurS01 e n ω * (vurS11 e n ω)⁻¹ *
    (vurS01 e n ω)ᵀ).trace

omit [MeasurableSpace Ω] in
/-- The trace statistic in terms of the normalised moments. -/
theorem vur_trace_eq [Fintype ι] [DecidableEq ι] (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    vurTrace e n ω = ((Matrix.of (vurS00 e n ω))⁻¹ * (Matrix.of (vslSxe e n ω))ᵀ *
      (Matrix.of (vurSS e n ω))⁻¹ * Matrix.of (vslSxe e n ω)).trace := by
  have h01 : vurS01 e n ω = (Matrix.of (vslSxe e n ω))ᵀ := by
    ext a b
    simp only [vurS01, vslSxe, Matrix.of_apply, Matrix.transpose_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have : Matrix.of (vslSxe e 0 ω) = 0 := by
      ext a b; simp [vslSxe]
    simp [vurTrace, this]
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h11 : vurS11 e n ω = (n : ℝ) • Matrix.of (vurSS e n ω) := by
    ext a b
    simp only [vurS11, vurSS, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc]
    congr 1
    field_simp
  rw [vurTrace, h01, h11, vur_inv_smul hnr, Matrix.transpose_transpose, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hnr, one_mul]

omit [MeasurableSpace Ω] in
/-- The algebra of the limit: `tr[Σ⁻¹(∫dB B')(∫BB')⁻¹(∫B dB')] = tr[(∫dW W')(∫WW')⁻¹(∫W dW')]`
for `B = AW`, `Σ = AAᵀ`, `A` invertible. -/
theorem vur_trace_limit_eq [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.det ≠ 0)
    (W : ι → C(unitInterval, ℝ)) :
    ((A * Aᵀ)⁻¹ * (Matrix.of (vslIto A W))ᵀ * (Matrix.of (vurGram (vfcLin A W)))⁻¹ *
      Matrix.of (vslIto A W)).trace =
      ((vurIto W)ᵀ * (Matrix.of (vurGram W))⁻¹ * vurIto W).trace := by
  have hI : Matrix.of (vslIto A W) = A * vurIto W * Aᵀ := by
    ext a b
    simp only [Matrix.of_apply, vslIto, vurIto, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have hG : Matrix.of (vurGram (vfcLin A W)) = A * Matrix.of (vurGram W) * Aᵀ :=
    vgr_gram_lin A W
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hATu : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact hAu
  rw [hI, hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul _ hAu, Matrix.one_mul,
    ← Matrix.mul_assoc Aᵀ Aᵀ⁻¹, Matrix.mul_nonsing_inv _ hATu, Matrix.one_mul,
    ← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul _ hAu, Matrix.one_mul,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hATu, Matrix.mul_one]

/-- `n⁻¹ Σ e_k e_k' → Σ` in probability (the ergodic theorem). -/
theorem vur_S00_tendsto [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℕ → Ω → ι → ℝ} (he : ∀ k, Measurable (e k)) (hst : IsStrictlyStationary P e)
    (herg : IsErgodicProc P e) (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) :
    TendstoInMeasure P (vurS00 e) atTop (fun _ => (vfcCov P e : ι → ι → ℝ)) := by
  refine vsl_tendstoInMeasure_pi fun a => vsl_tendstoInMeasure_pi fun b => ?_
  refine tendstoInMeasure_of_tendsto_ae (fun n => (measurable_const.mul
    (Finset.measurable_sum _ fun k _ => ((measurable_pi_apply a).comp (he k)).mul
      ((measurable_pi_apply b).comp (he k)))).aestronglyMeasurable) ?_
  filter_upwards [vfc_avg he hst herg (f := fun x => x a * x b)
    ((measurable_pi_apply a).mul (measurable_pi_apply b)) ((hL a).integrable_mul (hL b))]
    with ω hω
  refine hω.congr fun n => ?_
  simp only [vurS00, one_div_mul_eq_div]

/-- Hansen, **Theorem 16.22** (p. 588) for cointegrating rank `r = 0`, Trend Model 1 and no
lagged differences, any dimension `m`, in trace form: for `ΔY_t = e_t` with `(e_t, ℱ_t)` a
strictly stationary ergodic vector martingale difference sequence, `Σ = E e_t e_t' = AAᵀ`,
`det A ≠ 0`, `n tr(S₀₀⁻¹S₀₁S₁₁⁻¹S₁₀) →d tr[∫₀¹ dW W'(∫₀¹ WW')⁻¹∫₀¹ W dW']` with `W` a standard
`m`-dimensional Brownian motion (the limit does not depend on `Σ`). This is the limit of
`LR(0) = −n Σ_j log(1 − λ̂_j)` to first order, `−log(1 − λ) ≃ λ` (Hansen's proof sketch,
p. 597). -/
theorem theorem_16_22_trace [Fintype ι] [DecidableEq ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {e : ℕ → Ω → ι → ℝ}
    (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a) (hst : IsStrictlyStationary P e)
    (herg : IsErgodicProc P e) (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {A : Matrix ι ι ℝ}
    (hA : A * Aᵀ = vfcCov P e) (hAd : A.det ≠ 0) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun (n : ℕ) ω => vurTrace e n ω) atTop
      (fun W => ((vurIto W)ᵀ * (Matrix.of (vurGram W))⁻¹ * vurIto W).trace) (fun _ => P)
      (vfcWiener ι) := by
  have := vfc_isProbabilityMeasure_wiener ι
  have he := vfc_measurable_of_mds hmds
  have : SecondCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))
  have hM := (vur_moments_tendsto hmds hst herg hL hA).continuous_comp
    (g := fun x => x.2) continuous_snd
  have hS00m : ∀ n, Measurable (vurS00 e n) := fun n =>
    measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b =>
      measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        ((measurable_pi_apply a).comp (he k)).mul ((measurable_pi_apply b).comp (he k)))
  have hJ := TendstoInDistribution.prodMk_of_tendstoInMeasure_const _ (fun n ω => vurS00 e n ω)
    _ hM (vur_S00_tendsto he hst herg hL) fun n => (hS00m n).aemeasurable
  set g : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) → ℝ := fun x =>
    ((Matrix.of x.2)⁻¹ * (Matrix.of x.1.1)ᵀ * (Matrix.of x.1.2)⁻¹ * Matrix.of x.1.1).trace
    with hg
  have hmul : Continuous fun y : Matrix ι ι ℝ × Matrix ι ι ℝ => y.1 * y.2 :=
    continuous_fst.matrix_mul continuous_snd
  have h1 : Continuous fun x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) => Matrix.of x.2 :=
    continuous_matrixOf.2 continuous_snd
  have h2 : Continuous fun x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) =>
      Matrix.of x.1.1 := continuous_matrixOf.2 (continuous_fst.comp continuous_fst)
  have h3 : Continuous fun x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) =>
      Matrix.of x.1.2 := continuous_matrixOf.2 (continuous_snd.comp continuous_fst)
  have htr : Continuous fun M : Matrix ι ι ℝ => M.trace := continuous_id.matrix_trace
  have hgm : Measurable g := by
    have m1 := vur_measurable_inv.comp h1.measurable
    have m3 := vur_measurable_inv.comp h3.measurable
    have m12 := hmul.measurable.comp (m1.prodMk h2.matrix_transpose.measurable)
    exact htr.measurable.comp (hmul.measurable.comp ((hmul.measurable.comp
      (m12.prodMk m3)).prodMk h2.measurable))
  have hcont : ∀ x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ),
      (Matrix.of x.2).det ≠ 0 → (Matrix.of x.1.2).det ≠ 0 → ContinuousAt g x := by
    intro x hx2 hx12
    have i1 : ContinuousAt (fun x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) =>
        (Matrix.of x.2)⁻¹) x := by
      have h := ContinuousAt.comp (f := fun x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) =>
        Matrix.of x.2) (vur_continuousAt_inv hx2) h1.continuousAt
      exact h
    have i3 : ContinuousAt (fun x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) =>
        (Matrix.of x.1.2)⁻¹) x := by
      have h := ContinuousAt.comp (f := fun x : ((ι → ι → ℝ) × (ι → ι → ℝ)) × (ι → ι → ℝ) =>
        Matrix.of x.1.2) (vur_continuousAt_inv hx12) h3.continuousAt
      exact h
    have c12 := hmul.continuousAt.comp (i1.prodMk h2.matrix_transpose.continuousAt)
    have c123 := hmul.continuousAt.comp (c12.prodMk i3)
    exact htr.continuousAt.comp (hmul.continuousAt.comp (c123.prodMk h2.continuousAt))
  have h := theorem_6_7 hJ hgm ?_
  · refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun W => ?_)
    · exact (vur_trace_eq e n ω).symm
    · simp only [hg]
      rw [← vur_trace_limit_eq hAd W, hA]
      rfl
  · have hdet : (Matrix.of (vfcCov P e : ι → ι → ℝ)).det ≠ 0 := by
      change (vfcCov P e).det ≠ 0
      rw [← hA, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero hAd hAd
    refine measure_mono_null (fun W hW => ?_) (ae_iff.1 (vgr_ae_det_lin_ne_zero hAd))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hW ⊢
    intro hne
    exact hW (hcont _ hdet hne)

end Hansen.NonStationaryTimeSeries
