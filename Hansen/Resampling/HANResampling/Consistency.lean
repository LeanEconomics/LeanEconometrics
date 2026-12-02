/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANResampling.PairsBootstrap

/-!
# Bootstrap consistency (Hansen §§10.12, 10.31, Theorems 10.2, 10.3, 10.20, pp. 271–272, 298–299)

* **Theorem 10.20** (Marcinkiewicz WLLN, `theorem_10_20`): if `uᵢ` are uniformly integrable then
  `n⁻ʳ Σ |uᵢ|ʳ →p 0` for every `r > 1`. Hansen assumes independence as well; the proof (the event
  `maxᵢ |uᵢ| ≥ εn` has probability at most `ε⁻¹ supᵢ E[|uᵢ|1{|uᵢ| ≥ εn}]`, and on its complement
  `n⁻ʳ Σ |uᵢ|ʳ ≤ εʳ⁻¹ n⁻¹ Σ |uᵢ|`) does not use it.
* **Theorem 10.3** (bootstrap CMT, `theorem_10_3`): `Z*ₙ →p* c` and `g` continuous at `c` give
  `g(Z*ₙ) →p* g(c)`.
* **Theorem 10.2** (bootstrap WLLN, `theorem_10_2`): if `‖Yᵢ‖` are uniformly integrable then
  `Ȳ* − Ȳ →p* 0`, by Markov's inequality, (10.13) and Theorem 10.20 with `r = 2`
  (`cons_boot_mse`).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.Asymptotics
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Domination: if `0 ≤ fₙ ≤ gₙ` and `gₙ →p 0` then `fₙ →p 0`. -/
theorem cons_tendstoInMeasure_of_le {P : Measure Ω} {f g : ℕ → Ω → ℝ}
    (hf : ∀ n ω, 0 ≤ f n ω) (hle : ∀ n ω, f n ω ≤ g n ω)
    (hg : TendstoInMeasure P g atTop fun _ => 0) : TendstoInMeasure P f atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_dist] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg ε hε) (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  rw [abs_of_nonneg (hf n ω)] at hω
  exact hω.trans ((hle n ω).trans (le_abs_self _))

/-- **Theorem 10.3** (Bootstrap continuous mapping theorem; Hansen, p. 272): if `Z*ₙ →p* c` and
`g` is continuous at `c`, then `g(Z*ₙ) →p* g(c)`. -/
theorem theorem_10_3 {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {P : Measure Ω}
    {Z : ℕ → Ω → BootSpace → E} {c : E} (hZ : BootTendstoInProb P Z fun _ => c) {g : E → F}
    (hg : ContinuousAt g c) : BootTendstoInProb P (fun n ω b => g (Z n ω b)) fun _ => g c := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hg ε hε
  refine cons_tendstoInMeasure_of_le (fun n ω => measureReal_nonneg) (fun n ω => ?_)
    (hZ (δ / 2) (half_pos hδ))
  refine measureReal_mono (fun b hb => ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hb ⊢
  by_contra hcon
  have h1 : dist (Z n ω b) c < δ := lt_of_le_of_lt (not_lt.mp hcon) (half_lt_self hδ)
  exact absurd (hδε h1) (not_lt.mpr hb.le)

/-- Uniform integrability bounds the first absolute moments. -/
theorem cons_integral_abs_le {P : Measure Ω} [IsProbabilityMeasure P] {u : Ω → ℝ}
    (hm : Measurable u) (hint : Integrable u P) {M : ℝ}
    (hM : ∫ ω, {ω | M < |u ω|}.indicator (fun ω => |u ω|) ω ∂P ≤ 1) :
    ∫ ω, |u ω| ∂P ≤ |M| + 1 := by
  have hind : Integrable (fun ω => {ω | M < |u ω|}.indicator (fun ω => |u ω|) ω) P :=
    hint.abs.indicator (measurableSet_lt measurable_const (continuous_abs.measurable.comp hm))
  calc ∫ ω, |u ω| ∂P ≤ ∫ ω, (|M| + {ω | M < |u ω|}.indicator (fun ω => |u ω|) ω) ∂P := by
        refine integral_mono hint.abs ((integrable_const _).add hind) fun ω => ?_
        by_cases h : M < |u ω|
        · simp [Set.indicator_of_mem (show ω ∈ {ω | M < |u ω|} from h)]
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | M < |u ω|} from h)]
          linarith [le_abs_self M, not_lt.mp h]
    _ = |M| + ∫ ω, {ω | M < |u ω|}.indicator (fun ω => |u ω|) ω ∂P := by
        rw [integral_add (integrable_const _) hind, integral_const, probReal_univ, one_smul]
    _ ≤ |M| + 1 := by linarith

/-- **Theorem 10.20** (Marcinkiewicz WLLN; Hansen, p. 298): if the `uᵢ` are uniformly integrable
(`supᵢ E[|uᵢ|1{|uᵢ| > M}] → 0`), then `n⁻ʳ Σᵢ₌₁ⁿ |uᵢ|ʳ →p 0` for every `r > 1`. (Independence,
assumed in the book, is not needed.) -/
theorem theorem_10_20 {P : Measure Ω} [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (u i)) (hint : ∀ i, Integrable (u i) P)
    (hUI : ∀ ε > 0, ∃ M, ∀ i, ∫ ω, {ω | M < |u i ω|}.indicator (fun ω => |u i ω|) ω ∂P ≤ ε)
    {r : ℝ} (hr : 1 < r) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) ^ (-r) * ∑ i ∈ range n, |u i ω| ^ r) atTop
      (fun _ => 0) := by
  obtain ⟨M1, hM1⟩ := hUI 1 one_pos
  set C := |M1| + 1 with hCdef
  have hC0 : 0 < C := by positivity
  have hC : ∀ i, ∫ ω, |u i ω| ∂P ≤ C := fun i => cons_integral_abs_le (hm i) (hint i) (hM1 i)
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro δ hδ
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha measureReal_nonneg, fun η hη => ?_⟩
  set K := 4 * C / η + 1 with hK
  have hK0 : 0 < K := by positivity
  have hr1 : 0 < r - 1 := by linarith
  set ε := (δ / (2 * K)) ^ (r - 1)⁻¹ with hεdef
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hεr : ε ^ (r - 1) = δ / (2 * K) := Real.rpow_inv_rpow (by positivity) hr1.ne'
  obtain ⟨M, hM⟩ := hUI (ε * η / 4) (by positivity)
  have hev : ∀ᶠ n : ℕ in atTop, max M 0 < ε * n ∧ 1 ≤ n := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt (max M 0 / ε)
    filter_upwards [eventually_ge_atTop (max N0 1)] with n hn
    refine ⟨?_, le_of_max_le_right hn⟩
    have h1 : (N0 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
    rw [div_lt_iff₀ hε0] at hN0
    nlinarith
  filter_upwards [hev] with n ⟨hnM, hn1⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set B : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, |u i ω| with hBdef
  have hsub : {ω | δ ≤ dist ((n : ℝ) ^ (-r) * ∑ i ∈ range n, |u i ω| ^ r) 0} ⊆
      {ω | K ≤ B ω} ∪ ⋃ i ∈ range n, {ω | ε * n ≤ |u i ω|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists,
      not_le] at hcon
    obtain ⟨hB, hu⟩ := hcon
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
    have hterm : ∀ i ∈ range n, |u i ω| ^ r ≤ (ε * n) ^ (r - 1) * |u i ω| := fun i hi => by
      have h0 : 0 ≤ |u i ω| := abs_nonneg _
      have h2 : |u i ω| ^ (r - 1) ≤ (ε * n) ^ (r - 1) :=
        Real.rpow_le_rpow h0 (hu i hi).le hr1.le
      calc |u i ω| ^ r = |u i ω| ^ (r - 1) * |u i ω| := by
            conv_lhs => rw [show r = (r - 1) + 1 by ring]
            rw [Real.rpow_add' h0 (by linarith), Real.rpow_one]
        _ ≤ (ε * n) ^ (r - 1) * |u i ω| := mul_le_mul_of_nonneg_right h2 h0
    have hsum : ∑ i ∈ range n, |u i ω| ^ r ≤ (ε * n) ^ (r - 1) * ∑ i ∈ range n, |u i ω| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hpow : (n : ℝ) ^ (-r) * (ε * n) ^ (r - 1) = ε ^ (r - 1) * (n : ℝ)⁻¹ := by
      rw [Real.mul_rpow hε0.le hnpos.le, mul_left_comm, ← Real.rpow_add hnpos,
        show -r + (r - 1) = -1 by ring, Real.rpow_neg_one]
    have hT : (n : ℝ) ^ (-r) * ∑ i ∈ range n, |u i ω| ^ r ≤ ε ^ (r - 1) * B ω := by
      calc (n : ℝ) ^ (-r) * ∑ i ∈ range n, |u i ω| ^ r
          ≤ (n : ℝ) ^ (-r) * ((ε * n) ^ (r - 1) * ∑ i ∈ range n, |u i ω|) := by
            gcongr
        _ = ε ^ (r - 1) * B ω := by
            rw [← mul_assoc, hpow, hBdef]
            ring
    have hpos : 0 ≤ (n : ℝ) ^ (-r) * ∑ i ∈ range n, |u i ω| ^ r := by positivity
    rw [abs_of_nonneg hpos] at hω
    have hB0 : 0 ≤ B ω := by positivity
    have hlt : ε ^ (r - 1) * B ω < δ := by
      rw [hεr]
      calc δ / (2 * K) * B ω ≤ δ / (2 * K) * K := by gcongr
        _ < δ := by field_simp; linarith
    linarith
  have hBint : Integrable B P :=
    (integrable_finsetSum _ fun i _ => (hint i).abs).const_mul _
  have hB : P.real {ω | K ≤ B ω} ≤ C / K := by
    rw [le_div_iff₀ hK0, mul_comm]
    have h := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => by positivity) hBint K
    refine h.trans ?_
    rw [hBdef, integral_const_mul, integral_finsetSum _ fun i _ => (hint i).abs]
    calc (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, |u i ω| ∂P ≤ (n : ℝ)⁻¹ * ∑ _i ∈ range n, C := by
          gcongr with i
          exact hC i
      _ = C := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul]
          field_simp
  have hU : ∀ i, P.real {ω | ε * n ≤ |u i ω|} ≤ η / (4 * n) := fun i => by
    set f : Ω → ℝ := fun ω => {ω | M < |u i ω|}.indicator (fun ω => |u i ω|) ω with hf
    have hfint : Integrable f P :=
      (hint i).abs.indicator
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm i)))
    have h := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => abs_nonneg _) ω) hfint
      (ε * n)
    have hss : {ω | ε * n ≤ |u i ω|} ⊆ {ω | ε * n ≤ f ω} := fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hMl : M < |u i ω| := lt_of_le_of_lt (le_max_left M 0) (lt_of_lt_of_le hnM hω)
      simp only [hf, Set.indicator_of_mem (show ω ∈ {ω | M < |u i ω|} from hMl)]
      exact hω
    have hεn : 0 < ε * n := by positivity
    rw [le_div_iff₀ (by positivity)]
    have h2 : ε * n * P.real {ω | ε * n ≤ |u i ω|} ≤ ε * η / 4 :=
      calc ε * n * P.real {ω | ε * n ≤ |u i ω|} ≤ ε * n * P.real {ω | ε * n ≤ f ω} := by
            exact mul_le_mul_of_nonneg_left (measureReal_mono hss (measure_ne_top _ _)) hεn.le
        _ ≤ ∫ ω, f ω ∂P := h
        _ ≤ ε * η / 4 := hM i
    have h3 : P.real {ω | ε * n ≤ |u i ω|} * (4 * n) * ε ≤ η * ε := by nlinarith
    exact le_of_mul_le_mul_right h3 hε0
  calc P.real {ω | δ ≤ dist ((n : ℝ) ^ (-r) * ∑ i ∈ range n, |u i ω| ^ r) 0}
      ≤ P.real ({ω | K ≤ B ω} ∪ ⋃ i ∈ range n, {ω | ε * n ≤ |u i ω|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ P.real {ω | K ≤ B ω} + ∑ i ∈ range n, P.real {ω | ε * n ≤ |u i ω|} :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))
    _ ≤ C / K + ∑ _i ∈ range n, η / (4 * n) := by
        gcongr with i
        exact hU i
    _ = C / K + η / 4 := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]
        field_simp
    _ < η := by
        have : C / K < η / 4 := by
          rw [div_lt_iff₀ hK0, hK]
          field_simp
          linarith
        linarith

/-- The bootstrap mean square error: `E*‖Ȳ* − Ȳ‖² ≤ n⁻² Σ ‖Yᵢ‖²` (from (10.13)). -/
theorem cons_boot_mse {κ : Type*} [Fintype κ] (n : ℕ) (y : Fin (n + 1) → EuclideanSpace ℝ κ) :
    ∫ b, ‖bmean n y b - smean n y‖ ^ 2 ∂bootMeasure ≤
      ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i, ‖y i‖ ^ 2) := by
  have hcoord : ∀ b a, (bmean n y b - smean n y) a =
      bmean n (fun i => y i a) b - smean n (fun i => y i a) := fun b a => by
    rw [PiLp.sub_apply, pb_bmean_apply, clt_smean_apply, mom_smean_real]
  have hint : ∀ a, Integrable (fun b => (bmean n (fun i => y i a) b -
      smean n (fun i => y i a)) ^ 2) bootMeasure := fun a =>
    boot_integrable_row n (fun J => (((n : ℝ) + 1)⁻¹ • ∑ k, y (J k) a -
      smean n (fun i => y i a)) ^ 2)
  simp_rw [EuclideanSpace.real_norm_sq_eq, hcoord]
  rw [integral_finsetSum _ fun a _ => hint a]
  have h1 : ∀ a, ∫ b, (bmean n (fun i => y i a) b - smean n (fun i => y i a)) ^ 2 ∂bootMeasure
      ≤ ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i, y i a ^ 2) := fun a => by
    have h := eq_10_13 n (fun i => y i a) (fun i => y i a)
    simp only [← sq] at h
    rw [h]
    have hv := pb_var_le n (fun i => y i a)
    simp only [← sq] at hv
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  calc ∑ a, ∫ b, (bmean n (fun i => y i a) b - smean n (fun i => y i a)) ^ 2 ∂bootMeasure
      ≤ ∑ a, ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i, y i a ^ 2) :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i, ∑ a, y i a ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]

/-- **Theorem 10.2** (Bootstrap WLLN; Hansen, p. 272, proof p. 299): if the `‖Yᵢ‖` are uniformly
integrable, then `Ȳ* − Ȳ →p* 0`. (Independence, assumed in the book, is not needed.) -/
theorem theorem_10_2 {κ : Type*} [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ κ} (hm : ∀ i, Measurable (Y i)) (hint : ∀ i, Integrable (Y i) P)
    (hUI : ∀ ε > 0, ∃ M, ∀ i, ∫ ω, {ω | M < ‖Y i ω‖}.indicator (fun ω => ‖Y i ω‖) ω ∂P ≤ ε) :
    BootTendstoInProb P (fun n ω b => bmean n (fun i : Fin (n + 1) => Y i ω) b -
      smean n (fun i : Fin (n + 1) => Y i ω)) fun _ => 0 := by
  intro ε hε
  have hM := theorem_10_20 (u := fun i ω => ‖Y i ω‖) (fun i => (hm i).norm)
    (fun i => (hint i).norm) (fun δ hδ => by simpa using hUI δ hδ) (r := 2) one_lt_two
  have hM' : TendstoInMeasure P (fun (n : ℕ) ω => (ε ^ 2)⁻¹ * (((n : ℝ) + 1)⁻¹ *
      (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), ‖Y i ω‖ ^ 2))) atTop fun _ => 0 := by
    have h1 := hM.comp (tendsto_add_atTop_nat 1)
    rw [tendstoInMeasure_iff_dist] at h1 ⊢
    intro δ hδ
    refine (h1 (ε ^ 2 * δ) (by positivity)).congr fun n => ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, Nat.cast_add, Nat.cast_one,
      Function.comp_apply]
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have heq : ((n : ℝ) + 1) ^ (-(2 : ℝ)) * ∑ i ∈ range (n + 1), |‖Y i ω‖| ^ (2 : ℝ) =
        ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), ‖Y i ω‖ ^ 2) := by
      rw [Real.rpow_neg hN.le, ← mul_assoc, ← mul_inv, Real.rpow_two, ← sq]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i => ‖Y i ω‖ ^ 2) (n + 1)]
      exact Finset.sum_congr rfl fun i _ => by rw [abs_norm, Real.rpow_two]
    set A := ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), ‖Y i ω‖ ^ 2) with hA
    have hA0 : 0 ≤ A := by positivity
    rw [heq, abs_of_nonneg hA0, abs_of_nonneg (mul_nonneg (by positivity) hA0),
      show (ε ^ 2)⁻¹ * A = A / ε ^ 2 by ring, le_div_iff₀ (by positivity : (0 : ℝ) < ε ^ 2),
      mul_comm δ]
  refine cons_tendstoInMeasure_of_le (fun n ω => measureReal_nonneg) (fun n ω => ?_) hM'
  set d : BootSpace → EuclideanSpace ℝ κ := fun b =>
    bmean n (fun i : Fin (n + 1) => Y i ω) b - smean n (fun i : Fin (n + 1) => Y i ω)
  have hdint : Integrable (fun b => ‖d b‖ ^ 2) bootMeasure :=
    boot_integrable_row n (fun J => ‖((n : ℝ) + 1)⁻¹ • ∑ k, Y (J k) ω -
      smean n (fun i : Fin (n + 1) => Y i ω)‖ ^ 2)
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun b => sq_nonneg ‖d b‖) hdint (ε ^ 2)
  have hsub : {b | ε < dist (d b) 0} ⊆ {b | ε ^ 2 ≤ ‖d b‖ ^ 2} := fun b hb => by
    simp only [Set.mem_ofPred_eq, dist_zero_right] at hb ⊢
    exact pow_le_pow_left₀ hε.le hb.le 2
  have hmse := cons_boot_mse n (fun i : Fin (n + 1) => Y i ω)
  rw [le_inv_mul_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)]
  calc ε ^ 2 * bootMeasure.real {b | ε < dist (d b) 0}
      ≤ ε ^ 2 * bootMeasure.real {b | ε ^ 2 ≤ ‖d b‖ ^ 2} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) (by positivity)
    _ ≤ ∫ b, ‖d b‖ ^ 2 ∂bootMeasure := hmk
    _ ≤ _ := hmse

end Hansen.Resampling
