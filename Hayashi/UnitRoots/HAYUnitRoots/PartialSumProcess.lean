/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.WienerProcess
import LimitTheorems.MartingaleFCLT
import EMFErgodicStationary.MDS
import EMFAsymptotics.MaxBound
import EMFAsymptotics.StochasticOrder
import Mathlib.Algebra.Order.Chebyshev

/-!
# The functional CLT and the partial-sum process

Hayashi, *Econometrics*, §9.2, pp. 567–572 ("the FCLT", Figure 9.2, and the proof of
Proposition 9.2 that the book cites to Stock 1994).

The partial-sum process of a sample `ξ_0, …, ξ_T` is the polygonal path through
`(k/T, ξ_k/√T)`, `polygonal T (ξ/√T)` (Meyn–Tweedie's `polygonal`, DynamicProgramming
`LimitTheorems`). The results:

* `psum_riemann_bound`, `psum_polygonal_near`, `psum_abs_le_norm`: deterministic Riemann-sum
  bounds; for a polygonal path `f` through `s_0, …, s_T` the sample moments
  `(1/T) Σ_{k<T} s_k`, `(1/T) Σ (k/T) s_k`, `(1/T) Σ s_k²` differ from `∫₀¹ f`, `∫₀¹ r f`,
  `∫₀¹ f²` by at most `D`, `D + ‖f‖/T`, `2‖f‖ D` with `D = (1/T) Σ_{k<T} |s_{k+1} − s_k|`
  (`psum_wInt_sub`, `psum_wLinInt_sub`, `psum_wSqInt_sub`), and `D² ≤ (1/T) · (1/T) Σ Δs_k²`
  by Cauchy–Schwarz (`psum_sum_abs_sq_le`).
* `fclt_iid` (Donsker's theorem, "the FCLT" of p. 568): for an i.i.d. sequence with mean zero
  and variance `σ² > 0`, `polygonal T (S/(σ√T)) ⇒ W`, a corollary of Meyn–Tweedie's
  `theorem_D_6_4_identDistrib` with the natural filtration (F5's `mds_homoskedastic_of_iid`).
* `fclt_I1`: an I(1) sample `ξ_k = Y + c Σ_{i<k} e_i + R_k` with i.i.d. `e`, any initial value
  `Y` and a remainder with `max_{k ≤ T} |R_k| = o_p(√T)` has `polygonal T (ξ/√T) ⇒ cσ W`.
  The Beveridge–Nelson decomposition (module `BeveridgeNelson`) puts every linear I(1) process
  in this form.
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped NNReal ENNReal

/-! ### Riemann sums of polygonal paths -/

/-- A Riemann-sum bound: if `|φ(r) − c_k| ≤ B_k` on `[k/T, (k+1)/T]` for each `k < T`, then
`|∫₀¹ φ − (1/T) Σ_{k<T} c_k| ≤ (1/T) Σ_{k<T} B_k`. -/
theorem psum_riemann_bound {φ : ℝ → ℝ} (hφ : Continuous φ) {T : ℕ} (hT : 0 < T)
    (c B : ℕ → ℝ)
    (h : ∀ k < T, ∀ r ∈ Set.Icc ((k : ℝ) / T) (((k : ℝ) + 1) / T), |φ r - c k| ≤ B k) :
    |(∫ r in (0 : ℝ)..1, φ r) - (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, c k| ≤
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, B k := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  set a : ℕ → ℝ := fun k => (k : ℝ) / T with ha
  have hsum : ∑ k ∈ Finset.range T, ∫ r in a k..a (k + 1), φ r = ∫ r in a 0..a T, φ r :=
    intervalIntegral.sum_integral_adjacent_intervals fun k _ => hφ.intervalIntegrable _ _
  have ha0 : a 0 = 0 := by simp [ha]
  have haT : a T = 1 := by simp only [ha]; exact div_self hTpos.ne'
  rw [ha0, haT] at hsum
  rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' := Finset.mem_range.1 hk
  have hlen : a (k + 1) - a k = 1 / T := by
    simp only [ha]; push_cast; field_simp; ring
  have hle : a k ≤ a (k + 1) := by linarith [show (0 : ℝ) < 1 / T by positivity]
  have e : (1 / (T : ℝ)) * c k = ∫ _ in a k..a (k + 1), c k := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
  rw [e, ← intervalIntegral.integral_sub (hφ.intervalIntegrable _ _) intervalIntegrable_const]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
    (f := fun r => φ r - c k) (C := B k) fun r hr => by
      rw [Set.uIoc_of_le hle] at hr
      rw [Real.norm_eq_abs]
      refine h k hk' r ⟨hr.1.le, ?_⟩
      have := hr.2
      simp only [ha] at this
      push_cast at this
      exact this
  rw [Real.norm_eq_abs, hlen, abs_of_pos (one_div_pos.2 hTpos)] at hb
  calc _ ≤ B k * (1 / T) := hb
    _ = 1 / T * B k := by ring

/-- On the cell `[k/T, (k+1)/T]` the polygonal path is within `|s_{k+1} − s_k|` of `s_k`. -/
theorem psum_polygonal_near {T k : ℕ} (hk : k < T) (s : ℕ → ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc ((k : ℝ) / T) (((k : ℝ) + 1) / T)) :
    |pathExt (polygonal T s) r - s k| ≤ |s (k + 1) - s k| := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hkT : (k : ℝ) + 1 ≤ T := by exact_mod_cast hk
  have hr0 : 0 ≤ r := le_trans (by positivity) hr.1
  have hr1 : r ≤ 1 := hr.2.trans (by rw [div_le_one hTpos]; exact hkT)
  have hmem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0, hr1⟩
  set t : unitInterval := ⟨r, hmem⟩ with ht
  have hext : pathExt (polygonal T s) r = polygonal T s t := by
    simp only [pathExt, Set.IccExtend_of_mem _ _ hmem]
    rfl
  rw [hext]
  have hlo : (k : ℝ) ≤ T * r := by
    have := hr.1; rw [div_le_iff₀ hTpos] at this; linarith
  have hhi : (T : ℝ) * r ≤ k + 1 := by
    have := hr.2; rw [le_div_iff₀ hTpos] at this; linarith
  rcases hhi.lt_or_eq with hlt | heq
  · have hfl : ⌊(T : ℝ) * t⌋₊ = k := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨hlo, hlt⟩
    have hb := polygonal_mem_between T s t
    rw [hfl] at hb
    rcases le_total (s k) (s (k + 1)) with h1 | h1
    · rw [min_eq_left h1, max_eq_right h1] at hb
      rw [abs_of_nonneg (by linarith [hb.1]), abs_of_nonneg (by linarith)]
      linarith [hb.2]
    · rw [min_eq_right h1, max_eq_left h1] at hb
      rw [abs_of_nonpos (by linarith [hb.2]), abs_of_nonpos (by linarith)]
      linarith [hb.1]
  · have hv : polygonal T s t = s (k + 1) :=
      polygonal_apply_of_mul_eq s t (by push_cast; exact heq)
    rw [hv]

/-- Grid values are bounded by the sup norm of the polygonal path. -/
theorem psum_abs_le_norm {T k : ℕ} (hk : k ≤ T) (s : ℕ → ℝ) : |s k| ≤ ‖polygonal T s‖ := by
  rw [← polygonal_grid s hk, ← Real.norm_eq_abs]
  exact (polygonal T s).norm_coe_le_norm _

/-- `|∫₀¹ f − (1/T) Σ_{k<T} s_k| ≤ (1/T) Σ_{k<T} |s_{k+1} − s_k|` for `f = polygonal T s`. -/
theorem psum_wInt_sub {T : ℕ} (hT : 0 < T) (s : ℕ → ℝ) :
    |wInt (polygonal T s) - (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, s k| ≤
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, |s (k + 1) - s k| :=
  psum_riemann_bound (continuous_pathExt _) hT s _
    fun _k hk _r hr => psum_polygonal_near hk s hr

/-- `|∫₀¹ r f(r) dr − (1/T) Σ_{k<T} (k/T) s_k| ≤ (1/T) Σ_{k<T} |s_{k+1} − s_k| + ‖f‖/T`. -/
theorem psum_wLinInt_sub {T : ℕ} (hT : 0 < T) (s : ℕ → ℝ) :
    |wLinInt (polygonal T s) - (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ((k : ℝ) / T) * s k| ≤
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, |s (k + 1) - s k| +
        ‖polygonal T s‖ / T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have h := psum_riemann_bound (φ := fun r => r * pathExt (polygonal T s) r)
    (continuous_id.mul (continuous_pathExt _)) hT (fun k => ((k : ℝ) / T) * s k)
    (fun k => |s (k + 1) - s k| + ‖polygonal T s‖ / T) fun k hk r hr => by
      have hkT : (k : ℝ) + 1 ≤ T := by exact_mod_cast hk
      have hr0 : 0 ≤ r := le_trans (by positivity) hr.1
      have hr1 : r ≤ 1 := hr.2.trans (by rw [div_le_one hTpos]; exact hkT)
      have hn := psum_polygonal_near hk s hr
      have hsk := psum_abs_le_norm (T := T) hk.le s
      have hd : |r - (k : ℝ) / T| ≤ 1 / T := by
        rw [abs_of_nonneg (by linarith [hr.1])]
        have := hr.2
        have e : ((k : ℝ) + 1) / T = (k : ℝ) / T + 1 / T := by ring
        linarith
      have e : r * pathExt (polygonal T s) r - (k : ℝ) / T * s k =
          r * (pathExt (polygonal T s) r - s k) + (r - (k : ℝ) / T) * s k := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hr0]
      have h1 : r * |pathExt (polygonal T s) r - s k| ≤ |s (k + 1) - s k| :=
        (mul_le_of_le_one_left (abs_nonneg _) hr1).trans hn
      have h2 : |r - (k : ℝ) / T| * |s k| ≤ 1 / T * ‖polygonal T s‖ :=
        mul_le_mul hd hsk (abs_nonneg _) (by positivity)
      have e2 : 1 / (T : ℝ) * ‖polygonal T s‖ = ‖polygonal T s‖ / T := by ring
      linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have e : (1 / (T : ℝ)) * (∑ k ∈ Finset.range T, |s (k + 1) - s k| +
      T * (‖polygonal T s‖ / T)) =
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, |s (k + 1) - s k| + ‖polygonal T s‖ / T := by
    field_simp
  rw [e] at h
  exact h

/-- `|∫₀¹ f² − (1/T) Σ_{k<T} s_k²| ≤ 2‖f‖ (1/T) Σ_{k<T} |s_{k+1} − s_k|`. -/
theorem psum_wSqInt_sub {T : ℕ} (hT : 0 < T) (s : ℕ → ℝ) :
    |wSqInt (polygonal T s) - (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, s k ^ 2| ≤
      2 * ‖polygonal T s‖ * ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T, |s (k + 1) - s k|) := by
  have h := psum_riemann_bound (φ := fun r => pathExt (polygonal T s) r ^ 2)
    ((continuous_pathExt _).pow 2) hT (fun k => s k ^ 2)
    (fun k => 2 * ‖polygonal T s‖ * |s (k + 1) - s k|) fun k hk r hr => by
      have hn := psum_polygonal_near hk s hr
      have hsk := psum_abs_le_norm (T := T) hk.le s
      have hf := abs_pathExt_le (polygonal T s) r
      have e : pathExt (polygonal T s) r ^ 2 - s k ^ 2 =
          (pathExt (polygonal T s) r - s k) * (pathExt (polygonal T s) r + s k) := by ring
      rw [e, abs_mul]
      have h2 : |pathExt (polygonal T s) r + s k| ≤ 2 * ‖polygonal T s‖ :=
        (abs_add_le _ _).trans (by linarith)
      calc |pathExt (polygonal T s) r - s k| * |pathExt (polygonal T s) r + s k|
          ≤ |s (k + 1) - s k| * (2 * ‖polygonal T s‖) :=
            mul_le_mul hn h2 (abs_nonneg _) (abs_nonneg _)
        _ = 2 * ‖polygonal T s‖ * |s (k + 1) - s k| := by ring
  rw [← Finset.mul_sum] at h
  have e : (1 / (T : ℝ)) * (2 * ‖polygonal T s‖ * ∑ k ∈ Finset.range T, |s (k + 1) - s k|) =
      2 * ‖polygonal T s‖ * ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T, |s (k + 1) - s k|) := by
    ring
  rw [e] at h
  exact h

/-- Cauchy–Schwarz for the mean absolute increment:
`((1/T) Σ_{k<T} |a_k|)² ≤ (1/T) Σ_{k<T} a_k²`. -/
theorem psum_sum_abs_sq_le {T : ℕ} (hT : 0 < T) (a : ℕ → ℝ) :
    ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T, |a k|) ^ 2 ≤
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, a k ^ 2 := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.range T) (f := fun k => |a k|)
  simp only [Finset.card_range, sq_abs] at h
  rw [mul_pow, div_pow, one_pow]
  calc 1 / (T : ℝ) ^ 2 * (∑ k ∈ Finset.range T, |a k|) ^ 2
      ≤ 1 / (T : ℝ) ^ 2 * (T * ∑ k ∈ Finset.range T, a k ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, a k ^ 2 := by field_simp

/-! ### Donsker's theorem -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **The functional CLT** (Hayashi, §9.2, p. 568; Donsker's theorem): for an i.i.d. sequence
`e` with `E e = 0` and `σ² = E e² > 0`, the normalised partial-sum process
`polygonal T (S/(σ√T))`, `S_k = e_0 + ⋯ + e_{k−1}`, converges in distribution to a standard
Wiener process. A corollary of Meyn–Tweedie's martingale FCLT `theorem_D_6_4_identDistrib`, the
conditional variance being `σ²` (F5's `mds_homoskedastic_of_iid`). -/
theorem fclt_iid [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω =>
      polygonal T (fun k => (√((∫ ω, e 0 ω ^ 2 ∂P) * T))⁻¹ * ∑ i ∈ Finset.range k, e i ω))
      atTop id (fun _ => P) wienerMeasure := by
  have hH := mds_homoskedastic_of_iid he hL h0
  refine theorem_D_6_4_identDistrib hH.1.1 (fun k => (he.identDistrib k).memLp_iff.2 hL)
    hH.1.2.2 he.identDistrib hσ ?_
  filter_upwards [ae_all_iff.2 hH.2] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Finset.sum_congr rfl fun k _ => hω k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

omit mΩ in
/-- The sup of `|Y + R_k|`, `k ≤ T`, is at most `|Y| + maxNorm R (T+1)`. -/
theorem psum_abs_add_le_maxNorm (R : ℕ → Ω → ℝ) (Y : Ω → ℝ) {T k : ℕ} (hk : k ≤ T) (ω : Ω) :
    |Y ω + R k ω| ≤ |Y ω| + maxNorm R (T + 1) ω := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [← Real.norm_eq_abs]
  exact maxbound_norm_le_maxNorm R (by omega) ω

/-- **The FCLT for I(1) samples** (Hayashi, §9.2, (9.2.8)–(9.2.9) and p. 572): if
`ξ_k = Y + c (e_0 + ⋯ + e_{k−1}) + R_k` with `e` i.i.d., `E e = 0`, `σ² = E e² > 0`, an
arbitrary initial value `Y` and a remainder with `max_{k ≤ T} |R_k| / √T →p 0`, then the
partial-sum process `polygonal T (ξ/√T)` converges in distribution to `λ W` with
`λ = c σ` (the identity under Wiener measure, scaled). For a linear I(0) process `c = ψ(1)`,
`R_k = η_k − η_0` (Beveridge–Nelson), and `λ² = σ²ψ(1)²` is the long-run variance (9.2.4). -/
theorem fclt_I1 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {ξ R : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (c : ℝ) (hY : Measurable Y) (hRm : ∀ k, Measurable (R k))
    (hξ : ∀ k ω, ξ k ω = Y ω + c * ∑ i ∈ Finset.range k, e i ω + R k ω)
    (hR : TendstoInMeasure P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * maxNorm R (T + 1) ω) atTop 0) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => (c * √(∫ ω, e 0 ω ^ 2 ∂P)) • f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set σ2 := ∫ ω, e 0 ω ^ 2 ∂P with hσ2
  set lam := c * √σ2 with hlam
  have hF := (fclt_iid he hL h0 hσ).continuous_comp (g := fun f : C(unitInterval, ℝ) => lam • f)
    (continuous_const_smul lam)
  simp only [← hσ2] at hF
  have hem : ∀ i, Measurable (e i) := he.measurable
  have hξm : ∀ k, Measurable (ξ k) := fun k => by
    have : ξ k = fun ω => Y ω + c * ∑ i ∈ Finset.range k, e i ω + R k ω := funext (hξ k)
    rw [this]
    exact (hY.add (measurable_const.mul (Finset.measurable_sum _ fun i _ => hem i))).add (hRm k)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hF ?_ fun T =>
    (measurable_polygonal_comp (fun k => (hξm k).div_const _) T).aemeasurable
  -- the difference is the polygonal path of `(Y + R_k)/√T`
  have hdiff : ∀ (T : ℕ) ω, T ≠ 0 → polygonal T (fun k => ξ k ω / √(T : ℝ)) -
      (fun f => lam • f) (polygonal T (fun k => (√(σ2 * T))⁻¹ *
        ∑ i ∈ Finset.range k, e i ω)) =
      polygonal T (fun k => (Y ω + R k ω) / √(T : ℝ)) := by
    intro T ω hT
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero hT)
    have hs : 0 < √σ2 := Real.sqrt_pos.2 hσ
    have hsT : 0 < √(T : ℝ) := Real.sqrt_pos.2 hTpos
    simp only
    rw [← polygonal_smul, ← polygonal_sub]
    congr 1
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hξ k ω, hlam]
    rw [Real.sqrt_mul hσ.le]
    field_simp
    ring
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [tendstoInMeasure_iff_norm] at hR
  -- bound: `‖diff‖ ≤ |Y|/√T + maxNorm R (T+1)/√T`
  have hYT : TendstoInMeasure P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * |Y ω|) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun T => (measurable_const.mul
      (continuous_abs.measurable.comp hY)).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    have h1 : Tendsto (fun T : ℕ => (√(T : ℝ))⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop))
      exact this
    simpa using h1.mul_const |Y ω|
  rw [tendstoInMeasure_iff_norm] at hYT
  have hsum := Tendsto.add (hYT (ε / 2) (by positivity)) (hR (ε / 2) (by positivity))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ne_atTop 0] with T hT
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero,
    Function.comp_apply] at hω ⊢
  rw [hdiff T ω hT] at hω
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero hT)
  have hsT : 0 < √(T : ℝ) := Real.sqrt_pos.2 hTpos
  have hb : ‖polygonal T (fun k => (Y ω + R k ω) / √(T : ℝ))‖ ≤
      (√(T : ℝ))⁻¹ * |Y ω| + (√(T : ℝ))⁻¹ * maxNorm R (T + 1) ω := by
    refine norm_polygonal_le fun k hk => ?_
    rw [abs_div, abs_of_pos hsT, div_eq_inv_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (psum_abs_add_le_maxNorm R Y hk ω) (by positivity)
  by_contra hne
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hne
  have h1 : ‖(√(T : ℝ))⁻¹ * |Y ω|‖ = (√(T : ℝ))⁻¹ * |Y ω| :=
    Real.norm_of_nonneg (by positivity)
  have h2 : ‖(√(T : ℝ))⁻¹ * maxNorm R (T + 1) ω‖ = (√(T : ℝ))⁻¹ * maxNorm R (T + 1) ω :=
    Real.norm_of_nonneg (mul_nonneg (by positivity) (by unfold maxNorm; positivity))
  rw [h1] at hne
  rw [h2] at hne
  linarith [hne.1, hne.2]

end Hayashi.UnitRoots
