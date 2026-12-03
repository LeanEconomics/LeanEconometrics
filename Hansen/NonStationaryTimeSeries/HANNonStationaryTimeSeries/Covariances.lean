/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.Trends

/-!
# Sample covariances of a non-stationary and a stationary series

Hansen, *Econometrics* (2022), §16.11, Theorem 16.12 (p. 564), proof in §16.22 (p. 594).

Scalar version with polygonal paths: if `X_n = polygonal n (X_t/d_n) ⇒ L` in `C([0,1], ℝ)`
(the limit is then automatically continuous, Hansen's "`X(r)` almost surely continuous") and
`u_t` is strictly stationary, ergodic, integrable and mean zero, then
`C_n = n⁻¹ Σ_{t<n} (X_t/d_n) u_t →p 0` (`theorem_16_12`).

The proof is Hansen's block argument. With `N` blocks `[jn/N, (j+1)n/N)`,
`|Σ X_t u_t/d_n| ≤ ‖X_n‖ Σ_j (|S_{b_{j+1}}| + |S_{b_j}|) + w(X_n, 1/N) Σ|u_t|`
(`cov16_block_bound`, `S_m = Σ_{t<m} u_t`); `n⁻¹|S_{m_n}| → 0` almost surely for every
`m_n ≤ n` by the ergodic theorem (`cov16_tendsto_div_of_le`); `n⁻¹Σ|u_t| → E|u_t|`; `‖X_n‖` is
`O_p(1)` and the modulus `w(X_n, δ)` is small with high probability for small `δ`
(`trd_eventually_modulus_le`, the portmanteau theorem).

Instance: `theorem_16_12_rw`, `X_t` a random walk with strictly stationary ergodic
martingale-difference increments (Theorem 16.1), `d_n = √n`, `u_t` the increments themselves.
Departures: scalar `X_t` (Hansen's `D_n⁻¹X_t` is a vector); polygonal instead of step paths;
the sum runs over `t = 0, …, n − 1`.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### The block decomposition -/

/-- Splitting a sum over `t < Jn/N` into the blocks `[jn/N, (j+1)n/N)`, `j < J`. -/
theorem cov16_sum_blocks (f : ℕ → ℝ) (n N J : ℕ) :
    ∑ t ∈ range (J * n / N), f t =
      ∑ j ∈ range J, ∑ t ∈ Ico (j * n / N) ((j + 1) * n / N), f t := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ← ih, sum_range_add_sum_Ico _
      (Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ J)))]

/-- Hansen, p. 594, the deterministic block bound: if `|x_t| ≤ R` for `t ≤ n` and
`|x_t − x_{t'}| ≤ w` whenever `t' ≤ t ≤ n`, `t − t' ≤ n/N`, then
`|Σ_{t<n} x_t u_t| ≤ R Σ_{j<N} (|S_{(j+1)n/N}| + |S_{jn/N}|) + w Σ_{t<n} |u_t|`. -/
theorem cov16_block_bound {n N : ℕ} (hN : 0 < N) (x u : ℕ → ℝ) {R w : ℝ}
    (hR : ∀ t ≤ n, |x t| ≤ R)
    (hw : ∀ t t', t' ≤ t → t ≤ n → (t : ℝ) - t' ≤ n / N → |x t - x t'| ≤ w) :
    |∑ t ∈ range n, x t * u t| ≤
      R * ∑ j ∈ range N, (|∑ t ∈ range ((j + 1) * n / N), u t| +
        |∑ t ∈ range (j * n / N), u t|) + w * ∑ t ∈ range n, |u t| := by
  have hNn : N * n / N = n := Nat.mul_div_cancel_left n hN
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0 (Nat.zero_le n))
  have hsplit : ∀ f : ℕ → ℝ, ∑ t ∈ range n, f t =
      ∑ j ∈ range N, ∑ t ∈ Ico (j * n / N) ((j + 1) * n / N), f t := fun f => by
    rw [← cov16_sum_blocks, hNn]
  rw [hsplit (fun t => x t * u t), hsplit (fun t => |u t|), mul_sum, mul_sum,
    ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have hj' : j + 1 ≤ N := Finset.mem_range.1 hj
  have hab : j * n / N ≤ (j + 1) * n / N :=
    Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ j))
  have hbn : (j + 1) * n / N ≤ n := Nat.div_le_of_le_mul (by nlinarith)
  have e : ∑ t ∈ Ico (j * n / N) ((j + 1) * n / N), x t * u t =
      x (j * n / N) * (∑ t ∈ range ((j + 1) * n / N), u t - ∑ t ∈ range (j * n / N), u t) +
        ∑ t ∈ Ico (j * n / N) ((j + 1) * n / N), (x t - x (j * n / N)) * u t := by
    rw [← sum_Ico_eq_sub _ hab, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (hR _ (hab.trans hbn)) (abs_sub _ _) (abs_nonneg _) hR0
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨hat, htb⟩ := Finset.mem_Ico.1 ht
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right (hw t _ hat (htb.le.trans hbn) ?_) (abs_nonneg _)
    have h1 : (t : ℝ) + 1 ≤ ((j + 1) * n / N : ℕ) := by exact_mod_cast htb
    have h2 : (((j + 1) * n / N : ℕ) : ℝ) ≤ (((j + 1) * n : ℕ) : ℝ) / N := Nat.cast_div_le
    have h3 : (((j * n : ℕ)) : ℝ) < ((j * n / N : ℕ) : ℝ) * N + N := by
      exact_mod_cast Nat.lt_div_mul_add hN
    rw [le_div_iff₀ hNr]
    have h4 : ((t : ℝ) + 1) * N ≤ (((j + 1) * n : ℕ) : ℝ) := by
      rw [← le_div_iff₀ hNr]; exact h1.trans h2
    push_cast at h3 h4
    nlinarith

/-- If `a_m/m → 0` then `|a_{m_n}|/n → 0` for every `m_n ≤ n`. -/
theorem cov16_tendsto_div_of_le (a : ℕ → ℝ)
    (ha : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * a k) atTop (𝓝 0))
    (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n) : Tendsto (fun n => |a (m n)| / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m0, hm0⟩ := Metric.tendsto_atTop.1 ha (ε / 2) (by positivity)
  set C := ∑ k ∈ range (m0 + 1), |a k| with hC
  have hC0 : 0 ≤ C := sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rcases le_or_gt (m0 + 1) (m n) with h | h
  · have hmn : (0 : ℝ) < m n := by exact_mod_cast (by omega : 0 < m n)
    have h1 := hm0 (m n) (by omega)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hmn] at h1
    have h2 : |a (m n)| < ε / 2 * m n := by
      rw [inv_mul_lt_iff₀ hmn] at h1; linarith
    have h3 : (m n : ℝ) ≤ n := by exact_mod_cast hm n
    rw [div_lt_iff₀ hnpos]
    nlinarith
  · have h1 : |a (m n)| ≤ C := single_le_sum (f := fun k => |a k|)
      (fun k _ => abs_nonneg _) (Finset.mem_range.2 h)
    rw [div_lt_iff₀ hnpos]
    have h2 : 2 * C < ε * N := by rw [div_lt_iff₀ hε] at hN; linarith
    nlinarith

/-! ### Theorem 16.12 -/

/-- Hansen, **Theorem 16.12** (p. 564; proof p. 594), scalar: if
`X_n = polygonal n (X_t/d_n) ⇒ L` in `C([0,1], ℝ)` and `u_t` is strictly stationary, ergodic,
with `E|u_t| < ∞` and `E u_t = 0`, then `C_n = n⁻¹ Σ_{t<n} (X_t/d_n) u_t →p 0`. -/
theorem theorem_16_12 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {L : Ω' → C(unitInterval, ℝ)} {X u : ℕ → Ω → ℝ} {d : ℕ → ℝ}
    (hu : ∀ t, Measurable (u t))
    (hF : TendstoInDistribution (fun n ω => polygonal n (fun k => X k ω / d n)) atTop L
      (fun _ => P) Q)
    (hst : IsStrictlyStationary P u) (herg : IsErgodicProc P u) (hint : Integrable (u 0) P)
    (h0 : ∫ ω, u 0 ω ∂P = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => (1 / (n : ℝ)) * ∑ t ∈ range n, (X t ω / d n) * u t ω)
      atTop 0 := by
  set F : ℕ → Ω → C(unitInterval, ℝ) := fun n ω => polygonal n (fun k => X k ω / d n) with hFd
  set E1 := ∫ ω, |u 0 ω| ∂P with hE1
  have hE10 : 0 ≤ E1 := integral_nonneg fun _ => abs_nonneg _
  set K := E1 + 1 with hK
  have hK0 : 0 < K := by linarith
  -- the ergodic theorem: `S_m/m → 0` and `n⁻¹ Σ |u_t| → E|u_t|`
  have hS := ergthm_ae hu hst herg hint
  rw [h0] at hS
  have hB := (ergthm_comp hu hst herg (f := fun x => |x|) continuous_abs.measurable
    hint.abs).2
  have hOp : IsOpOne P (fun n ω => ‖F n ω‖) :=
    stochorder_isOpOne_of_tendstoInDistribution
      (hF.continuous_comp (g := fun f : C(unitInterval, ℝ) => ‖f‖) continuous_norm)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact Eventually.of_forall fun _ => le_top
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  -- the modulus of continuity
  obtain ⟨δ, hδ, hw⟩ := trd_eventually_modulus_le hF (ε := ε / (2 * K)) (by positivity) hη3
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  have hNδ : 1 / (N : ℝ) ≤ δ := by
    rw [div_le_iff₀ hNr]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  -- the block sums: `T_n = n⁻¹ Σ_j (|S_{b_{j+1}}| + |S_{b_j}|) → 0`
  set T : ℕ → Ω → ℝ := fun n ω => ∑ j ∈ range N, (|∑ t ∈ range ((j + 1) * n / N), u t ω| / n +
    |∑ t ∈ range (j * n / N), u t ω| / n) with hT
  have hSm : ∀ m, Measurable fun ω => ∑ t ∈ range m, u t ω := fun m =>
    Finset.measurable_sum _ fun t _ => hu t
  have hTm : TendstoInMeasure P T atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
    · exact (Finset.measurable_sum _ fun j _ =>
        ((continuous_abs.measurable.comp (hSm _)).div_const _).add
        ((continuous_abs.measurable.comp (hSm _)).div_const _)).aestronglyMeasurable
    · filter_upwards [hS] with ω hω
      have ha : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * ∑ t ∈ range k, u t ω) atTop (𝓝 0) := by
        refine hω.congr fun k => ?_
        simp [sampleMean]
      have hsum := tendsto_finsetSum (range N) fun j hj =>
        (cov16_tendsto_div_of_le _ ha (fun n => (j + 1) * n / N) fun n =>
          Nat.div_le_of_le_mul (Nat.mul_le_mul_right n (Finset.mem_range.1 hj))).add
        (cov16_tendsto_div_of_le _ ha (fun n => j * n / N) fun n =>
          Nat.div_le_of_le_mul (Nat.mul_le_mul_right n (Finset.mem_range.1 hj).le))
      simp only [add_zero, sum_const_zero] at hsum
      exact hsum
  have hTF := stochorder_isop_mul_isOpOne hTm hOp
  rw [tendstoInMeasure_iff_norm] at hTF
  have hev1 := (ENNReal.tendsto_nhds_zero.1 (hTF (ε / 2) (by positivity))) (η / 3) hη3
  rw [tendstoInMeasure_iff_dist] at hB
  have hev3 := (ENNReal.tendsto_nhds_zero.1 (hB 1 one_pos)) (η / 3) hη3
  filter_upwards [hev1, hw, hev3, eventually_ge_atTop N] with n h1 h2 h3 hnN
  have hn : 0 < n := lt_of_lt_of_le hNpos hnN
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  calc P {ω | ε ≤ ‖(1 / (n : ℝ)) * ∑ t ∈ range n, (X t ω / d n) * u t ω - (0 : Ω → ℝ) ω‖}
      ≤ P ({ω | ε / 2 ≤ ‖T n ω * ‖F n ω‖ - (0 : Ω → ℝ) ω‖} ∪
          {ω | ε / (2 * K) ≤ modulus (F n ω) δ} ∪
          {ω | 1 ≤ dist (sampleMean (fun t ω => |u t ω|) n ω) E1}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hc
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Pi.zero_apply, sub_zero,
          Real.norm_eq_abs] at hc hω
        obtain ⟨⟨c1, c2⟩, c3⟩ := hc
        set B := sampleMean (fun t ω => |u t ω|) n ω with hBd
        have hB0 : 0 ≤ B := by
          simp only [hBd, sampleMean, smul_eq_mul]
          exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
        have hBK : B ≤ K := by
          rw [Real.dist_eq] at c3
          have := (abs_lt.1 c3).2
          linarith
        have hBe : B = (1 / (n : ℝ)) * ∑ t ∈ range n, |u t ω| := by
          simp only [hBd, sampleMean, smul_eq_mul, one_div]
        -- the deterministic bound
        have hbound := cov16_block_bound hNpos (fun t => X t ω / d n) (fun t => u t ω)
          (n := n) (R := ‖F n ω‖) (w := modulus (F n ω) (1 / N))
          (fun t ht => psum_abs_le_norm (T := n) ht (fun k => X k ω / d n))
          fun t t' htt ht hd => by
            rw [← polygonal_grid (fun k => X k ω / d n) ht,
              ← polygonal_grid (fun k => X k ω / d n) (htt.trans ht)]
            refine abs_sub_le_modulus' _ ?_
            change |(t : ℝ) / n - t' / n| ≤ 1 / N
            rw [← sub_div, abs_of_nonneg (div_nonneg (by linarith [(Nat.cast_le.2 htt :
              (t' : ℝ) ≤ t)]) hnr.le), div_le_iff₀ hnr, one_div_mul_eq_div]
            exact hd
        have hmod : modulus (F n ω) (1 / N) ≤ modulus (F n ω) δ := modulus_mono _ hNδ
        have hm0 : 0 ≤ modulus (F n ω) (1 / N) := modulus_nonneg _ _
        have hTe : (1 / (n : ℝ)) * ∑ j ∈ range N, (|∑ t ∈ range ((j + 1) * n / N), u t ω| +
            |∑ t ∈ range (j * n / N), u t ω|) = T n ω := by
          simp only [hT, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          field_simp
        have hC : |(1 / (n : ℝ)) * ∑ t ∈ range n, (X t ω / d n) * u t ω| ≤
            ‖F n ω‖ * T n ω + modulus (F n ω) (1 / N) * B := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n), ← hTe, hBe]
          calc 1 / (n : ℝ) * |∑ t ∈ range n, X t ω / d n * u t ω|
              ≤ 1 / (n : ℝ) * (‖F n ω‖ * ∑ j ∈ range N,
                  (|∑ t ∈ range ((j + 1) * n / N), u t ω| +
                  |∑ t ∈ range (j * n / N), u t ω|) +
                  modulus (F n ω) (1 / N) * ∑ t ∈ range n, |u t ω|) :=
                mul_le_mul_of_nonneg_left hbound (by positivity)
            _ = _ := by ring
        have hT0 : 0 ≤ T n ω := sum_nonneg fun _ _ => add_nonneg (by positivity)
          (by positivity)
        have c1' : ‖F n ω‖ * T n ω < ε / 2 := by
          rw [mul_comm]; exact (le_abs_self _).trans_lt c1
        have c2' : modulus (F n ω) (1 / N) * B < ε / 2 := by
          calc modulus (F n ω) (1 / N) * B ≤ modulus (F n ω) δ * K :=
                mul_le_mul hmod hBK hB0 (modulus_nonneg _ _)
            _ < ε / (2 * K) * K := mul_lt_mul_of_pos_right c2 hK0
            _ = ε / 2 := by field_simp
        linarith
    _ ≤ P {ω | ε / 2 ≤ ‖T n ω * ‖F n ω‖ - (0 : Ω → ℝ) ω‖} +
          P {ω | ε / (2 * K) ≤ modulus (F n ω) δ} +
          P {ω | 1 ≤ dist (sampleMean (fun t ω => |u t ω|) n ω) E1} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ η / 3 + η / 3 + η / 3 := add_le_add (add_le_add h1 h2) h3
    _ = η := ENNReal.add_thirds η

/-- Hansen, **Theorem 16.12**, instance: `X_t = Σ_{i<t} e_i` a random walk with strictly
stationary ergodic martingale-difference increments, `E e_t² ∈ (0, ∞)`, `d_n = √n` (the FCLT is
Theorem 16.1, `theorem_16_1`) and `u_t = e_t`: `n^{−3/2} Σ_{t<n} X_t e_t →p 0`. -/
theorem theorem_16_12_rw [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (1 / (n : ℝ)) *
      ∑ t ∈ range n, ((∑ i ∈ range t, e i ω) / √(n : ℝ)) * e t ω) atTop 0 := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hgm : ∀ k, Measurable (e k) := fun k =>
    (hmds.1 k).measurable.mono (ℱ.le (k + 1)) le_rfl
  exact theorem_16_12 (X := fun t ω => ∑ i ∈ range t, e i ω) (d := fun n => √(n : ℝ)) hgm
    (theorem_16_1 hmds hst herg hL hσ) hst herg (hmds.2.1 0) (mds_integral_eq_zero hmds 0)

end Hansen.NonStationaryTimeSeries
