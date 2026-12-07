/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.VectorStochInt

/-!
# Weak convergence to the vector stochastic integral (Theorem 16.6, vector case)

Hansen, *Econometrics*, §16.8, Theorem 16.6 (p. 559) in its basic application, vector case: for
a strictly stationary ergodic vector martingale difference sequence `e_t` with `Σ = E e_t e_t'`,
`S_k = e_0 + ⋯ + e_{k−1}`, jointly with the partial-sum process,
`n⁻¹ Σ_{k<n} S_k e_k' ⇒ ∫₀¹ B dB'`, `B = AW`, `AAᵀ = Σ`, `∫₀¹ B dB' = A(∫₀¹ W dW')Aᵀ`.

The proof follows Billingsley's approximation theorem (Billingsley 1999, Thm 3.2,
`vsl_tendstoInDistribution_of_approx`): the Riemann sums `R_K(S_n) = Σ_{m<K} S_n(m/K)ΔS_n(m/K)'`
on a fixed grid are continuous functionals of the path, so `R_K(S_n) ⇒ R_K(B)` by Theorem 16.1
(`theorem_16_1_vec`); `R_K(B) → ∫B dB'` in probability as `K = 2^j → ∞` (`vsi_ito_dyadic`); and
`n⁻¹Σ S_k e_k' − R_K(S_n)` is uniformly small in probability for large `K`:
* the within-block error `n⁻¹ Σ_m Σ_{k ∈ block m} (S_k − S_{p_m}) e_k'` is a martingale transform;
  truncating the predictable factor at `θ√n` gives second moment at most `θ² E e_0²`
  (Kolmogorov's inequality, Meyn–Tweedie `measureReal_sup_abs_ge_le_sq`), and the truncation is
  inactive outside the event `{w(S_n, 2/K) ≥ θ}` whose probability is small by the modulus
  condition of the martingale FCLT (`modulus_condition_polygonal_of_blocks`);
* the interpolation error between the polygonal path at `m/K` and the partial sum at
  `⌊nm/K⌋` is at most `2K μ_n (‖S_n‖ + ‖S_n‖)`, with `μ_n = n^{−1/2} max_{k≤n} ‖e_k‖ → 0` and
  `‖S_n‖ = O_p(1)`.

Only second moments are used (no fourth moments, no conditional homoskedasticity).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal Matrix

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Billingsley's approximation theorem -/

/-- For a bounded (`dist (F x) (F y) ≤ M`) `L`-Lipschitz `F` and random elements `U`, `V`,
`|E F(U) − E F(V)| ≤ L ε + M P(‖U − V‖ ≥ ε)`. -/
theorem vsl_abs_integral_lip_sub_le {E : Type*} [SeminormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : E → ℝ} {M : ℝ}
    (hM : ∀ x y, dist (F x) (F y) ≤ M) {L : ℝ≥0} (hL : LipschitzWith L F) {U V : Ω → E}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {ε : ℝ} (hε : 0 ≤ ε) :
    |∫ ω, F (U ω) ∂P - ∫ ω, F (V ω) ∂P| ≤ L * ε + M * P.real {ω | ε ≤ ‖U ω - V ω‖} := by
  have hF_cont : Continuous F := hL.continuous
  have hM0 : 0 ≤ M := (dist_nonneg).trans (hM 0 0)
  have hΩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  set x₀ : E := U hΩ.some
  have h_int_U : Integrable (fun x => F (U x)) P := by
    refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a => ?_)
    have := hM (U a) x₀
    rw [← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub (F (U a)) (F x₀)).trans this
  have h_int_V : Integrable (fun x => F (V x)) P := by
    refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a => ?_)
    have := hM (V a) x₀
    rw [← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub (F (V a)) (F x₀)).trans this
  have h_int_sub : Integrable (fun a => ‖F (U a) - F (V a)‖) P := by
    rw [integrable_norm_iff (by fun_prop)]
    exact h_int_U.sub h_int_V
  rw [← integral_sub h_int_U h_int_V, ← Real.norm_eq_abs]
  calc ‖∫ a, F (U a) - F (V a) ∂P‖
      ≤ ∫ a, ‖F (U a) - F (V a)‖ ∂P := norm_integral_le_integral_norm _
    _ = ∫ a in {x | ‖U x - V x‖ < ε}, ‖F (U a) - F (V a)‖ ∂P
        + ∫ a in {x | ε ≤ ‖U x - V x‖}, ‖F (U a) - F (V a)‖ ∂P := by
      symm
      simp_rw [← not_lt]
      refine integral_add_compl₀ ?_ h_int_sub
      exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
    _ ≤ ∫ a in {x | ‖U x - V x‖ < ε}, L * ε ∂P
        + ∫ a in {x | ε ≤ ‖U x - V x‖}, M ∂P := by
      gcongr ?_ + ?_
      · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const ?_ ?_
        · exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
        · exact fun x hx => hL.norm_sub_le_of_le hx.le
      · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const fun a => ?_
        rw [← dist_eq_norm]
        exact hM _ _
    _ = L * ε * P.real {x | ‖U x - V x‖ < ε} + M * P.real {ω | ε ≤ ‖U ω - V ω‖} := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
        smul_eq_mul]
      ring
    _ ≤ L * ε + M * P.real {ω | ε ≤ ‖U ω - V ω‖} := by
      rw [mul_assoc]
      gcongr
      exact mul_le_of_le_one_right hε measureReal_le_one

set_option backward.isDefEq.respectTransparency.types false in
/-- **Billingsley's approximation theorem** (Billingsley, *Convergence of Probability Measures*,
1999, Thm 3.2): if `Y_{j,n} ⇒ Z_j` as `n → ∞` for each `j`, `Z_j → Z` in probability, and
`lim_j limsup_n P(‖Y_n − Y_{j,n}‖ ≥ ε) = 0` for every `ε > 0`, then `Y_n ⇒ Z`. -/
theorem vsl_tendstoInDistribution_of_approx {E : Type*} [SeminormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*}
    [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {Y : ℕ → Ω → E}
    {Yj : ℕ → ℕ → Ω → E} {Z : Ω' → E} {Zj : ℕ → Ω' → E} (hY : ∀ n, AEMeasurable (Y n) P)
    (hZ : AEMeasurable Z Q)
    (hYj : ∀ j, TendstoInDistribution (Yj j) atTop (Zj j) (fun _ => P) Q)
    (hZj : TendstoInMeasure Q Zj atTop Z)
    (happrox : ∀ ε > 0, ∀ η > 0, ∃ j₀, ∀ j ≥ j₀, ∀ᶠ n in atTop,
      P.real {ω | ε ≤ ‖Y n ω - Yj j n ω‖} ≤ η) :
    TendstoInDistribution Y atTop Z (fun _ => P) Q := by
  refine ⟨hY, hZ, ?_⟩
  suffices ∀ (F : E → ℝ) (_ : ∃ (C : ℝ), ∀ x y, dist (F x) (F y) ≤ C)
      (_ : ∃ L, LipschitzWith L F),
      Tendsto (fun n ↦ ∫ ω, F ω ∂(P.map (Y n))) atTop (𝓝 (∫ ω, F ω ∂(Q.map Z))) by
    rwa [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hM⟩ ⟨L, hL⟩
  have hFc : Continuous F := hL.continuous
  have hM0 : 0 ≤ M := (dist_nonneg).trans (hM 0 0)
  have hYjm : ∀ j n, AEMeasurable (Yj j n) P := fun j => (hYj j).forall_aemeasurable
  have hZjm : ∀ j, AEMeasurable (Zj j) Q := fun j => (hYj j).aemeasurable_limit
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := δ / (8 * (L + 1)) with hε
  set η : ℝ := δ / (8 * (M + 1)) with hη
  have hε0 : 0 < ε := by positivity
  have hη0 : 0 < η := by positivity
  have hLε : (L : ℝ) * ε ≤ δ / 8 := by
    rw [hε, mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [NNReal.coe_nonneg L]
  have hMη : M * η ≤ δ / 8 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨j₀, hj₀⟩ := happrox ε hε0 η hη0
  have hZ' := (tendstoInMeasure_iff_measureReal_norm.1 hZj) ε hε0
  obtain ⟨j, hjj, hjZ⟩ := ((eventually_ge_atTop j₀).and
    (hZ'.eventually (ge_mem_nhds hη0))).exists
  have hcl := (hYj j).tendsto
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hcl
  have hcl' := Metric.tendsto_atTop.1 (hcl F ⟨M, hM⟩ ⟨L, hL⟩) (δ / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hcl'
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hj₀ j hjj)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n ((le_max_left _ _).trans hn)
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  change dist (∫ ω, F ω ∂(P.map (Yj j n))) (∫ ω, F ω ∂(Q.map (Zj j))) < δ / 4 at h1
  rw [integral_map (hYjm j n) hFc.aestronglyMeasurable,
    integral_map (hZjm j) hFc.aestronglyMeasurable, Real.dist_eq] at h1
  rw [integral_map (hY n) hFc.aestronglyMeasurable, integral_map hZ hFc.aestronglyMeasurable,
    Real.dist_eq]
  have hA := vsl_abs_integral_lip_sub_le hM hL (hY n) (hYjm j n) hε0.le
  have hB := vsl_abs_integral_lip_sub_le hM hL (hZjm j) hZ hε0.le
  have hB' : Q.real {ω | ε ≤ ‖Zj j ω - Z ω‖} ≤ η := by
    have := hjZ
    simpa [Pi.sub_apply] using this
  calc |∫ ω, F (Y n ω) ∂P - ∫ ω, F (Z ω) ∂Q|
      ≤ |∫ ω, F (Y n ω) ∂P - ∫ ω, F (Yj j n ω) ∂P| +
        |∫ ω, F (Yj j n ω) ∂P - ∫ ω, F (Zj j ω) ∂Q| +
        |∫ ω, F (Zj j ω) ∂Q - ∫ ω, F (Z ω) ∂Q| := by
        refine (abs_sub_le _ (∫ ω, F (Zj j ω) ∂Q) _).trans ?_
        exact add_le_add (abs_sub_le _ _ _) le_rfl
    _ ≤ (L * ε + M * η) + δ / 4 + (L * ε + M * η) := by
        exact add_le_add (add_le_add
          (hA.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hM0))) h1.le)
          (hB.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB' hM0)))
    _ < δ := by linarith

/-! ### Blocks of the discrete partial sums -/

/-- The index `p_m = ⌊n m/K⌋` of the grid point `m/K` among `0, 1/n, …, 1`. -/
noncomputable def vslBlk (n K m : ℕ) : ℕ := ⌊(n : ℝ) * ((m : ℝ) / K)⌋₊

theorem vsl_blk_zero (n K : ℕ) : vslBlk n K 0 = 0 := by simp [vslBlk]

theorem vsl_blk_self (n : ℕ) {K : ℕ} (hK : 0 < K) : vslBlk n K K = n := by
  have : ((K : ℝ) / K) = 1 := div_self (by exact_mod_cast hK.ne')
  simp [vslBlk, this]

theorem vsl_blk_mono (n K : ℕ) : Monotone (vslBlk n K) := fun m m' h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg K)) (Nat.cast_nonneg n))

theorem vsl_blk_le (n : ℕ) {K m : ℕ} (hK : 0 < K) (hm : m ≤ K) : vslBlk n K m ≤ n :=
  (vsl_blk_mono n K hm).trans (vsl_blk_self n hK).le

/-- The blocks have length at most `n/K + 1`. -/
theorem vsl_blk_gap (n K m : ℕ) :
    ((vslBlk n K (m + 1) : ℕ) : ℝ) - vslBlk n K m ≤ n / K + 1 := by
  have h1 : (vslBlk n K (m + 1) : ℝ) ≤ n * (((m + 1 : ℕ) : ℝ) / K) :=
    Nat.floor_le (by positivity)
  have h2 : (n : ℝ) * ((m : ℝ) / K) < vslBlk n K m + 1 := Nat.lt_floor_add_one _
  have h3 : (n : ℝ) * (((m + 1 : ℕ) : ℝ) / K) = n * ((m : ℝ) / K) + n / K := by
    push_cast
    ring
  linarith

omit [MeasurableSpace Ω] in
/-- Summing over consecutive blocks: for monotone `p` with `p 0 = 0`,
`Σ_{k < p K} f k = Σ_{m<K} Σ_{p m ≤ k < p (m+1)} f k`. -/
theorem vsl_sum_blocks {p : ℕ → ℕ} (hp : Monotone p) (hp0 : p 0 = 0) (f : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ range (p K), f k = ∑ m ∈ range K, ∑ k ∈ Ico (p m) (p (m + 1)), f k := by
  induction K with
  | zero => simp [hp0]
  | succ K ih =>
    rw [sum_range_succ, ← ih, sum_range_add_sum_Ico _ (hp (Nat.le_succ K))]

omit [MeasurableSpace Ω] in
/-- For monotone `p` the blocks `[p m, p (m+1))` are disjoint, so a sum over blocks of terms
supported on the block containing `k` has at most one nonzero term. -/
theorem vsl_sum_ite_block_abs_le {p : ℕ → ℕ} (hp : Monotone p) (k K : ℕ) (g : ℕ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hg : ∀ m, |g m| ≤ c) :
    |∑ m ∈ range K, (if k ∈ Ico (p m) (p (m + 1)) then g m else 0)| ≤ c := by
  classical
  by_cases h : ∃ m ∈ range K, k ∈ Ico (p m) (p (m + 1))
  · obtain ⟨m, hm, hkm⟩ := h
    rw [Finset.sum_eq_single_of_mem m hm fun m' _ hne => ?_]
    · simpa [hkm] using hg m
    · have hk' : k ∉ Ico (p m') (p (m' + 1)) := by
        intro hk'
        rw [mem_Ico] at hkm hk'
        rcases lt_or_gt_of_ne hne with h | h
        · have := hp (show m' + 1 ≤ m by omega); omega
        · have := hp (show m + 1 ≤ m' by omega); omega
      simp [hk']
  · simp only [not_exists, not_and] at h
    rw [Finset.sum_eq_zero fun m hm => by simp [h m hm]]
    simpa using hc

/-- Clipping `a` to `[−c, c]`. -/
def vslClip (c a : ℝ) : ℝ := max (-c) (min c a)

theorem vsl_abs_clip_le {c : ℝ} (hc : 0 ≤ c) (a : ℝ) : |vslClip c a| ≤ c := by
  unfold vslClip
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem vsl_clip_eq {c a : ℝ} (h : |a| ≤ c) : vslClip c a = a := by
  unfold vslClip
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

theorem vsl_continuous_clip (c : ℝ) : Continuous (vslClip c) := by
  unfold vslClip
  fun_prop

/-! ### The within-block error -/

/-- The within-block error
`n⁻¹ Σ_{m<K} Σ_{p_m ≤ k < p_{m+1}} (S^x_k − S^x_{p_m}) y_k`, `S^x_k = x_0 + ⋯ + x_{k−1}`. -/
noncomputable def vslE1 (x y : ℕ → Ω → ℝ) (K n : ℕ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ m ∈ range K, ∑ k ∈ Ico (vslBlk n K m) (vslBlk n K (m + 1)),
    (∑ i ∈ range k, x i ω - ∑ i ∈ range (vslBlk n K m), x i ω) * y k ω

/-- One truncated summand of the within-block martingale transform:
`f = a · clip_c(S^x_k − S^x_j) · y_k` with `j ≤ k` is a square-integrable martingale difference
bounded by `|a| c |y_k|`. -/
theorem vsl_term_props {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹_›}
    {x y : ℕ → Ω → ℝ} (hx : ∀ k, StronglyMeasurable[ℱ (k + 1)] (x k))
    (hy : ∀ k, StronglyMeasurable[ℱ (k + 1)] (y k)) (hyL : ∀ k, MemLp (y k) 2 P)
    (hy0 : ∀ k, P[y k | ℱ k] =ᵐ[P] 0) {k j : ℕ} (hjk : j ≤ k) {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    StronglyMeasurable[ℱ (k + 1)] (fun ω => a * vslClip c
        (∑ i ∈ range k, x i ω - ∑ i ∈ range j, x i ω) * y k ω) ∧
      MemLp (fun ω => a * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range j, x i ω) * y k ω)
        2 P ∧
      P[fun ω => a * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range j, x i ω) * y k ω | ℱ k]
        =ᵐ[P] 0 ∧
      ∀ ω, |a * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range j, x i ω) * y k ω| ≤
        |a| * c * |y k ω| := by
  have hS : ∀ l, l ≤ k → StronglyMeasurable[ℱ k] (fun ω => ∑ i ∈ range l, x i ω) := by
    intro l hl
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
    exact (hx i).mono (ℱ.mono (by have := mem_range.1 hi; omega))
  set g : Ω → ℝ := fun ω => a * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range j, x i ω)
    with hg
  have hgm : StronglyMeasurable[ℱ k] g :=
    stronglyMeasurable_const.mul ((vsl_continuous_clip c).comp_stronglyMeasurable
      ((hS k le_rfl).sub (hS j hjk)))
  have hgb : ∀ ω, |g ω| ≤ |a| * c := fun ω => by
    rw [hg]
    simp only [abs_mul]
    exact mul_le_mul_of_nonneg_left (vsl_abs_clip_le hc _) (abs_nonneg a)
  have e : (fun ω => a * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range j, x i ω) * y k ω) =
      g * y k := by
    funext ω
    rfl
  rw [e]
  refine ⟨(hgm.mono (ℱ.mono (Nat.le_succ k))).mul (hy k), ?_, ?_, fun ω => ?_⟩
  · refine (hyL k).of_le_mul (c := |a| * c) ?_ (ae_of_all _ fun ω => ?_)
    · exact ((hgm.mono (ℱ.le k)).mul ((hy k).mono (ℱ.le (k + 1)))).aestronglyMeasurable
    · rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hgb ω) (abs_nonneg _)
  · refine (condExp_stronglyMeasurable_mul_of_bound (ℱ.le k) hgm
      ((hyL k).integrable one_le_two) (|a| * c) (ae_of_all _ fun ω => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact hgb ω
    · filter_upwards [hy0 k] with ω hω
      simp [hω]
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hgb ω) (abs_nonneg _)

/-- **The within-block error is uniformly small in probability** (the key estimate of the proof
of Theorem 16.6): for square-integrable martingale differences `x` (with uniformly integrable
squares) and `y` (with `E y_k² ≤ σ²`) relative to the same filtration, for all `ε, η > 0` there
is `K₀` such that for every `K ≥ K₀`, eventually `P(|n⁻¹ Σ_m Σ_{k ∈ block m}
(S^x_k − S^x_{p_m}) y_k| ≥ ε) ≤ η`. -/
theorem vsl_E1_small {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹_›}
    {x y : ℕ → Ω → ℝ} (hx : ∀ k, StronglyMeasurable[ℱ (k + 1)] (x k))
    (hxL : ∀ k, MemLp (x k) 2 P) (hx0 : ∀ k, P[x k | ℱ k] =ᵐ[P] 0)
    (hxUI : IsUnifSqIntegrable P x) (hy : ∀ k, StronglyMeasurable[ℱ (k + 1)] (y k))
    (hyL : ∀ k, MemLp (y k) 2 P) (hy0 : ∀ k, P[y k | ℱ k] =ᵐ[P] 0) {σ2 : ℝ}
    (hσ : ∀ k, ∫ ω, y k ω ^ 2 ∂P ≤ σ2) :
    ∀ ε > 0, ∀ η > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ᶠ n in atTop,
      P.real {ω | ε ≤ |vslE1 x y K n ω|} ≤ η := by
  intro ε hε η hη
  have hσ0 : 0 ≤ σ2 := (integral_nonneg fun ω => sq_nonneg _).trans (hσ 0)
  set θ : ℝ := min 1 (η * ε ^ 2 / (2 * (σ2 + 1))) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ2 : θ ^ 2 * σ2 / ε ^ 2 ≤ η / 2 := by
    have h1 : θ ^ 2 ≤ η * ε ^ 2 / (2 * (σ2 + 1)) := by
      have hθ1 : θ ≤ 1 := min_le_left _ _
      have : θ ^ 2 ≤ θ := by nlinarith
      exact this.trans (min_le_right _ _)
    rw [div_le_iff₀ (by positivity)]
    calc θ ^ 2 * σ2 ≤ η * ε ^ 2 / (2 * (σ2 + 1)) * σ2 := mul_le_mul_of_nonneg_right h1 hσ0
      _ ≤ η * ε ^ 2 / (2 * (σ2 + 1)) * (σ2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = η / 2 * ε ^ 2 := by field_simp
  obtain ⟨δ, hδ, N, hN⟩ := modulus_condition_polygonal_of_blocks P
    (fun k ω => ∑ i ∈ range k, x i ω) (martingale_block_condition hx hxL hx0 hxUI) θ hθ0
    (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / δ)
  refine ⟨K₀ + 1, fun K hK => ?_⟩
  have hKpos : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hKδ : 2 / (K : ℝ) ≤ δ := by
    rw [div_le_iff₀ hKr]
    have : (K₀ : ℝ) + 1 ≤ K := by exact_mod_cast hK
    rw [div_lt_iff₀ hδ] at hK₀
    nlinarith
  filter_upwards [eventually_ge_atTop (max N K)] with n hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnK : K ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < n := hKpos.trans_le hnK
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  set p := vslBlk n K with hp
  have hpm : Monotone p := vsl_blk_mono n K
  set c : ℝ := θ * √(n : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  set d : ℕ → Ω → ℝ := fun k ω => ∑ m ∈ range K, if k ∈ Ico (p m) (p (m + 1)) then
      (1 / (n : ℝ)) * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range (p m), x i ω) * y k ω
      else 0 with hd
  have hdm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k) := by
    intro k
    refine Finset.stronglyMeasurable_fun_sum _ fun m _ => ?_
    by_cases h : k ∈ Ico (p m) (p (m + 1))
    · simp only [h, ↓reduceIte]
      exact (vsl_term_props hx hy hyL hy0 (mem_Ico.1 h).1 hc0 (1 / (n : ℝ))).1
    · simp only [h, ↓reduceIte]
      exact stronglyMeasurable_const
  have hterm : ∀ k m, MemLp (fun ω => if k ∈ Ico (p m) (p (m + 1)) then
      (1 / (n : ℝ)) * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range (p m), x i ω) * y k ω
      else 0) 2 P ∧ P[fun ω => if k ∈ Ico (p m) (p (m + 1)) then
      (1 / (n : ℝ)) * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range (p m), x i ω) * y k ω
      else 0 | ℱ k] =ᵐ[P] 0 := by
    intro k m
    by_cases h : k ∈ Ico (p m) (p (m + 1))
    · simp only [h, ↓reduceIte]
      have := vsl_term_props hx hy hyL hy0 (mem_Ico.1 h).1 hc0 (1 / (n : ℝ))
      exact ⟨this.2.1, this.2.2.1⟩
    · simp only [h, ↓reduceIte]
      exact ⟨MemLp.zero, by rw [show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, condExp_zero]⟩
  have hdL : ∀ k, MemLp (d k) 2 P := fun k => memLp_finsetSum _ fun m _ => (hterm k m).1
  have hd0 : ∀ k, P[d k | ℱ k] =ᵐ[P] 0 := by
    intro k
    have e1 : d k = ∑ m ∈ range K, fun ω => if k ∈ Ico (p m) (p (m + 1)) then
        (1 / (n : ℝ)) * vslClip c (∑ i ∈ range k, x i ω - ∑ i ∈ range (p m), x i ω) * y k ω
        else 0 := by
      funext ω
      simp [hd, Finset.sum_apply]
    rw [e1]
    refine (condExp_finsetSum (fun m _ => (hterm k m).1.integrable one_le_two) _).trans ?_
    filter_upwards [ae_all_iff.2 fun m => (hterm k m).2] with ω hω
    rw [Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun m _ => hω m
  have hdb : ∀ k ω, |d k ω| ≤ 1 / (n : ℝ) * c * |y k ω| := by
    intro k ω
    refine vsl_sum_ite_block_abs_le hpm k K _ (by positivity) fun m => ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (vsl_abs_clip_le hc0 _) (by positivity)) (abs_nonneg _)
  have hd2 : ∀ k, ∫ ω, d k ω ^ 2 ∂P ≤ θ ^ 2 * σ2 / n := by
    intro k
    have hpt : ∀ ω, d k ω ^ 2 ≤ θ ^ 2 / n * y k ω ^ 2 := by
      intro ω
      have h1 := hdb k ω
      have h2 : (1 / (n : ℝ) * c) ^ 2 = θ ^ 2 / n := by
        rw [hc, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        field_simp
      calc d k ω ^ 2 = |d k ω| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / (n : ℝ) * c * |y k ω|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = θ ^ 2 / n * y k ω ^ 2 := by rw [mul_pow, h2, sq_abs]
    calc ∫ ω, d k ω ^ 2 ∂P ≤ ∫ ω, θ ^ 2 / n * y k ω ^ 2 ∂P :=
          integral_mono (hdL k).integrable_sq ((hyL k).integrable_sq.const_mul _) hpt
      _ = θ ^ 2 / n * ∫ ω, y k ω ^ 2 ∂P := integral_const_mul _ _
      _ ≤ θ ^ 2 / n * σ2 := mul_le_mul_of_nonneg_left (hσ k) (by positivity)
      _ = θ ^ 2 * σ2 / n := by ring
  have hKol := measureReal_sup_abs_ge_le_sq hdm hdL hd0 hε n
  have hA : P.real {ω | ε ≤ (range (n + 1)).sup' nonempty_range_add_one
      fun j => |∑ i ∈ range j, d i ω|} ≤ η / 2 := by
    refine hKol.trans ?_
    refine le_trans ?_ hθ2
    rw [div_le_div_iff_of_pos_right (by positivity)]
    calc ∑ k ∈ range n, ∫ ω, d k ω ^ 2 ∂P ≤ ∑ _k ∈ range n, θ ^ 2 * σ2 / n :=
          Finset.sum_le_sum fun k _ => hd2 k
      _ = θ ^ 2 * σ2 := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul]
          field_simp
  have hB : P.real {ω | θ ≤ modulus (polygonal n (fun k => (√(n : ℝ))⁻¹ *
      ∑ i ∈ range k, x i ω)) δ} ≤ η / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hN n hnN)
  have hsub : {ω | ε ≤ |vslE1 x y K n ω|} ⊆ {ω | ε ≤ (range (n + 1)).sup'
      nonempty_range_add_one fun j => |∑ i ∈ range j, d i ω|} ∪
      {ω | θ ≤ modulus (polygonal n (fun k => (√(n : ℝ))⁻¹ * ∑ i ∈ range k, x i ω)) δ} := by
    intro ω hω
    by_cases hmod : θ ≤ modulus (polygonal n (fun k => (√(n : ℝ))⁻¹ *
        ∑ i ∈ range k, x i ω)) δ
    · exact Or.inr hmod
    left
    have hmod' := not_le.1 hmod
    have hbd : ∀ m ∈ range K, ∀ k ∈ Ico (p m) (p (m + 1)),
        |∑ i ∈ range k, x i ω - ∑ i ∈ range (p m), x i ω| ≤ c := by
      intro m hm k hk
      have hm' := mem_range.1 hm
      have hk' := mem_Ico.1 hk
      have hkn : k ≤ n := (hk'.2.le.trans (vsl_blk_le n hKpos (by omega)))
      have hpn : p m ≤ n := hk'.1.trans hkn
      set X := polygonal n (fun k => (√(n : ℝ))⁻¹ * ∑ i ∈ range k, x i ω) with hX
      have hgap := vsl_blk_gap n K m
      have hdist : |((⟨(k : ℝ) / n, natCast_div_mem_unitInterval hkn⟩ : unitInterval) : ℝ) -
          ((⟨(p m : ℝ) / n, natCast_div_mem_unitInterval hpn⟩ : unitInterval) : ℝ)| ≤ δ := by
        simp only
        rw [← sub_div, abs_div, abs_of_pos hnr, div_le_iff₀ hnr]
        have hk1 : (k : ℝ) + 1 ≤ p (m + 1) := by exact_mod_cast hk'.2
        have hk2 : (p m : ℝ) ≤ k := by exact_mod_cast hk'.1
        rw [abs_of_nonneg (by linarith)]
        have h3 : (n : ℝ) / K + 1 ≤ 2 / K * n := by
          have : (K : ℝ) ≤ n := by exact_mod_cast hnK
          rw [div_add_one hKr.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hKr]
          linarith
        nlinarith
      have h := abs_sub_le_modulus' X hdist
      rw [hX, polygonal_grid _ hkn, polygonal_grid _ hpn, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hnr))] at h
      have h' : (√(n : ℝ))⁻¹ * |∑ i ∈ range k, x i ω - ∑ i ∈ range (p m), x i ω| ≤ θ :=
        h.trans hmod'.le
      rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hnr)] at h'
      rw [hc]
      linarith
    have heq : ∑ i ∈ range n, d i ω = vslE1 x y K n ω := by
      simp only [hd]
      rw [Finset.sum_comm]
      unfold vslE1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hsubset : Ico (p m) (p (m + 1)) ⊆ range n := fun k hk => mem_range.2
        ((mem_Ico.1 hk).2.trans_le (vsl_blk_le n hKpos (by have := mem_range.1 hm; omega)))
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsubset, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [vsl_clip_eq (hbd m hm k hk)]
      ring
    have hω' : ε ≤ |vslE1 x y K n ω| := hω
    change ε ≤ _
    refine hω'.trans ?_
    rw [← heq]
    exact le_sup' (fun j => |∑ i ∈ range j, d i ω|) (mem_range.2 (Nat.lt_succ_self n))
  calc P.real {ω | ε ≤ |vslE1 x y K n ω|} ≤ P.real ({ω | ε ≤ (range (n + 1)).sup'
        nonempty_range_add_one fun j => |∑ i ∈ range j, d i ω|} ∪
        {ω | θ ≤ modulus (polygonal n (fun k => (√(n : ℝ))⁻¹ * ∑ i ∈ range k, x i ω)) δ}) :=
        measureReal_mono hsub
    _ ≤ η / 2 + η / 2 := (measureReal_union_le _ _).trans (add_le_add hA hB)
    _ = η := add_halves η

/-! ### The decomposition of the sample covariance and the interpolation error -/

omit [MeasurableSpace Ω] in
/-- **Block decomposition** of the discrete stochastic integral: for `K > 0`,
`n⁻¹ Σ_{k<n} S^x_k y_k = n⁻¹ Σ_{m<K} S^x_{p_m}(S^y_{p_{m+1}} − S^y_{p_m}) + E1`. -/
theorem vsl_sxe_decomp (x y : ℕ → Ω → ℝ) {K : ℕ} (hK : 0 < K) (n : ℕ) (ω : Ω) :
    (1 / (n : ℝ)) * ∑ k ∈ range n, (∑ i ∈ range k, x i ω) * y k ω =
      (1 / (n : ℝ)) * ∑ m ∈ range K, (∑ i ∈ range (vslBlk n K m), x i ω) *
        (∑ i ∈ range (vslBlk n K (m + 1)), y i ω - ∑ i ∈ range (vslBlk n K m), y i ω) +
      vslE1 x y K n ω := by
  unfold vslE1
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  conv_lhs => rw [← vsl_blk_self n hK, vsl_sum_blocks (vsl_blk_mono n K) (vsl_blk_zero n K)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_range_add_sum_Ico _ (vsl_blk_mono n K (Nat.le_succ m)), add_sub_cancel_left,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The interpolation error** (deterministic): if the increments of `s_a`, `s_b` up to `n` are
at most `μ`, the Riemann sum of the polygonal paths on the grid `m/K` differs from the sum over
the grid indices `p_m = ⌊nm/K⌋` by at most `2Kμ(‖X_a‖ + ‖X_b‖)`. -/
theorem vsl_E2_le (n : ℕ) {K : ℕ} (hK : 0 < K) (sa sb : ℕ → ℝ) {μ : ℝ}
    (hμa : ∀ k ≤ n, |sa (k + 1) - sa k| ≤ μ) (hμb : ∀ k ≤ n, |sb (k + 1) - sb k| ≤ μ) :
    |sti_riemann K (polygonal n sa) (polygonal n sb) - ∑ m ∈ range K, sa (vslBlk n K m) *
      (sb (vslBlk n K (m + 1)) - sb (vslBlk n K m))| ≤
      K * (2 * μ * (‖polygonal n sa‖ + ‖polygonal n sb‖)) := by
  have hμ0 : 0 ≤ μ := (abs_nonneg _).trans (hμa 0 (Nat.zero_le n))
  have hval : ∀ (s : ℕ → ℝ), (∀ k ≤ n, |s (k + 1) - s k| ≤ μ) → ∀ m ≤ K,
      |pathExt (polygonal n s) (sti_grid K m) - s (vslBlk n K m)| ≤ μ := by
    intro s hs m hm
    have hg := sti_grid_mem hm
    rw [vsi_pathExt_eq _ hg]
    have h := vfc_abs_polygonal_sub_floor_le n s ⟨sti_grid K m, hg⟩
    have he : ⌊(n : ℝ) * ((⟨sti_grid K m, hg⟩ : unitInterval) : ℝ)⌋₊ = vslBlk n K m := rfl
    rw [he] at h
    exact h.trans (hs _ (vsl_blk_le n hK hm))
  have hgrid : ∀ (s : ℕ → ℝ) (m : ℕ), m ≤ K → |s (vslBlk n K m)| ≤ ‖polygonal n s‖ := by
    intro s m hm
    have hp := vsl_blk_le n hK hm
    rw [← polygonal_grid s hp, ← Real.norm_eq_abs]
    exact (polygonal n s).norm_coe_le_norm _
  unfold sti_riemann
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [show (K : ℝ) * (2 * μ * (‖polygonal n sa‖ + ‖polygonal n sb‖)) =
    ∑ _m ∈ range K, 2 * μ * (‖polygonal n sa‖ + ‖polygonal n sb‖) by
      rw [Finset.sum_const, card_range, nsmul_eq_mul]]
  refine Finset.sum_le_sum fun m hm => ?_
  have hmK : m + 1 ≤ K := mem_range.1 hm
  set A := pathExt (polygonal n sa) (sti_grid K m)
  set B1 := pathExt (polygonal n sb) (sti_grid K (m + 1))
  set B0 := pathExt (polygonal n sb) (sti_grid K m)
  have hA := hval sa hμa m (by omega)
  have hB1 := hval sb hμb (m + 1) hmK
  have hB0 := hval sb hμb m (by omega)
  have hsa := hgrid sa m (by omega)
  have hB1n : |B1| ≤ ‖polygonal n sb‖ := abs_pathExt_le _ _
  have hB0n : |B0| ≤ ‖polygonal n sb‖ := abs_pathExt_le _ _
  have e : A * (B1 - B0) - sa (vslBlk n K m) * (sb (vslBlk n K (m + 1)) - sb (vslBlk n K m)) =
      (A - sa (vslBlk n K m)) * (B1 - B0) + sa (vslBlk n K m) *
        ((B1 - sb (vslBlk n K (m + 1))) - (B0 - sb (vslBlk n K m))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |B1 - B0| ≤ 2 * ‖polygonal n sb‖ := (abs_sub _ _).trans (by linarith)
  have h2 : |(B1 - sb (vslBlk n K (m + 1))) - (B0 - sb (vslBlk n K m))| ≤ 2 * μ :=
    (abs_sub _ _).trans (by linarith)
  have hn1 : 0 ≤ ‖polygonal n sb‖ := norm_nonneg _
  calc |A - sa (vslBlk n K m)| * |B1 - B0| +
        |sa (vslBlk n K m)| * |B1 - sb (vslBlk n K (m + 1)) - (B0 - sb (vslBlk n K m))|
      ≤ μ * (2 * ‖polygonal n sb‖) + ‖polygonal n sa‖ * (2 * μ) :=
        add_le_add (mul_le_mul hA h1 (abs_nonneg _) hμ0)
          (mul_le_mul hsa h2 (abs_nonneg _) (norm_nonneg _))
    _ = 2 * μ * (‖polygonal n sa‖ + ‖polygonal n sb‖) := by ring

omit [MeasurableSpace Ω] in
/-- Convergence in probability in a finite product of seminormed groups is coordinatewise. -/
theorem vsl_tendstoInMeasure_pi [MeasurableSpace Ω] {κ : Type*} [Fintype κ] {E : κ → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] {Q : Measure Ω} {f : ℕ → Ω → (i : κ) → E i}
    {g : Ω → (i : κ) → E i}
    (h : ∀ i, TendstoInMeasure Q (fun n ω => f n ω i) atTop (fun ω => g ω i)) :
    TendstoInMeasure Q f atTop g := by
  have h' := fun i => tendstoInMeasure_iff_norm.1 (h i)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hle : ∀ n, Q {ω | ε ≤ ‖f n ω - g ω‖} ≤ ∑ i, Q {ω | ε ≤ ‖f n ω i - g ω i‖} := by
    intro n
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le Q _)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hne
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hne
    exact absurd hω (not_le.2 ((pi_norm_lt_iff hε).2 fun i => by simpa using hne i))
  have hs : Tendsto (fun n => ∑ i, Q {ω | ε ≤ ‖f n ω i - g ω i‖}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (s := Finset.univ) fun i _ => h' i ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) hle

/-! ### Theorem 16.6, vector case -/

variable {ι : Type*}

/-- `n⁻¹ Σ_{k<n} S_k e_k'` (rows indexed by `S`, columns by `e`), `S_k = e_0 + ⋯ + e_{k−1}`. -/
noncomputable def vslSxe (e : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : ι → ι → ℝ :=
  fun a b => (1 / (n : ℝ)) * ∑ k ∈ range n, (∑ i ∈ range k, e i ω a) * e k ω b

/-- The Riemann matrix `Σ_{i<N} F(i/N)(F((i+1)/N) − F(i/N))'` of a vector path. -/
noncomputable def vslRiem (N : ℕ) (F : ι → C(unitInterval, ℝ)) : ι → ι → ℝ :=
  fun a b => sti_riemann N (F a) (F b)

/-- `∫₀¹ B dB' = A(∫₀¹ W dW')Aᵀ` for `B = AW`. -/
noncomputable def vslIto [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (W : ι → C(unitInterval, ℝ)) : ι → ι → ℝ :=
  fun a b => ∑ l, ∑ m, A a l * A b m * vsiIto W l m

/-- The Riemann matrix is a continuous functional of the path. -/
theorem vsl_continuous_riem (N : ℕ) : Continuous (vslRiem (ι := ι) N) := by
  unfold vslRiem
  refine continuous_pi fun a => continuous_pi fun b => ?_
  have h := (vsi_continuous_riemann N).comp
    ((continuous_apply (A := fun _ : ι => C(unitInterval, ℝ)) a).prodMk (continuous_apply b))
  exact h

/-- The vector sample covariance `n⁻¹ Σ S_k e_k'` is measurable. -/
theorem vsl_measurable_sxe {e : ℕ → Ω → ι → ℝ} (he : ∀ k, Measurable (e k)) (n : ℕ) :
    Measurable (vslSxe e n) :=
  measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b =>
    measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply a).comp (he i)).mul
        ((measurable_pi_apply b).comp (he k)))

omit [MeasurableSpace Ω] in
/-- Convergence in probability to a random limit is convergence of the difference to zero. -/
theorem vsl_tendstoInMeasure_sub_iff [MeasurableSpace Ω] {E : Type*} [SeminormedAddCommGroup E]
    {Q : Measure Ω} {f : ℕ → Ω → E} {g : Ω → E} :
    TendstoInMeasure Q f atTop g ↔ TendstoInMeasure Q (fun n ω => f n ω - g ω) atTop 0 := by
  simp only [tendstoInMeasure_iff_norm, Pi.zero_apply, sub_zero]

/-- **The interpolation error tends to zero in probability**: for fixed `K > 0`,
`R_K(S_n^{(a)}, S_n^{(b)}) − n⁻¹ Σ_{m<K} S^a_{p_m}(S^b_{p_{m+1}} − S^b_{p_m}) →p 0`. -/
theorem vsl_E2_tendsto [Fintype ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℕ → Ω → ι → ℝ} (he : ∀ k, Measurable (e k)) (hst : IsStrictlyStationary P e)
    (herg : IsErgodicProc P e) (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P)
    (hOp : IsOpOne P (vfcPsp e)) {K : ℕ} (hK : 0 < K) (a b : ι) :
    TendstoInMeasure P (fun n ω => sti_riemann K (vfcPsp e n ω a) (vfcPsp e n ω b) -
      (1 / (n : ℝ)) * ∑ m ∈ range K, (∑ i ∈ range (vslBlk n K m), e i ω a) *
        (∑ i ∈ range (vslBlk n K (m + 1)), e i ω b - ∑ i ∈ range (vslBlk n K m), e i ω b))
      atTop 0 := by
  set μ : ℕ → Ω → ℝ := fun n ω => (√(n : ℝ))⁻¹ *
    (range (n + 1)).sup' nonempty_range_add_one (fun k => ‖e k ω‖) with hμ
  have hμm : ∀ n, Measurable (μ n) := fun n => measurable_const.mul (by
    have := Finset.measurable_sup' (s := range (n + 1)) nonempty_range_add_one
      (f := fun k ω => ‖e k ω‖) fun k _ => (he k).norm
    convert this using 1
    funext ω
    rw [Finset.sup'_apply])
  have hμ0 : TendstoInMeasure P μ atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hμm n).aestronglyMeasurable) ?_
    filter_upwards [vfc_max_small he hst herg hL] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hω (ε / 2) (by positivity)).and
      (eventually_gt_atTop 0))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hb, hn0⟩ := hN n hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, hμ]
    simp only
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
  have hv : IsOpOne P (fun n ω => ‖vfcPsp e n ω‖) := fun ε hε =>
    (hOp ε hε).imp fun M h => by simpa using h
  have hprod := stochorder_isop_mul_isOpOne hμ0 hv
  have hprod4 : TendstoInMeasure P (fun n ω => 4 * K * (μ n ω * ‖vfcPsp e n ω‖)) atTop 0 := by
    have h := theorem_6_6 (c := (0 : ℝ)) hprod (g := fun x => 4 * K * x) (by fun_prop)
    simp only [mul_zero] at h
    exact h
  refine vfc_tendstoInMeasure_of_abs_le hprod4 fun n ω => ?_
  set sa : ℕ → ℝ := fun k => (∑ i ∈ range k, e i ω a) / √(n : ℝ) with hsa
  set sb : ℕ → ℝ := fun k => (∑ i ∈ range k, e i ω b) / √(n : ℝ) with hsb
  have hinc : ∀ (c : ι), ∀ k ≤ n, |(∑ i ∈ range (k + 1), e i ω c) / √(n : ℝ) -
      (∑ i ∈ range k, e i ω c) / √(n : ℝ)| ≤ μ n ω := by
    intro c k hk
    rw [← sub_div, sum_range_succ, add_sub_cancel_left, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul, hμ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_le_pi_norm (e k ω) c).trans ?_
    exact le_sup' (fun k => ‖e k ω‖) (mem_range.2 (Nat.lt_succ_of_le hk))
  have h := vsl_E2_le n hK sa sb (hinc a) (hinc b)
  have hD : ∑ m ∈ range K, sa (vslBlk n K m) * (sb (vslBlk n K (m + 1)) - sb (vslBlk n K m)) =
      (1 / (n : ℝ)) * ∑ m ∈ range K, (∑ i ∈ range (vslBlk n K m), e i ω a) *
        (∑ i ∈ range (vslBlk n K (m + 1)), e i ω b - ∑ i ∈ range (vslBlk n K m), e i ω b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hsa, hsb]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have hs : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
      have hs0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast h0)).ne'
      field_simp
      rw [hs]
      ring
  rw [← hD]
  have hna : ‖polygonal n sa‖ ≤ ‖vfcPsp e n ω‖ := norm_le_pi_norm (vfcPsp e n ω) a
  have hnb : ‖polygonal n sb‖ ≤ ‖vfcPsp e n ω‖ := norm_le_pi_norm (vfcPsp e n ω) b
  have hμn : 0 ≤ μ n ω := mul_nonneg (by positivity) ((norm_nonneg _).trans
    (le_sup' (fun k => ‖e k ω‖) (mem_range.2 (Nat.succ_pos n))))
  refine h.trans ?_
  calc (K : ℝ) * (2 * μ n ω * (‖polygonal n sa‖ + ‖polygonal n sb‖))
      ≤ K * (2 * μ n ω * (‖vfcPsp e n ω‖ + ‖vfcPsp e n ω‖)) := by gcongr
    _ = 4 * K * (μ n ω * ‖vfcPsp e n ω‖) := by ring

/-- Hansen, **Theorem 16.6** (p. 559), the basic application in the vector case: let
`(e_t, ℱ_t)` be a strictly stationary and ergodic vector martingale difference sequence with
`Σ = E e_t e_t' < ∞`, `S_k = e_0 + ⋯ + e_{k−1}`, and `AAᵀ = Σ`. Then, jointly with the
partial-sum process `S_n(r)` (Theorem 16.1), `n⁻¹ Σ_{k<n} S_k e_k' ⇒ ∫₀¹ B dB'` with `B = AW`, a
Brownian motion with covariance `Σ`, and `∫₀¹ B dB' = A(∫₀¹ W dW')Aᵀ` (Definition 16.4,
`vsiIto`). Only second moments are assumed. -/
theorem theorem_16_6_vec [Fintype ι] [DecidableEq ι] [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {e : ℕ → Ω → ι → ℝ}
    (hmds : ∀ a, IsMDS P ℱ fun k ω => e k ω a)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hL : ∀ a, MemLp (fun ω => e 0 ω a) 2 P) {A : Matrix ι ι ℝ} (hA : A * Aᵀ = vfcCov P e) :
    haveI := vfc_isProbabilityMeasure_wiener ι
    TendstoInDistribution (fun n ω => (vfcPsp e n ω, vslSxe e n ω)) atTop
      (fun W => (vfcLin A W, vslIto A W)) (fun _ => P) (vfcWiener ι) := by
  have := vfc_isProbabilityMeasure_wiener ι
  have he := vfc_measurable_of_mds hmds
  have hLk : ∀ k b, MemLp (fun ω => e k ω b) 2 P := fun k b =>
    (vfc_identDistrib_coord he hst k b).memLp_iff.2 (hL b)
  have hF := theorem_16_1_vec hmds hst herg hL hA
  have hOp : IsOpOne P (vfcPsp e) := stochorder_isOpOne_of_tendstoInDistribution hF
  have hIm : ∀ l m, AEMeasurable (fun W : ι → C(unitInterval, ℝ) => vsiIto W l m)
      (vfcWiener ι) := fun l m =>
    (vsi_ito_dyadic l m).aemeasurable fun j =>
      (vsi_measurable_riemann _ (measurable_pi_apply l) (measurable_pi_apply m)).aemeasurable
  have hZm : AEMeasurable (fun W => (vfcLin A W, vslIto A W)) (vfcWiener ι) :=
    (vfc_continuous_lin A).measurable.aemeasurable.prodMk (aemeasurable_pi_iff.2 fun a =>
      aemeasurable_pi_iff.2 fun b => Finset.aemeasurable_fun_sum _ fun l _ =>
        Finset.aemeasurable_fun_sum _ fun m _ => (hIm l m).const_mul _)
  refine vsl_tendstoInDistribution_of_approx
    (Yj := fun j n ω => (vfcPsp e n ω, vslRiem (2 ^ j) (vfcPsp e n ω)))
    (Zj := fun j W => (vfcLin A W, vslRiem (2 ^ j) (vfcLin A W)))
    (fun n => ((vfc_measurable_psp he n).prodMk (vsl_measurable_sxe he n)).aemeasurable) hZm
    (fun j => hF.continuous_comp (g := fun F => (F, vslRiem (2 ^ j) F))
      (continuous_id.prodMk (vsl_continuous_riem _))) ?_ ?_
  · -- the Riemann sums of `B` converge to `∫ B dB'`
    have h2 : TendstoInMeasure (vfcWiener ι) (fun j W => vslRiem (2 ^ j) (vfcLin A W)) atTop
        (vslIto A) := by
      refine vsl_tendstoInMeasure_pi fun a => vsl_tendstoInMeasure_pi fun b => ?_
      rw [vsl_tendstoInMeasure_sub_iff]
      have e1 : ∀ (j : ℕ) (W : ι → C(unitInterval, ℝ)), vslRiem (2 ^ j) (vfcLin A W) a b -
          vslIto A W a b = ∑ l, ∑ m, A a l * A b m *
            (sti_riemann (2 ^ j) (W l) (W m) - vsiIto W l m) := by
        intro j W
        simp only [vslRiem, vslIto, vsi_riemann_lin, ← Finset.sum_sub_distrib, mul_sub]
      simp only [e1]
      refine slutsky_isop_finset_sum _ fun l _ => slutsky_isop_finset_sum _ fun m _ => ?_
      have h := theorem_6_6 (c := (0 : ℝ)) (vsl_tendstoInMeasure_sub_iff.1 (vsi_ito_dyadic l m))
        (g := fun x => A a l * A b m * x) (by fun_prop)
      simp only [mul_zero] at h
      exact h
    rw [tendstoInMeasure_iff_norm] at h2 ⊢
    intro ε hε
    refine (h2 ε hε).congr fun j => ?_
    congr 1
    ext W
    simp only [Set.mem_ofPred_eq, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _)]
  · -- the approximation condition
    intro ε hε η hη
    set q : ℕ := Fintype.card ι * Fintype.card ι with hq
    set η' : ℝ := η / (2 * (q + 1)) with hη'
    have hη'0 : 0 < η' := by positivity
    have hE1 : ∀ a b : ι, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ᶠ n in atTop, P.real {ω | ε / 2 ≤
        |vslE1 (fun k ω => e k ω a) (fun k ω => e k ω b) K n ω|} ≤ η' := fun a b =>
      vsl_E1_small (hmds a).1 (fun k => hLk k a) (hmds a).2.2
        (isUnifSqIntegrable_of_identDistrib ((measurable_pi_apply a).comp (he 0)) (hL a)
          fun k => vfc_identDistrib_coord he hst k a)
        (hmds b).1 (fun k => hLk k b) (hmds b).2.2 (σ2 := ∫ ω, e 0 ω b ^ 2 ∂P)
        (fun k => le_of_eq
          ((vfc_identDistrib_coord he hst k b).comp (measurable_id.pow_const 2)).integral_eq)
        (ε / 2) (by positivity) η' hη'0
    choose K₀ hK₀ using hE1
    refine ⟨Finset.univ.sup fun p : ι × ι => K₀ p.1 p.2, fun j hj => ?_⟩
    have hKj : ∀ a b, K₀ a b ≤ 2 ^ j := fun a b =>
      (Finset.le_sup (f := fun p : ι × ι => K₀ p.1 p.2) (Finset.mem_univ (a, b))).trans
        (hj.trans j.lt_two_pow_self.le)
    have hKpos : 0 < 2 ^ j := by positivity
    set E2 : ι → ι → ℕ → Ω → ℝ := fun a b n ω =>
      sti_riemann (2 ^ j) (vfcPsp e n ω a) (vfcPsp e n ω b) - (1 / (n : ℝ)) *
        ∑ m ∈ range (2 ^ j), (∑ i ∈ range (vslBlk n (2 ^ j) m), e i ω a) *
          (∑ i ∈ range (vslBlk n (2 ^ j) (m + 1)), e i ω b -
            ∑ i ∈ range (vslBlk n (2 ^ j) m), e i ω b) with hE2
    have hE2s : ∀ a b, ∀ᶠ n in atTop, P.real {ω | ε / 2 ≤ |E2 a b n ω|} ≤ η' := by
      intro a b
      have h := vsl_E2_tendsto he hst herg hL hOp hKpos a b
      rw [tendstoInMeasure_iff_measureReal_norm] at h
      filter_upwards [(h (ε / 2) (by positivity)).eventually (ge_mem_nhds hη'0)] with n hn
      simpa [hE2, Real.norm_eq_abs] using hn
    filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b =>
      hK₀ a b (2 ^ j) (hKj a b), eventually_all.2 fun a => eventually_all.2 fun b =>
      hE2s a b] with n h1 h2
    have hsub : {ω | ε ≤ ‖(vfcPsp e n ω, vslSxe e n ω) -
        (vfcPsp e n ω, vslRiem (2 ^ j) (vfcPsp e n ω))‖} ⊆ ⋃ a, ⋃ b,
        ({ω | ε / 2 ≤ |vslE1 (fun k ω => e k ω a) (fun k ω => e k ω b) (2 ^ j) n ω|} ∪
          {ω | ε / 2 ≤ |E2 a b n ω|}) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
        max_eq_right (norm_nonneg _)] at hω
      by_contra hne
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or,
        not_le] at hne
      refine absurd hω (not_le.2 ((pi_norm_lt_iff hε).2 fun a =>
        (pi_norm_lt_iff hε).2 fun b => ?_))
      have hdec := vsl_sxe_decomp (fun k ω => e k ω a) (fun k ω => e k ω b) hKpos n ω
      have heq : (vslSxe e n ω - vslRiem (2 ^ j) (vfcPsp e n ω)) a b =
          vslE1 (fun k ω => e k ω a) (fun k ω => e k ω b) (2 ^ j) n ω - E2 a b n ω := by
        simp only [Pi.sub_apply, vslSxe, vslRiem, hE2]
        rw [hdec]
        ring
      rw [heq, Real.norm_eq_abs]
      obtain ⟨hn1, hn2⟩ := hne a b
      calc |vslE1 (fun k ω => e k ω a) (fun k ω => e k ω b) (2 ^ j) n ω - E2 a b n ω|
          ≤ |vslE1 (fun k ω => e k ω a) (fun k ω => e k ω b) (2 ^ j) n ω| + |E2 a b n ω| :=
            abs_sub _ _
        _ < ε / 2 + ε / 2 := add_lt_add hn1 hn2
        _ = ε := add_halves ε
    refine (measureReal_mono hsub).trans ?_
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun a _ => measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ a, ∑ b, P.real ({ω | ε / 2 ≤
          |vslE1 (fun k ω => e k ω a) (fun k ω => e k ω b) (2 ^ j) n ω|} ∪
          {ω | ε / 2 ≤ |E2 a b n ω|})
        ≤ ∑ _a : ι, ∑ _b : ι, (η' + η') := Finset.sum_le_sum fun a _ => Finset.sum_le_sum
          fun b _ => (measureReal_union_le _ _).trans (add_le_add (h1 a b) (h2 a b))
      _ = q * (2 * η') := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hq]
          push_cast
          ring
      _ ≤ η := by
          rw [hη']
          have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
          rw [show (q : ℝ) * (2 * (η / (2 * (q + 1)))) = η * (q / (q + 1)) by field_simp]
          exact mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).2 (by linarith))

end Hansen.NonStationaryTimeSeries
