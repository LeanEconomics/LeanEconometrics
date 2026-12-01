/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.SampleAutocov
import EMFErgodicStationary.VarianceOfMean

/-!
# Consistency of kernel (HAC) estimators with a growing bandwidth (Hayashi §6.6, pp. 408–410;
Hansen §14.35, p. 484)

Hayashi (p. 409, footnote 12) cites Andrews (1991) and Den Haan–Levin for the consistency of
kernel estimators `Ŝ = Σ_{|j|<n} k(j/q(n)) Γ̂_j` with `q(n) → ∞`; Hansen's **Theorem 14.34**
(p. 484, citing B. E. Hansen 1992) states it for Newey–West under the mixing assumptions of
Theorem 14.32 strengthened to `Σ_ℓ α(ℓ)^{1/2−4/r} < ∞`, with `M → ∞` and `M³/n = O(1)`.
Neither book proves it. Here it is proved under explicit sufficient conditions:

* the data `X_t` are strictly stationary and ergodic, `ĝ_t = g(X_t) − A(X_t) θ̂_n` as in
  `SampleAutocov`, with `E g_a(X_0)² < ∞`, `E A_{ac}(X_0)² < ∞`, and the lag products
  `u_s = g_a(X_{s+i}) g_b(X_s)` square integrable;
* **(dependence)** the autocovariances of every lag-product process `u^{(i,a,b)}` are bounded by
  one summable sequence `c` (uniformly in `i, a, b`): the standard consequence of absolutely
  summable autocovariances and fourth-order cumulants, and what α-mixing with Hansen's moment
  and summability conditions delivers through Davydov's inequality (Hansen Ch 14 project);
* `Σ_j |Γ_j(a, b)| < ∞`;
* **(kernel)** `|k| ≤ B`, `k(x) → 1` as `x → 0`, `Σ_{0≤i<N} |k(i/Q)| ≤ B Q` for `Q ≥ 1` — the
  truncated, Bartlett and QS kernels satisfy it (`hack_*_props`);
* **(bandwidth)** `q(n) → ∞`, `q(n)²/n → 0`, and `q(n) Σ_c |θ̂_{n,c}| →p 0` (e.g. `√n`-consistent
  `θ̂` and `q(n)/√n → 0`).

Then `Ŝ →p S = Γ₀ + Σ_{j≥1} (Γ_j + Γ_j')` (`hac_consistent`). The proof splits
`Ŝ − S = D_n + V_n + (b_n − S)`: the estimation error `D_n` (bounded by
`(1 + 2Bq)(T + T²) R_n`, `SampleAutocov`), the sampling error `V_n` of the infeasible
autocovariances (mean square `O((1 + q²)/n)` from the dependence condition and Hansen (14.8)),
and the bias `b_n − S → 0` (dominated convergence, as in Miao's `gm_longRunVar_limit`).

* `hac_consistent_trunc`, `hac_consistent_bartlett`, `hac_consistent_qs`: the three kernels.
* `theorem_14_34`: Hansen's Newey–West version with `q = M + 1`, `M → ∞`, `M³/n = O(1)` and
  `√n`-consistent `α̂` (the dependence condition replacing the mixing conditions).
* `hacc_rate_instance`, `hacc_iid_instance`: the bandwidth conditions are met by `q(n) = n^{1/4}`
  and the dependence, moment and summability conditions by every i.i.d. sequence with
  `E g(X_0) = 0` and `E(g_a g_b)(X_0)² < ∞` (non-vacuity).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics Matrix
open Miao.StructuralEstimation

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-! ### The one-sided kernel combination -/

/-- `γ₀ + Σ_{i=1}^{n−1} w_i (γ_i + γ'_i)`: the entry `(a, b)` of a kernel estimator, with
`γ_i = Γ̂_i(a, b)` and `γ'_i = Γ̂_i(b, a)`. -/
noncomputable def haccComb (w : ℕ → ℝ) (n : ℕ) (γ γ' : ℕ → ℝ) : ℝ :=
  γ 0 + ∑ i ∈ Finset.Ico 1 n, w i * (γ i + γ' i)

theorem hacc_hac_apply {K : ℕ} (w : ℕ → ℝ) (hs : ℕ → Fin K → ℝ) (n : ℕ) (a b : Fin K) :
    gm_hac w hs n a b = haccComb w n (fun i => gm_sampleAutocov hs n i a b)
      (fun i => gm_sampleAutocov hs n i b a) := by
  simp [gm_hac, haccComb, Matrix.sum_apply, mul_add]

theorem hacc_comb_add3 (w : ℕ → ℝ) (n : ℕ) (x y z x' y' z' : ℕ → ℝ) :
    haccComb w n (fun i => x i + y i + z i) (fun i => x' i + y' i + z' i) =
      haccComb w n x x' + haccComb w n y y' + haccComb w n z z' := by
  unfold haccComb
  have : ∑ i ∈ Finset.Ico 1 n, w i * (x i + y i + z i + (x' i + y' i + z' i)) =
      ∑ i ∈ Finset.Ico 1 n, w i * (x i + x' i) + ∑ i ∈ Finset.Ico 1 n, w i * (y i + y' i) +
        ∑ i ∈ Finset.Ico 1 n, w i * (z i + z' i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  ring

/-- `|γ₀ + Σ w_i(γ_i + γ'_i)| ≤ (1 + 2 Σ |w_i|) M` when all `|γ_i|, |γ'_i| ≤ M`. -/
theorem hacc_comb_abs_le (w : ℕ → ℝ) (n : ℕ) (γ γ' : ℕ → ℝ) {M : ℝ} (hM : ∀ i, |γ i| ≤ M)
    (hM' : ∀ i, |γ' i| ≤ M) :
    |haccComb w n γ γ'| ≤ (1 + 2 * ∑ i ∈ Finset.Ico 1 n, |w i|) * M := by
  unfold haccComb
  calc |γ 0 + ∑ i ∈ Finset.Ico 1 n, w i * (γ i + γ' i)|
      ≤ |γ 0| + ∑ i ∈ Finset.Ico 1 n, |w i * (γ i + γ' i)| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ M + ∑ i ∈ Finset.Ico 1 n, |w i| * (2 * M) := by
        refine add_le_add (hM 0) (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        linarith [abs_add_le (γ i) (γ' i), hM i, hM' i]
    _ = (1 + 2 * ∑ i ∈ Finset.Ico 1 n, |w i|) * M := by
        rw [← Finset.sum_mul]; ring

/-- `(γ₀ + Σ w_i(γ_i + γ'_i))² ≤ 2γ₀² + 4 (Σ|w_i|) Σ |w_i| (γ_i² + γ'_i²)` (Cauchy–Schwarz). -/
theorem hacc_comb_sq_le (w : ℕ → ℝ) (n : ℕ) (γ γ' : ℕ → ℝ) :
    haccComb w n γ γ' ^ 2 ≤ 2 * γ 0 ^ 2 + 4 * (∑ i ∈ Finset.Ico 1 n, |w i|) *
      ∑ i ∈ Finset.Ico 1 n, |w i| * (γ i ^ 2 + γ' i ^ 2) := by
  unfold haccComb
  set S := ∑ i ∈ Finset.Ico 1 n, w i * (γ i + γ' i)
  have hS : S ^ 2 ≤ (∑ i ∈ Finset.Ico 1 n, |w i|) *
      ∑ i ∈ Finset.Ico 1 n, |w i| * (γ i + γ' i) ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => abs_nonneg _)
      (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun i _ => by
        rw [mul_pow, ← mul_assoc, ← sq, sq_abs]
  have h2 : ∑ i ∈ Finset.Ico 1 n, |w i| * (γ i + γ' i) ^ 2 ≤
      2 * ∑ i ∈ Finset.Ico 1 n, |w i| * (γ i ^ 2 + γ' i ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := abs_nonneg (w i)
    nlinarith [sq_nonneg (γ i - γ' i)]
  have hW : 0 ≤ ∑ i ∈ Finset.Ico 1 n, |w i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have := mul_le_mul_of_nonneg_left h2 hW
  nlinarith [sq_nonneg (γ 0 - S)]

/-! ### Helpers for convergence in probability -/

/-- A deterministic sequence `b_n → 0` converges to `0` in probability. -/
theorem hacc_tendsto_det {P : Measure Ω} [IsProbabilityMeasure P] {b : ℕ → ℝ}
    (h : Tendsto b atTop (𝓝 0)) : TendstoInMeasure P (fun n (_ : Ω) => b n) atTop 0 :=
  tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => h)

/-- Eventual domination `|u_n| ≤ v_n` by `v_n →p 0` gives `u_n →p 0`. -/
theorem hacc_tendsto_of_abs_le {P : Measure Ω} {u v : ℕ → Ω → ℝ}
    (hv : TendstoInMeasure P v atTop 0) (hle : ∀ᶠ n in atTop, ∀ ω, |u n ω| ≤ v n ω) :
    TendstoInMeasure P u atTop 0 := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hv ε hε)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hle] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, edist_dist, Real.dist_eq, sub_zero] at hω ⊢
  exact hω.trans (ENNReal.ofReal_le_ofReal ((hn ω).trans (le_abs_self _)))

/-- `u_n →p 0` gives `r u_n →p 0`. -/
theorem hacc_const_mul {P : Measure Ω} [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ} (r : ℝ)
    (h : TendstoInMeasure P u atTop 0) : TendstoInMeasure P (fun n ω => r * u n ω) atTop 0 := by
  have hr : IsOpOne P (fun (_ : ℕ) (_ : Ω) => r) :=
    sa_isOpOne_of_tendsto (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds))
  have := stochorder_isop_mul_isOpOne h hr
  simpa only [mul_comm] using this

/-! ### The bias -/

/-- The bias of a kernel estimator: with `|k| ≤ B`, `k(x) → 1` at `0` and `q(n) → ∞`,
`γ₀ + Σ_{i=1}^{n−1} k(i/q(n)) ((n − i)/n)(γ_i + γ'_i) → γ₀ + Σ_{j≥1} (γ_j + γ'_j)` for absolutely
summable `γ, γ'` (the kernel analogue of Miao's `gm_longRunVar_limit`). -/
theorem hacc_bias_tendsto {k : ℝ → ℝ} {B : ℝ} (hkB : ∀ x, |k x| ≤ B)
    (hk1 : Tendsto k (𝓝 0) (𝓝 1)) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) {γ γ' : ℕ → ℝ}
    (hγ : Summable fun j => |γ j|) (hγ' : Summable fun j => |γ' j|) :
    Tendsto (fun n : ℕ => haccComb (fun i => k (i / q n)) n
        (fun i => ((n - i : ℕ) : ℝ) / n * γ i) (fun i => ((n - i : ℕ) : ℝ) / n * γ' i)) atTop
      (𝓝 (γ 0 + ∑' j, (γ (j + 1) + γ' (j + 1)))) := by
  unfold haccComb
  refine Tendsto.add ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [Nat.sub_zero, div_self this, one_mul]
  set F : ℕ → ℕ → ℝ := fun n j => if j + 1 < n then k ((j + 1 : ℕ) / q n) *
    ((((n - (j + 1) : ℕ) : ℝ) / n * γ (j + 1)) + (((n - (j + 1) : ℕ) : ℝ) / n * γ' (j + 1)))
    else 0 with hF
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.Ico 1 n, k (i / q n) *
      ((((n - i : ℕ) : ℝ) / n * γ i) + (((n - i : ℕ) : ℝ) / n * γ' i)) = ∑' j, F n j := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n - 1)) fun j hj => ?_, Finset.sum_Ico_eq_sum_range]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      simp only [hF, show j + 1 < n by omega, ↓reduceIte, add_comm 1 j]
    · have := Finset.mem_range.not.1 hj
      simp only [hF, show ¬ j + 1 < n by omega, ↓reduceIte]
  simp_rw [hsum]
  have hbound : Summable fun j => B * (|γ (j + 1)| + |γ' (j + 1)|) :=
    (((summable_nat_add_iff 1).2 hγ).add ((summable_nat_add_iff 1).2 hγ')).mul_left B
  have hB : 0 ≤ B := (abs_nonneg _).trans (hkB 0)
  refine tendsto_tsum_of_dominated_convergence hbound (fun j => ?_) ?_
  · have hkj : Tendsto (fun n : ℕ => k ((j + 1 : ℕ) / q n)) atTop (𝓝 1) :=
      hk1.comp (tendsto_const_nhds.div_atTop hq)
    have hr : Tendsto (fun n : ℕ => 1 - ((j + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat ((j + 1 : ℕ) : ℝ))
      rwa [sub_zero] at this
    have hw := hkj.mul ((hr.mul (tendsto_const_nhds (x := γ (j + 1)))).add
      (hr.mul (tendsto_const_nhds (x := γ' (j + 1)))))
    rw [one_mul, one_mul, one_mul] at hw
    refine hw.congr' ?_
    filter_upwards [eventually_gt_atTop (j + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [hF, hn, ↓reduceIte]
    rw [Nat.cast_sub hn.le]
    field_simp
  · refine Eventually.of_forall fun n j => ?_
    simp only [hF]
    split_ifs with hj
    · have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hw0 : 0 ≤ (((n - (j + 1) : ℕ) : ℝ)) / n := by positivity
      have hw1 : (((n - (j + 1) : ℕ) : ℝ)) / n ≤ 1 := by
        rw [div_le_one hn]; exact_mod_cast Nat.sub_le n (j + 1)
      rw [Real.norm_eq_abs, abs_mul, ← mul_add]
      refine mul_le_mul (hkB _) ?_ (abs_nonneg _) hB
      rw [abs_mul, abs_of_nonneg hw0]
      calc (((n - (j + 1) : ℕ) : ℝ)) / n * |γ (j + 1) + γ' (j + 1)|
          ≤ 1 * |γ (j + 1) + γ' (j + 1)| := mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
        _ ≤ |γ (j + 1)| + |γ' (j + 1)| := by rw [one_mul]; exact abs_add_le _ _
    · rw [norm_zero]
      exact mul_nonneg hB (by positivity)

/-! ### Mean and variance of the infeasible autocovariances -/

/-- The lag-`i` product process `u_s = g_a(X_{s+i}) g_b(X_s)`. -/
def haccU {K : ℕ} (X : ℕ → Ω → E) (g : E → Fin K → ℝ) (i : ℕ) (a b : Fin K) : ℕ → Ω → ℝ :=
  fun s ω => g (X (s + i) ω) a * g (X s ω) b

omit [MeasurableSpace Ω] [MeasurableSpace E] in
/-- `Γ̂_i(a, b) = n⁻¹ Σ_{s<n−i} u_s` for the true series. -/
theorem hacc_tilde_eq {K : ℕ} (X : ℕ → Ω → E) (g : E → Fin K → ℝ) (n i : ℕ) (a b : Fin K)
    (ω : Ω) : gm_sampleAutocov (fun t => g (X t ω)) n i a b =
      (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - i), haccU X g i a b s ω := by
  rw [sa_apply, Finset.sum_Ico_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [haccU, add_comm i s, Nat.add_sub_cancel]

/-- The lag-product process of a stationary process is covariance stationary when
`E u_0² < ∞`. -/
theorem hacc_u_covstat {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) {K : ℕ} {g : E → Fin K → ℝ}
    (hg : Measurable g) (i : ℕ) (a b : Fin K)
    (hu2 : MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P) :
    IsCovStationary P (haccU X g i a b) := by
  have hga : ∀ a, Measurable fun x : E => g x a := fun a => measurable_pi_iff.1 hg a
  have hφ : Measurable fun x : ℕ → E => g (x i) a * g (x 0) b :=
    ((hga a).comp (measurable_pi_apply i)).mul ((hga b).comp (measurable_pi_apply 0))
  have e : haccU X g i a b = fun s ω =>
      (fun x : ℕ → E => g (x i) a * g (x 0) b) (tshift s (procPath X ω)) := by
    funext s ω
    simp [haccU, tshift_apply, procPath_apply]
  have hm : ∀ s, Measurable (haccU X g i a b s) := fun s =>
    ((hga a).comp (hX _)).mul ((hga b).comp (hX s))
  have e0 : haccU X g i a b 0 = fun ω => g (X i ω) a * g (X 0 ω) b := by
    funext ω
    simp [haccU]
  refine covstat_of_stationary hm ?_ (by rw [e0]; exact hu2)
  rw [e]
  exact stat_comp_future hX hst hφ

/-- `E Γ̂_i(a, b) = ((n − i)/n) Γ_i(a, b)` for the true series. -/
theorem hacc_tilde_integral {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) {K : ℕ} {g : E → Fin K → ℝ}
    (hg : Measurable g) (n i : ℕ) (a b : Fin K)
    (hu2 : MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P) :
    ∫ ω, gm_sampleAutocov (fun t => g (X t ω)) n i a b ∂P =
      ((n - i : ℕ) : ℝ) / n * gm_autocov P X g i a b := by
  have hc := hacc_u_covstat hX hst hg i a b hu2
  simp_rw [hacc_tilde_eq X g n i a b]
  rw [integral_const_mul, integral_finsetSum _ fun s _ => (hc.1 s).integrable one_le_two]
  simp_rw [hc.2.1]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e : ∫ ω, haccU X g i a b 0 ω ∂P = gm_autocov P X g i a b := by
    simp [haccU, gm_autocov]
  rw [e, div_eq_inv_mul]
  ring

/-- For a covariance-stationary process with `|γ_d| ≤ c_d`, `c` summable:
`Var(Σ_{s<m} Y_s) ≤ 2m Σ_d c_d`. -/
theorem hacc_var_sum_le {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (h : IsCovStationary P Y) {c : ℕ → ℝ} (hc : Summable c) (hγ : ∀ d, |autocov P Y d| ≤ c d)
    (m : ℕ) : Var[fun ω => ∑ s ∈ Finset.range m, Y s ω; P] ≤ m * (2 * ∑' d, c d) := by
  have hc0 : ∀ d, 0 ≤ c d := fun d => (abs_nonneg _).trans (hγ d)
  have hcov : ∀ t s : ℕ, cov[Y t, Y s; P] = autocov P Y (Int.natAbs ((t : ℤ) - s)) := by
    intro t s
    have h1 := congrFun (congrFun (covstat_toeplitz h 0 (max t s + 1)) ⟨t, by omega⟩)
      ⟨s, by omega⟩
    simpa using h1
  rw [variance_fun_sum' fun t _ => h.1 t]
  simp only [hcov]
  rw [varmean_double_sum (autocov P Y) m]
  have h1 : (m : ℝ) * autocov P Y 0 ≤ m * c 0 :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hγ 0)) (Nat.cast_nonneg m)
  have h2 : ∑ l ∈ Finset.range m, ((m : ℝ) - (l + 1)) * autocov P Y (l + 1) ≤
      ∑ l ∈ Finset.range m, (m : ℝ) * c (l + 1) := by
    refine Finset.sum_le_sum fun l hl => ?_
    have hl' : (l : ℝ) + 1 ≤ m := by
      have := Finset.mem_range.1 hl
      exact_mod_cast this
    have hnn : 0 ≤ (m : ℝ) - (l + 1) := by linarith
    calc ((m : ℝ) - (l + 1)) * autocov P Y (l + 1) ≤ ((m : ℝ) - (l + 1)) * c (l + 1) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hγ _)) hnn
      _ ≤ (m : ℝ) * c (l + 1) := mul_le_mul_of_nonneg_right (by linarith) (hc0 _)
  have h3 : c 0 + ∑ l ∈ Finset.range m, c (l + 1) ≤ ∑' d, c d := by
    rw [add_comm, ← Finset.sum_range_succ' c m]
    exact hc.sum_le_tsum _ fun d _ => hc0 d
  rw [← Finset.mul_sum] at h2
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h4 : 0 ≤ ∑ l ∈ Finset.range m, c (l + 1) := Finset.sum_nonneg fun _ _ => hc0 _
  nlinarith [hc0 0]

/-- The sampling error of the infeasible autocovariances: under the dependence condition,
`E(Γ̂_i(a, b) − E Γ̂_i(a, b))² ≤ 2 Σ_d c_d / n`, uniformly in the lag `i`. -/
theorem hacc_tilde_var {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) {K : ℕ} {g : E → Fin K → ℝ}
    (hg : Measurable g) (n i : ℕ) (a b : Fin K)
    (hu2 : MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P) {c : ℕ → ℝ} (hc : Summable c)
    (hcum : ∀ d, |autocov P (haccU X g i a b) d| ≤ c d) :
    ∫ ω, (gm_sampleAutocov (fun t => g (X t ω)) n i a b -
      ((n - i : ℕ) : ℝ) / n * gm_autocov P X g i a b) ^ 2 ∂P ≤ 2 * (∑' d, c d) / n := by
  have hcs := hacc_u_covstat hX hst hg i a b hu2
  have hc0 : ∀ d, 0 ≤ c d := fun d => (abs_nonneg _).trans (hcum d)
  have hC : 0 ≤ ∑' d, c d := tsum_nonneg hc0
  have hmeas : AEMeasurable (fun ω => gm_sampleAutocov (fun t => g (X t ω)) n i a b) P :=
    (sa_measurable_sampleAutocov hX hg n i a b).aemeasurable
  rw [← hacc_tilde_integral hX hst hg n i a b hu2, ← variance_eq_integral hmeas]
  simp_rw [hacc_tilde_eq X g n i a b]
  rw [variance_const_mul]
  have hv := hacc_var_sum_le hcs hc hcum (n - i)
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  have hn : (0 : ℝ) < n := by exact_mod_cast hpos
  have hmn : ((n - i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n i
  calc ((n : ℝ)⁻¹) ^ 2 * Var[fun ω => ∑ s ∈ Finset.range (n - i), haccU X g i a b s ω; P]
      ≤ ((n : ℝ)⁻¹) ^ 2 * (((n - i : ℕ) : ℝ) * (2 * ∑' d, c d)) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (2 * ∑' d, c d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmn (by positivity)) (by positivity)
    _ = 2 * (∑' d, c d) / n := by field_simp

/-- The infeasible autocovariance entries are square integrable. -/
theorem hacc_tilde_memLp {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) {K : ℕ} {g : E → Fin K → ℝ}
    (hg : Measurable g) (n i : ℕ) (a b : Fin K)
    (hu2 : MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P) :
    MemLp (fun ω => gm_sampleAutocov (fun t => g (X t ω)) n i a b) 2 P := by
  have hcs := hacc_u_covstat hX hst hg i a b hu2
  simp_rw [hacc_tilde_eq X g n i a b]
  exact (memLp_finsetSum _ fun s _ => hcs.1 s).const_mul _

/-! ### The consistency theorem -/

/-- The long-run variance `S = Γ₀ + Σ_{j≥1} (Γ_j + Γ_j')` (Hayashi (6.6.1)–(6.6.2), with
`Γ_{−j} = Γ_j'`; Hansen's `Ω = Σ_ℓ Γ(ℓ)`), entrywise. -/
noncomputable def hacLRV {K : ℕ} (P : Measure Ω) (X : ℕ → Ω → E) (g : E → Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun a b => gm_autocov P X g 0 a b +
    ∑' j, (gm_autocov P X g (j + 1) a b + gm_autocov P X g (j + 1) b a)

/-- **Consistency of kernel (HAC) estimators with a growing bandwidth** (Hayashi §6.6,
pp. 408–410, cited there from Andrews (1991) and Den Haan–Levin (1996b); Hansen Theorem 14.34
for the Bartlett kernel). Under ergodic stationarity, the moment conditions, the dependence
condition (the autocovariances of all lag-product processes `g_a(X_{s+i}) g_b(X_s)` bounded by
one summable sequence), absolutely summable `Γ_j`, a kernel with `|k| ≤ B`, `k → 1` at `0` and
`Σ_{i<N} |k(i/Q)| ≤ BQ`, and a bandwidth with `q(n) → ∞`, `q(n)²/n → 0`,
`q(n) Σ_c |θ̂_{n,c}| →p 0`, the kernel estimator of the estimated series is consistent:
`Ŝ = Σ_{|j|<n} k(j/q(n)) Γ̂_j →p S`. -/
theorem hac_consistent {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P)
    (hu2 : ∀ i a b, MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P)
    {c : ℕ → ℝ} (hc : Summable c) (hcum : ∀ i a b d, |autocov P (haccU X g i a b) d| ≤ c d)
    (hsum : ∀ a b, Summable fun j => |gm_autocov P X g j a b|)
    {k : ℝ → ℝ} {B : ℝ} (hkB : ∀ x, |k x| ≤ B) (hk1 : Tendsto k (𝓝 0) (𝓝 1))
    (hkS : ∀ Q : ℝ, 1 ≤ Q → ∀ N, ∑ i ∈ Finset.range N, |k (i / Q)| ≤ B * Q)
    {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (hq2 : Tendsto (fun n => q n ^ 2 / n) atTop (𝓝 0))
    {θ : ℕ → Ω → Fin L → ℝ} (hqθ : TendstoInMeasure P (fun n ω => q n * saL1 (θ n ω)) atTop 0) :
    PlimMat P (fun n ω => hacEst k (q n) (saResid g A X θ n · ω) n) (hacLRV P X g) := by
  intro a b
  have hB : 0 ≤ B := (abs_nonneg _).trans (hkB 0)
  have hq1 : ∀ᶠ n in atTop, 1 ≤ q n := hq.eventually_ge_atTop 1
  -- kernel weight sums
  set w : ℕ → ℕ → ℝ := fun n i => k (i / q n) with hw
  set Sw : ℕ → ℝ := fun n => ∑ i ∈ Finset.Ico 1 n, |w n i| with hSw
  have hSw0 : ∀ n, 0 ≤ Sw n := fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSwle : ∀ᶠ n in atTop, Sw n ≤ B * q n := by
    filter_upwards [hq1] with n hn
    exact (sa_sum_Ico_le (fun i => |k (i / q n)|) (fun _ => abs_nonneg _) n 1).trans (hkS _ hn n)
  -- the three pieces
  set Gh : ℕ → Ω → ℕ → Fin K → Fin K → ℝ := fun n ω i a b =>
    gm_sampleAutocov (saResid g A X θ n · ω) n i a b with hGh
  set Gt : ℕ → Ω → ℕ → Fin K → Fin K → ℝ := fun n ω i a b =>
    gm_sampleAutocov (fun t => g (X t ω)) n i a b with hGt
  set m : ℕ → ℕ → Fin K → Fin K → ℝ := fun n i a b =>
    ((n - i : ℕ) : ℝ) / n * gm_autocov P X g i a b with hm
  set D : ℕ → Ω → ℝ := fun n ω => haccComb (w n) n (fun i => Gh n ω i a b - Gt n ω i a b)
    (fun i => Gh n ω i b a - Gt n ω i b a) with hD
  set V : ℕ → Ω → ℝ := fun n ω => haccComb (w n) n (fun i => Gt n ω i a b - m n i a b)
    (fun i => Gt n ω i b a - m n i b a) with hV
  set bias : ℕ → ℝ := fun n => haccComb (w n) n (fun i => m n i a b) (fun i => m n i b a)
    with hbias
  have hdecomp : ∀ n ω, hacEst k (q n) (saResid g A X θ n · ω) n a b =
      D n ω + V n ω + bias n := by
    intro n ω
    rw [hacEst, hacc_hac_apply]
    have e1 : (fun i => gm_sampleAutocov (saResid g A X θ n · ω) n i a b) = fun i =>
        (Gh n ω i a b - Gt n ω i a b) + (Gt n ω i a b - m n i a b) + m n i a b := by
      funext i; simp only [hGh]; ring
    have e2 : (fun i => gm_sampleAutocov (saResid g A X θ n · ω) n i b a) = fun i =>
        (Gh n ω i b a - Gt n ω i b a) + (Gt n ω i b a - m n i b a) + m n i b a := by
      funext i; simp only [hGh]; ring
    rw [e1, e2, hacc_comb_add3]
  -- (1) the estimation error `D`
  have hT : TendstoInMeasure P (fun n ω => saL1 (θ n ω)) atTop 0 := by
    refine hacc_tendsto_of_abs_le hqθ ?_
    filter_upwards [hq1] with n hn ω
    rw [abs_of_nonneg (sa_saL1_nonneg _)]
    exact le_mul_of_one_le_left (sa_saL1_nonneg _) hn
  have hθc : ∀ c', TendstoInMeasure P (fun n ω => θ n ω c') atTop 0 := fun c' =>
    hacc_tendsto_of_abs_le hT (Eventually.of_forall fun n ω => sa_abs_le_saL1 _ c')
  obtain ⟨hU, hR, hle⟩ := sa_resid_op hX hst herg hg hA hgL hAL hθc
  set U : ℕ → Ω → ℝ := fun n ω => saL1 (θ n ω) + saL1 (θ n ω) ^ 2 with hUdef
  set R : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ *
    ∑ t ∈ Finset.range n, (saMatL1 (A (X t ω)) ^ 2 + saL1 (g (X t ω)) ^ 2) with hRdef
  have hU0 : ∀ n ω, 0 ≤ U n ω := fun n ω => add_nonneg (sa_saL1_nonneg _) (sq_nonneg _)
  have hR0 : ∀ n ω, 0 ≤ R n ω := fun n ω => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun t _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hDle : ∀ n ω, |D n ω| ≤ ((1 + 2 * Sw n) * U n ω) * R n ω := fun n ω => by
    have := hacc_comb_abs_le (w n) n (fun i => Gh n ω i a b - Gt n ω i a b)
      (fun i => Gh n ω i b a - Gt n ω i b a) (M := U n ω * R n ω)
      (fun i => hle n ω i a b) (fun i => hle n ω i b a)
    rw [mul_assoc]
    exact this
  have hqU : TendstoInMeasure P (fun n ω => q n * U n ω) atTop 0 := by
    have h2 := stochorder_isop_add hqθ (stochorder_isop_mul hqθ hT)
    refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [hUdef]
    ring
  have hv : TendstoInMeasure P (fun n ω => U n ω + 2 * B * (q n * U n ω)) atTop 0 :=
    stochorder_isop_add hU (hacc_const_mul (2 * B) hqU)
  have hu : TendstoInMeasure P (fun n ω => (1 + 2 * Sw n) * U n ω) atTop 0 := by
    refine hacc_tendsto_of_abs_le hv ?_
    filter_upwards [hSwle] with n hn ω
    rw [abs_of_nonneg (mul_nonneg (by linarith [hSw0 n]) (hU0 n ω))]
    nlinarith [hU0 n ω, hSw0 n]
  have hDp : TendstoInMeasure P D atTop 0 := by
    refine stochorder_isop_of_norm_le_mul hu hR fun n ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hR0 n ω),
      abs_of_nonneg (mul_nonneg (by linarith [hSw0 n]) (hU0 n ω))]
    exact hDle n ω
  -- (2) the sampling error `V`
  set C := 2 * ∑' d, c d with hCdef
  have hc0 : ∀ d, 0 ≤ c d := fun d => (abs_nonneg _).trans (hcum 0 a a d)
  have hC : 0 ≤ C := mul_nonneg zero_le_two (tsum_nonneg hc0)
  have hVi : ∀ n i a' b', ∫ ω, (Gt n ω i a' b' - m n i a' b') ^ 2 ∂P ≤ C / n :=
    fun n i a' b' => by
      have := hacc_tilde_var hX hst hg n i a' b' (hu2 i a' b') hc (hcum i a' b')
      simpa only [hCdef, hGt, hm] using this
  have hVmem : ∀ n i a' b', MemLp (fun ω => Gt n ω i a' b' - m n i a' b') 2 P :=
    fun n i a' b' => (hacc_tilde_memLp hX hst hg n i a' b' (hu2 i a' b')).sub (memLp_const _)
  have hVL : ∀ n, MemLp (V n) 2 P := by
    intro n
    simp only [hV, haccComb]
    exact (hVmem n 0 a b).add (memLp_finsetSum _ fun i _ =>
      ((hVmem n i a b).add (hVmem n i b a)).const_mul (w n i))
  have hVsq : ∀ n, ∫ ω, V n ω ^ 2 ∂P ≤ 2 * (C / n) + 4 * Sw n * (Sw n * (2 * (C / n))) := by
    intro n
    have hI : ∀ i a' b', Integrable (fun ω => (Gt n ω i a' b' - m n i a' b') ^ 2) P :=
      fun i a' b' => (hVmem n i a' b').integrable_sq
    have hRint : Integrable (fun ω => 2 * (Gt n ω 0 a b - m n 0 a b) ^ 2 + 4 * Sw n *
        ∑ i ∈ Finset.Ico 1 n, |w n i| * ((Gt n ω i a b - m n i a b) ^ 2 +
          (Gt n ω i b a - m n i b a) ^ 2)) P :=
      ((hI 0 a b).const_mul 2).add ((integrable_finsetSum _ fun i _ =>
        ((hI i a b).add (hI i b a)).const_mul _).const_mul _)
    calc ∫ ω, V n ω ^ 2 ∂P
        ≤ ∫ ω, (2 * (Gt n ω 0 a b - m n 0 a b) ^ 2 + 4 * Sw n *
          ∑ i ∈ Finset.Ico 1 n, |w n i| * ((Gt n ω i a b - m n i a b) ^ 2 +
            (Gt n ω i b a - m n i b a) ^ 2)) ∂P :=
          integral_mono (hVL n).integrable_sq hRint fun ω => hacc_comb_sq_le _ _ _ _
      _ = 2 * ∫ ω, (Gt n ω 0 a b - m n 0 a b) ^ 2 ∂P + 4 * Sw n *
          ∑ i ∈ Finset.Ico 1 n, |w n i| * (∫ ω, (Gt n ω i a b - m n i a b) ^ 2 ∂P +
            ∫ ω, (Gt n ω i b a - m n i b a) ^ 2 ∂P) := by
          have hI2 : ∀ i, Integrable (fun ω => (Gt n ω i a b - m n i a b) ^ 2 +
              (Gt n ω i b a - m n i b a) ^ 2) P := fun i => (hI i a b).add (hI i b a)
          have hI3 : ∀ i, Integrable (fun ω => |w n i| * ((Gt n ω i a b - m n i a b) ^ 2 +
              (Gt n ω i b a - m n i b a) ^ 2)) P := fun i => (hI2 i).const_mul _
          have hI5 : Integrable (fun ω => 4 * Sw n * ∑ i ∈ Finset.Ico 1 n, |w n i| *
              ((Gt n ω i a b - m n i a b) ^ 2 + (Gt n ω i b a - m n i b a) ^ 2)) P :=
            (integrable_finsetSum _ fun i _ => hI3 i).const_mul _
          have hI6 : Integrable (fun ω => 2 * (Gt n ω 0 a b - m n 0 a b) ^ 2) P :=
            (hI 0 a b).const_mul 2
          rw [integral_add hI6 hI5, integral_const_mul, integral_const_mul,
            integral_finsetSum _ fun i _ => hI3 i]
          congr 2
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul, integral_add (hI i a b) (hI i b a)]
      _ ≤ 2 * (C / n) + 4 * Sw n * ∑ i ∈ Finset.Ico 1 n, |w n i| * (C / n + C / n) := by
          gcongr with i hi
          · exact hVi n 0 a b
          · exact hVi n i a b
          · exact hVi n i b a
      _ = 2 * (C / n) + 4 * Sw n * (Sw n * (2 * (C / n))) := by
          rw [← Finset.sum_mul]
          ring
  have hVp : TendstoInMeasure P V atTop 0 := by
    have hlim : Tendsto (fun n : ℕ => 2 * (C / n) + 8 * B ^ 2 * C * (q n ^ 2 / n)) atTop
        (𝓝 0) := by
      have h1 := (tendsto_const_div_atTop_nhds_zero_nat C).const_mul 2
      have h2 := hq2.const_mul (8 * B ^ 2 * C)
      simpa using h1.add h2
    have hbd : ∀ᶠ n in atTop, ∫ ω, V n ω ^ 2 ∂P ≤ 2 * (C / n) + 8 * B ^ 2 * C * (q n ^ 2 / n) := by
      filter_upwards [hSwle, hq1] with n hn hq1n
      refine (hVsq n).trans ?_
      have hCn : 0 ≤ C / n := div_nonneg hC (Nat.cast_nonneg n)
      have hsq : Sw n * Sw n ≤ B ^ 2 * q n ^ 2 := by
        have := mul_le_mul hn hn (hSw0 n) (mul_nonneg hB (by linarith))
        nlinarith
      have e : 8 * B ^ 2 * C * (q n ^ 2 / n) = 8 * (B ^ 2 * q n ^ 2) * (C / n) := by ring
      rw [e]
      nlinarith
    have hlim' : Tendsto (fun n => ∫ ω, ‖V n ω - (0 : Ω → ℝ) ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
      simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) hbd
    refine lemma_2_2_a (fun n => ?_) hlim'
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs] using (hVL n).integrable_sq
  -- (3) the bias
  have hbias : Tendsto (fun n => bias n - hacLRV P X g a b) atTop (𝓝 0) := by
    have h := hacc_bias_tendsto hkB hk1 hq (hsum a b) (hsum b a)
    have h' := h.sub_const (hacLRV P X g a b)
    simp only [hacLRV, Matrix.of_apply, sub_self] at h'
    exact h'
  -- assembly
  have hall := stochorder_isop_add (stochorder_isop_add hDp hVp) (hacc_tendsto_det (P := P) hbias)
  have := cmt_plim_add (β := (0 : ℝ)) (γ := hacLRV P X g a b) hall
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds))
  rw [zero_add] at this
  refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [hdecomp n ω]
  ring

/-! ### The three kernels and Hansen's Theorem 14.34 -/

/-- `hac_consistent` for the truncated kernel (6.6.6) with `q(n) → ∞` (Hayashi p. 409: "we
could use the truncated kernel with a bandwidth `q(n)` that increases with the sample size";
Hansen p. 484: "`Ω̂_M` will be consistent for `Ω`" if `M` grows slowly enough, White and
Domowitz 1984). -/
theorem hac_consistent_trunc {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P)
    (hu2 : ∀ i a b, MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P)
    {c : ℕ → ℝ} (hc : Summable c) (hcum : ∀ i a b d, |autocov P (haccU X g i a b) d| ≤ c d)
    (hsum : ∀ a b, Summable fun j => |gm_autocov P X g j a b|)
    {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (hq2 : Tendsto (fun n => q n ^ 2 / n) atTop (𝓝 0))
    {θ : ℕ → Ω → Fin L → ℝ} (hqθ : TendstoInMeasure P (fun n ω => q n * saL1 (θ n ω)) atTop 0) :
    PlimMat P (fun n ω => hacEst hacTrunc (q n) (saResid g A X θ n · ω) n) (hacLRV P X g) :=
  hac_consistent hX hst herg hg hA hgL hAL hu2 hc hcum hsum hack_trunc_props.2.2.1
    hack_trunc_props.2.2.2.1 hack_trunc_props.2.2.2.2 hq hq2 hqθ

/-- `hac_consistent` for the Bartlett kernel (6.6.7): the Newey–West estimator is consistent
when `q(n) → ∞` with `q(n)²/n → 0` (Hayashi p. 409). -/
theorem hac_consistent_bartlett {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P)
    (hu2 : ∀ i a b, MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P)
    {c : ℕ → ℝ} (hc : Summable c) (hcum : ∀ i a b d, |autocov P (haccU X g i a b) d| ≤ c d)
    (hsum : ∀ a b, Summable fun j => |gm_autocov P X g j a b|)
    {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (hq2 : Tendsto (fun n => q n ^ 2 / n) atTop (𝓝 0))
    {θ : ℕ → Ω → Fin L → ℝ} (hqθ : TendstoInMeasure P (fun n ω => q n * saL1 (θ n ω)) atTop 0) :
    PlimMat P (fun n ω => hacEst hacBartlett (q n) (saResid g A X θ n · ω) n) (hacLRV P X g) :=
  hac_consistent hX hst herg hg hA hgL hAL hu2 hc hcum hsum hack_bartlett_props.2.2.1
    hack_bartlett_props.2.2.2.1 hack_bartlett_props.2.2.2.2 hq hq2 hqθ

/-- `hac_consistent` for the quadratic spectral kernel (6.6.9), which uses all `n − 1`
autocovariances (Hayashi p. 410). -/
theorem hac_consistent_qs {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P)
    (hu2 : ∀ i a b, MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P)
    {c : ℕ → ℝ} (hc : Summable c) (hcum : ∀ i a b d, |autocov P (haccU X g i a b) d| ≤ c d)
    (hsum : ∀ a b, Summable fun j => |gm_autocov P X g j a b|)
    {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (hq2 : Tendsto (fun n => q n ^ 2 / n) atTop (𝓝 0))
    {θ : ℕ → Ω → Fin L → ℝ} (hqθ : TendstoInMeasure P (fun n ω => q n * saL1 (θ n ω)) atTop 0) :
    PlimMat P (fun n ω => hacEst hacQS (q n) (saResid g A X θ n · ω) n) (hacLRV P X g) :=
  hac_consistent hX hst herg hg hA hgL hAL hu2 hc hcum hsum hack_qs_props.2.2.1
    hack_qs_props.2.2.2.1 hack_qs_props.2.2.2.2 hq hq2 hqθ

/-- Hansen, **Theorem 14.34** (p. 484), with the dependence condition of `hac_consistent` in
place of the α-mixing conditions: the Newey–West estimator (14.50) with lag truncation `M(n)`,
`M → ∞` and `M³/n = O(1)`, computed from residuals of a `√n`-consistent estimator
(`√n Σ_c |α̂_c − α_c| = O_p(1)`, which Theorem 14.32 provides), is consistent for the long-run
variance `Ω`. (The rate `M³/n = O(1)` is more than the proof needs: `M²/n → 0` suffices.) -/
theorem theorem_14_34 {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X)
    {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g) {A : E → Matrix (Fin K) (Fin L) ℝ}
    (hA : Measurable A) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P)
    (hu2 : ∀ i a b, MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P)
    {c : ℕ → ℝ} (hc : Summable c) (hcum : ∀ i a b d, |autocov P (haccU X g i a b) d| ≤ c d)
    (hsum : ∀ a b, Summable fun j => |gm_autocov P X g j a b|)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {C : ℝ}
    (hM3 : ∀ᶠ n in atTop, (M n : ℝ) ^ 3 ≤ C * n)
    {θ : ℕ → Ω → Fin L → ℝ} (hθ : IsOpOne P (fun n ω => √(n : ℝ) * saL1 (θ n ω))) :
    PlimMat P (fun n ω => hacEst hacBartlett ((M n + 1 : ℕ) : ℝ) (saResid g A X θ n · ω) n)
      (hacLRV P X g) := by
  set q : ℕ → ℝ := fun n => ((M n + 1 : ℕ) : ℝ) with hqdef
  have hMr : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have hq : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [hqdef]; push_cast; linarith) hMr
  have hq2 : Tendsto (fun n => q n ^ 2 / n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => 4 * C / (M n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hMr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [hM3, hM.eventually_ge_atTop 1, eventually_ge_atTop 1] with n h3 h1 hn1
    have hM1 : (1 : ℝ) ≤ M n := by exact_mod_cast h1
    have hn : (0 : ℝ) < n := by exact_mod_cast hn1
    have hMp : (0 : ℝ) < M n := by linarith
    have hq' : q n ≤ 2 * M n := by simp only [hqdef]; push_cast; linarith
    have hq0 : 0 ≤ q n := by simp only [hqdef]; positivity
    rw [div_le_div_iff₀ hn hMp]
    calc q n ^ 2 * M n ≤ (2 * M n) ^ 2 * M n := by gcongr
      _ = 4 * (M n : ℝ) ^ 3 := by ring
      _ ≤ 4 * C * n := by linarith
  have hratio : Tendsto (fun n => q n / √(n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hq2
    rw [Real.sqrt_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by simp only [hqdef]; positivity)]
  have hprod := stochorder_isop_mul_isOpOne (hacc_tendsto_det (P := P) hratio) hθ
  have hqθ : TendstoInMeasure P (fun n ω => q n * saL1 (θ n ω)) atTop 0 := by
    refine hacc_tendsto_of_abs_le hprod ?_
    filter_upwards [eventually_ge_atTop 1] with n hn ω
    have hs : √(n : ℝ) ≠ 0 := by
      rw [Real.sqrt_ne_zero']; exact_mod_cast hn
    rw [abs_of_nonneg (mul_nonneg (by simp only [hqdef]; positivity) (sa_saL1_nonneg _))]
    exact le_of_eq (by field_simp)
  exact hac_consistent_bartlett hX hst herg hg hA hgL hAL hu2 hc hcum hsum hq hq2 hqθ

/-- The bandwidth conditions are satisfiable: `q(n) = n^{1/4}` has `q(n) → ∞` and
`q(n)²/n = n^{−1/2} → 0`. -/
theorem hacc_rate_instance :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / n) atTop (𝓝 0) := by
  refine ⟨(tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop, ?_⟩
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_sub_one hn0.ne']
  norm_num

end Econometrics.ErgodicStationary
