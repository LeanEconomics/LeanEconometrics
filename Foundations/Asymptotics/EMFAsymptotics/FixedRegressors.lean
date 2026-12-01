/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.LindebergVector
import LimitTheorems.MartingaleArrayCLT

/-!
# Weighted sums of i.i.d. errors: asymptotics with fixed regressors (Hayashi Appendix 2.A,
p. 165, and §2.12, pp. 160–162)

With nonrandom regressors, `√n ḡ = n^{−1/2} Σᵢ xᵢεᵢ` is a sum of independent but not identically
distributed vectors (`Var(gᵢ) = σ²xᵢxᵢ'` varies with `i`), so the Lindeberg–Lévy CLT does not
apply; Hayashi invokes the Lindeberg–Feller CLT under "an assumption called the Lindeberg
condition". The general tool is a CLT for weighted sums of i.i.d. errors:

* `fixreg_weighted_clt`: for a random sample `εᵢ` with `E ε = 0`, `E ε² = σ²` and nonrandom
  weights `cₙᵢ ∈ ℝ^k` (`i < n`) with `Σᵢ cₙᵢcₙᵢ' → Q` and `max_{i<n} ‖cₙᵢ‖ → 0`,
  `Σᵢ cₙᵢεᵢ →d N(0, σ²Q)`. The Lindeberg condition is *proved*: it reduces to
  `E[ε² 1{|ε| ≥ K}] → 0` (dominated convergence, `fixreg_tail_tendsto`).
* `fixreg_sqrt_n_gbar` (Hayashi, Proposition 2.A.1, its CLT step): under Assumptions 2.A.1
  (`S_xx → Σ_xx`) and 2.A.2 (`εᵢ` i.i.d., mean `0`, variance `σ²`),
  `√n ḡ →d N(0, σ²Σ_xx)`. The Lindeberg condition Hayashi adds is implied by the two
  assumptions: `S_xx` converging forces `max_{i<n} ‖xᵢ‖²/n → 0` (`fixreg_max_norm_le`, from
  LimitTheorems' `eventually_le_mul_of_tendsto_average`).
* The time regression (§2.12): `eq_2_12_9` (`Qₙ` in closed form), `eq_2_12_10` (`Qₙ → Q`),
  `eq_2_12_11` (`vₙ →d N(0, σ²Q)`, assuming only `E ε² < ∞`; Hayashi also assumes `E ε⁴ < ∞`).
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable {κ : Type*} [Fintype κ]

/-- `t'(cc')t = ⟪c, t⟫²`. -/
theorem fixreg_quad_vecMulVec (c t : EuclideanSpace ℝ κ) :
    t.ofLp ⬝ᵥ (vecMulVec c.ofLp c.ofLp).mulVec t.ofLp = inner ℝ c t ^ 2 := by
  rw [vecMulVec_mulVec, lindv_inner_eq_sum]
  simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, dotProduct, Pi.smul_apply]
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (t j) (c j)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The diagonal of `cc'` sums to `‖c‖²`. -/
theorem fixreg_sum_diag_vecMulVec (c : EuclideanSpace ℝ κ) :
    ∑ j, vecMulVec c.ofLp c.ofLp j j = ‖c‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vecMulVec, Real.norm_eq_abs, sq]

/-- The tail of a square-integrable variable: `E[ε² 1{|ε| ≥ K}] → 0` as `K → ∞`. -/
theorem fixreg_tail_tendsto {P : Measure Ω} {e : Ω → ℝ} (he : Measurable e) (hL2 : MemLp e 2 P) :
    Tendsto (fun K : ℝ => ∫ ω, {x : ℝ | K ≤ |x|}.indicator (fun x => x ^ 2) (e ω) ∂P) atTop
      (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := atTop)
    (F := fun K ω => {x : ℝ | K ≤ |x|}.indicator (fun x => x ^ 2) (e ω)) (f := fun _ => 0)
    (fun ω => e ω ^ 2)
    (Eventually.of_forall fun K => (((measurable_id.pow_const 2).indicator
      (measurableSet_le measurable_const continuous_abs.measurable)).comp he).aestronglyMeasurable)
    (Eventually.of_forall fun K => ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun x _ => sq_nonneg x) _)]
      exact Set.indicator_le_self' (fun x _ => sq_nonneg x) _)
    hL2.integrable_sq
    (ae_of_all _ fun ω => tendsto_const_nhds.congr' ((eventually_gt_atTop |e ω|).mono
      fun K hK => (Set.indicator_of_notMem (show e ω ∉ {x : ℝ | K ≤ |x|} from
        not_le.2 hK) _).symm))
  simpa using h

/-- The Lindeberg bound for a weighted error: if `‖c‖ ≤ η/K` then
`‖xc‖² 1{‖xc‖ ≥ η} ≤ ‖c‖² x² 1{|x| ≥ K}`. -/
theorem fixreg_indicator_smul_le (x : ℝ) (c : EuclideanSpace ℝ κ) {η K : ℝ} (hη : 0 < η)
    (hK : 0 < K) (hc : ‖c‖ ≤ η / K) :
    {z : EuclideanSpace ℝ κ | η ≤ ‖z‖}.indicator (fun z => ‖z‖ ^ 2) (x • c) ≤
      ‖c‖ ^ 2 * {y : ℝ | K ≤ |y|}.indicator (fun y => y ^ 2) x := by
  by_cases h : η ≤ ‖x • c‖
  · rw [Set.indicator_of_mem (show x • c ∈ {z : EuclideanSpace ℝ κ | η ≤ ‖z‖} from h)]
    rw [norm_smul, Real.norm_eq_abs] at h
    have hc0 : 0 < ‖c‖ := by
      by_contra h0
      have : ‖c‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      rw [this, mul_zero] at h
      linarith
    have hxK : K ≤ |x| := by
      have h1 : η ≤ |x| * (η / K) := h.trans (mul_le_mul_of_nonneg_left hc (abs_nonneg x))
      rw [mul_div_assoc', le_div_iff₀ hK] at h1
      nlinarith
    rw [Set.indicator_of_mem (show x ∈ {y : ℝ | K ≤ |y|} from hxK), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  · rw [Set.indicator_of_notMem (show x • c ∉ {z : EuclideanSpace ℝ κ | η ≤ ‖z‖} from h)]
    exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun y _ => sq_nonneg y) _)

/-- Hayashi, Appendix 2.A, p. 165 (the Lindeberg–Feller step) and §2.12 (2.12.11): **a CLT for
weighted sums of i.i.d. errors.** Let `εᵢ` be a random sample with `E ε = 0` and `E ε² = σ²`,
and `cₙᵢ ∈ ℝ^k` (`i < n`) nonrandom weights with `Σᵢ cₙᵢcₙᵢ' → Q` and `max_{i<n} ‖cₙᵢ‖ → 0`.
Then `Σᵢ cₙᵢεᵢ →d N(0, σ²Q)`. -/
theorem fixreg_weighted_clt [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → Ω → ℝ} (hε : RandomSample P ε) (hL2 : MemLp (ε 0) 2 P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) {c : (n : ℕ) → Fin n → EuclideanSpace ℝ κ} {Q : Matrix κ κ ℝ}
    (hQ : Tendsto (fun n => ∑ i, vecMulVec (c n i).ofLp (c n i).ofLp) atTop (𝓝 Q))
    (hmax : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, ‖c n i‖ ≤ δ) :
    TendstoInDistribution (fun n ω => ∑ i : Fin n, ε i ω • c n i) atTop id (fun _ => P)
      (multivariateGaussian 0 ((∫ ω, ε 0 ω ^ 2 ∂P) • Q)) := by
  set σ2 := ∫ ω, ε 0 ω ^ 2 ∂P with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun ω => sq_nonneg _
  have hεL2 : ∀ i, MemLp (ε i) 2 P := fun i => (hε.identDistrib i).symm.memLp_snd hL2
  have hsq : ∀ i, ∫ ω, ε i ω ^ 2 ∂P = σ2 := fun i =>
    ((hε.identDistrib i).comp (measurable_id.pow_const 2)).integral_eq
  have hQpsd : Q.PosSemidef := lindv_posSemidef_of_tendsto (fun n => by
    classical
    exact Matrix.posSemidef_sum _ fun i _ => by
      simpa using Matrix.posSemidef_vecMulVec_self_star (c n i).ofLp) hQ
  have hYm : ∀ (n : ℕ) (i : Fin n), Measurable fun ω => ε i ω • c n i := fun n i =>
    (hε.measurable i).smul_const _
  have hYL2 : ∀ (n : ℕ) (i : Fin n), MemLp (fun ω => ε i ω • c n i) 2 P := fun n i =>
    (hεL2 i).of_le_mul (hYm n i).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [norm_smul, mul_comm])
  refine lindeberg_clt_vector_quad (P := fun _ => P) (ι := fun n => Fin n)
    (Y := fun n (i : Fin n) ω => ε i ω • c n i) hYm
    (fun n => (hε.indep.precomp Fin.val_injective).comp _ fun i => measurable_id.smul_const _)
    hYL2 (fun n i => by rw [integral_smul_const, (hε.identDistrib i).integral_eq, h0,
      zero_smul]) (hQpsd.smul hσ0) (fun t => ?_) (fun η hη => ?_)
  · -- the variances
    have hc : Continuous fun A : Matrix κ κ ℝ => t.ofLp ⬝ᵥ A.mulVec t.ofLp :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    have hlim := ((hc.tendsto Q).comp hQ).const_mul σ2
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine hlim.congr fun n => ?_
    simp only [Function.comp_apply, Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fixreg_quad_vecMulVec]
    simp only [real_inner_smul_left, mul_pow, integral_mul_const, hsq]
  · -- the Lindeberg condition
    set τ := ∑ j, Q j j with hτ
    have hdiag : Tendsto (fun n => ∑ i : Fin n, ‖c n i‖ ^ 2) atTop (𝓝 τ) := by
      have hentry : ∀ j, Tendsto (fun n => (∑ i : Fin n, vecMulVec (c n i).ofLp
          (c n i).ofLp) j j) atTop (𝓝 (Q j j)) := fun j =>
        tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hQ j) j
      have := tendsto_finsetSum (Finset.univ : Finset κ) fun j _ => hentry j
      refine this.congr fun n => ?_
      simp only [Matrix.sum_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => fixreg_sum_diag_vecMulVec _
    have htail := fixreg_tail_tendsto (hε.measurable 0) hL2
    rw [Metric.tendsto_atTop]
    intro ζ hζ
    set B := τ + 1 with hB
    have hev1 : ∀ᶠ n in atTop, ∑ i : Fin n, ‖c n i‖ ^ 2 < B :=
      hdiag.eventually (gt_mem_nhds (by linarith))
    obtain ⟨K, hK, hK0⟩ := ((htail.eventually (gt_mem_nhds
      (show (0 : ℝ) < ζ / 2 / B by
        have : 0 < B := by
          have := ge_of_tendsto' hdiag fun n => Finset.sum_nonneg fun i _ => sq_nonneg ‖c n i‖
          linarith
        positivity))).and (eventually_gt_atTop 0)).exists
    have hev2 := hmax (η / K) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev1.and hev2)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hBn, hcn⟩ := hN n hn
    have hB0 : 0 < B := lt_of_le_of_lt (Finset.sum_nonneg fun i _ => sq_nonneg _) hBn
    have hS0 : 0 ≤ ∑ i : Fin n, ∫ ω, {z : EuclideanSpace ℝ κ | η ≤ ‖z‖}.indicator
        (fun z => ‖z‖ ^ 2) (ε i ω • c n i) ∂P :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun ω =>
        Set.indicator_nonneg (fun z _ => sq_nonneg _) _
    have hT0 : 0 ≤ ∫ ω, {x : ℝ | K ≤ |x|}.indicator (fun x => x ^ 2) (ε 0 ω) ∂P :=
      integral_nonneg fun ω => Set.indicator_nonneg (fun x _ => sq_nonneg x) _
    have hbound : ∑ i : Fin n, ∫ ω, {z : EuclideanSpace ℝ κ | η ≤ ‖z‖}.indicator
        (fun z => ‖z‖ ^ 2) (ε i ω • c n i) ∂P ≤ (∑ i : Fin n, ‖c n i‖ ^ 2) *
          ∫ ω, {x : ℝ | K ≤ |x|}.indicator (fun x => x ^ 2) (ε 0 ω) ∂P := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hφ : Measurable fun x : ℝ => {y : ℝ | K ≤ |y|}.indicator (fun y => y ^ 2) x :=
        (measurable_id.pow_const 2).indicator
          (measurableSet_le measurable_const continuous_abs.measurable)
      have hid : ∫ ω, {x : ℝ | K ≤ |x|}.indicator (fun x => x ^ 2) (ε i ω) ∂P =
          ∫ ω, {x : ℝ | K ≤ |x|}.indicator (fun x => x ^ 2) (ε 0 ω) ∂P :=
        ((hε.identDistrib i).comp hφ).integral_eq
      have hint : Integrable (fun ω => {x : ℝ | K ≤ |x|}.indicator (fun x => x ^ 2)
          (ε i ω)) P := by
        refine (hεL2 i).integrable_sq.mono' (hφ.comp (hε.measurable i)).aestronglyMeasurable
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun x _ => sq_nonneg x) _)]
        exact Set.indicator_le_self' (fun x _ => sq_nonneg x) _
      rw [← hid, ← integral_const_mul]
      exact integral_mono (lindv_integrable_indicator (hYm n i) (hYL2 n i) η)
        (hint.const_mul _) fun ω => fixreg_indicator_smul_le _ _ hη hK0 (hcn i)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hS0]
    calc _ ≤ _ := hbound
      _ ≤ B * (ζ / 2 / B) := mul_le_mul hBn.le hK.le hT0 hB0.le
      _ < ζ := by rw [mul_div_cancel₀ _ hB0.ne']; linarith

/-- Hayashi, Appendix 2.A, p. 165: if `S_xx = n⁻¹ Σ_{i<n} xᵢxᵢ'` converges, no single regressor
dominates: for every `δ > 0`, eventually `‖xᵢ‖² ≤ δ n` for all `i ≤ n` (LimitTheorems'
`eventually_le_mul_of_tendsto_average` applied to `‖xᵢ‖²`, whose average is `tr S_xx`). -/
theorem fixreg_max_norm_le {x : ℕ → EuclideanSpace ℝ κ} {Sxx : Matrix κ κ ℝ}
    (hS : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      vecMulVec (x i).ofLp (x i).ofLp) atTop (𝓝 Sxx)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ‖x i‖ ^ 2 ≤ δ * n := by
  have hentry : ∀ j, Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      vecMulVec (x i).ofLp (x i).ofLp) j j) atTop (𝓝 (Sxx j j)) := fun j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hS j) j
  have havg : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, ‖x k‖ ^ 2) / n) atTop
      (𝓝 (∑ j, Sxx j j)) := by
    refine (tendsto_finsetSum (Finset.univ : Finset κ) fun j _ => hentry j).congr fun n => ?_
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm, div_eq_inv_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => fixreg_sum_diag_vecMulVec _
  exact MeynTweedie.LimitTheorems.eventually_le_mul_of_tendsto_average
    (fun k => sq_nonneg ‖x k‖) havg hδ

/-- Hayashi, **Proposition 2.A.1** (p. 165), the central limit step: under Assumption 2.A.1
(nonrandom regressors with `S_xx = n⁻¹ Σ_{i<n} xᵢxᵢ' → Σ_xx`) and Assumption 2.A.2 (`εᵢ` i.i.d.
with `E εᵢ = 0`, `Var εᵢ = σ²`), `√n ḡ →d N(0, σ²Σ_xx)` with `gᵢ = xᵢεᵢ`. No separate
Lindeberg condition is needed: it follows from the two assumptions. -/
theorem fixreg_sqrt_n_gbar [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → Ω → ℝ} (hε : RandomSample P ε) (hL2 : MemLp (ε 0) 2 P) (h0 : ∫ ω, ε 0 ω ∂P = 0)
    {x : ℕ → EuclideanSpace ℝ κ} {Sxx : Matrix κ κ ℝ}
    (hS : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      vecMulVec (x i).ofLp (x i).ofLp) atTop (𝓝 Sxx)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • sampleMean (fun i ω => ε i ω • x i) n ω)
      atTop id (fun _ => P) (multivariateGaussian 0 ((∫ ω, ε 0 ω ^ 2 ∂P) • Sxx)) := by
  set c : (n : ℕ) → Fin n → EuclideanSpace ℝ κ := fun n i => (Real.sqrt n)⁻¹ • x i with hc
  have hfun : (fun (n : ℕ) ω => Real.sqrt n • sampleMean (fun i ω => ε i ω • x i) n ω) =
      fun n ω => ∑ i : Fin n, ε i ω • c n i := by
    funext n ω
    rw [sampleMean, smul_smul, clt_sqrt_mul_inv, Finset.smul_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => (Real.sqrt n)⁻¹ • ε i ω • x i) n]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [hfun]
  refine fixreg_weighted_clt hε hL2 h0 (hS.congr fun n => ?_) fun δ hδ => ?_
  · simp only [hc, WithLp.ofLp_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
    rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range
      (fun i => vecMulVec (x i).ofLp (x i).ofLp) n]
    congr 1
    rw [← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  · filter_upwards [fixreg_max_norm_le hS (show 0 < δ ^ 2 by positivity),
      eventually_gt_atTop 0] with n hn hn0 i
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0'
    simp only [hc, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsq]
    rw [inv_mul_le_iff₀ hsq]
    have h1 := hn i i.isLt.le
    have h2 : ‖x i‖ ^ 2 ≤ (δ * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn0'.le]
      exact h1
    have h3 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
    linarith [mul_comm δ (Real.sqrt n)]

/-! ### The time regression (Hayashi §2.12) -/

/-- Hayashi, (2.12.6) and (2.12.9), p. 162: the scaled regressor `Υₙ⁻¹xₜ = n^{−1/2}(1, t/n)'` of
the time regression `yₜ = α + δt + εₜ`, for `t = i + 1`, `i < n`. -/
noncomputable def trendWeight (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt n)⁻¹ • WithLp.toLp 2 ![1, ((i : ℝ) + 1) / n]

/-- Hayashi, p. 161: `Σ_{t=1}^n t = n(n + 1)/2`. -/
theorem fixreg_sum_succ (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Hayashi, p. 161: `Σ_{t=1}^n t² = n(n + 1)(2n + 1)/6`. -/
theorem fixreg_sum_succ_sq (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Hayashi, (2.12.9), p. 162: `Qₙ = Υₙ⁻¹(Σₜ xₜxₜ')Υₙ⁻¹ = Σₜ (Υₙ⁻¹xₜ)(Υₙ⁻¹xₜ)'` equals
`[[1, (n + 1)/(2n)], [(n + 1)/(2n), (n + 1)(2n + 1)/(6n²)]]` for `n ≥ 1`. -/
theorem eq_2_12_9 {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin n, vecMulVec (trendWeight n i).ofLp (trendWeight n i).ofLp =
      !![1, ((n : ℝ) + 1) / (2 * n); ((n : ℝ) + 1) / (2 * n),
        ((n : ℝ) + 1) * (2 * n + 1) / (6 * n ^ 2)] := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hss : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn0.le]
  simp only [trendWeight, WithLp.ofLp_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, hss]
  rw [← Finset.smul_sum]
  ext a b
  fin_cases a <;> fin_cases b
  · simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply]
    simp [Fin.isValue]
    field_simp
  · simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) / n) n, ← Finset.sum_div,
      fixreg_sum_succ]
    field_simp
  · simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply]
    simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Matrix.cons_val_zero, mul_one, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val']
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) / n) n, ← Finset.sum_div,
      fixreg_sum_succ]
    field_simp
  · simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply]
    simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val']
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) / n * (((i : ℝ) + 1) / n)) n]
    have e : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) / n * (((i : ℝ) + 1) / n) =
        (∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2) / n ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, fixreg_sum_succ_sq]
    field_simp

/-- Hayashi, (2.12.10), p. 162: `Qₙ → Q = [[1, 1/2], [1/2, 1/3]]`. -/
theorem eq_2_12_10 :
    Tendsto (fun n : ℕ => ∑ i : Fin n, vecMulVec (trendWeight n i).ofLp (trendWeight n i).ofLp)
      atTop (𝓝 !![1, 1 / 2; 1 / 2, 1 / 3]) := by
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h12 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (2 * n)) atTop (𝓝 (1 / 2)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ) / 2)).add (h0.const_mul (1 / 2))
    rw [mul_zero, add_zero] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  have h22 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (2 * n + 1) / (6 * n ^ 2)) atTop
      (𝓝 (1 / 3)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ) / 3)).add (h0.const_mul (1 / 2))).add
      ((h0.pow 2).const_mul (1 / 6))
    rw [mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
    ring
  have hlim : Tendsto (fun n : ℕ => !![1, ((n : ℝ) + 1) / (2 * n); ((n : ℝ) + 1) / (2 * n),
      ((n : ℝ) + 1) * (2 * n + 1) / (6 * n ^ 2)]) atTop (𝓝 !![1, 1 / 2; 1 / 2, 1 / 3]) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    fin_cases a <;> fin_cases b
    · simp
    · simpa using h12
    · simpa using h12
    · simpa using h22
  exact hlim.congr' ((eventually_ge_atTop 1).mono fun n hn => (eq_2_12_9 hn).symm)

/-- Hayashi, (2.12.11), p. 162: in the time regression with `εₜ` independent white noise
(i.i.d., `E εₜ = 0`, `E εₜ² = σ²`), `vₙ = Υₙ⁻¹ Σₜ xₜεₜ = Σₜ n^{−1/2}(1, t/n)'εₜ →d N(0, σ²Q)`,
`Q = [[1, 1/2], [1/2, 1/3]]`. Hayashi (citing Hamilton) also assumes `E εₜ⁴ < ∞`; finite
variance suffices (the Lindeberg–Feller CLT for weighted sums, `fixreg_weighted_clt`). The
observation `εₜ`, `t = 1, …, n`, is `ε (t − 1)`. -/
theorem eq_2_12_11 {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hε : RandomSample P ε) (hL2 : MemLp (ε 0) 2 P) (h0 : ∫ ω, ε 0 ω ∂P = 0) :
    TendstoInDistribution (fun (n : ℕ) ω => ∑ i : Fin n, ε i ω • trendWeight n i) atTop id
      (fun _ => P) (multivariateGaussian 0 ((∫ ω, ε 0 ω ^ 2 ∂P) • !![1, 1 / 2; 1 / 2, 1 / 3])) := by
  refine fixreg_weighted_clt hε hL2 h0 eq_2_12_10 fun δ hδ => ?_
  have hs : Tendsto (fun n : ℕ => 2 * (Real.sqrt n)⁻¹) atTop (𝓝 (2 * 0)) :=
    (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 2
  rw [mul_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds hδ)] with n hn i
  refine le_trans ?_ hn.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hle : ((i : ℝ) + 1) / n ≤ 1 := by
    rw [div_le_one hn0]
    exact_mod_cast i.isLt
  have hge : 0 ≤ ((i : ℝ) + 1) / n := by positivity
  rw [trendWeight, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
    mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
  refine (slutsky_norm_le_sum_abs_euclidean _).trans ?_
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    abs_one, abs_of_nonneg hge]
  linarith

end Econometrics.Asymptotics
