/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANResampling.Moments
import EMFAsymptotics.LindebergVector
import EMFAsymptotics.MaxBound
import EMFAsymptotics.CLT
import HANLeastSquaresRegression.CovarianceEstimation

/-!
# The bootstrap central limit theorem (Hansen §10.12, Theorem 10.4, pp. 272, 299)

Conditionally on the sample, the bootstrap observations are i.i.d. draws from the empirical
distribution, a law that changes with `n`; Hansen therefore proves the bootstrap CLT with the
Lindeberg CLT (his Theorem 6.4), applied conditionally. We do exactly this.

* `clt_core` (the conditional Lindeberg step, deterministic): let `w` be a triangular array of
  vectors, with sample covariance matrices `Σ̂ₘ → V` and `maxᵢ ‖wᵢ − w̄‖ = o(√n)`. Then, under the
  bootstrap probability alone, `√n(w̄* − w̄) →d N(0, V)` — F4's multivariate Lindeberg–Feller CLT
  `lindeberg_clt_vector_quad` applied to the row `n^{−1/2}(w*ₖ − w̄)` of i.i.d. bootstrap draws.
  The sample sizes may run along any sequence `sₘ → ∞`.
* **Theorem 10.4** (`theorem_10_4`): for an i.i.d. sample with `E‖Y‖² < ∞`,
  `√n(Ȳ* − Ȳ) →d* N(0, Σ)`. The sample covariance converges almost surely (Mathlib's strong law),
  and `max ‖Yᵢ‖ = o_p(n^{1/2})` (F4 `theorem_6_15_randomSample`); the subsequence principle
  `boot_tendstoInDistr_of_control` turns the conditional statement into convergence in bootstrap
  distribution. Hansen also assumes `Σ > 0`; it is not needed (`Σ` may be singular).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open Econometrics.Asymptotics
open scoped ENNReal

variable {κ : Type*} [Fintype κ]

/-- The sample covariance matrix `Σ̂ = n⁻¹ Σ (wᵢ − w̄)(wᵢ − w̄)'` of vectors `w₁, …, wₙ`. -/
noncomputable def scov (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) : Matrix κ κ ℝ :=
  Matrix.of fun a c => ((n : ℝ) + 1)⁻¹ * ∑ i, (w i a - smean n w a) * (w i c - smean n w c)

omit [Fintype κ] in
/-- Coordinates of the sample mean are sample means of the coordinates. -/
theorem clt_smean_apply (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) (a : κ) :
    smean n w a = ((n : ℝ) + 1)⁻¹ * ∑ i, w i a := by
  simp [smean, PiLp.smul_apply]

omit [Fintype κ] in
/-- Deviations from the sample mean sum to zero. -/
theorem clt_sum_sub_smean (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) :
    ∑ i, (w i - smean n w) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, smean,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [mul_inv_cancel₀ (by positivity), one_smul, sub_self]

omit [Fintype κ] in
/-- `Σ̂ = Σᵢ n⁻¹(wᵢ − w̄)(wᵢ − w̄)'`. -/
theorem clt_scov_eq_sum (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) :
    scov n w = ∑ i, ((n : ℝ) + 1)⁻¹ • vecMulVec (w i - smean n w).ofLp (w i - smean n w).ofLp := by
  ext a c
  simp [scov, Matrix.sum_apply, vecMulVec_apply, Finset.mul_sum]

/-- `t'Σ̂t = n⁻¹ Σ ⟪wᵢ − w̄, t⟫²` (Hansen Chapter 4 `cov_meat_quad`). -/
theorem clt_scov_quad (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) (t : EuclideanSpace ℝ κ) :
    t.ofLp ⬝ᵥ (scov n w).mulVec t.ofLp =
      ((n : ℝ) + 1)⁻¹ * ∑ i, inner ℝ (w i - smean n w) t ^ 2 := by
  rw [clt_scov_eq_sum, Hansen.LeastSquaresRegression.cov_meat_quad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [lindv_inner_eq_sum, dotProduct]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

omit [Fintype κ] in
/-- The sample covariance matrix is positive semidefinite. -/
theorem clt_scov_posSemidef [Finite κ] (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) :
    (scov n w).PosSemidef := by
  have := Fintype.ofFinite κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · refine Matrix.IsHermitian.ext fun a c => ?_
    simp only [scov, Matrix.of_apply, star_trivial]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · have h := clt_scov_quad n w (WithLp.toLp 2 t)
    simp only [star_trivial] at h ⊢
    rw [h]
    positivity

omit [Fintype κ] in
/-- The normalised bootstrap mean as a sum over the draws:
`√n(w̄* − w̄) = Σₖ n^{−1/2}(w*ₖ − w̄)`. -/
theorem clt_sqrt_smul_bmean (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) (b : BootSpace) :
    Real.sqrt ((n : ℝ) + 1) • (bmean n w b - smean n w) =
      ∑ k, (Real.sqrt ((n : ℝ) + 1))⁻¹ • (w (bootIdx n k b) - smean n w) := by
  set r := Real.sqrt ((n : ℝ) + 1) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrr : r ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, bmean, smul_sub, smul_sub, smul_smul, smul_smul]
  push_cast
  rw [← hrr]
  congr 2
  · field_simp
  · field_simp

variable [DecidableEq κ]

/-- **The conditional Lindeberg step** (Hansen, proof of Theorem 10.4, p. 299). Let `wₘ` be a
sample of size `sₘ + 1` (`sₘ → ∞`) with sample covariance `Σ̂ₘ → V` and
`maxᵢ ‖wₘᵢ − w̄ₘ‖ = o(√(sₘ + 1))`. Then under the bootstrap probability
`√n(w̄*ₘ − w̄ₘ) →d N(0, V)`. -/
theorem clt_core {s : ℕ → ℕ} (w : (m : ℕ) → Fin (s m + 1) → EuclideanSpace ℝ κ)
    {V : Matrix κ κ ℝ} (hV : Tendsto (fun m => scov (s m) (w m)) atTop (𝓝 V))
    (hmax : ∀ ε > 0, ∀ᶠ m in atTop, ∀ i, ‖w m i - smean (s m) (w m)‖ <
      ε * Real.sqrt ((s m : ℝ) + 1)) :
    TendstoInDistribution (fun m b => Real.sqrt ((s m : ℝ) + 1) •
        (bmean (s m) (w m) b - smean (s m) (w m))) atTop id (fun _ => bootMeasure)
      (multivariateGaussian 0 V) := by
  set r : ℕ → ℝ := fun m => Real.sqrt ((s m : ℝ) + 1) with hr
  have hr0 : ∀ m, 0 < r m := fun m => Real.sqrt_pos.mpr (by positivity)
  set d : (m : ℕ) → Fin (s m + 1) → EuclideanSpace ℝ κ := fun m i => w m i - smean (s m) (w m)
  set Y : (m : ℕ) → Fin (s m + 1) → BootSpace → EuclideanSpace ℝ κ :=
    fun m k b => (r m)⁻¹ • d m (bootIdx (s m) k b) with hY
  have hYm : ∀ m k, Measurable (Y m k) := fun m k =>
    boot_measurable_comp (s m) k (fun i => (r m)⁻¹ • d m i)
  have hind : ∀ m, iIndepFun (Y m) bootMeasure := fun m =>
    (boot_iIndepFun (s m)).comp (fun _ i => (r m)⁻¹ • d m i) fun _ => measurable_of_countable _
  have hL2 : ∀ m k, MemLp (Y m k) 2 bootMeasure := fun m k =>
    MemLp.of_bound (hYm m k).aestronglyMeasurable (∑ i, ‖(r m)⁻¹ • d m i‖)
      (ae_of_all _ fun b => Finset.single_le_sum (f := fun i => ‖(r m)⁻¹ • d m i‖)
        (fun _ _ => norm_nonneg _) (mem_univ _))
  have h0 : ∀ m k, ∫ b, Y m k b ∂bootMeasure = 0 := fun m k => by
    simp only [Y]
    rw [boot_integral_comp (s m) k (fun i => (r m)⁻¹ • d m i), ← Finset.smul_sum,
      clt_sum_sub_smean, smul_zero, smul_zero]
  have hpsd : V.PosSemidef :=
    lindv_posSemidef_of_tendsto (fun m => clt_scov_posSemidef (s m) (w m)) hV
  have hvar : ∀ t : EuclideanSpace ℝ κ, Tendsto (fun m => ∑ k, ∫ b, inner ℝ (Y m k b) t ^ 2
      ∂bootMeasure) atTop (𝓝 (t.ofLp ⬝ᵥ V.mulVec t.ofLp)) := fun t => by
    have hc : Continuous fun A : Matrix κ κ ℝ => t.ofLp ⬝ᵥ A.mulVec t.ofLp :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    refine ((hc.tendsto V).comp hV).congr fun m => ?_
    simp only [Function.comp_apply, clt_scov_quad, Y]
    simp_rw [inner_smul_left, boot_integral_comp (s m) _
      (fun i => ((starRingEnd ℝ) (r m)⁻¹ * inner ℝ (d m i) t) ^ 2)]
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    simp only [conj_trivial, mul_pow, inv_pow, ← Finset.mul_sum]
    have hrr : r m ^ 2 = (s m : ℝ) + 1 := Real.sq_sqrt (by positivity)
    rw [hrr]
    push_cast
    field_simp
    rfl
  have hlin : ∀ ε > 0, Tendsto (fun m => ∑ k, ∫ b, {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}.indicator
      (fun z => ‖z‖ ^ 2) (Y m k b) ∂bootMeasure) atTop (𝓝 0) := fun ε hε => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmax ε hε] with m hm
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    refine integral_eq_zero_of_ae (ae_of_all _ fun b => ?_)
    refine Set.indicator_of_notMem ?_ _
    simp only [Set.mem_ofPred_eq, not_le, Y, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (hr0 m)]
    rw [inv_mul_lt_iff₀ (hr0 m), mul_comm]
    exact hm _
  have h := lindeberg_clt_vector_quad hYm hind hL2 h0 hpsd hvar hlin
  have heq : (fun m b => Real.sqrt ((s m : ℝ) + 1) • (bmean (s m) (w m) b - smean (s m) (w m))) =
      fun m b => ∑ k, Y m k b := by
    funext m b
    exact clt_sqrt_smul_bmean (s m) (w m) b
  rw [heq]
  exact h

/-! ### Theorem 10.4 -/

variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] in
/-- The sample mean of `Y₀, …, Yₙ` is F4's `sampleMean` of size `n + 1`. -/
theorem clt_smean_eq_sampleMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    smean n (fun i : Fin (n + 1) => Y i ω) = sampleMean Y (n + 1) ω := by
  rw [smean, sampleMean, Fin.sum_univ_eq_sum_range (fun i => Y i ω) (n + 1)]
  push_cast
  rfl

omit [Fintype κ] [DecidableEq κ] in
/-- The strong law of large numbers for the sample mean of `Y₀, …, Yₙ` (F4 `lln_slln`). -/
theorem clt_ae_smean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → E} (hY : RandomSample P Y) (hint : Integrable (Y 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => smean n (fun i : Fin (n + 1) => Y i ω)) atTop
      (𝓝 (∫ ω, Y 0 ω ∂P)) := by
  filter_upwards [lln_slln hY hint] with ω hω
  simp_rw [clt_smean_eq_sampleMean]
  exact hω.comp (tendsto_add_atTop_nat 1)

omit [Fintype κ] [DecidableEq κ] in
/-- `Σ̂ₐ꜀ = n⁻¹ Σ wᵢₐwᵢ꜀ − w̄ₐw̄꜀`. -/
theorem clt_scov_apply (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ κ) (a c : κ) :
    scov n w a c = smean n (fun i => w i a * w i c) -
      smean n (fun i => w i a) * smean n (fun i => w i c) := by
  have h := (eq_10_11 n 0 (fun i => (w i).ofLp) a c).2
  simp only [scov, Matrix.of_apply, clt_smean_apply, ← mom_smean_real]
  exact h

omit [DecidableEq κ] in
/-- `Σ = E[YY'] − μμ'`, entry by entry. -/
theorem clt_covMat_apply {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ κ}
    (hL : MemLp Y 2 P) (a c : κ) :
    covMat P Y a c = ∫ ω, Y ω a * Y ω c ∂P - (∫ ω, Y ω a ∂P) * ∫ ω, Y ω c ∂P := by
  have ha := lln_memLp_two_coord hL a
  have hc := lln_memLp_two_coord hL c
  have hia := ha.integrable one_le_two
  have hic := hc.integrable one_le_two
  have hp : Integrable (fun ω => Y ω a * Y ω c) P := ha.integrable_mul hc
  set ma := ∫ ω, Y ω a ∂P
  set mc := ∫ ω, Y ω c ∂P
  simp only [covMat, Matrix.of_apply]
  have heq : (fun ω => (Y ω a - ma) * (Y ω c - mc)) =
      fun ω => Y ω a * Y ω c - (mc * Y ω a + (ma * Y ω c - ma * mc)) := by
    funext ω
    ring
  have hI3 : Integrable (fun ω => ma * Y ω c - ma * mc) P :=
    (hic.const_mul ma).sub (integrable_const _)
  have hI2 : Integrable (fun ω => mc * Y ω a + (ma * Y ω c - ma * mc)) P :=
    (hia.const_mul mc).add hI3
  rw [heq, integral_sub hp hI2, integral_add (hia.const_mul mc) hI3,
    integral_sub (hic.const_mul ma) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  ring

omit [Fintype κ] [DecidableEq κ] in
/-- Entrywise convergence of matrices is convergence of matrices. -/
theorem clt_tendsto_matrix_of_entries {M : ℕ → Matrix κ κ ℝ} {V : Matrix κ κ ℝ}
    (h : ∀ a c, Tendsto (fun n => M n a c) atTop (𝓝 (V a c))) : Tendsto M atTop (𝓝 V) :=
  tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun c => h a c

omit [DecidableEq κ] in
/-- The sample covariance matrix of an i.i.d. sample converges almost surely to `Σ = var[Y]`. -/
theorem clt_ae_scov {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → EuclideanSpace ℝ κ}
    (hY : RandomSample P Y) (hL : MemLp (Y 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => scov n (fun i : Fin (n + 1) => Y i ω)) atTop
      (𝓝 (covMat P (Y 0))) := by
  classical
  have hcoord : ∀ a, Measurable fun y : EuclideanSpace ℝ κ => y a := fun a =>
    ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hmean : ∀ a, ∀ᵐ ω ∂P, Tendsto (fun n => smean n (fun i : Fin (n + 1) => Y i ω a)) atTop
      (𝓝 (∫ ω, Y 0 ω a ∂P)) := fun a =>
    clt_ae_smean (Y := fun i ω => Y i ω a) (hY.comp (hcoord a))
      ((lln_memLp_two_coord hL a).integrable one_le_two)
  have hprod : ∀ a c, ∀ᵐ ω ∂P, Tendsto (fun n => smean n
      (fun i : Fin (n + 1) => Y i ω a * Y i ω c)) atTop (𝓝 (∫ ω, Y 0 ω a * Y 0 ω c ∂P)) :=
    fun a c => clt_ae_smean (Y := fun i ω => Y i ω a * Y i ω c)
      (hY.comp ((hcoord a).mul (hcoord c)))
      ((lln_memLp_two_coord hL a).integrable_mul (lln_memLp_two_coord hL c))
  have hm := ae_all_iff.2 hmean
  have hp := ae_all_iff.2 fun a => ae_all_iff.2 (hprod a)
  filter_upwards [hm, hp] with ω hmω hpω
  refine clt_tendsto_matrix_of_entries fun a c => ?_
  simp only [clt_scov_apply]
  rw [clt_covMat_apply hL a c]
  exact (hpω a c).sub ((hmω a).mul (hmω c))

/-- **Theorem 10.4** (Bootstrap CLT; Hansen, p. 272, proof p. 299): if `Yᵢ` are i.i.d. with
`E‖Y‖² < ∞`, then `√n(Ȳ* − Ȳ) →d* N(0, Σ)`, `Σ = var[Y]`. (Hansen also assumes `Σ > 0`; it is
not needed.) -/
theorem theorem_10_4 {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ κ} (hY : RandomSample P Y) (hL : MemLp (Y 0) 2 P) :
    BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
        (bmean n (fun i : Fin (n + 1) => Y i ω) b - smean n (fun i : Fin (n + 1) => Y i ω)))
      (multivariateGaussian 0 (covMat P (Y 0))) := by
  have hint : Integrable (Y 0) P := hL.integrable one_le_two
  have hYm := hY.measurable
  have hn2 : Integrable (fun ω => ‖Y 0 ω‖ ^ (2 : ℝ)) P := by
    have h := hL.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using h
  have hmax := (theorem_6_15_randomSample hY two_pos hn2).comp (tendsto_add_atTop_nat 1)
  have hc : TendstoInMeasure P
      (fun (n : ℕ) ω => (Real.sqrt ((n : ℝ) + 1))⁻¹ * maxNorm Y (n + 1) ω)
      atTop (fun _ => 0) := by
    refine hmax.congr_left fun n => ae_of_all _ fun ω => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    norm_num
  refine boot_tendstoInDistr_of_control (c := fun (n : ℕ) ω =>
    (Real.sqrt ((n : ℝ) + 1))⁻¹ * maxNorm Y (n + 1) ω) (fun n => ?_) hc ?_
  · exact boot_measurable_uncurry n (F := fun ω J => Real.sqrt ((n : ℝ) + 1) •
      (((n : ℝ) + 1)⁻¹ • ∑ k, Y (J k) ω - smean n (fun i : Fin (n + 1) => Y i ω)))
      fun J => by simp only [smean]; fun_prop
  filter_upwards [clt_ae_scov hY hL, clt_ae_smean hY hint] with ω hV hmean
  intro s hs hcs
  refine clt_core (s := s) (fun m i => Y i ω) (hV.comp hs.tendsto_atTop) fun ε hε => ?_
  set μ := ∫ ω, Y 0 ω ∂P
  have hsq : Tendsto (fun m => Real.sqrt ((s m : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop))
  have h1 : ∀ᶠ m in atTop, (Real.sqrt ((s m : ℝ) + 1))⁻¹ * maxNorm Y (s m + 1) ω < ε / 2 :=
    (tendsto_order.1 hcs).2 _ (half_pos hε)
  have h2 : ∀ᶠ m in atTop, ‖smean (s m) (fun i : Fin (s m + 1) => Y i ω)‖ < ‖μ‖ + 1 :=
    (tendsto_order.1 ((hmean.comp hs.tendsto_atTop).norm)).2 _ (lt_add_one _)
  have h3 : ∀ᶠ m in atTop, 2 * (‖μ‖ + 1) / ε < Real.sqrt ((s m : ℝ) + 1) :=
    hsq.eventually_gt_atTop _
  filter_upwards [h1, h2, h3] with m hm1 hm2 hm3 i
  have hr : 0 < Real.sqrt ((s m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hYi : ‖Y i ω‖ ≤ maxNorm Y (s m + 1) ω := maxbound_norm_le_maxNorm Y i.2 ω
  rw [inv_mul_lt_iff₀ hr] at hm1
  rw [div_lt_iff₀ hε] at hm3
  calc ‖Y i ω - smean (s m) (fun i : Fin (s m + 1) => Y i ω)‖
      ≤ ‖Y i ω‖ + ‖smean (s m) (fun i : Fin (s m + 1) => Y i ω)‖ := norm_sub_le _ _
    _ < ε * Real.sqrt ((s m : ℝ) + 1) := by nlinarith

end Hansen.Resampling
