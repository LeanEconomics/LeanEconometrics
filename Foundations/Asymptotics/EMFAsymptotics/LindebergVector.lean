/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.Lindeberg
import EMFAsymptotics.Slutsky

/-!
# The multivariate Lindeberg–Feller CLT (Hansen §6.4, p. 158)

Rows `Yₙₖ ∈ ℝ^κ` (`k ∈ ιₙ`, a finite type) of independent, square-integrable, mean-zero random
vectors under probability measures `Pₙ`. The multivariate theorems follow from the scalar
`lindeberg_clt` applied to every projection `⟪Yₙₖ, t⟫` (`|⟪y, t⟫| ≤ ‖t‖ ‖y‖` carries the
Lindeberg condition over), and the characteristic-function form of Cramér–Wold
(`charFun_map_eq_charFun_map_inner_one`), which allows a different measure for each row.

* `lindv_integral_inner_sq`: `E⟪Y, t⟫² = t'Vt` for mean-zero `Y` with `V = covMat`.
* `lindeberg_clt_vector_quad`: if `Σₖ E⟪Yₙₖ, t⟫² → t'Vt` for every `t` (with `V ⪰ 0`) and
  `Σₖ E[‖Yₙₖ‖² 1{‖Yₙₖ‖ ≥ ε}] → 0` for every `ε > 0`, then `Σₖ Yₙₖ →d N(0, V)`.
* `lindeberg_clt_vector`: the same with the hypothesis `Σₖ Vₙₖ → V` on the covariance matrices
  (the limit is automatically positive semidefinite, `lindv_posSemidef_of_tendsto`).
* `lindv_lindeberg_of_lyapunov`, `lyapunov_clt_vector`: Lyapunov's condition
  `Σₖ E‖Yₙₖ‖^{2+δ} → 0` implies Lindeberg's (`lindv_indicator_le_rpow`).
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable {κ : Type*} [Fintype κ]

/-- `⟪y, t⟫ = Σⱼ tⱼ yⱼ` on Euclidean space. -/
theorem lindv_inner_eq_sum (y t : EuclideanSpace ℝ κ) : inner ℝ y t = ∑ j, t j * y j := by
  simp [PiLp.inner_apply]

/-- Hansen, §6.4, p. 158: for a square-integrable mean-zero random vector,
`E⟪Y, t⟫² = t'Vt` with `V = E[YY']` (`covMat`). -/
theorem lindv_integral_inner_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → EuclideanSpace ℝ κ} (hL2 : MemLp Y 2 P) (h0 : ∫ ω, Y ω ∂P = 0)
    (t : EuclideanSpace ℝ κ) :
    ∫ ω, inner ℝ (Y ω) t ^ 2 ∂P = t.ofLp ⬝ᵥ (covMat P Y).mulVec t.ofLp := by
  rw [clt_covMat_quad hL2]
  have hm : ∀ j, ∫ ω', Y ω' j ∂P = 0 := fun j => by
    rw [← clt_integral_euclidean_apply (hL2.integrable one_le_two), h0]
    rfl
  simp only [hm, sub_zero, lindv_inner_eq_sum]

/-- `|⟪y, t⟫| ≤ c ‖y‖` for `‖t‖ ≤ c` carries the Lindeberg truncation over to projections:
`⟪y, t⟫² 1{|⟪y, t⟫| ≥ ε} ≤ c² ‖y‖² 1{‖y‖ ≥ ε/c}`. -/
theorem lindv_indicator_inner_le (y t : EuclideanSpace ℝ κ) {c ε : ℝ} (hc : 0 < c)
    (htc : ‖t‖ ≤ c) :
    {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2) (inner ℝ y t) ≤
      c ^ 2 * {z : EuclideanSpace ℝ κ | ε / c ≤ ‖z‖}.indicator (fun z => ‖z‖ ^ 2) y := by
  have hle : |inner ℝ y t| ≤ c * ‖y‖ := by
    refine (abs_real_inner_le_norm y t).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right htc (norm_nonneg _)
  by_cases hy : ε ≤ |inner ℝ y t|
  · rw [Set.indicator_of_mem (show inner ℝ y t ∈ {x : ℝ | ε ≤ |x|} from hy)]
    have hmem : y ∈ {z : EuclideanSpace ℝ κ | ε / c ≤ ‖z‖} := by
      change ε / c ≤ ‖y‖
      rw [div_le_iff₀ hc, mul_comm]
      exact hy.trans hle
    rw [Set.indicator_of_mem hmem, ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  · rw [Set.indicator_of_notMem (show inner ℝ y t ∉ {x : ℝ | ε ≤ |x|} from hy)]
    exact mul_nonneg (sq_nonneg c) (Set.indicator_nonneg (fun z _ => sq_nonneg _) _)

/-- The vector Lindeberg integrand is integrable. -/
theorem lindv_integrable_indicator {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ κ}
    (hY : Measurable Y) (hL2 : MemLp Y 2 P) (ε : ℝ) :
    Integrable (fun ω => {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}.indicator (fun z => ‖z‖ ^ 2)
      (Y ω)) P := by
  have hS : MeasurableSet {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have : (fun ω => {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}.indicator (fun z => ‖z‖ ^ 2) (Y ω)) =
      (Y ⁻¹' {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}).indicator (fun ω => ‖Y ω‖ ^ 2) := by
    funext ω; simp [Set.indicator]
  rw [this]
  exact hL2.norm.integrable_sq.indicator (hY hS)

/-- **The multivariate Lindeberg–Feller CLT** (Hansen, §6.4, p. 158), quadratic-form version:
for rows of independent, square-integrable, mean-zero random vectors `Yₙₖ ∈ ℝ^κ`, if
`Σₖ E⟪Yₙₖ, t⟫² → t'Vt` for every `t` with `V ⪰ 0`, and the Lindeberg condition
`Σₖ E[‖Yₙₖ‖² 1{‖Yₙₖ‖ ≥ ε}] → 0` holds for every `ε > 0`, then `Σₖ Yₙₖ →d N(0, V)`. -/
theorem lindeberg_clt_vector_quad [DecidableEq κ] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {Y : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ κ}
    (hY : ∀ n k, Measurable (Y n k)) (hind : ∀ n, iIndepFun (Y n) (P n))
    (hL2 : ∀ n k, MemLp (Y n k) 2 (P n)) (h0 : ∀ n k, ∫ ω, Y n k ω ∂(P n) = 0)
    {V : Matrix κ κ ℝ} (hV : V.PosSemidef)
    (hvar : ∀ t : EuclideanSpace ℝ κ, Tendsto (fun n => ∑ k, ∫ ω, inner ℝ (Y n k ω) t ^ 2 ∂(P n))
      atTop (𝓝 (t.ofLp ⬝ᵥ V.mulVec t.ofLp)))
    (hlin : ∀ ε > 0, Tendsto (fun n => ∑ k, ∫ ω, {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}.indicator
      (fun z => ‖z‖ ^ 2) (Y n k ω) ∂(P n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ k, Y n k ω) atTop id P (multivariateGaussian 0 V) := by
  have hm : ∀ n, AEMeasurable (fun ω => ∑ k, Y n k ω) (P n) := fun n =>
    (Finset.measurable_sum _ fun k _ => hY n k).aemeasurable
  refine TendstoInDistribution.of_tendsto_charFun hm aemeasurable_id fun t => ?_
  rw [Measure.map_id, charFun_multivariateGaussian hV]
  set c : ℝ := ‖t‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  -- the scalar array of projections
  have hinm : Measurable fun y : EuclideanSpace ℝ κ => inner ℝ y t :=
    (continuous_id.inner continuous_const).measurable
  have hs := lindeberg_clt (P := P) (X := fun n k ω => inner ℝ (Y n k ω) t)
    (fun n k => hinm.comp (hY n k))
    (fun n => (hind n).comp (fun _ y => inner ℝ y t) fun _ => hinm)
    (fun n k => (hL2 n k).inner_const t)
    (fun n k => by
      have h := integral_inner (𝕜 := ℝ) ((hL2 n k).integrable one_le_two) t
      simp only [h0 n k, inner_zero_right] at h
      simpa only [real_inner_comm] using h)
    (hvar t) (fun ε hε => ?_)
  · have hc1 := hs.tendsto_charFun 1
    rw [Measure.map_id, charFun_gaussianReal] at hc1
    have heq : ∀ n, charFun ((P n).map fun ω => ∑ k, Y n k ω) t =
        charFun ((P n).map fun ω => ∑ k, inner ℝ (Y n k ω) t) 1 := fun n => by
      rw [charFun_map_eq_charFun_map_inner_one (hm n)]
      simp_rw [sum_inner]
    simp_rw [heq]
    have hv0 : 0 ≤ t.ofLp ⬝ᵥ V.mulVec t.ofLp := by
      have := hV.dotProduct_mulVec_nonneg t.ofLp
      simpa using this
    convert hc1 using 2
    rw [Real.coe_toNNReal _ hv0]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.ofReal_one]
    ring_nf
  · -- the Lindeberg condition for the projections
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (((hlin (ε / c) (div_pos hε hc0)).const_mul (c ^ 2)).trans (by rw [mul_zero]))
      (fun n => Finset.sum_nonneg fun k _ => integral_nonneg fun ω =>
        Set.indicator_nonneg (fun x _ => sq_nonneg x) _) fun n => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← integral_const_mul]
    have hint1 : Integrable (fun ω => {x : ℝ | ε ≤ |x|}.indicator (fun x => x ^ 2)
        (inner ℝ (Y n k ω) t)) (P n) := by
      refine ((lindv_integrable_indicator (hY n k) (hL2 n k) (ε / c)).const_mul (c ^ 2)).mono'
        ?_ (ae_of_all _ fun ω => ?_)
      · exact (((measurable_id.pow_const 2).indicator (measurableSet_le measurable_const
          continuous_abs.measurable)).comp (hinm.comp (hY n k))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun x _ => sq_nonneg x) _)]
        exact lindv_indicator_inner_le _ _ hc0 (by linarith)
    exact integral_mono hint1
      ((lindv_integrable_indicator (hY n k) (hL2 n k) (ε / c)).const_mul (c ^ 2))
      fun ω => lindv_indicator_inner_le _ _ hc0 (by linarith)

omit [Fintype κ] in
/-- A limit of positive semidefinite matrices is positive semidefinite. -/
theorem lindv_posSemidef_of_tendsto [Finite κ] {M : ℕ → Matrix κ κ ℝ} {V : Matrix κ κ ℝ}
    (hM : ∀ n, (M n).PosSemidef) (h : Tendsto M atTop (𝓝 V)) : V.PosSemidef := by
  have := Fintype.ofFinite κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    have hij : Tendsto (fun n => M n i j) atTop (𝓝 (V i j)) :=
      ((continuous_id.matrix_elem i j).tendsto V).comp h
    have hji : Tendsto (fun n => M n j i) atTop (𝓝 (V j i)) :=
      ((continuous_id.matrix_elem j i).tendsto V).comp h
    rw [star_trivial]
    refine tendsto_nhds_unique hji (hij.congr fun n => ?_)
    have := (hM n).isHermitian.apply i j
    rw [star_trivial] at this
    exact this.symm
  · have hc : Continuous fun A : Matrix κ κ ℝ => star t ⬝ᵥ A.mulVec t :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact ge_of_tendsto' ((hc.tendsto V).comp h) fun n => (hM n).dotProduct_mulVec_nonneg t

/-- Hansen, §6.4, p. 158: the row variance of the projections is the quadratic form of the row
covariance matrix, `Σₖ E⟪Yₙₖ, t⟫² = t'(Σₖ Vₙₖ)t`. -/
theorem lindv_sum_integral_inner_sq {ι : Type*} [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → EuclideanSpace ℝ κ} (hL2 : ∀ k, MemLp (Y k) 2 P)
    (h0 : ∀ k, ∫ ω, Y k ω ∂P = 0) (t : EuclideanSpace ℝ κ) :
    ∑ k, ∫ ω, inner ℝ (Y k ω) t ^ 2 ∂P = t.ofLp ⬝ᵥ (∑ k, covMat P (Y k)).mulVec t.ofLp := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun k _ => lindv_integral_inner_sq (hL2 k) (h0 k) t

/-- **The multivariate Lindeberg–Feller CLT** (Hansen, Theorem 6.4, p. 158, with an unnormalised
limit): for rows of independent, square-integrable, mean-zero random vectors `Yₙₖ ∈ ℝ^κ` with
covariance matrices `Vₙₖ = E[YₙₖYₙₖ']`, if `Σₖ Vₙₖ → V` and the Lindeberg condition
`Σₖ E[‖Yₙₖ‖² 1{‖Yₙₖ‖ ≥ ε}] → 0` holds for every `ε > 0`, then `Σₖ Yₙₖ →d N(0, V)` (`V` may be
singular). -/
theorem lindeberg_clt_vector [DecidableEq κ] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {Y : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ κ}
    (hY : ∀ n k, Measurable (Y n k)) (hind : ∀ n, iIndepFun (Y n) (P n))
    (hL2 : ∀ n k, MemLp (Y n k) 2 (P n)) (h0 : ∀ n k, ∫ ω, Y n k ω ∂(P n) = 0)
    {V : Matrix κ κ ℝ} (hV : Tendsto (fun n => ∑ k, covMat (P n) (Y n k)) atTop (𝓝 V))
    (hlin : ∀ ε > 0, Tendsto (fun n => ∑ k, ∫ ω, {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}.indicator
      (fun z => ‖z‖ ^ 2) (Y n k ω) ∂(P n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ k, Y n k ω) atTop id P (multivariateGaussian 0 V) := by
  have hpsd : V.PosSemidef := lindv_posSemidef_of_tendsto (fun n => by
    classical
    exact Matrix.posSemidef_sum _ fun k _ => clt_covMat_posSemidef (hL2 n k)) hV
  refine lindeberg_clt_vector_quad hY hind hL2 h0 hpsd (fun t => ?_) hlin
  have hc : Continuous fun A : Matrix κ κ ℝ => t.ofLp ⬝ᵥ A.mulVec t.ofLp :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  exact ((hc.tendsto V).comp hV).congr fun n =>
    (lindv_sum_integral_inner_sq (hL2 n) (h0 n) t).symm

/-- Lyapunov's bound: `‖z‖² 1{‖z‖ ≥ ε} ≤ ‖z‖^{2+δ} / ε^δ` for `ε > 0`, `δ ≥ 0`. -/
theorem lindv_indicator_le_rpow (z : EuclideanSpace ℝ κ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    {y : EuclideanSpace ℝ κ | ε ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) z ≤
      (ε ^ δ)⁻¹ * ‖z‖ ^ (2 + δ) := by
  by_cases hz : ε ≤ ‖z‖
  · rw [Set.indicator_of_mem (show z ∈ {y : EuclideanSpace ℝ κ | ε ≤ ‖y‖} from hz)]
    have hz0 : 0 < ‖z‖ := hε.trans_le hz
    have hεδ : 0 < ε ^ δ := Real.rpow_pos_of_pos hε δ
    rw [Real.rpow_add hz0, Real.rpow_two, inv_mul_eq_div, le_div_iff₀ hεδ]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hz hδ) (sq_nonneg _)
  · rw [Set.indicator_of_notMem (show z ∉ {y : EuclideanSpace ℝ κ | ε ≤ ‖y‖} from hz)]
    exact mul_nonneg (inv_nonneg.2 (Real.rpow_nonneg hε.le δ))
      (Real.rpow_nonneg (norm_nonneg _) _)

/-- Hansen, §6.4, p. 158 (the step from (6.3) to (6.2)): **Lyapunov's condition**
`Σₖ E‖Yₙₖ‖^{2+δ} → 0` for some `δ > 0` implies the Lindeberg condition. -/
theorem lindv_lindeberg_of_lyapunov {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {P : ℕ → Measure Ω} {Y : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ κ}
    (hY : ∀ n k, Measurable (Y n k)) (hL2 : ∀ n k, MemLp (Y n k) 2 (P n)) {δ : ℝ} (hδ : 0 < δ)
    (hint : ∀ n k, Integrable (fun ω => ‖Y n k ω‖ ^ (2 + δ)) (P n))
    (hlyap : Tendsto (fun n => ∑ k, ∫ ω, ‖Y n k ω‖ ^ (2 + δ) ∂(P n)) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => ∑ k, ∫ ω, {z : EuclideanSpace ℝ κ | ε ≤ ‖z‖}.indicator
      (fun z => ‖z‖ ^ 2) (Y n k ω) ∂(P n)) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((hlyap.const_mul (ε ^ δ)⁻¹).trans (by rw [mul_zero]))
    (fun n => Finset.sum_nonneg fun k _ => integral_nonneg fun ω =>
      Set.indicator_nonneg (fun z _ => sq_nonneg _) _) fun n => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← integral_const_mul]
  exact integral_mono (lindv_integrable_indicator (hY n k) (hL2 n k) ε)
    ((hint n k).const_mul _) fun ω => lindv_indicator_le_rpow _ hε hδ.le

/-- **The Lyapunov CLT** (vector form): rows of independent, mean-zero random vectors with
`Σₖ Vₙₖ → V` and `Σₖ E‖Yₙₖ‖^{2+δ} → 0` for some `δ > 0` satisfy `Σₖ Yₙₖ →d N(0, V)`. -/
theorem lyapunov_clt_vector [DecidableEq κ] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {Y : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ κ}
    (hY : ∀ n k, Measurable (Y n k)) (hind : ∀ n, iIndepFun (Y n) (P n))
    (hL2 : ∀ n k, MemLp (Y n k) 2 (P n)) (h0 : ∀ n k, ∫ ω, Y n k ω ∂(P n) = 0)
    {V : Matrix κ κ ℝ} (hV : Tendsto (fun n => ∑ k, covMat (P n) (Y n k)) atTop (𝓝 V))
    {δ : ℝ} (hδ : 0 < δ) (hint : ∀ n k, Integrable (fun ω => ‖Y n k ω‖ ^ (2 + δ)) (P n))
    (hlyap : Tendsto (fun n => ∑ k, ∫ ω, ‖Y n k ω‖ ^ (2 + δ) ∂(P n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ k, Y n k ω) atTop id P (multivariateGaussian 0 V) :=
  lindeberg_clt_vector hY hind hL2 h0 hV (lindv_lindeberg_of_lyapunov hY hL2 hδ hint hlyap)

end Econometrics.Asymptotics
