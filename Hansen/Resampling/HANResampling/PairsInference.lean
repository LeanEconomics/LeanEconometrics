/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANResampling.Delta
import HANAsymptoticLeastSquares.Inference

/-!
# Functions of the pairs bootstrap estimator and the bootstrap t-ratio (Hansen §10.28, p. 294)

* **Theorem 10.18**, second statement (`theorem_10_18_theta`): under Assumptions 7.2 and 7.3,
  `θ̂* = r(β̂*)` satisfies `√n(θ̂* − θ̂) →d* N(0, V_θ)`, `V_θ = R'V_βR`. Assumption 7.3 gives
  differentiability of `r` at `β` only; the delta method is applied in the form for a
  `√n`-consistent centre (`dm_root_n_remainder`, `pbi_isOpOne`).
* **Theorem 10.18**, third statement (`theorem_10_18_t`): under Assumptions 7.2–7.4 the bootstrap
  t-ratio `T* = (θ̂*ⱼ − θ̂ⱼ)/s(θ̂*ⱼ)`, `s(θ̂*ⱼ) = √(n⁻¹[R̂*'V̂*_βR̂*]ⱼⱼ)`, satisfies
  `T* →d* N(0, 1)` for any bootstrap variance estimator with `V̂*_β →p* V_β`; with the sample
  HC0 estimator this is `theorem_10_18_t_hc0` (the bootstrap consistency of the HC0 estimator
  recomputed on each bootstrap sample is not formalised; corrections).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {q : Type*} [Fintype q] [DecidableEq q]

omit [MeasurableSpace Ω] in
/-- The bootstrap least squares estimator is measurable in the draw. -/
theorem pbi_measurable_bootOls (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : Measurable (bootOls y x n ω) :=
  boot_measurable_of_row n (fun J => mulVecE (Matrix.of fun a c =>
    ((n : ℝ) + 1)⁻¹ • ∑ j, x (J j) ω a * x (J j) ω c)⁻¹
    (((n : ℝ) + 1)⁻¹ • ∑ j, y (J j) ω • x (J j) ω)) fun _ => rfl

/-- Under Assumption 7.2, `√n‖β̂ − β‖ = O_p(1)` (Theorem 7.3 and tightness). -/
theorem pbi_isOpOne {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (h : Assumption72 P y x) :
    IsOpOne P fun n ω => Real.sqrt ((n : ℝ) + 1) * (2 * ‖olsB y x (n + 1) ω - projCoef P y x‖) := by
  have h0 := stochorder_isOpOne_of_tendstoInDistribution (theorem_7_3 h)
  intro ε hε
  obtain ⟨M, hM⟩ := h0 ε hε
  refine ⟨2 * M, ((tendsto_add_atTop_nat 1).eventually hM).mono fun n hn =>
    le_trans (measure_mono fun ω hω => ?_) hn⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hω
  push_cast
  linarith

/-- **Theorem 10.18** (Hansen, p. 294), second statement: under Assumptions 7.2 and 7.3,
`θ̂* = r(β̂*)` satisfies `√n(θ̂* − θ̂) →d* N(0, V_θ)`, `V_θ = R'V_βR`. -/
theorem theorem_10_18_theta {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x)) :
    BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
        (r (bootOls y x n ω b) - r (olsB y x (n + 1) ω)))
      (multivariateGaussian 0 (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
        (Rf (projCoef P y x)).transpose)) := by
  obtain ⟨G, hG, hGR⟩ := h3.deriv
  have hμ : TendstoInMeasure P (fun (n : ℕ) ω => olsB y x (n + 1) ω) atTop
      fun _ => projCoef P y x := (eq_7_2 h.toAssumption71).comp (tendsto_add_atTop_nat 1)
  have hcore := dm_core hμ (pbi_isOpOne h) (pbi_measurable_bootOls y x) (theorem_10_18 h)
    h3.meas (dm_root_n_remainder hG)
  have he : ⇑G = mulVecE (Rf (projCoef P y x)) := funext hGR
  rw [he, slutsky_map_multivariateGaussian_mulVecE _ (normal_avar_posSemidef h)] at hcore
  exact hcore

/-! ### The bootstrap t-ratio -/

/-- If `√n(μ̂* − μ̂) →d* ν` then `μ̂* − μ̂ →p* 0`. -/
theorem pbi_prob_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {P : Measure Ω} {μstar : ℕ → Ω → BootSpace → E}
    {μhat : ℕ → Ω → E} (hm : ∀ n ω, Measurable (μstar n ω)) {ν : Measure E}
    [IsProbabilityMeasure ν]
    (hZ : BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
      (μstar n ω b - μhat n ω)) ν) :
    BootTendstoInProb P (fun n ω b => μstar n ω b - μhat n ω) fun _ => 0 := by
  intro ε hε
  rw [tendstoInMeasure_iff_dist]
  intro γ hγ
  obtain ⟨K, hK0, hK⟩ := pm_tight (Z := fun n ω b => Real.sqrt ((n : ℝ) + 1) •
    (μstar n ω b - μhat n ω)) (fun n ω => ((hm n ω).sub_const _).const_smul _) hZ hγ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [dm_tendsto_sqrt.eventually_gt_atTop (K / ε)] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg measureReal_nonneg] at hω ⊢
  refine hω.trans (measureReal_mono (fun b hb => ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq, dist_zero_right] at hb ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_lt_iff₀ hε] at hn
  have : Real.sqrt ((n : ℝ) + 1) * ε < Real.sqrt ((n : ℝ) + 1) * ‖μstar n ω b - μhat n ω‖ :=
    mul_lt_mul_of_pos_left hb (Real.sqrt_pos.2 (by positivity))
  linarith

/-- If `W* →d* ν` and `U* →p* 0` (real) then `W*U* →p* 0`. -/
theorem pbi_prob_mul {P : Measure Ω} {W U : ℕ → Ω → BootSpace → ℝ}
    (hW : ∀ n ω, Measurable (W n ω)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hWd : BootTendstoInDistr P W ν) (hU : BootTendstoInProb P U fun _ => 0) :
    BootTendstoInProb P (fun n ω b => W n ω b * U n ω b) fun _ => 0 := by
  intro ε hε
  rw [tendstoInMeasure_iff_dist]
  intro γ hγ
  obtain ⟨K, hK0, hK⟩ := pm_tight hW hWd (half_pos hγ)
  have hU' := tendstoInMeasure_iff_dist.1 (hU (ε / (K + 1)) (by positivity)) (γ / 2)
    (half_pos hγ)
  have hs := hK.add hU'
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq, sub_zero,
    abs_of_nonneg measureReal_nonneg] at hω ⊢
  have hsub : {b | ε < |W n ω b * U n ω b|} ⊆
      {b | K < ‖W n ω b‖} ∪ {b | ε / (K + 1) < |U n ω b|} := by
    intro b hb
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs] at hb ⊢
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    rw [abs_mul] at hb
    have h1 : |W n ω b| * |U n ω b| ≤ K * (ε / (K + 1)) :=
      mul_le_mul hcon.1 hcon.2 (abs_nonneg _) hK0
    have h2 : K * (ε / (K + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have := (measureReal_mono hsub (μ := bootMeasure)).trans (measureReal_union_le _ _)
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  linarith

omit [DecidableEq q] in
/-- **Theorem 10.18** (Hansen, p. 294), third statement: under Assumptions 7.2, 7.3 and 7.4
(`V_θ > 0`), the bootstrap t-ratio `T* = (θ̂*ⱼ − θ̂ⱼ)/s(θ̂*ⱼ)` with
`s(θ̂*ⱼ) = √(n⁻¹[R(β̂*)'V̂*_βR(β̂*)]ⱼⱼ)` satisfies `T* →d* N(0, 1)` for any bootstrap variance
estimator `V̂*_β →p* V_β` (measurable in the draw). -/
theorem theorem_10_18_t {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vstar : ℕ → Ω → BootSpace → Matrix k k ℝ} (hVm : ∀ n ω, Measurable (Vstar n ω))
    (hV : BootTendstoInProb P (fun n ω b => (fun a c => Vstar n ω b a c : k → k → ℝ))
      fun _ => fun a c => avar P y x (projCoef P y x) a c) (j : q) :
    BootTendstoInDistr P (fun n ω b => (r (bootOls y x n ω b) j - r (olsB y x (n + 1) ω) j) /
        Real.sqrt (((n : ℝ) + 1)⁻¹ * (Rf (bootOls y x n ω b) * Vstar n ω b *
          (Rf (bootOls y x n ω b)).transpose) j j)) (gaussianReal 0 1) := by
  classical
  set β := projCoef P y x with hβ
  set D := (Rf β * avar P y x β * (Rf β).transpose) j j with hDdef
  have hD : 0 < D := h4.diag_pos
  have hcoord : Measurable fun z : EuclideanSpace ℝ q => z j :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable
  set W : ℕ → Ω → BootSpace → ℝ := fun n ω b => Real.sqrt ((n : ℝ) + 1) *
    (r (bootOls y x n ω b) j - r (olsB y x (n + 1) ω) j) with hWdef
  have hWm : ∀ n ω, Measurable (W n ω) := fun n ω =>
    ((hcoord.comp (h3.meas.comp (pbi_measurable_bootOls y x n ω))).sub_const _).const_mul _
  have hW : BootTendstoInDistr P W (gaussianReal 0 D.toNNReal) := by
    have h1 := pm_continuous_map (theorem_10_18_theta h h3)
      (g := fun z => inner ℝ z (EuclideanSpace.single j (1 : ℝ)))
      (continuous_id.inner continuous_const)
    have hl := test_inner_gaussian h4.posSemidef (EuclideanSpace.single j (1 : ℝ))
    rw [test_single_quad] at hl
    rw [hl.map_eq] at h1
    have hfun : ∀ (n : ℕ) ω b, inner ℝ (Real.sqrt ((n : ℝ) + 1) •
        (r (bootOls y x n ω b) - r (olsB y x (n + 1) ω))) (EuclideanSpace.single j (1 : ℝ)) =
        W n ω b := by
      intro n ω b
      simp [hWdef, EuclideanSpace.inner_single_right]
    simp only [hfun] at h1
    exact h1
  have hβstar : BootTendstoInProb P (fun n ω b => bootOls y x n ω b) fun _ => β :=
    dm_prob_of_sub (pbi_prob_sub (pbi_measurable_bootOls y x) (theorem_10_18 h))
      (theorem_10_1 ((eq_7_2 h.toAssumption71).comp (tendsto_add_atTop_nat 1)))
  have hpair := dm_prob_prod hβstar hV
  set Ψ : EuclideanSpace ℝ k × (k → k → ℝ) → ℝ := fun p =>
    (Rf p.1 * Matrix.of p.2 * (Rf p.1).transpose) j j with hΨ
  have hΨc : ContinuousAt Ψ (β, fun a c => avar P y x β a c) := by
    simp only [hΨ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hR : ∀ a i, ContinuousAt (fun p : EuclideanSpace ℝ k × (k → k → ℝ) => Rf p.1 a i)
        (β, fun a c => avar P y x β a c) := fun a i =>
      (h3.cont a i).comp_of_eq continuousAt_fst rfl
    refine tendsto_finsetSum _ fun l _ => ((tendsto_finsetSum _ fun i _ => ?_).mul (hR j l))
    refine (hR j i).mul ?_
    have h1 : Continuous fun p : EuclideanSpace ℝ k × (k → k → ℝ) => p.2 i l :=
      (continuous_apply l).comp ((continuous_apply i).comp continuous_snd)
    exact h1.continuousAt
  have hDstar := theorem_10_3 hpair hΨc
  have hΨβ : Ψ (β, fun a c => avar P y x β a c) = D := rfl
  rw [hΨβ] at hDstar
  have hinvc : ContinuousAt (fun z : ℝ => (Real.sqrt z)⁻¹) D :=
    (Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_ne_zero'.2 hD)
  have hinv := theorem_10_3 hDstar hinvc
  have hU : BootTendstoInProb P (fun n ω b =>
      (Real.sqrt (Ψ (bootOls y x n ω b, fun a c => Vstar n ω b a c)))⁻¹ - (Real.sqrt D)⁻¹)
      fun _ => 0 := by
    intro ε hε
    simpa only [Real.dist_eq, sub_zero] using hinv ε hε
  have hprod := pbi_prob_mul hWm hW hU
  have hscaled : BootTendstoInDistr P (fun n ω b => W n ω b * (Real.sqrt D)⁻¹)
      (gaussianReal 0 1) := by
    have h1 := pm_continuous_map hW (g := fun w => w * (Real.sqrt D)⁻¹)
      (continuous_id.mul continuous_const)
    have hmap : (gaussianReal 0 D.toNNReal).map (fun w => w * (Real.sqrt D)⁻¹) =
        gaussianReal 0 1 := by
      rw [gaussianReal_map_mul_const, mul_zero]
      congr 1
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hD.le, NNReal.coe_one,
        inv_pow, Real.sq_sqrt hD.le]
      exact inv_mul_cancel₀ hD.ne'
    rw [hmap] at h1
    exact h1
  have hTeq : ∀ n ω b, (r (bootOls y x n ω b) j - r (olsB y x (n + 1) ω) j) /
      Real.sqrt (((n : ℝ) + 1)⁻¹ * (Rf (bootOls y x n ω b) * Vstar n ω b *
        (Rf (bootOls y x n ω b)).transpose) j j) =
      W n ω b * (Real.sqrt (Ψ (bootOls y x n ω b, fun a c => Vstar n ω b a c)))⁻¹ := by
    intro n ω b
    have := inf_div_sqrt_eq (r (bootOls y x n ω b) j - r (olsB y x (n + 1) ω) j)
      ((Rf (bootOls y x n ω b) * Vstar n ω b * (Rf (bootOls y x n ω b)).transpose) j j)
      (Nat.succ_pos n)
    push_cast at this
    rw [this, div_eq_mul_inv]
    rfl
  have hTm : ∀ n ω, Measurable fun b =>
      W n ω b * (Real.sqrt (Ψ (bootOls y x n ω b, fun a c => Vstar n ω b a c)))⁻¹ := by
    intro n ω
    have hR : Measurable fun b => Rf (bootOls y x n ω b) :=
      h3.measR.comp (pbi_measurable_bootOls y x n ω)
    have hRt : Measurable fun b => (Rf (bootOls y x n ω b)).transpose :=
      Measurable.of_eval_matrix _ fun i l => hR.eval_matrix
    have hM : Measurable fun b => Rf (bootOls y x n ω b) * Vstar n ω b *
        (Rf (bootOls y x n ω b)).transpose :=
      setup_measurable_matMul (setup_measurable_matMul hR (hVm n ω)) hRt
    have hMj : Measurable fun b => (Rf (bootOls y x n ω b) * Vstar n ω b *
        (Rf (bootOls y x n ω b)).transpose) j j := hM.eval_matrix
    exact (hWm n ω).mul (Real.continuous_sqrt.measurable.comp hMj).inv
  have hfinal := pm_slutsky (Z := fun n ω b => W n ω b * (Real.sqrt D)⁻¹)
    (W := fun n ω b => W n ω b *
      (Real.sqrt (Ψ (bootOls y x n ω b, fun a c => Vstar n ω b a c)))⁻¹)
    (fun n ω => (hWm n ω).mul_const _) hTm hscaled ?_
  · simp only [← hTeq] at hfinal
    exact hfinal
  intro ε hε
  refine (hprod ε hε).congr_left fun n => ae_of_all _ fun ω => ?_
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_abs, mul_sub]

omit [DecidableEq q] in
/-- **Theorem 10.18**, third statement, with the sample HC0 variance estimator `V̂_β` (an
instance of the hypothesis `V̂*_β →p* V_β` of `theorem_10_18_t`, by Theorem 7.6 and
Theorem 10.1). -/
theorem theorem_10_18_t_hc0 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef) (j : q) :
    BootTendstoInDistr P (fun n ω b => (r (bootOls y x n ω b) j - r (olsB y x (n + 1) ω) j) /
        Real.sqrt (((n : ℝ) + 1)⁻¹ * (Rf (bootOls y x n ω b) * vHC0 y x (n + 1) ω *
          (Rf (bootOls y x n ω b)).transpose) j j)) (gaussianReal 0 1) := by
  classical
  have hV : TendstoInMeasure P (fun (n : ℕ) ω => (fun a c => vHC0 y x (n + 1) ω a c :
      k → k → ℝ)) atTop (fun _ => fun a c => avar P y x (projCoef P y x) a c) :=
    modes_tendstoInMeasure_pi_iff.2 fun a => modes_tendstoInMeasure_pi_iff.2 fun c =>
      ((theorem_7_6 h).2 a c).comp (tendsto_add_atTop_nat 1)
  exact theorem_10_18_t h h3 h4 (Vstar := fun n ω _ => vHC0 y x (n + 1) ω)
    (fun _ _ => measurable_const) (theorem_10_1 hV) j

end Hansen.Resampling
