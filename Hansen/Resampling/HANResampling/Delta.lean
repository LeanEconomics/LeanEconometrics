/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANResampling.Portmanteau
import HANResampling.Consistency
import EMFAsymptotics.DeltaMethod
import EMFAsymptotics.StochasticOrder
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The bootstrap weak law, delta method and smooth function model (Hansen §10.12, pp. 272–274)

* **Theorem 10.2**, second statement (`theorem_10_2_mean`): for an i.i.d. sample with
  `E‖Y‖ < ∞`, `Ȳ* →p* μ = E Y`; and the scalar form `dm_wlln_real`. An i.i.d. integrable
  sample is uniformly integrable (`dm_ui_of_randomSample`).
* `dm_core`: the bootstrap delta method with an abstract remainder bound, by the bootstrap
  continuous mapping theorem, tightness and the bootstrap Slutsky theorem (`Portmanteau`).
* **Theorem 10.6** (`theorem_10_6`, `theorem_10_6_gaussian`): if `μ̂ →p μ`,
  `√n(μ̂* − μ̂) →d* ξ` and `g` is continuously differentiable near `μ` (strictly differentiable
  at `μ` suffices), then `√n(g(μ̂*) − g(μ̂)) →d* G'ξ`.
* **Theorem 10.7** (`theorem_10_7`): the smooth function model,
  `√n(θ̂* − θ̂) →d* N(0, G'VG)`.
* `dm_root_n_remainder`: the remainder bound when `g` is only differentiable at `μ` and `μ̂` is
  `√n`-consistent (used for Theorem 10.18).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open Econometrics.Asymptotics
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Bookkeeping for convergence in probability -/

/-- Domination by a sum: if `0 ≤ fₙ ≤ gₙ + hₙ` and `gₙ, hₙ →p 0`, then `fₙ →p 0`. -/
theorem dm_tendstoInMeasure_of_le_add {P : Measure Ω} {f g h : ℕ → Ω → ℝ}
    (hf : ∀ n ω, 0 ≤ f n ω) (hle : ∀ n ω, f n ω ≤ g n ω + h n ω)
    (hg : TendstoInMeasure P g atTop fun _ => 0) (hh : TendstoInMeasure P h atTop fun _ => 0) :
    TendstoInMeasure P f atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_dist] at hg hh ⊢
  intro ε hε
  have h2 := (hg (ε / 2) (half_pos hε)).add (hh (ε / 2) (half_pos hε))
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq, sub_zero] at hω ⊢
  rw [abs_of_nonneg (hf n ω)] at hω
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  have h1 := (le_abs_self (g n ω)).trans_lt hcon.1
  have h3 := (le_abs_self (h n ω)).trans_lt hcon.2
  linarith [hle n ω]

/-- If `A* − B* →p* 0` and `B* →p* c` then `A* →p* c`. -/
theorem dm_prob_of_sub {E : Type*} [SeminormedAddCommGroup E] {P : Measure Ω}
    {A B : ℕ → Ω → BootSpace → E} {c : Ω → E}
    (hAB : BootTendstoInProb P (fun n ω b => A n ω b - B n ω b) fun _ => 0)
    (hB : BootTendstoInProb P B c) : BootTendstoInProb P A c := by
  intro ε hε
  refine dm_tendstoInMeasure_of_le_add (fun n ω => measureReal_nonneg) (fun n ω => ?_)
    (hAB (ε / 2) (half_pos hε)) (hB (ε / 2) (half_pos hε))
  refine (measureReal_mono (fun b hb => ?_) (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, dist_zero_right] at hb ⊢
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  have h1 := dist_triangle (A n ω b) (B n ω b) (c ω)
  rw [dist_eq_norm (A n ω b) (B n ω b)] at h1
  linarith

/-- Joint convergence in bootstrap probability of a pair. -/
theorem dm_prob_prod {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {P : Measure Ω}
    {A : ℕ → Ω → BootSpace → E} {B : ℕ → Ω → BootSpace → F} {a : Ω → E} {c : Ω → F}
    (hA : BootTendstoInProb P A a) (hB : BootTendstoInProb P B c) :
    BootTendstoInProb P (fun n ω b => (A n ω b, B n ω b)) fun ω => (a ω, c ω) := by
  intro ε hε
  refine dm_tendstoInMeasure_of_le_add (fun n ω => measureReal_nonneg) (fun n ω => ?_)
    (hA ε hε) (hB ε hε)
  refine (measureReal_mono (fun b hb => ?_) (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Prod.dist_eq, lt_max_iff] at hb ⊢
  exact hb

/-! ### Theorem 10.2, second statement -/

/-- An i.i.d. integrable sample is uniformly integrable:
`supᵢ E[‖Yᵢ‖1{‖Yᵢ‖ > M}] ≤ ε` for large `M`. -/
theorem dm_ui_of_randomSample {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → E}
    (hY : RandomSample P Y) (hint : Integrable (Y 0) P) :
    ∀ ε > 0, ∃ M, ∀ i, ∫ ω, {ω | M < ‖Y i ω‖}.indicator (fun ω => ‖Y i ω‖) ω ∂P ≤ ε := by
  set φ : ℝ → E → ℝ := fun M => {y : E | M < ‖y‖}.indicator fun y => ‖y‖ with hφ
  have hφm : ∀ M, Measurable (φ M) := fun M =>
    measurable_norm.indicator (measurableSet_lt measurable_const measurable_norm)
  have heq : ∀ M i ω, {ω | M < ‖Y i ω‖}.indicator (fun ω => ‖Y i ω‖) ω = φ M (Y i ω) := by
    intro M i ω
    simp only [hφ, Set.indicator, Set.mem_ofPred_eq]
  have hid : ∀ M i, ∫ ω, φ M (Y i ω) ∂P = ∫ ω, φ M (Y 0 ω) ∂P := fun M i =>
    ((hY.identDistrib i).comp (hφm M)).integral_eq
  have hdct : Tendsto (fun j : ℕ => ∫ ω, φ j (Y 0 ω) ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun ω => ‖Y 0 ω‖)
      (F := fun (j : ℕ) ω => φ j (Y 0 ω)) (f := fun _ => (0 : ℝ))
      (fun j => ((hφm j).comp (hY.measurable 0)).aestronglyMeasurable) hint.norm
      (fun j => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => tendsto_const_nhds.congr' ?_)
    · simpa using this
    · by_cases hj : (j : ℝ) < ‖Y 0 ω‖ <;> simp [hφ, hj]
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖Y 0 ω‖] with j hj
      have hj' : ¬ ((j : ℝ) < ‖Y 0 ω‖) := not_lt.2 hj
      simp [hφ, hj']
  intro ε hε
  obtain ⟨j, hj⟩ := (hdct.eventually (ge_mem_nhds hε)).exists
  refine ⟨j, fun i => ?_⟩
  rw [integral_congr_ae (ae_of_all _ (heq j i)), hid]
  exact hj

/-- **Theorem 10.2** (Bootstrap WLLN; Hansen, p. 272), second statement: if the `Yᵢ` are i.i.d.
with `E‖Y‖ < ∞` then `Ȳ* →p* μ = E[Y]` (the first statement `Ȳ* − Ȳ →p* 0` is
`theorem_10_2`; the identically distributed case is the one in which `μ = E[Y]` is defined). -/
theorem theorem_10_2_mean {κ : Type*} [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ κ} (hY : RandomSample P Y) (hint : Integrable (Y 0) P) :
    BootTendstoInProb P (fun n ω b => bmean n (fun i : Fin (n + 1) => Y i ω) b)
      fun _ => ∫ ω, Y 0 ω ∂P := by
  have h1 := theorem_10_2 hY.measurable (fun i => ((hY.identDistrib i).integrable_iff).2 hint)
    (dm_ui_of_randomSample hY hint)
  have h2 : TendstoInMeasure P (fun (n : ℕ) ω => smean n (fun i : Fin (n + 1) => Y i ω)) atTop
      fun _ => ∫ ω, Y 0 ω ∂P := by
    refine ((theorem_6_1 hY hint).comp (tendsto_add_atTop_nat 1)).congr_left
      fun n => ae_of_all _ fun ω => ?_
    simp only [Function.comp_apply, clt_smean_eq_sampleMean]
  exact dm_prob_of_sub h1 (theorem_10_1 h2)

/-- The bootstrap WLLN for a real i.i.d. sample with `E|v| < ∞`: `v̄* →p* E v`
(Theorem 10.2 for `κ` a point). -/
theorem dm_wlln_real {P : Measure Ω} [IsProbabilityMeasure P] {v : ℕ → Ω → ℝ}
    (hv : RandomSample P v) (hint : Integrable (v 0) P) :
    BootTendstoInProb P (fun n ω b => bmean n (fun i : Fin (n + 1) => v i ω) b)
      fun _ => ∫ ω, v 0 ω ∂P := by
  set e : ℝ → EuclideanSpace ℝ Unit := fun t => WithLp.toLp 2 fun _ => t with he
  have hec : Continuous e := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)
  have hYs : RandomSample P (fun i ω => e (v i ω)) := hv.comp hec.measurable
  have hYi : Integrable (fun ω => e (v 0 ω)) P := Integrable.of_eval_piLp fun _ => hint
  have h := theorem_10_2_mean hYs hYi
  have hint' : (∫ ω, e (v 0 ω) ∂P) () = ∫ ω, v 0 ω ∂P :=
    eval_integral_piLp (f := fun ω => e (v 0 ω)) (fun _ => hint) ()
  have hd : ∀ n ω b, dist (bmean n (fun i : Fin (n + 1) => e (v i ω)) b) (∫ ω, e (v 0 ω) ∂P) =
      dist (bmean n (fun i : Fin (n + 1) => v i ω) b) (∫ ω, v 0 ω ∂P) := by
    intro n ω b
    rw [EuclideanSpace.dist_eq, Fintype.sum_unique, pb_bmean_apply, hint',
      Real.sqrt_sq dist_nonneg]
  intro ε hε
  refine (h ε hε).congr_left fun n => ae_of_all _ fun ω => ?_
  simp only [hd]

/-! ### The bootstrap delta method -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- `√(n + 1) → ∞`. -/
theorem dm_tendsto_sqrt : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

omit [SecondCountableTopology E] in
/-- **The bootstrap delta method, core form.** Let `μ̂ →p μ`, `√n(μ̂* − μ̂) →d* ν`, and let `g`
have derivative `G` at `μ` in the sense that for every `η > 0` there is `δ > 0` with
`‖g(a) − g(a') − G(a − a')‖ ≤ η(‖a − a'‖ + c‖a' − μ‖)` on the `δ`-ball, where
`√n·c‖μ̂ − μ‖ = O_p(1)`. Then `√n(g(μ̂*) − g(μ̂)) →d* G(ν)`. -/
theorem dm_core {P : Measure Ω} [IsProbabilityMeasure P] {μhat : ℕ → Ω → E} {μ : E}
    (hμ : TendstoInMeasure P μhat atTop fun _ => μ) {c : ℝ}
    (hS : IsOpOne P fun n ω => Real.sqrt ((n : ℝ) + 1) * (c * ‖μhat n ω - μ‖))
    {μstar : ℕ → Ω → BootSpace → E} (hstar : ∀ n ω, Measurable (μstar n ω))
    {ν : Measure E} [IsProbabilityMeasure ν]
    (hZ : BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
      (μstar n ω b - μhat n ω)) ν)
    {g : E → F} (hgm : Measurable g) {G : E →L[ℝ] F}
    (hrem : ∀ η > 0, ∃ δ > 0, ∀ a a', ‖a - μ‖ < δ → ‖a' - μ‖ < δ →
      ‖g a - g a' - G (a - a')‖ ≤ η * (‖a - a'‖ + c * ‖a' - μ‖)) :
    BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
      (g (μstar n ω b) - g (μhat n ω))) (ν.map G) := by
  set r : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ) + 1) with hr
  have hr0 : ∀ n, 0 < r n := fun n => Real.sqrt_pos.2 (by positivity)
  set Z : ℕ → Ω → BootSpace → E := fun n ω b => r n • (μstar n ω b - μhat n ω) with hZdef
  have hZm : ∀ n ω, Measurable (Z n ω) := fun n ω => ((hstar n ω).sub_const _).const_smul _
  have hGZ := pm_continuous_map hZ G.continuous
  refine pm_slutsky (Z := fun n ω b => G (Z n ω b))
    (W := fun n ω b => r n • (g (μstar n ω b) - g (μhat n ω)))
    (fun n ω => G.continuous.measurable.comp (hZm n ω))
    (fun n ω => ((hgm.comp (hstar n ω)).sub_const _).const_smul _) hGZ ?_
  intro ε hε
  rw [tendstoInMeasure_iff_dist]
  intro γ hγ
  rw [ENNReal.tendsto_nhds_zero]
  intro γ' hγ'
  have hγ3 : 0 < γ' / 3 := ENNReal.div_pos hγ'.ne' (by norm_num)
  obtain ⟨K, hK0, hKt⟩ := pm_tight hZm hZ (half_pos hγ)
  obtain ⟨K', hK'⟩ := hS (γ' / 3) hγ3
  set K₁ := max K' 0 with hK₁
  have hK₁0 : 0 ≤ K₁ := le_max_right _ _
  set η := ε / (K + K₁ + 1) with hη
  have hη0 : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hrem'⟩ := hrem η hη0
  have hμ' := tendstoInMeasure_iff_dist.1 hμ (δ / 2) (half_pos hδ)
  have hlarge : ∀ᶠ n : ℕ in atTop, K < r n * (δ / 2) :=
    (dm_tendsto_sqrt.atTop_mul_const (half_pos hδ)).eventually_gt_atTop K
  filter_upwards [hlarge, (ENNReal.tendsto_nhds_zero.1 hKt) _ hγ3, hK',
    (ENNReal.tendsto_nhds_zero.1 hμ') _ hγ3] with n hn h1 h2 h3
  refine le_trans (measure_mono ?_) (le_trans ((measure_union_le _ _).trans
    (add_le_add_left (measure_union_le _ _) _)) (le_trans (add_le_add (add_le_add h1 h2) h3)
    (ENNReal.add_thirds γ').le))
  intro ω hω
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_contra hcon
  rw [not_or, not_or, not_le, not_lt, not_le] at hcon
  obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_dist,
    abs_of_nonneg measureReal_nonneg] at hω c1
  rw [Real.norm_eq_abs] at c2
  rw [dist_eq_norm] at c3
  have hsub : {b | ε < dist (r n • (g (μstar n ω b) - g (μhat n ω))) (G (Z n ω b))} ⊆
      {b | K < ‖Z n ω b‖} := by
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    by_contra hZb
    rw [not_lt] at hZb
    have hZn : ‖Z n ω b‖ = r n * ‖μstar n ω b - μhat n ω‖ := by
      simp only [hZdef, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 n)]
    have e1 : ‖μstar n ω b - μhat n ω‖ < δ / 2 := by
      by_contra hc
      rw [not_lt] at hc
      have := mul_le_mul_of_nonneg_left hc (hr0 n).le
      linarith
    have e3 : ‖μstar n ω b - μ‖ < δ := by
      have := dist_triangle (μstar n ω b) (μhat n ω) μ
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at this
      linarith
    have hb' := hrem' (μstar n ω b) (μhat n ω) e3 (by linarith)
    have hdist : dist (r n • (g (μstar n ω b) - g (μhat n ω))) (G (Z n ω b)) =
        r n * ‖g (μstar n ω b) - g (μhat n ω) - G (μstar n ω b - μhat n ω)‖ := by
      rw [dist_eq_norm, hZdef, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hr0 n)]
    have hc2 : r n * (c * ‖μhat n ω - μ‖) ≤ K₁ := (le_abs_self _).trans (c2.trans (le_max_left _ _))
    have hbound : r n * ‖g (μstar n ω b) - g (μhat n ω) - G (μstar n ω b - μhat n ω)‖ ≤
        η * (K + K₁) := by
      calc r n * ‖g (μstar n ω b) - g (μhat n ω) - G (μstar n ω b - μhat n ω)‖
          ≤ r n * (η * (‖μstar n ω b - μhat n ω‖ + c * ‖μhat n ω - μ‖)) :=
            mul_le_mul_of_nonneg_left hb' (hr0 n).le
        _ = η * (‖Z n ω b‖ + r n * (c * ‖μhat n ω - μ‖)) := by rw [hZn]; ring
        _ ≤ η * (K + K₁) := mul_le_mul_of_nonneg_left (add_le_add hZb hc2) hη0.le
    have hlt : η * (K + K₁) < ε := by
      rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith [hdist ▸ hb]
  have := measureReal_mono hsub (μ := bootMeasure)
  linarith

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F] in
/-- The remainder bound of `dm_core` from strict differentiability at `μ` (`c = 0`). -/
theorem dm_strict_remainder {g : E → F} {G : E →L[ℝ] F} {μ : E} (hg : HasStrictFDerivAt g G μ) :
    ∀ η > 0, ∃ δ > 0, ∀ a a', ‖a - μ‖ < δ → ‖a' - μ‖ < δ →
      ‖g a - g a' - G (a - a')‖ ≤ η * (‖a - a'‖ + 0 * ‖a' - μ‖) := by
  intro η hη
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hg.isLittleO.def hη)
  refine ⟨δ, hδ, fun a a' ha ha' => ?_⟩
  have h := @hball (a, a') (by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨ha, ha'⟩)
  simpa using h

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F] in
/-- The remainder bound of `dm_core` from differentiability at `μ` alone (`c = 2`):
`g(a) − g(a') − G(a − a') = ρ(a) − ρ(a')` with `ρ(a) = g(a) − g(μ) − G(a − μ) = o(‖a − μ‖)`. -/
theorem dm_root_n_remainder {g : E → F} {G : E →L[ℝ] F} {μ : E} (hg : HasFDerivAt g G μ) :
    ∀ η > 0, ∃ δ > 0, ∀ a a', ‖a - μ‖ < δ → ‖a' - μ‖ < δ →
      ‖g a - g a' - G (a - a')‖ ≤ η * (‖a - a'‖ + 2 * ‖a' - μ‖) := by
  intro η hη
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hg.isLittleO.def hη)
  refine ⟨δ, hδ, fun a a' ha ha' => ?_⟩
  have h1 := @hball a (by rw [dist_eq_norm]; exact ha)
  have h2 := @hball a' (by rw [dist_eq_norm]; exact ha')
  have he : g a - g a' - G (a - a') =
      (g a - g μ - G (a - μ)) - (g a' - g μ - G (a' - μ)) := by
    rw [show a - a' = (a - μ) - (a' - μ) by abel, map_sub]
    abel
  have ht : ‖a - μ‖ ≤ ‖a - a'‖ + ‖a' - μ‖ := by
    have := dist_triangle a a' μ
    rwa [dist_eq_norm, dist_eq_norm, dist_eq_norm] at this
  rw [he]
  calc ‖(g a - g μ - G (a - μ)) - (g a' - g μ - G (a' - μ))‖
      ≤ ‖g a - g μ - G (a - μ)‖ + ‖g a' - g μ - G (a' - μ)‖ := norm_sub_le _ _
    _ ≤ η * ‖a - μ‖ + η * ‖a' - μ‖ := add_le_add h1 h2
    _ ≤ η * (‖a - a'‖ + 2 * ‖a' - μ‖) := by nlinarith

omit [SecondCountableTopology E] in
/-- **Theorem 10.6** (Bootstrap delta method; Hansen, p. 273): if `μ̂ →p μ`,
`√n(μ̂* − μ̂) →d* ξ ~ ν` and `g` is continuously differentiable in a neighbourhood of `μ`, then
`√n(g(μ̂*) − g(μ̂)) →d* G'ξ`, `G' = Dg(μ)`. (Exercise 10.7.) -/
theorem theorem_10_6 {P : Measure Ω} [IsProbabilityMeasure P] {μhat : ℕ → Ω → E} {μ : E}
    (hμ : TendstoInMeasure P μhat atTop fun _ => μ)
    {μstar : ℕ → Ω → BootSpace → E} (hstar : ∀ n ω, Measurable (μstar n ω))
    {ν : Measure E} [IsProbabilityMeasure ν]
    (hZ : BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
      (μstar n ω b - μhat n ω)) ν)
    {g : E → F} (hgm : Measurable g) (hg : ContDiffAt ℝ 1 g μ) :
    BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
      (g (μstar n ω b) - g (μhat n ω))) (ν.map (fderiv ℝ g μ)) := by
  have hS : IsOpOne P fun n ω => Real.sqrt ((n : ℝ) + 1) * (0 * ‖μhat n ω - μ‖) :=
    fun ε _ => ⟨0, Eventually.of_forall fun n => by simp⟩
  exact dm_core hμ hS hstar hZ hgm
    (dm_strict_remainder (hg.hasStrictFDerivAt one_ne_zero))

/-- **Theorem 10.6**, the normal case (Hansen, p. 273): if `ξ ~ N(0, V)` then
`√n(g(μ̂*) − g(μ̂)) →d* N(0, G'VG)`, for `g` between Euclidean spaces with derivative matrix
`G'` (`Gt`). -/
theorem theorem_10_6_gaussian {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μhat : ℕ → Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι}
    (hμ : TendstoInMeasure P μhat atTop fun _ => μ)
    {μstar : ℕ → Ω → BootSpace → EuclideanSpace ℝ ι} (hstar : ∀ n ω, Measurable (μstar n ω))
    {V : Matrix ι ι ℝ} (hV : V.PosSemidef)
    (hZ : BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
      (μstar n ω b - μhat n ω)) (multivariateGaussian 0 V))
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hgm : Measurable g)
    (hg : ContDiffAt ℝ 1 g μ) {Gt : Matrix κ ι ℝ} (hG : ∀ v, fderiv ℝ g μ v = mulVecE Gt v) :
    BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
      (g (μstar n ω b) - g (μhat n ω))) (multivariateGaussian 0 (Gt * V * Gt.transpose)) := by
  have h := theorem_10_6 hμ hstar hZ hgm hg
  have he : ⇑(fderiv ℝ g μ) = mulVecE Gt := funext hG
  rw [he, slutsky_map_multivariateGaussian_mulVecE Gt hV] at h
  exact h

/-- A bootstrap mean of a function of the sample is measurable in the draw. -/
theorem dm_measurable_bmean {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] (n : ℕ) (y : Fin (n + 1) → G) :
    Measurable (bmean n y) :=
  boot_measurable_of_row n (fun J => ((n : ℝ) + 1)⁻¹ • ∑ k, y (J k)) fun _ => rfl

/-- **Theorem 10.7** (Hansen, p. 273): the smooth function model. If the `Yᵢ` are i.i.d.,
`E‖h(Y)‖² < ∞`, `μ = E h(Y)` and `g` is continuously differentiable near `μ` with derivative
matrix `G'` at `μ`, then for `θ̂ = g(μ̂)` and `θ̂* = g(μ̂*)`, `√n(θ̂* − θ̂) →d* N(0, G'VG)`,
`V = var[h(Y)]`. (Exercise 10.8.) -/
theorem theorem_10_7 {T : Type*} [MeasurableSpace T] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → T}
    (hY : RandomSample P Y) {h : T → EuclideanSpace ℝ ι} (hh : Measurable h)
    (hL : MemLp (fun ω => h (Y 0 ω)) 2 P) {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hgm : Measurable g) (hg : ContDiffAt ℝ 1 g (∫ ω, h (Y 0 ω) ∂P)) {Gt : Matrix κ ι ℝ}
    (hG : ∀ v, fderiv ℝ g (∫ ω, h (Y 0 ω) ∂P) v = mulVecE Gt v) :
    BootTendstoInDistr P (fun n ω b => Real.sqrt ((n : ℝ) + 1) •
        (g (bmean n (fun i : Fin (n + 1) => h (Y i ω)) b) -
          g (smean n (fun i : Fin (n + 1) => h (Y i ω)))))
      (multivariateGaussian 0 (Gt * covMat P (fun ω => h (Y 0 ω)) * Gt.transpose)) := by
  classical
  have hY' := hY.comp hh
  have hclt := theorem_10_4 hY' hL
  have hμ : TendstoInMeasure P (fun (n : ℕ) ω => smean n (fun i : Fin (n + 1) => h (Y i ω)))
      atTop fun _ => ∫ ω, h (Y 0 ω) ∂P := by
    refine ((theorem_6_1 hY' (hL.integrable one_le_two)).comp
      (tendsto_add_atTop_nat 1)).congr_left fun n => ae_of_all _ fun ω => ?_
    simp only [Function.comp_apply]
    exact (clt_smean_eq_sampleMean (fun i ω => h (Y i ω)) n ω).symm
  exact theorem_10_6_gaussian hμ (fun n ω => dm_measurable_bmean n _)
    (clt_covMat_posSemidef hL) hclt hgm hg hG

/-! ### Theorem 10.8 -/

/-- A finite sum of nonnegative sequences converging in probability to `0` converges to `0`. -/
theorem dm_tendstoInMeasure_sum {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → ℕ → Ω → ℝ} (h0 : ∀ i n ω, 0 ≤ f i n ω)
    (h : ∀ i ∈ s, TendstoInMeasure P (f i) atTop fun _ => 0) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, f i n ω) atTop fun _ => 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simp [not_le.2 hε]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact dm_tendstoInMeasure_of_le_add
      (fun n ω => add_nonneg (h0 a n ω) (Finset.sum_nonneg fun i _ => h0 i n ω))
      (fun n ω => le_rfl) (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Convergence in bootstrap probability of a finite family is coordinatewise convergence. -/
theorem dm_prob_pi {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, PseudoMetricSpace (β i)]
    {P : Measure Ω} {A : ℕ → Ω → BootSpace → ∀ i, β i} {a : Ω → ∀ i, β i}
    (h : ∀ i, BootTendstoInProb P (fun n ω b => A n ω b i) fun ω => a ω i) :
    BootTendstoInProb P A a := by
  intro ε hε
  refine cons_tendstoInMeasure_of_le (fun n ω => measureReal_nonneg) (fun n ω => ?_)
    (dm_tendstoInMeasure_sum Finset.univ (fun i n ω => measureReal_nonneg)
      fun i _ => h i ε hε)
  refine (measureReal_mono (fun b hb => ?_) (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le Finset.univ _)
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hb ⊢
  by_contra hcon
  push Not at hcon
  exact absurd ((dist_pi_le_iff hε.le).2 hcon) (not_le.2 hb)

/-- **Theorem 10.8** (Hansen, p. 274): in the smooth function model, the bootstrap plug-in
variance `V̂*_θ = Ĝ*'V̂*Ĝ*`, `Ĝ* = G(μ̂*)`, `V̂* = n⁻¹ Σ (h(Y*ᵢ) − μ̂*)(h(Y*ᵢ) − μ̂*)'`, satisfies
`V̂*_θ →p* V_θ = G'VG`. Only continuity of the derivative matrix `G(·)` (`Gt`) at `μ` and
`E‖h(Y)‖² < ∞` are used. (Exercise 10.9.) -/
theorem theorem_10_8 {T : Type*} [MeasurableSpace T] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → T} (hY : RandomSample P Y)
    {h : T → EuclideanSpace ℝ ι} (hh : Measurable h) (hL : MemLp (fun ω => h (Y 0 ω)) 2 P)
    {Gt : EuclideanSpace ℝ ι → Matrix κ ι ℝ}
    (hG : ∀ a i, ContinuousAt (fun z => Gt z a i) (∫ ω, h (Y 0 ω) ∂P)) :
    BootTendstoInProb P (fun n ω b => (fun a c =>
        (Gt (bmean n (fun i : Fin (n + 1) => h (Y i ω)) b) *
          scov n (fun k => h (Y (bootIdx n k b) ω)) *
          (Gt (bmean n (fun i : Fin (n + 1) => h (Y i ω)) b)).transpose) a c : κ → κ → ℝ))
      fun _ => fun a c => (Gt (∫ ω, h (Y 0 ω) ∂P) * covMat P (fun ω => h (Y 0 ω)) *
        (Gt (∫ ω, h (Y 0 ω) ∂P)).transpose) a c := by
  set μ := ∫ ω, h (Y 0 ω) ∂P with hμdef
  have hY' := hY.comp hh
  have hcoord : ∀ a, Measurable fun y : EuclideanSpace ℝ ι => y a := fun a =>
    ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hm1 := theorem_10_2_mean hY' (hL.integrable one_le_two)
  have hm2 : BootTendstoInProb P (fun n ω b => (fun a c =>
      bmean n (fun i : Fin (n + 1) => h (Y i ω) a * h (Y i ω) c) b : ι → ι → ℝ))
      fun _ => fun a c => ∫ ω, h (Y 0 ω) a * h (Y 0 ω) c ∂P :=
    dm_prob_pi fun a => dm_prob_pi fun c =>
      dm_wlln_real (v := fun i ω => h (Y i ω) a * h (Y i ω) c)
        (hY'.comp ((hcoord a).mul (hcoord c)))
        ((lln_memLp_two_coord hL a).integrable_mul (lln_memLp_two_coord hL c))
  have hpair := dm_prob_prod hm1 hm2
  set Φ : EuclideanSpace ℝ ι × (ι → ι → ℝ) → (κ → κ → ℝ) := fun p => fun a c =>
    (Gt p.1 * Matrix.of (fun i j => p.2 i j - p.1 i * p.1 j) * (Gt p.1).transpose) a c
    with hΦ
  have hcoordc : ∀ i, Continuous fun z : EuclideanSpace ℝ ι => z i := fun i =>
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have hΦc : ContinuousAt Φ (μ, fun a c => ∫ ω, h (Y 0 ω) a * h (Y 0 ω) c ∂P) := by
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun c => ?_
    simp only [hΦ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hGa : ∀ a i, ContinuousAt (fun p : EuclideanSpace ℝ ι × (ι → ι → ℝ) => Gt p.1 a i)
        (μ, fun a c => ∫ ω, h (Y 0 ω) a * h (Y 0 ω) c ∂P) := fun a i =>
      (hG a i).comp_of_eq continuousAt_fst rfl
    refine tendsto_finsetSum _ fun j _ => ((tendsto_finsetSum _ fun i _ => ?_).mul
      (hGa c j))
    refine (hGa a i).mul ?_
    have h1 : Continuous fun p : EuclideanSpace ℝ ι × (ι → ι → ℝ) => p.2 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    have h2 : Continuous fun p : EuclideanSpace ℝ ι × (ι → ι → ℝ) => p.1 i * p.1 j :=
      ((hcoordc i).comp continuous_fst).mul ((hcoordc j).comp continuous_fst)
    exact (h1.sub h2).continuousAt
  have key := theorem_10_3 hpair hΦc
  have hlim : Φ (μ, fun a c => ∫ ω, h (Y 0 ω) a * h (Y 0 ω) c ∂P) =
      fun a c => (Gt μ * covMat P (fun ω => h (Y 0 ω)) * (Gt μ).transpose) a c := by
    have hcov : covMat P (fun ω => h (Y 0 ω)) =
        Matrix.of (fun i j => (∫ ω, h (Y 0 ω) i * h (Y 0 ω) j ∂P) - μ i * μ j) := by
      ext i j
      have hint : ∀ l, Integrable (fun ω => h (Y 0 ω) l) P := fun l =>
        (lln_memLp_two_coord hL l).integrable one_le_two
      rw [clt_covMat_apply hL i j, Matrix.of_apply, hμdef,
        eval_integral_piLp (f := fun ω => h (Y 0 ω)) hint i,
        eval_integral_piLp (f := fun ω => h (Y 0 ω)) hint j]
    rw [hcov]
  rw [hlim] at key
  have hs : ∀ n ω b, Matrix.of (fun i j =>
      bmean n (fun l : Fin (n + 1) => h (Y l ω) i * h (Y l ω) j) b -
        bmean n (fun l : Fin (n + 1) => h (Y l ω)) b i *
          bmean n (fun l : Fin (n + 1) => h (Y l ω)) b j) =
      scov n (fun k => h (Y (bootIdx n k b) ω)) := by
    intro n ω b
    ext i j
    rw [Matrix.of_apply, clt_scov_apply, pb_bmean_apply, pb_bmean_apply]
    rfl
  simp only [hΦ, hs] at key
  exact key

end Hansen.Resampling
