/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANResampling.Delta

/-!
# Consistency of the bootstrap estimate of variance (Hansen §§10.13–10.14, pp. 274–276)

* `BootUnifSqIntegrable`: `‖Z*ₙ‖²` is uniformly integrable in bootstrap probability,
  `P[E*[‖Z*ₙ‖²1{‖Z*ₙ‖² > M}] ≥ ε] → 0` for large `M`; bounded statistics satisfy it
  (`var_unifSq_of_bounded`).
* `var_moment`: if `Z*ₙ →d* ξ`, `‖Z*ₙ‖²` is uniformly integrable and `E‖ξ‖² < ∞`, then
  `E* φ(Z*ₙ) →p E φ(ξ)` for every continuous `φ` with `|φ(z)| ≤ C(1 + ‖z‖²)` (truncation and
  Definition 10.2).
* **Theorem 10.9** (`theorem_10_9`): `var*[Z*ₙ] →p var[ξ]`; and, as `B → ∞`, the sample
  variance of `B` independent bootstrap replications converges to `var*[Z*ₙ]`
  (`theorem_10_9_B`, divisor `B` for Hansen's `B − 1`).
* **Theorem 10.11** (`theorem_10_11`): the same for the trimmed statistic, which is bounded.
* `var_instance`: the hypotheses of Theorem 10.9 are jointly satisfiable.
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, Theorem 10.9, p. 275: `‖Z*ₙ‖²` is *uniformly integrable* (in bootstrap probability):
for every `ε > 0` there is `M` with `P[E*[‖Z*ₙ‖²1{‖Z*ₙ‖² > M}] ≥ ε] → 0`. -/
def BootUnifSqIntegrable {E : Type*} [NormedAddCommGroup E] (P : Measure Ω)
    (Z : ℕ → Ω → BootSpace → E) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, Tendsto (fun n => P {ω | ε ≤ ∫ b, {b | M < ‖Z n ω b‖ ^ 2}.indicator
    (fun b => ‖Z n ω b‖ ^ 2) b ∂bootMeasure}) atTop (𝓝 0)

/-- A bounded bootstrap statistic is uniformly square integrable. -/
theorem var_unifSq_of_bounded {E : Type*} [NormedAddCommGroup E] {P : Measure Ω}
    {Z : ℕ → Ω → BootSpace → E} {C : ℝ} (hC : ∀ n ω b, ‖Z n ω b‖ ≤ C) :
    BootUnifSqIntegrable P Z := by
  intro ε hε
  refine ⟨C ^ 2, tendsto_const_nhds.congr fun n => ?_⟩
  symm
  convert measure_empty (μ := P)
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  have h0 : ∀ b, {b | C ^ 2 < ‖Z n ω b‖ ^ 2}.indicator (fun b => ‖Z n ω b‖ ^ 2) b = 0 := by
    intro b
    refine Set.indicator_of_notMem (fun hb => ?_) _
    simp only [Set.mem_ofPred_eq] at hb
    have h1 := hC n ω b
    have h2 : 0 ≤ ‖Z n ω b‖ := norm_nonneg _
    nlinarith
  simp only [h0, integral_zero]
  exact hε

/-- Clamping to `[−T, T]` moves a number by at most its absolute value. -/
theorem var_abs_sub_clamp {T t : ℝ} (hT : 0 ≤ T) : |t - max (-T) (min T t)| ≤ |t| := by
  rcases le_or_gt t T with h1 | h1
  · rw [min_eq_right h1]
    rcases le_or_gt (-T) t with h2 | h2
    · rw [max_eq_right h2, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left h2.le, abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
  · rw [min_eq_left h1.le, max_eq_right (by linarith), abs_of_pos (by linarith),
      abs_of_pos (by linarith)]
    linarith

/-- **Moment convergence under uniform square integrability.** If `Z*ₙ →d* ν`, `‖Z*ₙ‖²` is
uniformly integrable, `E‖ξ‖² < ∞`, and `φ` is continuous with `|φ(z)| ≤ C(1 + ‖z‖²)`, then
`E* φ(Z*ₙ) →p ∫ φ dν`. -/
theorem var_moment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure Ω} {Z : ℕ → Ω → BootSpace → E}
    (hZm : ∀ n ω, Measurable (Z n ω))
    (hZi : ∀ n ω, Integrable (fun b => ‖Z n ω b‖ ^ 2) bootMeasure) {ν : Measure E}
    [IsProbabilityMeasure ν] (hν : Integrable (fun x => ‖x‖ ^ 2) ν)
    (hZ : BootTendstoInDistr P Z ν) (hUI : BootUnifSqIntegrable P Z) {φ : E → ℝ}
    (hφ : Continuous φ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, |φ z| ≤ C * (1 + ‖z‖ ^ 2)) :
    TendstoInMeasure P (fun n ω => ∫ b, φ (Z n ω b) ∂bootMeasure) atTop
      (fun _ => ∫ x, φ x ∂ν) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  set ε' := ε / (8 * (C + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨M₁, hM₁⟩ := hUI ε' hε'0
  have hsq : Measurable fun x : E => ‖x‖ ^ 2 := (continuous_norm.pow 2).measurable
  have htail : Tendsto (fun j : ℕ => ∫ x, {x : E | (j : ℝ) < ‖x‖ ^ 2}.indicator
      (fun x => ‖x‖ ^ 2) x ∂ν) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun x : E => ‖x‖ ^ 2)
      (F := fun (j : ℕ) x => {x : E | (j : ℝ) < ‖x‖ ^ 2}.indicator (fun x => ‖x‖ ^ 2) x)
      (f := fun _ => (0 : ℝ))
      (fun j => (hsq.indicator (measurableSet_lt measurable_const hsq)).aestronglyMeasurable)
      hν (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => tendsto_const_nhds.congr' ?_)
    · simpa using this
    · by_cases hj : (j : ℝ) < ‖x‖ ^ 2 <;> simp [hj]
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (‖x‖ ^ 2)] with j hj
      have hj' : ¬ ((j : ℝ) < ‖x‖ ^ 2) := not_lt.2 hj
      simp [hj']
  obtain ⟨j, hj⟩ := (htail.eventually (ge_mem_nhds hε'0)).exists
  set K := max (max M₁ j) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKM : M₁ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKj : (j : ℝ) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  set T := C * (1 + K) with hT
  have hT0 : 0 ≤ T := by positivity
  set F : BoundedContinuousFunction E ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun z => max (-T) (min T (φ z)),
      continuous_const.max (continuous_const.min hφ)⟩ (2 * T) fun x y => by
        change dist (max (-T) (min T (φ x))) (max (-T) (min T (φ y))) ≤ 2 * T
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [le_max_left (-T) (min T (φ x)), le_max_left (-T) (min T (φ y)),
          max_le (neg_le_self hT0) (min_le_left T (φ x)),
          max_le (neg_le_self hT0) (min_le_left T (φ y))] with hF
  have hFz : ∀ z, F z = max (-T) (min T (φ z)) := fun z => rfl
  have hpt : ∀ z, |φ z - F z| ≤ 2 * C * {z : E | K < ‖z‖ ^ 2}.indicator (fun z => ‖z‖ ^ 2) z := by
    intro z
    rw [hFz]
    have hbz := abs_le.1 (hb z)
    by_cases hz : K < ‖z‖ ^ 2
    · rw [Set.indicator_of_mem (show z ∈ {z : E | K < ‖z‖ ^ 2} from hz)]
      have hcz : C * (1 + ‖z‖ ^ 2) ≤ 2 * C * ‖z‖ ^ 2 := by nlinarith
      exact (var_abs_sub_clamp hT0).trans ((hb z).trans hcz)
    · rw [Set.indicator_of_notMem (show z ∉ {z : E | K < ‖z‖ ^ 2} from hz), mul_zero]
      have hle : |φ z| ≤ T :=
        (hb z).trans (mul_le_mul_of_nonneg_left (by linarith [not_lt.1 hz]) hC)
      rw [min_eq_right (abs_le.1 hle).2, max_eq_right (abs_le.1 hle).1, sub_self, abs_zero]
  have hFb : ∀ z, |F z| ≤ T := fun z => by
    rw [hFz, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_le_self hT0) (min_le_left _ _)⟩
  -- the limit side
  have hgν : Integrable (fun x => C * (1 + ‖x‖ ^ 2)) ν :=
    ((integrable_const C).add (hν.const_mul C)).congr
      (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
  have hφν : Integrable φ ν :=
    Integrable.mono' hgν hφ.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hFν : Integrable F ν := Integrable.of_bound F.continuous.aestronglyMeasurable T
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hFb x)
  have hIν : ∀ L : ℝ, Integrable ({x : E | L < ‖x‖ ^ 2}.indicator fun x => ‖x‖ ^ 2) ν := fun L =>
    hν.indicator (measurableSet_lt measurable_const hsq)
  have hν1 : |∫ x, φ x ∂ν - ∫ x, F x ∂ν| ≤ 2 * C * ε' := by
    rw [← integral_sub hφν hFν]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ x, |φ x - F x| ∂ν
        ≤ ∫ x, 2 * C * {z : E | K < ‖z‖ ^ 2}.indicator (fun z => ‖z‖ ^ 2) x ∂ν :=
          integral_mono (hφν.sub hFν).abs ((hIν K).const_mul _) hpt
      _ = 2 * C * ∫ x, {z : E | K < ‖z‖ ^ 2}.indicator (fun z => ‖z‖ ^ 2) x ∂ν :=
          integral_const_mul _ _
      _ ≤ 2 * C * ε' := by
          refine mul_le_mul_of_nonneg_left ((integral_mono (hIν K) (hIν j) fun x => ?_).trans hj)
            (by positivity)
          by_cases hx : K < ‖x‖ ^ 2
          · rw [Set.indicator_of_mem (show x ∈ {z : E | K < ‖z‖ ^ 2} from hx),
              Set.indicator_of_mem (show x ∈ {z : E | (j : ℝ) < ‖z‖ ^ 2} by
                simp only [Set.mem_ofPred_eq]; linarith)]
          · rw [Set.indicator_of_notMem (show x ∉ {z : E | K < ‖z‖ ^ 2} from hx)]
            exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hCε : 2 * C * ε' ≤ ε / 4 := by
    rw [hε', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hA := tendstoInMeasure_iff_dist.1 (hZ F) (ε / 2) (half_pos hε)
  have hAB := hA.add hM₁
  rw [add_zero] at hAB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAB (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
  have hIb : ∀ L : ℝ, Integrable (fun b => {b | L < ‖Z n ω b‖ ^ 2}.indicator
      (fun b => ‖Z n ω b‖ ^ 2) b) bootMeasure := fun L =>
    (hZi n ω).indicator (measurableSet_lt measurable_const (hsq.comp (hZm n ω)))
  have hgb : Integrable (fun b => C * (1 + ‖Z n ω b‖ ^ 2)) bootMeasure :=
    ((integrable_const C).add ((hZi n ω).const_mul C)).congr
      (ae_of_all _ fun b => by simp only [Pi.add_apply]; ring)
  have hφb : Integrable (fun b => φ (Z n ω b)) bootMeasure :=
    Integrable.mono' hgb (hφ.measurable.comp (hZm n ω)).aestronglyMeasurable
      (ae_of_all _ fun b => by rw [Real.norm_eq_abs]; exact hb _)
  have hFb' : Integrable (fun b => F (Z n ω b)) bootMeasure :=
    pm_integrable (hZm n ω) F.continuous.measurable hFb
  have hboot : |∫ b, φ (Z n ω b) ∂bootMeasure - ∫ b, F (Z n ω b) ∂bootMeasure| ≤
      2 * C * ∫ b, {b | M₁ < ‖Z n ω b‖ ^ 2}.indicator (fun b => ‖Z n ω b‖ ^ 2) b
        ∂bootMeasure := by
    rw [← integral_sub hφb hFb', ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hφb.sub hFb').abs
      ((hIb M₁).const_mul _) fun b => (hpt (Z n ω b)).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hx : K < ‖Z n ω b‖ ^ 2
    · rw [Set.indicator_of_mem (show Z n ω b ∈ {z : E | K < ‖z‖ ^ 2} from hx),
        Set.indicator_of_mem (show b ∈ {b | M₁ < ‖Z n ω b‖ ^ 2} by
          simp only [Set.mem_ofPred_eq]; linarith)]
    · rw [Set.indicator_of_notMem (show Z n ω b ∉ {z : E | K < ‖z‖ ^ 2} from hx)]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  set I := ∫ b, {b | M₁ < ‖Z n ω b‖ ^ 2}.indicator (fun b => ‖Z n ω b‖ ^ 2) b ∂bootMeasure
  have hI0 : 0 ≤ I := integral_nonneg fun b => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  have h1 : 2 * C * I < ε / 4 := by
    have : 2 * C * I ≤ 2 * (C + 1) * I := mul_le_mul_of_nonneg_right (by linarith) hI0
    have h2 : 2 * (C + 1) * I < 2 * (C + 1) * ε' :=
      mul_lt_mul_of_pos_left hcon.2 (by positivity)
    have h3 : 2 * (C + 1) * ε' = ε / 4 := by rw [hε']; field_simp; ring
    linarith
  rw [abs_le] at hboot hν1
  rw [abs_lt] at hcon
  rw [le_abs] at hω
  rcases hω with hω | hω <;>
    linarith [hboot.1, hboot.2, hν1.1, hν1.2, hcon.1.1, hcon.1.2]

/-- **Theorem 10.9** (Hansen, p. 275), `n → ∞`: if `Z*ₙ →d* ξ` (10.16), `‖Z*ₙ‖²` is uniformly
integrable and `E‖ξ‖² < ∞`, then the bootstrap variance `var*[Z*ₙ] = E*[Z*Z*'] − E*Z* E*Z*'`
converges in probability to `V = var[ξ]`. (Since `var*[Z*ₙ]` is a statistic of the sample,
`→p*` is `→p`, Theorem 10.1.) -/
theorem theorem_10_9 {κ : Type*} [Fintype κ] {P : Measure Ω}
    {Z : ℕ → Ω → BootSpace → EuclideanSpace ℝ κ} (hZm : ∀ n ω, Measurable (Z n ω))
    (hZi : ∀ n ω, Integrable (fun b => ‖Z n ω b‖ ^ 2) bootMeasure)
    {ν : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure ν]
    (hν : Integrable (fun x => ‖x‖ ^ 2) ν) (hZ : BootTendstoInDistr P Z ν)
    (hUI : BootUnifSqIntegrable P Z) :
    TendstoInMeasure P (fun n ω => (fun a c => (∫ b, Z n ω b a * Z n ω b c ∂bootMeasure) -
        (∫ b, Z n ω b a ∂bootMeasure) * ∫ b, Z n ω b c ∂bootMeasure : κ → κ → ℝ)) atTop
      (fun _ => fun a c => (∫ x, x a * x c ∂ν) - (∫ x, x a ∂ν) * ∫ x, x c ∂ν) := by
  have hcoord : ∀ a, Continuous fun z : EuclideanSpace ℝ κ => z a := fun a =>
    (continuous_apply a).comp (PiLp.continuous_ofLp 2 _)
  have hca : ∀ a (z : EuclideanSpace ℝ κ), |z a| ≤ 1 * (1 + ‖z‖ ^ 2) := fun a z => by
    have h1 : |z a| ≤ ‖z‖ := by
      have := PiLp.norm_apply_le z a
      rwa [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg z]
  have hcac : ∀ a c (z : EuclideanSpace ℝ κ), |z a * z c| ≤ 1 * (1 + ‖z‖ ^ 2) := fun a c z => by
    have h1 : |z a| ≤ ‖z‖ := by
      have := PiLp.norm_apply_le z a
      rwa [Real.norm_eq_abs] at this
    have h2 : |z c| ≤ ‖z‖ := by
      have := PiLp.norm_apply_le z c
      rwa [Real.norm_eq_abs] at this
    rw [abs_mul]
    nlinarith [abs_nonneg (z a), abs_nonneg (z c)]
  have hm1 : ∀ a, TendstoInMeasure P (fun n ω => ∫ b, Z n ω b a ∂bootMeasure) atTop
      (fun _ => ∫ x, x a ∂ν) := fun a =>
    var_moment (φ := fun z : EuclideanSpace ℝ κ => z a) hZm hZi hν hZ hUI (hcoord a) zero_le_one
      (hca a)
  have hm2 : ∀ a c, TendstoInMeasure P (fun n ω => ∫ b, Z n ω b a * Z n ω b c ∂bootMeasure)
      atTop (fun _ => ∫ x, x a * x c ∂ν) := fun a c =>
    var_moment (φ := fun z : EuclideanSpace ℝ κ => z a * z c) hZm hZi hν hZ hUI
      ((hcoord a).mul (hcoord c)) zero_le_one (hcac a c)
  refine modes_tendstoInMeasure_pi_iff.2 fun a => modes_tendstoInMeasure_pi_iff.2 fun c => ?_
  have hg : Continuous fun p : ℝ × ℝ × ℝ => p.1 - p.2.1 * p.2.2 :=
    continuous_fst.sub ((continuous_fst.comp continuous_snd).mul
      (continuous_snd.comp continuous_snd))
  have hp := pb_tendstoInMeasure_prodMk (hm1 a) (hm1 c)
  have key : TendstoInMeasure P (fun n ω => (∫ b, Z n ω b a * Z n ω b c ∂bootMeasure) -
      (∫ b, Z n ω b a ∂bootMeasure) * ∫ b, Z n ω b c ∂bootMeasure) atTop
      (fun _ => (∫ x, x a * x c ∂ν) - (∫ x, x a ∂ν) * ∫ x, x c ∂ν) :=
    theorem_6_6_pair (g := fun p : ℝ × ℝ × ℝ => p.1 - p.2.1 * p.2.2) (hm2 a c) hp
      hg.continuousAt
  exact key

/-- **Theorem 10.9** (Hansen, p. 275), `B → ∞`: if `Z*(1), Z*(2), …` are independent draws from
the bootstrap distribution of `Z*ₙ` (any i.i.d. sample with finite second moments), the sample
variance of the first `B` draws converges to `var*[Z*ₙ]` (almost surely, hence in probability;
the divisor `B` replaces Hansen's `B − 1`, an asymptotically negligible change). -/
theorem theorem_10_9_B {κ : Type*} [Fintype κ] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {W : ℕ → Ω' → EuclideanSpace ℝ κ}
    (hW : RandomSample Q W) (hL : MemLp (W 0) 2 Q) :
    (∀ᵐ ω ∂Q, Tendsto (fun B => scov B (fun i : Fin (B + 1) => W i ω)) atTop
      (𝓝 (covMat Q (W 0)))) ∧
      ∀ a c, TendstoInMeasure Q (fun B ω => scov B (fun i : Fin (B + 1) => W i ω) a c) atTop
        (fun _ => covMat Q (W 0) a c) := by
  have h := clt_ae_scov hW hL
  refine ⟨h, fun a c => tendstoInMeasure_of_tendsto_ae (fun B => ?_) ?_⟩
  · have hc1 : ∀ (d : κ) (i : Fin (B + 1)),
        Continuous fun w : Fin (B + 1) → EuclideanSpace ℝ κ => w i d := fun d i =>
      ((continuous_apply d).comp (PiLp.continuous_ofLp 2 _)).comp (continuous_apply i)
    have hcont : Continuous fun w : Fin (B + 1) → EuclideanSpace ℝ κ => scov B w a c := by
      simp only [clt_scov_apply, smean, smul_eq_mul]
      exact (continuous_const.mul (continuous_finsetSum _ fun i _ => (hc1 a i).mul (hc1 c i))).sub
        ((continuous_const.mul (continuous_finsetSum _ fun i _ => hc1 a i)).mul
          (continuous_const.mul (continuous_finsetSum _ fun i _ => hc1 c i)))
    exact (hcont.measurable.comp (measurable_pi_iff.2 fun i =>
      hW.measurable i)).aestronglyMeasurable
  · filter_upwards [h] with ω hω
    exact (continuous_apply c |>.comp (continuous_apply a)).continuousAt.tendsto.comp hω

/-- **Theorem 10.11** (Hansen, p. 276): the trimmed bootstrap statistic
`Z** = Z*1{‖Z*‖ ≤ τ}` is bounded, so the sample variance of `B` independent trimmed bootstrap
replications converges to `var*[Z**ₙ]` as `B → ∞`. -/
theorem theorem_10_11 {κ : Type*} [Fintype κ] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {V : ℕ → Ω' → EuclideanSpace ℝ κ}
    (hV : RandomSample Q V) (τ : ℝ) :
    ∀ᵐ ω ∂Q, Tendsto (fun B => scov B (fun i : Fin (B + 1) =>
        {y : EuclideanSpace ℝ κ | ‖y‖ ≤ τ}.indicator id (V i ω))) atTop
      (𝓝 (covMat Q (fun ω => {y : EuclideanSpace ℝ κ | ‖y‖ ≤ τ}.indicator id (V 0 ω)))) := by
  set t : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ := {y | ‖y‖ ≤ τ}.indicator id with ht
  have htm : Measurable t :=
    measurable_id.indicator (measurableSet_le measurable_norm measurable_const)
  have hW := hV.comp htm
  have hb : ∀ y, ‖t y‖ ≤ max τ 0 := fun y => by
    by_cases hy : y ∈ {y : EuclideanSpace ℝ κ | ‖y‖ ≤ τ}
    · rw [ht, Set.indicator_of_mem hy]
      exact hy.trans (le_max_left _ _)
    · rw [ht, Set.indicator_of_notMem hy, norm_zero]
      exact le_max_right _ _
  have hL : MemLp (fun ω => t (V 0 ω)) 2 Q :=
    MemLp.of_bound (htm.comp (hV.measurable 0)).aestronglyMeasurable (max τ 0)
      (ae_of_all _ fun ω => hb _)
  exact (theorem_10_9_B hW hL).1

/-- The hypotheses of Theorem 10.9 are jointly satisfiable: the degenerate statistic `Z* = 0`
converges in bootstrap distribution to `δ₀`, is uniformly square integrable, and `δ₀` has a
finite second moment. -/
theorem var_instance {κ : Type*} [Fintype κ] (P : Measure Ω) :
    BootTendstoInDistr P (fun _ _ _ => (0 : EuclideanSpace ℝ κ)) (Measure.dirac 0) ∧
      BootUnifSqIntegrable P (fun _ _ _ => (0 : EuclideanSpace ℝ κ)) ∧
      Integrable (fun x : EuclideanSpace ℝ κ => ‖x‖ ^ 2) (Measure.dirac 0) := by
  refine ⟨fun f => ?_, var_unifSq_of_bounded (C := 0) fun _ _ _ => by simp,
    integrable_dirac (by simp)⟩
  simp only [integral_const, probReal_univ, one_smul, integral_dirac]
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  simp [not_le.2 hε]

end Hansen.Resampling
