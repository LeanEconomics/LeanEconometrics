/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANRegressionDiscontinuity.Sharp
import Mathlib.Probability.Independence.Integration

/-!
# Fuzzy regression discontinuity: identification

Hansen, *Econometrics* (2022), §21.10, pp. 756–757, and the last paragraph of §21.11, p. 758.

The conditional law of `(Y₀, Y₁, D)` given `X = x` is `κ x`; `D ∈ {0, 1}` is the treatment,
`θ = Y₁ − Y₀`, the observed outcome is `Y = Y₀1{D = 0} + Y₁1{D = 1} = Y₀ + θD`
(`fuzzy_obs_eq`), `p(x) = P[D = 1 | X = x] = E[D | X = x]` (`rd_prop_eq_prob`).

Proved:
* `m(x) = m₀(x) + θ(x)p(x)` when `θ` and `D` are independent given `X = x`
  (`fuzzy_cef_eq`; p. 757);
* **Theorem 21.2**, corrected (`theorem_21_2`): if `m₀, m₁` are continuous at `c`, `θ` and `D`
  are independent conditionally on `X = x` for `x` near `c`, and the one-sided limits
  `p(c+) ≠ p(c−)` **exist**, then `m(c±) = m₀(c) + θ(c)p(c±)` exist and
  `θ(c) = (m(c+) − m(c−))/(p(c+) − p(c−))`. Instance: `theorem_21_2_instance`;
* the printed hypothesis "`p(x)` is discontinuous at `c`" does not suffice: a removable
  discontinuity of `p` satisfies every printed hypothesis while (21.6) fails
  (`theorem_21_2_printed_false`);
* p. 758: given (21.6), `θ(c) = 0` iff `m` has no discontinuity at `c` (`fuzzy_theta_eq_zero_iff`).

The printed independence assumption ("`D` is independent of `θ` for `X` near `c`") is used in
the proof as `E[θ1{D = 1} | X = x] = θ(x)p(x)`, i.e. conditionally on `X = x` (p. 757 says "at
`X = x`"); the theorem assumes exactly that.
-/

namespace Hansen.RegressionDiscontinuity

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, p. 757: the observed outcome `Y = Y₀ + θ1{D = 1}` with `θ = Y₁ − Y₀`. -/
def rdFuzzyY (Y₀ Y₁ D : Ω → ℝ) (ω : Ω) : ℝ := Y₀ ω + (Y₁ ω - Y₀ ω) * D ω

/-- Hansen, p. 757: the CEF of the observed outcome, `m(x) = E[Y | X = x]`. -/
noncomputable def rdFuzzyCEF (κ : ℝ → Measure Ω) (Y₀ Y₁ D : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, rdFuzzyY Y₀ Y₁ D ω ∂κ x

omit [MeasurableSpace Ω] in
/-- Hansen, p. 757: `Y = Y₀1{D = 0} + Y₁1{D = 1} = Y₀ + θ1{D = 1}` for `D ∈ {0, 1}`. -/
theorem fuzzy_obs_eq (Y₀ Y₁ D : Ω → ℝ) (ω : Ω) (hD : D ω = 0 ∨ D ω = 1) :
    Y₀ ω * (if D ω = 0 then 1 else 0) + Y₁ ω * (if D ω = 1 then 1 else 0) =
      rdFuzzyY Y₀ Y₁ D ω := by
  unfold rdFuzzyY
  rcases hD with h | h <;> simp [h]

/-- Hansen, p. 756: `p(x) = E[D | X = x] = P[D = 1 | X = x]` for a measurable `D ∈ {0, 1}`. -/
theorem rd_prop_eq_prob {κ : ℝ → Measure Ω} {D : Ω → ℝ} (hDm : Measurable D)
    (hD : ∀ ω, D ω = 0 ∨ D ω = 1) (x : ℝ) [IsFiniteMeasure (κ x)] :
    rdCondMean κ D x = (κ x).real {ω | D ω = 1} := by
  have e : D = Set.indicator {ω | D ω = 1} 1 := by
    funext ω
    rcases hD ω with h | h <;> simp [Set.indicator, h]
  have hs : MeasurableSet {ω | D ω = 1} := hDm (measurableSet_singleton 1)
  rw [rdCondMean]
  conv_lhs => rw [e]
  rw [integral_indicator_one hs]

/-- Hansen, p. 757: if `θ = Y₁ − Y₀` and `D` are independent given `X = x` (with `Y₀, Y₁`
integrable, `D` measurable with values in `{0, 1}`), then `m(x) = m₀(x) + θ(x)p(x)`. -/
theorem fuzzy_cef_eq {κ : ℝ → Measure Ω} {Y₀ Y₁ D : Ω → ℝ} {x : ℝ}
    (hi₀ : Integrable Y₀ (κ x)) (hi₁ : Integrable Y₁ (κ x)) (hDm : Measurable D)
    (hD : ∀ ω, D ω = 0 ∨ D ω = 1) (hind : IndepFun (fun ω => Y₁ ω - Y₀ ω) D (κ x)) :
    rdFuzzyCEF κ Y₀ Y₁ D x = rdCondMean κ Y₀ x + rdCATE κ Y₀ Y₁ x * rdCondMean κ D x := by
  have hθ : Integrable (fun ω => Y₁ ω - Y₀ ω) (κ x) := hi₁.sub hi₀
  have hb : ∀ᵐ ω ∂κ x, ‖D ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω => by
    rcases hD ω with h | h <;> simp [h]
  have hθD : Integrable (fun ω => (Y₁ ω - Y₀ ω) * D ω) (κ x) :=
    hθ.mul_bdd hDm.aestronglyMeasurable hb
  unfold rdFuzzyCEF rdFuzzyY rdCATE rdCondMean
  rw [integral_add hi₀ hθD,
    hind.integral_fun_mul_eq_mul_integral hθ.aestronglyMeasurable hDm.aestronglyMeasurable]

/-- **Theorem 21.2** (Hansen, p. 756; Hahn, Todd and Van der Klaauw, 2001), corrected. Suppose
`m₀` and `m₁` are continuous at `c`, `Y₀, Y₁` are integrable given every `X = x`, `D ∈ {0, 1}`
is measurable, `θ = Y₁ − Y₀` and `D` are independent conditionally on `X = x` for all `x ≠ c`
near `c`, and the one-sided limits `p(c+)`, `p(c−)` exist and differ. Then the one-sided limits
of `m` exist, `m(c±) = m₀(c) + θ(c)p(c±)`, and
`θ(c) = (m(c+) − m(c−))/(p(c+) − p(c−))` (21.6). -/
theorem theorem_21_2 {κ : ℝ → Measure Ω} {c : ℝ} {Y₀ Y₁ D : Ω → ℝ}
    (h₀ : ContinuousAt (rdCondMean κ Y₀) c) (h₁ : ContinuousAt (rdCondMean κ Y₁) c)
    (hi₀ : ∀ x, Integrable Y₀ (κ x)) (hi₁ : ∀ x, Integrable Y₁ (κ x)) (hDm : Measurable D)
    (hD : ∀ ω, D ω = 0 ∨ D ω = 1)
    (hind : ∀ᶠ x in 𝓝[≠] c, IndepFun (fun ω => Y₁ ω - Y₀ ω) D (κ x)) {pR pL : ℝ}
    (hpR : Tendsto (rdCondMean κ D) (𝓝[>] c) (𝓝 pR))
    (hpL : Tendsto (rdCondMean κ D) (𝓝[<] c) (𝓝 pL)) (hne : pR ≠ pL) :
    Tendsto (rdFuzzyCEF κ Y₀ Y₁ D) (𝓝[>] c)
        (𝓝 (rdCondMean κ Y₀ c + rdCATE κ Y₀ Y₁ c * pR)) ∧
      Tendsto (rdFuzzyCEF κ Y₀ Y₁ D) (𝓝[<] c)
        (𝓝 (rdCondMean κ Y₀ c + rdCATE κ Y₀ Y₁ c * pL)) ∧
      rdCATE κ Y₀ Y₁ c =
        (Function.rightLim (rdFuzzyCEF κ Y₀ Y₁ D) c -
            Function.leftLim (rdFuzzyCEF κ Y₀ Y₁ D) c) /
          (Function.rightLim (rdCondMean κ D) c - Function.leftLim (rdCondMean κ D) c) := by
  have hθ : rdCATE κ Y₀ Y₁ = fun x => rdCondMean κ Y₁ x - rdCondMean κ Y₀ x :=
    funext fun x => rd_cate_eq (hi₀ x) (hi₁ x)
  have hθc : ContinuousAt (rdCATE κ Y₀ Y₁) c := by rw [hθ]; exact h₁.sub h₀
  have hm : rdFuzzyCEF κ Y₀ Y₁ D =ᶠ[𝓝[≠] c]
      fun x => rdCondMean κ Y₀ x + rdCATE κ Y₀ Y₁ x * rdCondMean κ D x := by
    filter_upwards [hind] with x hx
    exact fuzzy_cef_eq (hi₀ x) (hi₁ x) hDm hD hx
  have hr : Tendsto (rdFuzzyCEF κ Y₀ Y₁ D) (𝓝[>] c)
      (𝓝 (rdCondMean κ Y₀ c + rdCATE κ Y₀ Y₁ c * pR)) := by
    have hsub : 𝓝[>] c ≤ 𝓝[≠] c := nhdsWithin_mono _ fun x hx => ne_of_gt hx
    refine Tendsto.congr' (hm.filter_mono hsub).symm ?_
    exact (h₀.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hθc.tendsto.mono_left nhdsWithin_le_nhds).mul hpR)
  have hl : Tendsto (rdFuzzyCEF κ Y₀ Y₁ D) (𝓝[<] c)
      (𝓝 (rdCondMean κ Y₀ c + rdCATE κ Y₀ Y₁ c * pL)) := by
    have hsub : 𝓝[<] c ≤ 𝓝[≠] c := nhdsWithin_mono _ fun x hx => ne_of_lt hx
    refine Tendsto.congr' (hm.filter_mono hsub).symm ?_
    exact (h₀.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hθc.tendsto.mono_left nhdsWithin_le_nhds).mul hpL)
  refine ⟨hr, hl, ?_⟩
  rw [rightLim_eq_of_tendsto hr, leftLim_eq_of_tendsto hl, rightLim_eq_of_tendsto hpR,
    leftLim_eq_of_tendsto hpL]
  have : pR - pL ≠ 0 := sub_ne_zero.2 hne
  field_simp
  ring

/-- Hansen, p. 758: under the hypotheses of Theorem 21.2, `θ(c) = 0` exactly when `m` has no
discontinuity at `c` (`m(c+) = m(c−)`). -/
theorem fuzzy_theta_eq_zero_iff {κ : ℝ → Measure Ω} {c : ℝ} {Y₀ Y₁ D : Ω → ℝ}
    (h₀ : ContinuousAt (rdCondMean κ Y₀) c) (h₁ : ContinuousAt (rdCondMean κ Y₁) c)
    (hi₀ : ∀ x, Integrable Y₀ (κ x)) (hi₁ : ∀ x, Integrable Y₁ (κ x)) (hDm : Measurable D)
    (hD : ∀ ω, D ω = 0 ∨ D ω = 1)
    (hind : ∀ᶠ x in 𝓝[≠] c, IndepFun (fun ω => Y₁ ω - Y₀ ω) D (κ x)) {pR pL : ℝ}
    (hpR : Tendsto (rdCondMean κ D) (𝓝[>] c) (𝓝 pR))
    (hpL : Tendsto (rdCondMean κ D) (𝓝[<] c) (𝓝 pL)) (hne : pR ≠ pL) :
    rdCATE κ Y₀ Y₁ c = 0 ↔
      Function.rightLim (rdFuzzyCEF κ Y₀ Y₁ D) c = Function.leftLim (rdFuzzyCEF κ Y₀ Y₁ D) c := by
  obtain ⟨hr, hl, h⟩ := theorem_21_2 h₀ h₁ hi₀ hi₁ hDm hD hind hpR hpL hne
  rw [rightLim_eq_of_tendsto hr, leftLim_eq_of_tendsto hl]
  have : pR - pL ≠ 0 := sub_ne_zero.2 hne
  constructor
  · intro h0; rw [h0]; ring
  · intro heq
    have : rdCATE κ Y₀ Y₁ c * (pR - pL) = 0 := by linear_combination heq
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)

/-! ### The instance and the counterexample -/

/-- The two-point law with `P[D = 1] = q(x)` on the outcome `D ∈ ℝ`:
`q(x)δ₁ + (1 − q(x))δ₀`. -/
noncomputable def fuzzyInstLaw (q : ℝ → ℝ) (x : ℝ) : Measure ℝ :=
  ENNReal.ofReal (q x) • Measure.dirac 1 + ENNReal.ofReal (1 - q x) • Measure.dirac 0

/-- Integrals against the two-point law. -/
theorem fuzzy_inst_integral {q : ℝ → ℝ} {x : ℝ} (hq₀ : 0 ≤ q x) (hq₁ : q x ≤ 1) (f : ℝ → ℝ) :
    ∫ ω, f ω ∂fuzzyInstLaw q x = q x * f 1 + (1 - q x) * f 0 := by
  have i1 : Integrable f (ENNReal.ofReal (q x) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have i0 : Integrable f (ENNReal.ofReal (1 - q x) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [fuzzyInstLaw, integral_add_measure i1 i0, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hq₀,
    ENNReal.toReal_ofReal (by linarith)]
  simp [smul_eq_mul]

/-- The two-point law is a probability measure. -/
theorem fuzzy_inst_isProb {q : ℝ → ℝ} {x : ℝ} (hq₀ : 0 ≤ q x) (hq₁ : q x ≤ 1) :
    IsProbabilityMeasure (fuzzyInstLaw q x) := by
  constructor
  rw [fuzzyInstLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hq₀ (by linarith)]
  simp

/-- In the two-point model with `Y₀ = 0`, `Y₁ = 1`, `D = id`: `θ(x) = 1`, `m₀ = 0`, `m₁ = 1`,
`p(x) = q(x)` and `m(x) = q(x)`, and `θ` is independent of `D` given every `x`. -/
theorem fuzzy_inst_facts {q : ℝ → ℝ} (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1) (x : ℝ) :
    rdCondMean (fuzzyInstLaw q) (fun _ => (0 : ℝ)) x = 0 ∧
      rdCondMean (fuzzyInstLaw q) (fun _ => (1 : ℝ)) x = 1 ∧
      rdCATE (fuzzyInstLaw q) (fun _ => 0) (fun _ => 1) x = 1 ∧
      rdCondMean (fuzzyInstLaw q) id x = q x ∧
      rdFuzzyCEF (fuzzyInstLaw q) (fun _ => 0) (fun _ => 1) id x = q x ∧
      IndepFun (fun _ : ℝ => (1 : ℝ) - 0) id (fuzzyInstLaw q x) := by
  obtain ⟨h0, h1⟩ := hq x
  have := fuzzy_inst_isProb h0 h1
  refine ⟨?_, ?_, ?_, ?_, ?_, indepFun_const_left _ _⟩ <;>
    simp only [rdCondMean, rdCATE, rdFuzzyCEF, rdFuzzyY, fuzzy_inst_integral h0 h1] <;>
    norm_num

/-- Non-vacuity of Theorem 21.2: with `p(x) = 1/4` for `x < 0` and `3/4` for `x ≥ 0` all its
hypotheses hold at `c = 0` (and (21.6) gives `θ(0) = 1`). -/
theorem theorem_21_2_instance :
    let q : ℝ → ℝ := fun x => if x < 0 then 1 / 4 else 3 / 4
    ContinuousAt (rdCondMean (fuzzyInstLaw q) (fun _ => (0 : ℝ))) 0 ∧
      ContinuousAt (rdCondMean (fuzzyInstLaw q) (fun _ => (1 : ℝ))) 0 ∧
      (∀ x, Integrable (fun _ => (0 : ℝ)) (fuzzyInstLaw q x)) ∧
      (∀ x, Integrable (fun _ => (1 : ℝ)) (fuzzyInstLaw q x)) ∧
      (∀ x, IndepFun (fun _ : ℝ => (1 : ℝ) - 0) id (fuzzyInstLaw q x)) ∧
      Tendsto (rdCondMean (fuzzyInstLaw q) id) (𝓝[>] 0) (𝓝 (3 / 4)) ∧
      Tendsto (rdCondMean (fuzzyInstLaw q) id) (𝓝[<] 0) (𝓝 (1 / 4)) ∧
      rdCATE (fuzzyInstLaw q) (fun _ => 0) (fun _ => 1) 0 = 1 := by
  intro q
  have hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1 := fun x => by
    simp only [q]; split_ifs <;> norm_num
  have hpr : ∀ x, IsProbabilityMeasure (fuzzyInstLaw q x) := fun x =>
    fuzzy_inst_isProb (hq x).1 (hq x).2
  have e0 : rdCondMean (fuzzyInstLaw q) (fun _ => (0 : ℝ)) = fun _ => 0 :=
    funext fun x => (fuzzy_inst_facts hq x).1
  have e1 : rdCondMean (fuzzyInstLaw q) (fun _ => (1 : ℝ)) = fun _ => 1 :=
    funext fun x => (fuzzy_inst_facts hq x).2.1
  have ep : rdCondMean (fuzzyInstLaw q) id = q := funext fun x => (fuzzy_inst_facts hq x).2.2.2.1
  refine ⟨by rw [e0]; exact continuousAt_const, by rw [e1]; exact continuousAt_const,
    fun x => integrable_const _, fun x => integrable_const _,
    fun x => (fuzzy_inst_facts hq x).2.2.2.2.2, ?_, ?_, (fuzzy_inst_facts hq 0).2.2.1⟩
  · rw [ep]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [q, not_lt.2 (le_of_lt (Set.mem_Ioi.1 hx))]
  · rw [ep]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [q, Set.mem_Iio.1 hx]

/-- Hansen, Theorem 21.2 as printed is false: "`p(x)` discontinuous at `c`" does not give
`p(c+) ≠ p(c−)`. With `c = 0`, `p(0) = 3/4` and `p(x) = 1/2` otherwise, `Y₀ = 0`, `Y₁ = 1`,
`D = id`: `m₀, m₁` are continuous, `θ` is independent of `D` given every `x`, and `p` is
discontinuous at `0`, yet `θ(0) = 1` while the right side of (21.6) is `0/0 = 0`. -/
theorem theorem_21_2_printed_false :
    let q : ℝ → ℝ := fun x => if x = 0 then 3 / 4 else 1 / 2
    ContinuousAt (rdCondMean (fuzzyInstLaw q) (fun _ => (0 : ℝ))) 0 ∧
      ContinuousAt (rdCondMean (fuzzyInstLaw q) (fun _ => (1 : ℝ))) 0 ∧
      ¬ ContinuousAt (rdCondMean (fuzzyInstLaw q) id) 0 ∧
      (∀ x, IndepFun (fun _ : ℝ => (1 : ℝ) - 0) id (fuzzyInstLaw q x)) ∧
      rdCATE (fuzzyInstLaw q) (fun _ => 0) (fun _ => 1) 0 ≠
        (Function.rightLim (rdFuzzyCEF (fuzzyInstLaw q) (fun _ => 0) (fun _ => 1) id) 0 -
            Function.leftLim (rdFuzzyCEF (fuzzyInstLaw q) (fun _ => 0) (fun _ => 1) id) 0) /
          (Function.rightLim (rdCondMean (fuzzyInstLaw q) id) 0 -
            Function.leftLim (rdCondMean (fuzzyInstLaw q) id) 0) := by
  intro q
  have hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1 := fun x => by
    simp only [q]; split_ifs <;> norm_num
  have e0 : rdCondMean (fuzzyInstLaw q) (fun _ => (0 : ℝ)) = fun _ => 0 :=
    funext fun x => (fuzzy_inst_facts hq x).1
  have e1 : rdCondMean (fuzzyInstLaw q) (fun _ => (1 : ℝ)) = fun _ => 1 :=
    funext fun x => (fuzzy_inst_facts hq x).2.1
  have ep : rdCondMean (fuzzyInstLaw q) id = q := funext fun x => (fuzzy_inst_facts hq x).2.2.2.1
  have em : rdFuzzyCEF (fuzzyInstLaw q) (fun _ => 0) (fun _ => 1) id = q :=
    funext fun x => (fuzzy_inst_facts hq x).2.2.2.2.1
  have hlim : ∀ s : Set ℝ, 0 ∉ s → Tendsto q (𝓝[s] 0) (𝓝 (1 / 2)) := fun s hs => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : x ≠ 0 := fun h => hs (h ▸ hx)
    simp [q, this]
  have hr : Tendsto q (𝓝[>] 0) (𝓝 (1 / 2)) := hlim _ (by simp)
  have hl : Tendsto q (𝓝[<] 0) (𝓝 (1 / 2)) := hlim _ (by simp)
  refine ⟨by rw [e0]; exact continuousAt_const, by rw [e1]; exact continuousAt_const, ?_,
    fun x => (fuzzy_inst_facts hq x).2.2.2.2.2, ?_⟩
  · rw [ep]
    intro hc
    have h1 : Tendsto q (𝓝[≠] 0) (𝓝 (q 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto q (𝓝[≠] 0) (𝓝 (1 / 2)) := hlim _ (fun h => h rfl)
    have := tendsto_nhds_unique h1 h2
    norm_num [q] at this
  · rw [em, ep, rightLim_eq_of_tendsto hr, leftLim_eq_of_tendsto hl,
      (fuzzy_inst_facts hq 0).2.2.1]
    norm_num

end Hansen.RegressionDiscontinuity
