/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Distributions.Gaussian.Real
import HANConditionalExpectation.CEF

/-!
# Sharp regression discontinuity: identification

Hansen, *Econometrics* (2022), §§21.2–21.3, pp. 746–748, and §21.7, p. 753.

**Framework.** The conditional law of the potential outcomes given the running variable is a
family of measures `κ x` on an outcome space `Ω` (a Markov kernel when the CEF is linked to the
conditional expectation), and `mⱼ(x) = E[Yⱼ | X = x] = ∫ Yⱼ d(κ x)` (`rdCondMean`); the
conditional ATE is `θ(x) = E[Y₁ − Y₀ | X = x]` (`rdCATE`). The one-sided limits `m(c+)`,
`m(c−)` are Mathlib's `Function.rightLim`, `Function.leftLim`. This makes the pointwise
statements of the chapter meaningful: a conditional expectation is only defined almost surely,
and `rd_cef_eq_kernel` shows that the kernel integrals are versions of it (`E[f(X, W) | X] =
∫ f(X, ω) dκ(X)` whenever the joint law of `(X, W)` is `law(X) ⊗ κ`, with an instance
`rd_compProd_law`).

Proved:
* the observed outcome `Y = Y₀1{X < c} + Y₁1{X ≥ c}` (`sharp_obs_eq`) and (21.1),
  `m(x) = m₀(x)1{x < c} + m₁(x)1{x ≥ c}` (`eq_21_1`); as a conditional expectation
  (`sharp_cef`); `θ(x) = m₁(x) − m₀(x)` (`rd_cate_eq`);
* **Theorem 21.1**: continuity of `m₀, m₁` at `c` gives `m(c+) = m₁(c)`, `m(c−) = m₀(c)` and
  `θ(c) = m(c+) − m(c−)` (`theorem_21_1`), with a Gaussian instance (`theorem_21_1_instance`);
* the text's "`m(x) = m₁(x)` for `x ≥ 0`" is false; it is `x ≥ c` (`sharp_printed_x_ge_zero_false`);
* §21.7: with partially linear CEFs, `m(x, z) = m₀(x)1{x < c} + m₁(x)1{x ≥ c} + β'z`
  (`eq_21_7_cef`, the printed `1{x, c}` is `1{x < c}`), and `θ = m(c+, z) − m(c−, z)` for every
  `z`, equal to `E[θ | X = c, Z = z]` and to its average over `Z` (`rd_covariates`).
-/

namespace Hansen.RegressionDiscontinuity

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, p. 747: the conditional mean `E[f | X = x] = ∫ f d(κ x)` for the conditional law
`κ x` of the outcome given `X = x`. -/
noncomputable def rdCondMean (κ : ℝ → Measure Ω) (f : Ω → ℝ) (x : ℝ) : ℝ := ∫ ω, f ω ∂κ x

/-- Hansen, p. 746: the conditional ATE `θ(x) = E[Y₁ − Y₀ | X = x]`. -/
noncomputable def rdCATE (κ : ℝ → Measure Ω) (Y₀ Y₁ : Ω → ℝ) (x : ℝ) : ℝ :=
  rdCondMean κ (fun ω => Y₁ ω - Y₀ ω) x

/-- Hansen, p. 748: the observed outcome under the sharp design `D = 1{X ≥ c}` at `X = x`. -/
noncomputable def rdSharpY (c : ℝ) (Y₀ Y₁ : Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  if x < c then Y₀ ω else Y₁ ω

/-- Hansen, p. 747: the CEF of the observed outcome, `m(x) = E[Y | X = x]`. -/
noncomputable def rdSharpCEF (κ : ℝ → Measure Ω) (c : ℝ) (Y₀ Y₁ : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, rdSharpY c Y₀ Y₁ x ω ∂κ x

omit [MeasurableSpace Ω] in
/-- Hansen, p. 748: `Y = Y₀1{X < c} + Y₁1{X ≥ c}`. -/
theorem sharp_obs_eq (c : ℝ) (Y₀ Y₁ : Ω → ℝ) (x : ℝ) (ω : Ω) :
    rdSharpY c Y₀ Y₁ x ω =
      Y₀ ω * (if x < c then 1 else 0) + Y₁ ω * (if c ≤ x then 1 else 0) := by
  unfold rdSharpY
  by_cases h : x < c
  · simp [h, not_le.2 h]
  · simp [h, le_of_not_gt h]

/-- Hansen, (21.1), p. 748: `m(x) = m₀(x)1{x < c} + m₁(x)1{x ≥ c}`. -/
theorem eq_21_1 (κ : ℝ → Measure Ω) (c : ℝ) (Y₀ Y₁ : Ω → ℝ) (x : ℝ) :
    rdSharpCEF κ c Y₀ Y₁ x =
      rdCondMean κ Y₀ x * (if x < c then 1 else 0) +
        rdCondMean κ Y₁ x * (if c ≤ x then 1 else 0) := by
  unfold rdSharpCEF rdSharpY rdCondMean
  by_cases h : x < c
  · simp [h, not_le.2 h]
  · simp [h, le_of_not_gt h]

/-- Hansen, p. 747: `θ(x) = m₁(x) − m₀(x)` when both potential outcomes are integrable given
`X = x`. -/
theorem rd_cate_eq {κ : ℝ → Measure Ω} {Y₀ Y₁ : Ω → ℝ} {x : ℝ} (h₀ : Integrable Y₀ (κ x))
    (h₁ : Integrable Y₁ (κ x)) : rdCATE κ Y₀ Y₁ x = rdCondMean κ Y₁ x - rdCondMean κ Y₀ x :=
  integral_sub h₁ h₀

/-- Hansen, p. 748: for `x ≥ c` the CEF is `m₁(x)`. -/
theorem sharp_cef_right (κ : ℝ → Measure Ω) {c : ℝ} (Y₀ Y₁ : Ω → ℝ) {x : ℝ} (hx : c ≤ x) :
    rdSharpCEF κ c Y₀ Y₁ x = rdCondMean κ Y₁ x := by
  simp [rdSharpCEF, rdSharpY, rdCondMean, not_lt.2 hx]

/-- Hansen, p. 748: for `x < c` the CEF is `m₀(x)`. -/
theorem sharp_cef_left (κ : ℝ → Measure Ω) {c : ℝ} (Y₀ Y₁ : Ω → ℝ) {x : ℝ} (hx : x < c) :
    rdSharpCEF κ c Y₀ Y₁ x = rdCondMean κ Y₀ x := by
  simp [rdSharpCEF, rdSharpY, rdCondMean, hx]

/-- Hansen, p. 748: if `m₁` is continuous at `c` then `m(c+) = m₁(c)` (as a limit). -/
theorem sharp_tendsto_right (κ : ℝ → Measure Ω) {c : ℝ} (Y₀ Y₁ : Ω → ℝ)
    (h₁ : ContinuousAt (rdCondMean κ Y₁) c) :
    Tendsto (rdSharpCEF κ c Y₀ Y₁) (𝓝[>] c) (𝓝 (rdCondMean κ Y₁ c)) := by
  refine (h₁.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (sharp_cef_right κ Y₀ Y₁ (le_of_lt hx)).symm

/-- Hansen, p. 748: if `m₀` is continuous at `c` then `m(c−) = m₀(c)` (as a limit). -/
theorem sharp_tendsto_left (κ : ℝ → Measure Ω) {c : ℝ} (Y₀ Y₁ : Ω → ℝ)
    (h₀ : ContinuousAt (rdCondMean κ Y₀) c) :
    Tendsto (rdSharpCEF κ c Y₀ Y₁) (𝓝[<] c) (𝓝 (rdCondMean κ Y₀ c)) := by
  refine (h₀.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (sharp_cef_left κ Y₀ Y₁ hx).symm

/-- **Theorem 21.1** (Hansen, p. 747; Hahn, Todd and Van der Klaauw, 2001). Under the sharp
design `D = 1{X ≥ c}`, if `m₀` and `m₁` are continuous at `c` (and `Y₀, Y₁` are integrable given
`X = c`, so that `θ(c)` is defined), then the one-sided limits of the CEF exist,
`m(c+) = m₁(c)`, `m(c−) = m₀(c)`, and `θ(c) = m(c+) − m(c−)`. -/
theorem theorem_21_1 {κ : ℝ → Measure Ω} {c : ℝ} {Y₀ Y₁ : Ω → ℝ}
    (h₀ : ContinuousAt (rdCondMean κ Y₀) c) (h₁ : ContinuousAt (rdCondMean κ Y₁) c)
    (hi₀ : Integrable Y₀ (κ c)) (hi₁ : Integrable Y₁ (κ c)) :
    Tendsto (rdSharpCEF κ c Y₀ Y₁) (𝓝[>] c) (𝓝 (rdCondMean κ Y₁ c)) ∧
      Tendsto (rdSharpCEF κ c Y₀ Y₁) (𝓝[<] c) (𝓝 (rdCondMean κ Y₀ c)) ∧
      rdCATE κ Y₀ Y₁ c =
        Function.rightLim (rdSharpCEF κ c Y₀ Y₁) c - Function.leftLim (rdSharpCEF κ c Y₀ Y₁) c := by
  have hr := sharp_tendsto_right κ Y₀ Y₁ h₁
  have hl := sharp_tendsto_left κ Y₀ Y₁ h₀
  refine ⟨hr, hl, ?_⟩
  rw [rightLim_eq_of_tendsto hr, leftLim_eq_of_tendsto hl, rd_cate_eq hi₀ hi₁]

/-- The Gaussian location model used as an instance: given `X = x`, `(Y₀, Y₁) = (x + Z, x + 1 +
2Z)` with `Z ∼ N(0, 1)`. -/
noncomputable def sharpInstLaw (x : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).map fun z => (x + z, x + 1 + 2 * z)

/-- `Z ∼ N(0, 1)` is integrable. -/
theorem sharp_gauss_integrable : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)

/-- The instance has `m₀(x) = x`. -/
theorem sharp_inst_m0 (x : ℝ) : rdCondMean sharpInstLaw Prod.fst x = x := by
  have hm : AEMeasurable (fun z : ℝ => (x + z, x + 1 + 2 * z)) (gaussianReal 0 1) := by
    fun_prop
  simp only [rdCondMean, sharpInstLaw]
  rw [integral_map hm (by fun_prop)]
  simp only
  rw [integral_add (integrable_const x) sharp_gauss_integrable]
  simp [integral_id_gaussianReal]

/-- The instance has `m₁(x) = x + 1`. -/
theorem sharp_inst_m1 (x : ℝ) : rdCondMean sharpInstLaw Prod.snd x = x + 1 := by
  have hm : AEMeasurable (fun z : ℝ => (x + z, x + 1 + 2 * z)) (gaussianReal 0 1) := by
    fun_prop
  simp only [rdCondMean, sharpInstLaw]
  rw [integral_map hm (by fun_prop)]
  simp only
  have hi : Integrable (fun z : ℝ => 2 * z) (gaussianReal 0 1) :=
    sharp_gauss_integrable.const_mul 2
  rw [integral_add (integrable_const (x + 1)) hi, integral_const_mul]
  simp [integral_id_gaussianReal]

/-- Non-vacuity of Theorem 21.1: in the Gaussian instance all hypotheses hold and the
discontinuity of the CEF at any `c` is `θ(c) = 1`. -/
theorem theorem_21_1_instance (c : ℝ) :
    ContinuousAt (rdCondMean sharpInstLaw Prod.fst) c ∧
      ContinuousAt (rdCondMean sharpInstLaw Prod.snd) c ∧
      Integrable Prod.fst (sharpInstLaw c) ∧ Integrable Prod.snd (sharpInstLaw c) ∧
      Function.rightLim (rdSharpCEF sharpInstLaw c Prod.fst Prod.snd) c -
        Function.leftLim (rdSharpCEF sharpInstLaw c Prod.fst Prod.snd) c = 1 := by
  have e0 : rdCondMean sharpInstLaw (Prod.fst : ℝ × ℝ → ℝ) = fun x => x :=
    funext sharp_inst_m0
  have e1 : rdCondMean sharpInstLaw (Prod.snd : ℝ × ℝ → ℝ) = fun x => x + 1 :=
    funext sharp_inst_m1
  have hm : AEMeasurable (fun z : ℝ => (c + z, c + 1 + 2 * z)) (gaussianReal 0 1) := by
    fun_prop
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := sharp_gauss_integrable
  have hi0 : Integrable (Prod.fst : ℝ × ℝ → ℝ) (sharpInstLaw c) := by
    rw [sharpInstLaw, integrable_map_measure (by fun_prop) hm]
    exact (integrable_const c).add hz
  have hi1 : Integrable (Prod.snd : ℝ × ℝ → ℝ) (sharpInstLaw c) := by
    rw [sharpInstLaw, integrable_map_measure (by fun_prop) hm]
    exact (integrable_const (c + 1)).add (hz.const_mul 2)
  have h0 : ContinuousAt (rdCondMean sharpInstLaw (Prod.fst : ℝ × ℝ → ℝ)) c := by
    rw [e0]; exact continuousAt_id
  have h1 : ContinuousAt (rdCondMean sharpInstLaw (Prod.snd : ℝ × ℝ → ℝ)) c := by
    rw [e1]; fun_prop
  refine ⟨h0, h1, hi0, hi1, ?_⟩
  obtain ⟨-, -, h⟩ := theorem_21_1 h0 h1 hi0 hi1
  rw [← h, rd_cate_eq hi0 hi1, e0, e1]
  ring

/-- Hansen, p. 748, printed "`m(x) = m₁(x)` for `x ≥ 0`" is false: with `c = 1`, `Y₀ = 0`,
`Y₁ = 1` (a point mass), at `x = 0 ≥ 0` the CEF is `m₀(0) = 0 ≠ 1 = m₁(0)`. The correct range
is `x ≥ c` (`sharp_cef_right`). -/
theorem sharp_printed_x_ge_zero_false :
    ∃ (κ : ℝ → Measure Unit) (c : ℝ) (Y₀ Y₁ : Unit → ℝ) (x : ℝ),
      0 ≤ x ∧ rdSharpCEF κ c Y₀ Y₁ x ≠ rdCondMean κ Y₁ x := by
  refine ⟨fun _ => Measure.dirac (), 1, fun _ => 0, fun _ => 1, 0, le_rfl, ?_⟩
  rw [sharp_cef_left _ _ _ (by norm_num : (0 : ℝ) < 1)]
  simp [rdCondMean]

/-! ### The kernel integrals are versions of the conditional expectation -/

/-- Hansen, §2.5 with §21.3: if the joint law of the running variable `X` and the outcome
`W` is `law(X) ⊗ κ`, then `E[f(X, W) | X] = ∫ f(X, ω) dκ(X)(ω)` almost surely. In particular
`mⱼ(x) = ∫ Yⱼ d(κ x)` is a version of the CEF `E[Yⱼ | X = x]`. -/
theorem rd_cef_eq_kernel [StandardBorelSpace Ω] [Nonempty Ω] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsFiniteMeasure P] {X : Ω₀ → ℝ} {W : Ω₀ → Ω} (hX : Measurable X)
    (hW : Measurable W) {κ : Kernel ℝ Ω} [IsFiniteKernel κ]
    (hκ : P.map (fun a => (X a, W a)) = P.map X ⊗ₘ κ) {f : ℝ × Ω → ℝ}
    (hf : StronglyMeasurable f) (hint : Integrable (fun a => f (X a, W a)) P) :
    Hansen.ConditionalExpectation.cef P X (fun a => f (X a, W a)) =ᵐ[P]
      fun a => ∫ ω, f (X a, ω) ∂κ (X a) := by
  have h1 := condExp_prod_ae_eq_integral_condDistrib hX hW.aemeasurable hf hint
  have h2 := condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hW.aemeasurable hκ
  have h3 : ∀ᵐ a ∂P, condDistrib W X P (X a) = κ (X a) := ae_of_ae_map hX.aemeasurable h2
  filter_upwards [h1, h3] with a ha hb
  rw [Hansen.ConditionalExpectation.cef, ha, hb]

/-- Non-vacuity of the hypothesis of `rd_cef_eq_kernel`: for any law `μ` of `X` and Markov
kernel `κ`, the pair `(X, W) = (fst, snd)` under `μ ⊗ κ` has joint law `law(X) ⊗ κ`. -/
theorem rd_compProd_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (κ : Kernel ℝ Ω)
    [IsMarkovKernel κ] :
    (μ ⊗ₘ κ).map (fun a => (a.1, a.2)) = (μ ⊗ₘ κ).map Prod.fst ⊗ₘ κ := by
  have h : (fun a : ℝ × Ω => (a.1, a.2)) = id := rfl
  rw [h, Measure.map_id, ← Measure.fst, Measure.fst_compProd]

/-- Hansen, (21.1) as a statement about conditional expectations: under the hypothesis of
`rd_cef_eq_kernel`, `E[Y | X] = m(X)` almost surely for the observed outcome
`Y = Y₀1{X < c} + Y₁1{X ≥ c}`, with `m` the kernel CEF of `eq_21_1`. -/
theorem sharp_cef [StandardBorelSpace Ω] [Nonempty Ω] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsFiniteMeasure P] {X : Ω₀ → ℝ} {W : Ω₀ → Ω} (hX : Measurable X)
    (hW : Measurable W) {κ : Kernel ℝ Ω} [IsFiniteKernel κ]
    (hκ : P.map (fun a => (X a, W a)) = P.map X ⊗ₘ κ) (c : ℝ) {Y₀ Y₁ : Ω → ℝ}
    (h₀ : Measurable Y₀) (h₁ : Measurable Y₁)
    (hint : Integrable (fun a => rdSharpY c Y₀ Y₁ (X a) (W a)) P) :
    Hansen.ConditionalExpectation.cef P X (fun a => rdSharpY c Y₀ Y₁ (X a) (W a)) =ᵐ[P]
      fun a => rdSharpCEF κ c Y₀ Y₁ (X a) := by
  have hf : StronglyMeasurable fun p : ℝ × Ω => rdSharpY c Y₀ Y₁ p.1 p.2 :=
    (Measurable.ite (measurableSet_lt measurable_fst measurable_const) (h₀.comp measurable_snd)
      (h₁.comp measurable_snd)).stronglyMeasurable
  exact rd_cef_eq_kernel (f := fun p : ℝ × Ω => rdSharpY c Y₀ Y₁ p.1 p.2) hX hW hκ hf hint

/-! ### Covariates (§21.7) -/

/-- Hansen, §21.7, p. 753: the CEF of the observed outcome given `(X, Z) = (x, z)`, for the
conditional law `κ (x, z)` of the potential outcomes. -/
noncomputable def rdCovCEF {k : ℕ} (κ : ℝ × (Fin k → ℝ) → Measure Ω) (c : ℝ) (Y₀ Y₁ : Ω → ℝ)
    (x : ℝ) (z : Fin k → ℝ) : ℝ :=
  ∫ ω, rdSharpY c Y₀ Y₁ x ω ∂κ (x, z)

/-- Hansen, p. 753: with the partially linear CEFs `E[Y₀ | X = x, Z = z] = m₀(x) + β'z`,
`E[Y₁ | X = x, Z = z] = m₁(x) + β'z`, the CEF of `Y` is
`m(x, z) = m₀(x)1{x < c} + m₁(x)1{x ≥ c} + β'z` (the printed `1{x, c}` is `1{x < c}`). -/
theorem eq_21_7_cef {k : ℕ} {κ : ℝ × (Fin k → ℝ) → Measure Ω} {c : ℝ} {Y₀ Y₁ : Ω → ℝ}
    {m₀ m₁ : ℝ → ℝ} {β : Fin k → ℝ}
    (h₀ : ∀ x z, ∫ ω, Y₀ ω ∂κ (x, z) = m₀ x + β ⬝ᵥ z)
    (h₁ : ∀ x z, ∫ ω, Y₁ ω ∂κ (x, z) = m₁ x + β ⬝ᵥ z) (x : ℝ) (z : Fin k → ℝ) :
    rdCovCEF κ c Y₀ Y₁ x z =
      m₀ x * (if x < c then 1 else 0) + m₁ x * (if c ≤ x then 1 else 0) + β ⬝ᵥ z := by
  unfold rdCovCEF rdSharpY
  by_cases h : x < c
  · simp [h, not_le.2 h, h₀]
  · simp [h, le_of_not_gt h, h₁]

/-- Hansen, p. 753, "a minor extension of Theorem 21.1": with partially linear CEFs and
`m₀, m₁` continuous at `c`, for every `z` the discontinuity `m(c+, z) − m(c−, z)` equals
`m₁(c) − m₀(c)`, which is the conditional ATE `E[Y₁ − Y₀ | X = c, Z = z]` for every `z` and
hence also its average `∫ E[Y₁ − Y₀ | X = c, Z = z] dν(z)` under any law `ν` of `Z` given
`X = c`. -/
theorem rd_covariates {k : ℕ} {κ : ℝ × (Fin k → ℝ) → Measure Ω} {c : ℝ} {Y₀ Y₁ : Ω → ℝ}
    {m₀ m₁ : ℝ → ℝ} {β : Fin k → ℝ}
    (h₀ : ∀ x z, ∫ ω, Y₀ ω ∂κ (x, z) = m₀ x + β ⬝ᵥ z)
    (h₁ : ∀ x z, ∫ ω, Y₁ ω ∂κ (x, z) = m₁ x + β ⬝ᵥ z)
    (hc₀ : ContinuousAt m₀ c) (hc₁ : ContinuousAt m₁ c)
    (hi₀ : ∀ z, Integrable Y₀ (κ (c, z))) (hi₁ : ∀ z, Integrable Y₁ (κ (c, z)))
    (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν] :
    (∀ z, Function.rightLim (fun x => rdCovCEF κ c Y₀ Y₁ x z) c -
        Function.leftLim (fun x => rdCovCEF κ c Y₀ Y₁ x z) c = m₁ c - m₀ c) ∧
      (∀ z, ∫ ω, (Y₁ ω - Y₀ ω) ∂κ (c, z) = m₁ c - m₀ c) ∧
      ∫ z, (∫ ω, (Y₁ ω - Y₀ ω) ∂κ (c, z)) ∂ν = m₁ c - m₀ c := by
  have hcate : ∀ z, ∫ ω, (Y₁ ω - Y₀ ω) ∂κ (c, z) = m₁ c - m₀ c := fun z => by
    rw [integral_sub (hi₁ z) (hi₀ z), h₀, h₁]; ring
  refine ⟨fun z => ?_, hcate, ?_⟩
  · have hr : Tendsto (fun x => rdCovCEF κ c Y₀ Y₁ x z) (𝓝[>] c) (𝓝 (m₁ c + β ⬝ᵥ z)) := by
      refine ((hc₁.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [eq_21_7_cef h₀ h₁]
      simp [not_lt.2 (le_of_lt (Set.mem_Ioi.1 hx)), le_of_lt (Set.mem_Ioi.1 hx)]
    have hl : Tendsto (fun x => rdCovCEF κ c Y₀ Y₁ x z) (𝓝[<] c) (𝓝 (m₀ c + β ⬝ᵥ z)) := by
      refine ((hc₀.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [eq_21_7_cef h₀ h₁]
      simp [Set.mem_Iio.1 hx, not_le.2 (Set.mem_Iio.1 hx)]
    rw [rightLim_eq_of_tendsto hr, leftLim_eq_of_tendsto hl]
    ring
  · simp only [hcate, integral_const, probReal_univ, one_smul]

end Hansen.RegressionDiscontinuity
