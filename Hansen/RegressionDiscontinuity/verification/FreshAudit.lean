import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Distributions.Gaussian.Real
import HANConditionalExpectation.CEF
import Mathlib.Probability.Independence.Integration
import HANNonparametricRegression.FiniteSample
import HANNonparametricRegression.Kernels
import EMFAsymptotics.ContinuousMapping
import Mathlib.Topology.Instances.Matrix
import HANInstrumentalVariables.Estimators
import EMFAsymptotics.Slutsky
import EMFAsymptotics.StochasticOrder
import Mathlib.Probability.Moments.Covariance
import HANNonparametricRegression.AIMSE
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Estimation and finite-sample inference for the sharp RD design

Hansen, *Econometrics* (2022), §§21.4–21.5, pp. 748–751. A sample is `X Y : Fin n → ℝ`, the
cut-off is `c`, `K` a kernel and `h` a bandwidth.

The one-sided local linear estimators are weighted least squares on the design
`Zᵢ(x) = (1, Xᵢ − x)'` (Hansen Ch 19's `lpDesign 1`), with weights `K((Xᵢ − x)/h)1{Xᵢ < c}`
(`rdCoef0`) and `K((Xᵢ − x)/h)1{Xᵢ ≥ c}` (`rdCoef1`); `m̂(x)` (`rdMhat`) and
`θ̂ = [β̂₁(c)]₁ − [β̂₀(c)]₁` (21.2) (`rdEst`).

Proved:
* `β̂₀(x)`, `β̂₁(x)` minimise the one-sided weighted sums of squares, uniquely
  (`rd_coef0_min`, `rd_coef1_min`, from Ch 19's `wls_min`); `β̂₀` uses only the observations
  with `Xᵢ < c` and `β̂₁` only those with `Xᵢ ≥ c` (`rd_coef0_congr`, `rd_coef1_congr`);
* (21.2): for a kernel continuous at the points `(Xᵢ − c)/h` and invertible one-sided designs
  at `c`, `m̂(c+) = [β̂₁(c)]₁`, `m̂(c−) = [β̂₀(c)]₁`, so `θ̂ = m̂(c+) − m̂(c−)` (`eq_21_2`);
* if `m₀`, `m₁` are linear the estimator is exact, and conditionally on `X` it is unbiased
  for `θ` (`rd_est_line`, `rd_est_unbiased`); in general `E[θ̂ | X] = θ̂(m)` (`rd_cond_mean`);
* conditionally on `X`, `var[θ̂ | X] = [V₀]₁₁ + [V₁]₁₁` with `Vⱼ` the sandwich covariance of
  `β̂ⱼ(c)` (`rd_cond_var`): the two sides use disjoint observations;
* the variance estimator `[V̂₀]₁₁ + [V̂₁]₁₁` (p. 751) is the plug-in of that formula, is
  nonnegative and has the sandwich form (`rd_varHat_eq_sum`, `rd_varHat_nonneg`,
  `rd_varHat_sandwich`); the printed `[V̂₀]₁₁ + [V̂₀]₁₁` is wrong
  (`rd_varHat_printed_false`), with an instance of the design (`rd_design_instance`);
* scaling the kernel (`K ↦ sK(s·)`) is the same as dividing the bandwidth by `s`
  (`rd_est_rescale`, from `rd_wls_smul`).
-/

namespace Hansen.RegressionDiscontinuity

open Matrix Finset Filter Topology MeasureTheory ProbabilityTheory

open Hansen.NonparametricRegression

variable {n : ℕ}

/-- Hansen, p. 749: the left weights `K((Xᵢ − x)/h)1{Xᵢ < c}`. -/
noncomputable def rdW0 (K : ℝ → ℝ) (X : Fin n → ℝ) (c x h : ℝ) : Fin n → ℝ :=
  fun i => K ((X i - x) / h) * (if X i < c then 1 else 0)

/-- Hansen, p. 749: the right weights `K((Xᵢ − x)/h)1{Xᵢ ≥ c}`. -/
noncomputable def rdW1 (K : ℝ → ℝ) (X : Fin n → ℝ) (c x h : ℝ) : Fin n → ℝ :=
  fun i => K ((X i - x) / h) * (if c ≤ X i then 1 else 0)

/-- Hansen, p. 749: the left local linear coefficient `β̂₀(x)`. -/
noncomputable def rdCoef0 (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c x h : ℝ) : Fin 2 → ℝ :=
  wlsCoef (lpDesign 1 X x) (rdW0 K X c x h) Y

/-- Hansen, p. 749: the right local linear coefficient `β̂₁(x)`. -/
noncomputable def rdCoef1 (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c x h : ℝ) : Fin 2 → ℝ :=
  wlsCoef (lpDesign 1 X x) (rdW1 K X c x h) Y

/-- Hansen, p. 749: the CEF estimator `m̂(x) = [β̂₀(x)]₁1{x < c} + [β̂₁(x)]₁1{x ≥ c}`. -/
noncomputable def rdMhat (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h x : ℝ) : ℝ :=
  if x < c then rdCoef0 K X Y c x h 0 else rdCoef1 K X Y c x h 0

/-- Hansen, (21.2), p. 749: the RD estimator `θ̂ = [β̂₁(c)]₁ − [β̂₀(c)]₁`. -/
noncomputable def rdEst (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h : ℝ) : ℝ :=
  rdCoef1 K X Y c c h 0 - rdCoef0 K X Y c c h 0

/-- Hansen, p. 749: for `K ≥ 0` and an invertible design, `β̂₀(x)` minimises the left weighted
sum of squares `Σ K((Xᵢ − x)/h)1{Xᵢ < c}(Yᵢ − Zᵢ(x)'b)²`, uniquely. -/
theorem rd_coef0_min {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (X Y : Fin n → ℝ) (c x h : ℝ)
    (hdet : IsUnit ((lpDesign 1 X x)ᵀ * diagonal (rdW0 K X c x h) * lpDesign 1 X x).det)
    (b : Fin 2 → ℝ) :
    wssr (lpDesign 1 X x) (rdW0 K X c x h) Y (rdCoef0 K X Y c x h) ≤
        wssr (lpDesign 1 X x) (rdW0 K X c x h) Y b ∧
      (wssr (lpDesign 1 X x) (rdW0 K X c x h) Y b =
          wssr (lpDesign 1 X x) (rdW0 K X c x h) Y (rdCoef0 K X Y c x h) →
        b = rdCoef0 K X Y c x h) :=
  wls_min _ (fun i => mul_nonneg (hK _) (by split_ifs <;> norm_num)) Y hdet b

/-- Hansen, p. 749: the same for `β̂₁(x)` on the right. -/
theorem rd_coef1_min {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (X Y : Fin n → ℝ) (c x h : ℝ)
    (hdet : IsUnit ((lpDesign 1 X x)ᵀ * diagonal (rdW1 K X c x h) * lpDesign 1 X x).det)
    (b : Fin 2 → ℝ) :
    wssr (lpDesign 1 X x) (rdW1 K X c x h) Y (rdCoef1 K X Y c x h) ≤
        wssr (lpDesign 1 X x) (rdW1 K X c x h) Y b ∧
      (wssr (lpDesign 1 X x) (rdW1 K X c x h) Y b =
          wssr (lpDesign 1 X x) (rdW1 K X c x h) Y (rdCoef1 K X Y c x h) →
        b = rdCoef1 K X Y c x h) :=
  wls_min _ (fun i => mul_nonneg (hK _) (by split_ifs <;> norm_num)) Y hdet b

/-- Weighted least squares ignores observations with zero weight. -/
theorem rd_wls_congr {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ) {Y Y' : Fin n → ℝ}
    (h : ∀ i, w i ≠ 0 → Y i = Y' i) : wlsCoef Z w Y = wlsCoef Z w Y' := by
  have e : (fun i => w i * Y i) = fun i => w i * Y' i := by
    funext i
    by_cases hw : w i = 0
    · simp [hw]
    · rw [h i hw]
  simp only [wlsCoef, e]

/-- Hansen, p. 748: `β̂₀(x)` uses only the untreated observations `Xᵢ < c`. -/
theorem rd_coef0_congr (K : ℝ → ℝ) (X : Fin n → ℝ) {Y Y' : Fin n → ℝ} (c x h : ℝ)
    (hY : ∀ i, X i < c → Y i = Y' i) : rdCoef0 K X Y c x h = rdCoef0 K X Y' c x h :=
  rd_wls_congr _ _ fun i hw => hY i (by
    by_contra hc
    exact hw (by simp [rdW0, hc]))

/-- Hansen, p. 748: `β̂₁(x)` uses only the treated observations `Xᵢ ≥ c`. -/
theorem rd_coef1_congr (K : ℝ → ℝ) (X : Fin n → ℝ) {Y Y' : Fin n → ℝ} (c x h : ℝ)
    (hY : ∀ i, c ≤ X i → Y i = Y' i) : rdCoef1 K X Y c x h = rdCoef1 K X Y' c x h :=
  rd_wls_congr _ _ fun i hw => hY i (by
    by_contra hc
    exact hw (by simp [rdW1, hc]))

/-! ### (21.2): `θ̂ = m̂(c+) − m̂(c−)` -/

/-- Entries of the weighted Gram matrix. -/
theorem rd_gram_apply {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ) (j l : Fin k) :
    (Zᵀ * diagonal w * Z) j l = ∑ i, Z i j * w i * Z i l := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply]

/-- The local linear coefficient is continuous in the evaluation point `x` at `c`, when the
weights are continuous there and the design at `c` is invertible. -/
theorem rd_wls_continuousAt (X Y : Fin n → ℝ) {w : ℝ → Fin n → ℝ} {c : ℝ}
    (hw : ∀ i, ContinuousAt (fun x => w x i) c)
    (hdet : ((lpDesign 1 X c)ᵀ * diagonal (w c) * lpDesign 1 X c).det ≠ 0) (j : Fin 2) :
    ContinuousAt (fun x => wlsCoef (lpDesign 1 X x) (w x) Y j) c := by
  have hZ : ∀ i (l : Fin 2), Continuous fun x => lpDesign 1 X x i l := fun i l => by
    unfold lpDesign; fun_prop
  set G : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x => (lpDesign 1 X x)ᵀ * diagonal (w x) * lpDesign 1 X x with hGdef
  have hG : ContinuousAt G c := by
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => ?_
    simp only [hGdef, rd_gram_apply]
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (((hZ i a).continuousAt.mul (hw i)).mul (hZ i b).continuousAt)
  have hinv0 : ContinuousAt (fun A : Matrix (Fin 2) (Fin 2) ℝ => A⁻¹) (G c) :=
    Econometrics.Asymptotics.cmt_continuousAt_matrix_inv hdet
  have hinv : ContinuousAt (fun x => (G x)⁻¹) c := hinv0.comp hG
  have hv : ∀ l, ContinuousAt (fun x => ((lpDesign 1 X x)ᵀ *ᵥ fun i => w x i * Y i) l) c :=
    fun l => by
      simp only [mulVec, dotProduct, transpose_apply]
      refine tendsto_finsetSum _ fun i _ => ?_
      exact (hZ i l).continuousAt.mul ((hw i).mul continuousAt_const)
  have e : (fun x => wlsCoef (lpDesign 1 X x) (w x) Y j) =
      fun x => ∑ l, (G x)⁻¹ j l * ((lpDesign 1 X x)ᵀ *ᵥ fun i => w x i * Y i) l := by
    funext x; simp [wlsCoef, hGdef, mulVec, dotProduct]
  rw [e]
  refine tendsto_finsetSum _ fun l _ => ?_
  have hjl : ContinuousAt (fun x => (G x)⁻¹ j l) c :=
    (continuous_apply l).continuousAt.comp ((continuous_apply j).continuousAt.comp hinv)
  exact hjl.mul (hv l)

/-- **(21.2)** (Hansen, p. 749): if `K` is continuous at every `(Xᵢ − c)/h` and both one-sided
designs at `c` are invertible, the one-sided limits of `m̂` at `c` are the intercepts,
`m̂(c+) = [β̂₁(c)]₁` and `m̂(c−) = [β̂₀(c)]₁`, so `θ̂ = m̂(c+) − m̂(c−)`. -/
theorem eq_21_2 {K : ℝ → ℝ} (X Y : Fin n → ℝ) {c h : ℝ}
    (hK : ∀ i, ContinuousAt K ((X i - c) / h))
    (hdet₀ : ((lpDesign 1 X c)ᵀ * diagonal (rdW0 K X c c h) * lpDesign 1 X c).det ≠ 0)
    (hdet₁ : ((lpDesign 1 X c)ᵀ * diagonal (rdW1 K X c c h) * lpDesign 1 X c).det ≠ 0) :
    Tendsto (rdMhat K X Y c h) (𝓝[>] c) (𝓝 (rdCoef1 K X Y c c h 0)) ∧
      Tendsto (rdMhat K X Y c h) (𝓝[<] c) (𝓝 (rdCoef0 K X Y c c h 0)) ∧
      rdEst K X Y c h = Function.rightLim (rdMhat K X Y c h) c -
        Function.leftLim (rdMhat K X Y c h) c := by
  have hw : ∀ (d : ℝ → ℝ) i, ContinuousAt (fun x => K ((X i - x) / h) * d (X i)) c :=
    fun d i => by
      have : ContinuousAt (fun x => (X i - x) / h) c := by fun_prop
      exact (ContinuousAt.comp (f := fun x => (X i - x) / h) (hK i) this).mul continuousAt_const
  have h1 : ContinuousAt (fun x => rdCoef1 K X Y c x h 0) c :=
    rd_wls_continuousAt X Y (w := fun x => rdW1 K X c x h)
      (fun i => hw (fun t => if c ≤ t then 1 else 0) i) hdet₁ 0
  have h0 : ContinuousAt (fun x => rdCoef0 K X Y c x h 0) c :=
    rd_wls_continuousAt X Y (w := fun x => rdW0 K X c x h)
      (fun i => hw (fun t => if t < c then 1 else 0) i) hdet₀ 0
  have hr : Tendsto (rdMhat K X Y c h) (𝓝[>] c) (𝓝 (rdCoef1 K X Y c c h 0)) := by
    refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [rdMhat, not_lt.2 (le_of_lt (Set.mem_Ioi.1 hx))]
  have hl : Tendsto (rdMhat K X Y c h) (𝓝[<] c) (𝓝 (rdCoef0 K X Y c c h 0)) := by
    refine (h0.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [rdMhat, Set.mem_Iio.1 hx]
  exact ⟨hr, hl, by rw [rightLim_eq_of_tendsto hr, leftLim_eq_of_tendsto hl, rdEst]⟩

/-! ### Exactness, unbiasedness and the conditional variance -/

/-- A line `a + b(Xᵢ − c)` is reproduced exactly by weighted least squares on `(1, Xᵢ − c)`. -/
theorem rd_wls_line (X : Fin n → ℝ) (w : Fin n → ℝ) (c a b : ℝ)
    (hdet : IsUnit ((lpDesign 1 X c)ᵀ * diagonal w * lpDesign 1 X c).det) :
    wlsCoef (lpDesign 1 X c) w (fun i => a + b * (X i - c)) = ![a, b] := by
  have e : (fun i => a + b * (X i - c)) = lpDesign 1 X c *ᵥ ![a, b] := by
    funext i
    simp [lpDesign, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [e, wls_reproduces _ _ hdet]

/-- Hansen, pp. 748–749 (and p. 682 for local linear fits): if the data lie on
`a₀ + b₀(x − c)` below the cut-off and on `a₁ + b₁(x − c)` above it, then `θ̂ = a₁ − a₀`
exactly (invertible one-sided designs at `c`). -/
theorem rd_est_line (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h a₀ b₀ a₁ b₁ : ℝ)
    (hY₀ : ∀ i, X i < c → Y i = a₀ + b₀ * (X i - c))
    (hY₁ : ∀ i, c ≤ X i → Y i = a₁ + b₁ * (X i - c))
    (hdet₀ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW0 K X c c h) * lpDesign 1 X c).det)
    (hdet₁ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW1 K X c c h) * lpDesign 1 X c).det) :
    rdEst K X Y c h = a₁ - a₀ := by
  rw [rdEst, rd_coef1_congr K X c c h hY₁, rd_coef0_congr K X c c h hY₀, rdCoef1, rdCoef0,
    rd_wls_line X _ c a₁ b₁ hdet₁, rd_wls_line X _ c a₀ b₀ hdet₀]
  simp

/-- `θ̂ = Σᵢ (A₁ − A₀)₁ᵢ Yᵢ` with `Aⱼ = (Z'WⱼZ)⁻¹Z'Wⱼ`. -/
theorem rd_est_eq_sum (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h : ℝ) :
    rdEst K X Y c h = ∑ i, (wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i -
      wlsMat (lpDesign 1 X c) (rdW0 K X c c h) 0 i) * Y i := by
  simp only [rdEst, rdCoef1, rdCoef0, wlsCoef_eq_mulVec, mulVec, dotProduct, sub_mul,
    Finset.sum_sub_distrib]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hansen, p. 750: conditionally on `X`, with `Yᵢ = m(Xᵢ) + eᵢ` and `E[eᵢ | X] = 0`,
`E[θ̂ | X]` is the estimator applied to the regression function. -/
theorem rd_cond_mean (K : ℝ → ℝ) (X : Fin n → ℝ) (c h : ℝ) (m : Fin n → ℝ)
    {e : Fin n → Ω → ℝ} (hint : ∀ i, Integrable (e i) P) (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) :
    ∫ ω, rdEst K X (fun i => m i + e i ω) c h ∂P = rdEst K X m c h := by
  simp only [rd_est_eq_sum]
  exact fs_mean_linear hint h0 m _

/-- Hansen, pp. 748–750: if `m₀`, `m₁` are linear near the cut-off (on the data), the RD
estimator is conditionally unbiased: `E[θ̂ | X] = a₁ − a₀ = θ`. -/
theorem rd_est_unbiased (K : ℝ → ℝ) (X : Fin n → ℝ) (c h a₀ b₀ a₁ b₁ : ℝ) (m : Fin n → ℝ)
    (hm₀ : ∀ i, X i < c → m i = a₀ + b₀ * (X i - c))
    (hm₁ : ∀ i, c ≤ X i → m i = a₁ + b₁ * (X i - c))
    (hdet₀ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW0 K X c c h) * lpDesign 1 X c).det)
    (hdet₁ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW1 K X c c h) * lpDesign 1 X c).det)
    {e : Fin n → Ω → ℝ} (hint : ∀ i, Integrable (e i) P) (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) :
    ∫ ω, rdEst K X (fun i => m i + e i ω) c h ∂P = a₁ - a₀ := by
  rw [rd_cond_mean K X c h m hint h0, rd_est_line K X m c h a₀ b₀ a₁ b₁ hm₀ hm₁ hdet₀ hdet₁]

/-- Entries of `A = (Z'WZ)⁻¹Z'W` carry the weight: `Aⱼᵢ = ((Z'WZ)⁻¹Z')ⱼᵢ wᵢ`. -/
theorem rd_wlsMat_apply {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ) (j : Fin k)
    (i : Fin n) : wlsMat Z w j i = ((Zᵀ * diagonal w * Z)⁻¹ * Zᵀ) j i * w i := by
  simp only [wlsMat, Matrix.mul_diagonal]

/-- The left and right estimators load on disjoint observations: `A₀₁ᵢA₁₁ᵢ = 0`. -/
theorem rd_wlsMat_disjoint (K : ℝ → ℝ) (X : Fin n → ℝ) (c x h : ℝ) (i : Fin n) :
    wlsMat (lpDesign 1 X x) (rdW0 K X c x h) 0 i *
      wlsMat (lpDesign 1 X x) (rdW1 K X c x h) 0 i = 0 := by
  rw [rd_wlsMat_apply, rd_wlsMat_apply]
  by_cases hc : X i < c
  · simp [rdW1, not_le.2 hc]
  · simp [rdW0, hc]

/-- The first diagonal element of `A diag(σ²) A'`. -/
theorem rd_sandwich_apply {k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (σ2 : Fin n → ℝ) (j : Fin k) :
    (A * diagonal σ2 * Aᵀ) j j = ∑ i, A j i ^ 2 * σ2 i := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Hansen, p. 750 (with Ch 19, p. 690): conditionally on `X`, with uncorrelated errors of
variance `σ²(Xᵢ)`, `var[θ̂ | X] = [V₀]₁₁ + [V₁]₁₁`, where
`Vⱼ = (Z'WⱼZ)⁻¹(Z'WⱼD WⱼZ)(Z'WⱼZ)⁻¹` is the conditional covariance of `β̂ⱼ(c)` (Ch 19's
`wls_cond_cov`): the two one-sided fits use disjoint observations. -/
theorem rd_cond_var (K : ℝ → ℝ) (X : Fin n → ℝ) (c h : ℝ) (m σ2 : Fin n → ℝ)
    {e : Fin n → Ω → ℝ} (he : ∀ i, MemLp (e i) 2 P) (hunc : ∀ i j, i ≠ j → cov[e i, e j; P] = 0)
    (hvar : ∀ i, Var[e i; P] = σ2 i) :
    Var[fun ω => rdEst K X (fun i => m i + e i ω) c h; P] =
      (wlsMat (lpDesign 1 X c) (rdW0 K X c c h) * diagonal σ2 *
          (wlsMat (lpDesign 1 X c) (rdW0 K X c c h))ᵀ) 0 0 +
        (wlsMat (lpDesign 1 X c) (rdW1 K X c c h) * diagonal σ2 *
          (wlsMat (lpDesign 1 X c) (rdW1 K X c c h))ᵀ) 0 0 := by
  simp only [rd_est_eq_sum]
  set a : Fin n → ℝ := fun i => wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i -
    wlsMat (lpDesign 1 X c) (rdW0 K X c c h) 0 i with ha
  have hmeas : AEMeasurable (fun ω => ∑ i, a i * (m i + e i ω)) P :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      (((memLp_const (m i)).add (he i)).const_mul _).aemeasurable
  rw [← covariance_self hmeas, fs_cov_linear he hunc, rd_sandwich_apply, rd_sandwich_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := rd_wlsMat_disjoint K X c c h i
  rw [hvar i, ha]
  linear_combination (-2 * σ2 i) * hd

/-! ### The variance estimator (p. 751) -/

/-- Hansen, p. 751: the covariance estimator `V̂ⱼ = (Σ KᵢZᵢZᵢ')⁻¹(Σ Kᵢ²ZᵢZᵢ'ẽᵢ²)(Σ KᵢZᵢZᵢ')⁻¹`
of the one-sided fit with weights `w` and prediction errors `ẽ`, in the form `A diag(ẽ²) A'`. -/
noncomputable def rdVhat (X : Fin n → ℝ) (c : ℝ) (w et : Fin n → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  wlsMat (lpDesign 1 X c) w * diagonal (fun i => et i ^ 2) * (wlsMat (lpDesign 1 X c) w)ᵀ

/-- Hansen, p. 751, corrected: the variance estimator `[V̂₀]₁₁ + [V̂₁]₁₁` for `θ̂`. -/
noncomputable def rdVarHat (K : ℝ → ℝ) (X : Fin n → ℝ) (c h : ℝ) (et : Fin n → ℝ) : ℝ :=
  rdVhat X c (rdW0 K X c c h) et 0 0 + rdVhat X c (rdW1 K X c c h) et 0 0

/-- Hansen, p. 751: `V̂ⱼ` has the printed sandwich form `(Z'WZ)⁻¹(Z'W diag(ẽ²) WZ)(Z'WZ)⁻¹`
(with `Wᵢᵢ = Kᵢ1{·}`, so `Wᵢᵢ² = Kᵢ²1{·}`). -/
theorem rd_varHat_sandwich (X : Fin n → ℝ) (c : ℝ) (w et : Fin n → ℝ) :
    rdVhat X c w et = ((lpDesign 1 X c)ᵀ * diagonal w * lpDesign 1 X c)⁻¹ *
      ((lpDesign 1 X c)ᵀ * diagonal w * diagonal (fun i => et i ^ 2) * diagonal w *
        lpDesign 1 X c) * ((lpDesign 1 X c)ᵀ * diagonal w * lpDesign 1 X c)⁻¹ :=
  wls_sandwich _ _ _

/-- Hansen, p. 751: the variance estimator is the plug-in `Σᵢ (A₁ − A₀)₁ᵢ² ẽᵢ²` of the
conditional variance `rd_cond_var`. -/
theorem rd_varHat_eq_sum (K : ℝ → ℝ) (X : Fin n → ℝ) (c h : ℝ) (et : Fin n → ℝ) :
    rdVarHat K X c h et = ∑ i, (wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i -
      wlsMat (lpDesign 1 X c) (rdW0 K X c c h) 0 i) ^ 2 * et i ^ 2 := by
  rw [rdVarHat, rdVhat, rdVhat, rd_sandwich_apply, rd_sandwich_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (2 * et i ^ 2) * rd_wlsMat_disjoint K X c c h i

/-- Hansen, p. 751: `V̂ⱼ ≥ 0` (Ch 19's `eq_19_18_posSemidef`), so the variance estimator is
nonnegative and its square root is a standard error. -/
theorem rd_varHat_nonneg (K : ℝ → ℝ) (X : Fin n → ℝ) (c h : ℝ) (et : Fin n → ℝ) :
    0 ≤ rdVarHat K X c h et :=
  add_nonneg (eq_19_18_posSemidef _ _ et).diag_nonneg (eq_19_18_posSemidef _ _ et).diag_nonneg

/-- The intercept row of `A = (Z'WZ)⁻¹Z'W` sums to one when `Z'WZ` is invertible. -/
theorem rd_wlsMat_row_sum (X : Fin n → ℝ) (c : ℝ) (w : Fin n → ℝ)
    (hdet : IsUnit ((lpDesign 1 X c)ᵀ * diagonal w * lpDesign 1 X c).det) :
    ∑ i, wlsMat (lpDesign 1 X c) w 0 i = 1 := by
  have h1 : wlsMat (lpDesign 1 X c) w * lpDesign 1 X c = 1 := by
    rw [wlsMat, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (lpDesign 1 X c)ᵀ]
    exact Matrix.nonsing_inv_mul _ hdet
  have h2 := congrFun (congrFun h1 0) 0
  simpa [Matrix.mul_apply, lpDesign] using h2

/-- Hansen, p. 751, printed "`[V̂₀]₁₁ + [V̂₀]₁₁`" is wrong (it should be `[V̂₀]₁₁ + [V̂₁]₁₁`):
for every sample whose right design at `c` is invertible, prediction errors that vanish below
the cut-off and equal one above it give `[V̂₀]₁₁ + [V̂₀]₁₁ = 0` while the variance estimator
`[V̂₀]₁₁ + [V̂₁]₁₁` is positive. -/
theorem rd_varHat_printed_false (K : ℝ → ℝ) (X : Fin n → ℝ) (c h : ℝ)
    (hdet₁ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW1 K X c c h) * lpDesign 1 X c).det) :
    let et : Fin n → ℝ := fun i => if c ≤ X i then 1 else 0
    rdVhat X c (rdW0 K X c c h) et 0 0 + rdVhat X c (rdW0 K X c c h) et 0 0 = 0 ∧
      0 < rdVarHat K X c h et := by
  intro et
  have hA : ∀ (w : Fin n → ℝ) i, wlsMat (lpDesign 1 X c) w 0 i ^ 2 * et i ^ 2 =
      wlsMat (lpDesign 1 X c) w 0 i ^ 2 * et i := fun w i => by
    simp only [et]; split_ifs <;> simp
  have h0 : rdVhat X c (rdW0 K X c c h) et 0 0 = 0 := by
    rw [rdVhat, rd_sandwich_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [rd_wlsMat_apply]
    by_cases hc : X i < c
    · simp [et, not_le.2 hc]
    · simp [rdW0, hc]
  refine ⟨by rw [h0, add_zero], ?_⟩
  rw [rdVarHat, h0, zero_add, rdVhat, rd_sandwich_apply]
  have hsum := rd_wlsMat_row_sum X c _ hdet₁
  have hright : ∀ i, wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i * et i =
      wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i := fun i => by
    rw [rd_wlsMat_apply]
    by_cases hc : c ≤ X i
    · simp [et, hc]
    · simp [rdW1, hc]
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i ≠ 0 := by
    by_contra hne
    have h0' : ∀ i ∈ Finset.univ, wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i = 0 :=
      fun i hi => by
        by_contra h'
        exact hne ⟨i, hi, h'⟩
    rw [Finset.sum_eq_zero h0'] at hsum
    exact zero_ne_one hsum
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i =>
    wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i ^ 2 * et i ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))
  have : wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i ^ 2 * et i ^ 2 =
      wlsMat (lpDesign 1 X c) (rdW1 K X c c h) 0 i ^ 2 := by
    rw [← mul_pow, hright]
  simp only [this]
  positivity

/-- Non-vacuity of the invertibility hypotheses: the sample `X = (−2, −1, 1, 2)`, `c = 0` with
the constant kernel has one-sided Gram matrices `[[2, ∓3], [∓3, 5]]` of determinant one. -/
theorem rd_design_instance :
    let X : Fin 4 → ℝ := ![-2, -1, 1, 2]
    IsUnit ((lpDesign 1 X 0)ᵀ * diagonal (rdW0 (fun _ => 1) X 0 0 1) * lpDesign 1 X 0).det ∧
      IsUnit ((lpDesign 1 X 0)ᵀ * diagonal (rdW1 (fun _ => 1) X 0 0 1) *
        lpDesign 1 X 0).det := by
  intro X
  constructor <;>
  · rw [isUnit_iff_ne_zero, det_fin_two]
    simp only [rd_gram_apply, Fin.sum_univ_four, rdW0, rdW1, lpDesign, X]
    norm_num

/-! ### Rescaling the kernel -/

/-- Weighted least squares is invariant to scaling all weights by `s ≠ 0`. -/
theorem rd_wls_smul {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w Y : Fin n → ℝ) {s : ℝ}
    (hs : s ≠ 0) : wlsCoef Z (fun i => s * w i) Y = wlsCoef Z w Y := by
  have hG : Zᵀ * diagonal (fun i => s * w i) * Z = s • (Zᵀ * diagonal w * Z) := by
    have : diagonal (fun i => s * w i) = s • diagonal w := by
      ext i j; by_cases hij : i = j <;> simp [diagonal, hij]
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
  have hv : (Zᵀ *ᵥ fun i => s * w i * Y i) = s • (Zᵀ *ᵥ fun i => w i * Y i) := by
    rw [← mulVec_smul]; congr 1; funext i; simp [smul_eq_mul, mul_assoc]
  rw [wlsCoef, wlsCoef, hG, hv, mulVec_smul]
  by_cases hd : IsUnit (Zᵀ * diagonal w * Z).det
  · have hinv : Invertible s := invertibleOfNonzero hs
    rw [Matrix.inv_smul _ s hd, invOf_eq_inv, smul_mulVec, smul_smul, mul_inv_cancel₀ hs,
      one_smul]
  · have hd' : ¬ IsUnit (s • (Zᵀ * diagonal w * Z)).det := by
      rw [det_smul]
      exact fun hu => hd ((IsUnit.mul_iff.1 hu).2)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hd, Matrix.nonsing_inv_apply_not_isUnit _ hd']
    simp

/-- Hansen, p. 750, footnote 2: rescaling the kernel to `K_s(u) = sK(su)` (Ch 19's
`kernRescale`) gives the same RD estimate as `K` with bandwidth `h/s`. -/
theorem rd_est_rescale (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h : ℝ) {s : ℝ} (hs : s ≠ 0) :
    rdEst (kernRescale K s) X Y c h = rdEst K X Y c (h / s) := by
  have e : ∀ i, kernRescale K s ((X i - c) / h) = s * K ((X i - c) / (h / s)) := fun i => by
    rw [kernRescale, div_div_eq_mul_div, mul_div_assoc', mul_comm s (X i - c)]
  have e0 : rdW0 (kernRescale K s) X c c h = fun i => s * rdW0 K X c c (h / s) i := by
    funext i; simp only [rdW0, e]; ring
  have e1 : rdW1 (kernRescale K s) X c c h = fun i => s * rdW1 K X c c (h / s) i := by
    funext i; simp only [rdW1, e]; ring
  simp only [rdEst, rdCoef0, rdCoef1, e0, e1, rd_wls_smul _ _ _ hs]

end Hansen.RegressionDiscontinuity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A simple RD estimator: the window regression (21.4)

Hansen, *Econometrics* (2022), §21.8, pp. 754–755, and Exercise 21.4, p. 758.

The regression (21.4), `Y = β₀ + β₁X + β₃(X − c)D + θD + e` with `D = 1{X ≥ c}`, estimated by
least squares on the window `|X − c| ≤ h`, is weighted least squares on the full sample with the
design `(1, X, (X − c)D, D)` (`rdSimpleDesign`) and the 0/1 window weights (`rdWin`); the
coefficient vector is ordered `(β₀, β₁, β₃, θ)`. The unnormalized rectangular kernel is
`K(u) = 1/2` for `|u| ≤ 1` (`rectU`, p. 752).

Proved (Exercise 21.4):
* the window sum of squares splits into the two one-sided local linear criteria with the
  rectangular kernel, after the reparametrisation `(β₀ + β₁c, β₁)` below the cut-off and
  `(β₀ + β₁c + θ, β₁ + β₃)` above it (`simple_wssr_split`);
* hence, when both one-sided designs are invertible, the window regression has a unique
  least-squares solution, its normal equations are nonsingular, and its `θ̂` equals the
  rectangular-kernel local linear RD estimator `θ̂ = [β̂₁(c)]₁ − [β̂₀(c)]₁` (`exercise_21_4`,
  with `simple_gram_isUnit` for weighted least squares in general);
* the heteroskedasticity-robust (White) variance of `θ̂` from the window regression is the RD
  variance estimator `[V̂₀]₁₁ + [V̂₁]₁₁` of p. 751 with the same residuals (`simple_se_eq`),
  so "inference can proceed conventionally using regression standard errors" (p. 755).
-/

namespace Hansen.RegressionDiscontinuity

open Matrix Finset

open Hansen.NonparametricRegression

variable {n : ℕ}

/-- Hansen, p. 752: the unnormalized rectangular kernel `K(u) = 1/2` for `|u| ≤ 1`. -/
noncomputable def rectU (u : ℝ) : ℝ := if |u| ≤ 1 then 1 / 2 else 0

/-- Hansen, (21.4), p. 754: the regressors `(1, X, (X − c)D, D)` with `D = 1{X ≥ c}`. -/
noncomputable def rdSimpleDesign (X : Fin n → ℝ) (c : ℝ) : Matrix (Fin n) (Fin 4) ℝ :=
  fun i => ![1, X i, (X i - c) * (if c ≤ X i then 1 else 0), if c ≤ X i then 1 else 0]

/-- Hansen, p. 755: the window indicator `1{|Xᵢ − c| ≤ h}`. -/
noncomputable def rdWin (X : Fin n → ℝ) (c h : ℝ) : Fin n → ℝ :=
  fun i => if |X i - c| ≤ h then 1 else 0

/-- The reparametrisation below the cut-off: `(β₀ + β₁c, β₁)`. -/
def simpleTL (c : ℝ) (β : Fin 4 → ℝ) : Fin 2 → ℝ := ![β 0 + β 1 * c, β 1]

/-- The reparametrisation above the cut-off: `(β₀ + β₁c + θ, β₁ + β₃)`. -/
def simpleTR (c : ℝ) (β : Fin 4 → ℝ) : Fin 2 → ℝ := ![β 0 + β 1 * c + β 3, β 1 + β 2]

/-- `rectU((Xᵢ − c)/h) = 1/2 · 1{|Xᵢ − c| ≤ h}` for `h > 0`. -/
theorem simple_rectU_eq (X : Fin n → ℝ) (c : ℝ) {h : ℝ} (hh : 0 < h) (i : Fin n) :
    rectU ((X i - c) / h) = 1 / 2 * rdWin X c h i := by
  unfold rectU rdWin
  simp only [abs_div, abs_of_pos hh, div_le_one hh]
  split_ifs <;> norm_num

/-- Exercise 21.4, the key identity: the window sum of squares of (21.4) at `β` is twice the
sum of the two one-sided rectangular-kernel local linear criteria at `(β₀ + β₁c, β₁)` and
`(β₀ + β₁c + θ, β₁ + β₃)`. -/
theorem simple_wssr_split (X Y : Fin n → ℝ) (c : ℝ) {h : ℝ} (hh : 0 < h) (β : Fin 4 → ℝ) :
    wssr (rdSimpleDesign X c) (rdWin X c h) Y β =
      2 * (wssr (lpDesign 1 X c) (rdW0 rectU X c c h) Y (simpleTL c β) +
        wssr (lpDesign 1 X c) (rdW1 rectU X c c h) Y (simpleTR c β)) := by
  unfold wssr
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rdW0, rdW1, simple_rectU_eq X c hh i]
  simp only [rdSimpleDesign, simpleTL, simpleTR, lpDesign, mulVec, dotProduct,
    Fin.sum_univ_four]
  by_cases hc : c ≤ X i
  · simp [hc, not_lt.2 hc]
    ring
  · simp [hc, not_le.1 hc]
    ring

/-- Weighted least squares with a unique minimiser has nonsingular normal equations: if some
`β*` is the only minimiser of `Σ wᵢ(Yᵢ − Zᵢ'β)²` (`w ≥ 0`), then `Z'WZ` is invertible. -/
theorem simple_gram_isUnit {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (Y : Fin n → ℝ) (β : Fin k → ℝ)
    (huniq : ∀ b, wssr Z w Y b = wssr Z w Y β → b = β) :
    IsUnit (Zᵀ * diagonal w * Z).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hG : (Zᵀ * diagonal w * Z) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  have hq : ∑ i, w i * (Z *ᵥ (u - v)) i ^ 2 = 0 := by
    have : (u - v) ⬝ᵥ ((Zᵀ * diagonal w * Z) *ᵥ (u - v)) = 0 := by rw [hG, dotProduct_zero]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
    rw [← this]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hz : ∀ i, w i * (Z *ᵥ (u - v)) i = 0 := fun i => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)).1
      hq i (Finset.mem_univ i)
    rcases mul_eq_zero.1 h0 with h | h
    · simp [h]
    · simp [pow_eq_zero_iff two_ne_zero |>.1 h]
  have hs : ∀ b, wssr Z w Y (b + (u - v)) = wssr Z w Y b := fun b => by
    unfold wssr
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_add, Pi.add_apply]
    linear_combination (2 * ((Z *ᵥ b) i - Y i) + (Z *ᵥ (u - v)) i) * hz i
  have h1 := huniq (β + (u - v)) (hs β)
  have : u - v = 0 := by
    have := congrArg (fun x => x - β) h1
    simpa using this
  exact sub_eq_zero.1 this

/-- **Exercise 21.4** (Hansen, p. 758; §21.8, pp. 754–755). With `h > 0` and both one-sided
rectangular-kernel designs at `c` invertible, let `β̂₀ = β̂₀(c)`, `β̂₁ = β̂₁(c)` be the one-sided
local linear fits with the rectangular kernel and bandwidth `h`. Then the window regression
(21.4) has nonsingular normal equations, its least squares coefficients are
`(β̂₀₁ − cβ̂₀₂, β̂₀₂, β̂₁₂ − β̂₀₂, β̂₁₁ − β̂₀₁)`, and in particular its `θ̂` is the local linear RD
estimator with the rectangular kernel. -/
theorem exercise_21_4 (X Y : Fin n → ℝ) (c : ℝ) {h : ℝ} (hh : 0 < h)
    (hdet₀ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW0 rectU X c c h) * lpDesign 1 X c).det)
    (hdet₁ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW1 rectU X c c h) * lpDesign 1 X c).det) :
    IsUnit ((rdSimpleDesign X c)ᵀ * diagonal (rdWin X c h) * rdSimpleDesign X c).det ∧
      wlsCoef (rdSimpleDesign X c) (rdWin X c h) Y =
        ![rdCoef0 rectU X Y c c h 0 - c * rdCoef0 rectU X Y c c h 1, rdCoef0 rectU X Y c c h 1,
          rdCoef1 rectU X Y c c h 1 - rdCoef0 rectU X Y c c h 1,
          rdCoef1 rectU X Y c c h 0 - rdCoef0 rectU X Y c c h 0] ∧
      wlsCoef (rdSimpleDesign X c) (rdWin X c h) Y 3 = rdEst rectU X Y c h := by
  have hK : ∀ u, 0 ≤ rectU u := fun u => by unfold rectU; split_ifs <;> norm_num
  set a := rdCoef0 rectU X Y c c h with ha
  set b := rdCoef1 rectU X Y c c h with hb
  set βs : Fin 4 → ℝ := ![a 0 - c * a 1, a 1, b 1 - a 1, b 0 - a 0] with hβs
  have hTL : simpleTL c βs = a := by
    ext j; fin_cases j <;> simp [simpleTL, hβs]; ring
  have hTR : simpleTR c βs = b := by
    ext j; fin_cases j <;> simp [simpleTR, hβs]; ring
  have hmin0 := rd_coef0_min hK X Y c c h hdet₀
  have hmin1 := rd_coef1_min hK X Y c c h hdet₁
  have hle : ∀ β, wssr (rdSimpleDesign X c) (rdWin X c h) Y βs ≤
      wssr (rdSimpleDesign X c) (rdWin X c h) Y β := fun β => by
    rw [simple_wssr_split X Y c hh, simple_wssr_split X Y c hh, hTL, hTR]
    have := (hmin0 (simpleTL c β)).1
    have := (hmin1 (simpleTR c β)).1
    linarith
  have huniq : ∀ β, wssr (rdSimpleDesign X c) (rdWin X c h) Y β =
      wssr (rdSimpleDesign X c) (rdWin X c h) Y βs → β = βs := fun β hβ => by
    rw [simple_wssr_split X Y c hh, simple_wssr_split X Y c hh, hTL, hTR] at hβ
    have h0 := (hmin0 (simpleTL c β)).1
    have h1 := (hmin1 (simpleTR c β)).1
    have e0 := (hmin0 (simpleTL c β)).2 (by linarith)
    have e1 := (hmin1 (simpleTR c β)).2 (by linarith)
    have c00 := congrFun e0 0
    have c01 := congrFun e0 1
    have c10 := congrFun e1 0
    have c11 := congrFun e1 1
    simp only [simpleTL, simpleTR, Matrix.cons_val_zero, Matrix.cons_val_one] at c00 c01 c10 c11
    rw [← ha] at c00 c01
    rw [← hb] at c10 c11
    rw [c01] at c00 c10 c11
    ext j; fin_cases j <;> simp [hβs] <;> linarith
  have hw : ∀ i, 0 ≤ rdWin X c h i := fun i => by unfold rdWin; split_ifs <;> norm_num
  have hdet := simple_gram_isUnit _ hw Y βs huniq
  have hols := wls_min (rdSimpleDesign X c) hw Y hdet βs
  have heq : wlsCoef (rdSimpleDesign X c) (rdWin X c h) Y = βs :=
    huniq _ (le_antisymm hols.1 (hle _))
  refine ⟨hdet, heq, ?_⟩
  rw [heq, rdEst]
  simp [hβs, ha, hb]

/-- Hansen, p. 755: "inference can proceed conventionally using regression standard errors".
The White (HC0) variance of `θ̂` from the window regression, `[A diag(ê²) A']₄₄` with
`A = (Z'WZ)⁻¹Z'W`, equals the RD variance estimator `[V̂₀]₁₁ + [V̂₁]₁₁` (p. 751, rectangular
kernel) computed from the same residuals `ê`. -/
theorem simple_se_eq (X : Fin n → ℝ) (c : ℝ) {h : ℝ} (hh : 0 < h)
    (hdet₀ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW0 rectU X c c h) * lpDesign 1 X c).det)
    (hdet₁ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW1 rectU X c c h) * lpDesign 1 X c).det)
    (et : Fin n → ℝ) :
    (wlsMat (rdSimpleDesign X c) (rdWin X c h) * diagonal (fun i => et i ^ 2) *
        (wlsMat (rdSimpleDesign X c) (rdWin X c h))ᵀ) 3 3 = rdVarHat rectU X c h et := by
  have hrow : ∀ i, wlsMat (rdSimpleDesign X c) (rdWin X c h) 3 i =
      wlsMat (lpDesign 1 X c) (rdW1 rectU X c c h) 0 i -
        wlsMat (lpDesign 1 X c) (rdW0 rectU X c c h) 0 i := fun i => by
    have h1 := (exercise_21_4 X (Pi.single i 1) c hh hdet₀ hdet₁).2.2
    rw [wlsCoef_eq_mulVec, rd_est_eq_sum] at h1
    simpa [mulVec, dotProduct, Pi.single_apply] using h1
  rw [rd_sandwich_apply, rd_varHat_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hrow]

end Hansen.RegressionDiscontinuity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Estimation of the fuzzy RD design

Hansen, *Econometrics* (2022), §21.11, pp. 757–758. The FRD estimator (21.7) is
`θ̂ = (m̂(c+) − m̂(c−))/(p̂(c+) − p̂(c−))`, the ratio of the sharp RD estimates (§21.4) with the
outcome `Y` and with the treatment indicator `D` as dependent variables (`frdEst`; numerator
and denominator bandwidths `h` and `b`).

Proved:
* the RD estimator is linear in the outcome (`rd_est_linear`); with a sharp design
  (`Dᵢ = 1{Xᵢ ≥ c}`) the denominator is exactly one, so (21.7) generalises the sharp estimator
  (`frd_sharp`);
* with a common bandwidth, `θ̂ − θ = θ̂_RD(Y − θD)/(p̂(c+) − p̂(c−))`: the numerator is the sharp RD
  estimator for the outcome `Y − θD` (`frd_linearize`);
* the "locally weighted IV" reading of p. 758, corrected (it is `Y` on `D` instrumented by
  `1{X ≥ c}`, not `Y` on `X` instrumented by `D`): with the rectangular window and local
  constant fits, the FRD ratio is the IV (Wald) estimator of the slope of `Y` on `D` with
  instrument `1{X ≥ c}` on the window (`frd_wald_eq_iv`, a corollary of Hansen Ch 12's
  `eq_12_28`);
* asymptotics by Slutsky: if `rₙ(m̂ₙ(c+) − m̂ₙ(c−) − θ(p̂ₙ(c+) − p̂ₙ(c−))) →d ξ` and
  `p̂ₙ(c+) − p̂ₙ(c−) →p Δp ≠ 0`, then `rₙ(θ̂ₙ − θ) →d ξ/Δp` (`frd_tendstoInDistribution`), normal
  when `ξ` is (`frd_limit_gaussian`);
* standard errors: the asymptotic variance is
  `(V_mm − 2θV_mp + θ²V_pp)/Δp²` (`frd_avar_eq`); the printed standard error
  `s(m̂(c+) − m̂(c−))/|p̂(c+) − p̂(c−)|` (p. 758) matches it exactly when
  `θ(θV_pp − 2V_mp) = 0`, e.g. at `θ = 0` (`frd_se_printed_iff`), and not in general
  (`frd_se_printed_false`).
-/

namespace Hansen.RegressionDiscontinuity

open Matrix Finset Filter Topology MeasureTheory ProbabilityTheory

open Hansen.NonparametricRegression

variable {n : ℕ}

/-- Hansen, (21.7), p. 757: the FRD estimator
`θ̂ = (m̂(c+) − m̂(c−))/(p̂(c+) − p̂(c−))`, with bandwidth `h` for the outcome and `b` for the
treatment. -/
noncomputable def frdEst (K : ℝ → ℝ) (X Y D : Fin n → ℝ) (c h b : ℝ) : ℝ :=
  rdEst K X Y c h / rdEst K X D c b

/-- The RD estimator is linear in the outcome. -/
theorem rd_est_linear (K : ℝ → ℝ) (X Y D : Fin n → ℝ) (c h α β : ℝ) :
    rdEst K X (fun i => α * Y i + β * D i) c h = α * rdEst K X Y c h + β * rdEst K X D c h := by
  simp only [rd_est_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Hansen, p. 757: "this generalizes the sharp RDD estimator, for in that case
`p(c+) − p(c−) = 1`": with `Dᵢ = 1{Xᵢ ≥ c}` the estimated jump in the treatment probability is
exactly one, so `θ̂_FRD = θ̂_RD` (invertible one-sided designs at `c`). -/
theorem frd_sharp (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h b : ℝ)
    (hdet₀ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW0 K X c c b) * lpDesign 1 X c).det)
    (hdet₁ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW1 K X c c b) * lpDesign 1 X c).det) :
    rdEst K X (fun i => if c ≤ X i then 1 else 0) c b = 1 ∧
      frdEst K X Y (fun i => if c ≤ X i then 1 else 0) c h b = rdEst K X Y c h := by
  have h1 : rdEst K X (fun i => if c ≤ X i then 1 else 0) c b = 1 := by
    rw [rd_est_line K X _ c b 0 0 1 0 (fun i hi => by simp [not_le.2 hi])
      (fun i hi => by simp [hi]) hdet₀ hdet₁]
    norm_num
  exact ⟨h1, by rw [frdEst, h1, div_one]⟩

/-- Hansen, p. 758: with a common bandwidth and `p̂(c+) ≠ p̂(c−)`,
`θ̂ − θ = θ̂_RD(Y − θD)/(p̂(c+) − p̂(c−))`, the sharp RD estimate for the outcome `Y − θD` divided
by the estimated jump in the treatment probability. -/
theorem frd_linearize (K : ℝ → ℝ) (X Y D : Fin n → ℝ) (c h θ : ℝ)
    (hD : rdEst K X D c h ≠ 0) :
    frdEst K X Y D c h h - θ = rdEst K X (fun i => Y i - θ * D i) c h / rdEst K X D c h := by
  have e : rdEst K X (fun i => Y i - θ * D i) c h = rdEst K X Y c h - θ * rdEst K X D c h := by
    have := rd_est_linear K X Y D c h 1 (-θ)
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at this
    rw [this]
  rw [e, frdEst]
  field_simp

/-- Hansen, pp. 757–758, the IV reading corrected: on a window sample `m` with treatment `D`,
outcome `Y` and the binary instrument `T = 1{X ≥ c}`, the local constant FRD ratio
`(Ȳ_{T=1} − Ȳ_{T=0})/(D̄_{T=1} − D̄_{T=0})` is the IV estimator of the slope of `Y` on `D` with
instrument `T` (Hansen Ch 12's Wald estimator `eq_12_28`), when both sides of the cut-off are
represented. -/
theorem frd_wald_eq_iv {m : Type*} [Fintype m] [Nonempty m] (T D Y : m → ℝ)
    (h1 : ∑ i, T i ≠ 0) (h0 : ∑ i, (1 - T i) ≠ 0) :
    ((∑ i, T i * Y i) / ∑ i, T i - (∑ i, (1 - T i) * Y i) / ∑ i, (1 - T i)) /
        ((∑ i, T i * D i) / ∑ i, T i - (∑ i, (1 - T i) * D i) / ∑ i, (1 - T i)) =
      (∑ i, (T i - (Fintype.card m : ℝ)⁻¹ * ∑ i', T i') *
          (Y i - (Fintype.card m : ℝ)⁻¹ * ∑ i', Y i')) /
        (∑ i, (T i - (Fintype.card m : ℝ)⁻¹ * ∑ i', T i') *
          (D i - (Fintype.card m : ℝ)⁻¹ * ∑ i', D i')) :=
  (Hansen.InstrumentalVariables.eq_12_28 T D Y h1 h0).symm

/-! ### Asymptotic distribution by Slutsky's theorem -/

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- Hansen, p. 758: if the linearised numerator `rₙ(Aₙ − θBₙ)` (the RD estimator of the outcome
`Y − θD` scaled by `rₙ = √(nh)`, `frd_linearize`) converges in distribution to `ξ` and the
estimated jump `Bₙ = p̂ₙ(c+) − p̂ₙ(c−)` converges in probability to `Δp ≠ 0`, then the FRD
estimator `Aₙ/Bₙ` satisfies `rₙ(Aₙ/Bₙ − θ) →d ξ/Δp`. -/
theorem frd_tendstoInDistribution {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {A B : ℕ → Ω → ℝ} (hA : ∀ k, Measurable (A k))
    (hB : ∀ k, Measurable (B k)) {r : ℕ → ℝ} {θ Δ : ℝ} (hΔ : Δ ≠ 0) {ξ : Ω' → ℝ}
    (hT : TendstoInDistribution (fun k ω => r k * (A k ω - θ * B k ω)) atTop ξ (fun _ => P) P')
    (hBp : TendstoInMeasure P B atTop (fun _ => Δ)) :
    TendstoInDistribution (fun k ω => r k * (A k ω / B k ω - θ)) atTop (fun ω => ξ ω / Δ)
      (fun _ => P) P' := by
  set T : ℕ → Ω → ℝ := fun k ω => r k * (A k ω - θ * B k ω) with hTdef
  have hTm : ∀ k, Measurable (T k) := fun k =>
    measurable_const.mul ((hA k).sub (measurable_const.mul (hB k)))
  -- step 1: `T/Δ →d ξ/Δ`
  have h1 : TendstoInDistribution (fun k ω => T k ω / Δ) atTop (fun ω => ξ ω / Δ)
      (fun _ => P) P' := hT.continuous_comp (g := fun x => x / Δ) (continuous_id.div_const Δ)
  -- step 2: `T(1/B − 1/Δ) →p 0`
  have hinv : TendstoInMeasure P (fun k ω => (B k ω)⁻¹ - Δ⁻¹) atTop (fun _ => 0) := by
    have := Econometrics.Asymptotics.theorem_6_6 hBp (g := fun y => y⁻¹ - Δ⁻¹)
      ((continuousAt_inv₀ hΔ).sub continuousAt_const)
    simpa using this
  have hOp := Econometrics.Asymptotics.stochorder_isOpOne_of_tendstoInDistribution hT
  have h2 : TendstoInMeasure P (fun k ω => ((B k ω)⁻¹ - Δ⁻¹) * T k ω) atTop 0 :=
    Econometrics.Asymptotics.stochorder_isop_mul_isOpOne hinv hOp
  -- step 3: the remainder vanishes off `{B = 0}`, whose probability tends to zero
  set R : ℕ → Ω → ℝ := fun k ω => r k * (A k ω / B k ω - θ) - T k ω / B k ω with hRdef
  have hR0 : ∀ k ω, B k ω ≠ 0 → R k ω = 0 := fun k ω hb => by
    simp only [hRdef, hTdef]; field_simp; ring
  have hR : TendstoInMeasure P R atTop 0 := by
    intro ε hε
    have hB' := hBp (ENNReal.ofReal |Δ|) (by simpa using hΔ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB'
      (fun k => bot_le) fun k => measure_mono fun ω hω => ?_
    by_contra hc
    have hb : B k ω ≠ 0 := fun h0 => hc (by
      change ENNReal.ofReal |Δ| ≤ edist (B k ω) Δ
      rw [h0, edist_dist, dist_zero_left, Real.norm_eq_abs])
    have h' : ε ≤ edist (R k ω) 0 := hω
    rw [hR0 k ω hb, edist_self] at h'
    exact hε.ne' (nonpos_iff_eq_zero.1 h')
  -- combine
  have hm2 : ∀ k, AEMeasurable (fun ω => ((B k ω)⁻¹ - Δ⁻¹) * T k ω) P := fun k =>
    (((hB k).inv.sub measurable_const).mul (hTm k)).aemeasurable
  have hmR : ∀ k, AEMeasurable (R k) P := fun k =>
    ((measurable_const.mul (((hA k).div (hB k)).sub measurable_const)).sub
      ((hTm k).div (hB k))).aemeasurable
  have h3 := Econometrics.Asymptotics.eq_2_1_7
    (Econometrics.Asymptotics.eq_2_1_7 h1 h2 hm2) hR hmR
  have e : (fun k ω => r k * (A k ω / B k ω - θ)) =
      fun k ω => T k ω / Δ + ((B k ω)⁻¹ - Δ⁻¹) * T k ω + R k ω := by
    funext k ω; simp only [hRdef]; ring
  rw [e]
  exact h3

/-- Hansen, p. 758: if the limit `ξ` of the linearised numerator is `N(0, v)`, the limit `ξ/Δp`
of `rₙ(θ̂ₙ − θ)` is `N(0, v/Δp²)`. -/
theorem frd_limit_gaussian {P' : Measure Ω'} {ξ : Ω' → ℝ} (hξ : AEMeasurable ξ P') {v : NNReal}
    (hlaw : P'.map ξ = gaussianReal 0 v) (Δ : ℝ) :
    P'.map (fun ω => ξ ω / Δ) = gaussianReal 0 (v / ⟨Δ ^ 2, sq_nonneg _⟩) := by
  have e : (fun ω => ξ ω / Δ) = (· / Δ) ∘ ξ := rfl
  rw [e, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hξ, hlaw,
    gaussianReal_map_div_const, zero_div]
  rfl

/-- Hansen, p. 758: the asymptotic variance of the FRD estimator, the variance of
`(ξ_m − θξ_p)/Δp` for the joint limit `(ξ_m, ξ_p)` of the two discontinuity estimators. -/
noncomputable def frdAvar (Vmm Vmp Vpp θ Δ : ℝ) : ℝ := (Vmm - 2 * θ * Vmp + θ ^ 2 * Vpp) / Δ ^ 2

/-- Hansen, p. 758 (delta method): `var[(ξ_m − θξ_p)/Δp] = (V_mm − 2θV_mp + θ²V_pp)/Δp²`. -/
theorem frd_avar_eq {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξm ξp : Ω' → ℝ}
    (hm : MemLp ξm 2 P') (hp : MemLp ξp 2 P') (θ Δ : ℝ) :
    Var[fun ω => (ξm ω - θ * ξp ω) / Δ; P'] =
      frdAvar Var[ξm; P'] cov[ξm, ξp; P'] Var[ξp; P'] θ Δ := by
  have e : (fun ω => (ξm ω - θ * ξp ω) / Δ) = fun ω => Δ⁻¹ * (ξm ω - θ * ξp ω) := by
    funext ω; rw [div_eq_inv_mul]
  rw [e, variance_const_mul, variance_fun_sub hm (hp.const_mul θ), variance_const_mul,
    covariance_const_mul_right, frdAvar]
  field_simp

/-- Hansen, p. 758: the printed standard error `s(m̂(c+) − m̂(c−))/|p̂(c+) − p̂(c−)|`, i.e. the
asymptotic variance `V_mm/Δp²`, equals the delta-method variance exactly when
`θ(θV_pp − 2V_mp) = 0`; in particular it is valid at `θ = 0` (for the test of no effect). -/
theorem frd_se_printed_iff (Vmm Vmp Vpp θ : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    Vmm / Δ ^ 2 = frdAvar Vmm Vmp Vpp θ Δ ↔ θ * (θ * Vpp - 2 * Vmp) = 0 := by
  rw [frdAvar, div_left_inj' (pow_ne_zero 2 hΔ)]
  constructor <;> intro h <;> linear_combination -h

/-- Hansen, p. 758: the printed standard error ignores the sampling variability of
`p̂(c+) − p̂(c−)`: with `θ = 1`, `V_mp = 0`, `V_pp = 1` it understates the asymptotic variance. -/
theorem frd_se_printed_false (Vmm : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    Vmm / Δ ^ 2 < frdAvar Vmm 0 1 1 Δ := by
  rw [frdAvar, div_lt_div_iff_of_pos_right (by positivity)]
  linarith

end Hansen.RegressionDiscontinuity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Bias, bandwidths and kernel normalisations

Hansen, *Econometrics* (2022), §§21.4–21.6 and §21.8, pp. 749–755, and Exercise 21.6.

Proved:
* §21.5: the first-order bias `h²σ²_{K*}(m''(c+) − m''(c−))/2` vanishes with a common bandwidth
  when `m''` is continuous at `c` (`rd_bias_common_zero`), but not with different bandwidths on
  the two sides (`rd_bias_different_bw`); the asymptotic variance is nonnegative
  (`rd_avar_nonneg`). The formulas themselves are cited from Theorem 19.6, which Hansen Ch 19
  does not prove (see the source map).
* footnote 2, p. 750, and §21.8: the normalized triangular kernel at bandwidth `h` is the
  unnormalized triangular kernel `1 − |u|` at `√6 h` (`rd_est_tri`); the normalized rectangular
  kernel at `h` is the unnormalized `1/2·1{|u| ≤ 1}` at `√3 h` when no observation is exactly at
  distance `√3 h` from `c` (`rd_est_rect`); the numbers `8√6 ≈ 19.6`, `4√6 ≈ 9.8`,
  `12√6 ≈ 29.4`, `8√3 ≈ 13.86` (`rd_bandwidth_numbers`); the printed window
  `59.1984 ± 13.8 = [45.4, 72.0]` has upper end `73.0` (`rd_window_printed_false`).
* (21.3): the ROT bandwidth is Ch 19's `h₀ = (R_K σ̄²/(4B̄))^{1/5} n^{−1/5}` with
  `σ̄² = σ̂²(ξ₂ − ξ₁)` (`eq_21_3`); the reference second derivative of the polynomial with a level
  shift is `2β₂ + 6β₃x + ⋯ + q(q − 1)β_q x^{q−2}` away from `c` (`rot_second_deriv`);
* p. 752: the constants for the unnormalized kernels are `(R_K/4)^{1/5}·√3 = (9/8)^{1/5} ∈
  (1.02, 1.03)` (rectangular) and `(R_K/4)^{1/5}·√6 = 6^{1/5} ∈ (1.43, 1.44)` (triangular)
  (`rot_const_rect`, `rot_const_tri`); the printed `1.00` and `1.42` are `0.58·√3` and `0.58·√6`
  (`rot_const_printed`).
-/

namespace Hansen.RegressionDiscontinuity

open Filter Topology

open Hansen.NonparametricRegression

variable {n : ℕ}

/-! ### First-order bias and variance (§21.5) -/

/-- Hansen, p. 750: the first-order bias `(σ²_{K*}/2)(h₁²m''(c+) − h₀²m''(c−))` of `θ̂` with
bandwidths `h₀` (left) and `h₁` (right); the book's display is the case `h₀ = h₁ = h`. -/
noncomputable def rdBias (s2 h₀ h₁ m2R m2L : ℝ) : ℝ := s2 / 2 * (h₁ ^ 2 * m2R - h₀ ^ 2 * m2L)

/-- Hansen, p. 750: the asymptotic variance `(R_{K*}/(nh))(σ²(c+)/f(c+) + σ²(c−)/f(c−))`. -/
noncomputable def rdAvar (R nh s2R fR s2L fL : ℝ) : ℝ := R / nh * (s2R / fR + s2L / fL)

/-- Hansen, p. 750: the asymptotic variance is nonnegative. -/
theorem rd_avar_nonneg {R nh s2R fR s2L fL : ℝ} (hR : 0 ≤ R) (hnh : 0 ≤ nh) (h1 : 0 ≤ s2R)
    (h2 : 0 ≤ fR) (h3 : 0 ≤ s2L) (h4 : 0 ≤ fL) : 0 ≤ rdAvar R nh s2R fR s2L fL := by
  unfold rdAvar; positivity

/-- Hansen, p. 751: with a common bandwidth and `m''` continuous at `c`, the first-order bias
of `θ̂` is zero. -/
theorem rd_bias_common_zero {m2 : ℝ → ℝ} {c : ℝ} (hm : ContinuousAt m2 c) (s2 h : ℝ) :
    rdBias s2 h h (Function.rightLim m2 c) (Function.leftLim m2 c) = 0 := by
  have hr : Function.rightLim m2 c = m2 c :=
    rightLim_eq_of_tendsto (hm.tendsto.mono_left nhdsWithin_le_nhds)
  have hl : Function.leftLim m2 c = m2 c :=
    leftLim_eq_of_tendsto (hm.tendsto.mono_left nhdsWithin_le_nhds)
  rw [rdBias, hr, hl, sub_self, mul_zero]

/-- Hansen, p. 751: with different bandwidths `h₀² ≠ h₁²` the first-order bias does not
vanish even when `m''` is continuous at `c` (unless `σ²_{K*} = 0` or `m''(c) = 0`). -/
theorem rd_bias_different_bw {m2 : ℝ → ℝ} {c : ℝ} (hm : ContinuousAt m2 c) {s2 h₀ h₁ : ℝ}
    (hs : s2 ≠ 0) (hh : h₀ ^ 2 ≠ h₁ ^ 2) (hc : m2 c ≠ 0) :
    rdBias s2 h₀ h₁ (Function.rightLim m2 c) (Function.leftLim m2 c) ≠ 0 := by
  have hr : Function.rightLim m2 c = m2 c :=
    rightLim_eq_of_tendsto (hm.tendsto.mono_left nhdsWithin_le_nhds)
  have hl : Function.leftLim m2 c = m2 c :=
    leftLim_eq_of_tendsto (hm.tendsto.mono_left nhdsWithin_le_nhds)
  rw [rdBias, hr, hl, ← sub_mul]
  exact mul_ne_zero (div_ne_zero hs two_ne_zero)
    (mul_ne_zero (sub_ne_zero.2 (Ne.symm hh)) hc)

/-! ### Kernel normalisations and bandwidth conversions -/

/-- Hansen, p. 752: the unnormalized triangular kernel `K(u) = 1 − |u|` for `|u| ≤ 1`. -/
noncomputable def triU (u : ℝ) : ℝ := if |u| ≤ 1 then 1 - |u| else 0

/-- The RD estimator depends on the kernel only through its values at the points
`(Xᵢ − c)/h`. -/
theorem rd_est_congr_kernel {K K' : ℝ → ℝ} (X Y : Fin n → ℝ) (c h : ℝ)
    (hK : ∀ i, K ((X i - c) / h) = K' ((X i - c) / h)) :
    rdEst K X Y c h = rdEst K' X Y c h := by
  have e0 : rdW0 K X c c h = rdW0 K' X c c h := funext fun i => by simp only [rdW0, hK i]
  have e1 : rdW1 K X c c h = rdW1 K' X c c h := funext fun i => by simp only [rdW1, hK i]
  simp only [rdEst, rdCoef0, rdCoef1, e0, e1]

/-- The normalized triangular kernel of Table 19.1 is the rescaled unnormalized one:
`triKernel(u) = (1/√6)·triU(u/√6)`. -/
theorem tri_eq_rescale : triKernel = kernRescale triU (1 / √6) := by
  have h6 : (0 : ℝ) < √6 := by positivity
  funext u
  simp only [triKernel, kernRescale, triU, Set.indicator, Set.mem_Ioo]
  have e : |1 / √6 * u| = |u| / √6 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / √6)]; ring
  simp only [e, div_le_one h6]
  by_cases h1 : |u| < √6
  · have h1' : -√6 < u ∧ u < √6 := abs_lt.1 h1
    simp only [h1', and_self, ite_true, le_of_lt h1]
  · have h1' : ¬ (-√6 < u ∧ u < √6) := fun h => h1 (abs_lt.2 h)
    simp only [h1', ite_false]
    by_cases h2 : |u| ≤ √6
    · simp only [h2, ite_true]
      have : |u| = √6 := le_antisymm h2 (not_lt.1 h1)
      rw [this, div_self h6.ne']; ring
    · simp [h2]

/-- Hansen, p. 750, footnote 2, and Exercise 21.6: the RD estimate with the normalized
triangular kernel and bandwidth `h` equals that with the unnormalized triangular kernel on
`[−1, 1]` and bandwidth `√6 h`. -/
theorem rd_est_tri (X Y : Fin n → ℝ) (c h : ℝ) :
    rdEst triKernel X Y c h = rdEst triU X Y c (√6 * h) := by
  rw [tri_eq_rescale, rd_est_rescale _ _ _ _ _ (by positivity : (1 : ℝ) / √6 ≠ 0)]
  congr 1
  field_simp

/-- Hansen, §21.8, p. 755: the RD estimate with the normalized rectangular kernel and bandwidth
`h > 0` equals that with the unnormalized rectangular kernel `1/2·1{|u| ≤ 1}` and bandwidth
`√3 h`, provided no observation is exactly at distance `√3 h` from the cut-off (the normalized
kernel of Table 19.1 is open at `±√3`, the book's unnormalized one closed at `±1`). -/
theorem rd_est_rect (X Y : Fin n → ℝ) (c : ℝ) {h : ℝ} (hh : 0 < h)
    (hX : ∀ i, |X i - c| ≠ √3 * h) :
    rdEst rectKernel X Y c h = rdEst rectU X Y c (√3 * h) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [rd_est_congr_kernel (K' := kernRescale rectU (1 / √3)) X Y c h, rd_est_rescale _ _ _ _ _
    (by positivity : (1 : ℝ) / √3 ≠ 0)]
  · congr 1; field_simp
  · intro i
    have hu : |(X i - c) / h| ≠ √3 := fun he => hX i (by
      rw [abs_div, abs_of_pos hh, div_eq_iff hh.ne'] at he; linarith)
    simp only [rectKernel, kernRescale, rectU, Set.indicator, Set.mem_Ioo]
    have e : |1 / √3 * ((X i - c) / h)| = |(X i - c) / h| / √3 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / √3)]; ring
    simp only [e, div_le_one h3]
    by_cases h1 : |(X i - c) / h| < √3
    · have h1' := abs_lt.1 h1
      simp only [h1', and_self, ite_true, le_of_lt h1]
      ring
    · have h1' : ¬ (-√3 < (X i - c) / h ∧ (X i - c) / h < √3) := fun h => h1 (abs_lt.2 h)
      have h2 : ¬ |(X i - c) / h| ≤ √3 := fun h2 => hu (le_antisymm h2 (not_lt.1 h1))
      simp [h1', h2]

/-- Hansen, p. 750 footnote 2, p. 755 and Exercise 21.6: `8√6 ≈ 19.6`, `4√6 ≈ 9.8`,
`12√6 ≈ 29.4` (triangular) and `8√3 ≈ 13.86` (rectangular; printed `≃ 13.8`). -/
theorem rd_bandwidth_numbers :
    (19.59 < 8 * √6 ∧ 8 * √6 < 19.6) ∧ (9.79 < 4 * √6 ∧ 4 * √6 < 9.8) ∧
      (29.39 < 12 * √6 ∧ 12 * √6 < 29.4) ∧ (13.85 < 8 * √3 ∧ 8 * √3 < 13.86) := by
  have a1 : (2.4494 : ℝ) < √6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : √6 < 2.4495 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have b1 : (1.7313 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b2 : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Hansen, p. 755: the window `59.1984 ± 13.8` is `[45.3984, 72.9984]`, i.e. `[45.4, 73.0]`
to one decimal; the printed upper end `72.0` is off by one. -/
theorem rd_window_printed_false :
    (59.1984 : ℝ) - 13.8 = 45.3984 ∧ (59.1984 : ℝ) + 13.8 = 72.9984 ∧
      (72.0 : ℝ) < 59.1984 + 13.8 - 0.9 := by
  norm_num

/-! ### The rule-of-thumb bandwidth (21.3) -/

/-- Hansen, (21.3), p. 752: `h_rot = (R_K/4)^{1/5}(σ̂²(ξ₂ − ξ₁)/B̂)^{1/5}n^{−1/5}` is Ch 19's
AIMSE-optimal bandwidth (19.6) `hOpt` with `σ̄² = σ̂²(ξ₂ − ξ₁)`. -/
theorem eq_21_3 {B R s2 ξ₁ ξ₂ n : ℝ} (hB : 0 < B) (hR : 0 ≤ R) (hs : 0 ≤ s2) (hξ : ξ₁ ≤ ξ₂)
    (hn : 0 < n) :
    (R / 4) ^ ((1 : ℝ) / 5) * (s2 * (ξ₂ - ξ₁) / B) ^ ((1 : ℝ) / 5) * n ^ (-(1 : ℝ) / 5) =
      hOpt B R (s2 * (ξ₂ - ξ₁)) n := by
  have hS : 0 ≤ s2 * (ξ₂ - ξ₁) := mul_nonneg hs (sub_nonneg.2 hξ)
  rw [eq_19_7 hB hR hS hn, mul_assoc]
  congr 1
  rw [show s2 * (ξ₂ - ξ₁) / (n * B) = s2 * (ξ₂ - ξ₁) / B * n⁻¹ by field_simp,
    Real.mul_rpow (by positivity) (inv_nonneg.2 hn.le), Real.inv_rpow hn.le,
    ← Real.rpow_neg hn.le]
  congr 2
  ring

/-- The reference model of p. 751: a polynomial of order `q` plus a level shift at `c`,
`β₀ + β₁x + ⋯ + β_qx^q + γ1{x ≥ c}`. -/
noncomputable def rotPoly {q : ℕ} (β : Fin (q + 1) → ℝ) (γ c : ℝ) (x : ℝ) : ℝ :=
  ∑ j, β j * x ^ (j : ℕ) + γ * (if c ≤ x then 1 else 0)

/-- The derivative of a polynomial `Σ βⱼxʲ`. -/
theorem rot_hasDerivAt_poly {q : ℕ} (β : Fin (q + 1) → ℝ) (x : ℝ) :
    HasDerivAt (fun y => ∑ j, β j * y ^ (j : ℕ)) (∑ j, β j * ((j : ℕ) * x ^ ((j : ℕ) - 1))) x :=
  HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow (j : ℕ) x).const_mul (β j)

/-- Hansen, p. 752: away from the cut-off, the second derivative of the reference model is
`m''(x) = 2β₂ + 6β₃x + 12β₄x² + ⋯ + q(q − 1)β_qx^{q−2}` (the level shift does not enter). -/
theorem rot_second_deriv {q : ℕ} (β : Fin (q + 1) → ℝ) (γ c : ℝ) {x : ℝ} (hx : x ≠ c) :
    deriv (deriv (rotPoly β γ c)) x =
      ∑ j : Fin (q + 1), ((j : ℕ) * ((j : ℕ) - 1 : ℕ) : ℝ) * β j * x ^ ((j : ℕ) - 2) := by
  set p : ℝ → ℝ := fun y => ∑ j, β j * y ^ (j : ℕ) with hp
  have hd1 : deriv p = fun y => ∑ j, β j * ((j : ℕ) * y ^ ((j : ℕ) - 1)) :=
    funext fun y => (rot_hasDerivAt_poly β y).deriv
  have hloc : ∀ y, y ≠ c → rotPoly β γ c =ᶠ[𝓝 y]
      fun z => p z + γ * (if c ≤ y then 1 else 0) := fun y hy => by
    rcases lt_or_gt_of_ne hy with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      simp [rotPoly, hp, not_le.2 (Set.mem_Iio.1 hz), not_le.2 h]
    · filter_upwards [Ioi_mem_nhds h] with z hz
      simp [rotPoly, hp, le_of_lt (Set.mem_Ioi.1 hz), le_of_lt h]
  have hD : deriv (rotPoly β γ c) =ᶠ[𝓝 x] deriv p := by
    have hne : ∀ᶠ y in 𝓝 x, y ≠ c := isOpen_ne.mem_nhds hx
    filter_upwards [hne] with y hy
    rw [(hloc y hy).deriv_eq, deriv_add_const]
  rw [hD.deriv_eq, hd1]
  have h2 : HasDerivAt (fun y => ∑ j : Fin (q + 1), β j * ((j : ℕ) * y ^ ((j : ℕ) - 1)))
      (∑ j : Fin (q + 1), β j * ((j : ℕ) * (((j : ℕ) - 1 : ℕ) * x ^ ((j : ℕ) - 1 - 1)))) x :=
    HasDerivAt.fun_sum fun j _ =>
      ((hasDerivAt_pow ((j : ℕ) - 1) x).const_mul ((j : ℕ) : ℝ)).const_mul (β j)
  rw [h2.deriv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.sub_sub]
  ring

/-! ### The constants for the unnormalized kernels (p. 752) -/

/-- Hansen, p. 752, rectangular: the ROT constant for the unnormalized rectangular kernel is
the normalized constant `(R_K/4)^{1/5}` times `√3` (`rd_est_rect`), which is `(9/8)^{1/5} ∈
(1.02, 1.03)`; the printed `1.00` is not this constant rounded. -/
theorem rot_const_rect :
    (roughness rectKernel / 4) ^ ((1 : ℝ) / 5) * √3 = (9 / 8 : ℝ) ^ ((1 : ℝ) / 5) ∧
      1.02 < (9 / 8 : ℝ) ^ ((1 : ℝ) / 5) ∧ (9 / 8 : ℝ) ^ ((1 : ℝ) / 5) < 1.03 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e3 : √3 = (√3 ^ 5) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3.le]; norm_num
  refine ⟨?_, aimse_fifth_root_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have h5 : √3 ^ 5 = 9 * √3 := by
    have : √3 ^ 5 = (√3 ^ 2) ^ 2 * √3 := by ring
    rw [this, hs]; norm_num
  have hkey : 1 / (2 * √3) / 4 * √3 ^ 5 = 9 / 8 := by
    rw [h5]; field_simp; norm_num
  rw [rectKernel_roughness]
  calc (1 / (2 * √3) / 4) ^ ((1 : ℝ) / 5) * √3
      = (1 / (2 * √3) / 4) ^ ((1 : ℝ) / 5) * (√3 ^ 5) ^ ((1 : ℝ) / 5) := by rw [← e3]
    _ = (1 / (2 * √3) / 4 * √3 ^ 5) ^ ((1 : ℝ) / 5) :=
        (Real.mul_rpow (by positivity) (by positivity)).symm
    _ = (9 / 8 : ℝ) ^ ((1 : ℝ) / 5) := by rw [hkey]

/-- Hansen, p. 752, triangular: the ROT constant for the unnormalized triangular kernel is
`(R_K/4)^{1/5}·√6 = 6^{1/5} ∈ (1.43, 1.44)` (`rd_est_tri`); the printed `1.42` is not this
constant rounded. -/
theorem rot_const_tri :
    (roughness triKernel / 4) ^ ((1 : ℝ) / 5) * √6 = (6 : ℝ) ^ ((1 : ℝ) / 5) ∧
      1.43 < (6 : ℝ) ^ ((1 : ℝ) / 5) ∧ (6 : ℝ) ^ ((1 : ℝ) / 5) < 1.44 := by
  have h6 : (0 : ℝ) < √6 := by positivity
  have hs : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have e6 : √6 = (√6 ^ 5) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h6.le]; norm_num
  refine ⟨?_, aimse_fifth_root_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have h5 : √6 ^ 5 = 36 * √6 := by
    have : √6 ^ 5 = (√6 ^ 2) ^ 2 * √6 := by ring
    rw [this, hs]; norm_num
  have hkey : √6 / 9 / 4 * √6 ^ 5 = 6 := by
    rw [h5]
    have : √6 / 9 / 4 * (36 * √6) = √6 ^ 2 := by ring
    rw [this, hs]
  rw [triKernel_roughness]
  calc (√6 / 9 / 4) ^ ((1 : ℝ) / 5) * √6
      = (√6 / 9 / 4) ^ ((1 : ℝ) / 5) * (√6 ^ 5) ^ ((1 : ℝ) / 5) := by rw [← e6]
    _ = (√6 / 9 / 4 * √6 ^ 5) ^ ((1 : ℝ) / 5) :=
        (Real.mul_rpow (by positivity) (by positivity)).symm
    _ = (6 : ℝ) ^ ((1 : ℝ) / 5) := by rw [hkey]

/-- Hansen, p. 752: the printed constants are the rounded normalized constant `0.58` times the
scale factors: `1.00 < 0.58·√3 < 1.01` and `1.42 < 0.58·√6 < 1.43`. -/
theorem rot_const_printed :
    (1.00 < 0.58 * √3 ∧ 0.58 * √3 < 1.01) ∧ (1.42 < 0.58 * √6 ∧ 0.58 * √6 < 1.43) := by
  have a1 : (2.4494 : ℝ) < √6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : √6 < 2.4495 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have b1 : (1.7313 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b2 : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Hansen.RegressionDiscontinuity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 21.1–21.4

Hansen, *Econometrics* (2022), §21.12, p. 758.

* Exercise 21.1: with `D = 1{X ≤ c}` the conditional ATE is `θ(c) = m(c−) − m(c+)`
  (`exercise_21_1`), and the estimator is `[β̂_≤(c)]₁ − [β̂_>(c)]₁`, the negative of (21.2) when
  no observation sits exactly at `c` (`exercise_21_1_est`); the only other difference is that an
  observation at `X = c` is now treated and joins the left fit.
* Exercise 21.2: with `D = 1{c₁ ≤ X ≤ c₂}`, `c₁ < c₂`, both `θ(c₁) = m(c₁+) − m(c₁−)` and
  `θ(c₂) = m(c₂−) − m(c₂+)` are identified (`exercise_21_2`).
* Exercise 21.3: (21.1) by taking conditional expectations, `E[Y | X] = 1{X < c}E[Y₀ | X] +
  1{X ≥ c}E[Y₁ | X]` almost surely (`exercise_21_3`, from Hansen Ch 2's conditioning theorem
  `theorem_2_3_cond`); its kernel form is `eq_21_1`.
* Exercise 21.4 is `exercise_21_4` in `SimpleEstimator`.
* Exercises 21.5–21.9 are empirical (the bandwidth conversions of Exercise 21.6 are
  `rd_est_tri` and `rd_bandwidth_numbers`).
-/

namespace Hansen.RegressionDiscontinuity

open MeasureTheory ProbabilityTheory Filter Topology Matrix

open Hansen.NonparametricRegression

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exercise 21.1: the CEF of the observed outcome when treatment is `D = 1{X ≤ c}`. -/
noncomputable def rdSharpCEFle (κ : ℝ → Measure Ω) (c : ℝ) (Y₀ Y₁ : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, (if x ≤ c then Y₁ ω else Y₀ ω) ∂κ x

/-- **Exercise 21.1** (Hansen, p. 758), identification: with `D = 1{X ≤ c}` and `m₀`, `m₁`
continuous at `c`, `m(c−) = m₁(c)`, `m(c+) = m₀(c)` and `θ(c) = m(c−) − m(c+)`. -/
theorem exercise_21_1 {κ : ℝ → Measure Ω} {c : ℝ} {Y₀ Y₁ : Ω → ℝ}
    (h₀ : ContinuousAt (rdCondMean κ Y₀) c) (h₁ : ContinuousAt (rdCondMean κ Y₁) c)
    (hi₀ : Integrable Y₀ (κ c)) (hi₁ : Integrable Y₁ (κ c)) :
    Tendsto (rdSharpCEFle κ c Y₀ Y₁) (𝓝[<] c) (𝓝 (rdCondMean κ Y₁ c)) ∧
      Tendsto (rdSharpCEFle κ c Y₀ Y₁) (𝓝[>] c) (𝓝 (rdCondMean κ Y₀ c)) ∧
      rdCATE κ Y₀ Y₁ c = Function.leftLim (rdSharpCEFle κ c Y₀ Y₁) c -
        Function.rightLim (rdSharpCEFle κ c Y₀ Y₁) c := by
  have hl : Tendsto (rdSharpCEFle κ c Y₀ Y₁) (𝓝[<] c) (𝓝 (rdCondMean κ Y₁ c)) := by
    refine (h₁.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [rdSharpCEFle, rdCondMean, le_of_lt (Set.mem_Iio.1 hx)]
  have hr : Tendsto (rdSharpCEFle κ c Y₀ Y₁) (𝓝[>] c) (𝓝 (rdCondMean κ Y₀ c)) := by
    refine (h₀.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [rdSharpCEFle, rdCondMean, not_le.2 (Set.mem_Ioi.1 hx)]
  exact ⟨hl, hr, by rw [leftLim_eq_of_tendsto hl, rightLim_eq_of_tendsto hr, rd_cate_eq hi₀ hi₁]⟩

/-- Exercise 21.1, estimation: the RD estimator for `D = 1{X ≤ c}`, the left (treated) fit
with weights `K((Xᵢ − c)/h)1{Xᵢ ≤ c}` minus the right (untreated) fit with
`K((Xᵢ − c)/h)1{Xᵢ > c}`, at `c`. -/
noncomputable def rdEstLe {n : ℕ} (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h : ℝ) : ℝ :=
  wlsCoef (lpDesign 1 X c) (fun i => K ((X i - c) / h) * (if X i ≤ c then 1 else 0)) Y 0 -
    wlsCoef (lpDesign 1 X c) (fun i => K ((X i - c) / h) * (if c < X i then 1 else 0)) Y 0

/-- **Exercise 21.1** (Hansen, p. 758), estimation: if no observation equals `c`, the
estimator for `D = 1{X ≤ c}` is the negative of (21.2): the same two one-sided local linear
fits, with the sign reversed. -/
theorem exercise_21_1_est {n : ℕ} (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h : ℝ)
    (hX : ∀ i, X i ≠ c) : rdEstLe K X Y c h = -rdEst K X Y c h := by
  have e0 : (fun i => K ((X i - c) / h) * (if X i ≤ c then 1 else 0)) = rdW0 K X c c h := by
    funext i
    have : X i ≤ c ↔ X i < c := ⟨fun h => lt_of_le_of_ne h (hX i), le_of_lt⟩
    simp only [rdW0, this]
  have e1 : (fun i => K ((X i - c) / h) * (if c < X i then 1 else 0)) = rdW1 K X c c h := by
    funext i
    have : c < X i ↔ c ≤ X i := ⟨le_of_lt, fun h => lt_of_le_of_ne h (hX i).symm⟩
    simp only [rdW1, this]
  rw [rdEstLe, e0, e1, rdEst, rdCoef0, rdCoef1]
  ring

/-- Exercise 21.2: the CEF of the observed outcome when treatment is
`D = 1{c₁ ≤ X ≤ c₂}`. -/
noncomputable def rdTwoCEF (κ : ℝ → Measure Ω) (c₁ c₂ : ℝ) (Y₀ Y₁ : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, (if c₁ ≤ x ∧ x ≤ c₂ then Y₁ ω else Y₀ ω) ∂κ x

/-- **Exercise 21.2** (Hansen, p. 758): with `D = 1{c₁ ≤ X ≤ c₂}`, `c₁ < c₂`, and `m₀, m₁`
continuous at `c₁` and at `c₂` (outcomes integrable there), the conditional ATEs at both
cut-offs are identified: `θ(c₁) = m(c₁+) − m(c₁−)` and `θ(c₂) = m(c₂−) − m(c₂+)`. -/
theorem exercise_21_2 {κ : ℝ → Measure Ω} {c₁ c₂ : ℝ} (hc : c₁ < c₂) {Y₀ Y₁ : Ω → ℝ}
    (h₀₁ : ContinuousAt (rdCondMean κ Y₀) c₁) (h₁₁ : ContinuousAt (rdCondMean κ Y₁) c₁)
    (h₀₂ : ContinuousAt (rdCondMean κ Y₀) c₂) (h₁₂ : ContinuousAt (rdCondMean κ Y₁) c₂)
    (hi₀₁ : Integrable Y₀ (κ c₁)) (hi₁₁ : Integrable Y₁ (κ c₁))
    (hi₀₂ : Integrable Y₀ (κ c₂)) (hi₁₂ : Integrable Y₁ (κ c₂)) :
    rdCATE κ Y₀ Y₁ c₁ = Function.rightLim (rdTwoCEF κ c₁ c₂ Y₀ Y₁) c₁ -
        Function.leftLim (rdTwoCEF κ c₁ c₂ Y₀ Y₁) c₁ ∧
      rdCATE κ Y₀ Y₁ c₂ = Function.leftLim (rdTwoCEF κ c₁ c₂ Y₀ Y₁) c₂ -
        Function.rightLim (rdTwoCEF κ c₁ c₂ Y₀ Y₁) c₂ := by
  have r1 : Tendsto (rdTwoCEF κ c₁ c₂ Y₀ Y₁) (𝓝[>] c₁) (𝓝 (rdCondMean κ Y₁ c₁)) := by
    refine (h₁₁.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hc] with x hx
    simp [rdTwoCEF, rdCondMean, le_of_lt hx.1, le_of_lt hx.2]
  have l1 : Tendsto (rdTwoCEF κ c₁ c₂ Y₀ Y₁) (𝓝[<] c₁) (𝓝 (rdCondMean κ Y₀ c₁)) := by
    refine (h₀₁.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [rdTwoCEF, rdCondMean, not_le.2 (Set.mem_Iio.1 hx)]
  have l2 : Tendsto (rdTwoCEF κ c₁ c₂ Y₀ Y₁) (𝓝[<] c₂) (𝓝 (rdCondMean κ Y₁ c₂)) := by
    refine (h₁₂.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hc] with x hx
    simp [rdTwoCEF, rdCondMean, le_of_lt hx.1, le_of_lt hx.2]
  have r2 : Tendsto (rdTwoCEF κ c₁ c₂ Y₀ Y₁) (𝓝[>] c₂) (𝓝 (rdCondMean κ Y₀ c₂)) := by
    refine (h₀₂.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : ¬ x ≤ c₂ := not_le.2 (Set.mem_Ioi.1 hx)
    simp [rdTwoCEF, rdCondMean, this]
  refine ⟨?_, ?_⟩
  · rw [rightLim_eq_of_tendsto r1, leftLim_eq_of_tendsto l1, rd_cate_eq hi₀₁ hi₁₁]
  · rw [rightLim_eq_of_tendsto r2, leftLim_eq_of_tendsto l2, rd_cate_eq hi₀₂ hi₁₂]

/-- **Exercise 21.3** (Hansen, p. 758): (21.1) by taking conditional expectations. For an
observed outcome `Y = 1{X < c}Y₀ + 1{X ≥ c}Y₁` with integrable `Y₀, Y₁`,
`E[Y | X] = 1{X < c}E[Y₀ | X] + 1{X ≥ c}E[Y₁ | X]` almost surely (Hansen Ch 2's
`theorem_2_3_cond`, `E[g(X)Y | X] = g(X)E[Y | X]`). -/
theorem exercise_21_3 {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {X Y₀ Y₁ : Ω₀ → ℝ}
    (hX : Measurable X) (c : ℝ) (h₀ : Integrable Y₀ P) (h₁ : Integrable Y₁ P) :
    Hansen.ConditionalExpectation.cef P X
        (fun a => (if X a < c then 1 else 0) * Y₀ a + (if c ≤ X a then 1 else 0) * Y₁ a) =ᵐ[P]
      fun a => (if X a < c then 1 else 0) * Hansen.ConditionalExpectation.cef P X Y₀ a +
        (if c ≤ X a then 1 else 0) * Hansen.ConditionalExpectation.cef P X Y₁ a := by
  set g₀ : ℝ → ℝ := fun x => if x < c then 1 else 0 with hg₀
  set g₁ : ℝ → ℝ := fun x => if c ≤ x then 1 else 0 with hg₁
  have hm₀ : Measurable g₀ :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const
  have hm₁ : Measurable g₁ :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const
  have hb₀ : ∀ᵐ a ∂P, ‖g₀ (X a)‖ ≤ 1 := Eventually.of_forall fun a => by
    simp only [hg₀]; split_ifs <;> norm_num
  have hb₁ : ∀ᵐ a ∂P, ‖g₁ (X a)‖ ≤ 1 := Eventually.of_forall fun a => by
    simp only [hg₁]; split_ifs <;> norm_num
  have hI₀ : Integrable (fun a => g₀ (X a) * Y₀ a) P :=
    h₀.bdd_mul (hm₀.comp hX).aestronglyMeasurable hb₀
  have hI₁ : Integrable (fun a => g₁ (X a) * Y₁ a) P :=
    h₁.bdd_mul (hm₁.comp hX).aestronglyMeasurable hb₁
  have hadd := condExp_add hI₀ hI₁ (MeasurableSpace.comap X inferInstance)
  have c₀ := Hansen.ConditionalExpectation.theorem_2_3_cond hm₀.stronglyMeasurable hI₀ h₀
  have c₁ := Hansen.ConditionalExpectation.theorem_2_3_cond hm₁.stronglyMeasurable hI₁ h₁
  filter_upwards [hadd, c₀, c₁] with a ha hc₀ hc₁
  simp only [Hansen.ConditionalExpectation.cef] at hc₀ hc₁ ⊢
  rw [show (fun a => g₀ (X a) * Y₀ a + g₁ (X a) * Y₁ a) =
      (fun a => g₀ (X a) * Y₀ a) + fun a => g₁ (X a) * Y₁ a from rfl, ha, Pi.add_apply, hc₀, hc₁]

end Hansen.RegressionDiscontinuity

set_option linter.style.longLine false
#print axioms Hansen.RegressionDiscontinuity.rdCondMean
#print axioms Hansen.RegressionDiscontinuity.rdCATE
#print axioms Hansen.RegressionDiscontinuity.rdSharpY
#print axioms Hansen.RegressionDiscontinuity.rdSharpCEF
#print axioms Hansen.RegressionDiscontinuity.sharp_obs_eq
#print axioms Hansen.RegressionDiscontinuity.eq_21_1
#print axioms Hansen.RegressionDiscontinuity.rd_cate_eq
#print axioms Hansen.RegressionDiscontinuity.sharp_cef_right
#print axioms Hansen.RegressionDiscontinuity.sharp_cef_left
#print axioms Hansen.RegressionDiscontinuity.sharp_tendsto_right
#print axioms Hansen.RegressionDiscontinuity.sharp_tendsto_left
#print axioms Hansen.RegressionDiscontinuity.theorem_21_1
#print axioms Hansen.RegressionDiscontinuity.sharpInstLaw
#print axioms Hansen.RegressionDiscontinuity.sharp_gauss_integrable
#print axioms Hansen.RegressionDiscontinuity.sharp_inst_m0
#print axioms Hansen.RegressionDiscontinuity.sharp_inst_m1
#print axioms Hansen.RegressionDiscontinuity.theorem_21_1_instance
#print axioms Hansen.RegressionDiscontinuity.sharp_printed_x_ge_zero_false
#print axioms Hansen.RegressionDiscontinuity.rd_cef_eq_kernel
#print axioms Hansen.RegressionDiscontinuity.rd_compProd_law
#print axioms Hansen.RegressionDiscontinuity.sharp_cef
#print axioms Hansen.RegressionDiscontinuity.rdCovCEF
#print axioms Hansen.RegressionDiscontinuity.eq_21_7_cef
#print axioms Hansen.RegressionDiscontinuity.rd_covariates
#print axioms Hansen.RegressionDiscontinuity.rdFuzzyY
#print axioms Hansen.RegressionDiscontinuity.rdFuzzyCEF
#print axioms Hansen.RegressionDiscontinuity.fuzzy_obs_eq
#print axioms Hansen.RegressionDiscontinuity.rd_prop_eq_prob
#print axioms Hansen.RegressionDiscontinuity.fuzzy_cef_eq
#print axioms Hansen.RegressionDiscontinuity.theorem_21_2
#print axioms Hansen.RegressionDiscontinuity.fuzzy_theta_eq_zero_iff
#print axioms Hansen.RegressionDiscontinuity.fuzzyInstLaw
#print axioms Hansen.RegressionDiscontinuity.fuzzy_inst_integral
#print axioms Hansen.RegressionDiscontinuity.fuzzy_inst_isProb
#print axioms Hansen.RegressionDiscontinuity.fuzzy_inst_facts
#print axioms Hansen.RegressionDiscontinuity.theorem_21_2_instance
#print axioms Hansen.RegressionDiscontinuity.theorem_21_2_printed_false
#print axioms Hansen.RegressionDiscontinuity.rdW0
#print axioms Hansen.RegressionDiscontinuity.rdW1
#print axioms Hansen.RegressionDiscontinuity.rdCoef0
#print axioms Hansen.RegressionDiscontinuity.rdCoef1
#print axioms Hansen.RegressionDiscontinuity.rdMhat
#print axioms Hansen.RegressionDiscontinuity.rdEst
#print axioms Hansen.RegressionDiscontinuity.rd_coef0_min
#print axioms Hansen.RegressionDiscontinuity.rd_coef1_min
#print axioms Hansen.RegressionDiscontinuity.rd_wls_congr
#print axioms Hansen.RegressionDiscontinuity.rd_coef0_congr
#print axioms Hansen.RegressionDiscontinuity.rd_coef1_congr
#print axioms Hansen.RegressionDiscontinuity.rd_gram_apply
#print axioms Hansen.RegressionDiscontinuity.rd_wls_continuousAt
#print axioms Hansen.RegressionDiscontinuity.eq_21_2
#print axioms Hansen.RegressionDiscontinuity.rd_wls_line
#print axioms Hansen.RegressionDiscontinuity.rd_est_line
#print axioms Hansen.RegressionDiscontinuity.rd_est_eq_sum
#print axioms Hansen.RegressionDiscontinuity.rd_cond_mean
#print axioms Hansen.RegressionDiscontinuity.rd_est_unbiased
#print axioms Hansen.RegressionDiscontinuity.rd_wlsMat_apply
#print axioms Hansen.RegressionDiscontinuity.rd_wlsMat_disjoint
#print axioms Hansen.RegressionDiscontinuity.rd_sandwich_apply
#print axioms Hansen.RegressionDiscontinuity.rd_cond_var
#print axioms Hansen.RegressionDiscontinuity.rdVhat
#print axioms Hansen.RegressionDiscontinuity.rdVarHat
#print axioms Hansen.RegressionDiscontinuity.rd_varHat_sandwich
#print axioms Hansen.RegressionDiscontinuity.rd_varHat_eq_sum
#print axioms Hansen.RegressionDiscontinuity.rd_varHat_nonneg
#print axioms Hansen.RegressionDiscontinuity.rd_wlsMat_row_sum
#print axioms Hansen.RegressionDiscontinuity.rd_varHat_printed_false
#print axioms Hansen.RegressionDiscontinuity.rd_design_instance
#print axioms Hansen.RegressionDiscontinuity.rd_wls_smul
#print axioms Hansen.RegressionDiscontinuity.rd_est_rescale
#print axioms Hansen.RegressionDiscontinuity.rectU
#print axioms Hansen.RegressionDiscontinuity.rdSimpleDesign
#print axioms Hansen.RegressionDiscontinuity.rdWin
#print axioms Hansen.RegressionDiscontinuity.simpleTL
#print axioms Hansen.RegressionDiscontinuity.simpleTR
#print axioms Hansen.RegressionDiscontinuity.simple_rectU_eq
#print axioms Hansen.RegressionDiscontinuity.simple_wssr_split
#print axioms Hansen.RegressionDiscontinuity.simple_gram_isUnit
#print axioms Hansen.RegressionDiscontinuity.exercise_21_4
#print axioms Hansen.RegressionDiscontinuity.simple_se_eq
#print axioms Hansen.RegressionDiscontinuity.frdEst
#print axioms Hansen.RegressionDiscontinuity.rd_est_linear
#print axioms Hansen.RegressionDiscontinuity.frd_sharp
#print axioms Hansen.RegressionDiscontinuity.frd_linearize
#print axioms Hansen.RegressionDiscontinuity.frd_wald_eq_iv
#print axioms Hansen.RegressionDiscontinuity.frd_tendstoInDistribution
#print axioms Hansen.RegressionDiscontinuity.frd_limit_gaussian
#print axioms Hansen.RegressionDiscontinuity.frdAvar
#print axioms Hansen.RegressionDiscontinuity.frd_avar_eq
#print axioms Hansen.RegressionDiscontinuity.frd_se_printed_iff
#print axioms Hansen.RegressionDiscontinuity.frd_se_printed_false
#print axioms Hansen.RegressionDiscontinuity.rdBias
#print axioms Hansen.RegressionDiscontinuity.rdAvar
#print axioms Hansen.RegressionDiscontinuity.rd_avar_nonneg
#print axioms Hansen.RegressionDiscontinuity.rd_bias_common_zero
#print axioms Hansen.RegressionDiscontinuity.rd_bias_different_bw
#print axioms Hansen.RegressionDiscontinuity.triU
#print axioms Hansen.RegressionDiscontinuity.rd_est_congr_kernel
#print axioms Hansen.RegressionDiscontinuity.tri_eq_rescale
#print axioms Hansen.RegressionDiscontinuity.rd_est_tri
#print axioms Hansen.RegressionDiscontinuity.rd_est_rect
#print axioms Hansen.RegressionDiscontinuity.rd_bandwidth_numbers
#print axioms Hansen.RegressionDiscontinuity.rd_window_printed_false
#print axioms Hansen.RegressionDiscontinuity.eq_21_3
#print axioms Hansen.RegressionDiscontinuity.rotPoly
#print axioms Hansen.RegressionDiscontinuity.rot_hasDerivAt_poly
#print axioms Hansen.RegressionDiscontinuity.rot_second_deriv
#print axioms Hansen.RegressionDiscontinuity.rot_const_rect
#print axioms Hansen.RegressionDiscontinuity.rot_const_tri
#print axioms Hansen.RegressionDiscontinuity.rot_const_printed
#print axioms Hansen.RegressionDiscontinuity.rdSharpCEFle
#print axioms Hansen.RegressionDiscontinuity.exercise_21_1
#print axioms Hansen.RegressionDiscontinuity.rdEstLe
#print axioms Hansen.RegressionDiscontinuity.exercise_21_1_est
#print axioms Hansen.RegressionDiscontinuity.rdTwoCEF
#print axioms Hansen.RegressionDiscontinuity.exercise_21_2
#print axioms Hansen.RegressionDiscontinuity.exercise_21_3
