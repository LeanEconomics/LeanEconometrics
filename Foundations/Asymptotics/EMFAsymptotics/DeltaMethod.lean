/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.Slutsky
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The delta method and the smooth function model (Hansen §§6.5–6.6, pp. 159; Hayashi
Lemma 2.5, pp. 93–94)

* `theorem_6_8`: if `√n(μ̂ₙ − μ) →d ξ` and `g` is (Fréchet) differentiable **at** `μ` with
  derivative `G'`, then `√n(g(μ̂ₙ) − g(μ)) →d G'ξ`. Hansen assumes `g` continuously
  differentiable near `μ`, Hayashi continuous first derivatives; differentiability at the point
  suffices. The proof replaces the mean value theorem by the definition of the derivative: the
  remainder `r(x) = g(x) − g(μ) − G'(x − μ)` satisfies `‖r(x)‖ ≤ ψ(x)‖x − μ‖` with
  `ψ(x) → 0 = ψ(μ)`, so `√n r(μ̂ₙ) = o_p(1) O_p(1)`.
* `theorem_6_8_gaussian`: Hansen (6.5), `ξ ~ N(0, V) ⇒ √n(g(μ̂ₙ) − g(μ)) →d N(0, G'VG)`.
* `lemma_2_5`: Hayashi's statement (continuously differentiable `a`), and
  `lemma_2_5_mvt_false`: the vector mean value theorem used in Hayashi's proof is false for
  `r > 1` (`a(t) = (cos t, sin t)` on `[0, 2π]`), see `docs/corrections.md`.
* `delta_method_real`: the scalar delta method with a normal limit (for Hayashi Review
  Question 2.1.5).
* `theorem_6_9`, `theorem_6_10`: the smooth function model `θ̂ = g(n⁻¹ ∑ h(Yᵢ))`.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The remainder bound behind the delta method: `‖r‖ ≤ (‖x − μ‖⁻¹ ‖r‖) ‖x − μ‖` whenever
`r = 0` at `x = μ`. -/
theorem delta_remainder_le {x μ : E} {r : F} (hr : x = μ → r = 0) :
    ‖r‖ ≤ (‖x - μ‖⁻¹ * ‖r‖) * ‖x - μ‖ := by
  rcases eq_or_ne x μ with h | h
  · simp [hr h]
  · have hn : ‖x - μ‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- **Theorem 6.8** (Hansen, p. 159), the delta method (6.4), and Hayashi **Lemma 2.5**
(p. 93): if `√n(μ̂ₙ − μ) →d ξ` and `g` is differentiable at `μ` with derivative `G'`, then
`√n(g(μ̂ₙ) − g(μ)) →d G'ξ`. Only differentiability at `μ` is assumed (Hansen: continuously
differentiable in a neighbourhood). -/
theorem theorem_6_8 [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {μhat : ℕ → Ω → E} {μ : E} {ξ : Ω' → E}
    (h : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (μhat n ω - μ)) atTop ξ
      (fun _ => P) P')
    {g : E → F} {G : E →L[ℝ] F} (hg : HasFDerivAt g G μ)
    (hm : ∀ n, AEMeasurable (fun ω => g (μhat n ω)) P) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (g (μhat n ω) - g μ)) atTop
      (fun ω => G (ξ ω)) (fun _ => P) P' := by
  have hcons : TendstoInMeasure P μhat atTop (fun _ => μ) :=
    stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution h
  set ψ : E → ℝ := fun x => ‖x - μ‖⁻¹ * ‖g x - g μ - G (x - μ)‖ with hψ
  have hψc : ContinuousAt ψ μ := by
    have h0 : ψ μ = 0 := by simp [hψ]
    rw [ContinuousAt, h0]
    exact hasFDerivAt_iff_tendsto.1 hg
  have hu : TendstoInMeasure P (fun n ω => ψ (μhat n ω)) atTop 0 := by
    have h1 := theorem_6_6 hcons hψc
    have h0 : ψ μ = 0 := by simp [hψ]
    rw [h0] at h1
    exact h1
  have hv : IsOpOne P (fun (n : ℕ) ω => ‖Real.sqrt n • (μhat n ω - μ)‖) := fun ε hε =>
    ((stochorder_isOpOne_of_tendstoInDistribution h) ε hε).imp fun M hM => by simpa using hM
  have hR := stochorder_isop_of_norm_le_mul
    (W := fun (n : ℕ) ω => Real.sqrt n • (g (μhat n ω) - g μ - G (μhat n ω - μ))) hu hv
    fun n ω => by
      rw [abs_norm, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hle := delta_remainder_le (x := μhat n ω) (μ := μ)
        (r := g (μhat n ω) - g μ - G (μhat n ω - μ)) fun hx => by simp [hx]
      calc Real.sqrt n * ‖g (μhat n ω) - g μ - G (μhat n ω - μ)‖
          ≤ Real.sqrt n * ((‖μhat n ω - μ‖⁻¹ * ‖g (μhat n ω) - g μ - G (μhat n ω - μ)‖) *
            ‖μhat n ω - μ‖) := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
        _ ≤ |ψ (μhat n ω)| * (Real.sqrt n * ‖μhat n ω - μ‖) := by
            rw [abs_of_nonneg (by positivity)]
            exact le_of_eq (by ring)
  have hlin := h.continuous_comp G.continuous
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hlin ?_ fun n =>
    ((hm n).sub aemeasurable_const).const_smul _
  refine hR.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, Function.comp_apply, map_sub, map_smul, smul_sub]

/-- **Theorem 6.8** (Hansen, p. 159), (6.5): if `√n(μ̂ₙ − μ) →d N(0, V)` and `g` is
differentiable at `μ` with derivative the matrix `G'` (`Gt` here), then
`√n(g(μ̂ₙ) − g(μ)) →d N(0, G'VG)`; Hayashi, Lemma 2.5 "in particular" (p. 94). -/
theorem theorem_6_8_gaussian {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μhat : ℕ → Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ}
    (hV : V.PosSemidef)
    (h : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (μhat n ω - μ)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {G : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ} (hg : HasFDerivAt g G μ)
    {Gt : Matrix κ ι ℝ} (hG : ∀ x, G x = mulVecE Gt x)
    (hm : ∀ n, AEMeasurable (fun ω => g (μhat n ω)) P) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (g (μhat n ω) - g μ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (Gt * V * Gt.transpose)) := by
  have h1 := theorem_6_8 h hg hm
  have hGe : (fun z => G (id z)) = mulVecE Gt := funext fun z => hG z
  refine slutsky_tendstoInDistribution_id_of_hasLaw h1 ⟨G.continuous.aemeasurable, ?_⟩
  rw [hGe]
  exact slutsky_map_multivariateGaussian_mulVecE Gt hV

/-- Hayashi, **Lemma 2.5** (the "delta method", pp. 93–94), as stated: `xₙ →p β`,
`√n(xₙ − β) →d z`, and `a` with continuous first derivatives give
`√n(a(xₙ) − a(β)) →d A(β)z`, `A(β) = ∂a(β)/∂β'`. (The hypothesis `xₙ →p β` is implied by the
second one, Review Question 2.1.4.) -/
theorem lemma_2_5 [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {x : ℕ → Ω → E} {β : E} {z : Ω' → E}
    (_hx : TendstoInMeasure P x atTop (fun _ => β))
    (h : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (x n ω - β)) atTop z
      (fun _ => P) P')
    (hxm : ∀ n, AEMeasurable (x n) P) {a : E → F} (ha : ContDiff ℝ 1 a) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (a (x n ω) - a β)) atTop
      (fun ω => fderiv ℝ a β (z ω)) (fun _ => P) P' :=
  theorem_6_8 h ((ha.differentiable one_ne_zero) β).hasFDerivAt fun n =>
    ha.continuous.measurable.comp_aemeasurable (hxm n)

/-- Hayashi, proof of **Lemma 2.5** (p. 94): the vector mean value theorem invoked there ("there
exists `yₙ` between `xₙ` and `β` with `a(xₙ) − a(β) = A(yₙ)(xₙ − β)`") is false for vector-valued
`a`: for `a(t) = (cos t, sin t)`, with derivative `A(t) = (−sin t, cos t)`, no `y` at all
satisfies `a(2π) − a(0) = A(y)(2π − 0)`. (The lemma itself is true: `lemma_2_5`.) -/
theorem lemma_2_5_mvt_false :
    (∀ y : ℝ, HasDerivAt (fun t : ℝ => (Real.cos t, Real.sin t)) (-Real.sin y, Real.cos y) y) ∧
      ¬ ∃ y : ℝ, (Real.cos (2 * Real.pi), Real.sin (2 * Real.pi)) - (Real.cos 0, Real.sin 0) =
        (2 * Real.pi - 0) • (-Real.sin y, Real.cos y) := by
  refine ⟨fun y => (Real.hasDerivAt_cos y).prodMk (Real.hasDerivAt_sin y), ?_⟩
  rintro ⟨y, hy⟩
  simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero, sub_self,
    sub_zero, Prod.smul_mk, smul_eq_mul] at hy
  rw [Prod.ext_iff] at hy
  simp only [Prod.fst_zero, Prod.snd_zero] at hy
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hs : Real.sin y = 0 := by
    have := hy.1.symm
    rw [mul_neg, neg_eq_zero, mul_eq_zero] at this
    exact this.resolve_left hpi
  have hc : Real.cos y = 0 := by
    have := hy.2.symm
    rw [mul_eq_zero] at this
    exact this.resolve_left hpi
  have h1 := Real.sin_sq_add_cos_sq y
  rw [hs, hc] at h1
  norm_num at h1

/-- The scalar delta method with a normal limit (Hansen (6.5) and Hayashi Lemma 2.5 for `K = r =
1`): if `√n(xₙ − μ) →d N(0, v)` and `g` has derivative `d` at `μ`, then
`√n(g(xₙ) − g(μ)) →d N(0, d²v)` (e.g. Hayashi Review Question 2.1.5 with `g = 1/·`). -/
theorem delta_method_real {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ}
    {v : NNReal}
    (h : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (X n ω - μ)) atTop id
      (fun _ => P) (gaussianReal 0 v))
    {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d μ) (hm : ∀ n, AEMeasurable (fun ω => g (X n ω)) P) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (g (X n ω) - g μ)) atTop id
      (fun _ => P) (gaussianReal 0 (NNReal.mk (d ^ 2) (sq_nonneg d) * v)) := by
  have h1 := theorem_6_8 (μhat := X) (μ := μ) h hg.hasFDerivAt hm
  refine slutsky_tendstoInDistribution_id_of_hasLaw h1 ⟨by fun_prop, ?_⟩
  have he : (fun ω : ℝ => (ContinuousLinearMap.toSpanSingleton ℝ d) (id ω)) =
      (· * d) := by
    funext x
    simp
  rw [he, gaussianReal_map_mul_const, mul_zero]

/-- **Theorem 6.9** (Hansen, p. 159), the smooth function model, consistency: if `Yᵢ` are
i.i.d., `E‖h(Y)‖ < ∞` and `g` is continuous at `μ = E h(Y)`, then
`θ̂ = g(n⁻¹ ∑ h(Yᵢ)) →p θ = g(μ)`. -/
theorem theorem_6_9 {T G H : Type*} [MeasurableSpace T] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [PseudoMetricSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → T}
    (hY : RandomSample P Y) {h : T → G} (hh : Measurable h)
    (hint : Integrable (fun ω => h (Y 0 ω)) P) {g : G → H}
    (hg : ContinuousAt g (∫ ω, h (Y 0 ω) ∂P)) :
    TendstoInMeasure P (fun n ω => g (sampleMean (fun i ω => h (Y i ω)) n ω)) atTop
      (fun _ => g (∫ ω, h (Y 0 ω) ∂P)) :=
  theorem_6_6 (theorem_6_2 hY hh hint).1 hg

/-- **Theorem 6.10** (Hansen, p. 159), the smooth function model, asymptotic normality: if `Yᵢ`
are i.i.d., `E‖h(Y)‖² < ∞`, and `g` is (measurable and) differentiable at `μ = E h(Y)` with
derivative the matrix `G'` (`Gt`), then `√n(θ̂ − θ) →d N(0, G'VG)`,
`V = E[(h(Y) − μ)(h(Y) − μ)']`. Hansen assumes `G(u)` continuous near `μ`; differentiability at
`μ` suffices. -/
theorem theorem_6_10 {T : Type*} [MeasurableSpace T] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → T}
    (hY : RandomSample P Y) {h : T → EuclideanSpace ℝ ι} (hh : Measurable h)
    (hL : MemLp (fun ω => h (Y 0 ω)) 2 P) {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hgm : Measurable g) {G : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ}
    (hg : HasFDerivAt g G (∫ ω, h (Y 0 ω) ∂P)) {Gt : Matrix κ ι ℝ}
    (hG : ∀ x, G x = mulVecE Gt x) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n •
        (g (sampleMean (fun i ω => h (Y i ω)) n ω) - g (∫ ω, h (Y 0 ω) ∂P))) atTop id
      (fun _ => P)
      (multivariateGaussian 0 (Gt * covMat P (fun ω => h (Y 0 ω)) * Gt.transpose)) := by
  classical
  have hY' := hY.comp hh
  have hclt := theorem_6_3 hY' hL
  exact theorem_6_8_gaussian (clt_covMat_posSemidef hL) hclt hg hG fun n =>
    hgm.comp_aemeasurable (randomSample_measurable_sampleMean hY'.measurable n).aemeasurable

/-- Hayashi, p. 95: a consistent estimator `θ̂ₙ` of `θ` is *asymptotically normal*
(`√n`-consistent, CAN) with asymptotic variance `Avar(θ̂ₙ) = Σ` if `√n(θ̂ₙ − θ) →d N(0, Σ)`. -/
def IsAsymptoticallyNormal {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Measure Ω)
    [IsProbabilityMeasure P] (θhat : ℕ → Ω → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι)
    (Vavar : Matrix ι ι ℝ) : Prop :=
  IsConsistent P θhat θ ∧ TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ))
    atTop id (fun _ => P) (multivariateGaussian 0 Vavar)

/-- Hayashi, p. 95 and Review Question 2.1.4: `√n(θ̂ₙ − θ) →d N(0, Σ)` already makes `θ̂ₙ`
consistent, hence CAN. -/
theorem delta_isAsymptoticallyNormal_of_tendstoInDistribution {ι : Type*} [Fintype ι] [DecidableEq
    ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {θhat : ℕ → Ω → EuclideanSpace ℝ ι}
    {θ : EuclideanSpace ℝ ι} {Vavar : Matrix ι ι ℝ}
    (h : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ)) atTop id
      (fun _ => P) (multivariateGaussian 0 Vavar)) :
    IsAsymptoticallyNormal P θhat θ Vavar :=
  ⟨stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution h, h⟩

end Econometrics.Asymptotics
