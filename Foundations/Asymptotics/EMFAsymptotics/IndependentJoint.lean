/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.Slutsky
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Joint convergence in distribution of independent sequences (Hansen Exercises 7.19, 8.18,
9.2; Hayashi §2.1)

If `Xₙ →d μ` and `Yₙ →d ν` in finite-dimensional real inner product spaces and `Xₙ` is
independent of `Yₙ` for every `n`, then `(Xₙ, Yₙ) →d μ ⊗ ν`, the law of an independent coupling
of the two limits. Marginal convergence alone does not give joint convergence; independence
does, because the characteristic function of the pair factors (Mathlib `charFun_prod`), the
factors converge (Lévy's continuity theorem, `TendstoInDistribution.tendsto_charFun`), and the
product of the limits is the characteristic function of `μ ⊗ ν`
(`TendstoInDistribution.of_tendsto_charFun`). This is the step used whenever two estimators are
computed from independent samples (Hansen Exercises 7.19, 8.18(b), 9.2).

* `indjoint_tendstoInDistribution_toLp`: the joint limit in the Hilbert space `WithLp 2 (E × F)`;
  `indjoint_tendstoInDistribution`: the same in `E × F`.
* `indjoint_continuous_comp`: the continuous mapping theorem for the pair;
  `indjoint_add`, `indjoint_sub`: `Xₙ ± Yₙ →d` the law of `X ± Y` for independent `X ~ μ`,
  `Y ~ ν`; `indjoint_add_conv`: `Xₙ + Yₙ →d μ ∗ ν`.
* The Gaussian case: `indjoint_conv_multivariateGaussian` (`N(0, S₁) ∗ N(0, S₂) = N(0, S₁ + S₂)`),
  `indjoint_map_neg_multivariateGaussian` (`−Z ~ N(0, S)` for `Z ~ N(0, S)`),
  `indjoint_add_gaussian`, `indjoint_sub_gaussian`: `Xₙ ± Yₙ →d N(0, S₁ + S₂)`, and
  `indjoint_neg_gaussian`.
* Stacking: `indjoint_stack_gaussian`: `(Xₙ', Yₙ')' →d N(0, diag(S₁, S₂))`, with
  `indjoint_map_stack_multivariateGaussian` and `indjoint_fromBlocks_posSemidef`.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Complex WithLp
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F] in
/-- The law of an independent pair: if `X ⟂ Y`, the law of `(X, Y)` (in `WithLp 2 (E × F)`) is
the image of the product of the marginal laws. -/
theorem indjoint_map_toLp_eq {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → F}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : IndepFun X Y P) :
    P.map (fun ω => toLp 2 (X ω, Y ω)) = ((P.map X).prod (P.map Y)).map (toLp 2) := by
  rw [← (indepFun_iff_map_prod_eq_prod_map_map hX hY).1 hXY,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.prodMk hY)]
  rfl

/-- **Joint convergence of independent sequences** (the step behind Hansen Exercises 7.19,
8.18(b) and 9.2). If `Xₙ →d μ`, `Yₙ →d ν` and `Xₙ ⟂ Yₙ` for every `n`, then
`(Xₙ, Yₙ) →d μ ⊗ ν` in `WithLp 2 (E × F)`. Proof by characteristic functions and Lévy's
continuity theorem. -/
theorem indjoint_tendstoInDistribution_toLp {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure E} [IsProbabilityMeasure μ] {ν : Measure F} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hY : TendstoInDistribution Y atTop id (fun _ => P) ν) (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => toLp 2 (X n ω, Y n ω)) atTop (toLp 2) (fun _ => P)
      (μ.prod ν) := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => (prod_continuous_toLp 2 E F).measurable.comp_aemeasurable
      ((hX.forall_aemeasurable n).prodMk (hY.forall_aemeasurable n)))
    (by fun_prop) fun t => ?_
  have hlim : charFun ((μ.prod ν).map (toLp 2)) t =
      charFun (μ.map id) (ofLp t).1 * charFun (ν.map id) (ofLp t).2 := by
    rw [Measure.map_id, Measure.map_id]
    exact charFun_prod t
  rw [hlim]
  refine ((hX.tendsto_charFun (ofLp t).1).mul (hY.tendsto_charFun (ofLp t).2)).congr fun n => ?_
  rw [indjoint_map_toLp_eq (hX.forall_aemeasurable n) (hY.forall_aemeasurable n) (hXY n),
    charFun_prod]

/-- **Joint convergence of independent sequences**, in `E × F`: `(Xₙ, Yₙ) →d μ ⊗ ν`. -/
theorem indjoint_tendstoInDistribution {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure E} [IsProbabilityMeasure μ] {ν : Measure F} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hY : TendstoInDistribution Y atTop id (fun _ => P) ν) (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => (X n ω, Y n ω)) atTop id (fun _ => P) (μ.prod ν) :=
  (indjoint_tendstoInDistribution_toLp hX hY hXY).continuous_comp (prod_continuous_ofLp 2 E F)

/-- **Continuous mapping for an independent pair**: `g(Xₙ, Yₙ) →d g(X, Y)` with `X ~ μ`,
`Y ~ ν` independent, for continuous `g`. -/
theorem indjoint_continuous_comp {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure E} [IsProbabilityMeasure μ] {ν : Measure F} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hY : TendstoInDistribution Y atTop id (fun _ => P) ν) (hXY : ∀ n, IndepFun (X n) (Y n) P)
    {g : E × F → G} (hg : Continuous g) :
    TendstoInDistribution (fun n ω => g (X n ω, Y n ω)) atTop g (fun _ => P) (μ.prod ν) :=
  (indjoint_tendstoInDistribution hX hY hXY).continuous_comp hg

/-- **Sum of independent sequences**: `Xₙ + Yₙ →d X + Y` with `X ~ μ`, `Y ~ ν` independent. -/
theorem indjoint_add {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → E} (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hY : TendstoInDistribution Y atTop id (fun _ => P) ν) (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω + Y n ω) atTop (fun p => p.1 + p.2) (fun _ => P)
      (μ.prod ν) :=
  indjoint_continuous_comp hX hY hXY continuous_add

/-- **Difference of independent sequences**: `Xₙ − Yₙ →d X − Y` with `X ~ μ`, `Y ~ ν`
independent. -/
theorem indjoint_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → E} (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hY : TendstoInDistribution Y atTop id (fun _ => P) ν) (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω - Y n ω) atTop (fun p => p.1 - p.2) (fun _ => P)
      (μ.prod ν) :=
  indjoint_continuous_comp hX hY hXY continuous_sub

/-- **Sum of independent sequences**, limit as a law: `Xₙ + Yₙ →d μ ∗ ν` (the convolution). -/
theorem indjoint_add_conv {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → E} (hX : TendstoInDistribution X atTop id (fun _ => P) μ)
    (hY : TendstoInDistribution Y atTop id (fun _ => P) ν) (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω + Y n ω) atTop id (fun _ => P) (μ ∗ ν) :=
  slutsky_tendstoInDistribution_id_of_hasLaw (indjoint_add hX hY hXY) ⟨by fun_prop, rfl⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The convolution of centred Gaussians: `N(0, S₁) ∗ N(0, S₂) = N(0, S₁ + S₂)` for positive
semidefinite `S₁`, `S₂` (the law of the sum of independent normal vectors). -/
theorem indjoint_conv_multivariateGaussian {S₁ S₂ : Matrix ι ι ℝ} (h₁ : S₁.PosSemidef)
    (h₂ : S₂.PosSemidef) :
    multivariateGaussian 0 S₁ ∗ multivariateGaussian 0 S₂ = multivariateGaussian 0 (S₁ + S₂) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_conv, charFun_multivariateGaussian h₁, charFun_multivariateGaussian h₂,
    charFun_multivariateGaussian (h₁.add h₂), ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.add_mulVec,
    dotProduct_add, Complex.ofReal_add]
  ring

/-- The centred Gaussian is symmetric: the image of `N(0, S)` under `z ↦ −z` is `N(0, S)`. -/
theorem indjoint_map_neg_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (fun z => -z) = multivariateGaussian 0 S := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hneg : (fun z : EuclideanSpace ℝ ι => -z) = fun z => (-1 : ℝ) • z := by
    funext z; simp
  rw [hneg, charFun_map_smul, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS]
  congr 1
  simp [Matrix.mulVec_neg, dotProduct_neg]

/-- **Negation in the Gaussian limit**: `Xₙ →d N(0, S)` gives `−Xₙ →d N(0, S)`. -/
theorem indjoint_neg_gaussian {P : Measure Ω} [IsProbabilityMeasure P] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    (hX : TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 S)) :
    TendstoInDistribution (fun n ω => -X n ω) atTop id (fun _ => P) (multivariateGaussian 0 S) :=
  slutsky_tendstoInDistribution_id_of_hasLaw (hX.continuous_comp continuous_neg)
    ⟨by fun_prop, by
      rw [Function.comp_id]
      exact indjoint_map_neg_multivariateGaussian hS⟩

/-- **Sum of independent asymptotically normal sequences**: `Xₙ →d N(0, S₁)`, `Yₙ →d N(0, S₂)`,
`Xₙ ⟂ Yₙ` give `Xₙ + Yₙ →d N(0, S₁ + S₂)`. -/
theorem indjoint_add_gaussian {P : Measure Ω} [IsProbabilityMeasure P] {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) {X Y : ℕ → Ω → EuclideanSpace ℝ ι}
    (hX : TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 S₁))
    (hY : TendstoInDistribution Y atTop id (fun _ => P) (multivariateGaussian 0 S₂))
    (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω + Y n ω) atTop id (fun _ => P)
      (multivariateGaussian 0 (S₁ + S₂)) := by
  refine slutsky_tendstoInDistribution_id_of_hasLaw (indjoint_add_conv hX hY hXY)
    ⟨aemeasurable_id, ?_⟩
  rw [Measure.map_id]
  exact indjoint_conv_multivariateGaussian h₁ h₂

/-- **Difference of independent asymptotically normal sequences**: `Xₙ →d N(0, S₁)`,
`Yₙ →d N(0, S₂)`, `Xₙ ⟂ Yₙ` give `Xₙ − Yₙ →d N(0, S₁ + S₂)` (Hansen Exercises 7.19, 9.2). -/
theorem indjoint_sub_gaussian {P : Measure Ω} [IsProbabilityMeasure P] {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) {X Y : ℕ → Ω → EuclideanSpace ℝ ι}
    (hX : TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 S₁))
    (hY : TendstoInDistribution Y atTop id (fun _ => P) (multivariateGaussian 0 S₂))
    (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω - Y n ω) atTop id (fun _ => P)
      (multivariateGaussian 0 (S₁ + S₂)) := by
  have hY' := indjoint_neg_gaussian h₂ hY
  have hind : ∀ n, IndepFun (X n) (fun ω => -Y n ω) P := fun n =>
    (hXY n).comp measurable_id measurable_neg
  simpa only [sub_eq_add_neg] using indjoint_add_gaussian h₁ h₂ hX hY' hind

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The block-diagonal covariance `diag(S₁, S₂)` of two positive semidefinite blocks is positive
semidefinite. -/
theorem indjoint_fromBlocks_posSemidef [Finite ι] [Finite κ] {S₁ : Matrix ι ι ℝ}
    {S₂ : Matrix κ κ ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun v => ?_⟩
  · exact Matrix.IsHermitian.fromBlocks h₁.1 (by simp) h₂.1
  · rw [Matrix.fromBlocks_mulVec, ← Sum.elim_comp_inl_inr v]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [show star (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) =
        Sum.elim (star (v ∘ Sum.inl)) (star (v ∘ Sum.inr)) by
      funext i; rcases i with i | i <;> rfl, sumElim_dotProduct_sumElim]
    exact add_nonneg (h₁.dotProduct_mulVec_nonneg _) (h₂.dotProduct_mulVec_nonneg _)

/-- The law of the stacked vector `(Z₁', Z₂')'` for independent `Z₁ ~ N(0, S₁)`, `Z₂ ~ N(0, S₂)`
is `N(0, diag(S₁, S₂))`. -/
theorem indjoint_map_stack_multivariateGaussian {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    ((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)).map
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
          toLp 2 (Sum.elim (ofLp p.1) (ofLp p.2))) =
      multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂) := by
  have hg : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
      (toLp 2 (Sum.elim (ofLp p.1) (ofLp p.2)) : EuclideanSpace ℝ (ι ⊕ κ)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    rcases i with i | i
    · exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    · exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  set t₁ : EuclideanSpace ℝ ι := toLp 2 fun i => ofLp t (Sum.inl i)
  set t₂ : EuclideanSpace ℝ κ := toLp 2 fun i => ofLp t (Sum.inr i)
  have hinner : ∀ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ,
      inner ℝ (toLp 2 (Sum.elim (ofLp p.1) (ofLp p.2)) : EuclideanSpace ℝ (ι ⊕ κ)) t =
        inner ℝ p.1 t₁ + inner ℝ p.2 t₂ := fun p => by
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, t₁, t₂, Sum.elim_inl, Sum.elim_inr]
  rw [charFun_apply, integral_map hg.aemeasurable (by fun_prop)]
  simp_rw [hinner, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun z : EuclideanSpace ℝ ι => Complex.exp (inner ℝ z t₁ * I))
      (fun z : EuclideanSpace ℝ κ => Complex.exp (inner ℝ z t₂ * I)),
    ← charFun_apply, ← charFun_apply, charFun_multivariateGaussian h₁,
    charFun_multivariateGaussian h₂,
    charFun_multivariateGaussian (indjoint_fromBlocks_posSemidef h₁ h₂), ← Complex.exp_add]
  congr 1
  have ht : ofLp t = Sum.elim (ofLp t₁) (ofLp t₂) := by
    funext i; rcases i with i | i <;> rfl
  rw [ht, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim, inner_zero_right, Complex.ofReal_zero, zero_mul,
    zero_sub]
  push_cast
  ring

/-- **Stacking independent asymptotically normal vectors**: `Xₙ →d N(0, S₁)`, `Yₙ →d N(0, S₂)`
and `Xₙ ⟂ Yₙ` give `(Xₙ', Yₙ')' →d N(0, diag(S₁, S₂))` (Hansen Exercise 8.18(b)). -/
theorem indjoint_stack_gaussian {P : Measure Ω} [IsProbabilityMeasure P] {S₁ : Matrix ι ι ℝ}
    {S₂ : Matrix κ κ ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef)
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Y : ℕ → Ω → EuclideanSpace ℝ κ}
    (hX : TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 S₁))
    (hY : TendstoInDistribution Y atTop id (fun _ => P) (multivariateGaussian 0 S₂))
    (hXY : ∀ n, IndepFun (X n) (Y n) P) :
    TendstoInDistribution
      (fun n ω => (toLp 2 (Sum.elim (ofLp (X n ω)) (ofLp (Y n ω))) : EuclideanSpace ℝ (ι ⊕ κ)))
      atTop id (fun _ => P) (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂)) := by
  have hg : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
      (toLp 2 (Sum.elim (ofLp p.1) (ofLp p.2)) : EuclideanSpace ℝ (ι ⊕ κ)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    rcases i with i | i
    · exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    · exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  exact slutsky_tendstoInDistribution_id_of_hasLaw (indjoint_continuous_comp hX hY hXY hg)
    ⟨hg.aemeasurable, indjoint_map_stack_multivariateGaussian h₁ h₂⟩

end Econometrics.Asymptotics
