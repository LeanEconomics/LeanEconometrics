/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANConditionalExpectation.Partitioned
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Moments.Covariance

/-!
# Regression to the mean, reverse regression, random coefficients, causal effects

Hansen, *Econometrics* (2022), §§2.26–2.30, pp. 45–54.

Proved:
* §2.26 (regression to the mean): with equal means and variances the slope of the simple linear
  projection is `corr(X, Y)`, `|β| ≤ 1`, `β = 1` iff `Y = X` almost surely, the projection is the
  weighted average `(1 − β)μ + Xβ`; `var[Y] = β²var[X] + var[e]`, so `var[Y] < var[X]` iff
  `β² < 1 − var[e]/var[X]` (the regression fallacy; `regression_fallacy` in `Examples`);
* §2.27 (reverse regression): with equal moments the reverse projection has the same slope and
  intercept, and its slope is `1/β` only in the degenerate case `β² = 1`;
* §2.29, **Theorem 2.11** (random coefficients): `E[Y | X] = X′β`, `var[Y | X] = X′ΣX`;
* §2.30: Definitions 2.6–2.9 (causal effect, average causal effect, conditional average causal
  effect, conditional independence assumption) and **Theorem 2.12**: under the CIA the CEF
  `m(d, x) = ∫ h(d, x, u) dF(u | x)` and its treatment difference is `ACE(x)`; with `D`
  independent of `U` the difference of the treated and untreated means is the ACE; the
  Jennifer–George example (footnotes 12–13, Tables 2.3–2.4, (2.56)) by exact arithmetic.

The conditional independence assumption is Mathlib's `CondIndepFun`; the conditional
distribution `f(u | x)` is Mathlib's regular conditional distribution `condDistrib U X P`.
-/

namespace Hansen.ConditionalExpectation

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- `E[((Y − μ_Y) − t(X − μ_X))²] = var[Y] − 2t cov(X, Y) + t² var[X]`. -/
theorem rtm_quad [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (t : ℝ) :
    ∫ ω, ((Y ω - ∫ ω, Y ω ∂P) - t * (X ω - ∫ ω, X ω ∂P)) ^ 2 ∂P =
      Var[Y; P] - 2 * t * cov[X, Y; P] + t ^ 2 * Var[X; P] := by
  have hx : MemLp (fun ω => X ω - ∫ ω, X ω ∂P) 2 P := hX.sub (memLp_const _)
  have hy : MemLp (fun ω => Y ω - ∫ ω, Y ω ∂P) 2 P := hY.sub (memLp_const _)
  rw [variance_eq_integral hX.aestronglyMeasurable.aemeasurable,
    variance_eq_integral hY.aestronglyMeasurable.aemeasurable, covariance]
  have e : (fun ω => ((Y ω - ∫ ω, Y ω ∂P) - t * (X ω - ∫ ω, X ω ∂P)) ^ 2) =
      fun ω => (Y ω - ∫ ω, Y ω ∂P) ^ 2 -
        2 * t * ((X ω - ∫ ω, X ω ∂P) * (Y ω - ∫ ω, Y ω ∂P)) +
          t ^ 2 * (X ω - ∫ ω, X ω ∂P) ^ 2 := by
    funext ω; ring
  have i1 : Integrable (fun ω => (Y ω - ∫ ω, Y ω ∂P) ^ 2) P := hy.integrable_sq
  have i2 : Integrable (fun ω => 2 * t * ((X ω - ∫ ω, X ω ∂P) * (Y ω - ∫ ω, Y ω ∂P))) P :=
    (hx.integrable_mul hy).const_mul _
  have i3 : Integrable (fun ω => t ^ 2 * (X ω - ∫ ω, X ω ∂P) ^ 2) P :=
    hx.integrable_sq.const_mul _
  have i12 : Integrable (fun ω => (Y ω - ∫ ω, Y ω ∂P) ^ 2 -
      2 * t * ((X ω - ∫ ω, X ω ∂P) * (Y ω - ∫ ω, Y ω ∂P))) P := i1.sub i2
  rw [e, integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul]

/-- Hansen, §2.26, p. 45: with `var[X] = var[Y] = v > 0`, the projection slope
`β = cov(X, Y)/var[X]` is the correlation `cov(X, Y)/√(var[X]var[Y])`, and `|β| ≤ 1`
(Cauchy–Schwarz). -/
theorem regression_to_mean_abs [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) (hv : Var[X; P] = Var[Y; P]) (hpos : 0 < Var[X; P]) :
    cov[X, Y; P] / Var[X; P] = cov[X, Y; P] / Real.sqrt (Var[X; P] * Var[Y; P]) ∧
      |cov[X, Y; P] / Var[X; P]| ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [← hv, Real.sqrt_mul_self hpos.le]
  · have hq := rtm_quad hX hY (cov[X, Y; P] / Var[X; P])
    have h0 : 0 ≤ ∫ ω, ((Y ω - ∫ ω, Y ω ∂P) - cov[X, Y; P] / Var[X; P] *
        (X ω - ∫ ω, X ω ∂P)) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    rw [hq, ← hv] at h0
    have h1 : cov[X, Y; P] ^ 2 ≤ Var[X; P] ^ 2 := by
      field_simp at h0
      nlinarith
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_le_of_sq_le_sq' h1 hpos.le |>.2 |> fun h => by
      rcases abs_cases (cov[X, Y; P]) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;>
        nlinarith [abs_le_of_sq_le_sq' h1 hpos.le]

/-- Hansen, §2.26, p. 45: with equal means and variances (`var[X] > 0`), `β = 1` exactly in the
degenerate case `Y = X` almost surely. -/
theorem regression_to_mean_eq_one [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) (hμ : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P) (hv : Var[X; P] = Var[Y; P])
    (hpos : 0 < Var[X; P]) : cov[X, Y; P] / Var[X; P] = 1 ↔ Y =ᵐ[P] X := by
  have hq := rtm_quad hX hY 1
  rw [← hv] at hq
  constructor
  · intro h1
    have hc : cov[X, Y; P] = Var[X; P] := by
      rw [div_eq_one_iff_eq hpos.ne'] at h1; exact h1
    rw [hc] at hq
    have h0 : ∫ ω, ((Y ω - ∫ ω, Y ω ∂P) - 1 * (X ω - ∫ ω, X ω ∂P)) ^ 2 ∂P = 0 := by
      rw [hq]; ring
    have hint : Integrable (fun ω => ((Y ω - ∫ ω, Y ω ∂P) - 1 * (X ω - ∫ ω, X ω ∂P)) ^ 2) P :=
      ((hY.sub (memLp_const _)).sub ((hX.sub (memLp_const _)).const_mul 1)).integrable_sq
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp h0
    filter_upwards [hae] with ω hω
    simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero, one_mul] at hω
    rw [hμ] at hω
    linarith
  · intro hae
    have hc : cov[X, Y; P] = Var[X; P] := by
      rw [covariance, variance_eq_integral hX.aestronglyMeasurable.aemeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω hω
      rw [hω, ← hμ]
      ring
    rw [hc, div_self hpos.ne']

/-- Hansen, §2.26, p. 45: with `μ_Y = μ_X = μ`, the intercept (2.39) is `α = (1 − β)μ` and the
projection is `P(Y | X) = (1 − β)μ + Xβ`, a weighted average of `μ` (weight `1 − β`) and `X`
(weight `β`; the text reverses the weights, correction 8). -/
theorem regression_to_mean_weights (μ β x : ℝ) :
    (μ - μ * β) + x * β = (1 - β) * μ + β * x := by
  ring

/-- Hansen, §2.26, p. 45: for the simple projection `Y = Xβ + α + e` (with
`β = cov(X, Y)/var[X]`, `α = μ_Y − μ_Xβ`), `var[Y] = β²var[X] + var[e]`. -/
theorem regression_var_decomp [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) (hpos : 0 < Var[X; P]) :
    Var[Y; P] = (cov[X, Y; P] / Var[X; P]) ^ 2 * Var[X; P] +
      Var[fun ω => Y ω - ((∫ ω, Y ω ∂P) - (∫ ω, X ω ∂P) * (cov[X, Y; P] / Var[X; P]) +
        X ω * (cov[X, Y; P] / Var[X; P])); P] := by
  set β := cov[X, Y; P] / Var[X; P]
  have he : (fun ω => Y ω - ((∫ ω, Y ω ∂P) - (∫ ω, X ω ∂P) * β + X ω * β)) =
      fun ω => (Y ω - ∫ ω, Y ω ∂P) - β * (X ω - ∫ ω, X ω ∂P) := by
    funext ω; ring
  have hm : MemLp (fun ω => (Y ω - ∫ ω, Y ω ∂P) - β * (X ω - ∫ ω, X ω ∂P)) 2 P :=
    (hY.sub (memLp_const _)).sub ((hX.sub (memLp_const _)).const_mul β)
  have hmean : ∫ ω, ((Y ω - ∫ ω, Y ω ∂P) - β * (X ω - ∫ ω, X ω ∂P)) ∂P = 0 := by
    have i1 : Integrable (fun ω => Y ω - ∫ ω, Y ω ∂P) P :=
      (hY.sub (memLp_const _)).integrable one_le_two
    have i2 : Integrable (fun ω => β * (X ω - ∫ ω, X ω ∂P)) P :=
      ((hX.sub (memLp_const _)).const_mul β).integrable one_le_two
    have i3 : Integrable (fun ω => X ω - ∫ ω, X ω ∂P) P :=
      (hX.sub (memLp_const _)).integrable one_le_two
    rw [integral_sub i1 i2, integral_const_mul,
      integral_sub (hY.integrable one_le_two) (integrable_const _),
      integral_sub (hX.integrable one_le_two) (integrable_const _)]
    simp
  rw [he, variance_eq_integral hm.aestronglyMeasurable.aemeasurable, hmean]
  simp only [sub_zero]
  rw [rtm_quad hX hY β]
  have h1 : β * Var[X; P] = cov[X, Y; P] := by
    simp only [β]; field_simp
  have h2 : β ^ 2 * Var[X; P] = β * cov[X, Y; P] := by rw [sq, mul_assoc, h1]
  linarith

/-- Hansen, §2.26, p. 45: `var[Y] < var[X]` if and only if `β² < 1 − var[e]/var[X]` (given
`var[Y] = β²var[X] + var[e]` and `var[X] > 0`). -/
theorem regression_var_lt_iff {vY vX ve β : ℝ} (hd : vY = β ^ 2 * vX + ve) (hpos : 0 < vX) :
    vY < vX ↔ β ^ 2 < 1 - ve / vX := by
  have e : 1 - ve / vX = (vX - ve) / vX := by field_simp
  rw [hd, e, lt_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Hansen, §2.27, p. 46 (reverse regression): with equal means and variances the reverse
projection of `X` on `Y` has slope `β* = cov(X, Y)/var[Y] = β` and intercept
`α* = μ_X − μ_Yβ* = α`. -/
theorem reverse_regression [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hμ : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P) (hv : Var[X; P] = Var[Y; P]) :
    cov[Y, X; P] / Var[Y; P] = cov[X, Y; P] / Var[X; P] ∧
      (∫ ω, X ω ∂P) - (∫ ω, Y ω ∂P) * (cov[Y, X; P] / Var[Y; P]) =
        (∫ ω, Y ω ∂P) - (∫ ω, X ω ∂P) * (cov[X, Y; P] / Var[X; P]) := by
  rw [covariance_comm, ← hv, hμ]
  exact ⟨rfl, rfl⟩

/-- Hansen, §2.27, p. 46: inverting the projection (2.51) does not give the reverse projection:
its slope `1/β` equals the reverse slope `β` only in the degenerate case `β² = 1`. -/
theorem reverse_regression_not_inverse {β : ℝ} (hβ : β ≠ 0) : 1 / β = β ↔ β ^ 2 = 1 := by
  constructor
  · intro h
    field_simp at h
    nlinarith
  · intro h
    field_simp
    nlinarith

/-- Independence pull-out: if `X` and `U` are independent then
`E[f(X)g(U) | X] = f(X)E[g(U)]`. -/
theorem indep_cef_mul [IsProbabilityMeasure P] {E E' : Type*} [mE : MeasurableSpace E]
    [mE' : MeasurableSpace E'] {X : Ω → E} {U : Ω → E'} (hX : Measurable X) (hU : Measurable U)
    (hind : IndepFun X U P) {f : E → ℝ} {g : E' → ℝ} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) (hfi : Integrable (fun ω => f (X ω)) P)
    (hgi : Integrable (fun ω => g (U ω)) P) :
    cef P X (fun ω => f (X ω) * g (U ω)) =ᵐ[P] fun ω => f (X ω) * ∫ ω, g (U ω) ∂P := by
  have hprod : Integrable (fun ω => f (X ω) * g (U ω)) P :=
    (hind.comp hf.measurable hg.measurable).integrable_mul hfi hgi
  have h1 := condExp_mul_of_stronglyMeasurable_left (cef_comp_stronglyMeasurable X hf) hprod hgi
  have h2 : P[fun ω => g (U ω) | mE.comap X] =ᵐ[P] fun _ => ∫ ω, g (U ω) ∂P :=
    condExp_indep_eq hU.comap_le hX.comap_le (cef_comp_stronglyMeasurable U hg) hind.symm
  unfold cef
  filter_upwards [h1, h2] with ω h1ω h2ω
  rw [show (fun ω => f (X ω) * g (U ω)) = (fun ω => f (X ω)) * fun ω => g (U ω) from rfl,
    h1ω]
  simp only [Pi.mul_apply, h2ω]

/-- **Theorem 2.11** (Hansen, p. 48, linear random coefficient model): if `Y = X′η` with `η`
independent of `X`, `E‖X‖² < ∞` and `E‖η‖² < ∞`, then `E[Y | X] = X′β` with `β = E[η]`. -/
theorem theorem_2_11_mean {k : Type*} [Fintype k] [IsProbabilityMeasure P] {X η : Ω → k → ℝ}
    (hXm : Measurable X) (hηm : Measurable η) (hind : IndepFun X η P)
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 P) (hη : ∀ i, MemLp (fun ω => η ω i) 2 P) :
    cef P X (fun ω => X ω ⬝ᵥ η ω) =ᵐ[P] fun ω => X ω ⬝ᵥ (fun i => ∫ ω, η ω i ∂P) := by
  have hcomp : ∀ i, cef P X (fun ω => X ω i * η ω i) =ᵐ[P]
      fun ω => X ω i * ∫ ω, η ω i ∂P := fun i =>
    indep_cef_mul hXm hηm hind (measurable_pi_apply i).stronglyMeasurable
      (measurable_pi_apply i).stronglyMeasurable ((hX i).integrable one_le_two)
      ((hη i).integrable one_le_two)
  have hint : ∀ i ∈ Finset.univ, Integrable (fun ω => X ω i * η ω i) P := fun i _ =>
    (hind.comp (measurable_pi_apply i) (measurable_pi_apply i)).integrable_mul
      ((hX i).integrable one_le_two) ((hη i).integrable one_le_two)
  have hsum : (fun ω => X ω ⬝ᵥ η ω) = ∑ i, fun ω => X ω i * η ω i := by
    funext ω
    simp [dotProduct, Finset.sum_apply]
  have hfs := condExp_finsetSum hint (MeasurableSpace.comap X inferInstance) (μ := P)
  have hall : ∀ᵐ ω ∂P, ∀ i, cef P X (fun ω => X ω i * η ω i) ω = X ω i * ∫ ω, η ω i ∂P :=
    ae_all_iff.mpr hcomp
  unfold cef at hall ⊢
  rw [hsum]
  filter_upwards [hfs, hall] with ω h1 h2
  rw [h1, Finset.sum_apply]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ => h2 i

/-- **Theorem 2.11** (Hansen, p. 48, linear random coefficient model): under the same conditions,
`var[Y | X] = X′ΣX` with `Σ = var[η]`, `Σᵢⱼ = cov(ηᵢ, ηⱼ)`: the error `e = X′(η − β)` is
conditionally heteroskedastic, its variance a quadratic function of `X`. -/
theorem theorem_2_11_var {k : Type*} [Fintype k] [IsProbabilityMeasure P] {X η : Ω → k → ℝ}
    (hXm : Measurable X) (hηm : Measurable η) (hind : IndepFun X η P)
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 P) (hη : ∀ i, MemLp (fun ω => η ω i) 2 P) :
    cvar P X (fun ω => X ω ⬝ᵥ η ω) =ᵐ[P]
      fun ω => X ω ⬝ᵥ ((fun i j => cov[fun ω => η ω i, fun ω => η ω j; P]) *ᵥ X ω) := by
  set β : k → ℝ := fun i => ∫ ω, η ω i ∂P
  have hmean := theorem_2_11_mean hXm hηm hind hX hη
  have hsq : (fun ω => X ω ⬝ᵥ η ω) - P[fun ω => X ω ⬝ᵥ η ω | MeasurableSpace.comap X inferInstance]
      =ᵐ[P] fun ω => X ω ⬝ᵥ (η ω - β) := by
    have hmean' : P[fun ω => X ω ⬝ᵥ η ω | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω => X ω ⬝ᵥ β := hmean
    filter_upwards [hmean'] with ω hω
    simp only [Pi.sub_apply, hω, dotProduct_sub]
  set F : k × k → (k → ℝ) → ℝ := fun p x => x p.1 * x p.2
  set G : k × k → (k → ℝ) → ℝ := fun p y => (y p.1 - β p.1) * (y p.2 - β p.2)
  have hFm : ∀ p, StronglyMeasurable (F p) := fun p =>
    ((measurable_pi_apply p.1).mul (measurable_pi_apply p.2)).stronglyMeasurable
  have hGm : ∀ p, StronglyMeasurable (G p) := fun p =>
    (((measurable_pi_apply p.1).sub_const _).mul
      ((measurable_pi_apply p.2).sub_const _)).stronglyMeasurable
  have hFi : ∀ p, Integrable (fun ω => F p (X ω)) P := fun p =>
    (hX p.1).integrable_mul (hX p.2)
  have hGi : ∀ p, Integrable (fun ω => G p (η ω)) P := fun p =>
    ((hη p.1).sub (memLp_const _)).integrable_mul ((hη p.2).sub (memLp_const _))
  have hcomp : ∀ p, cef P X (fun ω => F p (X ω) * G p (η ω)) =ᵐ[P]
      fun ω => F p (X ω) * ∫ ω, G p (η ω) ∂P := fun p =>
    indep_cef_mul hXm hηm hind (hFm p) (hGm p) (hFi p) (hGi p)
  have hint : ∀ p ∈ Finset.univ, Integrable (fun ω => F p (X ω) * G p (η ω)) P := fun p _ =>
    (hind.comp (hFm p).measurable (hGm p).measurable).integrable_mul (hFi p) (hGi p)
  have hexp : (fun ω => X ω ⬝ᵥ (η ω - β)) ^ 2 = ∑ p, fun ω => F p (X ω) * G p (η ω) := by
    funext ω
    simp only [Pi.pow_apply, Finset.sum_apply, F, G, dotProduct, Pi.sub_apply, sq,
      Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hfs := condExp_finsetSum hint (MeasurableSpace.comap X inferInstance) (μ := P)
  have hall : ∀ᵐ ω ∂P, ∀ p, cef P X (fun ω => F p (X ω) * G p (η ω)) ω =
      F p (X ω) * ∫ ω, G p (η ω) ∂P := ae_all_iff.mpr hcomp
  unfold cvar condVar
  have hcongr := condExp_congr_ae (m := MeasurableSpace.comap X inferInstance)
    (hsq.fun_comp (fun x => x ^ 2))
  unfold cef at hall
  filter_upwards [hcongr, hfs, hall] with ω h1 h2 h3
  have h1' : P[((fun ω => X ω ⬝ᵥ η ω) -
      P[fun ω => X ω ⬝ᵥ η ω | MeasurableSpace.comap X inferInstance]) ^ 2 |
        MeasurableSpace.comap X inferInstance] ω =
      P[(fun ω => X ω ⬝ᵥ (η ω - β)) ^ 2 | MeasurableSpace.comap X inferInstance] ω := h1
  rw [h1', hexp, h2, Finset.sum_apply]
  simp only [h3, F, G, covariance, dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Hansen, Definition 2.6, (2.53), p. 49: the causal effect `C(U) = h(1, U) − h(0, U)` of a
binary treatment `D ∈ {0, 1}` (`false`, `true`) in the model `Y = h(D, U)` ((2.52)). -/
def causalEffect {Υ : Type*} (h : Bool → Υ → ℝ) (u : Υ) : ℝ :=
  h true u - h false u

/-- Hansen, Definition 2.7, p. 50: the average causal effect `ACE = E[C(U)]`. -/
noncomputable def ace {Υ : Type*} (P : Measure Ω) (h : Bool → Υ → ℝ) (U : Ω → Υ) : ℝ :=
  ∫ ω, causalEffect h (U ω) ∂P

/-- Hansen, §2.30, p. 50: if the treatment `D` is independent of `U` (random assignment), the
CEF of `Y = h(D, U)` given `D` is `m(d) = E[h(d, U)]`, so the difference of the treated and
untreated means `m(1) − m(0)` is the ACE. -/
theorem ace_of_indep [IsProbabilityMeasure P] {Υ : Type*} [MeasurableSpace Υ] {D : Ω → Bool}
    {U : Ω → Υ} (hD : Measurable D) (hU : Measurable U) (hind : IndepFun D U P)
    {h : Bool → Υ → ℝ} (hh : ∀ d, StronglyMeasurable (h d))
    (hint : ∀ d, Integrable (fun ω => h d (U ω)) P) :
    cef P D (fun ω => h (D ω) (U ω)) =ᵐ[P]
        (fun ω => if D ω then ∫ ω, h true (U ω) ∂P else ∫ ω, h false (U ω) ∂P) ∧
      (∫ ω, h true (U ω) ∂P) - ∫ ω, h false (U ω) ∂P = ace P h U := by
  have hind1 : ∀ (d : Bool), Integrable (fun ω => (fun b : Bool => if b = d then (1 : ℝ) else 0)
      (D ω)) P := fun d => (integrable_const 1).mono'
      ((measurable_of_countable (fun b : Bool => if b = d then (1 : ℝ) else 0)).comp
        hD).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        by_cases h : D ω = d <;> simp [h])
  have hsm : ∀ (d : Bool), StronglyMeasurable (fun b : Bool => if b = d then (1 : ℝ) else 0) :=
    fun d => (measurable_of_countable _).stronglyMeasurable
  have hc := fun d => indep_cef_mul hD hU hind (hsm d) (hh d) (hind1 d) (hint d)
  have hY : (fun ω => h (D ω) (U ω)) =
      (fun ω => (if D ω = true then (1 : ℝ) else 0) * h true (U ω)) +
        fun ω => (if D ω = false then (1 : ℝ) else 0) * h false (U ω) := by
    funext ω
    rcases hb : D ω with _ | _ <;> simp [hb]
  have hi : ∀ d, Integrable (fun ω => (if D ω = d then (1 : ℝ) else 0) * h d (U ω)) P :=
    fun d => (hind.comp (hsm d).measurable (hh d).measurable).integrable_mul (hind1 d) (hint d)
  refine ⟨?_, ?_⟩
  · unfold cef
    rw [hY]
    have hadd := condExp_add (hi true) (hi false) (MeasurableSpace.comap D inferInstance)
      (μ := P)
    have h1 := hc true
    have h2 := hc false
    unfold cef at h1 h2
    filter_upwards [hadd, h1, h2] with ω ha h1ω h2ω
    rw [ha, Pi.add_apply, h1ω, h2ω]
    rcases hb : D ω with _ | _ <;> simp
  · rw [ace, ← integral_sub (hint true) (hint false)]
    rfl

/-- Hansen, Definition 2.8, p. 52: the conditional average causal effect
`ACE(x) = E[C(X, U) | X = x] = ∫ C(x, u) f(u | x) du`, with `f(u | x)` the conditional
distribution of `U` given `X` (Mathlib's `condDistrib`), in the model `Y = h(D, X, U)` ((2.54)). -/
noncomputable def aceX {γ Υ : Type*} [MeasurableSpace γ] [MeasurableSpace Υ]
    [StandardBorelSpace Υ] [Nonempty Υ] (P : Measure Ω) [IsFiniteMeasure P]
    (h : Bool → γ → Υ → ℝ) (X : Ω → γ) (U : Ω → Υ) (x : γ) : ℝ :=
  ∫ u, (h true x u - h false x u) ∂(condDistrib U X P x)

/-- Hansen, §2.30, p. 52: the regression `m(d, x) = ∫ h(d, x, u) f(u | x) du` of the outcome on
treatment and covariates under the conditional independence assumption. -/
noncomputable def ciaRegression {γ Υ : Type*} [MeasurableSpace γ] [MeasurableSpace Υ]
    [StandardBorelSpace Υ] [Nonempty Υ] (P : Measure Ω) [IsFiniteMeasure P]
    (h : Bool → γ → Υ → ℝ) (X : Ω → γ) (U : Ω → Υ) (d : Bool) (x : γ) : ℝ :=
  ∫ u, h d x u ∂(condDistrib U X P x)

/-- **Theorem 2.12** (Hansen, p. 53): in the structural model `Y = h(D, X, U)` ((2.54)), the
conditional independence assumption (Definition 2.9: `D ⫫ U | X`) implies that
* the CEF of `Y` given `(X, D)` is `m(D, X)` with `m(d, x) = ∫ h(d, x, u) f(u | x) du`;
* the regression derivative with respect to treatment is the conditional ACE,
  `∇m(d, x) = m(1, x) − m(0, x) = ACE(x)` ((2.55)), for almost every `x`;
* `ACE(X) = E[C(X, U) | X]` (Definition 2.8). -/
theorem theorem_2_12 [IsProbabilityMeasure P] [StandardBorelSpace Ω] {γ Υ : Type*}
    [mγ : MeasurableSpace γ] [MeasurableSpace Υ] [StandardBorelSpace Υ] [Nonempty Υ]
    {D : Ω → Bool} {X : Ω → γ} {U : Ω → Υ} (hD : Measurable D) (hX : Measurable X)
    (hU : Measurable U)
    {h : Bool → γ → Υ → ℝ} (hh : Measurable (fun p : Bool × γ × Υ => h p.1 p.2.1 p.2.2))
    (hint : ∀ d, Integrable (fun ω => h d (X ω) (U ω)) P)
    (hcia : CondIndepFun (mγ.comap X) hX.comap_le D U P) :
    cef P (fun ω => (X ω, D ω)) (fun ω => h (D ω) (X ω) (U ω)) =ᵐ[P]
        (fun ω => ciaRegression P h X U (D ω) (X ω)) ∧
      (∀ᵐ x ∂P.map X, ciaRegression P h X U true x - ciaRegression P h X U false x =
        aceX P h X U x) ∧
      cef P X (fun ω => h true (X ω) (U ω) - h false (X ω) (U ω)) =ᵐ[P]
        (fun ω => aceX P h X U (X ω)) := by
  have hW : Measurable (fun ω => (X ω, D ω)) := hX.prodMk hD
  -- the CIA as an equality of conditional distributions
  have hcd := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hU hD hX).mp hcia
  have hcd' : ∀ᵐ ω ∂P, condDistrib U (fun ω => (X ω, D ω)) P (X ω, D ω) =
      condDistrib U X P (X ω) := by
    filter_upwards [ae_of_ae_map hW.aemeasurable hcd] with ω hω
    rw [hω, Kernel.prodMkRight_apply]
  -- measurability
  set F : (γ × Bool) × Υ → ℝ := fun q => h q.1.2 q.1.1 q.2
  have hF : StronglyMeasurable F := by
    have : F = (fun p : Bool × γ × Υ => h p.1 p.2.1 p.2.2) ∘
        (fun q : (γ × Bool) × Υ => (q.1.2, q.1.1, q.2)) := rfl
    rw [this]
    exact (hh.comp (by fun_prop)).stronglyMeasurable
  have hY : Integrable (fun ω => h (D ω) (X ω) (U ω)) P := by
    refine ((hint true).norm.add (hint false).norm).mono' ?_ ?_
    · exact (hF.comp_measurable (hW.prodMk hU)).aestronglyMeasurable
    · filter_upwards with ω
      rcases hb : D ω with _ | _ <;> simp
  have hd : ∀ d, StronglyMeasurable (fun q : γ × Υ => h d q.1 q.2) := fun d =>
    (hh.comp (by fun_prop : Measurable fun q : γ × Υ => (d, q.1, q.2))).stronglyMeasurable
  refine ⟨?_, ?_, ?_⟩
  · have hce := condExp_prod_ae_eq_integral_condDistrib hW hU.aemeasurable hF hY
    unfold cef
    filter_upwards [hce, hcd'] with ω h1 h2
    rw [h1, h2]
    rfl
  · have hmap : ∀ d, ∀ᵐ x ∂P.map X, Integrable (fun u => h d x u) (condDistrib U X P x) := by
      intro d
      have hi : Integrable (fun q : γ × Υ => h d q.1 q.2) (P.map fun ω => (X ω, U ω)) :=
        (integrable_map_measure (hd d).aestronglyMeasurable
          (hX.prodMk hU).aemeasurable).mpr (hint d)
      exact hi.condDistrib_ae_map hX.aemeasurable hU.aemeasurable
    filter_upwards [hmap true, hmap false] with x h1 h2
    rw [ciaRegression, ciaRegression, aceX, integral_sub h1 h2]
  · have hsub : StronglyMeasurable (fun q : γ × Υ => h true q.1 q.2 - h false q.1 q.2) :=
      (hd true).sub (hd false)
    have hce := condExp_prod_ae_eq_integral_condDistrib hX hU.aemeasurable hsub
      ((hint true).sub (hint false))
    exact hce

/-- The Jennifer–George example (Hansen, §2.30, pp. 49–54): the population probability of
type `t` (`true` = Jennifer, probability 1/2), test score `s` (`true` = high) and college `d`.
A high score has probability 3/4 for Jennifer and 1/4 for George; college has probability 3/4
after a high and 1/4 after a low score. -/
def jgProb (t s d : Bool) : ℚ :=
  (1 / 2) * (if s then (if t then 3 / 4 else 1 / 4) else (if t then 1 / 4 else 3 / 4)) *
    (if d then (if s then 3 / 4 else 1 / 4) else (if s then 1 / 4 else 3 / 4))

/-- The Jennifer–George wages (Hansen, p. 49): Jennifer earns $10 or $20, George $8 or $12, as a
high-school or college graduate. -/
def jgWage (t d : Bool) : ℚ :=
  if t then (if d then 20 else 10) else (if d then 12 else 8)

/-- Hansen, p. 50, footnotes 12–13: `P[college | Jennifer] = (3/4)² + (1/4)² = 62.5%` and
`P[college | George] = (3/4)(1/4) + (1/4)(3/4) = 37.5%`. -/
theorem jg_footnotes :
    (∑ s, jgProb true s true) / (1 / 2) = 5 / 8 ∧
      (∑ s, jgProb false s true) / (1 / 2) = 3 / 8 := by
  simp only [Fintype.sum_bool, jgProb]
  norm_num

/-- Hansen, p. 50, Table 2.3: among 32 sampled individuals, 10 high-school graduates earn $8 and
6 earn $10; 6 college graduates earn $12 and 10 earn $20. -/
theorem jg_table_2_3 :
    32 * ∑ s, jgProb false s false = 10 ∧ 32 * ∑ s, jgProb true s false = 6 ∧
      32 * ∑ s, jgProb false s true = 6 ∧ 32 * ∑ s, jgProb true s true = 10 := by
  simp only [Fintype.sum_bool, jgProb]
  norm_num

/-- Hansen, pp. 50–51: the average wage is $8.75 for high-school and $17.00 for college
graduates; the regression difference $8.25 overstates the average causal effect $7. -/
theorem jg_regression_vs_ace :
    (∑ t, ∑ s, jgProb t s false * jgWage t false) / (∑ t, ∑ s, jgProb t s false) = 35 / 4 ∧
      (∑ t, ∑ s, jgProb t s true * jgWage t true) / (∑ t, ∑ s, jgProb t s true) = 17 ∧
      (17 : ℚ) - 35 / 4 = 33 / 4 ∧
      (1 / 2 : ℚ) * (jgWage true true - jgWage true false) +
        (1 / 2) * (jgWage false true - jgWage false false) = 7 := by
  simp only [Fintype.sum_bool, jgProb, jgWage]
  norm_num

/-- Hansen, p. 53: the conditional ACE is $8.50 given a high and $5.50 given a low score (3/4 of
high scorers are Jennifers), and the unconditional ACE is their average $7 (half score high). -/
theorem jg_conditional_ace :
    jgProb true true true / (jgProb true true true + jgProb false true true) = 3 / 4 ∧
      (3 / 4 : ℚ) * 10 + (1 / 4) * 4 = 17 / 2 ∧ (1 / 4 : ℚ) * 10 + (3 / 4) * 4 = 11 / 2 ∧
      (∑ t, ∑ d, jgProb t true d) = 1 / 2 ∧ ((17 / 2 : ℚ) + 11 / 2) / 2 = 7 := by
  simp only [Fintype.sum_bool, jgProb]
  norm_num

/-- Hansen, p. 54, Table 2.4 and (2.56): the mean wages by college and test score are $9.50,
$18.00, $8.50, $14.00, and the saturated regression is
`1.00 highscore + 5.50 college + 3.00 highscore × college + 8.50`. -/
theorem jg_table_2_4 :
    (∑ t, jgProb t true false * jgWage t false) / (∑ t, jgProb t true false) = 19 / 2 ∧
      (∑ t, jgProb t true true * jgWage t true) / (∑ t, jgProb t true true) = 18 ∧
      (∑ t, jgProb t false false * jgWage t false) / (∑ t, jgProb t false false) = 17 / 2 ∧
      (∑ t, jgProb t false true * jgWage t true) / (∑ t, jgProb t false true) = 14 ∧
      (17 / 2 : ℚ) + 1 = 19 / 2 ∧ (17 / 2 : ℚ) + 11 / 2 = 14 ∧
      (17 / 2 : ℚ) + 1 + 11 / 2 + 3 = 18 ∧ (11 / 2 : ℚ) + 3 = 17 / 2 := by
  simp only [Fintype.sum_bool, jgProb, jgWage]
  norm_num

/-- Hansen, p. 54, Table 2.4: the cell counts among 32 individuals (high score: 1 at $8, 3 at
$10 without college, 3 at $12, 9 at $20 with college; low score: 9, 3, 3, 1). -/
theorem jg_table_2_4_counts :
    32 * jgProb false true false = 1 ∧ 32 * jgProb true true false = 3 ∧
      32 * jgProb false true true = 3 ∧ 32 * jgProb true true true = 9 ∧
      32 * jgProb false false false = 9 ∧ 32 * jgProb true false false = 3 ∧
      32 * jgProb false false true = 3 ∧ 32 * jgProb true false true = 1 := by
  simp only [jgProb]
  norm_num

/-- Hansen, p. 53: in the example the CIA holds: given the score, college attendance has the
same probability for both types (`P[D = 1 | type, score] = P[D = 1 | score]`). -/
theorem jg_cia (s : Bool) :
    jgProb true s true / (jgProb true s true + jgProb true s false) =
      jgProb false s true / (jgProb false s true + jgProb false s false) := by
  cases s <;> simp only [jgProb] <;> norm_num

end Hansen.ConditionalExpectation
