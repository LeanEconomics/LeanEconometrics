import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import AKMMSovereignDefault.GumbelProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Sym.Card
import EMFSamplingDistributions.NormalCdf
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Algebra.BigOperators.Intervals
import HANBinaryChoice.Models
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.EMetricSpace.Lipschitz
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Multinomial response and multinomial logit (Hansen, §§26.2–26.3, pp. 829–832)

The latent utility model (26.1) `U_j* = X'β_j + ε_j` with choice `Y = j` iff `U_j* ≥ U_ℓ*` for
all `ℓ`, the simple multinomial logit (26.2), Definitions 26.1–26.2 (Type I extreme value and
GEV), Theorem 26.1 for i.i.d. Type I extreme value errors, the likelihood and its global
concavity, and the marginal effects (26.4)–(26.5).

* `logitProb v j = e^{v_j}/Σ_ℓ e^{v_ℓ}`; bounds and sum to one (`logit_pos`, `logit_le_one`,
  `logit_sum`, citing AKMM's `ev_logit_pos`, `ev_logit_sum`); shift and base invariance
  (`logit_add_const`, `logit_sub_base`); the binary case is Hansen Ch 25's logistic
  (`logit_binary`).
* Non-identification in (26.1): adding `X'γ` to every utility, or multiplying all utilities by
  `c > 0`, leaves the choice event unchanged (`mr_location_invariant`, `mr_scale_invariant`).
* Definition 26.1 is AKMM's `ev_gumbelCDF` (`def_26_1`); Definition 26.2 is `gevCDF`.
  For `J = 1` it is Type I extreme value (`gev_one_dim`); for `τ = 1` it is the product of
  Type I extreme value c.d.f.s (`gev_tau_one`) and the product Gumbel law has this c.d.f.
  (`gev_tau_one_law`).
* Theorem 26.1 with `τ = 1` as a statement about the product Gumbel law (`theorem_26_1_iid`,
  AKMM's `ev_logit_of_gumbel`). The general `τ` is in `GEV`.
* The likelihood: `π(Y | X, β) = Π_j P_j^{1{Y = j}} = P_Y` (`logit_pmf`), the log-likelihood
  (`logitLogLik`, `logit_loglik_eq`), convexity of log-sum-exp (`lse_convex`) and global
  concavity of the log-likelihood (`logit_loglik_concave`).
* Marginal effects: the softmax derivative (`logit_hasDerivAt`) and (26.4) (`eq_26_4`); the
  AME estimator (26.5) (`ameHat`).
-/

namespace Hansen.MultipleChoice

open MeasureTheory Finset AKMM.SovereignDefault
open scoped Matrix

/-- Hansen, (26.2), p. 831: the multinomial logit probability `e^{v_j}/Σ_ℓ e^{v_ℓ}` of
alternative `j` with index values `v_ℓ` (for the simple multinomial logit `v_ℓ = x'β_ℓ`). -/
noncomputable def logitProb {ι : Type*} [Fintype ι] (v : ι → ℝ) (j : ι) : ℝ :=
  Real.exp (v j) / ∑ ℓ, Real.exp (v ℓ)

/-- The log-sum-exp function `log Σ_ℓ e^{v_ℓ}`. -/
noncomputable def lse {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.log (∑ ℓ, Real.exp (v ℓ))

/-- Hansen, (26.2), p. 831: the simple multinomial logit response probability
`P_j(x) = exp(x'β_j)/Σ_ℓ exp(x'β_ℓ)`. -/
noncomputable def mlogitP {ι : Type*} [Fintype ι] {k : ℕ} (β : ι → Fin k → ℝ)
    (x : Fin k → ℝ) (j : ι) : ℝ :=
  logitProb (fun ℓ => x ⬝ᵥ β ℓ) j

/-- The denominator `Σ_ℓ e^{v_ℓ}` is positive. -/
theorem logit_den_pos {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    0 < ∑ ℓ, Real.exp (v ℓ) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- Hansen, Exercise 26.1, p. 851: `P_j > 0` (AKMM `ev_logit_pos`). -/
theorem logit_pos {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) (j : ι) :
    0 < logitProb v j :=
  ev_logit_pos v j

/-- Hansen, Exercise 26.1, p. 851: `Σ_j P_j = 1` (AKMM `ev_logit_sum`). -/
theorem logit_sum {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    ∑ j, logitProb v j = 1 :=
  ev_logit_sum v

/-- Hansen, Exercise 26.1, p. 851: `P_j ≤ 1`. -/
theorem logit_le_one {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) (j : ι) :
    logitProb v j ≤ 1 := by
  rw [← logit_sum v]
  exact single_le_sum (fun i _ => (logit_pos v i).le) (mem_univ j)

/-- `P_j < 1` when there are at least two alternatives. -/
theorem logit_lt_one {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) {j ℓ : ι} (h : ℓ ≠ j) :
    logitProb v j < 1 := by
  classical
  rw [← logit_sum v, ← add_sum_erase _ _ (mem_univ j)]
  have : 0 < ∑ i ∈ univ.erase j, logitProb v i :=
    sum_pos' (fun i _ => (logit_pos v i).le) ⟨ℓ, mem_erase.2 ⟨h, mem_univ ℓ⟩, logit_pos v ℓ⟩
  linarith

/-- `log P_j = v_j − log Σ_ℓ e^{v_ℓ}`. -/
theorem logit_log {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) (j : ι) :
    Real.log (logitProb v j) = v j - lse v := by
  unfold logitProb lse
  rw [Real.log_div (Real.exp_pos _).ne' (logit_den_pos v).ne', Real.log_exp]

/-- Hansen, p. 830: adding a common constant to every index leaves the logit probabilities
unchanged (the location normalisation). -/
theorem logit_add_const {ι : Type*} [Fintype ι] (v : ι → ℝ) (c : ℝ) (j : ι) :
    logitProb (fun ℓ => v ℓ + c) j = logitProb v j := by
  unfold logitProb
  simp only [Real.exp_add, ← sum_mul]
  rw [mul_div_mul_right _ _ (Real.exp_pos c).ne']

/-- Hansen, Exercise 26.2, p. 851: the logit probabilities depend on the indices only through
the differences `v_ℓ − v_J` from a base alternative `J`. -/
theorem logit_sub_base {ι : Type*} [Fintype ι] (v : ι → ℝ) (J j : ι) :
    logitProb v j = logitProb (fun ℓ => v ℓ - v J) j := by
  simpa [sub_eq_add_neg] using (logit_add_const v (-v J) j).symm

/-- Hansen, (26.2), p. 831: the multinomial logit includes binary logit (`J = 2`): with two
alternatives `P_1 = Λ(v_1 − v_2)`, the logistic function of Ch 25. -/
theorem logit_binary (v : Fin 2 → ℝ) : logitProb v 0 = Real.sigmoid (v 0 - v 1) := by
  unfold logitProb
  rw [Real.sigmoid_def, Fin.sum_univ_two]
  have h0 := Real.exp_pos (v 0)
  have h1 := Real.exp_pos (v 1)
  rw [Real.exp_neg, Real.exp_sub]
  field_simp

/-- The choice event `{ε : U_ℓ* ≤ U_j* for all ℓ}` of the latent utility model (26.1) with
indices `v_ℓ` and errors `ε`. -/
def choiceSet {ι : Type*} (v : ι → ℝ) (j : ι) : Set (ι → ℝ) :=
  {ε | ∀ ℓ, v ℓ + ε ℓ ≤ v j + ε j}

/-- **Hansen, §26.2**, p. 830: in (26.1) the choice is unaltered when `X'γ` is added to every
utility, so only the differences `β_j − β_ℓ` can be identified. -/
theorem mr_location_invariant {ι : Type*} {k : ℕ} (β : ι → Fin k → ℝ) (γ x : Fin k → ℝ)
    (j : ι) :
    choiceSet (fun ℓ => x ⬝ᵥ (β ℓ + γ)) j = choiceSet (fun ℓ => x ⬝ᵥ β ℓ) j := by
  ext ε
  simp only [choiceSet, Set.mem_ofPred_eq, dotProduct_add]
  exact forall_congr' fun ℓ => by constructor <;> intro h <;> linarith

/-- **Hansen, §26.2**, p. 830: the choice is unchanged when every utility is multiplied by a
positive constant, so the scale of the coefficients is not identified. -/
theorem mr_scale_invariant {ι : Type*} (v : ι → ℝ) {c : ℝ} (hc : 0 < c) (j : ι) :
    {ε : ι → ℝ | ∀ ℓ, c * (v ℓ + ε ℓ) ≤ c * (v j + ε j)} = choiceSet v j := by
  ext ε
  simp only [choiceSet, Set.mem_ofPred_eq]
  exact forall_congr' fun ℓ => mul_le_mul_iff_right₀ hc

/-- **Definition 26.1** (Hansen, p. 831): the Type I extreme value distribution function
`F(ε) = exp(−exp(−ε))`, AKMM's `ev_gumbelCDF`. -/
theorem def_26_1 (ε : ℝ) : ev_gumbelCDF ε = Real.exp (-Real.exp (-ε)) := rfl

/-- **Definition 26.2** (Hansen, (26.3), p. 831): the GEV joint distribution function
`F(ε₁, …, ε_J) = exp(−[Σ_j exp(−ε_j/τ)]^τ)`, `0 < τ ≤ 1`. -/
noncomputable def gevCDF {ι : Type*} [Fintype ι] (τ : ℝ) (ε : ι → ℝ) : ℝ :=
  Real.exp (-(∑ j, Real.exp (-ε j / τ)) ^ τ)

/-- Hansen, p. 831: for `J = 1` the GEV distribution (26.3) is Type I extreme value. -/
theorem gev_one_dim {τ : ℝ} (hτ : 0 < τ) (ε : Unit → ℝ) :
    gevCDF τ ε = ev_gumbelCDF (ε ()) := by
  unfold gevCDF ev_gumbelCDF
  rw [Fintype.sum_unique, ← Real.exp_mul, show -ε default / τ * τ = -ε () by
    simp only [PUnit.default_eq_unit]; field_simp]

/-- Hansen, p. 831: for `τ = 1` the GEV distribution (26.3) is the product of independent
Type I extreme value distribution functions. -/
theorem gev_tau_one {ι : Type*} [Fintype ι] (ε : ι → ℝ) :
    gevCDF 1 ε = ∏ j, ev_gumbelCDF (ε j) := by
  unfold gevCDF ev_gumbelCDF
  rw [Real.rpow_one, ← sum_neg_distrib, Real.exp_sum]
  simp only [div_one]

/-- Hansen, p. 831: the law of i.i.d. Type I extreme value errors (the product of AKMM's
Gumbel laws) has the GEV distribution function (26.3) with `τ = 1`. -/
theorem gev_tau_one_law {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (Measure.pi fun _ : ι => ev_gumbel) (Set.Iic a) = ENNReal.ofReal (gevCDF 1 a) := by
  have hP : IsProbabilityMeasure ev_gumbel := gp_isProbabilityMeasure
  rw [← Set.pi_univ_Iic, Measure.pi_pi, gev_tau_one]
  simp only [gp_measure_Iic]
  rw [ENNReal.ofReal_prod_of_nonneg (s := univ) (f := fun j => ev_gumbelCDF (a j))
    fun j _ => (Real.exp_pos _).le]

/-- **Theorem 26.1** (Hansen, p. 831) for `τ = 1`: with i.i.d. Type I extreme value errors the
response probabilities of `U_j* = x'β_j + ε_j` are the multinomial logit (26.2). Proved as
AKMM's `ev_logit_of_gumbel`; the general `τ` is `theorem_26_1`. -/
theorem theorem_26_1_iid {n k : ℕ} (β : Fin (n + 1) → Fin k → ℝ) (x : Fin k → ℝ)
    (j : Fin (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) => ev_gumbel) (choiceSet (fun ℓ => x ⬝ᵥ β ℓ) j) =
      ENNReal.ofReal (mlogitP β x j) :=
  ev_logit_of_gumbel _ j

/-- Hansen, p. 832: the probability mass function `π(Y | X, β) = Π_j P_j(X | β)^{1{Y = j}}`
equals `P_Y(X | β)`. -/
theorem logit_pmf {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → ℝ) (y : ι) :
    ∏ j, P j ^ (if y = j then 1 else 0) = P y := by
  rw [prod_eq_single y (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

/-- Hansen, p. 832: the multinomial logit log-likelihood `ℓ_n(β) = Σ_i log P_{Y_i}(X_i | β)`. -/
noncomputable def logitLogLik {ι : Type*} [Fintype ι] {n k : ℕ} (Y : Fin n → ι)
    (X : Fin n → Fin k → ℝ) (β : ι → Fin k → ℝ) : ℝ :=
  ∑ i, Real.log (mlogitP β (X i) (Y i))

/-- Hansen, p. 832: `ℓ_n(β) = Σ_i Σ_j 1{Y_i = j} log P_j(X_i | β)
= Σ_i (X_i'β_{Y_i} − log Σ_ℓ exp(X_i'β_ℓ))`. -/
theorem logit_loglik_eq {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {n k : ℕ}
    (Y : Fin n → ι) (X : Fin n → Fin k → ℝ) (β : ι → Fin k → ℝ) :
    logitLogLik Y X β = ∑ i, ∑ j, (if Y i = j then 1 else 0) * Real.log (mlogitP β (X i) j) ∧
      logitLogLik Y X β = ∑ i, (X i ⬝ᵥ β (Y i) - lse fun ℓ => X i ⬝ᵥ β ℓ) := by
  refine ⟨?_, ?_⟩
  · unfold logitLogLik
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (Y i) (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  · unfold logitLogLik mlogitP
    exact sum_congr rfl fun i _ => logit_log _ _

/-- Convexity of log-sum-exp: `v ↦ log Σ_ℓ e^{v_ℓ}` is convex (from the convexity of `exp`). -/
theorem lse_convex {ι : Type*} [Fintype ι] [Nonempty ι] :
    ConvexOn ℝ Set.univ (lse : (ι → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun u _ w _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold lse
  set Su := ∑ ℓ, Real.exp (u ℓ)
  set Sw := ∑ ℓ, Real.exp (w ℓ)
  have hSu : 0 < Su := logit_den_pos u
  have hSw : 0 < Sw := logit_den_pos w
  rw [Real.log_le_iff_le_exp (logit_den_pos _)]
  have hpt : ∀ ℓ, Real.exp ((a • u + b • w) ℓ) ≤ Real.exp (a * Real.log Su + b * Real.log Sw) *
      (a * (Real.exp (u ℓ) / Su) + b * (Real.exp (w ℓ) / Sw)) := by
    intro ℓ
    have hc := convexOn_exp.2 (Set.mem_univ (u ℓ - Real.log Su))
      (Set.mem_univ (w ℓ - Real.log Sw)) ha hb hab
    simp only [smul_eq_mul] at hc
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hSu, Real.exp_log hSw] at hc
    calc Real.exp ((a • u + b • w) ℓ)
        = Real.exp (a * Real.log Su + b * Real.log Sw) *
          Real.exp (a * (u ℓ - Real.log Su) + b * (w ℓ - Real.log Sw)) := by
          rw [← Real.exp_add]; congr 1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
  calc ∑ ℓ, Real.exp ((a • u + b • w) ℓ)
      ≤ ∑ ℓ, Real.exp (a * Real.log Su + b * Real.log Sw) *
        (a * (Real.exp (u ℓ) / Su) + b * (Real.exp (w ℓ) / Sw)) := sum_le_sum fun ℓ _ => hpt ℓ
    _ = Real.exp (a * Real.log Su + b * Real.log Sw) *
        (a * ((∑ ℓ, Real.exp (u ℓ)) / Su) + b * ((∑ ℓ, Real.exp (w ℓ)) / Sw)) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div]
    _ = Real.exp (a * Real.log Su + b * Real.log Sw) := by
        rw [div_self hSu.ne', div_self hSw.ne', mul_one, mul_one, hab, mul_one]

/-- The linear map `β ↦ (x'β_ℓ)_ℓ`. -/
def indexMap {ι : Type*} {k : ℕ} (x : Fin k → ℝ) : (ι → Fin k → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun β ℓ := x ⬝ᵥ β ℓ
  map_add' β β' := by funext ℓ; simp [dotProduct_add]
  map_smul' c β := by funext ℓ; simp [dotProduct_smul]

/-- **Hansen, §26.3**, p. 832: the multinomial logit log-likelihood is globally concave in
`β = (β_1, …, β_J)`. -/
theorem logit_loglik_concave {ι : Type*} [Fintype ι] [Nonempty ι] {n k : ℕ}
    (Y : Fin n → ι) (X : Fin n → Fin k → ℝ) :
    ConcaveOn ℝ Set.univ (logitLogLik Y X) := by
  classical
  have h : logitLogLik Y X = fun β => ∑ i, (X i ⬝ᵥ β (Y i) - lse (indexMap (X i) β)) := by
    funext β
    exact (logit_loglik_eq Y X β).2
  rw [h]
  have hi : ∀ i ∈ (univ : Finset (Fin n)), ConcaveOn ℝ Set.univ
      (fun β : ι → Fin k → ℝ => X i ⬝ᵥ β (Y i) - lse (indexMap (X i) β)) := by
    intro i _
    have hl : ConcaveOn ℝ Set.univ (fun β : ι → Fin k → ℝ => X i ⬝ᵥ β (Y i)) :=
      ((LinearMap.proj (Y i)).comp (indexMap (ι := ι) (X i))).concaveOn convex_univ
    have hc : ConvexOn ℝ Set.univ (fun β : ι → Fin k → ℝ => lse (indexMap (X i) β)) := by
      exact (lse_convex (ι := ι)).comp_linearMap (indexMap (ι := ι) (X i))
    exact hl.sub hc
  have hs : ∀ s : Finset (Fin n), ConcaveOn ℝ Set.univ
      (fun β : ι → Fin k → ℝ => ∑ i ∈ s, (X i ⬝ᵥ β (Y i) - lse (indexMap (X i) β))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using concaveOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := ι → Fin k → ℝ))
    | insert a s ha ih =>
      simp only [sum_insert ha]
      exact (hi a (mem_univ a)).add ih
  exact hs univ

/-- The softmax derivative: if each index `v_ℓ(t)` has derivative `v'_ℓ`, then
`dP_j/dt = P_j (v'_j − Σ_ℓ v'_ℓ P_ℓ)`. -/
theorem logit_hasDerivAt {ι : Type*} [Fintype ι] [Nonempty ι] (v : ℝ → ι → ℝ) (v' : ι → ℝ)
    (t : ℝ) (hv : ∀ ℓ, HasDerivAt (fun s => v s ℓ) (v' ℓ) t) (j : ι) :
    HasDerivAt (fun s => logitProb (v s) j)
      (logitProb (v t) j * (v' j - ∑ ℓ, v' ℓ * logitProb (v t) ℓ)) t := by
  unfold logitProb
  have hD : HasDerivAt (fun s => ∑ ℓ, Real.exp (v s ℓ)) (∑ ℓ, Real.exp (v t ℓ) * v' ℓ) t :=
    HasDerivAt.fun_sum fun ℓ _ => (hv ℓ).exp
  have h := ((hv j).exp).div hD (logit_den_pos (v t)).ne'
  convert h using 1
  have hS := (logit_den_pos (v t)).ne'
  have hsum : ∑ ℓ, v' ℓ * (Real.exp (v t ℓ) / ∑ ℓ, Real.exp (v t ℓ)) =
      (∑ ℓ, Real.exp (v t ℓ) * v' ℓ) / ∑ ℓ, Real.exp (v t ℓ) := by
    rw [sum_div]; exact sum_congr rfl fun _ _ => by ring
  rw [hsum]
  field_simp

/-- Hansen, (26.4), p. 832: the marginal effect `δ_j(x) = P_j(x)(β_j − Σ_ℓ β_ℓ P_ℓ(x))`. -/
noncomputable def logitME {ι : Type*} [Fintype ι] {k : ℕ} (β : ι → Fin k → ℝ) (x : Fin k → ℝ)
    (j : ι) : Fin k → ℝ :=
  mlogitP β x j • (β j - ∑ ℓ, mlogitP β x ℓ • β ℓ)

/-- **Hansen, (26.4)**, p. 832 (Exercise 26.3): `∂P_j(x)/∂x = δ_j(x)`; the derivative of
`P_j` at `x` in every direction `h` is `h'δ_j(x)`. -/
theorem eq_26_4 {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ} (β : ι → Fin k → ℝ)
    (x h : Fin k → ℝ) (j : ι) :
    HasDerivAt (fun t : ℝ => mlogitP β (x + t • h) j) (logitME β x j ⬝ᵥ h) 0 := by
  have hv : ∀ ℓ, HasDerivAt (fun s : ℝ => (x + s • h) ⬝ᵥ β ℓ) (h ⬝ᵥ β ℓ) 0 := by
    intro ℓ
    have : (fun s : ℝ => (x + s • h) ⬝ᵥ β ℓ) = fun s => x ⬝ᵥ β ℓ + s * (h ⬝ᵥ β ℓ) := by
      funext s; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h ⬝ᵥ β ℓ)).const_add (x ⬝ᵥ β ℓ)
  have hd := logit_hasDerivAt (fun s => fun ℓ => (x + s • h) ⬝ᵥ β ℓ) _ 0 hv j
  simp only [zero_smul, add_zero] at hd
  refine hd.congr_deriv ?_
  unfold logitME mlogitP
  rw [smul_dotProduct, sub_dotProduct, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, dotProduct_comm h]
  congr 2
  exact sum_congr rfl fun ℓ _ => mul_comm _ _

/-- Hansen, (26.5), p. 832: the average marginal effect estimator
`AME_j = n⁻¹ Σ_i δ̂_j(X_i)`. -/
noncomputable def ameHat {ι : Type*} [Fintype ι] {n k : ℕ} (βh : ι → Fin k → ℝ)
    (X : Fin n → Fin k → ℝ) (j : ι) : Fin k → ℝ :=
  (n : ℝ)⁻¹ • ∑ i, logitME βh (X i) j

/-- Hansen, p. 832: the marginal effects sum to zero across alternatives,
`Σ_j δ_j(x) = 0` (the probabilities sum to one). -/
theorem logitME_sum {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ} (β : ι → Fin k → ℝ)
    (x : Fin k → ℝ) : ∑ j, logitME β x j = 0 := by
  unfold logitME
  simp only [smul_sub, sum_sub_distrib, ← sum_smul]
  have : ∑ j, mlogitP β x j = 1 := logit_sum _
  rw [this, one_smul, sub_self]

end Hansen.MultipleChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Theorem 26.1: GEV errors give multinomial logit (Hansen, §26.3 and §26.13, pp. 831–832, 849–850)

The analytic content of McFadden's Theorem 26.1 for every dissimilarity parameter `τ > 0`.

* `gevS τ ε = Σ_ℓ exp(−ε_ℓ/τ)` and the partial derivative
  `F_j(ε) = ∂F/∂ε_j = exp(−S^τ) S^{τ−1} exp(−ε_j/τ)` of the GEV distribution function (26.3)
  (`gevPartial`, `gev_hasDerivAt`, `gev_partial_nonneg`, `gev_partial_continuous`).
* `eq_26_27_gev`: the integral (26.27) `∫ F_j(v + μ_{j1}, …, v + μ_{jJ}) dv` with
  `μ_{jℓ} = m_j − m_ℓ` equals `exp(m_j/τ)/Σ_ℓ exp(m_ℓ/τ)`, by the computation on p. 850 and
  AKMM's `ev_integral`; `theorem_26_1` states it for `m_ℓ = X'β_ℓ`.
* `theorem_26_1_scale`: the response probabilities are the multinomial logit with coefficients
  `β_j/τ`; `theorem_26_1_tau_not_identified`: `(τ, β)` and `(τ', (τ'/τ)β)` give the same
  probabilities, so `τ` is not identified.
* Properties of (26.3) as a distribution function: values in `(0, 1)` (`gevCDF_pos`,
  `gevCDF_lt_one`), monotone in each argument (`gevCDF_mono`).

The passage from the integral (26.27) to `P[Y = j]` for a random vector with distribution
function (26.3) is `ChoiceFromCDF`; the existence of a probability law on `ℝ^J` with
distribution function (26.3) for `τ < 1` is not constructed here (see the source map).
-/

namespace Hansen.MultipleChoice

open MeasureTheory Finset AKMM.SovereignDefault
open scoped Matrix

/-- The inner sum `S(ε) = Σ_ℓ exp(−ε_ℓ/τ)` of (26.3). -/
noncomputable def gevS {ι : Type*} [Fintype ι] (τ : ℝ) (ε : ι → ℝ) : ℝ :=
  ∑ ℓ, Real.exp (-ε ℓ / τ)

/-- Hansen, p. 849: the partial derivative `F_j(ε) = ∂F(ε)/∂ε_j`
`= exp(−S^τ) S^{τ−1} exp(−ε_j/τ)` of the GEV distribution function (26.3). -/
noncomputable def gevPartial {ι : Type*} [Fintype ι] (τ : ℝ) (ε : ι → ℝ) (j : ι) : ℝ :=
  Real.exp (-gevS τ ε ^ τ) * gevS τ ε ^ (τ - 1) * Real.exp (-ε j / τ)

/-- `S(ε) > 0`. -/
theorem gevS_pos {ι : Type*} [Fintype ι] [Nonempty ι] (τ : ℝ) (ε : ι → ℝ) : 0 < gevS τ ε :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- (26.3) in terms of `S`: `F(ε) = exp(−S(ε)^τ)`. -/
theorem gevCDF_eq {ι : Type*} [Fintype ι] (τ : ℝ) (ε : ι → ℝ) :
    gevCDF τ ε = Real.exp (-gevS τ ε ^ τ) := rfl

/-- The GEV distribution function (26.3) is positive. -/
theorem gevCDF_pos {ι : Type*} [Fintype ι] (τ : ℝ) (ε : ι → ℝ) : 0 < gevCDF τ ε :=
  Real.exp_pos _

/-- The GEV distribution function (26.3) is below one. -/
theorem gevCDF_lt_one {ι : Type*} [Fintype ι] [Nonempty ι] (τ : ℝ) (ε : ι → ℝ) :
    gevCDF τ ε < 1 := by
  rw [gevCDF_eq, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
  exact Real.rpow_pos_of_pos (gevS_pos τ ε) τ

/-- The GEV distribution function (26.3) is nondecreasing in each argument (`τ > 0`). -/
theorem gevCDF_mono {ι : Type*} [Fintype ι] {τ : ℝ} (hτ : 0 < τ) {ε ε' : ι → ℝ}
    (h : ε ≤ ε') : gevCDF τ ε ≤ gevCDF τ ε' := by
  rw [gevCDF_eq, gevCDF_eq, Real.exp_le_exp, neg_le_neg_iff]
  refine Real.rpow_le_rpow (sum_nonneg fun _ _ => (Real.exp_pos _).le) ?_ hτ.le
  refine sum_le_sum fun ℓ _ => Real.exp_le_exp.2 ?_
  exact div_le_div_of_nonneg_right (neg_le_neg (h ℓ)) hτ.le

/-- The partial derivative `F_j` is nonnegative. -/
theorem gev_partial_nonneg {ι : Type*} [Fintype ι] (τ : ℝ) (ε : ι → ℝ) (j : ι) :
    0 ≤ gevPartial τ ε j := by
  unfold gevPartial
  refine mul_nonneg (mul_nonneg (Real.exp_pos _).le ?_) (Real.exp_pos _).le
  exact Real.rpow_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) _

/-- The partial derivative `F_j` is continuous on `ℝ^J`. -/
theorem gev_partial_continuous {ι : Type*} [Fintype ι] [Nonempty ι] (τ : ℝ) (j : ι) :
    Continuous fun ε : ι → ℝ => gevPartial τ ε j := by
  unfold gevPartial
  have hS : Continuous fun ε : ι → ℝ => gevS τ ε := by unfold gevS; fun_prop
  refine ((Real.continuous_exp.comp ((hS.rpow_const fun ε => Or.inl (gevS_pos τ ε).ne').neg)).mul
    (hS.rpow_const fun ε => Or.inl (gevS_pos τ ε).ne')).mul ?_
  fun_prop

/-- `S` along the `j`-th coordinate: `S(ε with ε_j = t) = exp(−t/τ) + Σ_{ℓ ≠ j} exp(−ε_ℓ/τ)`. -/
theorem gevS_update {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ℝ) (ε : ι → ℝ) (j : ι)
    (t : ℝ) :
    gevS τ (Function.update ε j t) =
      Real.exp (-t / τ) + ∑ ℓ ∈ univ.erase j, Real.exp (-ε ℓ / τ) := by
  unfold gevS
  rw [← add_sum_erase _ _ (mem_univ j), Function.update_self]
  congr 1
  exact sum_congr rfl fun ℓ hℓ => by rw [Function.update_of_ne (ne_of_mem_erase hℓ)]

/-- **Hansen, p. 849**: `F_j = ∂F/∂ε_j`: the GEV distribution function (26.3) has partial
derivative `gevPartial τ ε j` in its `j`-th argument (`τ > 0`). -/
theorem gev_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ℝ} (hτ : 0 < τ)
    (ε : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => gevCDF τ (Function.update ε j t)) (gevPartial τ ε j) (ε j) := by
  have hne : Nonempty ι := ⟨j⟩
  set C := ∑ ℓ ∈ univ.erase j, Real.exp (-ε ℓ / τ)
  have hfun : (fun t => gevCDF τ (Function.update ε j t)) =
      fun t => Real.exp (-(Real.exp (-t / τ) + C) ^ τ) := by
    funext t; rw [gevCDF_eq, gevS_update]
  have hSε : Real.exp (-ε j / τ) + C = gevS τ ε := by
    rw [← gevS_update, Function.update_eq_self]
  have hpos : 0 < Real.exp (-ε j / τ) + C := hSε ▸ gevS_pos τ ε
  have h1 : HasDerivAt (fun t => Real.exp (-t / τ) + C)
      (Real.exp (-ε j / τ) * (-1 / τ)) (ε j) := by
    have : HasDerivAt (fun t : ℝ => -t / τ) (-1 / τ) (ε j) := by
      simpa using ((hasDerivAt_id (ε j)).neg).div_const τ
    exact this.exp.add_const C
  have h2 := (h1.rpow_const (p := τ) (Or.inl hpos.ne')).neg.exp
  rw [hfun]
  refine h2.congr_deriv ?_
  simp only [Pi.neg_apply]
  unfold gevPartial
  rw [← hSε]
  field_simp

/-- **Hansen, (26.27) and p. 850** for the GEV distribution (26.3): with
`μ_{jℓ} = m_j − m_ℓ`, `∫ F_j(v + μ_{j1}, …, v + μ_{jJ}) dv = exp(m_j/τ)/Σ_ℓ exp(m_ℓ/τ)`
for every `τ > 0`. -/
theorem eq_26_27_gev {ι : Type*} [Fintype ι] {τ : ℝ} (hτ : 0 < τ) (m : ι → ℝ) (j : ι) :
    ∫ v, gevPartial τ (fun ℓ => v + (m j - m ℓ)) j = logitProb (fun ℓ => m ℓ / τ) j := by
  have hne : Nonempty ι := ⟨j⟩
  set A := ∑ ℓ, Real.exp ((m ℓ - m j) / τ) with hA
  have hApos : 0 < A := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hc : 0 < A ^ τ := Real.rpow_pos_of_pos hApos τ
  have hS : ∀ v, gevS τ (fun ℓ => v + (m j - m ℓ)) = Real.exp (-v / τ) * A := by
    intro v
    unfold gevS
    rw [hA, mul_sum]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  have hpt : ∀ v, gevPartial τ (fun ℓ => v + (m j - m ℓ)) j =
      A ^ (τ - 1) * (Real.exp (-v) * Real.exp (-(A ^ τ * Real.exp (-v)))) := by
    intro v
    unfold gevPartial
    rw [hS, Real.mul_rpow (Real.exp_pos _).le hApos.le,
      Real.mul_rpow (Real.exp_pos _).le hApos.le, ← Real.exp_mul, ← Real.exp_mul]
    beta_reduce
    rw [sub_self, add_zero]
    have e1 : -v / τ * τ = -v := by field_simp
    rw [e1]
    have e2 : Real.exp (-v / τ * (τ - 1)) * Real.exp (-v / τ) = Real.exp (-v) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring_nf
    calc Real.exp (-(Real.exp (-v) * A ^ τ)) * (Real.exp (-v / τ * (τ - 1)) * A ^ (τ - 1)) *
          Real.exp (-v / τ)
        = A ^ (τ - 1) * ((Real.exp (-v / τ * (τ - 1)) * Real.exp (-v / τ)) *
          Real.exp (-(A ^ τ * Real.exp (-v)))) := by ring_nf
      _ = _ := by rw [e2]
  simp only [hpt]
  rw [integral_const_mul, ev_integral hc]
  unfold logitProb
  rw [Real.rpow_sub_one hApos.ne']
  have h1 : A ^ τ / A * (1 / A ^ τ) = 1 / A := by field_simp
  rw [h1]
  change _ = Real.exp (m j / τ) / ∑ ℓ, Real.exp (m ℓ / τ)
  have hA' : A = (∑ ℓ, Real.exp (m ℓ / τ)) / Real.exp (m j / τ) := by
    rw [hA, sum_div]
    exact sum_congr rfl fun ℓ _ => by rw [← Real.exp_sub]; congr 1; ring
  rw [hA', one_div, inv_div]

/-- **Theorem 26.1** (Hansen, p. 831; proof pp. 849–850): with `U_j* = X'β_j + ε_j` and GEV
errors (26.3), the integral (26.27) that gives `P[Y = j]` equals
`exp(X'β_j/τ)/Σ_ℓ exp(X'β_ℓ/τ)`, for every `τ > 0` (so for `0 < τ ≤ 1`). The identification of
(26.27) with `P[Y = j]` for a law with distribution function (26.3) is
`theorem_26_1_law`. -/
theorem theorem_26_1 {ι : Type*} [Fintype ι] {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (β : ι → Fin k → ℝ) (X : Fin k → ℝ) (j : ι) :
    ∫ v, gevPartial τ (fun ℓ => v + (X ⬝ᵥ β j - X ⬝ᵥ β ℓ)) j =
      Real.exp (X ⬝ᵥ β j / τ) / ∑ ℓ, Real.exp (X ⬝ᵥ β ℓ / τ) :=
  eq_26_27_gev hτ (fun ℓ => X ⬝ᵥ β ℓ) j

/-- Hansen, p. 832: the response probabilities of Theorem 26.1 are the multinomial logit (26.2)
with coefficients `β*_j = β_j/τ`. -/
theorem theorem_26_1_scale {ι : Type*} [Fintype ι] {k : ℕ} {τ : ℝ} (β : ι → Fin k → ℝ)
    (X : Fin k → ℝ) (j : ι) :
    logitProb (fun ℓ => X ⬝ᵥ β ℓ / τ) j = mlogitP (fun ℓ => τ⁻¹ • β ℓ) X j := by
  unfold mlogitP
  congr 1
  funext ℓ
  rw [dotProduct_smul, smul_eq_mul, div_eq_inv_mul]

/-- Hansen, p. 832: the dissimilarity parameter is not identified: `(τ, β)` and
`(τ', (τ'/τ)β)` give the same response probabilities. -/
theorem theorem_26_1_tau_not_identified {ι : Type*} [Fintype ι] {k : ℕ} {τ τ' : ℝ}
    (hτ : 0 < τ) (hτ' : 0 < τ') (β : ι → Fin k → ℝ) (X : Fin k → ℝ) (j : ι) :
    logitProb (fun ℓ => X ⬝ᵥ ((τ' / τ) • β ℓ) / τ') j = logitProb (fun ℓ => X ⬝ᵥ β ℓ / τ) j := by
  congr 1
  funext ℓ
  rw [dotProduct_smul, smul_eq_mul]
  field_simp

end Hansen.MultipleChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Choice probabilities from a joint distribution function: (26.27) (Hansen, §26.13, p. 849)

The step of the proofs of Theorems 26.1–26.3 that turns a joint distribution function into a
choice probability: if `ε` has law `ν` on `ℝ^J` with distribution function `F`, `F` has a
continuous partial derivative `F_j` in its `j`-th argument, and `μ_{jj} = 0`, then
`P[ε_ℓ ≤ ε_j + μ_{jℓ} for all ℓ] = ∫ F_j(v + μ_{j1}, …, v + μ_{jJ}) dv` (26.27).

The proof (`cfc_choice_prob`) differentiates `g(t) = P[ε_j ≤ t, ε_ℓ ≤ ε_j + μ_{jℓ} ∀ℓ]`: an
increment `g(s') − g(s)` lies between two increments of `F` in its `j`-th argument
(`cfc_increment`), so by the mean value theorem and the continuity of `F_j` the derivative is
`F_j(t + μ_{j·})`; the fundamental theorem of calculus on `ℝ` finishes. This makes precise the
text's "the `J − 1` inner set of integrals equals `F_j`", which presupposes a joint density.

* `theorem_26_1_law`: **Theorem 26.1** as a statement about any law with GEV distribution
  function (26.3): `P[Y = j] = exp(X'β_j/τ)/Σ_ℓ exp(X'β_ℓ/τ)`. Instance: the product Gumbel law
  for `τ = 1` (`theorem_26_1_law_instance`), where it agrees with `theorem_26_1_iid`.
-/

namespace Hansen.MultipleChoice

open MeasureTheory Filter Topology Finset AKMM.SovereignDefault
open scoped Matrix

/-- The probability of a strip `{s < ε_j ≤ s', ε_ℓ ≤ a_ℓ (ℓ ≠ j)}` is the increment
`F(a; ε_j = s') − F(a; ε_j = s)` of the distribution function. -/
theorem cfc_strip {ι : Type*} [Finite ι] [DecidableEq ι] (ν : Measure (ι → ℝ))
    [IsFiniteMeasure ν] (F : (ι → ℝ) → ℝ) (hF : ∀ a, ν.real (Set.Iic a) = F a) (j : ι)
    (a : ι → ℝ) {s s' : ℝ} (hss : s ≤ s') :
    ν.real (Set.Iic (Function.update a j s') \ Set.Iic (Function.update a j s)) =
      F (Function.update a j s') - F (Function.update a j s) := by
  have hsub : Set.Iic (Function.update a j s) ⊆ Set.Iic (Function.update a j s') := by
    refine Set.Iic_subset_Iic.2 fun ℓ => ?_
    by_cases h : ℓ = j
    · subst h; simp [hss]
    · simp [Function.update_of_ne h]
  rw [measureReal_sdiff hsub measurableSet_Iic, hF, hF]

/-- The increment of `g(t) = P[ε_j ≤ t, ε_ℓ ≤ ε_j + μ_ℓ ∀ℓ]` over `(s, s']` lies between the
increments of `F` in its `j`-th argument at the points `s + μ` and `s' + μ`. -/
theorem cfc_increment {ι : Type*} [Finite ι] [DecidableEq ι] (ν : Measure (ι → ℝ))
    [IsFiniteMeasure ν] (F : (ι → ℝ) → ℝ) (hF : ∀ a, ν.real (Set.Iic a) = F a) (j : ι)
    (μ : ι → ℝ) (hμ : μ j = 0) {s s' : ℝ} (hss : s ≤ s') :
    F (Function.update (fun ℓ => s + μ ℓ) j s') - F (Function.update (fun ℓ => s + μ ℓ) j s) ≤
        ν.real {ε | ε j ≤ s' ∧ ∀ ℓ, ε ℓ ≤ ε j + μ ℓ} - ν.real {ε | ε j ≤ s ∧ ∀ ℓ, ε ℓ ≤ ε j + μ ℓ}
      ∧ ν.real {ε | ε j ≤ s' ∧ ∀ ℓ, ε ℓ ≤ ε j + μ ℓ} - ν.real {ε | ε j ≤ s ∧ ∀ ℓ, ε ℓ ≤ ε j + μ ℓ}
        ≤ F (Function.update (fun ℓ => s' + μ ℓ) j s') -
          F (Function.update (fun ℓ => s' + μ ℓ) j s) := by
  set E : ℝ → Set (ι → ℝ) := fun t => {ε | ε j ≤ t ∧ ∀ ℓ, ε ℓ ≤ ε j + μ ℓ} with hE
  have hEm : ∀ t, MeasurableSet (E t) := by
    intro t
    have : E t = {ε : ι → ℝ | ε j ≤ t} ∩ ⋂ ℓ, {ε : ι → ℝ | ε ℓ ≤ ε j + μ ℓ} := by
      ext ε; simp [hE]
    rw [this]
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (MeasurableSet.iInter fun ℓ => measurableSet_le (by fun_prop) (by fun_prop))
  have hsub : E s ⊆ E s' := fun ε hε => ⟨hε.1.trans hss, hε.2⟩
  have hdiff : ν.real (E s') - ν.real (E s) = ν.real (E s' \ E s) :=
    (measureReal_sdiff hsub (hEm s)).symm
  change F _ - F _ ≤ ν.real (E s') - ν.real (E s) ∧ ν.real (E s') - ν.real (E s) ≤ F _ - F _
  rw [hdiff, ← cfc_strip ν F hF j _ hss, ← cfc_strip ν F hF j _ hss]
  refine ⟨measureReal_mono fun ε hε => ?_, measureReal_mono fun ε hε => ?_⟩
  · obtain ⟨h1, h2⟩ := hε
    simp only [Set.mem_Iic, Pi.le_def, not_forall, not_le] at h1 h2
    obtain ⟨ℓ0, hℓ0⟩ := h2
    have hj : s < ε j := by
      by_cases h : ℓ0 = j
      · subst h; simpa using hℓ0
      · have := h1 ℓ0
        rw [Function.update_of_ne h] at this hℓ0
        linarith
    refine ⟨⟨by simpa using h1 j, fun ℓ => ?_⟩, fun h => ?_⟩
    · by_cases h : ℓ = j
      · subst h; simp [hμ]
      · have := h1 ℓ
        rw [Function.update_of_ne h] at this
        linarith
    · linarith [h.1]
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hε
    have hj : s < ε j := by
      by_contra hc
      exact h3 ⟨not_lt.1 hc, h2⟩
    refine ⟨fun ℓ => ?_, fun h => ?_⟩
    · by_cases h : ℓ = j
      · subst h; simpa using h1
      · rw [Function.update_of_ne h]
        linarith [h2 ℓ]
    · have := h j
      simp only [Function.update_self] at this
      linarith

/-- **Hansen, (26.27)**, p. 849: if `ε ∼ ν` has distribution function `F` with a continuous
partial derivative `F_j` in its `j`-th argument, and `μ_j = 0`, then
`P[ε_ℓ ≤ ε_j + μ_ℓ for all ℓ] = ∫ F_j(v + μ_1, …, v + μ_J) dv`. -/
theorem cfc_choice_prob {ι : Type*} [Finite ι] [DecidableEq ι] (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] (F Fj : (ι → ℝ) → ℝ) (j : ι) (hF : ∀ a, ν.real (Set.Iic a) = F a)
    (hd : ∀ a, HasDerivAt (fun t => F (Function.update a j t)) (Fj a) (a j))
    (hc : Continuous Fj) (μ : ι → ℝ) (hμ : μ j = 0) :
    ν.real {ε | ∀ ℓ, ε ℓ ≤ ε j + μ ℓ} = ∫ v, Fj (fun ℓ => v + μ ℓ) := by
  set p : ℝ → ι → ℝ := fun c ℓ => c + μ ℓ with hp
  set E : ℝ → Set (ι → ℝ) := fun t => {ε | ε j ≤ t ∧ ∀ ℓ, ε ℓ ≤ ε j + μ ℓ} with hE
  set g : ℝ → ℝ := fun t => ν.real (E t) with hg
  set Φ : ℝ × ℝ → ℝ := fun q => Fj (Function.update (p q.1) j q.2) with hΦ
  have hΦc : Continuous Φ := hc.comp (Continuous.update (by fun_prop) j (by fun_prop))
  have hpt : ∀ t, Function.update (p t) j t = p t := fun t =>
    Function.update_eq_self_iff.2 (by simp [hp, hμ])
  -- the derivative of `F` along the `j`-th coordinate at every point
  have hdF : ∀ (a : ι → ℝ) (s : ℝ),
      HasDerivAt (fun r => F (Function.update a j r)) (Fj (Function.update a j s)) s := by
    intro a s
    have h := hd (Function.update a j s)
    simp only [Function.update_idem, Function.update_self] at h
    exact h
  -- mean value theorem along the `j`-th coordinate
  have hmvt : ∀ (a : ι → ℝ) {s s' : ℝ}, s < s' → ∃ ξ ∈ Set.Ioo s s',
      F (Function.update a j s') - F (Function.update a j s) =
        Fj (Function.update a j ξ) * (s' - s) := by
    intro a s s' hss
    obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope (fun r => F (Function.update a j r))
      (fun r => Fj (Function.update a j r)) hss
      (fun r _ => (hdF a r).continuousAt.continuousWithinAt) (fun r _ => hdF a r)
    refine ⟨ξ, hξ, ?_⟩
    rw [h, div_mul_cancel₀ _ (sub_pos.2 hss).ne']
  -- bounds on the increments of `g`
  have hinc : ∀ {s s' : ℝ}, s < s' → ∃ ξ₁ ∈ Set.Ioo s s', ∃ ξ₂ ∈ Set.Ioo s s',
      Φ (s, ξ₁) * (s' - s) ≤ g s' - g s ∧ g s' - g s ≤ Φ (s', ξ₂) * (s' - s) := by
    intro s s' hss
    obtain ⟨h1, h2⟩ := cfc_increment ν F hF j μ hμ hss.le
    obtain ⟨ξ₁, hξ₁, e₁⟩ := hmvt (p s) hss
    obtain ⟨ξ₂, hξ₂, e₂⟩ := hmvt (p s') hss
    exact ⟨ξ₁, hξ₁, ξ₂, hξ₂, e₁ ▸ h1, e₂ ▸ h2⟩
  -- the derivative of `g`
  have hderiv : ∀ t, HasDerivAt g (Fj (p t)) t := by
    intro t
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro e he
    obtain ⟨δ, hδ, hδΦ⟩ := Metric.continuousAt_iff.1 (hΦc.continuousAt (x := (t, t))) e he
    refine ⟨δ, hδ, fun {s} hs hst => ?_⟩
    have hΦt : Φ (t, t) = Fj (p t) := by simp only [hΦ, hpt]
    have hclose : ∀ c ξ : ℝ, |c - t| < δ → |ξ - t| < δ → |Φ (c, ξ) - Fj (p t)| < e := by
      intro c ξ hc hξ
      have := @hδΦ (c, ξ) (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hc hξ)
      rwa [Real.dist_eq, hΦt] at this
    rw [Real.dist_eq] at hst ⊢
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.1 hs) with hlt | hgt
    · -- `s < t`
      obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hl, hu⟩ := hinc hlt
      have hts : 0 < t - s := sub_pos.2 hlt
      have hq : (g s - g t) / (s - t) = (g t - g s) / (t - s) := by
        rw [← neg_sub (g t), ← neg_sub t, neg_div_neg_eq]
      rw [hq]
      have h1 := hclose s ξ₁ hst (by rw [abs_lt] at hst ⊢; constructor <;> linarith [hξ₁.1, hξ₁.2])
      have h2 := hclose t ξ₂ (by simpa using hδ) (by
        rw [abs_lt] at hst ⊢; constructor <;> linarith [hξ₂.1, hξ₂.2])
      rw [abs_lt] at h1 h2 ⊢
      constructor
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hts]; nlinarith [h1.1]
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hts]; nlinarith [h2.2]
    · -- `t < s`
      obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hl, hu⟩ := hinc hgt
      have hts : 0 < s - t := sub_pos.2 hgt
      have h1 := hclose t ξ₁ (by simpa using hδ) (by
        rw [abs_lt] at hst ⊢; constructor <;> linarith [hξ₁.1, hξ₁.2])
      have h2 := hclose s ξ₂ hst (by rw [abs_lt] at hst ⊢; constructor <;> linarith [hξ₂.1, hξ₂.2])
      rw [abs_lt] at h1 h2 ⊢
      constructor
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hts]; nlinarith [h1.1]
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hts]; nlinarith [h2.2]
  -- monotonicity and nonnegativity of the derivative
  have hEm : ∀ t, MeasurableSet (E t) := by
    intro t
    have : E t = {ε : ι → ℝ | ε j ≤ t} ∩ ⋂ ℓ, {ε : ι → ℝ | ε ℓ ≤ ε j + μ ℓ} := by
      ext ε; simp [hE]
    rw [this]
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (MeasurableSet.iInter fun ℓ => measurableSet_le (by fun_prop) (by fun_prop))
  have hmono : Monotone g := fun s s' hss => measureReal_mono fun ε hε => ⟨hε.1.trans hss, hε.2⟩
  have hnn : ∀ t, 0 ≤ Fj (p t) := fun t => (hderiv t).deriv ▸ hmono.deriv_nonneg
  -- limits at `±∞`, through the marginal law of `ε_j`
  set νj : Measure ℝ := ν.map (fun ε => ε j) with hνj
  have hνjP : IsProbabilityMeasure νj := inferInstance
  have hcdf : ∀ t, ProbabilityTheory.cdf νj t = ν.real {ε | ε j ≤ t} := by
    intro t
    rw [ProbabilityTheory.cdf_eq_real, hνj, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    rfl
  set A : Set (ι → ℝ) := {ε | ∀ ℓ, ε ℓ ≤ ε j + μ ℓ} with hA
  have hbot : Tendsto g atBot (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ProbabilityTheory.tendsto_cdf_atBot (μ := νj)) (fun t => measureReal_nonneg) fun t => ?_
    rw [hcdf]
    exact measureReal_mono fun ε hε => hε.1
  have htop : Tendsto g atTop (𝓝 (ν.real A)) := by
    have hlow : Tendsto (fun t => ν.real A - (1 - ProbabilityTheory.cdf νj t)) atTop
        (𝓝 (ν.real A)) := by
      have := (ProbabilityTheory.tendsto_cdf_atTop (μ := νj)).const_sub 1
      simpa using this.const_sub (ν.real A)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun t => ?_)
      fun t => measureReal_mono fun ε hε => hε.2
    have hsplit : A ⊆ E t ∪ {ε | t < ε j} := by
      intro ε hε
      by_cases h : ε j ≤ t
      · exact Or.inl ⟨h, hε⟩
      · exact Or.inr (not_le.1 h)
    have h1 : ν.real A ≤ ν.real (E t) + ν.real {ε : ι → ℝ | t < ε j} :=
      (measureReal_mono hsplit).trans (measureReal_union_le _ _)
    have h2 : ν.real {ε : ι → ℝ | t < ε j} = 1 - ProbabilityTheory.cdf νj t := by
      rw [hcdf, ← probReal_compl_eq_one_sub (measurableSet_le (by fun_prop) (by fun_prop))]
      congr 1
      ext ε; simp
    change ν.real A - (1 - ProbabilityTheory.cdf νj t) ≤ ν.real (E t)
    linarith
  -- integrability of the derivative
  have hint : Integrable fun t => Fj (p t) := by
    have hIoi : IntegrableOn (fun t => Fj (p t)) (Set.Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hderiv x) (fun x _ => hnn x) htop
    have hcont : Continuous fun t => Fj (p t) := hc.comp (by fun_prop)
    have hIic : IntegrableOn (fun t => Fj (p t)) (Set.Iic 0) := by
      refine integrableOn_Iic_of_intervalIntegral_norm_bounded (g 0) 0
        (a := fun n : ℕ => -(n : ℝ)) (l := atTop)
        (fun n => hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) ?_
      refine Eventually.of_forall fun n => ?_
      have heq : ∫ x in -(n : ℝ)..0, ‖Fj (p x)‖ = ∫ x in -(n : ℝ)..0, Fj (p x) :=
        intervalIntegral.integral_congr fun x _ => by
          simp only [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (hcont.intervalIntegrable _ _)]
      linarith [show 0 ≤ g (-(n : ℝ)) from measureReal_nonneg]
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop, sub_zero]

/-- **Theorem 26.1** (Hansen, p. 831; proof pp. 849–850) for a random vector: if the errors
`ε ∼ ν` have the GEV distribution function (26.3) with `τ > 0`, the response probabilities of
`U_j* = X'β_j + ε_j` are `P[Y = j] = exp(X'β_j/τ)/Σ_ℓ exp(X'β_ℓ/τ)`. -/
theorem theorem_26_1_law {ι : Type*} [Fintype ι] {k : ℕ}
    (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] {τ : ℝ} (hτ : 0 < τ)
    (hν : ∀ a, ν (Set.Iic a) = ENNReal.ofReal (gevCDF τ a)) (β : ι → Fin k → ℝ)
    (X : Fin k → ℝ) (j : ι) :
    ν.real (choiceSet (fun ℓ => X ⬝ᵥ β ℓ) j) = logitProb (fun ℓ => X ⬝ᵥ β ℓ / τ) j := by
  classical
  have hne : Nonempty ι := ⟨j⟩
  have hF : ∀ a, ν.real (Set.Iic a) = gevCDF τ a := fun a => by
    rw [measureReal_def, hν, ENNReal.toReal_ofReal (gevCDF_pos τ a).le]
  have hset : choiceSet (fun ℓ => X ⬝ᵥ β ℓ) j =
      {ε | ∀ ℓ, ε ℓ ≤ ε j + (X ⬝ᵥ β j - X ⬝ᵥ β ℓ)} := by
    ext ε
    simp only [choiceSet, Set.mem_ofPred_eq]
    exact forall_congr' fun ℓ => by constructor <;> intro h <;> linarith
  rw [hset, cfc_choice_prob ν (gevCDF τ) (fun a => gevPartial τ a j) j hF
    (fun a => gev_hasDerivAt hτ a j) (gev_partial_continuous τ j) _ (sub_self _)]
  exact theorem_26_1 hτ β X j

/-- Hansen, p. 831: the hypotheses of `theorem_26_1_law` hold for `τ = 1` with the product of
independent Type I extreme value laws, where its conclusion agrees with `theorem_26_1_iid`. -/
theorem theorem_26_1_law_instance {n k : ℕ} (β : Fin (n + 1) → Fin k → ℝ) (X : Fin k → ℝ)
    (j : Fin (n + 1)) :
    IsProbabilityMeasure (Measure.pi fun _ : Fin (n + 1) => ev_gumbel) ∧
      (∀ a, (Measure.pi fun _ : Fin (n + 1) => ev_gumbel) (Set.Iic a) =
        ENNReal.ofReal (gevCDF 1 a)) ∧
      (Measure.pi fun _ : Fin (n + 1) => ev_gumbel).real (choiceSet (fun ℓ => X ⬝ᵥ β ℓ) j) =
        logitProb (fun ℓ => X ⬝ᵥ β ℓ / 1) j := by
  have hP : IsProbabilityMeasure ev_gumbel := gp_isProbabilityMeasure
  refine ⟨inferInstance, gev_tau_one_law, ?_⟩
  exact theorem_26_1_law _ one_pos gev_tau_one_law β X j

end Hansen.MultipleChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Nested logit and Theorem 26.2 (Hansen, §26.6 and §26.13, pp. 837–840, 850)

Alternatives `a ∈ α` are partitioned into groups by `grp : α → ι` (alternative `jk` of the text
is an `a` with `grp a = j`). The nested GEV distribution function (26.13) is
`F(ε) = exp(−Σ_j I_j(ε)^{τ_j})` with `I_j(ε) = Σ_{grp a = j} exp(−ε_a/τ_j)` (`nestedCDF`).

* `eq_26_13_prod`: (26.13) is the product over groups of GEV distribution functions (26.3)
  with dissimilarity parameters `τ_j`; `nested_tau_one`: with every `τ_j = 1` it is the product of
  Type I extreme value distribution functions (conditional logit), and the product Gumbel law has
  it (`nested_tau_one_law`).
* `nested_hasDerivAt`: the partial derivative `F_{jk}` printed on p. 850 (`nestedPartial`).
* **Theorem 26.2** (`theorem_26_2`): the integral (26.27) equals `P_{k|j} P_j` with
  `P_{k|j} = exp(μ_{jk}/τ_j)/Σ_m exp(μ_{jm}/τ_j)` and
  `P_j = (Σ_m exp(μ_{jm}/τ_j))^{τ_j}/Σ_ℓ (Σ_m exp(μ_{ℓm}/τ_ℓ))^{τ_ℓ}`; `theorem_26_2_law` for any
  law with distribution function (26.13), with the instance `theorem_26_2_law_instance`.
* `nested_cond_sum`, `nested_group_sum`, `nested_prob_sum` (the probabilities sum to one),
  `nested_logLik_term` (the log-likelihood term `log P_{k|j} + log P_j`), and
  `nested_tau_one_logit` (all `τ_j = 1` gives conditional logit).
* The red bus/blue bus example under nesting: `nested_red_blue` (`P_car = 1/(1 + 2^τ)`) and
  `nested_red_blue_limit` (`→ 1/2` as `τ → 0`).
-/

namespace Hansen.MultipleChoice

open MeasureTheory Filter Topology Finset AKMM.SovereignDefault

/-- Hansen, (26.13), p. 837: the group sum `I_j(ε) = Σ_{grp a = j} exp(−ε_a/τ_j)`. -/
noncomputable def nestI {α ι : Type*} [Fintype α] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (ε : α → ℝ) (g : ι) : ℝ :=
  ∑ b ∈ univ.filter (fun b => grp b = g), Real.exp (-ε b / τ g)

/-- **Hansen, (26.13)**, p. 837: McFadden's nested logit GEV distribution function
`F(ε) = exp(−Σ_j [Σ_k exp(−ε_{jk}/τ_j)]^{τ_j})`. -/
noncomputable def nestedCDF {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) (τ : ι → ℝ) (ε : α → ℝ) : ℝ :=
  Real.exp (-∑ g, nestI grp τ ε g ^ τ g)

/-- Hansen, p. 850: the partial derivative
`F_{jk}(ε) = F(ε) [Σ_m exp(−ε_{jm}/τ_j)]^{τ_j − 1} exp(−ε_{jk}/τ_j)`. -/
noncomputable def nestedPartial {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) (τ : ι → ℝ) (ε : α → ℝ) (a : α) : ℝ :=
  nestedCDF grp τ ε * nestI grp τ ε (grp a) ^ (τ (grp a) - 1) * Real.exp (-ε a / τ (grp a))

/-- The group sum of the group containing `a` is positive. -/
theorem nestI_pos {α ι : Type*} [Fintype α] [DecidableEq ι] (grp : α → ι) (τ : ι → ℝ)
    (ε : α → ℝ) (a : α) : 0 < nestI grp τ ε (grp a) :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨a, by simp⟩

/-- The group sums are nonnegative. -/
theorem nestI_nonneg {α ι : Type*} [Fintype α] [DecidableEq ι] (grp : α → ι) (τ : ι → ℝ)
    (ε : α → ℝ) (g : ι) : 0 ≤ nestI grp τ ε g :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- **Hansen, p. 837**: (26.13) is the product of `J` GEV distribution functions (26.3), one per
group with dissimilarity parameter `τ_j`; the errors are independent across groups. -/
theorem eq_26_13_prod {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (ε : α → ℝ) :
    nestedCDF grp τ ε = ∏ g, gevCDF (τ g) (fun b : {b // grp b = g} => ε b) := by
  unfold nestedCDF gevCDF
  rw [← sum_neg_distrib, Real.exp_sum]
  refine prod_congr rfl fun g _ => ?_
  unfold nestI
  rw [sum_subtype (univ.filter fun b => grp b = g) (p := fun b => grp b = g) (by simp)]

/-- Hansen, p. 837: when `τ_j = 1` for all `j` the errors are independent Type I extreme value:
(26.13) is the product of the marginal distribution functions. -/
theorem nested_tau_one {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (ε : α → ℝ) : nestedCDF grp (fun _ => 1) ε = ∏ a, ev_gumbelCDF (ε a) := by
  unfold nestedCDF nestI ev_gumbelCDF
  simp only [Real.rpow_one, div_one]
  rw [sum_fiberwise (univ : Finset α) grp, ← sum_neg_distrib, Real.exp_sum]

/-- Hansen, p. 837: the law of i.i.d. Type I extreme value errors has the distribution function
(26.13) with all `τ_j = 1`. -/
theorem nested_tau_one_law {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) (a : α → ℝ) :
    (Measure.pi fun _ : α => ev_gumbel) (Set.Iic a) =
      ENNReal.ofReal (nestedCDF grp (fun _ => 1) a) := by
  rw [nested_tau_one, ← gev_tau_one, gev_tau_one_law]

/-- Updating `ε_a` does not move the group sums of the other groups. -/
theorem nestI_update_ne {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (grp : α → ι) (τ : ι → ℝ) (ε : α → ℝ) {a : α} {g : ι} (hg : grp a ≠ g) (t : ℝ) :
    nestI grp τ (Function.update ε a t) g = nestI grp τ ε g := by
  unfold nestI
  refine sum_congr rfl fun b hb => ?_
  have hb' : b ≠ a := fun h => hg (h ▸ (mem_filter.1 hb).2)
  rw [Function.update_of_ne hb']

/-- The group sum of the group of `a` along `ε_a = t`. -/
theorem nestI_update_self {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (grp : α → ι) (τ : ι → ℝ) (ε : α → ℝ) (a : α) (t : ℝ) :
    nestI grp τ (Function.update ε a t) (grp a) = Real.exp (-t / τ (grp a)) +
      ∑ b ∈ (univ.filter fun b => grp b = grp a).erase a, Real.exp (-ε b / τ (grp a)) := by
  unfold nestI
  rw [← add_sum_erase _ _ (by simp : a ∈ univ.filter fun b => grp b = grp a),
    Function.update_self]
  congr 1
  exact sum_congr rfl fun b hb => by rw [Function.update_of_ne (ne_of_mem_erase hb)]

/-- **Hansen, p. 850**: `F_{jk} = ∂F/∂ε_{jk}`: (26.13) has partial derivative
`nestedPartial` in its argument `a` (all `τ_j > 0`). -/
theorem nested_hasDerivAt {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] (grp : α → ι) {τ : ι → ℝ} (hτ : ∀ g, 0 < τ g) (ε : α → ℝ) (a : α) :
    HasDerivAt (fun t => nestedCDF grp τ (Function.update ε a t)) (nestedPartial grp τ ε a)
      (ε a) := by
  set j := grp a
  set C := ∑ b ∈ (univ.filter fun b => grp b = j).erase a, Real.exp (-ε b / τ j)
  set D := ∑ g ∈ univ.erase j, nestI grp τ ε g ^ τ g
  have hsplit : ∀ t, ∑ g, nestI grp τ (Function.update ε a t) g ^ τ g =
      (Real.exp (-t / τ j) + C) ^ τ j + D := by
    intro t
    rw [← add_sum_erase _ _ (mem_univ j), nestI_update_self]
    congr 1
    exact sum_congr rfl fun g hg => by rw [nestI_update_ne grp τ ε (ne_of_mem_erase hg).symm]
  have hfun : (fun t => nestedCDF grp τ (Function.update ε a t)) =
      fun t => Real.exp (-((Real.exp (-t / τ j) + C) ^ τ j + D)) := by
    funext t; unfold nestedCDF; rw [hsplit]
  have hIε : Real.exp (-ε a / τ j) + C = nestI grp τ ε j := by
    rw [← nestI_update_self, Function.update_eq_self]
  have hpos : 0 < Real.exp (-ε a / τ j) + C := hIε ▸ nestI_pos grp τ ε a
  have h1 : HasDerivAt (fun t => Real.exp (-t / τ j) + C)
      (Real.exp (-ε a / τ j) * (-1 / τ j)) (ε a) := by
    have : HasDerivAt (fun t : ℝ => -t / τ j) (-1 / τ j) (ε a) := by
      simpa using ((hasDerivAt_id (ε a)).neg).div_const (τ j)
    exact this.exp.add_const C
  have h2 := (((h1.rpow_const (p := τ j) (Or.inl hpos.ne')).add_const D).neg).exp
  rw [hfun]
  refine h2.congr_deriv ?_
  have hF : nestedCDF grp τ ε = Real.exp (-((Real.exp (-ε a / τ j) + C) ^ τ j + D)) := by
    have := congrFun hfun (ε a)
    simp only [Function.update_eq_self] at this
    exact this
  change _ = nestedCDF grp τ ε * nestI grp τ ε j ^ (τ j - 1) * Real.exp (-ε a / τ j)
  rw [hF, ← hIε]
  simp only [Pi.neg_apply]
  have := (hτ j).ne'
  field_simp

/-- The nested distribution function is continuous when all `τ_j > 0`. -/
theorem nestedCDF_continuous {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) {τ : ι → ℝ} (hτ : ∀ g, 0 < τ g) :
    Continuous fun ε : α → ℝ => nestedCDF grp τ ε := by
  unfold nestedCDF
  refine Real.continuous_exp.comp (continuous_finsetSum _ fun g _ => ?_).neg
  refine Continuous.rpow_const ?_ fun _ => Or.inr (hτ g).le
  unfold nestI
  fun_prop

/-- The partial derivative `F_{jk}` is continuous when all `τ_j > 0`. -/
theorem nested_partial_continuous {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) {τ : ι → ℝ} (hτ : ∀ g, 0 < τ g) (a : α) :
    Continuous fun ε : α → ℝ => nestedPartial grp τ ε a := by
  unfold nestedPartial
  refine ((nestedCDF_continuous grp hτ).mul ?_).mul (by fun_prop)
  refine Continuous.rpow_const ?_ fun ε => Or.inl (nestI_pos grp τ ε a).ne'
  unfold nestI
  fun_prop

/-- Hansen, Theorem 26.2, p. 839: the group sum `I_j = Σ_m exp(μ_{jm}/τ_j)`. -/
noncomputable def nestIt {α ι : Type*} [Fintype α] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ : α → ℝ) (g : ι) : ℝ :=
  ∑ b ∈ univ.filter (fun b => grp b = g), Real.exp (μ b / τ g)

/-- **Theorem 26.2** (Hansen, p. 839): the within-group probability
`P_{k|j} = exp(μ_{jk}/τ_j)/Σ_m exp(μ_{jm}/τ_j)`. -/
noncomputable def nestCond {α ι : Type*} [Fintype α] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ : α → ℝ) (a : α) : ℝ :=
  Real.exp (μ a / τ (grp a)) / nestIt grp τ μ (grp a)

/-- **Theorem 26.2** (Hansen, p. 839): the group probability
`P_j = I_j^{τ_j}/Σ_ℓ I_ℓ^{τ_ℓ}`. -/
noncomputable def nestGroup {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) (τ : ι → ℝ) (μ : α → ℝ) (g : ι) : ℝ :=
  nestIt grp τ μ g ^ τ g / ∑ ℓ, nestIt grp τ μ ℓ ^ τ ℓ

/-- The tilde group sum of a nonempty group is positive. -/
theorem nestIt_pos {α ι : Type*} [Fintype α] [DecidableEq ι] (grp : α → ι) (τ : ι → ℝ)
    (μ : α → ℝ) (a : α) : 0 < nestIt grp τ μ (grp a) :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨a, by simp⟩

/-- The denominator `Σ_ℓ I_ℓ^{τ_ℓ}` is positive. -/
theorem nest_den_pos {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ : α → ℝ) (a : α) : 0 < ∑ ℓ, nestIt grp τ μ ℓ ^ τ ℓ := by
  rw [← add_sum_erase _ _ (mem_univ (grp a))]
  exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (nestIt_pos grp τ μ a) _)
    (sum_nonneg fun g _ => Real.rpow_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) _)

/-- **Theorem 26.2** (Hansen, p. 839; proof p. 850): with `U_{jk}* = μ_{jk} + ε_{jk}` and errors
with distribution function (26.13) (all `τ_j > 0`), the integral (26.27) giving `P[Y = jk]`
equals `P_{k|j} P_j`. -/
theorem theorem_26_2 {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    {τ : ι → ℝ} (hτ : ∀ g, 0 < τ g) (μ : α → ℝ) (a : α) :
    ∫ v, nestedPartial grp τ (fun b => v + (μ a - μ b)) a =
      nestCond grp τ μ a * nestGroup grp τ μ (grp a) := by
  set j := grp a
  set I := ∑ ℓ, nestIt grp τ μ ℓ ^ τ ℓ with hIdef
  have hI : 0 < I := nest_den_pos grp τ μ a
  have hIj : 0 < nestIt grp τ μ j := nestIt_pos grp τ μ a
  have hgs : ∀ v g, nestI grp τ (fun b => v + (μ a - μ b)) g =
      Real.exp (-(v + μ a) / τ g) * nestIt grp τ μ g := by
    intro v g
    unfold nestI nestIt
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  have hgp : ∀ v g, nestI grp τ (fun b => v + (μ a - μ b)) g ^ τ g =
      Real.exp (-(v + μ a)) * nestIt grp τ μ g ^ τ g := by
    intro v g
    have hn : (0 : ℝ) ≤ nestIt grp τ μ g := by
      unfold nestIt; exact sum_nonneg fun _ _ => (Real.exp_pos _).le
    rw [hgs, Real.mul_rpow (Real.exp_pos _).le hn, ← Real.exp_mul]
    congr 2
    field_simp [(hτ g).ne']
  set c := Real.exp (-μ a) * I with hc
  have hcpos : 0 < c := mul_pos (Real.exp_pos _) hI
  have hpt : ∀ v, nestedPartial grp τ (fun b => v + (μ a - μ b)) a =
      nestIt grp τ μ j ^ (τ j - 1) * Real.exp (-μ a * (τ j - 1) / τ j) *
        (Real.exp (-v) * Real.exp (-(c * Real.exp (-v)))) := by
    intro v
    unfold nestedPartial nestedCDF
    simp only [hgp]
    rw [hgs, Real.mul_rpow (Real.exp_pos _).le hIj.le, ← Real.exp_mul, ← mul_sum,
      sub_self, add_zero]
    have e1 : Real.exp (-(v + μ a) / τ j * (τ j - 1)) * Real.exp (-v / τ j) =
        Real.exp (-μ a * (τ j - 1) / τ j) * Real.exp (-v) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [(hτ j).ne']; ring
    have e2 : Real.exp (-(v + μ a)) * I = c * Real.exp (-v) := by
      rw [hc, neg_add, Real.exp_add]; ring
    rw [e2]
    calc Real.exp (-(c * Real.exp (-v))) * (Real.exp (-(v + μ a) / τ j * (τ j - 1)) *
          nestIt grp τ μ j ^ (τ j - 1)) * Real.exp (-v / τ j)
        = nestIt grp τ μ j ^ (τ j - 1) * (Real.exp (-(v + μ a) / τ j * (τ j - 1)) *
          Real.exp (-v / τ j)) * Real.exp (-(c * Real.exp (-v))) := by ring
      _ = _ := by rw [e1]; ring
  simp only [hpt]
  rw [integral_const_mul, ev_integral hcpos]
  unfold nestCond nestGroup
  rw [← hIdef, hc, Real.rpow_sub_one hIj.ne']
  have e3 : Real.exp (-μ a * (τ j - 1) / τ j) = Real.exp (μ a / τ j) * Real.exp (-μ a) := by
    rw [← Real.exp_add]; congr 1; field_simp [(hτ j).ne']; ring
  rw [e3]
  field_simp
  exact (mul_div_cancel_left₀ _ hIj.ne').symm

/-- **Theorem 26.2** (Hansen, p. 839) for a random vector: if the errors have the nested GEV
distribution function (26.13) (all `τ_j > 0`), then `P[Y = jk] = P_{k|j} P_j`. -/
theorem theorem_26_2_law {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    {τ : ι → ℝ} (hτ : ∀ g, 0 < τ g) (ν : Measure (α → ℝ)) [IsProbabilityMeasure ν]
    (hν : ∀ e, ν (Set.Iic e) = ENNReal.ofReal (nestedCDF grp τ e)) (μ : α → ℝ) (a : α) :
    ν.real (choiceSet μ a) = nestCond grp τ μ a * nestGroup grp τ μ (grp a) := by
  classical
  have hF : ∀ e, ν.real (Set.Iic e) = nestedCDF grp τ e := fun e => by
    rw [measureReal_def, hν, ENNReal.toReal_ofReal (by unfold nestedCDF; exact (Real.exp_pos _).le)]
  have hset : choiceSet μ a = {ε | ∀ b, ε b ≤ ε a + (μ a - μ b)} := by
    ext ε
    simp only [choiceSet, Set.mem_ofPred_eq]
    exact forall_congr' fun b => by constructor <;> intro h <;> linarith
  rw [hset, cfc_choice_prob ν (nestedCDF grp τ) (fun e => nestedPartial grp τ e a) a hF
    (fun e => nested_hasDerivAt grp hτ e a) (nested_partial_continuous grp hτ a) _ (sub_self _)]
  exact theorem_26_2 grp hτ μ a

/-- Hansen, p. 837: the hypotheses of `theorem_26_2_law` hold with all `τ_j = 1` for the product
of independent Type I extreme value laws. -/
theorem theorem_26_2_law_instance {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) :
    IsProbabilityMeasure (Measure.pi fun _ : α => ev_gumbel) ∧
      ∀ e, (Measure.pi fun _ : α => ev_gumbel) (Set.Iic e) =
        ENNReal.ofReal (nestedCDF grp (fun _ => 1) e) := by
  have hP : IsProbabilityMeasure ev_gumbel := gp_isProbabilityMeasure
  exact ⟨inferInstance, nested_tau_one_law grp⟩

/-- Hansen, p. 839: the within-group probabilities `P_{k|j}` sum to one over the group. -/
theorem nested_cond_sum {α ι : Type*} [Fintype α] [DecidableEq ι] (grp : α → ι) (τ : ι → ℝ)
    (μ : α → ℝ) (a : α) :
    ∑ b ∈ univ.filter (fun b => grp b = grp a), nestCond grp τ μ b = 1 := by
  unfold nestCond
  have h : ∀ b ∈ univ.filter (fun b => grp b = grp a),
      Real.exp (μ b / τ (grp b)) / nestIt grp τ μ (grp b) =
        Real.exp (μ b / τ (grp a)) / nestIt grp τ μ (grp a) := by
    intro b hb; rw [(mem_filter.1 hb).2]
  rw [sum_congr rfl h, ← sum_div]
  exact div_self (nestIt_pos grp τ μ a).ne'

/-- Hansen, p. 839: the group probabilities `P_j` sum to one. -/
theorem nested_group_sum {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ : α → ℝ) [Nonempty α] : ∑ g, nestGroup grp τ μ g = 1 := by
  obtain ⟨a⟩ := ‹Nonempty α›
  unfold nestGroup
  rw [← sum_div]
  exact div_self (nest_den_pos grp τ μ a).ne'

/-- Hansen, Theorem 26.2, p. 839: the nested logit response probabilities `P_{k|j}P_j` sum to
one over all alternatives. -/
theorem nested_prob_sum {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    {τ : ι → ℝ} (hτ : ∀ g, 0 < τ g) (μ : α → ℝ) [Nonempty α] :
    ∑ a, nestCond grp τ μ a * nestGroup grp τ μ (grp a) = 1 := by
  rw [← sum_fiberwise univ grp]
  rw [← nested_group_sum grp τ μ]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : ∃ a, grp a = g
  · obtain ⟨a, rfl⟩ := hg
    have h : ∀ b ∈ univ.filter (fun b => grp b = grp a),
        nestCond grp τ μ b * nestGroup grp τ μ (grp b) =
          nestCond grp τ μ b * nestGroup grp τ μ (grp a) := by
      intro b hb; rw [(mem_filter.1 hb).2]
    rw [sum_congr rfl h, ← sum_mul, nested_cond_sum, one_mul]
  · push Not at hg
    have he : univ.filter (fun b => grp b = g) = ∅ := by
      ext b; simp [hg b]
    have hz : nestIt grp τ μ g = 0 := by unfold nestIt; rw [he, sum_empty]
    rw [he, sum_empty]
    unfold nestGroup
    rw [hz, Real.zero_rpow (hτ g).ne', zero_div]

/-- Hansen, p. 839: the nested logit log-likelihood term
`log P_{jk} = log P_{k|j} + log P_j`. -/
theorem nested_logLik_term {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ : α → ℝ) (a : α) :
    Real.log (nestCond grp τ μ a * nestGroup grp τ μ (grp a)) =
      Real.log (nestCond grp τ μ a) + Real.log (nestGroup grp τ μ (grp a)) := by
  refine Real.log_mul (div_pos (Real.exp_pos _) (nestIt_pos grp τ μ a)).ne' ?_
  exact (div_pos (Real.rpow_pos_of_pos (nestIt_pos grp τ μ a) _) (nest_den_pos grp τ μ a)).ne'

/-- Hansen, p. 837: when `τ_j = 1` for all groups the nested logit is the conditional logit
`exp(μ_{jk})/Σ_{ℓm} exp(μ_{ℓm})`. -/
theorem nested_tau_one_logit {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (grp : α → ι) (μ : α → ℝ) (a : α) :
    nestCond grp (fun _ => 1) μ a * nestGroup grp (fun _ => 1) μ (grp a) = logitProb μ a := by
  unfold nestCond nestGroup logitProb nestIt
  simp only [div_one, Real.rpow_one]
  rw [sum_fiberwise univ grp]
  have := (nestIt_pos grp (fun _ => 1) μ a).ne'
  unfold nestIt at this
  simp only [div_one] at this
  field_simp

/-- Hansen, §26.5–26.6, pp. 837–839: red bus/blue bus under nesting. With equal utilities, the
car alone in its group and the two buses in a group with dissimilarity `τ`, the car
probability is `1/(1 + 2^τ)`. -/
theorem nested_red_blue (τ : ℝ) :
    nestGroup (fun a : Fin 3 => if a = 0 then (0 : Fin 2) else 1)
      (fun g => if g = 0 then 1 else τ) (fun _ => 0) 0 = 1 / (1 + 2 ^ τ) := by
  unfold nestGroup nestIt
  simp only [Fin.sum_univ_two, zero_div, Real.exp_zero]
  have h0 : (univ.filter fun b : Fin 3 => (if b = 0 then (0 : Fin 2) else 1) = 0) = {0} := by
    decide
  have h1 : (univ.filter fun b : Fin 3 => (if b = 0 then (0 : Fin 2) else 1) = 1) = {1, 2} := by
    decide
  rw [h0, h1]
  norm_num

/-- Hansen, p. 837: with the nesting, the car probability tends to `1/2` as the buses become
perfect substitutes (`τ → 0`), resolving the red bus/blue bus puzzle. -/
theorem nested_red_blue_limit :
    Tendsto (fun τ : ℝ => 1 / (1 + (2 : ℝ) ^ τ)) (𝓝 0) (𝓝 (1 / 2)) := by
  have h : Continuous fun τ : ℝ => 1 / (1 + (2 : ℝ) ^ τ) := by
    refine Continuous.div continuous_const (continuous_const.add ?_) fun τ => ?_
    · exact (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0))
    · positivity
  have := h.tendsto 0
  simpa [one_add_one_eq_two] using this

end Hansen.MultipleChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Conditional logit and independence of irrelevant alternatives (Hansen, §§26.4–26.5, pp. 833–837)

The conditional logit model (26.7) `U_j* = W'β_j + X_j'γ + ε_j` with i.i.d. Type I extreme value
errors, its response probabilities (26.8), marginal effects (26.9)–(26.10) and the IIA property
(26.11).

* `condLogitP`, `eq_26_8` (Exercise 26.4, from AKMM's `ev_logit_of_gumbel`) and `eq_26_8_gev`
  (footnote 5: with GEV errors the model is unaltered up to the unidentified scale `τ`).
* `cl_hasDerivAt`: the derivative of `P_j` in the direction `h` of `x_ℓ` is
  `h'γ P_j(1{j = ℓ} − P_ℓ)`; `eq_26_9` and `eq_26_10`; the symmetry `δ_{jℓ} = δ_{ℓj}`
  (`cl_symm`).
* The signs of average marginal effects: `AME_jj = E[P_j(1 − P_j)]γ` with a positive factor and
  `AME_jℓ = −E[P_jP_ℓ]γ` with a negative one (`cl_ame_own`, `cl_ame_cross`).
* Exercise 26.6 (`cl_depends_on_differences`), the interaction model `γ = γ₁ + γ₂W`
  (`cl_interaction`).
* (26.11) (`eq_26_11`, Exercise 26.8), Exercise 26.9 (`cl_odds_exp`), the odds do not depend on
  other alternatives' inputs (`iia_other_inputs`) nor on the presence of further alternatives
  (`iia_add_alternative`), and the red bus/blue bus arithmetic (`red_blue_two`,
  `red_blue_three`).
-/

namespace Hansen.MultipleChoice

open MeasureTheory Finset AKMM.SovereignDefault
open scoped Matrix

/-- Hansen, (26.8), p. 834: the conditional logit response probability
`P_j(w, x) = exp(w'β_j + x_j'γ)/Σ_ℓ exp(w'β_ℓ + x_ℓ'γ)`. -/
noncomputable def condLogitP {ι : Type*} [Fintype ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j : ι) : ℝ :=
  logitProb (fun ℓ => w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ) j

/-- **Hansen, (26.8)**, p. 834 (Exercise 26.4): with i.i.d. Type I extreme value errors the
conditional logit model (26.7) has response probabilities (26.8). -/
theorem eq_26_8 {n p q : ℕ} (β : Fin (n + 1) → Fin p → ℝ) (γ : Fin q → ℝ) (w : Fin p → ℝ)
    (x : Fin (n + 1) → Fin q → ℝ) (j : Fin (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) => ev_gumbel)
        (choiceSet (fun ℓ => w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ) j) =
      ENNReal.ofReal (condLogitP β γ w x j) :=
  ev_logit_of_gumbel _ j

/-- Hansen, p. 834, footnote 5: with GEV errors (26.3) the conditional logit probabilities are
(26.8) with the coefficients divided by the unidentified `τ`. -/
theorem eq_26_8_gev {ι : Type*} [Fintype ι] {p q : ℕ} (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] {τ : ℝ} (hτ : 0 < τ)
    (hν : ∀ a, ν (Set.Iic a) = ENNReal.ofReal (gevCDF τ a)) (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j : ι) :
    ν.real (choiceSet (fun ℓ => w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ) j) =
      condLogitP (fun ℓ => τ⁻¹ • β ℓ) (τ⁻¹ • γ) w x j := by
  classical
  have h := theorem_26_1_law (k := 1) ν hτ hν (fun ℓ _ => w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ)
    (fun _ => 1) j
  have hv : ∀ ℓ, ((fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ fun _ => w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ) =
      w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ := by
    intro ℓ; simp [dotProduct]
  simp only [hv] at h
  rw [h]
  unfold condLogitP
  congr 1
  funext ℓ
  simp only [dotProduct_smul, smul_eq_mul]
  ring

/-- The derivative of the conditional logit probability `P_j` when `x_ℓ` moves in direction
`h`: `h'γ P_j(1{j = ℓ} − P_ℓ)`. -/
theorem cl_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j ℓ : ι) (h : Fin q → ℝ) :
    HasDerivAt (fun t : ℝ => condLogitP β γ w (Function.update x ℓ (x ℓ + t • h)) j)
      (h ⬝ᵥ γ * (condLogitP β γ w x j *
        ((if j = ℓ then 1 else 0) - condLogitP β γ w x ℓ))) 0 := by
  have hne : Nonempty ι := ⟨j⟩
  have hv : ∀ m, HasDerivAt
      (fun s : ℝ => w ⬝ᵥ β m + Function.update x ℓ (x ℓ + s • h) m ⬝ᵥ γ)
      (if m = ℓ then h ⬝ᵥ γ else 0) 0 := by
    intro m
    by_cases hm : m = ℓ
    · subst hm
      simp only [Function.update_self, ite_true, add_dotProduct, smul_dotProduct, smul_eq_mul]
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (h ⬝ᵥ γ)).const_add
        (x m ⬝ᵥ γ)).const_add (w ⬝ᵥ β m)
    · simp only [Function.update_of_ne hm, hm, ite_false]
      exact hasDerivAt_const _ _
  have hd := logit_hasDerivAt (fun s m => w ⬝ᵥ β m + Function.update x ℓ (x ℓ + s • h) m ⬝ᵥ γ)
    _ 0 hv j
  simp only [zero_smul, add_zero, Function.update_eq_self] at hd
  refine hd.congr_deriv ?_
  unfold condLogitP
  rw [sum_eq_single ℓ (fun m _ hm => by simp [hm]) (by simp)]
  by_cases hj : j = ℓ
  · subst hj; simp only [↓reduceIte]; ring
  · simp only [hj, ↓reduceIte]; ring

/-- Hansen, (26.9)–(26.10), p. 834: the marginal effect `δ_{jℓ}(w, x) = ∂P_j/∂x_ℓ`,
`γP_j(1{j = ℓ} − P_ℓ)`. -/
noncomputable def clME {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j ℓ : ι) : Fin q → ℝ :=
  (condLogitP β γ w x j * ((if j = ℓ then 1 else 0) - condLogitP β γ w x ℓ)) • γ

/-- **Hansen, (26.9)**, p. 834 (Exercise 26.5): `∂P_j/∂x_j = γP_j(1 − P_j)`, in every
direction `h`. -/
theorem eq_26_9 {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j : ι) (h : Fin q → ℝ) :
    HasDerivAt (fun t : ℝ => condLogitP β γ w (Function.update x j (x j + t • h)) j)
      ((condLogitP β γ w x j * (1 - condLogitP β γ w x j)) • γ ⬝ᵥ h) 0 := by
  have hd := cl_hasDerivAt β γ w x j j h
  simp only [ite_true] at hd
  refine hd.congr_deriv ?_
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
  ring

/-- **Hansen, (26.10)**, p. 834 (Exercise 26.5): for `j ≠ ℓ`, `∂P_j/∂x_ℓ = −γP_jP_ℓ`. -/
theorem eq_26_10 {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) {j ℓ : ι} (hjl : j ≠ ℓ)
    (h : Fin q → ℝ) :
    HasDerivAt (fun t : ℝ => condLogitP β γ w (Function.update x ℓ (x ℓ + t • h)) j)
      ((-(condLogitP β γ w x j * condLogitP β γ w x ℓ)) • γ ⬝ᵥ h) 0 := by
  have hd := cl_hasDerivAt β γ w x j ℓ h
  simp only [hjl, ite_false] at hd
  refine hd.congr_deriv ?_
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
  ring

/-- `clME` is the derivative of (26.9)–(26.10): `h'δ_{jℓ}` in direction `h`. -/
theorem clME_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ}
    (β : ι → Fin p → ℝ) (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j ℓ : ι)
    (h : Fin q → ℝ) :
    HasDerivAt (fun t : ℝ => condLogitP β γ w (Function.update x ℓ (x ℓ + t • h)) j)
      (clME β γ w x j ℓ ⬝ᵥ h) 0 := by
  refine (cl_hasDerivAt β γ w x j ℓ h).congr_deriv ?_
  unfold clME
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
  ring

/-- **Hansen, p. 834**: the symmetric response `δ_{jℓ}(w, x) = δ_{ℓj}(w, x)`. -/
theorem cl_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j ℓ : ι) :
    clME β γ w x j ℓ = clME β γ w x ℓ j := by
  unfold clME
  by_cases h : j = ℓ
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false]
    congr 1
    ring

/-- Hansen, p. 834: the own average marginal effect `AME_jj = E[δ_jj] = E[P_j(1 − P_j)]γ`, with
`E[P_j(1 − P_j)] > 0` when there are at least two alternatives: the components of `AME_jj` have
the signs of the components of `γ`. -/
theorem cl_ame_own {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {q : ℕ} (γ : Fin q → ℝ) (v : Ω → ι → ℝ) (hv : Measurable v)
    {j ℓ : ι} (hjl : ℓ ≠ j) :
    ∫ ω, (logitProb (v ω) j * (1 - logitProb (v ω) j)) • γ ∂P =
        (∫ ω, logitProb (v ω) j * (1 - logitProb (v ω) j) ∂P) • γ ∧
      0 < ∫ ω, logitProb (v ω) j * (1 - logitProb (v ω) j) ∂P := by
  have hne : Nonempty ι := ⟨j⟩
  refine ⟨integral_smul_const _ γ, ?_⟩
  have hc : Continuous fun u : ι → ℝ => logitProb u j * (1 - logitProb u j) :=
    (ev_logit_continuous j).mul (continuous_const.sub (ev_logit_continuous j))
  have hm : Measurable fun ω => logitProb (v ω) j * (1 - logitProb (v ω) j) :=
    hc.measurable.comp hv
  have hpos : ∀ ω, 0 < logitProb (v ω) j * (1 - logitProb (v ω) j) := fun ω =>
    mul_pos (logit_pos _ _) (sub_pos.2 (logit_lt_one _ hjl))
  have hint : Integrable (fun ω => logitProb (v ω) j * (1 - logitProb (v ω) j)) P := by
    refine Integrable.of_bound (C := 1) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hpos ω)]
    have h1 := logit_le_one (v ω) j
    have h0 := (logit_pos (v ω) j).le
    nlinarith
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hpos ω).le) hint]
  have : Function.support (fun ω => logitProb (v ω) j * (1 - logitProb (v ω) j)) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (hpos ω).ne'
  rw [this, measure_univ]
  exact one_pos

/-- Hansen, p. 834: the cross average marginal effect `AME_jℓ = −E[P_jP_ℓ]γ` (`j ≠ ℓ`), with
`E[P_jP_ℓ] > 0`: the components of `AME_jℓ` have the signs opposite to those of `γ`. -/
theorem cl_ame_cross {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {q : ℕ} (γ : Fin q → ℝ) (v : Ω → ι → ℝ) (hv : Measurable v)
    (j ℓ : ι) :
    ∫ ω, (-(logitProb (v ω) j * logitProb (v ω) ℓ)) • γ ∂P =
        -(∫ ω, logitProb (v ω) j * logitProb (v ω) ℓ ∂P) • γ ∧
      0 < ∫ ω, logitProb (v ω) j * logitProb (v ω) ℓ ∂P := by
  have hne : Nonempty ι := ⟨j⟩
  refine ⟨by rw [integral_smul_const, integral_neg], ?_⟩
  have hc : Continuous fun u : ι → ℝ => logitProb u j * logitProb u ℓ :=
    (ev_logit_continuous j).mul (ev_logit_continuous ℓ)
  have hm : Measurable fun ω => logitProb (v ω) j * logitProb (v ω) ℓ := hc.measurable.comp hv
  have hpos : ∀ ω, 0 < logitProb (v ω) j * logitProb (v ω) ℓ := fun ω =>
    mul_pos (logit_pos _ _) (logit_pos _ _)
  have hint : Integrable (fun ω => logitProb (v ω) j * logitProb (v ω) ℓ) P := by
    refine Integrable.of_bound (C := 1) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hpos ω)]
    have h1 := logit_le_one (v ω) j
    have h2 := logit_le_one (v ω) ℓ
    have h3 := (logit_pos (v ω) j).le
    nlinarith
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hpos ω).le) hint]
  have : Function.support (fun ω => logitProb (v ω) j * logitProb (v ω) ℓ) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (hpos ω).ne'
  rw [this, measure_univ]
  exact one_pos

/-- Hansen, Exercise 26.6, p. 851: the conditional logit probability depends only on the
coefficient differences `β_ℓ − β_J` and the variable differences `x_ℓ − x_J`. -/
theorem cl_depends_on_differences {ι : Type*} [Fintype ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (J j : ι) :
    condLogitP β γ w x j =
      condLogitP (fun ℓ => β ℓ - β J) γ w (fun ℓ => x ℓ - x J) j := by
  unfold condLogitP
  rw [logit_sub_base _ J j]
  congr 1
  funext ℓ
  simp only [dotProduct_sub, sub_dotProduct]
  ring

/-- Hansen, p. 836: the interaction model `γ = γ₁ + γ₂W` is conditional logit (26.7) with the
regressors `x_j` replaced by `(x_j, W x_j)`. -/
theorem cl_interaction {q : ℕ} (x γ₁ γ₂ : Fin q → ℝ) (W : ℝ) :
    x ⬝ᵥ (γ₁ + W • γ₂) = x ⬝ᵥ γ₁ + (W • x) ⬝ᵥ γ₂ := by
  rw [dotProduct_add, dotProduct_smul, smul_dotProduct]

/-- **Hansen, (26.11)**, p. 836 (Exercise 26.8): the odds ratio
`P_j/P_ℓ = exp(W'β_j + X_j'γ)/exp(W'β_ℓ + X_ℓ'γ)`. -/
theorem eq_26_11 {ι : Type*} [Fintype ι] {p q : ℕ} (β : ι → Fin p → ℝ) (γ : Fin q → ℝ)
    (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j ℓ : ι) :
    condLogitP β γ w x j / condLogitP β γ w x ℓ =
      Real.exp (w ⬝ᵥ β j + x j ⬝ᵥ γ) / Real.exp (w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ) := by
  have hne : Nonempty ι := ⟨j⟩
  unfold condLogitP logitProb
  rw [div_div_div_cancel_right₀ (logit_den_pos _).ne']

/-- Hansen, Exercise 26.9, p. 851: without alternative-invariant regressors,
`P_j(x)/P_ℓ(x) = exp((x_j − x_ℓ)'γ)`. -/
theorem cl_odds_exp {ι : Type*} [Fintype ι] {q : ℕ} (γ : Fin q → ℝ) (x : ι → Fin q → ℝ)
    (j ℓ : ι) :
    logitProb (fun m => x m ⬝ᵥ γ) j / logitProb (fun m => x m ⬝ᵥ γ) ℓ =
      Real.exp ((x j - x ℓ) ⬝ᵥ γ) := by
  have hne : Nonempty ι := ⟨j⟩
  unfold logitProb
  rw [div_div_div_cancel_right₀ (logit_den_pos _).ne', sub_dotProduct, Real.exp_sub]

/-- **Hansen, p. 836 (IIA)**: the odds ratio `P_j/P_ℓ` is a function only of the indices of
`j` and `ℓ`; it does not depend on the inputs of the other alternatives. -/
theorem iia_other_inputs {ι : Type*} [Fintype ι] (v v' : ι → ℝ) {j ℓ : ι} (hj : v j = v' j)
    (hl : v ℓ = v' ℓ) : logitProb v j / logitProb v ℓ = logitProb v' j / logitProb v' ℓ := by
  have hne : Nonempty ι := ⟨j⟩
  unfold logitProb
  rw [div_div_div_cancel_right₀ (logit_den_pos _).ne',
    div_div_div_cancel_right₀ (logit_den_pos _).ne', hj, hl]

/-- **Hansen, p. 836 (IIA)**: the odds ratio is unaltered by the presence of an additional
alternative (`none`, with index `v₀`). -/
theorem iia_add_alternative {ι : Type*} [Fintype ι] (v : ι → ℝ) (v₀ : ℝ) (j ℓ : ι) :
    logitProb (fun o : Option ι => o.elim v₀ v) (some j) /
        logitProb (fun o : Option ι => o.elim v₀ v) (some ℓ) =
      logitProb v j / logitProb v ℓ := by
  exact iia_other_inputs _ _ rfl rfl |>.trans (by
    have hne : Nonempty ι := ⟨j⟩
    unfold logitProb
    rw [div_div_div_cancel_right₀ (logit_den_pos _).ne',
      div_div_div_cancel_right₀ (logit_den_pos _).ne']
    rfl)

/-- With equal utilities the logit probabilities are `1/J`. -/
theorem logit_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) (j : ι) :
    logitProb (fun _ => c) j = 1 / Fintype.card ι := by
  unfold logitProb
  rw [sum_const, card_univ, nsmul_eq_mul]
  have := Real.exp_pos c
  field_simp

/-- Hansen, p. 837, red bus/blue bus: with two equally attractive alternatives (car, bus) the
logit probabilities are `50%-50%`. -/
theorem red_blue_two (c : ℝ) (j : Fin 2) : logitProb (fun _ : Fin 2 => c) j = 1 / 2 := by
  rw [logit_const]; norm_num

/-- Hansen, p. 837, red bus/blue bus: splitting the bus into two equivalent alternatives, IIA
forces `33%-33%-33%`, so the car probability falls from `1/2` to `1/3`. -/
theorem red_blue_three (c : ℝ) (j : Fin 3) : logitProb (fun _ : Fin 3 => c) j = 1 / 3 := by
  rw [logit_const]; norm_num

end Hansen.MultipleChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Mixed logit (Hansen, §26.7, pp. 840–841)

The mixed logit model `U_j* = W'β_j + X_j'η + ε_j` with random coefficients `η ∼ F(η | α)`.

* `mixedP`: the unconditional response probability (26.14) `∫ P_j(w, x | η) dF(η)`; it lies in
  `[0, 1]` and sums to one (`mixed_bounds`, `mixed_sum`).
* `mixed_simulator_ae`, `mixed_simulator_prob`: the simulation estimator
  `P̃_j = G⁻¹ Σ_g P_j(w, x | η_g)` with i.i.d. draws converges almost surely (strong law), hence
  in probability, to (26.14) as `G → ∞` (the text claims convergence in probability).
* `mixed_cov`: with `V_j = X_j'(η − γ) + ε_j`, `cov(V_j, V_ℓ) = X_j' var(η) X_ℓ + 1{j = ℓ}
  var(ε_j)` when the `ε_j` are uncorrelated with each other and with `η`. The text's
  `E[V_jV_ℓ | X] = X_j' var(η) X_ℓ` omits `var(ε_j)` on the diagonal: `mixed_cov_printed_false`.
-/

namespace Hansen.MultipleChoice

open MeasureTheory Filter Topology Finset ProbabilityTheory AKMM.SovereignDefault
open scoped Matrix

/-- Hansen, (26.14), p. 841: the mixed logit response probability
`P_j(w, x) = ∫ P_j(w, x | η) dF(η | α)`, with `P_j(w, x | η)` the conditional logit (26.8)
evaluated at the coefficient `η`. -/
noncomputable def mixedP {ι : Type*} [Fintype ι] {p q : ℕ} (F : Measure (Fin q → ℝ))
    (β : ι → Fin p → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j : ι) : ℝ :=
  ∫ η, condLogitP β η w x j ∂F

/-- The conditional probability `η ↦ P_j(w, x | η)` is continuous. -/
theorem mixed_continuous {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j : ι) :
    Continuous fun η : Fin q → ℝ => condLogitP β η w x j := by
  unfold condLogitP
  have hv : Continuous fun η : Fin q → ℝ => fun ℓ => w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ η := by
    refine continuous_pi fun ℓ => ?_
    simp only [dotProduct]
    fun_prop
  exact (ev_logit_continuous j).comp hv

/-- The conditional probability `η ↦ P_j(w, x | η)` is integrable for any probability law. -/
theorem mixed_integrable {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ℕ}
    (F : Measure (Fin q → ℝ)) [IsProbabilityMeasure F] (β : ι → Fin p → ℝ) (w : Fin p → ℝ)
    (x : ι → Fin q → ℝ) (j : ι) : Integrable (fun η => condLogitP β η w x j) F := by
  refine Integrable.of_bound (C := 1) (mixed_continuous β w x j).aestronglyMeasurable
    (Eventually.of_forall fun η => ?_)
  unfold condLogitP
  rw [Real.norm_eq_abs, abs_of_pos (logit_pos _ _)]
  exact logit_le_one _ _

/-- Hansen, (26.14), p. 841: the mixed logit probabilities lie in `[0, 1]`. -/
theorem mixed_bounds {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ℕ}
    (F : Measure (Fin q → ℝ)) [IsProbabilityMeasure F] (β : ι → Fin p → ℝ) (w : Fin p → ℝ)
    (x : ι → Fin q → ℝ) (j : ι) : 0 ≤ mixedP F β w x j ∧ mixedP F β w x j ≤ 1 := by
  refine ⟨integral_nonneg fun η => (logit_pos _ _).le, ?_⟩
  calc mixedP F β w x j ≤ ∫ _η, (1 : ℝ) ∂F :=
        integral_mono (mixed_integrable F β w x j) (integrable_const 1)
          fun η => logit_le_one _ _
    _ = 1 := by simp

/-- Hansen, (26.14), p. 841: the mixed logit probabilities sum to one. -/
theorem mixed_sum {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ℕ}
    (F : Measure (Fin q → ℝ)) [IsProbabilityMeasure F] (β : ι → Fin p → ℝ) (w : Fin p → ℝ)
    (x : ι → Fin q → ℝ) : ∑ j, mixedP F β w x j = 1 := by
  unfold mixedP
  rw [← integral_finsetSum _ fun j _ => mixed_integrable F β w x j]
  have : ∀ η : Fin q → ℝ, ∑ j, condLogitP β η w x j = 1 := fun η => logit_sum _
  simp only [this, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- **Hansen, p. 841**: the simulation estimator `P̃_j = G⁻¹ Σ_{g < G} P_j(w, x | η_g)` with
i.i.d. draws `η_g ∼ F` converges almost surely to (26.14) as `G → ∞` (strong law of large
numbers). -/
theorem mixed_simulator_ae {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℕ} (F : Measure (Fin q → ℝ))
    (η : ℕ → Ω → Fin q → ℝ) (hη : ∀ g, Measurable (η g))
    (hind : Pairwise fun g h => IndepFun (η g) (η h) P) (hlaw : ∀ g, P.map (η g) = F)
    (β : ι → Fin p → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j : ι) :
    ∀ᵐ ω ∂P, Tendsto (fun G : ℕ => (G : ℝ)⁻¹ * ∑ g ∈ range G, condLogitP β (η g ω) w x j)
      atTop (𝓝 (mixedP F β w x j)) := by
  set f : (Fin q → ℝ) → ℝ := fun e => condLogitP β e w x j with hf
  have hfm : Measurable f := (mixed_continuous β w x j).measurable
  have hFP : IsProbabilityMeasure F := by
    rw [← hlaw 0]; exact inferInstance
  have hint : Integrable (fun ω => f (η 0 ω)) P := by
    have h := mixed_integrable F β w x j
    rw [← hlaw 0] at h
    exact h.comp_measurable (hη 0)
  have hident : ∀ g, IdentDistrib (fun ω => f (η g ω)) (fun ω => f (η 0 ω)) P P := by
    intro g
    refine IdentDistrib.comp ⟨(hη g).aemeasurable, (hη 0).aemeasurable, ?_⟩ hfm
    rw [hlaw g, hlaw 0]
  have hindep : Pairwise fun g h => IndepFun (fun ω => f (η g ω)) (fun ω => f (η h ω)) P :=
    fun g h hgh => (hind hgh).comp hfm hfm
  have hmean : ∫ ω, f (η 0 ω) ∂P = mixedP F β w x j := by
    unfold mixedP
    rw [← hlaw 0, integral_map (hη 0).aemeasurable hfm.aestronglyMeasurable]
  have := strong_law_ae (fun g ω => f (η g ω)) hint hindep hident
  simp only [smul_eq_mul] at this
  rw [hmean] at this
  exact this

/-- **Hansen, p. 841**: the simulation estimator converges in probability to (26.14). -/
theorem mixed_simulator_prob {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℕ} (F : Measure (Fin q → ℝ))
    (η : ℕ → Ω → Fin q → ℝ) (hη : ∀ g, Measurable (η g))
    (hind : Pairwise fun g h => IndepFun (η g) (η h) P) (hlaw : ∀ g, P.map (η g) = F)
    (β : ι → Fin p → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j : ι) :
    TendstoInMeasure P (fun (G : ℕ) ω => (G : ℝ)⁻¹ * ∑ g ∈ range G, condLogitP β (η g ω) w x j)
      atTop fun _ => mixedP F β w x j := by
  refine tendstoInMeasure_of_tendsto_ae (fun G => ?_)
    (mixed_simulator_ae F η hη hind hlaw β w x j)
  have hc := mixed_continuous β w x j
  exact (aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum _ fun g _ =>
    (hc.measurable.comp (hη g)).aestronglyMeasurable))

/-- **Hansen, p. 840**, corrected: with `V_j = X_j'Z + ε_j`, `Z = η − γ`, where each `ε_j` is
uncorrelated with `Z` and with the other `ε_ℓ`,
`cov(V_j, V_ℓ) = X_j' var(η) X_ℓ + 1{j = ℓ} var(ε_j)`. -/
theorem mixed_cov {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} (x : ι → Fin q → ℝ)
    (Z : Ω → Fin q → ℝ) (ε : Ω → ι → ℝ) (hZ : ∀ a, MemLp (fun ω => Z ω a) 2 P)
    (hε : ∀ j, MemLp (fun ω => ε ω j) 2 P)
    (hZε : ∀ a j, cov[fun ω => Z ω a, fun ω => ε ω j; P] = 0)
    (hεε : ∀ j ℓ, j ≠ ℓ → cov[fun ω => ε ω j, fun ω => ε ω ℓ; P] = 0) (j ℓ : ι) :
    cov[fun ω => x j ⬝ᵥ Z ω + ε ω j, fun ω => x ℓ ⬝ᵥ Z ω + ε ω ℓ; P] =
      ∑ a, ∑ b, x j a * x ℓ b * cov[fun ω => Z ω a, fun ω => Z ω b; P] +
        if j = ℓ then Var[fun ω => ε ω j; P] else 0 := by
  have hT : ∀ m a, MemLp (fun ω => x m a * Z ω a) 2 P := fun m a => (hZ a).const_mul (x m a)
  have hS : ∀ m, MemLp (fun ω => x m ⬝ᵥ Z ω) 2 P := fun m => by
    have := memLp_finsetSum' (s := univ) fun a _ => hT m a
    convert this using 1
    funext ω
    simp [dotProduct]
  have hd : ∀ m, (fun ω => x m ⬝ᵥ Z ω) = fun ω => ∑ a, x m a * Z ω a := fun m => by
    funext ω; rfl
  rw [show (fun ω => x j ⬝ᵥ Z ω + ε ω j) = (fun ω => x j ⬝ᵥ Z ω) + fun ω => ε ω j from rfl,
    show (fun ω => x ℓ ⬝ᵥ Z ω + ε ω ℓ) = (fun ω => x ℓ ⬝ᵥ Z ω) + fun ω => ε ω ℓ from rfl,
    covariance_add_left (hS j) (hε j) ((hS ℓ).add (hε ℓ)),
    covariance_add_right (hS j) (hS ℓ) (hε ℓ), covariance_add_right (hε j) (hS ℓ) (hε ℓ),
    hd j, hd ℓ, covariance_fun_sum_fun_sum (hT j) (hT ℓ),
    covariance_fun_sum_left (hT j) (hε ℓ), covariance_comm (fun ω => ε ω j),
    covariance_fun_sum_left (hT ℓ) (hε j)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hZε, mul_zero,
    sum_const_zero, add_zero, zero_add]
  have hsum : ∑ a, ∑ b, x ℓ b * (x j a * cov[fun ω => Z ω a, fun ω => Z ω b; P]) =
      ∑ a, ∑ b, x j a * x ℓ b * cov[fun ω => Z ω a, fun ω => Z ω b; P] :=
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [hsum]
  by_cases h : j = ℓ
  · subst h
    simp only [↓reduceIte]
    rw [covariance_self (hε j).aemeasurable]
  · simp only [h, ↓reduceIte, hεε j ℓ h]

/-- Hansen, p. 840: the printed `E[V_jV_ℓ | X] = X_j' var(η) X_ℓ` fails on the diagonal: with a
nonrandom coefficient (`var(η) = 0`) and `ε ∼ N(0, 1)`, `var(V) = 1 ≠ 0 = X'var(η)X`. -/
theorem mixed_cov_printed_false :
    Var[fun ω : ℝ => (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ : Fin 1 => (0 : ℝ)) + ω;
        gaussianReal 0 1] = 1 ∧
      ∑ _a : Fin 1, ∑ _b : Fin 1, (1 : ℝ) * 1 *
        cov[fun _ : ℝ => (0 : ℝ), fun _ : ℝ => (0 : ℝ); gaussianReal 0 1] = 0 := by
  refine ⟨?_, by simp⟩
  have : (fun ω : ℝ => (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ : Fin 1 => (0 : ℝ)) + ω) = id := by
    funext ω; simp [dotProduct]
  rw [this, variance_id_gaussianReal]
  rfl

end Hansen.MultipleChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Multinomial probit (Hansen, §§26.8–26.9 and §26.13, pp. 841–843, 851)

* `theorem_26_3`: **Theorem 26.3**: with i.i.d. `N(0, 1)` errors the simple (conditional)
  multinomial probit response probability is the one-dimensional integral (26.18)
  `∫ Π_{ℓ ≠ j} Φ(W'(β_j − β_ℓ) + (X_j − X_ℓ)'γ + v) φ(v) dv`, from (26.27) (`cfc_choice_prob`)
  applied to the product normal law, whose distribution function is `Π_ℓ Φ(ε_ℓ)`
  (`probit_law_Iic`) with partial derivative `φ(ε_j) Π_{ℓ ≠ j} Φ(ε_ℓ)` (`probit_hasDerivAt`).
  The normal c.d.f. and density are F3's `normCDF`, `normPDF`.
* (26.20): for uncorrelated unit-variance errors the covariance of the differenced errors
  `ε_j − ε_J` is `Σ_J = I + 11'` (`eq_26_20`); i.i.d. `N(0, 1)` errors satisfy the hypotheses
  (`eq_26_20_normal`).
* `probit_free_params`: a symmetric `(J − 1) × (J − 1)` matrix has `(J − 1)J/2` free entries;
  with one normalisation `Σ_J` has `(J − 1)J/2 − 1` free covariance parameters
  (`probit_free_params_four`: five for `J = 4`).
-/

namespace Hansen.MultipleChoice

open MeasureTheory Filter Topology Finset ProbabilityTheory Econometrics.SamplingDistributions
open scoped Matrix

/-- The standard normal law of `(−∞, x]` is `Φ(x)`. -/
theorem probit_gauss_Iic (x : ℝ) : gaussianReal 0 1 (Set.Iic x) = ENNReal.ofReal (normCDF x) := by
  rw [normCDF, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The product of `J` standard normal laws (i.i.d. `N(0, 1)` errors) has distribution function
`Π_ℓ Φ(a_ℓ)`. -/
theorem probit_law_Iic {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1) (Set.Iic a) =
      ENNReal.ofReal (∏ ℓ, normCDF (a ℓ)) := by
  rw [← Set.pi_univ_Iic, Measure.pi_pi]
  simp only [probit_gauss_Iic]
  rw [ENNReal.ofReal_prod_of_nonneg fun ℓ _ => (ncdf_pos _).le]

/-- The partial derivative of `Π_ℓ Φ(ε_ℓ)` in `ε_j` is `φ(ε_j) Π_{ℓ ≠ j} Φ(ε_ℓ)`. -/
theorem probit_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => ∏ ℓ, normCDF (Function.update a j t ℓ))
      ((∏ ℓ ∈ univ.erase j, normCDF (a ℓ)) * normPDF (a j)) (a j) := by
  have hfun : (fun t => ∏ ℓ, normCDF (Function.update a j t ℓ)) =
      fun t => normCDF t * ∏ ℓ ∈ univ.erase j, normCDF (a ℓ) := by
    funext t
    rw [← mul_prod_erase _ _ (mem_univ j), Function.update_self]
    congr 1
    exact prod_congr rfl fun ℓ hℓ => by rw [Function.update_of_ne (ne_of_mem_erase hℓ)]
  rw [hfun]
  have := (ncdf_hasDerivAt (a j)).mul_const (∏ ℓ ∈ univ.erase j, normCDF (a ℓ))
  rw [mul_comm] at this
  exact this

/-- **Theorem 26.3** (Hansen, p. 842; proof p. 851): in the simple conditional multinomial
probit model `U_j* = W'β_j + X_j'γ + ε_j` with `ε_j` i.i.d. `N(0, 1)`,
`P[Y = j] = ∫ Π_{ℓ ≠ j} Φ(W'(β_j − β_ℓ) + (X_j − X_ℓ)'γ + v) φ(v) dv` (26.18). The simple
multinomial probit (26.16) is the case `γ = 0`. -/
theorem theorem_26_3 {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (W : Fin p → ℝ) (X : ι → Fin q → ℝ) (j : ι) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        (choiceSet (fun ℓ => W ⬝ᵥ β ℓ + X ℓ ⬝ᵥ γ) j) =
      ∫ v, (∏ ℓ ∈ univ.erase j, normCDF (W ⬝ᵥ (β j - β ℓ) + (X j - X ℓ) ⬝ᵥ γ + v)) *
        normPDF v := by
  set μ : ι → ℝ := fun ℓ => W ⬝ᵥ β ℓ + X ℓ ⬝ᵥ γ with hμ
  have hF : ∀ a, (Measure.pi fun _ : ι => gaussianReal 0 1).real (Set.Iic a) =
      ∏ ℓ, normCDF (a ℓ) := fun a => by
    rw [measureReal_def, probit_law_Iic, ENNReal.toReal_ofReal
      (prod_nonneg fun ℓ _ => (ncdf_pos _).le)]
  have hc : Continuous fun a : ι → ℝ => (∏ ℓ ∈ univ.erase j, normCDF (a ℓ)) * normPDF (a j) :=
    (continuous_finsetProd _ fun ℓ _ => ncdf_continuous.comp (continuous_apply ℓ)).mul
      (ncdf_continuous_pdf.comp (continuous_apply j))
  have hset : choiceSet μ j = {ε | ∀ ℓ, ε ℓ ≤ ε j + (μ j - μ ℓ)} := by
    ext ε
    simp only [choiceSet, Set.mem_ofPred_eq]
    exact forall_congr' fun ℓ => by constructor <;> intro h <;> linarith
  rw [hset, cfc_choice_prob _ (fun a => ∏ ℓ, normCDF (a ℓ))
    (fun a => (∏ ℓ ∈ univ.erase j, normCDF (a ℓ)) * normPDF (a j)) j hF
    (fun a => probit_hasDerivAt a j) hc _ (sub_self _)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [hμ, sub_self, add_zero]
  congr 1
  refine prod_congr rfl fun ℓ _ => ?_
  congr 1
  rw [dotProduct_sub, sub_dotProduct]
  ring

/-- **Hansen, (26.20)**, p. 843: if the errors are uncorrelated with unit variances, the
differenced errors `ε_{jJ} = ε_j − ε_J` have covariance matrix `Σ_J = I + 11'`:
`cov(ε_{jJ}, ε_{kJ}) = 2` if `j = k` and `1` otherwise (`j, k ≠ J`). -/
theorem eq_26_20 {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ε : ι → Ω → ℝ) (hε : ∀ i, MemLp (ε i) 2 P)
    (hcov : ∀ i i', cov[ε i, ε i'; P] = if i = i' then 1 else 0) {j k J : ι} (hj : j ≠ J)
    (hk : k ≠ J) :
    cov[ε j - ε J, ε k - ε J; P] = if j = k then 2 else 1 := by
  rw [covariance_sub_left (hε j) (hε J) ((hε k).sub (hε J)),
    covariance_sub_right (hε j) (hε k) (hε J), covariance_sub_right (hε J) (hε k) (hε J)]
  simp only [hcov, hj, hk.symm, ↓reduceIte]
  by_cases h : j = k
  · simp only [h, ↓reduceIte]; norm_num
  · simp only [h, ↓reduceIte]; norm_num

/-- Hansen, p. 843: i.i.d. `N(0, 1)` errors (the product law, coordinates `ε ↦ ε_i`) are square
integrable, uncorrelated and of unit variance, so (26.20) applies to them. -/
theorem eq_26_20_normal {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ i, MemLp (fun ε : ι → ℝ => ε i) 2 (Measure.pi fun _ : ι => gaussianReal 0 1)) ∧
      ∀ i i', cov[fun ε : ι → ℝ => ε i, fun ε => ε i';
        Measure.pi fun _ : ι => gaussianReal 0 1] = if i = i' then 1 else 0 := by
  set ν := Measure.pi fun _ : ι => gaussianReal 0 1
  have hmp : ∀ i, MeasurePreserving (fun ε : ι → ℝ => ε i) ν (gaussianReal 0 1) :=
    fun i => measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
  have hL : ∀ i, MemLp (fun ε : ι → ℝ => ε i) 2 ν := fun i =>
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving (hmp i)
  refine ⟨hL, fun i i' => ?_⟩
  by_cases h : i = i'
  · subst h
    simp only [↓reduceIte]
    rw [covariance_self (hL i).aemeasurable]
    have := variance_map (X := id) (μ := ν) (Y := fun ε : ι → ℝ => ε i)
      (by rw [(hmp i).map_eq]; exact aemeasurable_id) (hmp i).measurable.aemeasurable
    rw [(hmp i).map_eq, variance_id_gaussianReal] at this
    exact this.symm
  · simp only [h, ↓reduceIte]
    have hind := iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x)
      (fun _ => aemeasurable_id)
    exact (hind.indepFun h).covariance_eq_zero (hL i) (hL i')

/-- **Hansen, p. 843**: a symmetric `(J − 1) × (J − 1)` covariance matrix has `(J − 1)J/2`
distinct entries (unordered pairs of indices), so after normalising one diagonal element
`Σ_J` has `(J − 1)J/2 − 1` free covariance parameters. -/
theorem probit_free_params (J : ℕ) :
    Fintype.card (Sym2 (Fin (J - 1))) - 1 = (J - 1) * J / 2 - 1 := by
  rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right]
  rcases J with _ | J
  · rfl
  · simp [Nat.mul_comm]

/-- Hansen, p. 843: with `J = 4` alternatives the general multinomial probit has five free
covariance parameters. -/
theorem probit_free_params_four : Fintype.card (Sym2 (Fin (4 - 1))) - 1 = 5 := by
  rw [probit_free_params]

end Hansen.MultipleChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Ordered response (Hansen, §26.10, pp. 844–845)

The latent model `U* = X'β + ε`, `ε ∼ G`, with thresholds `α_1 < ⋯ < α_{J−1}` and
`Y = j` iff `α_{j−1} < U* ≤ α_j` (`α_0 = −∞`, `α_J = +∞`).

* `ordCum`: the cumulative probabilities `P[Y ≤ j | x] = G(α_j − x'β)` (`0` for `j = 0`, `1` for
  `j = J`); `ordP`: `P_j(x) = G(α_j − x'β) − G(α_{j−1} − x'β)`.
* `ord_latent_first`, `ord_latent_mid`, `ord_latent_last`: the response probabilities from the
  latent model for an error law with distribution function `G`.
* `ord_sum` (the probabilities sum to one), `ord_nonneg`, `ord_cum` (partial sums are the
  cumulative probabilities).
* Marginal effects: `ord_me` (`∂P_j/∂x = β(g(α_{j−1} − x'β) − g(α_j − x'β))`) and `ord_me_cum`
  (`∂P[Y ≤ j | x]/∂x = −βg(α_j − x'β)`), in every direction.
* `ord_binary`: with `J = 2` the model is binary choice, `P_2(x) = 1 − G(α_1 − x'β)`, which is
  `G(x'β − α_1)` for symmetric `G`; `ord_binary_latent` derives it from the latent model with
  Hansen Ch 25's `latent_index` (the binary choice model with intercept `−α_1`).
-/

namespace Hansen.MultipleChoice

open MeasureTheory Finset
open scoped Matrix

/-- Hansen, p. 844: the cumulative response probability `P[Y ≤ j | X = x]` of the ordered
model with `J = m + 1` categories and index `u = x'β`: `0` for `j = 0`, `G(α_j − u)` for
`1 ≤ j ≤ m`, and `1` for `j > m`. -/
noncomputable def ordCum (G : ℝ → ℝ) (α : ℕ → ℝ) (m : ℕ) (u : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j ≤ m then G (α j - u) else 1

/-- Hansen, p. 844: the ordered response probability `P_j(x) = P[Y ≤ j] − P[Y ≤ j − 1]`. -/
noncomputable def ordP (G : ℝ → ℝ) (α : ℕ → ℝ) (m : ℕ) (u : ℝ) (j : ℕ) : ℝ :=
  ordCum G α m u j - ordCum G α m u (j - 1)

/-- Hansen, p. 844: for interior categories `2 ≤ j ≤ J − 1`,
`P_j(x) = G(α_j − x'β) − G(α_{j−1} − x'β)`. -/
theorem ord_interior (G : ℝ → ℝ) (α : ℕ → ℝ) {m j : ℕ} (u : ℝ) (h2 : 2 ≤ j) (hm : j ≤ m) :
    ordP G α m u j = G (α j - u) - G (α (j - 1) - u) := by
  unfold ordP ordCum
  simp only [show j ≠ 0 by omega, show j - 1 ≠ 0 by omega, hm, show j - 1 ≤ m by omega,
    ↓reduceIte]

/-- **Hansen, p. 844**: the latent model gives `P[Y = 1 | x] = P[x'β + ε ≤ α_1] = G(α_1 − x'β)`
for an error law `ν` with distribution function `G`. -/
theorem ord_latent_first (ν : Measure ℝ) [IsFiniteMeasure ν] (G : ℝ → ℝ)
    (hG : ∀ t, ν.real (Set.Iic t) = G t) (α : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    ν.real {e | u + e ≤ α 1} = ordP G α m u 1 := by
  unfold ordP ordCum
  simp only [one_ne_zero, hm, ↓reduceIte, Nat.sub_self, sub_zero]
  rw [← hG]
  congr 1
  ext e; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; constructor <;> intro h <;> linarith

/-- **Hansen, p. 844**: `P[Y = j | x] = P[α_{j−1} < x'β + ε ≤ α_j]
= G(α_j − x'β) − G(α_{j−1} − x'β)` for interior `j`. -/
theorem ord_latent_mid (ν : Measure ℝ) [IsFiniteMeasure ν] (G : ℝ → ℝ)
    (hG : ∀ t, ν.real (Set.Iic t) = G t) (α : ℕ → ℝ) {m j : ℕ} (hα : α (j - 1) ≤ α j)
    (h2 : 2 ≤ j) (hm : j ≤ m) (u : ℝ) :
    ν.real {e | α (j - 1) < u + e ∧ u + e ≤ α j} = ordP G α m u j := by
  rw [ord_interior G α u h2 hm, ← hG, ← hG]
  have hset : {e | α (j - 1) < u + e ∧ u + e ≤ α j} =
      Set.Iic (α j - u) \ Set.Iic (α (j - 1) - u) := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Iic, not_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hset, measureReal_sdiff (Set.Iic_subset_Iic.2 (by linarith)) measurableSet_Iic]

/-- **Hansen, p. 844**: `P[Y = J | x] = P[α_{J−1} < x'β + ε] = 1 − G(α_{J−1} − x'β)` for a
probability law of the error. -/
theorem ord_latent_last (ν : Measure ℝ) [IsProbabilityMeasure ν] (G : ℝ → ℝ)
    (hG : ∀ t, ν.real (Set.Iic t) = G t) (α : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    ν.real {e | α m < u + e} = ordP G α m u (m + 1) := by
  unfold ordP ordCum
  simp only [Nat.add_sub_cancel, show m + 1 ≠ 0 by omega, show ¬ m + 1 ≤ m by omega,
    show m ≠ 0 by omega, le_refl, ↓reduceIte]
  rw [← hG, ← probReal_compl_eq_one_sub measurableSet_Iic]
  congr 1
  ext e; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, not_le]
  constructor <;> intro h <;> linarith

/-- Hansen, p. 844: the ordered response probabilities sum to one,
`Σ_{j=1}^{J} P_j(x) = 1`. -/
theorem ord_sum (G : ℝ → ℝ) (α : ℕ → ℝ) (m : ℕ) (u : ℝ) :
    ∑ i ∈ range (m + 1), ordP G α m u (i + 1) = 1 := by
  unfold ordP
  simp only [Nat.add_sub_cancel]
  rw [sum_range_sub (fun i => ordCum G α m u i)]
  unfold ordCum
  simp

/-- Hansen, p. 844: the cumulative probabilities are partial sums,
`P[Y ≤ j | x] = Σ_{i ≤ j} P_i(x)`. -/
theorem ord_cum (G : ℝ → ℝ) (α : ℕ → ℝ) (m : ℕ) (u : ℝ) (j : ℕ) :
    ∑ i ∈ range j, ordP G α m u (i + 1) = ordCum G α m u j := by
  unfold ordP
  simp only [Nat.add_sub_cancel]
  rw [sum_range_sub (fun i => ordCum G α m u i)]
  unfold ordCum
  simp

/-- Hansen, p. 844: with a nondecreasing `G` valued in `[0, 1]` and ordered thresholds the
response probabilities are nonnegative. -/
theorem ord_nonneg {G : ℝ → ℝ} (hG : Monotone G) (h0 : ∀ t, 0 ≤ G t) (h1 : ∀ t, G t ≤ 1)
    {α : ℕ → ℝ} (hα : Monotone α) (m : ℕ) (u : ℝ) (j : ℕ) : 0 ≤ ordP G α m u j := by
  unfold ordP ordCum
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  by_cases hj1 : j - 1 = 0
  · have : j = 1 := by omega
    subst this
    by_cases hm : 1 ≤ m <;> simp [hm, h0]
  · by_cases hm : j ≤ m
    · simp only [show j ≠ 0 by omega, hj1, hm, show j - 1 ≤ m by omega, ↓reduceIte, sub_nonneg]
      exact hG (by linarith [hα (Nat.sub_le j 1)])
    · by_cases hm' : j - 1 ≤ m
      · simp only [show j ≠ 0 by omega, hj1, hm, hm', ↓reduceIte, sub_nonneg]
        exact h1 _
      · simp [show j ≠ 0 by omega, hj1, hm, hm']

/-- **Hansen, p. 844**: the marginal effect of an interior category,
`∂P_j(x)/∂x = β(g(α_{j−1} − x'β) − g(α_j − x'β))`, in every direction `h`. -/
theorem ord_me {k : ℕ} {G g : ℝ → ℝ} (hG : ∀ t, HasDerivAt G (g t) t) (α : ℕ → ℝ)
    {m j : ℕ} (h2 : 2 ≤ j) (hm : j ≤ m) (β x h : Fin k → ℝ) :
    HasDerivAt (fun t : ℝ => ordP G α m ((x + t • h) ⬝ᵥ β) j)
      ((g (α (j - 1) - x ⬝ᵥ β) - g (α j - x ⬝ᵥ β)) * (h ⬝ᵥ β)) 0 := by
  have hu : ∀ c : ℝ, HasDerivAt (fun t : ℝ => c - (x + t • h) ⬝ᵥ β) (-(h ⬝ᵥ β)) 0 := by
    intro c
    have : (fun t : ℝ => c - (x + t • h) ⬝ᵥ β) = fun t => (c - x ⬝ᵥ β) - t * (h ⬝ᵥ β) := by
      funext t; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    rw [this]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (h ⬝ᵥ β)).const_sub (c - x ⬝ᵥ β)).congr_deriv
      (by ring)
  have hA := HasDerivAt.comp_of_eq (0 : ℝ) (hG (α j - x ⬝ᵥ β)) (hu (α j)) (by simp)
  have hB := HasDerivAt.comp_of_eq (0 : ℝ) (hG (α (j - 1) - x ⬝ᵥ β)) (hu (α (j - 1))) (by simp)
  have hfun : (fun t : ℝ => ordP G α m ((x + t • h) ⬝ᵥ β) j) =
      fun t => G (α j - (x + t • h) ⬝ᵥ β) - G (α (j - 1) - (x + t • h) ⬝ᵥ β) := by
    funext t; exact ord_interior G α _ h2 hm
  rw [hfun]
  refine (hA.sub hB).congr_deriv ?_
  ring

/-- **Hansen, p. 844**: the marginal cumulative effect
`∂P[Y ≤ j | x]/∂x = −βg(α_j − x'β)` (`1 ≤ j ≤ J − 1`), in every direction `h`. -/
theorem ord_me_cum {k : ℕ} {G g : ℝ → ℝ} (hG : ∀ t, HasDerivAt G (g t) t) (α : ℕ → ℝ)
    {m j : ℕ} (h1 : 1 ≤ j) (hm : j ≤ m) (β x h : Fin k → ℝ) :
    HasDerivAt (fun t : ℝ => ordCum G α m ((x + t • h) ⬝ᵥ β) j)
      (-(g (α j - x ⬝ᵥ β) * (h ⬝ᵥ β))) 0 := by
  have hu : HasDerivAt (fun t : ℝ => α j - (x + t • h) ⬝ᵥ β) (-(h ⬝ᵥ β)) 0 := by
    have : (fun t : ℝ => α j - (x + t • h) ⬝ᵥ β) =
        fun t => (α j - x ⬝ᵥ β) - t * (h ⬝ᵥ β) := by
      funext t; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    rw [this]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (h ⬝ᵥ β)).const_sub (α j - x ⬝ᵥ β)).congr_deriv
      (by ring)
  have hA := HasDerivAt.comp_of_eq (0 : ℝ) (hG (α j - x ⬝ᵥ β)) hu (by simp)
  have hfun : (fun t : ℝ => ordCum G α m ((x + t • h) ⬝ᵥ β) j) =
      fun t => G (α j - (x + t • h) ⬝ᵥ β) := by
    funext t; unfold ordCum; simp [show j ≠ 0 by omega, hm]
  rw [hfun]
  refine hA.congr_deriv ?_
  ring

/-- **Hansen, p. 844**: when `J = 2` the ordered model is binary choice:
`P_2(x) = 1 − G(α_1 − x'β)`, which equals `G(x'β − α_1)` when `G(−t) = 1 − G(t)`. -/
theorem ord_binary {G : ℝ → ℝ} (hsym : ∀ t, G (-t) = 1 - G t) (α : ℕ → ℝ) (u : ℝ) :
    ordP G α 1 u 2 = 1 - G (α 1 - u) ∧ ordP G α 1 u 2 = G (u - α 1) := by
  have h : ordP G α 1 u 2 = 1 - G (α 1 - u) := by
    unfold ordP ordCum; norm_num
  refine ⟨h, ?_⟩
  rw [h, ← hsym, neg_sub]

/-- **Hansen, p. 844**: with `J = 2` the latent ordered model is the binary choice latent model
(25.3) of Ch 25 with index `x'β − α_1`: `P[Y = 2 | x] = P[x'β + ε > α_1] = 1 − G(α_1 − x'β)`
(Hansen Ch 25's `latent_index`). -/
theorem ord_binary_latent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : Ω → ℝ} (he : Measurable e) {G : ℝ → ℝ}
    (hG : ∀ t, P.real {ω | e ω ≤ t} = G t) (α : ℕ → ℝ) (u : ℝ) :
    P.real {ω | α 1 < u + e ω} = ordP G α 1 u 2 := by
  have h := Hansen.BinaryChoice.latent_index he hG (u - α 1)
  have hs : {ω | α 1 < u + e ω} = {ω | 0 < (u - α 1) + e ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have h2 : ordP G α 1 u 2 = 1 - G (α 1 - u) := by unfold ordP ordCum; norm_num
  rw [hs, h, h2, neg_sub]

end Hansen.MultipleChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Count data (Hansen, §26.11, pp. 845–847)

* The Poisson probabilities `P_j = e^{−λ}λ^j/j!` (`poisP`, Mathlib's `poissonMeasure`) sum to one
  and have mean and variance `λ` (`poisson_hasSum_one`, `poisson_hasSum_mean`,
  `poisson_hasSum_var`; as integrals against Mathlib's `poissonMeasure`: `poisson_mean`,
  `poisson_variance`).
* `poisson_zero_pos`: `P[Y = 0] = e^{−λ} > 0`: counts take the value `0`, so the text's
  "positive integers `Y ∈ {0, 1, 2, …}`" should read nonnegative integers.
* Poisson regression `λ(x) = exp(x'β)`: the log-likelihood (`poisson_logpmf`, `poissonLogLik`,
  `poisson_loglik_eq`), its first and second derivatives (`poisson_score`, `poisson_hessian`),
  the sign of the second derivative (`poisson_hessian_neg`: negative definite exactly when the
  regressors have full rank) and global concavity (`poisson_loglik_concave`).
* Pseudo-true value: under `E[Y | X] = exp(X'β)` the first-order condition
  `E[X(Y − exp(X'β))] = 0` holds (`poisson_foc`) and `β` maximises the expected log-likelihood
  (`poisson_pseudo_max`).
* The negative binomial as a Poisson–Gamma mixture (`poisson_gamma_mixture`): with
  `λ = Vμ`, `V ∼ Gamma(a, r)`, `∫ P_y(vμ) g(v) dv = Γ(y + a)/(Γ(a) y!) (r/(r+μ))^a (μ/(r+μ))^y`.
-/

namespace Hansen.MultipleChoice

open MeasureTheory Filter Topology Finset ProbabilityTheory
open scoped Matrix NNReal

/-- Hansen, p. 846: the Poisson probability `P_j = e^{−λ}λ^j/j!`. -/
noncomputable def poisP (lam : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)

/-- `poisP` is the mass function of Mathlib's `poissonMeasure`. -/
theorem poisP_eq (r : ℝ≥0) (n : ℕ) : (poissonMeasure r).real {n} = poisP r n :=
  poissonMeasure_real_singleton r n

/-- Hansen, p. 845: the Poisson probabilities sum to one. -/
theorem poisson_hasSum_one {lam : ℝ} (h : 0 ≤ lam) : HasSum (poisP lam) 1 :=
  hasSum_one_poissonMeasure ⟨lam, h⟩

/-- `(n + 1)P_{n+1} = λP_n`. -/
theorem poisson_succ (lam : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * poisP lam (n + 1) = lam * poisP lam n := by
  unfold poisP
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

/-- **Hansen, p. 846**: the Poisson mean is `λ`: `Σ_n n P_n = λ`. -/
theorem poisson_hasSum_mean {lam : ℝ} (h : 0 ≤ lam) :
    HasSum (fun n : ℕ => (n : ℝ) * poisP lam n) lam := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have := (poisson_hasSum_one h).mul_left lam
  rw [mul_one] at this
  convert this using 1
  funext n
  exact_mod_cast poisson_succ lam n

/-- The second factorial moment `Σ_n n(n − 1) P_n = λ²`. -/
theorem poisson_hasSum_fact2 {lam : ℝ} (h : 0 ≤ lam) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * poisP lam n) (lam ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  simp only [sum_range_succ, range_zero, sum_empty, Nat.cast_zero, zero_mul, Nat.cast_one,
    sub_self, mul_zero, zero_add, sub_zero]
  have := (poisson_hasSum_one h).mul_left (lam ^ 2)
  rw [mul_one] at this
  convert this using 1
  funext n
  have h1 := poisson_succ lam (n + 1)
  have h2 := poisson_succ lam n
  push_cast at h1 h2 ⊢
  calc ((n : ℝ) + 2) * ((n : ℝ) + 2 - 1) * poisP lam (n + 2)
      = ((n : ℝ) + 1) * (((n : ℝ) + 1 + 1) * poisP lam (n + 1 + 1)) := by ring_nf
    _ = lam ^ 2 * poisP lam n := by rw [h1, mul_left_comm, h2]; ring

/-- **Hansen, p. 846**: the Poisson variance is `λ`: `Σ_n (n − λ)² P_n = λ`. -/
theorem poisson_hasSum_var {lam : ℝ} (h : 0 ≤ lam) :
    HasSum (fun n : ℕ => ((n : ℝ) - lam) ^ 2 * poisP lam n) lam := by
  have hs := (((poisson_hasSum_fact2 h).add (poisson_hasSum_mean h)).sub
    ((poisson_hasSum_mean h).mul_left (2 * lam))).add ((poisson_hasSum_one h).mul_left (lam ^ 2))
  convert hs using 1
  · funext n; ring
  · ring

/-- **Hansen, p. 846**: `E[Y] = λ` for `Y` Poisson (Mathlib's `poissonMeasure`). -/
theorem poisson_mean (r : ℝ≥0) : ∫ n, (n : ℝ) ∂poissonMeasure r = r := by
  have hm := poisson_hasSum_mean (lam := (r : ℝ)) r.coe_nonneg
  have hint : Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine hm.summable.congr fun n => ?_
    rw [Real.norm_natCast]
    unfold poisP
    ring
  have := hasSum_integral_poissonMeasure hint
  refine this.unique ?_
  convert hm using 1
  funext n
  rw [smul_eq_mul, mul_comm]
  rfl

/-- **Hansen, p. 846**: `var[Y] = λ` for `Y` Poisson. -/
theorem poisson_variance (r : ℝ≥0) : Var[fun n : ℕ => (n : ℝ); poissonMeasure r] = r := by
  rw [variance_eq_integral (Measurable.of_discrete.aemeasurable), poisson_mean]
  have hv := poisson_hasSum_var (lam := (r : ℝ)) r.coe_nonneg
  have hint : Integrable (fun n : ℕ => ((n : ℝ) - r) ^ 2) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine hv.summable.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    unfold poisP
    ring
  refine (hasSum_integral_poissonMeasure hint).unique ?_
  convert hv using 1
  funext n
  rw [smul_eq_mul, mul_comm]
  rfl

/-- Hansen, p. 845: `P[Y = 0] = e^{−λ} > 0`, so counts are nonnegative (not positive)
integers. -/
theorem poisson_zero_pos (lam : ℝ) : poisP lam 0 = Real.exp (-lam) ∧ 0 < poisP lam 0 := by
  unfold poisP
  simp [Real.exp_pos]

/-- Hansen, p. 846: `log P_y(x) = −exp(x'β) + y x'β − log y!` with `λ(x) = exp(x'β)`
(`u = x'β`). -/
theorem poisson_logpmf (u : ℝ) (y : ℕ) :
    Real.log (poisP (Real.exp u) y) = -Real.exp u + y * u - Real.log (y.factorial : ℝ) := by
  unfold poisP
  have hf : (y.factorial : ℝ) ≠ 0 := by exact_mod_cast y.factorial_ne_zero
  rw [Real.log_div (mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero _ (Real.exp_pos _).ne')) hf,
    Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ (Real.exp_pos _).ne'), Real.log_exp,
    Real.log_pow, Real.log_exp]

/-- Hansen, p. 846: the Poisson regression log-likelihood
`ℓ_n(β) = Σ_i (−exp(X_i'β) + Y_i X_i'β − log(Y_i!))`. -/
noncomputable def poissonLogLik {n k : ℕ} (Y : Fin n → ℕ) (X : Fin n → Fin k → ℝ)
    (β : Fin k → ℝ) : ℝ :=
  ∑ i, (-Real.exp (X i ⬝ᵥ β) + (Y i : ℝ) * (X i ⬝ᵥ β) - Real.log ((Y i).factorial : ℝ))

/-- Hansen, p. 846: `ℓ_n(β) = Σ_i log P(Y_i | X_i, β)`. -/
theorem poisson_loglik_eq {n k : ℕ} (Y : Fin n → ℕ) (X : Fin n → Fin k → ℝ) (β : Fin k → ℝ) :
    poissonLogLik Y X β = ∑ i, Real.log (poisP (Real.exp (X i ⬝ᵥ β)) (Y i)) :=
  sum_congr rfl fun _ _ => (poisson_logpmf _ _).symm

/-- `t ↦ x'(β + th)` has derivative `x'h`. -/
theorem poisson_line {k : ℕ} (x β h : Fin k → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x ⬝ᵥ (β + s • h)) (x ⬝ᵥ h) t := by
  have : (fun s : ℝ => x ⬝ᵥ (β + s • h)) = fun s => x ⬝ᵥ β + s * (x ⬝ᵥ h) := by
    funext s; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [this]
  exact (((hasDerivAt_id t).mul_const (x ⬝ᵥ h)).const_add (x ⬝ᵥ β)).congr_deriv (by simp)

/-- **Hansen, p. 846**: the score `∂ℓ_n(β)/∂β = Σ_i X_i(Y_i − exp(X_i'β))`, as the derivative
in every direction `h`. -/
theorem poisson_score {n k : ℕ} (Y : Fin n → ℕ) (X : Fin n → Fin k → ℝ) (β h : Fin k → ℝ) :
    HasDerivAt (fun t : ℝ => poissonLogLik Y X (β + t • h))
      (∑ i, (X i ⬝ᵥ h) * ((Y i : ℝ) - Real.exp (X i ⬝ᵥ β))) 0 := by
  unfold poissonLogLik
  refine (HasDerivAt.fun_sum fun i _ => ?_).congr_deriv rfl
  have hl := poisson_line (X i) β h 0
  have := ((hl.exp.neg).add (hl.const_mul (Y i : ℝ))).sub_const
    (Real.log ((Y i).factorial : ℝ))
  simp only [zero_smul, add_zero] at this
  refine this.congr_deriv ?_
  ring

/-- **Hansen, p. 846**: the Hessian `∂²ℓ_n(β)/∂β∂β' = −Σ_i X_iX_i' exp(X_i'β)`: the derivative of
the directional score `Σ_i (X_i'h)(Y_i − exp(X_i'β))` along `h` is
`−Σ_i (X_i'h)² exp(X_i'β)`. -/
theorem poisson_hessian {n k : ℕ} (Y : Fin n → ℕ) (X : Fin n → Fin k → ℝ) (β h : Fin k → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i, (X i ⬝ᵥ h) * ((Y i : ℝ) - Real.exp (X i ⬝ᵥ (β + t • h))))
      (-∑ i, (X i ⬝ᵥ h) ^ 2 * Real.exp (X i ⬝ᵥ β)) 0 := by
  rw [← sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hl := poisson_line (X i) β h 0
  have := ((hl.exp).const_sub (Y i : ℝ)).const_mul (X i ⬝ᵥ h)
  simp only [zero_smul, add_zero] at this
  refine this.congr_deriv ?_
  ring

/-- **Hansen, p. 846**: the Hessian is negative semidefinite, `−Σ_i (X_i'h)² exp(X_i'β) ≤ 0`,
and negative exactly when `X_i'h ≠ 0` for some `i`; it is "globally negative definite" when the
regressors have full rank (`X_i'h = 0` for all `i` only for `h = 0`). -/
theorem poisson_hessian_neg {n k : ℕ} (X : Fin n → Fin k → ℝ) (β h : Fin k → ℝ) :
    -∑ i, (X i ⬝ᵥ h) ^ 2 * Real.exp (X i ⬝ᵥ β) ≤ 0 ∧
      (-∑ i, (X i ⬝ᵥ h) ^ 2 * Real.exp (X i ⬝ᵥ β) < 0 ↔ ∃ i, X i ⬝ᵥ h ≠ 0) := by
  have hnn : ∀ i, 0 ≤ (X i ⬝ᵥ h) ^ 2 * Real.exp (X i ⬝ᵥ β) := fun i =>
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  refine ⟨neg_nonpos.2 (sum_nonneg fun i _ => hnn i), ?_⟩
  rw [neg_lt_zero]
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    simp [hall] at hpos
  · rintro ⟨i, hi⟩
    exact sum_pos' (fun i _ => hnn i)
      ⟨i, mem_univ i, mul_pos (pow_pos (abs_pos.2 hi) 2 |>.trans_eq (sq_abs _)) (Real.exp_pos _)⟩

/-- The linear map `β ↦ x'β`. -/
def poissonDot {k : ℕ} (x : Fin k → ℝ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun β := x ⬝ᵥ β
  map_add' β β' := dotProduct_add x β β'
  map_smul' c β := by simp [dotProduct_smul]

/-- **Hansen, p. 846**: the Poisson regression log-likelihood is globally concave. -/
theorem poisson_loglik_concave {n k : ℕ} (Y : Fin n → ℕ) (X : Fin n → Fin k → ℝ) :
    ConcaveOn ℝ Set.univ (poissonLogLik Y X) := by
  have hi : ∀ i, ConcaveOn ℝ Set.univ (fun β : Fin k → ℝ =>
      -Real.exp (X i ⬝ᵥ β) + (Y i : ℝ) * (X i ⬝ᵥ β) - Real.log ((Y i).factorial : ℝ)) := by
    intro i
    have h1 : ConcaveOn ℝ Set.univ (fun β : Fin k → ℝ => -Real.exp (X i ⬝ᵥ β)) :=
      (convexOn_exp.comp_linearMap (poissonDot (X i))).neg
    have h2 : ConcaveOn ℝ Set.univ (fun β : Fin k → ℝ => (Y i : ℝ) * (X i ⬝ᵥ β)) :=
      (((Y i : ℝ) • poissonDot (X i)).concaveOn convex_univ).congr
        fun β _ => by simp [poissonDot]
    exact (h1.add h2).sub (convexOn_const _ convex_univ)
  have hs : ∀ s : Finset (Fin n), ConcaveOn ℝ Set.univ (fun β : Fin k → ℝ => ∑ i ∈ s,
      (-Real.exp (X i ⬝ᵥ β) + (Y i : ℝ) * (X i ⬝ᵥ β) - Real.log ((Y i).factorial : ℝ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using concaveOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := Fin k → ℝ))
    | insert a s ha ih =>
      simp only [sum_insert ha]
      exact (hi a).add ih
  exact hs univ

/-- The moment identity behind the pseudo-true value: if `E[Y | X] = exp(X'β)` then
`E[(X'c)Y] = E[(X'c) exp(X'β)]` for every `c`. -/
theorem poisson_cef_moment {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (X : Ω → Fin k → ℝ) (Y : Ω → ℝ) (hX : Measurable X)
    (β c : Fin k → ℝ)
    (hcef : P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω => Real.exp (X ω ⬝ᵥ β))
    (hY : Integrable Y P) (hXY : Integrable (fun ω => (X ω ⬝ᵥ c) * Y ω) P) :
    ∫ ω, (X ω ⬝ᵥ c) * Y ω ∂P = ∫ ω, (X ω ⬝ᵥ c) * Real.exp (X ω ⬝ᵥ β) ∂P := by
  set m := MeasurableSpace.comap X inferInstance with hm
  have hmle : m ≤ m0 := hX.comap_le
  have hsm : StronglyMeasurable[m] fun ω => X ω ⬝ᵥ c := by
    have : Measurable[m] X := Measurable.of_comap_le le_rfl
    exact (Measurable.stronglyMeasurable (by
      simp only [dotProduct]
      exact Finset.measurable_fun_sum _ fun a _ => (measurable_pi_apply a).comp this |>.mul
        measurable_const))
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := m) (μ := P) hsm hXY hY
  rw [← integral_condExp hmle]
  refine integral_congr_ae ?_
  filter_upwards [hpull, hcef] with ω h1 h2
  rw [show (fun ω => (X ω ⬝ᵥ c) * Y ω) = (fun ω => X ω ⬝ᵥ c) * Y from rfl, h1]
  simp only [Pi.mul_apply, h2]

/-- **Hansen, p. 846**: under `E[Y | X] = exp(X'β)` the first-order condition
`E[X(Y − exp(X'β))] = 0` holds (coordinate `a`). -/
theorem poisson_foc {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (X : Ω → Fin k → ℝ) (Y : Ω → ℝ) (hX : Measurable X)
    (β : Fin k → ℝ)
    (hcef : P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω => Real.exp (X ω ⬝ᵥ β))
    (hY : Integrable Y P) (hXY : ∀ a, Integrable (fun ω => X ω a * Y ω) P)
    (hXe : ∀ a, Integrable (fun ω => X ω a * Real.exp (X ω ⬝ᵥ β)) P) (a : Fin k) :
    ∫ ω, X ω a * (Y ω - Real.exp (X ω ⬝ᵥ β)) ∂P = 0 := by
  have hc : ∀ ω, X ω ⬝ᵥ Pi.single a 1 = X ω a := fun ω => by simp
  have h := poisson_cef_moment X Y hX β (Pi.single a 1) hcef hY (by simpa only [hc] using hXY a)
  simp only [hc] at h
  simp only [mul_sub]
  rw [integral_sub (hXY a) (hXe a), h, sub_self]

/-- **Hansen, p. 846**: under `E[Y | X] = exp(X'β)` the coefficient `β` maximises the expected
Poisson log-likelihood `Q(b) = E[−exp(X'b) + Y X'b]` (`exp(X'b) ≥ exp(X'β)(1 + X'(b − β))`). -/
theorem poisson_pseudo_max {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (X : Ω → Fin k → ℝ) (Y : Ω → ℝ) (hX : Measurable X)
    (β : Fin k → ℝ)
    (hcef : P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω => Real.exp (X ω ⬝ᵥ β))
    (hY : Integrable Y P) (hXY : ∀ c, Integrable (fun ω => (X ω ⬝ᵥ c) * Y ω) P)
    (hXe : ∀ c, Integrable (fun ω => (X ω ⬝ᵥ c) * Real.exp (X ω ⬝ᵥ β)) P)
    (he : ∀ b, Integrable (fun ω => Real.exp (X ω ⬝ᵥ b)) P) (b : Fin k → ℝ) :
    ∫ ω, (-Real.exp (X ω ⬝ᵥ b) + Y ω * (X ω ⬝ᵥ b)) ∂P ≤
      ∫ ω, (-Real.exp (X ω ⬝ᵥ β) + Y ω * (X ω ⬝ᵥ β)) ∂P := by
  have hm : ∀ c, ∫ ω, Y ω * (X ω ⬝ᵥ c) ∂P = ∫ ω, (X ω ⬝ᵥ c) * Real.exp (X ω ⬝ᵥ β) ∂P := by
    intro c
    rw [← poisson_cef_moment X Y hX β c hcef hY (hXY c)]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  have hYc : ∀ c, Integrable (fun ω => Y ω * (X ω ⬝ᵥ c)) P := fun c =>
    (hXY c).congr (Eventually.of_forall fun ω => mul_comm _ _)
  have hn : ∀ c, Integrable (fun ω => -Real.exp (X ω ⬝ᵥ c)) P := fun c => (he c).neg
  rw [integral_add (hn b) (hYc b), integral_add (hn β) (hYc β), hm b, hm β,
    integral_neg, integral_neg, ← sub_nonneg]
  have hpt : ∀ ω, 0 ≤ Real.exp (X ω ⬝ᵥ b) - Real.exp (X ω ⬝ᵥ β) -
      ((X ω ⬝ᵥ b) * Real.exp (X ω ⬝ᵥ β) - (X ω ⬝ᵥ β) * Real.exp (X ω ⬝ᵥ β)) := by
    intro ω
    have h := Real.add_one_le_exp (X ω ⬝ᵥ b - X ω ⬝ᵥ β)
    have he' : Real.exp (X ω ⬝ᵥ b) =
        Real.exp (X ω ⬝ᵥ β) * Real.exp (X ω ⬝ᵥ b - X ω ⬝ᵥ β) := by
      rw [← Real.exp_add]; ring_nf
    rw [he']
    have hp := Real.exp_pos (X ω ⬝ᵥ β)
    nlinarith
  have h0 : 0 ≤ ∫ ω, (Real.exp (X ω ⬝ᵥ b) - Real.exp (X ω ⬝ᵥ β) -
      ((X ω ⬝ᵥ b) * Real.exp (X ω ⬝ᵥ β) - (X ω ⬝ᵥ β) * Real.exp (X ω ⬝ᵥ β))) ∂P :=
    integral_nonneg hpt
  have i1 : Integrable (fun ω => Real.exp (X ω ⬝ᵥ b) - Real.exp (X ω ⬝ᵥ β)) P :=
    (he b).sub (he β)
  have i2 : Integrable (fun ω => (X ω ⬝ᵥ b) * Real.exp (X ω ⬝ᵥ β) -
      (X ω ⬝ᵥ β) * Real.exp (X ω ⬝ᵥ β)) P := (hXe b).sub (hXe β)
  rw [integral_sub i1 i2, integral_sub (he b) (he β), integral_sub (hXe b) (hXe β)] at h0
  linarith

/-- **Hansen, p. 847**: the negative binomial as a Poisson–Gamma mixture. With Poisson
parameter `λ = Vμ` and `V ∼ Gamma(a, r)` (shape `a`, rate `r`), integrating out `V` gives
`P[Y = y] = Γ(y + a)/(Γ(a) y!) (r/(r + μ))^a (μ/(r + μ))^y`. -/
theorem poisson_gamma_mixture {a r μ : ℝ} (ha : 0 < a) (hr : 0 < r) (hμ : 0 < μ) (y : ℕ) :
    ∫ v in Set.Ioi 0, poisP (v * μ) y * gammaPDFReal a r v =
      Real.Gamma (y + a) / (Real.Gamma a * (y.factorial : ℝ)) * (r / (r + μ)) ^ a *
        (μ / (r + μ)) ^ y := by
  have hrμ : 0 < r + μ := by linarith
  have hya : 0 < (y : ℝ) + a := by positivity
  have hpt : ∀ v ∈ Set.Ioi (0 : ℝ), poisP (v * μ) y * gammaPDFReal a r v =
      (μ ^ y * r ^ a / (Real.Gamma a * (y.factorial : ℝ))) *
        (v ^ ((y + a) - 1) * Real.exp (-((r + μ) * v))) := by
    intro v hv
    have hv0 : 0 < v := hv
    unfold poisP gammaPDFReal
    simp only [hv0.le, ↓reduceIte]
    have e1 : v ^ ((y : ℝ) + a - 1) = v ^ (y : ℕ) * v ^ (a - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hv0]; ring_nf
    have e2 : Real.exp (-((r + μ) * v)) = Real.exp (-(v * μ)) * Real.exp (-(r * v)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e1, e2, mul_pow]
    have : (y.factorial : ℝ) ≠ 0 := by exact_mod_cast y.factorial_ne_zero
    have := (Real.Gamma_pos_of_pos ha).ne'
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hya hrμ]
  rw [Real.div_rpow zero_le_one hrμ.le, Real.one_rpow, Real.rpow_add hrμ, Real.rpow_natCast,
    Real.div_rpow hr.le hrμ.le, div_pow]
  have := (Real.Gamma_pos_of_pos ha).ne'
  have : (y.factorial : ℝ) ≠ 0 := by exact_mod_cast y.factorial_ne_zero
  have := (Real.rpow_pos_of_pos hrμ a).ne'
  field_simp

end Hansen.MultipleChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The BLP demand model: share inversion and the contraction (26.26) (Hansen, §26.12, pp. 847–849)

Each individual buys one of `J` goods or the outside good, whose utility is normalised to `0`.
With simulation draws `g ∈ κ` (`a_{gℓ} = X_ℓ'V_g`) the simulated shares (26.24) are, with the
outside good in the denominator,
`s_j(δ) = G⁻¹ Σ_g exp(δ_j + a_{gj})/(1 + Σ_ℓ exp(δ_ℓ + a_{gℓ}))` (`blpShare`).

* **The printed (26.24) omits the outside good** (its denominators are `Σ_ℓ exp(δ_ℓ + X_ℓ'V)`).
  Then `P_j(δ + c1) = P_j(δ)` (`blp_printed_shift`) and `δ ↦ P(δ)` is not one-to-one
  (`blp_printed_not_injective`), so the inversion and (26.26) fail as printed.
* Plain logit with the outside good (one draw, `a = 0`): explicit inversion
  `δ_j = log S_j − log S_0` (`blp_logit_inverse`) and injectivity (`blp_logit_injective`).
* `s_j` is increasing in `δ_j` and decreasing in `δ_ℓ`, `ℓ ≠ j` (`blp_share_mono`), not
  "monotonically increasing in each element of `δ`" as printed (`blp_share_not_mono`).
* The BLP map (26.26) `T(δ)_j = δ_j + log S_j − log s_j(δ)` (`blpT`): its fixed points are
  exactly the solutions of (26.25) (`blp_fixed_iff`); it is monotone (`blpT_mono`) and satisfies
  `T(δ + c1) < T(δ) + c1` for `c > 0` (`blpT_shift_lt`), hence is a strict sup-norm
  non-expansion (`blpT_nonexpansive`, `blpT_strict`). Consequently the solution of (26.25) is
  unique (`blp_unique`: the map `δ ↦ s(δ)` is one-to-one on solutions), and when it exists the
  iteration (26.26) converges to it from every starting value (`blp_iterate_tendsto`, by
  compactness, `blp_edelstein`).
-/

namespace Hansen.MultipleChoice

open Filter Topology Finset

/-- Hansen, (26.24), p. 848, with the outside good: the simulated share
`s_j(δ) = G⁻¹ Σ_g exp(δ_j + a_{gj})/(1 + Σ_ℓ exp(δ_ℓ + a_{gℓ}))`. -/
noncomputable def blpShare {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℝ)
    (δ : ι → ℝ) (j : ι) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ g, Real.exp (δ j + a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + a g ℓ))

/-- Hansen, (26.24) as printed, p. 848: the denominators omit the outside good. -/
noncomputable def blpPrinted {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℝ)
    (δ : ι → ℝ) (j : ι) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ g, logitProb (fun ℓ => δ ℓ + a g ℓ) j

/-- **Hansen, p. 848**: as printed, `P̃_j(δ + c1) = P̃_j(δ)`. -/
theorem blp_printed_shift {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℝ) (δ : ι → ℝ)
    (c : ℝ) (j : ι) : blpPrinted a (fun ℓ => δ ℓ + c) j = blpPrinted a δ j := by
  unfold blpPrinted
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [← logit_add_const (fun ℓ => δ ℓ + a g ℓ) c j]
  congr 1
  funext ℓ
  ring

/-- **Hansen, p. 848**: as printed, the map `δ ↦ (P̃_1(δ), …, P̃_J(δ))` is not one-to-one (so
(26.25) cannot be inverted): `δ` and `δ + 1` give the same shares. -/
theorem blp_printed_not_injective {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (a : κ → ι → ℝ) : ¬ Function.Injective (blpPrinted a) := by
  intro hinj
  obtain ⟨j⟩ := ‹Nonempty ι›
  have h := hinj (a₁ := fun _ => (1 : ℝ)) (a₂ := fun _ => 0) (funext fun j =>
    by simpa using blp_printed_shift a (fun _ => 0) 1 j)
  have := congrFun h j
  norm_num at this

/-- The denominator `1 + Σ_ℓ exp(δ_ℓ + a_{gℓ})` is positive. -/
theorem blp_den_pos {ι : Type*} [Fintype ι] (b : ι → ℝ) : 0 < 1 + ∑ ℓ, Real.exp (b ℓ) :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => (Real.exp_pos _).le)

/-- The shares are positive. -/
theorem blpShare_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (δ : ι → ℝ) (j : ι) : 0 < blpShare a δ j := by
  unfold blpShare
  refine mul_pos (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)) (sum_pos (fun g _ => ?_)
    univ_nonempty)
  exact div_pos (Real.exp_pos _) (blp_den_pos _)

/-- The outside good has positive share: `Σ_j s_j(δ) < 1`. -/
theorem blpShare_sum_lt {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (δ : ι → ℝ) : ∑ j, blpShare a δ j < 1 := by
  unfold blpShare
  rw [← mul_sum, sum_comm]
  have hG : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hg : ∀ g, ∑ j, Real.exp (δ j + a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + a g ℓ)) < 1 := by
    intro g
    rw [← sum_div, div_lt_one (blp_den_pos _)]
    linarith
  calc (Fintype.card κ : ℝ)⁻¹ *
        ∑ g, ∑ j, Real.exp (δ j + a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + a g ℓ))
      < (Fintype.card κ : ℝ)⁻¹ * ∑ _g : κ, (1 : ℝ) :=
        mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty univ_nonempty fun g _ => hg g)
          (inv_pos.2 hG)
    _ = 1 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hG.ne']

/-- Plain logit with the outside good (one draw, `a = 0`):
`s_j(δ) = exp(δ_j)/(1 + Σ_ℓ exp(δ_ℓ))`. -/
theorem blp_logit_share {ι : Type*} [Fintype ι] (δ : ι → ℝ) (j : ι) :
    blpShare (fun (_ : Unit) _ => (0 : ℝ)) δ j = Real.exp (δ j) / (1 + ∑ ℓ, Real.exp (δ ℓ)) := by
  unfold blpShare
  simp

/-- **Hansen, §26.12** (Berry's inversion, logit case): with the outside good, for shares
`S_j > 0` with `S_0 = 1 − Σ_j S_j > 0`, `δ_j = log S_j − log S_0` solves `s(δ) = S`. -/
theorem blp_logit_inverse {ι : Type*} [Fintype ι] (S : ι → ℝ) (hS : ∀ j, 0 < S j)
    (h0 : ∑ j, S j < 1) (j : ι) :
    blpShare (fun (_ : Unit) _ => (0 : ℝ)) (fun ℓ => Real.log (S ℓ) - Real.log (1 - ∑ m, S m))
      j = S j := by
  rw [blp_logit_share]
  have hS0 : 0 < 1 - ∑ m, S m := by linarith
  have he : ∀ ℓ, Real.exp (Real.log (S ℓ) - Real.log (1 - ∑ m, S m)) = S ℓ / (1 - ∑ m, S m) :=
    fun ℓ => by rw [Real.exp_sub, Real.exp_log (hS ℓ), Real.exp_log hS0]
  simp only [he]
  rw [← sum_div]
  field_simp
  ring

/-- **Hansen, §26.12** (logit case): with the outside good the share map is one-to-one,
`δ_j = log s_j(δ) − log(1 − Σ_ℓ s_ℓ(δ))`. -/
theorem blp_logit_injective {ι : Type*} [Fintype ι] :
    Function.Injective (blpShare (fun (_ : Unit) (_ : ι) => (0 : ℝ))) := by
  have key : ∀ δ : ι → ℝ, ∀ j, δ j = Real.log (blpShare (fun (_ : Unit) _ => (0 : ℝ)) δ j) -
      Real.log (1 - ∑ ℓ, blpShare (fun (_ : Unit) _ => (0 : ℝ)) δ ℓ) := by
    intro δ j
    simp only [blp_logit_share]
    have hD := blp_den_pos δ
    have h1 : 1 - ∑ ℓ, Real.exp (δ ℓ) / (1 + ∑ ℓ, Real.exp (δ ℓ)) =
        1 / (1 + ∑ ℓ, Real.exp (δ ℓ)) := by
      rw [← sum_div]; field_simp; ring
    rw [h1, Real.log_div (Real.exp_pos _).ne' hD.ne', Real.log_div one_ne_zero hD.ne',
      Real.log_exp, Real.log_one]
    ring
  intro δ δ' h
  funext j
  rw [key δ j, key δ' j, h]

/-- **Hansen, p. 848**, corrected: `s_j` is nondecreasing in `δ_j` and nonincreasing in the
other `δ_ℓ`: if `δ_j ≤ δ'_j` and `δ'_ℓ ≤ δ_ℓ` for `ℓ ≠ j` then `s_j(δ) ≤ s_j(δ')`. -/
theorem blp_share_mono {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℝ) {δ δ' : ι → ℝ}
    {j : ι} (hj : δ j ≤ δ' j) (hl : ∀ ℓ, ℓ ≠ j → δ' ℓ ≤ δ ℓ) :
    blpShare a δ j ≤ blpShare a δ' j := by
  classical
  unfold blpShare
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => ?_) (by positivity)
  -- write each term as `1/(1 + e^{-δ_j − a_j} (1 + Σ_{ℓ≠j} e^{δ_ℓ + a_ℓ}))`
  have hrw : ∀ d : ι → ℝ, Real.exp (d j + a g j) / (1 + ∑ ℓ, Real.exp (d ℓ + a g ℓ)) =
      1 / (1 + (1 + ∑ ℓ ∈ univ.erase j, Real.exp (d ℓ + a g ℓ)) / Real.exp (d j + a g j)) := by
    intro d
    rw [← add_sum_erase _ _ (mem_univ j)]
    have := Real.exp_pos (d j + a g j)
    field_simp
    ring
  rw [hrw, hrw]
  have hN : 1 + ∑ ℓ ∈ univ.erase j, Real.exp (δ' ℓ + a g ℓ) ≤
      1 + ∑ ℓ ∈ univ.erase j, Real.exp (δ ℓ + a g ℓ) := by
    have := sum_le_sum fun ℓ (hℓ : ℓ ∈ univ.erase j) =>
      Real.exp_le_exp.2 (by linarith [hl ℓ (ne_of_mem_erase hℓ)] :
        δ' ℓ + a g ℓ ≤ δ ℓ + a g ℓ)
    linarith
  have hdiv := div_le_div₀ (by positivity) hN (Real.exp_pos (δ j + a g j))
    (Real.exp_le_exp.2 (by linarith : δ j + a g j ≤ δ' j + a g j))
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **Hansen, p. 848**: the printed "`P̃_j(δ, α)` is monotonically increasing in each element of
`δ`" is false: raising `δ_2` lowers `s_1` (two goods, plain logit). -/
theorem blp_share_not_mono :
    blpShare (fun (_ : Unit) (_ : Fin 2) => (0 : ℝ)) ![0, 1] 0 <
      blpShare (fun (_ : Unit) (_ : Fin 2) => (0 : ℝ)) ![0, 0] 0 := by
  rw [blp_logit_share, blp_logit_share]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
  have h := Real.add_one_lt_exp (one_ne_zero)
  rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
  linarith

/-- The log-share net of `δ_j`:
`φ_j(δ) = log(G⁻¹ Σ_g exp(a_{gj})/(1 + Σ_ℓ exp(δ_ℓ + a_{gℓ})))`. -/
noncomputable def blpPhi {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℝ) (δ : ι → ℝ)
    (j : ι) : ℝ :=
  Real.log ((Fintype.card κ : ℝ)⁻¹ * ∑ g, Real.exp (a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + a g ℓ)))

/-- `log s_j(δ) = δ_j + φ_j(δ)`. -/
theorem blp_log_share {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (δ : ι → ℝ) (j : ι) : Real.log (blpShare a δ j) = δ j + blpPhi a δ j := by
  have hpos : 0 < (Fintype.card κ : ℝ)⁻¹ *
      ∑ g, Real.exp (a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + a g ℓ)) :=
    mul_pos (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
      (sum_pos (fun g _ => div_pos (Real.exp_pos _) (blp_den_pos _)) univ_nonempty)
  have h : blpShare a δ j = Real.exp (δ j) * ((Fintype.card κ : ℝ)⁻¹ *
      ∑ g, Real.exp (a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + a g ℓ))) := by
    unfold blpShare
    simp only [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [Real.exp_add]
    ring
  rw [h, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  rfl

/-- `φ_j` is antitone in `δ`. -/
theorem blpPhi_anti {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    {δ δ' : ι → ℝ} (h : δ ≤ δ') (j : ι) : blpPhi a δ' j ≤ blpPhi a δ j := by
  unfold blpPhi
  have hG : (0 : ℝ) < (Fintype.card κ : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  refine Real.log_le_log (mul_pos hG (sum_pos (fun g _ => div_pos (Real.exp_pos _)
    (blp_den_pos _)) univ_nonempty)) (mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => ?_)
    hG.le)
  refine div_le_div_of_nonneg_left (Real.exp_pos _).le (blp_den_pos _) ?_
  exact add_le_add_right (sum_le_sum fun ℓ _ => Real.exp_le_exp.2 (by linarith [h ℓ])) 1

/-- `φ_j(δ + c1) > φ_j(δ) − c` for `c > 0` (since `1 + e^c A < e^c(1 + A)`). -/
theorem blpPhi_shift {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (δ : ι → ℝ) {c : ℝ} (hc : 0 < c) (j : ι) :
    blpPhi a δ j - c < blpPhi a (fun ℓ => δ ℓ + c) j := by
  unfold blpPhi
  have hG : (0 : ℝ) < (Fintype.card κ : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  set A := (Fintype.card κ : ℝ)⁻¹ * ∑ g, Real.exp (a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + a g ℓ))
  have hA : 0 < A := mul_pos hG (sum_pos (fun g _ => div_pos (Real.exp_pos _) (blp_den_pos _))
    univ_nonempty)
  have hlt : Real.exp (-c) * A < (Fintype.card κ : ℝ)⁻¹ *
      ∑ g, Real.exp (a g j) / (1 + ∑ ℓ, Real.exp (δ ℓ + c + a g ℓ)) := by
    rw [← mul_assoc, mul_comm (Real.exp (-c)), mul_assoc, mul_sum]
    refine mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty univ_nonempty fun g _ => ?_) hG
    set B := ∑ ℓ, Real.exp (δ ℓ + a g ℓ)
    have hB : 0 ≤ B := sum_nonneg fun _ _ => (Real.exp_pos _).le
    have hBc : ∑ ℓ, Real.exp (δ ℓ + c + a g ℓ) = Real.exp c * B := by
      rw [mul_sum]; exact sum_congr rfl fun ℓ _ => by rw [← Real.exp_add]; ring_nf
    rw [hBc]
    have hec : 1 < Real.exp c := Real.one_lt_exp_iff.2 hc
    have hem : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
    have hea := Real.exp_pos (a g j)
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have e1 : Real.exp (-c) * Real.exp (a g j) * (1 + Real.exp c * B) =
        Real.exp (a g j) * (Real.exp (-c) + (Real.exp (-c) * Real.exp c) * B) := by ring
    rw [e1, hem, one_mul]
    have hlt1 : Real.exp (-c) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    exact mul_lt_mul_of_pos_left (by linarith) hea
  have := Real.log_lt_log (mul_pos (Real.exp_pos _) hA) hlt
  rw [Real.log_mul (Real.exp_pos _).ne' hA.ne', Real.log_exp] at this
  linarith

/-- **Hansen, (26.26)**, p. 848: the BLP map `T(δ)_j = δ_j + log S_j − log s_j(δ)`. -/
noncomputable def blpT {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℝ) (S : ι → ℝ)
    (δ : ι → ℝ) : ι → ℝ :=
  fun j => δ j + Real.log (S j) - Real.log (blpShare a δ j)

/-- `T(δ)_j = log S_j − φ_j(δ)`. -/
theorem blpT_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (S δ : ι → ℝ) (j : ι) : blpT a S δ j = Real.log (S j) - blpPhi a δ j := by
  unfold blpT
  rw [blp_log_share]
  ring

/-- **Hansen, p. 848**: the fixed points of (26.26) are exactly the solutions of (26.25),
`s(δ) = S` (positive shares). -/
theorem blp_fixed_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    {S : ι → ℝ} (hS : ∀ j, 0 < S j) (δ : ι → ℝ) : blpT a S δ = δ ↔ blpShare a δ = S := by
  constructor
  · intro h
    funext j
    have := congrFun h j
    unfold blpT at this
    exact Real.log_injOn_pos (blpShare_pos a δ j) (hS j) (by linarith)
  · intro h
    funext j
    unfold blpT
    rw [h]
    ring

/-- (26.26) is monotone: `δ ≤ δ'` implies `T(δ) ≤ T(δ')`. -/
theorem blpT_mono {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (S : ι → ℝ) {δ δ' : ι → ℝ} (h : δ ≤ δ') : blpT a S δ ≤ blpT a S δ' := by
  intro j
  rw [blpT_eq, blpT_eq]
  linarith [blpPhi_anti a h j]

/-- (26.26) "discounts": `T(δ + c1) < T(δ) + c1` for `c > 0`. -/
theorem blpT_shift_lt {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (S δ : ι → ℝ) {c : ℝ} (hc : 0 < c) (j : ι) :
    blpT a S (fun ℓ => δ ℓ + c) j < blpT a S δ j + c := by
  rw [blpT_eq, blpT_eq]
  linarith [blpPhi_shift a δ hc j]

/-- Coordinatewise bound: `|T(δ)_j − T(δ')_j| < ‖δ − δ'‖` when `δ ≠ δ'`. -/
theorem blpT_coord_lt {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (a : κ → ι → ℝ)
    (S : ι → ℝ) {δ δ' : ι → ℝ} (hne : δ ≠ δ') (j : ι) :
    |blpT a S δ j - blpT a S δ' j| < ‖δ - δ'‖ := by
  set m := ‖δ - δ'‖
  have hm : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hle1 : δ' ≤ fun ℓ => δ ℓ + m := fun ℓ => by
    have := norm_le_pi_norm (δ - δ') ℓ
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    linarith [neg_abs_le (δ ℓ - δ' ℓ)]
  have hle2 : δ ≤ fun ℓ => δ' ℓ + m := fun ℓ => by
    have := norm_le_pi_norm (δ - δ') ℓ
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    linarith [le_abs_self (δ ℓ - δ' ℓ)]
  have h1 := (blpT_mono a S hle1 j).trans_lt (blpT_shift_lt a S δ hm j)
  have h2 := (blpT_mono a S hle2 j).trans_lt (blpT_shift_lt a S δ' hm j)
  rw [abs_lt]
  constructor <;> linarith

/-- **Hansen, p. 848** (Berry–Levinsohn–Pakes): (26.26) is a strict sup-norm non-expansion,
`‖T(δ) − T(δ')‖ < ‖δ − δ'‖` for `δ ≠ δ'`. -/
theorem blpT_strict {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (a : κ → ι → ℝ) (S : ι → ℝ) {δ δ' : ι → ℝ} (hne : δ ≠ δ') :
    ‖blpT a S δ - blpT a S δ'‖ < ‖δ - δ'‖ := by
  rw [pi_norm_lt_iff (norm_pos_iff.2 (sub_ne_zero.2 hne))]
  intro j
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact blpT_coord_lt a S hne j

/-- (26.26) is a sup-norm non-expansion: `‖T(δ) − T(δ')‖ ≤ ‖δ − δ'‖`. -/
theorem blpT_nonexpansive {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (a : κ → ι → ℝ) (S : ι → ℝ) (δ δ' : ι → ℝ) :
    ‖blpT a S δ - blpT a S δ'‖ ≤ ‖δ - δ'‖ := by
  by_cases h : δ = δ'
  · subst h; simp
  · exact (blpT_strict a S h).le

/-- **Hansen, p. 848**: given the market shares the solution `δ` of (26.25) is unique. -/
theorem blp_unique {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (a : κ → ι → ℝ) {S : ι → ℝ} (hS : ∀ j, 0 < S j) {δ δ' : ι → ℝ} (h : blpShare a δ = S)
    (h' : blpShare a δ' = S) : δ = δ' := by
  by_contra hne
  have := blpT_strict a S hne
  rw [(blp_fixed_iff a hS δ).2 h, (blp_fixed_iff a hS δ').2 h'] at this
  exact lt_irrefl _ this

/-- Iterates of a continuous map on a proper normed group that strictly decreases the distance
to a fixed point converge to it (an Edelstein-type argument). -/
theorem blp_edelstein {E : Type*} [NormedAddCommGroup E] [ProperSpace E] (f : E → E)
    (hf : Continuous f) (x₀ xs : E) (hfix : f xs = xs)
    (hlt : ∀ x, x ≠ xs → ‖f x - xs‖ < ‖x - xs‖) :
    Tendsto (fun n => f^[n] x₀) atTop (𝓝 xs) := by
  set d : ℕ → ℝ := fun n => ‖f^[n] x₀ - xs‖ with hd_def
  have hle : ∀ x, ‖f x - xs‖ ≤ ‖x - xs‖ := fun x => by
    by_cases h : x = xs
    · rw [h, hfix]
    · exact (hlt x h).le
  have hanti : Antitone d := antitone_nat_of_succ_le fun n => by
    simp only [hd_def, Function.iterate_succ_apply']
    exact hle _
  have hbdd : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
  have hd : Tendsto d atTop (𝓝 (⨅ n, d n)) := tendsto_atTop_ciInf hanti hbdd
  have hD : (⨅ n, d n) = 0 := by
    by_contra hne
    have hD0 : 0 ≤ ⨅ n, d n := le_ciInf fun n => norm_nonneg _
    have hmem : ∀ n, f^[n] x₀ ∈ Metric.closedBall xs (d 0) := fun n => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hanti (Nat.zero_le n)
    obtain ⟨y, -, φ, hφ, hlim⟩ := (isCompact_closedBall xs (d 0)).tendsto_subseq hmem
    have h1 : Tendsto (fun k => d (φ k)) atTop (𝓝 ‖y - xs‖) := (hlim.sub_const xs).norm
    have hyD : ‖y - xs‖ = ⨅ n, d n := tendsto_nhds_unique h1 (hd.comp hφ.tendsto_atTop)
    have h2 : Tendsto (fun k => d (φ k + 1)) atTop (𝓝 ‖f y - xs‖) := by
      have := (((hf.tendsto y).comp hlim).sub_const xs).norm
      refine this.congr fun k => ?_
      simp only [hd_def, Function.comp_apply, Function.iterate_succ_apply']
    have hφ1 : Tendsto (fun k => φ k + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
    have hfyD : ‖f y - xs‖ = ⨅ n, d n := tendsto_nhds_unique h2 (hd.comp hφ1)
    have hyne : y ≠ xs := by
      intro h
      rw [h, sub_self, norm_zero] at hyD
      exact hne hyD.symm
    have := hlt y hyne
    rw [hfyD, hyD] at this
    exact lt_irrefl _ this
  rw [hD] at hd
  rw [tendsto_iff_dist_tendsto_zero]
  refine hd.congr fun n => ?_
  rw [dist_eq_norm]

/-- **Hansen, p. 848** (Berry, Levinsohn and Pakes): if (26.25) has a solution `δ*` (for given
positive shares), the iteration (26.26) `δ^i = T(δ^{i−1})` converges to it from every starting
value. -/
theorem blp_iterate_tendsto {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (a : κ → ι → ℝ) {S : ι → ℝ} (hS : ∀ j, 0 < S j) {δs : ι → ℝ} (hsol : blpShare a δs = S)
    (δ₀ : ι → ℝ) : Tendsto (fun n => (blpT a S)^[n] δ₀) atTop (𝓝 δs) := by
  have hfix := (blp_fixed_iff a hS δs).2 hsol
  have hcont : Continuous (blpT a S) := by
    refine (LipschitzWith.of_dist_le_mul fun δ δ' => ?_).continuous (K := 1)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact blpT_nonexpansive a S δ δ'
  refine blp_edelstein (blpT a S) hcont δ₀ δs hfix fun δ hδ => ?_
  have := blpT_strict a S hδ
  rwa [hfix] at this

end Hansen.MultipleChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 26.1–26.11 (Hansen, §26.14, pp. 851–852)

The analytic exercises of Chapter 26. Exercises 26.12–26.18 are empirical (cps09mar and
Koppelman data) and are not formalised.

* 26.1 `exercise_26_1`; 26.2 `exercise_26_2`; 26.3 `exercise_26_3` (`eq_26_4`);
  26.4 `exercise_26_4` (`eq_26_8`); 26.5 `exercise_26_5` (`eq_26_9`, `eq_26_10`);
  26.6 `exercise_26_6`; 26.7 `exercise_26_7` (the estimator `n⁻¹ Σ_i γ̂ P̂_j(1 − P̂_j)` and the
  sign of its scalar factor); 26.8 `exercise_26_8` (`eq_26_11`); 26.9 `exercise_26_9`;
  26.10 `exercise_26_10_a`, `exercise_26_10_b` (within-group odds in nested logit depend only on
  the two alternatives: IIA holds within a nest); 26.11 `exercise_26_11_a`, `exercise_26_11_b`
  (between-group odds depend only on the two groups: IIA holds across nests).
-/

namespace Hansen.MultipleChoice

open MeasureTheory Finset AKMM.SovereignDefault
open scoped Matrix

/-- **Hansen, Exercise 26.1**, p. 851: in the multinomial logit (26.2), `0 ≤ P_j(x) ≤ 1` and
`Σ_j P_j(x) = 1`. -/
theorem exercise_26_1 {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ} (β : ι → Fin k → ℝ)
    (x : Fin k → ℝ) (j : ι) :
    0 ≤ mlogitP β x j ∧ mlogitP β x j ≤ 1 ∧ ∑ ℓ, mlogitP β x ℓ = 1 :=
  ⟨(logit_pos _ _).le, logit_le_one _ _, logit_sum _⟩

/-- **Hansen, Exercise 26.2**, p. 851: `P_j(x)` depends only on the coefficient differences
`β_ℓ − β_J`. -/
theorem exercise_26_2 {ι : Type*} [Fintype ι] {k : ℕ} (β : ι → Fin k → ℝ) (x : Fin k → ℝ)
    (J j : ι) : mlogitP β x j = mlogitP (fun ℓ => β ℓ - β J) x j := by
  unfold mlogitP
  rw [logit_sub_base _ J j]
  congr 1
  funext ℓ
  rw [dotProduct_sub]

/-- **Hansen, Exercise 26.3**, p. 851: the marginal effects of the multinomial logit are (26.4).
Proved as `eq_26_4`. -/
theorem exercise_26_3 {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ} (β : ι → Fin k → ℝ)
    (x h : Fin k → ℝ) (j : ι) :
    HasDerivAt (fun t : ℝ => mlogitP β (x + t • h) j) (logitME β x j ⬝ᵥ h) 0 :=
  eq_26_4 β x h j

/-- **Hansen, Exercise 26.4**, p. 851: (26.8) holds for the conditional logit model (i.i.d. Type I
extreme value errors). Proved as `eq_26_8`. -/
theorem exercise_26_4 {n p q : ℕ} (β : Fin (n + 1) → Fin p → ℝ) (γ : Fin q → ℝ)
    (w : Fin p → ℝ) (x : Fin (n + 1) → Fin q → ℝ) (j : Fin (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) => ev_gumbel)
        (choiceSet (fun ℓ => w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ) j) =
      ENNReal.ofReal (condLogitP β γ w x j) :=
  eq_26_8 β γ w x j

/-- **Hansen, Exercise 26.5**, p. 851: the conditional logit marginal effects are (26.9) and
(26.10). -/
theorem exercise_26_5 {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) {j ℓ : ι} (hjl : j ≠ ℓ)
    (h : Fin q → ℝ) :
    HasDerivAt (fun t : ℝ => condLogitP β γ w (Function.update x j (x j + t • h)) j)
        ((condLogitP β γ w x j * (1 - condLogitP β γ w x j)) • γ ⬝ᵥ h) 0 ∧
      HasDerivAt (fun t : ℝ => condLogitP β γ w (Function.update x ℓ (x ℓ + t • h)) j)
        ((-(condLogitP β γ w x j * condLogitP β γ w x ℓ)) • γ ⬝ᵥ h) 0 :=
  ⟨eq_26_9 β γ w x j h, eq_26_10 β γ w x hjl h⟩

/-- **Hansen, Exercise 26.6**, p. 851: the conditional logit `P_j(w, x)` depends only on
`β_ℓ − β_J` and `x_ℓ − x_J`. Proved as `cl_depends_on_differences`. -/
theorem exercise_26_6 {ι : Type*} [Fintype ι] {p q : ℕ} (β : ι → Fin p → ℝ)
    (γ : Fin q → ℝ) (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (J j : ι) :
    condLogitP β γ w x j = condLogitP (fun ℓ => β ℓ - β J) γ w (fun ℓ => x ℓ - x J) j :=
  cl_depends_on_differences β γ w x J j

/-- **Hansen, Exercise 26.7**, p. 851: an estimator of `AME_jj` is the sample average
`n⁻¹ Σ_i δ̂_jj(W_i, X_i) = (n⁻¹ Σ_i P̂_j(1 − P̂_j)) γ̂` of the plug-in marginal effect (26.9); with
`n ≥ 1` and at least two alternatives its scalar factor is positive, so its components have
the signs of `γ̂`. -/
theorem exercise_26_7 {ι : Type*} [Fintype ι] [DecidableEq ι] {n p q : ℕ}
    (βh : ι → Fin p → ℝ) (γh : Fin q → ℝ) (W : Fin n → Fin p → ℝ)
    (X : Fin n → ι → Fin q → ℝ) {j ℓ : ι} (hjl : ℓ ≠ j) (hn : 0 < n) :
    (n : ℝ)⁻¹ • ∑ i, clME βh γh (W i) (X i) j j =
        ((n : ℝ)⁻¹ * ∑ i, condLogitP βh γh (W i) (X i) j *
          (1 - condLogitP βh γh (W i) (X i) j)) • γh ∧
      0 < (n : ℝ)⁻¹ * ∑ i, condLogitP βh γh (W i) (X i) j *
          (1 - condLogitP βh γh (W i) (X i) j) := by
  have hne : Nonempty ι := ⟨j⟩
  refine ⟨?_, ?_⟩
  · unfold clME
    simp only [↓reduceIte, ← sum_smul, smul_smul]
  · have hn' : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine mul_pos (inv_pos.2 (Nat.cast_pos.2 hn)) (sum_pos (fun i _ => ?_) univ_nonempty)
    exact mul_pos (logit_pos _ _) (sub_pos.2 (logit_lt_one _ hjl))

/-- **Hansen, Exercise 26.8**, p. 851: (26.11). Proved as `eq_26_11`. -/
theorem exercise_26_8 {ι : Type*} [Fintype ι] {p q : ℕ} (β : ι → Fin p → ℝ) (γ : Fin q → ℝ)
    (w : Fin p → ℝ) (x : ι → Fin q → ℝ) (j ℓ : ι) :
    condLogitP β γ w x j / condLogitP β γ w x ℓ =
      Real.exp (w ⬝ᵥ β j + x j ⬝ᵥ γ) / Real.exp (w ⬝ᵥ β ℓ + x ℓ ⬝ᵥ γ) :=
  eq_26_11 β γ w x j ℓ

/-- **Hansen, Exercise 26.9**, p. 851: without alternative-invariant regressors,
`P_j(x)/P_ℓ(x) = exp((x_j − x_ℓ)'γ)`. Proved as `cl_odds_exp`. -/
theorem exercise_26_9 {ι : Type*} [Fintype ι] {q : ℕ} (γ : Fin q → ℝ) (x : ι → Fin q → ℝ)
    (j ℓ : ι) :
    logitProb (fun m => x m ⬝ᵥ γ) j / logitProb (fun m => x m ⬝ᵥ γ) ℓ =
      Real.exp ((x j - x ℓ) ⬝ᵥ γ) :=
  cl_odds_exp γ x j ℓ

/-- **Hansen, Exercise 26.10**, p. 851: in the nested logit, for alternatives `k, ℓ` in the same
group `j`, `P_{jk}/P_{jℓ} = exp((μ_{jk} − μ_{jℓ})/τ_j)`. -/
theorem exercise_26_10_a {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ : α → ℝ) {a b : α} (hab : grp a = grp b) :
    nestCond grp τ μ a * nestGroup grp τ μ (grp a) /
        (nestCond grp τ μ b * nestGroup grp τ μ (grp b)) =
      Real.exp ((μ a - μ b) / τ (grp a)) := by
  have hG : 0 < nestGroup grp τ μ (grp a) :=
    div_pos (Real.rpow_pos_of_pos (nestIt_pos grp τ μ a) _) (nest_den_pos grp τ μ a)
  unfold nestCond
  rw [← hab, mul_div_mul_right _ _ hG.ne', div_div_div_cancel_right₀ (nestIt_pos grp τ μ a).ne',
    ← Real.exp_sub, sub_div]

/-- **Hansen, Exercise 26.10**, p. 851: the within-group ratio `P_{jk}/P_{jℓ}` is independent of
the variables of the other groups (indeed of all other alternatives): two utility vectors that
agree at `k` and `ℓ` give the same ratio. IIA holds within a nest. -/
theorem exercise_26_10_b {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ μ' : α → ℝ) {a b : α} (hab : grp a = grp b) (ha : μ a = μ' a)
    (hb : μ b = μ' b) :
    nestCond grp τ μ a * nestGroup grp τ μ (grp a) /
        (nestCond grp τ μ b * nestGroup grp τ μ (grp b)) =
      nestCond grp τ μ' a * nestGroup grp τ μ' (grp a) /
        (nestCond grp τ μ' b * nestGroup grp τ μ' (grp b)) := by
  rw [exercise_26_10_a grp τ μ hab, exercise_26_10_a grp τ μ' hab, ha, hb]

/-- **Hansen, Exercise 26.11**, p. 851: for groups `j`, `ℓ`, the ratio of group probabilities is
`P_j/P_ℓ = I_j^{τ_j}/I_ℓ^{τ_ℓ}`, `I_j = Σ_m exp(μ_{jm}/τ_j)`. -/
theorem exercise_26_11_a {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ : α → ℝ) (a : α) (g h : ι) :
    nestGroup grp τ μ g / nestGroup grp τ μ h =
      nestIt grp τ μ g ^ τ g / nestIt grp τ μ h ^ τ h := by
  unfold nestGroup
  rw [div_div_div_cancel_right₀ (nest_den_pos grp τ μ a).ne']

/-- **Hansen, Exercise 26.11**, p. 851: the ratio `P_j/P_ℓ` is independent of the variables of
the other groups: utility vectors agreeing on groups `j` and `ℓ` give the same ratio. IIA holds
across nests. -/
theorem exercise_26_11_b {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (grp : α → ι)
    (τ : ι → ℝ) (μ μ' : α → ℝ) (a a' : α) {g h : ι}
    (hg : ∀ b, grp b = g → μ b = μ' b) (hh : ∀ b, grp b = h → μ b = μ' b) :
    nestGroup grp τ μ g / nestGroup grp τ μ h = nestGroup grp τ μ' g / nestGroup grp τ μ' h := by
  rw [exercise_26_11_a grp τ μ a, exercise_26_11_a grp τ μ' a']
  have hI : ∀ g', (∀ b, grp b = g' → μ b = μ' b) → nestIt grp τ μ g' = nestIt grp τ μ' g' :=
    fun g' hg' => sum_congr rfl fun b hb => by rw [hg' b (mem_filter.1 hb).2]
  rw [hI g hg, hI h hh]

end Hansen.MultipleChoice

set_option linter.style.longLine false
#print axioms Hansen.MultipleChoice.logitProb
#print axioms Hansen.MultipleChoice.lse
#print axioms Hansen.MultipleChoice.mlogitP
#print axioms Hansen.MultipleChoice.logit_den_pos
#print axioms Hansen.MultipleChoice.logit_pos
#print axioms Hansen.MultipleChoice.logit_sum
#print axioms Hansen.MultipleChoice.logit_le_one
#print axioms Hansen.MultipleChoice.logit_lt_one
#print axioms Hansen.MultipleChoice.logit_log
#print axioms Hansen.MultipleChoice.logit_add_const
#print axioms Hansen.MultipleChoice.logit_sub_base
#print axioms Hansen.MultipleChoice.logit_binary
#print axioms Hansen.MultipleChoice.choiceSet
#print axioms Hansen.MultipleChoice.mr_location_invariant
#print axioms Hansen.MultipleChoice.mr_scale_invariant
#print axioms Hansen.MultipleChoice.def_26_1
#print axioms Hansen.MultipleChoice.gevCDF
#print axioms Hansen.MultipleChoice.gev_one_dim
#print axioms Hansen.MultipleChoice.gev_tau_one
#print axioms Hansen.MultipleChoice.gev_tau_one_law
#print axioms Hansen.MultipleChoice.theorem_26_1_iid
#print axioms Hansen.MultipleChoice.logit_pmf
#print axioms Hansen.MultipleChoice.logitLogLik
#print axioms Hansen.MultipleChoice.logit_loglik_eq
#print axioms Hansen.MultipleChoice.lse_convex
#print axioms Hansen.MultipleChoice.indexMap
#print axioms Hansen.MultipleChoice.logit_loglik_concave
#print axioms Hansen.MultipleChoice.logit_hasDerivAt
#print axioms Hansen.MultipleChoice.logitME
#print axioms Hansen.MultipleChoice.eq_26_4
#print axioms Hansen.MultipleChoice.ameHat
#print axioms Hansen.MultipleChoice.logitME_sum
#print axioms Hansen.MultipleChoice.gevS
#print axioms Hansen.MultipleChoice.gevPartial
#print axioms Hansen.MultipleChoice.gevS_pos
#print axioms Hansen.MultipleChoice.gevCDF_eq
#print axioms Hansen.MultipleChoice.gevCDF_pos
#print axioms Hansen.MultipleChoice.gevCDF_lt_one
#print axioms Hansen.MultipleChoice.gevCDF_mono
#print axioms Hansen.MultipleChoice.gev_partial_nonneg
#print axioms Hansen.MultipleChoice.gev_partial_continuous
#print axioms Hansen.MultipleChoice.gevS_update
#print axioms Hansen.MultipleChoice.gev_hasDerivAt
#print axioms Hansen.MultipleChoice.eq_26_27_gev
#print axioms Hansen.MultipleChoice.theorem_26_1
#print axioms Hansen.MultipleChoice.theorem_26_1_scale
#print axioms Hansen.MultipleChoice.theorem_26_1_tau_not_identified
#print axioms Hansen.MultipleChoice.cfc_strip
#print axioms Hansen.MultipleChoice.cfc_increment
#print axioms Hansen.MultipleChoice.cfc_choice_prob
#print axioms Hansen.MultipleChoice.theorem_26_1_law
#print axioms Hansen.MultipleChoice.theorem_26_1_law_instance
#print axioms Hansen.MultipleChoice.nestI
#print axioms Hansen.MultipleChoice.nestedCDF
#print axioms Hansen.MultipleChoice.nestedPartial
#print axioms Hansen.MultipleChoice.nestI_pos
#print axioms Hansen.MultipleChoice.nestI_nonneg
#print axioms Hansen.MultipleChoice.eq_26_13_prod
#print axioms Hansen.MultipleChoice.nested_tau_one
#print axioms Hansen.MultipleChoice.nested_tau_one_law
#print axioms Hansen.MultipleChoice.nestI_update_ne
#print axioms Hansen.MultipleChoice.nestI_update_self
#print axioms Hansen.MultipleChoice.nested_hasDerivAt
#print axioms Hansen.MultipleChoice.nestedCDF_continuous
#print axioms Hansen.MultipleChoice.nested_partial_continuous
#print axioms Hansen.MultipleChoice.nestIt
#print axioms Hansen.MultipleChoice.nestCond
#print axioms Hansen.MultipleChoice.nestGroup
#print axioms Hansen.MultipleChoice.nestIt_pos
#print axioms Hansen.MultipleChoice.nest_den_pos
#print axioms Hansen.MultipleChoice.theorem_26_2
#print axioms Hansen.MultipleChoice.theorem_26_2_law
#print axioms Hansen.MultipleChoice.theorem_26_2_law_instance
#print axioms Hansen.MultipleChoice.nested_cond_sum
#print axioms Hansen.MultipleChoice.nested_group_sum
#print axioms Hansen.MultipleChoice.nested_prob_sum
#print axioms Hansen.MultipleChoice.nested_logLik_term
#print axioms Hansen.MultipleChoice.nested_tau_one_logit
#print axioms Hansen.MultipleChoice.nested_red_blue
#print axioms Hansen.MultipleChoice.nested_red_blue_limit
#print axioms Hansen.MultipleChoice.condLogitP
#print axioms Hansen.MultipleChoice.eq_26_8
#print axioms Hansen.MultipleChoice.eq_26_8_gev
#print axioms Hansen.MultipleChoice.cl_hasDerivAt
#print axioms Hansen.MultipleChoice.clME
#print axioms Hansen.MultipleChoice.eq_26_9
#print axioms Hansen.MultipleChoice.eq_26_10
#print axioms Hansen.MultipleChoice.clME_hasDerivAt
#print axioms Hansen.MultipleChoice.cl_symm
#print axioms Hansen.MultipleChoice.cl_ame_own
#print axioms Hansen.MultipleChoice.cl_ame_cross
#print axioms Hansen.MultipleChoice.cl_depends_on_differences
#print axioms Hansen.MultipleChoice.cl_interaction
#print axioms Hansen.MultipleChoice.eq_26_11
#print axioms Hansen.MultipleChoice.cl_odds_exp
#print axioms Hansen.MultipleChoice.iia_other_inputs
#print axioms Hansen.MultipleChoice.iia_add_alternative
#print axioms Hansen.MultipleChoice.logit_const
#print axioms Hansen.MultipleChoice.red_blue_two
#print axioms Hansen.MultipleChoice.red_blue_three
#print axioms Hansen.MultipleChoice.mixedP
#print axioms Hansen.MultipleChoice.mixed_continuous
#print axioms Hansen.MultipleChoice.mixed_integrable
#print axioms Hansen.MultipleChoice.mixed_bounds
#print axioms Hansen.MultipleChoice.mixed_sum
#print axioms Hansen.MultipleChoice.mixed_simulator_ae
#print axioms Hansen.MultipleChoice.mixed_simulator_prob
#print axioms Hansen.MultipleChoice.mixed_cov
#print axioms Hansen.MultipleChoice.mixed_cov_printed_false
#print axioms Hansen.MultipleChoice.probit_gauss_Iic
#print axioms Hansen.MultipleChoice.probit_law_Iic
#print axioms Hansen.MultipleChoice.probit_hasDerivAt
#print axioms Hansen.MultipleChoice.theorem_26_3
#print axioms Hansen.MultipleChoice.eq_26_20
#print axioms Hansen.MultipleChoice.eq_26_20_normal
#print axioms Hansen.MultipleChoice.probit_free_params
#print axioms Hansen.MultipleChoice.probit_free_params_four
#print axioms Hansen.MultipleChoice.ordCum
#print axioms Hansen.MultipleChoice.ordP
#print axioms Hansen.MultipleChoice.ord_interior
#print axioms Hansen.MultipleChoice.ord_latent_first
#print axioms Hansen.MultipleChoice.ord_latent_mid
#print axioms Hansen.MultipleChoice.ord_latent_last
#print axioms Hansen.MultipleChoice.ord_sum
#print axioms Hansen.MultipleChoice.ord_cum
#print axioms Hansen.MultipleChoice.ord_nonneg
#print axioms Hansen.MultipleChoice.ord_me
#print axioms Hansen.MultipleChoice.ord_me_cum
#print axioms Hansen.MultipleChoice.ord_binary
#print axioms Hansen.MultipleChoice.ord_binary_latent
#print axioms Hansen.MultipleChoice.poisP
#print axioms Hansen.MultipleChoice.poisP_eq
#print axioms Hansen.MultipleChoice.poisson_hasSum_one
#print axioms Hansen.MultipleChoice.poisson_succ
#print axioms Hansen.MultipleChoice.poisson_hasSum_mean
#print axioms Hansen.MultipleChoice.poisson_hasSum_fact2
#print axioms Hansen.MultipleChoice.poisson_hasSum_var
#print axioms Hansen.MultipleChoice.poisson_mean
#print axioms Hansen.MultipleChoice.poisson_variance
#print axioms Hansen.MultipleChoice.poisson_zero_pos
#print axioms Hansen.MultipleChoice.poisson_logpmf
#print axioms Hansen.MultipleChoice.poissonLogLik
#print axioms Hansen.MultipleChoice.poisson_loglik_eq
#print axioms Hansen.MultipleChoice.poisson_line
#print axioms Hansen.MultipleChoice.poisson_score
#print axioms Hansen.MultipleChoice.poisson_hessian
#print axioms Hansen.MultipleChoice.poisson_hessian_neg
#print axioms Hansen.MultipleChoice.poissonDot
#print axioms Hansen.MultipleChoice.poisson_loglik_concave
#print axioms Hansen.MultipleChoice.poisson_cef_moment
#print axioms Hansen.MultipleChoice.poisson_foc
#print axioms Hansen.MultipleChoice.poisson_pseudo_max
#print axioms Hansen.MultipleChoice.poisson_gamma_mixture
#print axioms Hansen.MultipleChoice.blpShare
#print axioms Hansen.MultipleChoice.blpPrinted
#print axioms Hansen.MultipleChoice.blp_printed_shift
#print axioms Hansen.MultipleChoice.blp_printed_not_injective
#print axioms Hansen.MultipleChoice.blp_den_pos
#print axioms Hansen.MultipleChoice.blpShare_pos
#print axioms Hansen.MultipleChoice.blpShare_sum_lt
#print axioms Hansen.MultipleChoice.blp_logit_share
#print axioms Hansen.MultipleChoice.blp_logit_inverse
#print axioms Hansen.MultipleChoice.blp_logit_injective
#print axioms Hansen.MultipleChoice.blp_share_mono
#print axioms Hansen.MultipleChoice.blp_share_not_mono
#print axioms Hansen.MultipleChoice.blpPhi
#print axioms Hansen.MultipleChoice.blp_log_share
#print axioms Hansen.MultipleChoice.blpPhi_anti
#print axioms Hansen.MultipleChoice.blpPhi_shift
#print axioms Hansen.MultipleChoice.blpT
#print axioms Hansen.MultipleChoice.blpT_eq
#print axioms Hansen.MultipleChoice.blp_fixed_iff
#print axioms Hansen.MultipleChoice.blpT_mono
#print axioms Hansen.MultipleChoice.blpT_shift_lt
#print axioms Hansen.MultipleChoice.blpT_coord_lt
#print axioms Hansen.MultipleChoice.blpT_strict
#print axioms Hansen.MultipleChoice.blpT_nonexpansive
#print axioms Hansen.MultipleChoice.blp_unique
#print axioms Hansen.MultipleChoice.blp_edelstein
#print axioms Hansen.MultipleChoice.blp_iterate_tendsto
#print axioms Hansen.MultipleChoice.exercise_26_1
#print axioms Hansen.MultipleChoice.exercise_26_2
#print axioms Hansen.MultipleChoice.exercise_26_3
#print axioms Hansen.MultipleChoice.exercise_26_4
#print axioms Hansen.MultipleChoice.exercise_26_5
#print axioms Hansen.MultipleChoice.exercise_26_6
#print axioms Hansen.MultipleChoice.exercise_26_7
#print axioms Hansen.MultipleChoice.exercise_26_8
#print axioms Hansen.MultipleChoice.exercise_26_9
#print axioms Hansen.MultipleChoice.exercise_26_10_a
#print axioms Hansen.MultipleChoice.exercise_26_10_b
#print axioms Hansen.MultipleChoice.exercise_26_11_a
#print axioms Hansen.MultipleChoice.exercise_26_11_b
