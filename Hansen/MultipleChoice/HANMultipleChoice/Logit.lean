/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import AKMMSovereignDefault.GumbelProduct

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
