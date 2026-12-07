/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import HANMultipleChoice.Logit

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
