/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.HACConsistency
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance

/-!
# Non-vacuity of the HAC consistency conditions: i.i.d. data

The dependence, moment and summability hypotheses of `hac_consistent` hold for every random
sample (F4's `RandomSample`, i.i.d.) with `E g(X_0) = 0`, `E g_a(X_0)² < ∞` and
`E (g_a g_b)(X_0)² < ∞` (`haci_instance`): the lag products have
`Cov(u_d, u_0) = 0` for `d ≥ 1` (the largest index `d + i` is independent of the other three)
and a variance bounded uniformly in the lag, and `Γ_j = 0` for `j ≥ 1`. Consequently the
Newey–West estimator is consistent for i.i.d. data with growing bandwidth
(`hac_consistent_iid`), which shows `hac_consistent` is not vacuous. Ergodic stationarity of a
random sample is pass 1's `erg_randomSample` (Hansen Theorem 14.4).
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics Matrix
open Miao.StructuralEstimation

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- **Non-vacuity of `hac_consistent`.** For a random sample `X` and measurable `g` with
`E g(X_0) = 0`, `E g_a(X_0)² < ∞` and `E(g_a g_b)(X_0)² < ∞`: the lag products are square
integrable, their autocovariances are bounded by one summable sequence (zero beyond lag `0`),
and `Σ_j |Γ_j(a, b)| < ∞` (`Γ_j = 0` for `j ≥ 1`). -/
theorem haci_instance {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : RandomSample P X) {K : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g)
    (hmean : ∀ a, ∫ ω, g (X 0 ω) a ∂P = 0) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hg4 : ∀ a b, MemLp (fun ω => g (X 0 ω) a * g (X 0 ω) b) 2 P) :
    (∀ i a b, MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P) ∧
      (∃ c : ℕ → ℝ, Summable c ∧ ∀ i a b d, |autocov P (haccU X g i a b) d| ≤ c d) ∧
      ∀ a b, Summable fun j => |gm_autocov P X g j a b| := by
  have hm := hX.measurable
  have hind := hX.indep
  have hst := (erg_randomSample hX).1
  have hga : ∀ a, Measurable fun x : E => g x a := fun a => measurable_pi_iff.1 hg a
  have hgt : ∀ t a, Measurable fun ω => g (X t ω) a := fun t a => (hga a).comp (hm t)
  have hid : ∀ t (φ : E → ℝ), Measurable φ →
      IdentDistrib (fun ω => φ (X t ω)) (fun ω => φ (X 0 ω)) P P :=
    fun t φ hφ => (hX.identDistrib t).comp hφ
  have hLt : ∀ t a, MemLp (fun ω => g (X t ω) a) 2 P := fun t a =>
    (hid t _ (hga a)).memLp_iff.2 (hgL a)
  have hEt : ∀ t a, ∫ ω, g (X t ω) a ∂P = 0 := fun t a =>
    ((hid t _ (hga a)).integral_eq).trans (hmean a)
  have hsq : ∀ t a, Integrable (fun ω => g (X t ω) a ^ 2) P := fun t a =>
    (hLt t a).integrable_sq
  have hsqE : ∀ t a, ∫ ω, g (X t ω) a ^ 2 ∂P = ∫ ω, g (X 0 ω) a ^ 2 ∂P := fun t a =>
    (hid t _ ((hga a).pow_const 2)).integral_eq
  have hpair : ∀ s t, s ≠ t → ∀ (φ ψ : E → ℝ), Measurable φ → Measurable ψ →
      IndepFun (fun ω => φ (X s ω)) (fun ω => ψ (X t ω)) P := fun s t hst φ ψ hφ hψ =>
    (hind.indepFun hst).comp hφ hψ
  -- (i) the lag products are square integrable
  have hu2 : ∀ i a b, MemLp (fun ω => g (X i ω) a * g (X 0 ω) b) 2 P := by
    intro i a b
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      exact hg4 a b
    · have hI := (hpair i 0 (by omega) _ _ ((hga a).pow_const 2)
        ((hga b).pow_const 2)).integrable_mul (hsq i a) (hsq 0 b)
      refine (memLp_two_iff_integrable_sq ((hgt i a).mul (hgt 0 b)).aestronglyMeasurable).2 ?_
      refine hI.congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply]
      ring
  refine ⟨hu2, ?_, fun a b => ?_⟩
  · -- (ii) the dependence condition
    set C0 : ℝ := ∑ a, ∑ b, (Var[fun ω => g (X 0 ω) a * g (X 0 ω) b; P] +
      (∫ ω, g (X 0 ω) a ^ 2 ∂P) * ∫ ω, g (X 0 ω) b ^ 2 ∂P) with hC0
    have hterm : ∀ a b, 0 ≤ Var[fun ω => g (X 0 ω) a * g (X 0 ω) b; P] +
        (∫ ω, g (X 0 ω) a ^ 2 ∂P) * ∫ ω, g (X 0 ω) b ^ 2 ∂P := fun a b =>
      add_nonneg (variance_nonneg _ _)
        (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
    have hle_C0 : ∀ a b, Var[fun ω => g (X 0 ω) a * g (X 0 ω) b; P] +
        (∫ ω, g (X 0 ω) a ^ 2 ∂P) * ∫ ω, g (X 0 ω) b ^ 2 ∂P ≤ C0 := fun a b =>
      (Finset.single_le_sum (f := fun b => Var[fun ω => g (X 0 ω) a * g (X 0 ω) b; P] +
        (∫ ω, g (X 0 ω) a ^ 2 ∂P) * ∫ ω, g (X 0 ω) b ^ 2 ∂P) (fun b _ => hterm a b)
        (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b,
          (Var[fun ω => g (X 0 ω) a * g (X 0 ω) b; P] +
            (∫ ω, g (X 0 ω) a ^ 2 ∂P) * ∫ ω, g (X 0 ω) b ^ 2 ∂P))
          (fun a _ => Finset.sum_nonneg fun b _ => hterm a b) (Finset.mem_univ a))
    refine ⟨fun d => if d = 0 then C0 else 0, ?_, fun i a b d => ?_⟩
    · exact summable_of_ne_finset_zero (s := {0}) fun d hd => by
        simp only [Finset.mem_singleton] at hd
        simp only [hd, ↓reduceIte]
    have hcs := hacc_u_covstat hm hst hg i a b (hu2 i a b)
    have hu0 : haccU X g i a b 0 = fun ω => g (X i ω) a * g (X 0 ω) b := by
      funext ω
      simp [haccU]
    by_cases hd : d = 0
    · subst hd
      simp only [↓reduceIte, autocov]
      rw [covariance_self (hcs.1 0).aemeasurable, abs_of_nonneg (variance_nonneg _ _)]
      refine le_trans ?_ (hle_C0 a b)
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        rw [hu0]
        exact le_add_of_nonneg_right
          (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
      · refine le_add_of_nonneg_of_le (variance_nonneg _ _) ?_
        rw [hu0]
        refine (variance_le_expectation_sq ((hgt i a).mul (hgt 0 b)).aestronglyMeasurable).trans
          (le_of_eq ?_)
        have hind2 := hpair i 0 (by omega) _ _ ((hga a).pow_const 2) ((hga b).pow_const 2)
        simp only [Pi.pow_apply, Pi.mul_apply, mul_pow]
        rw [hind2.integral_fun_mul_eq_mul_integral (hsq i a).aestronglyMeasurable
          (hsq 0 b).aestronglyMeasurable, hsqE i a]
    · simp only [hd, ↓reduceIte]
      rw [abs_eq_zero.2 ?_]
      unfold autocov
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        have hφ : Measurable fun x : E => g x a * g x b := (hga a).mul (hga b)
        have hI := hpair d 0 hd _ _ hφ hφ
        have e1 : haccU X g 0 a b d = fun ω => g (X d ω) a * g (X d ω) b := by
          funext ω; simp [haccU]
        have e0 : haccU X g 0 a b 0 = fun ω => g (X 0 ω) a * g (X 0 ω) b := by
          funext ω; simp [haccU]
        rw [e1, e0]
        refine hI.covariance_eq_zero ?_ (hg4 a b)
        rw [← e1]
        exact hcs.1 d
      · rw [covariance_eq_sub (hcs.1 d) (hcs.1 0)]
        have hmean_d : ∫ ω, haccU X g i a b d ω ∂P = 0 := by
          simp only [haccU]
          rw [(hpair (d + i) d (by omega) _ _ (hga a) (hga b)).integral_fun_mul_eq_mul_integral
            (hgt _ a).aestronglyMeasurable (hgt d b).aestronglyMeasurable, hEt, zero_mul]
        have hS : Disjoint ({d + i} : Finset ℕ) {d, i, 0} := by
          rw [Finset.disjoint_singleton_left]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have hT := hind.indepFun_finset {d + i} {d, i, 0} hS hm
        set φ₁ : (({d + i} : Finset ℕ) → E) → ℝ :=
          fun v => g (v ⟨d + i, Finset.mem_singleton_self _⟩) a with hφ₁
        set φ₂ : (({d, i, 0} : Finset ℕ) → E) → ℝ := fun v =>
          g (v ⟨d, by simp⟩) b * (g (v ⟨i, by simp⟩) a * g (v ⟨0, by simp⟩) b) with hφ₂
        have hm₁ : Measurable φ₁ := (hga a).comp (measurable_pi_apply _)
        have hm₂ : Measurable φ₂ := ((hga b).comp (measurable_pi_apply _)).mul
          (((hga a).comp (measurable_pi_apply _)).mul ((hga b).comp (measurable_pi_apply _)))
        have hI := hT.comp hm₁ hm₂
        have hprod : ∫ ω, (haccU X g i a b d * haccU X g i a b 0) ω ∂P = 0 := by
          have e : haccU X g i a b d * haccU X g i a b 0 =
              (φ₁ ∘ fun ω (j : ({d + i} : Finset ℕ)) => X j ω) *
                (φ₂ ∘ fun ω (j : ({d, i, 0} : Finset ℕ)) => X j ω) := by
            funext ω
            simp only [Pi.mul_apply, Function.comp_apply, haccU, hφ₁, hφ₂, zero_add]
            ring
          rw [e, hI.integral_mul_eq_mul_integral
            (hm₁.comp (measurable_pi_iff.2 fun j => hm j)).aestronglyMeasurable
            (hm₂.comp (measurable_pi_iff.2 fun j => hm j)).aestronglyMeasurable]
          have h1 : ∫ ω, (φ₁ ∘ fun ω (j : ({d + i} : Finset ℕ)) => X j ω) ω ∂P = 0 := by
            simp only [Function.comp_apply, hφ₁]
            exact hEt (d + i) a
          rw [h1, zero_mul]
        rw [hprod, hmean_d, zero_mul, sub_zero]
  · -- (iii) the autocovariances vanish beyond lag 0
    refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    simp only [Finset.mem_singleton] at hj
    simp only [gm_autocov, Matrix.of_apply, abs_eq_zero]
    rw [(hpair j 0 hj _ _ (hga a) (hga b)).integral_fun_mul_eq_mul_integral
      (hgt j a).aestronglyMeasurable (hgt 0 b).aestronglyMeasurable, hEt, zero_mul]

/-- The Newey–West estimator is consistent for i.i.d. data (`hac_consistent` applied through
`haci_instance`): with `E g(X_0) = 0`, the moment conditions, `q(n) → ∞`, `q(n)²/n → 0` and
`q(n) Σ_c |θ̂_{n,c}| →p 0`, `Ŝ →p S = E(g_t g_t')`. The hypotheses of `hac_consistent` are
therefore jointly satisfiable. -/
theorem hac_consistent_iid {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : RandomSample P X) {K L : ℕ} {g : E → Fin K → ℝ} (hg : Measurable g)
    (hmean : ∀ a, ∫ ω, g (X 0 ω) a ∂P = 0) (hgL : ∀ a, MemLp (fun ω => g (X 0 ω) a) 2 P)
    (hg4 : ∀ a b, MemLp (fun ω => g (X 0 ω) a * g (X 0 ω) b) 2 P)
    {A : E → Matrix (Fin K) (Fin L) ℝ} (hA : Measurable A)
    (hAL : ∀ a c, MemLp (fun ω => A (X 0 ω) a c) 2 P)
    {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (hq2 : Tendsto (fun n => q n ^ 2 / n) atTop (𝓝 0))
    {θ : ℕ → Ω → Fin L → ℝ} (hqθ : TendstoInMeasure P (fun n ω => q n * saL1 (θ n ω)) atTop 0) :
    PlimMat P (fun n ω => hacEst hacBartlett (q n) (saResid g A X θ n · ω) n) (hacLRV P X g) := by
  obtain ⟨hu2, ⟨c, hc, hcum⟩, hsum⟩ := haci_instance hX hg hmean hgL hg4
  obtain ⟨hst, herg⟩ := erg_randomSample hX
  exact hac_consistent_bartlett hX.measurable hst herg hg hA hgL hAL hu2 hc hcum hsum hq hq2 hqθ

end Econometrics.ErgodicStationary
