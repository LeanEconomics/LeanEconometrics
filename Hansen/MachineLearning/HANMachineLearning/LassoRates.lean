/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMachineLearning.Lasso
import EMFInequalities.Probability
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Asymptotic theory for the Lasso: the oracle inequality (Hansen, §§29.11–29.12)

Hansen, *Econometrics* (2022), §29.11, pp. 934–937 ((29.11)–(29.17), Assumption 29.1,
Theorem 29.3), the proof of Theorem 29.3, pp. 951–953 ((29.29)–(29.34)), and §29.12, p. 937
(Assumption 29.2).

**Setting.** Conditionally on the regressors: a fixed `n × p` matrix `X` with standardised
columns `n⁻¹X_j'X_j = 1`, `Y = Xβ + e`, `Qₙ = n⁻¹X'X`, the support `S = {j : β_j ≠ 0}`
(`lassoSupp`, `|S| = ‖β‖₀`), the cone `B = {b : ‖b_{Sᶜ}‖₁ ≤ 3‖b_S‖₁}` (`LassoCone`) and the
restricted eigenvalue condition (29.13) `b'Qₙb ≥ c²b'b` on `B` (`RECondition`). The errors are
independent with `e_i ~ N(0, σ²(X_i))`, `σ²(X_i) ≤ σ̄²` (more generally sub-Gaussian).

Proved:
* the deterministic part, for any Lasso estimator on the event `‖X'e‖∞ ≤ λ/4` (29.31):
  the basic inequality (29.32), the cone condition `β̂ − β ∈ B`, and with Assumption 29.1 the
  bounds (29.33)–(29.34) on `‖β̂ − β‖₂`, the regression fit `(β̂ − β)'Qₙ(β̂ − β)` and
  `‖β̂ − β‖₁` (`eq_29_32`, `rates_cone`, `rates_bounds`);
* with `λ = C(n log p)^{1/2}` (29.14), the rates (29.15)–(29.17) with Hansen's constants
  `D = 9C²/4c²`, `6C/c²`, `3C/2c²` (`theorem_29_3_det`);
* the maximal inequality (29.29)–(29.30): Gaussian (indeed sub-Gaussian) tails and Boole's
  inequality (F2 `eq_B_24`) give `P[‖n⁻¹X'e‖∞ > λ/4n] ≤ 2p·exp(−λ²/(32nσ̄²)) =
  2p^{1 − C²/32σ̄²}`; Hansen prints the exponent `λ²/16nV_nj` (`eq_29_29`, `eq_29_30`,
  `eq_29_30_power`, `eq_29_30_printed_exponent`);
* **Theorem 29.3**: with probability at least `1 − 2p^{1 − C²/32σ̄²}`, which is arbitrarily close
  to one for `C` large since `p > 1`, the three bounds hold (`theorem_29_3`,
  `theorem_29_3_prob_small`); non-vacuity of all hypotheses (`theorem_29_3_instance`);
* Assumption 29.1: `λ_min(Qₙ) ≥ c²` suffices (`rates_rec_of_eigen`);
* §29.12: with `Qₙ = Iₚ` and all coefficients equal to `δ > 0`, the best `K`-sparse
  approximation error is `r_K = δ` for every `K < p` (`rates_approx_constant`).

Approximate-sparsity rates (Belloni, Chen, Chernozhukov and Hansen, 2012) are cited by Hansen
without proof and are not formalised.
-/

namespace Hansen.MachineLearning

open Matrix Finset MeasureTheory ProbabilityTheory Hayashi.FiniteSampleOLS
  Econometrics.MatrixAlgebra Real
open scoped NNReal

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hansen, p. 935: the support `S = {j : β_j ≠ 0}` of `β` (the partition `β = (β₀, β₁)`). -/
noncomputable def lassoSupp (β : k → ℝ) : Finset k := by
  classical exact univ.filter fun j => β j ≠ 0

omit [DecidableEq k] in
/-- `|S| = ‖β‖₀`. -/
theorem rates_card_supp (β : k → ℝ) : ((lassoSupp β).card : ℝ) = l0Norm β := rfl

omit [DecidableEq k] in
/-- Off the support the coefficients vanish. -/
theorem rates_supp_compl [DecidableEq k] {β : k → ℝ} {j : k} (hj : j ∈ (lassoSupp β)ᶜ) :
    β j = 0 := by
  classical
  simp only [lassoSupp, mem_compl, mem_filter, mem_univ, true_and, not_not] at hj
  convert hj

/-- Hansen, p. 935: the cone `B = {b : ‖b₀‖₁ ≤ 3‖b₁‖₁}`, `b₁` the coordinates in `S`. -/
def LassoCone (S : Finset k) (b : k → ℝ) : Prop :=
  ∑ j ∈ Sᶜ, |b j| ≤ 3 * ∑ j ∈ S, |b j|

/-- **Assumption 29.1** (Hansen, (29.13), p. 935), the restricted eigenvalue condition for the
given regressors: `b'Qₙb ≥ c²b'b` for every `b` in the cone `B`, with `Qₙ = n⁻¹X'X`. -/
structure RECondition (X : Matrix n k ℝ) (S : Finset k) (c2 : ℝ) : Prop where
  pos : 0 < c2
  bound : ∀ b, LassoCone S b → c2 * (b ⬝ᵥ b) ≤ (Fintype.card n : ℝ)⁻¹ * ((X *ᵥ b) ⬝ᵥ (X *ᵥ b))

/-- Hansen, p. 935: if `λ_min(Qₙ) ≥ c² > 0` (possible when `p ≤ n`), Assumption 29.1 holds for
every support. -/
theorem rates_rec_of_eigen (X : Matrix n k ℝ) (S : Finset k) {c2 : ℝ} (hc : 0 < c2)
    (h : ∀ b, c2 * (b ⬝ᵥ b) ≤ (Fintype.card n : ℝ)⁻¹ * ((X *ᵥ b) ⬝ᵥ (X *ᵥ b))) :
    RECondition X S c2 :=
  ⟨hc, fun b _ => h b⟩

/-- Non-vacuity of Assumption 29.1 with standardised regressors: for `n = p` and
`X = n^{1/2}Iₙ`, `n⁻¹X_j'X_j = 1` and `b'Qₙb = b'b`, so the condition holds with `c² = 1` for
every support. -/
theorem rates_rec_instance [Nonempty k] (S : Finset k) :
    let X : Matrix k k ℝ := Real.sqrt (Fintype.card k) • 1
    (∀ j, ∑ i, X i j ^ 2 = Fintype.card k) ∧ RECondition X S 1 := by
  intro X
  have hc : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card k) ^ 2 = Fintype.card k := Real.sq_sqrt hc.le
  refine ⟨fun j => ?_, rates_rec_of_eigen X S one_pos fun b => ?_⟩
  · rw [sum_eq_single j]
    · simp [X, hs]
    · intro i _ hij; simp [X, one_apply, hij]
    · simp
  · have : (X *ᵥ b) ⬝ᵥ (X *ᵥ b) = Fintype.card k * (b ⬝ᵥ b) := by
      simp only [X, smul_mulVec, one_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [← mul_assoc, ← sq, hs]
    rw [this, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- Hansen, (29.32), p. 952: on the event `‖X'e‖∞ ≤ λ/4` (29.31), any Lasso estimator
satisfies, with `δ = β̂ − β`, `δ'X'Xδ + (λ/2)‖δ_{Sᶜ}‖₁ ≤ (3λ/2)‖δ_S‖₁` (Hansen's form divided
by `n`: `Rₙ + (λ/2n)‖β̂₀ − β₀‖₁ ≤ (3λ/2n)‖β̂₁ − β₁‖₁`). -/
theorem eq_29_32 (X : Matrix n k ℝ) (β : k → ℝ) (e : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {βh : k → ℝ} (hβh : IsLasso X (X *ᵥ β + e) lam βh) (hev : ∀ j, |(Xᵀ *ᵥ e) j| ≤ lam / 4) :
    (X *ᵥ (βh - β)) ⬝ᵥ (X *ᵥ (βh - β)) + lam / 2 * ∑ j ∈ (lassoSupp β)ᶜ, |(βh - β) j| ≤
      3 * lam / 2 * ∑ j ∈ lassoSupp β, |(βh - β) j| := by
  set S := lassoSupp β
  set δ := βh - β with hδ
  have h := hβh β
  simp only [lassoSSE] at h
  have hres : X *ᵥ β + e - X *ᵥ β = e := by abel
  have hs0 : ssr X (X *ᵥ β + e) β = e ⬝ᵥ e := by rw [ssr, hres]
  have hs1 : ssr X (X *ᵥ β + e) βh = e ⬝ᵥ e - 2 * ((Xᵀ *ᵥ e) ⬝ᵥ δ) + (X *ᵥ δ) ⬝ᵥ (X *ᵥ δ) := by
    have := lasso_ssr_add X (X *ᵥ β + e) β δ
    rw [add_sub_cancel, hres] at this
    rw [this, hs0]
  rw [hs0, hs1] at h
  -- Hölder (29.2) and the event (29.31)
  have hnorm : ‖Xᵀ *ᵥ e‖ ≤ lam / 4 :=
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => by simpa using hev j
  have hhold : (Xᵀ *ᵥ e) ⬝ᵥ δ ≤ lam / 4 * l1Norm δ := by
    have := eq_29_2 δ (Xᵀ *ᵥ e)
    rw [dotProduct_comm] at this
    calc (Xᵀ *ᵥ e) ⬝ᵥ δ ≤ |(Xᵀ *ᵥ e) ⬝ᵥ δ| := le_abs_self _
      _ ≤ l1Norm δ * ‖Xᵀ *ᵥ e‖ := this
      _ ≤ l1Norm δ * (lam / 4) := mul_le_mul_of_nonneg_left hnorm (norms_l1Norm_nonneg δ)
      _ = lam / 4 * l1Norm δ := mul_comm _ _
  -- additivity of the 1-norm and `β₀ = 0`
  have hβh1 : l1Norm βh = ∑ j ∈ S, |βh j| + ∑ j ∈ Sᶜ, |δ j| := by
    rw [norms_l1_split βh S]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    simp [hδ, rates_supp_compl hj]
  have hβ1 : l1Norm β = ∑ j ∈ S, |β j| := by
    rw [norms_l1_split β S, add_eq_left]
    exact sum_eq_zero fun j hj => by simp [rates_supp_compl hj]
  have hδ1 : l1Norm δ = ∑ j ∈ S, |δ j| + ∑ j ∈ Sᶜ, |δ j| := norms_l1_split δ S
  have htri : ∑ j ∈ S, |β j| - ∑ j ∈ S, |βh j| ≤ ∑ j ∈ S, |δ j| := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    have := abs_sub_abs_le_abs_sub (β j) (βh j)
    rw [abs_sub_comm] at this
    simpa [hδ] using this
  have hlt := mul_le_mul_of_nonneg_left htri hlam
  nlinarith

/-- Hansen, p. 952: on the event (29.31) the Lasso error lies in the cone, `β̂ − β ∈ B`. -/
theorem rates_cone (X : Matrix n k ℝ) (β : k → ℝ) (e : n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {βh : k → ℝ} (hβh : IsLasso X (X *ᵥ β + e) lam βh) (hev : ∀ j, |(Xᵀ *ᵥ e) j| ≤ lam / 4) :
    LassoCone (lassoSupp β) (βh - β) := by
  have h := eq_29_32 X β e hlam.le hβh hev
  have hq : 0 ≤ (X *ᵥ (βh - β)) ⬝ᵥ (X *ᵥ (βh - β)) := by
    simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((X *ᵥ (βh - β)) i)
  unfold LassoCone
  nlinarith

/-- Hansen, (29.33)–(29.34) and the end of the proof of Theorem 29.3, pp. 952–953: on the event
(29.31) and under Assumption 29.1, with `s = ‖β‖₀` and `δ = β̂ − β`,
`‖δ‖₂ ≤ 3λs^{1/2}/(2c²n)`, `δ'Qₙδ ≤ 9λ²s/(4c²n²)` and `‖δ‖₁ ≤ 6λs/(c²n)`. -/
theorem rates_bounds (X : Matrix n k ℝ) (β : k → ℝ) (e : n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {βh : k → ℝ} (hβh : IsLasso X (X *ᵥ β + e) lam βh) (hev : ∀ j, |(Xᵀ *ᵥ e) j| ≤ lam / 4)
    {c2 : ℝ} (hREC : RECondition X (lassoSupp β) c2) (hn : 0 < Fintype.card n) :
    vnorm (βh - β) ≤ 3 * lam * Real.sqrt (l0Norm β) / (2 * c2 * Fintype.card n) ∧
      (Fintype.card n : ℝ)⁻¹ * ((X *ᵥ (βh - β)) ⬝ᵥ (X *ᵥ (βh - β))) ≤
        9 * lam ^ 2 * l0Norm β / (4 * c2 * (Fintype.card n : ℝ) ^ 2) ∧
      l1Norm (βh - β) ≤ 6 * lam * l0Norm β / (c2 * Fintype.card n) := by
  have h32 := eq_29_32 X β e hlam.le hβh hev
  have hcone := rates_cone X β e hlam hβh hev
  have hrec := hREC.bound (βh - β) hcone
  set S := lassoSupp β
  set δ := βh - β
  set N : ℝ := (Fintype.card n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hc := hREC.pos
  set v := vnorm δ
  set q := (X *ᵥ δ) ⬝ᵥ (X *ᵥ δ)
  set A := ∑ j ∈ S, |δ j|
  set r := Real.sqrt (l0Norm β)
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = l0Norm β := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = δ ⬝ᵥ δ := Real.sq_sqrt (by
    simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg (δ i))
  have hA : A ≤ r * v := by
    have := norms_l1_on_le δ S
    rwa [rates_card_supp] at this
  have hAc : 0 ≤ ∑ j ∈ Sᶜ, |δ j| := sum_nonneg fun j _ => abs_nonneg _
  have hq : q ≤ 3 * lam / 2 * A := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ lam / 2) hAc
    linarith
  -- `c²n‖δ‖² ≤ δ'X'Xδ ≤ (3λ/2)s^{1/2}‖δ‖`
  have hkey : c2 * N * v ^ 2 ≤ 3 * lam / 2 * r * v := by
    have h1 : N * (c2 * (δ ⬝ᵥ δ)) ≤ q := (le_inv_mul_iff₀ hN).mp hrec
    rw [← hv2] at h1
    nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 3 * lam / 2)]
  have hv : v ≤ 3 * lam * r / (2 * c2 * N) := by
    rw [le_div_iff₀ (by positivity)]
    rcases hv0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; positivity
    · nlinarith
  refine ⟨hv, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hN]
    calc q ≤ 3 * lam / 2 * A := hq
      _ ≤ 3 * lam / 2 * (r * v) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ ≤ 3 * lam / 2 * (r * (3 * lam * r / (2 * c2 * N))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hr0) (by positivity)
      _ = N * (9 * lam ^ 2 * l0Norm β / (4 * c2 * N ^ 2)) := by
          rw [← hr2]; field_simp; ring
  · have hδ1 : l1Norm δ = A + ∑ j ∈ Sᶜ, |δ j| := norms_l1_split δ S
    have hc3 : ∑ j ∈ Sᶜ, |δ j| ≤ 3 * A := hcone
    calc l1Norm δ ≤ 4 * A := by linarith
      _ ≤ 4 * (r * v) := by linarith
      _ ≤ 4 * (r * (3 * lam * r / (2 * c2 * N))) := by
          have := mul_le_mul_of_nonneg_left hv hr0; linarith
      _ = 6 * lam * l0Norm β / (c2 * N) := by rw [← hr2]; field_simp; ring

/-- `(n log p)^{1/2}/n = (log p/n)^{1/2}`. -/
theorem rates_sqrt_div {N : ℝ} (L : ℝ) (hN : 0 < N) :
    Real.sqrt (N * L) / N = Real.sqrt (L / N) := by
  rw [Real.sqrt_div' L hN.le, Real.sqrt_mul hN.le]
  have h := Real.sq_sqrt hN.le
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  field_simp
  rw [h]
  ring

/-- **Theorem 29.3**, deterministic part (Hansen, (29.15)–(29.17), pp. 936, 952–953): with
`λ = C(n log p)^{1/2}` (29.14), `C > 0`, `p > 1`, on the event `‖X'e‖∞ ≤ λ/4` and under
Assumption 29.1, `(β̂ − β)'Qₙ(β̂ − β) ≤ D‖β‖₀ log p/n` with `D = 9C²/4c²`,
`‖β̂ − β‖₁ ≤ D‖β‖₀(log p/n)^{1/2}` with `D = 6C/c²`, and
`‖β̂ − β‖₂ ≤ D‖β‖₀^{1/2}(log p/n)^{1/2}` with `D = 3C/2c²`. -/
theorem theorem_29_3_det (X : Matrix n k ℝ) (β : k → ℝ) (e : n → ℝ) {C : ℝ} (hC : 0 < C)
    (hp : 1 < Fintype.card k) (hn : 0 < Fintype.card n) {βh : k → ℝ}
    (hβh : IsLasso X (X *ᵥ β + e) (C * Real.sqrt (Fintype.card n * Real.log (Fintype.card k)))
      βh)
    (hev : ∀ j, |(Xᵀ *ᵥ e) j| ≤
      C * Real.sqrt (Fintype.card n * Real.log (Fintype.card k)) / 4)
    {c2 : ℝ} (hREC : RECondition X (lassoSupp β) c2) :
    (Fintype.card n : ℝ)⁻¹ * ((X *ᵥ (βh - β)) ⬝ᵥ (X *ᵥ (βh - β))) ≤
        9 * C ^ 2 / (4 * c2) * l0Norm β * Real.log (Fintype.card k) / Fintype.card n ∧
      l1Norm (βh - β) ≤
        6 * C / c2 * l0Norm β * Real.sqrt (Real.log (Fintype.card k) / Fintype.card n) ∧
      vnorm (βh - β) ≤ 3 * C / (2 * c2) * Real.sqrt (l0Norm β) *
        Real.sqrt (Real.log (Fintype.card k) / Fintype.card n) := by
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  set L := Real.log (Fintype.card k)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hp)
  have hc := hREC.pos
  have hNL : 0 ≤ N * L := by positivity
  have hlam : 0 < C * Real.sqrt (N * L) := mul_pos hC (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨h1, h2, h3⟩ := rates_bounds X β e hlam hβh hev hREC hn
  have hsq : Real.sqrt (N * L) ^ 2 = N * L := Real.sq_sqrt hNL
  have hsd := rates_sqrt_div L hN
  refine ⟨h2.trans_eq ?_, h3.trans_eq ?_, h1.trans_eq ?_⟩
  · rw [mul_pow, hsq]; field_simp; rw [hNdef]; ring
  · rw [← hsd]; field_simp; rw [hNdef]; ring
  · rw [← hsd]; field_simp; rw [hNdef]; ring

omit [DecidableEq k] in
/-- A sub-Gaussian parameter can be enlarged. -/
theorem rates_subgaussian_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {c c' : ℝ≥0} (h : HasSubgaussianMGF Z c P) (hc : c ≤ c') : HasSubgaussianMGF Z c' P := by
  refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
  have : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have := mul_le_mul_of_nonneg_right this (sq_nonneg t)
  linarith

omit [DecidableEq k] in
/-- A centred Gaussian `N(0, v)` is sub-Gaussian with parameter `v` (its moment generating
function is `exp(vt²/2)`). -/
theorem rates_gaussian_subgaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ≥0} (h : HasLaw Z (gaussianReal 0 v) P) :
    HasSubgaussianMGF Z v P where
  integrable_exp_mul t := by
    refine Integrable.of_integral_ne_zero ?_
    have : mgf Z P t = ∫ ω, Real.exp (t * Z ω) ∂P := rfl
    rw [← this, mgf_gaussianReal h]
    exact (Real.exp_pos _).ne'
  mgf_le t := by rw [mgf_gaussianReal h]; simp

omit [DecidableEq k] in
/-- Hansen, (B.39) as used in (29.29), for sub-Gaussian variables: `P[|Z| > t] ≤ 2exp(−t²/2c)`. -/
theorem rates_tail_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF Z c P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |Z ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * c)) := by
  have hsub : {ω | t < |Z ω|} ⊆ {ω | t ≤ Z ω} ∪ {ω | t ≤ (-Z) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
    rcases lt_abs.mp hω with h1 | h1
    · left; linarith
    · right; linarith
  calc P.real {ω | t < |Z ω|} ≤ P.real ({ω | t ≤ Z ω} ∪ {ω | t ≤ (-Z) ω}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ P.real {ω | t ≤ Z ω} + P.real {ω | t ≤ (-Z) ω} := Econometrics.Inequalities.eq_B_24 _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * c)) + Real.exp (-t ^ 2 / (2 * c)) :=
        add_le_add (h.measure_ge_le ht) (h.neg.measure_ge_le ht)
    _ = 2 * Real.exp (-t ^ 2 / (2 * c)) := by ring

omit [Fintype k] [DecidableEq k] in
/-- With independent sub-Gaussian errors `e_i` (parameters `s_i`), the score `X_j'e` is
sub-Gaussian with parameter `Σᵢ X_{ij}²s_i = nV_{nj}` (Hansen, p. 951). -/
theorem rates_column_subgaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Matrix n k ℝ) {e : Ω → n → ℝ} (hind : iIndepFun (fun i ω => e ω i) P)
    {s : n → ℝ≥0} (hs : ∀ i, HasSubgaussianMGF (fun ω => e ω i) (s i) P) (j : k) :
    HasSubgaussianMGF (fun ω => (Xᵀ *ᵥ e ω) j)
      (∑ i, ⟨X i j ^ 2, sq_nonneg _⟩ * s i) P := by
  have hind' : iIndepFun (fun i ω => X i j * e ω i) P :=
    hind.comp (fun i x => X i j * x) fun i => measurable_const.mul measurable_id
  have h := HasSubgaussianMGF.sum_of_iIndepFun hind' (s := univ)
    (c := fun i => ⟨X i j ^ 2, sq_nonneg _⟩ * s i) fun i _ => (hs i).const_mul (X i j)
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp [mulVec, dotProduct, transpose_apply]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, (29.29), p. 951: for each regressor, `P[|X_j'e| > t] ≤ 2exp(−t²/(2nV_{nj}))`, with
`nV_{nj} = Σᵢ X_{ji}²σ²(X_i)` (equivalently `P[|(nV_{nj})^{−1/2}X_j'e| > x] ≤ 2exp(−x²/2)`). -/
theorem eq_29_29 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Matrix n k ℝ) {e : Ω → n → ℝ} (hind : iIndepFun (fun i ω => e ω i) P)
    {s : n → ℝ≥0} (hs : ∀ i, HasSubgaussianMGF (fun ω => e ω i) (s i) P) (j : k) {t : ℝ}
    (ht : 0 ≤ t) :
    P.real {ω | t < |(Xᵀ *ᵥ e ω) j|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i, X i j ^ 2 * (s i : ℝ))) := by
  have h := rates_tail_abs (rates_column_subgaussian X hind hs j) ht
  convert h using 4
  push_cast
  rfl

omit [DecidableEq k] in
/-- Hansen, (29.30), p. 951, by Boole's inequality: with standardised regressors
(`Σᵢ X_{ij}² = n`) and `σ²(X_i) ≤ σ̄²`, `P[‖X'e‖∞ > t] ≤ 2p·exp(−t²/(2nσ̄²))`. -/
theorem eq_29_30 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Matrix n k ℝ) (hstd : ∀ j, ∑ i, X i j ^ 2 = Fintype.card n) {e : Ω → n → ℝ}
    (hind : iIndepFun (fun i ω => e ω i) P) {s : n → ℝ≥0}
    (hs : ∀ i, HasSubgaussianMGF (fun ω => e ω i) (s i) P) {σ2 : ℝ≥0} (hσ : ∀ i, s i ≤ σ2)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∃ j, t < |(Xᵀ *ᵥ e ω) j|} ≤
      2 * Fintype.card k * Real.exp (-t ^ 2 / (2 * (Fintype.card n * σ2))) := by
  have hset : {ω | ∃ j, t < |(Xᵀ *ᵥ e ω) j|} = ⋃ j, {ω | t < |(Xᵀ *ᵥ e ω) j|} := by
    ext ω; simp
  have hj : ∀ j, P.real {ω | t < |(Xᵀ *ᵥ e ω) j|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (Fintype.card n * σ2))) := by
    intro j
    have hle : (∑ i, ⟨X i j ^ 2, sq_nonneg _⟩ * s i : ℝ≥0) ≤ (Fintype.card n : ℝ≥0) * σ2 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      calc ∑ i, X i j ^ 2 * (s i : ℝ) ≤ ∑ i, X i j ^ 2 * (σ2 : ℝ) :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hσ i)
              (sq_nonneg _)
        _ = Fintype.card n * σ2 := by rw [← sum_mul, hstd]
    have h := rates_tail_abs
      (rates_subgaussian_mono (rates_column_subgaussian X hind hs j) hle) ht
    convert h using 4
    push_cast
    ring
  rw [hset]
  calc P.real (⋃ j, {ω | t < |(Xᵀ *ᵥ e ω) j|}) ≤ ∑ j, P.real {ω | t < |(Xᵀ *ᵥ e ω) j|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : k, 2 * Real.exp (-t ^ 2 / (2 * (Fintype.card n * σ2))) := sum_le_sum fun j _ => hj j
    _ = 2 * Fintype.card k * Real.exp (-t ^ 2 / (2 * (Fintype.card n * σ2))) := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- Hansen, (29.30), p. 951, with `t = λ/4`, `λ = C(n log p)^{1/2}`:
`2p·exp(−λ²/(32nσ̄²)) = 2p^{1 − C²/32σ̄²}` (`p > 1`, `σ̄² > 0`). -/
theorem eq_29_30_power {N p σ2 C : ℝ} (hN : 0 < N) (hp : 1 < p) (hσ : 0 < σ2) :
    2 * p * Real.exp (-(C * Real.sqrt (N * Real.log p) / 4) ^ 2 / (2 * (N * σ2))) =
      2 * p ^ (1 - C ^ 2 / (32 * σ2)) := by
  have hp0 : 0 < p := by linarith
  have hL : 0 ≤ Real.log p := (Real.log_pos hp).le
  have hsq : Real.sqrt (N * Real.log p) ^ 2 = N * Real.log p := Real.sq_sqrt (by positivity)
  have e1 : -(C * Real.sqrt (N * Real.log p) / 4) ^ 2 / (2 * (N * σ2)) =
      -(C ^ 2 / (32 * σ2)) * Real.log p := by
    rw [div_pow, mul_pow, hsq]; field_simp; ring
  rw [e1, Real.rpow_def_of_pos hp0, mul_assoc, ← Real.exp_log hp0]
  rw [Real.log_exp, ← Real.exp_add]
  congr 2
  ring

/-- Hansen, (29.30), p. 951, printed exponent: the Gaussian tail `2exp(−x²/2)` at
`x = λ/(4(nV)^{1/2})` is `2exp(−λ²/(32nV))`, not `2exp(−λ²/(16nV))` as printed (so the bound
is `2p^{1 − C²/32σ̄²}`, not `2p^{1 − C²/16σ̄²}`; the conclusion of Theorem 29.3 is
unaffected since `C` is taken large). -/
theorem eq_29_30_printed_exponent {lam w : ℝ} (hlam : lam ≠ 0) (hw : 0 < w) :
    (lam / (4 * Real.sqrt w)) ^ 2 / 2 = lam ^ 2 / (32 * w) ∧
      lam ^ 2 / (32 * w) ≠ lam ^ 2 / (16 * w) := by
  have hs : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
  refine ⟨by rw [div_pow, mul_pow, hs]; ring, fun h => ?_⟩
  have h2 : 0 < lam ^ 2 := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  nlinarith

/-- **Theorem 29.3** (Hansen, p. 936): with standardised regressors, `p > 1`, Assumption 29.1,
independent errors `e_i ~ N(0, σ²(X_i))` with `σ²(X_i) ≤ σ̄²`, and `λ = C(n log p)^{1/2}`,
every Lasso estimator satisfies the bounds (29.15)–(29.17) with
`D = 9C²/4c², 6C/c², 3C/2c²` with probability at least `1 − 2p^{1 − C²/32σ̄²}` (Hansen's
(29.30) prints `16` for `32`); by `theorem_29_3_prob_small` this is arbitrarily close to one
for `C` large. -/
theorem theorem_29_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Matrix n k ℝ) (hstd : ∀ j, ∑ i, X i j ^ 2 = Fintype.card n)
    (hp : 1 < Fintype.card k) (hn : 0 < Fintype.card n) (β : k → ℝ) {c2 : ℝ}
    (hREC : RECondition X (lassoSupp β) c2) {σ2 : ℝ≥0} (hσ : 0 < σ2) {s : n → ℝ≥0}
    (hs : ∀ i, s i ≤ σ2) {e : Ω → n → ℝ} (hind : iIndepFun (fun i ω => e ω i) P)
    (hgauss : ∀ i, HasLaw (fun ω => e ω i) (gaussianReal 0 (s i)) P) {C : ℝ} (hC : 0 < C)
    (βh : Ω → k → ℝ) (hβh : ∀ ω, IsLasso X (X *ᵥ β + e ω)
      (C * Real.sqrt (Fintype.card n * Real.log (Fintype.card k))) (βh ω)) :
    1 - 2 * (Fintype.card k : ℝ) ^ (1 - C ^ 2 / (32 * σ2)) ≤ P.real {ω |
      (Fintype.card n : ℝ)⁻¹ * ((X *ᵥ (βh ω - β)) ⬝ᵥ (X *ᵥ (βh ω - β))) ≤
          9 * C ^ 2 / (4 * c2) * l0Norm β * Real.log (Fintype.card k) / Fintype.card n ∧
        l1Norm (βh ω - β) ≤
          6 * C / c2 * l0Norm β * Real.sqrt (Real.log (Fintype.card k) / Fintype.card n) ∧
        vnorm (βh ω - β) ≤ 3 * C / (2 * c2) * Real.sqrt (l0Norm β) *
          Real.sqrt (Real.log (Fintype.card k) / Fintype.card n)} := by
  set t := C * Real.sqrt (Fintype.card n * Real.log (Fintype.card k)) / 4
  have ht : 0 ≤ t := by positivity
  set good := {ω | ∀ j, |(Xᵀ *ᵥ e ω) j| ≤ t}
  set bad := {ω | ∃ j, t < |(Xᵀ *ᵥ e ω) j|}
  have hsub : ∀ i, HasSubgaussianMGF (fun ω => e ω i) (s i) P :=
    fun i => rates_gaussian_subgaussian (hgauss i)
  have hbad : P.real bad ≤ 2 * (Fintype.card k : ℝ) ^ (1 - C ^ 2 / (32 * σ2)) := by
    have h := eq_29_30 X hstd hind hsub hs ht
    rw [eq_29_30_power (Nat.cast_pos.mpr hn) (by exact_mod_cast hp)
      (by exact_mod_cast hσ)] at h
    exact h
  have hcover : good ∪ bad = Set.univ := by
    ext ω
    simp only [good, bad, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h : ∀ j, |(Xᵀ *ᵥ e ω) j| ≤ t
    · exact Or.inl h
    · push Not at h
      exact Or.inr h
  have h1 : (1 : ℝ) ≤ P.real good + P.real bad := by
    have := Econometrics.Inequalities.eq_B_24 (μ := P) good bad
    rwa [hcover, probReal_univ] at this
  have hgood : good ⊆ {ω |
      (Fintype.card n : ℝ)⁻¹ * ((X *ᵥ (βh ω - β)) ⬝ᵥ (X *ᵥ (βh ω - β))) ≤
          9 * C ^ 2 / (4 * c2) * l0Norm β * Real.log (Fintype.card k) / Fintype.card n ∧
        l1Norm (βh ω - β) ≤
          6 * C / c2 * l0Norm β * Real.sqrt (Real.log (Fintype.card k) / Fintype.card n) ∧
        vnorm (βh ω - β) ≤ 3 * C / (2 * c2) * Real.sqrt (l0Norm β) *
          Real.sqrt (Real.log (Fintype.card k) / Fintype.card n)} :=
    fun ω hω => theorem_29_3_det X β (e ω) hC hp hn (hβh ω) hω hREC
  have h2 := measureReal_mono (μ := P) hgood (measure_ne_top _ _)
  linarith

/-- Hansen, p. 952: since `p > 1`, `2p^{1 − C²/32σ̄²}` can be made arbitrarily small by taking
`C` large, so Theorem 29.3 holds "with probability arbitrarily close to 1". -/
theorem theorem_29_3_prob_small {p σ2 : ℝ} (hp : 1 < p) (hσ : 0 < σ2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C0 : ℝ, ∀ C, C0 ≤ C → 2 * p ^ (1 - C ^ 2 / (32 * σ2)) ≤ ε := by
  set L := Real.log p
  have hL : 0 < L := Real.log_pos hp
  set M := 1 - Real.log (ε / 2) / L
  refine ⟨Real.sqrt (32 * σ2 * |M|), fun C hC => ?_⟩
  have hC0 : 0 ≤ Real.sqrt (32 * σ2 * |M|) := Real.sqrt_nonneg _
  have hCsq : 32 * σ2 * |M| ≤ C ^ 2 := by
    have := pow_le_pow_left₀ hC0 hC 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hM : M ≤ C ^ 2 / (32 * σ2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [le_abs_self M]
  have hx : L * (1 - C ^ 2 / (32 * σ2)) ≤ Real.log (ε / 2) := by
    have : 1 - C ^ 2 / (32 * σ2) ≤ Real.log (ε / 2) / L := by
      simp only [M] at hM; linarith
    calc L * (1 - C ^ 2 / (32 * σ2)) ≤ L * (Real.log (ε / 2) / L) :=
          mul_le_mul_of_nonneg_left this hL.le
      _ = Real.log (ε / 2) := by field_simp
  rw [Real.rpow_def_of_pos (by linarith)]
  have := Real.exp_le_exp.mpr hx
  rw [Real.exp_log (by positivity)] at this
  linarith

/-- Non-vacuity of the hypotheses of Theorem 29.3: `p = n = 2`, `X = 2^{1/2}I₂` (standardised,
Assumption 29.1 with `c² = 1` for every support), independent `N(0, 1)` errors (the coordinates
of the product Gaussian measure), and a Lasso estimator for every error vector. -/
theorem theorem_29_3_instance :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt (Fintype.card (Fin 2)) • 1
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    let e : (Fin 2 → ℝ) → Fin 2 → ℝ := fun ω i => ω i
    (∀ j, ∑ i, X i j ^ 2 = Fintype.card (Fin 2)) ∧ (∀ β, RECondition X (lassoSupp β) 1) ∧
      1 < Fintype.card (Fin 2) ∧ iIndepFun (fun i ω => e ω i) P ∧
      (∀ i, HasLaw (fun ω => e ω i) (gaussianReal 0 1) P) ∧
      ∀ (β : Fin 2 → ℝ) {lam : ℝ}, 0 < lam →
        ∃ βh : (Fin 2 → ℝ) → Fin 2 → ℝ, ∀ ω, IsLasso X (X *ᵥ β + e ω) lam (βh ω) := by
  intro X P e
  refine ⟨(rates_rec_instance ∅).1, fun β => (rates_rec_instance (lassoSupp β)).2, by simp,
    ?_, fun i => ?_, fun β lam hlam => ?_⟩
  · exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  · exact ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  · exact ⟨fun ω => Classical.choose (lasso_exists X (X *ᵥ β + e ω) hlam),
      fun ω => Classical.choose_spec (lasso_exists X (X *ᵥ β + e ω) hlam)⟩

/-- Hansen, §29.12, p. 937: with `Qₙ = Iₚ` and all coefficients equal to `δ > 0`, the best
`K`-sparse approximation error `r_K = min_{‖b‖₀ = K} ‖Qₙ(β − b)‖∞` equals `δ` for every
`K < p`: it does not decrease with `K`, so Assumption 29.2 (`r_K = O(K^{−s})`) fails when the
regressors cannot be ordered. -/
theorem rates_approx_constant {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : K < Fintype.card k) :
    IsLeast {r | ∃ b : k → ℝ, l0Norm b = K ∧
      r = ‖(1 : Matrix k k ℝ) *ᵥ ((fun _ => δ) - b)‖} δ := by
  classical
  constructor
  · obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (univ : Finset k)) (n := K)
      (by rw [card_univ]; exact hK.le)
    refine ⟨fun j => if j ∈ T then δ else 0, ?_, ?_⟩
    · have : (univ.filter fun j => (if j ∈ T then δ else 0) ≠ 0) = T := by
        ext j; by_cases h : j ∈ T <;> simp [h, hδ.ne']
      simp only [l0Norm]
      convert hT
    · obtain ⟨j0, hj0⟩ : ∃ j, j ∉ T := by
        by_contra hall
        push Not at hall
        have : T = univ := eq_univ_iff_forall.mpr hall
        rw [this, card_univ] at hT
        omega
      rw [one_mulVec]
      refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg hδ.le).2 fun j => ?_)
      · have := norm_le_pi_norm ((fun _ => δ) - fun j => if j ∈ T then δ else 0) j0
        simpa [hj0, abs_of_pos hδ] using this
      · by_cases h : j ∈ T <;> simp [h, abs_of_pos hδ, hδ.le]
  · rintro r ⟨b, hb, rfl⟩
    obtain ⟨j0, hj0⟩ : ∃ j, b j = 0 := by
      by_contra hall
      push Not at hall
      have : (univ.filter fun j => b j ≠ 0) = univ := filter_true_of_mem fun j _ => hall j
      have h2 : l0Norm b = (univ : Finset k).card := by
        simp only [l0Norm]; convert congrArg Finset.card this
      rw [card_univ] at h2
      omega
    rw [one_mulVec]
    have := norm_le_pi_norm ((fun _ => δ) - b) j0
    simpa [hj0, abs_of_pos hδ] using this

end Hansen.MachineLearning
