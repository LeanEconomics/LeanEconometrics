/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANPanelData.Basics
import HAYPanelData.Instance
import HANInstrumentalVariables.Instance

/-!
# Asymptotic distribution of the fixed-effects estimator

Hansen, *Econometrics* (2022), §§17.19–17.21, pp. 622–626, and Exercise 17.9, p. 652.

Individuals are i.i.d. draws of an observation `oᵢ` in a measurable space `O` (F4's
`RandomSample`); the `T × k` regressor matrix `Xᵢ` and the error vector `εᵢ` are measurable
functions of `oᵢ`, and `Yᵢ = Xᵢβ + 1ᵢuᵢ + εᵢ` with arbitrary individual effects `uᵢ` (any random
sequence; no assumption is made on them). Periods form a finite type `ι` (`T = card ι`). The
within operator `M = I − 1(1'1)⁻¹1'` is Hayashi's `withinQ ι`, `Ẋᵢ = MXᵢ`, `Ẏᵢ = MYᵢ`, and the
estimator `β̂_fe = ((1/N)ΣẊᵢ'Ẋᵢ)⁻¹(1/N)ΣẊᵢ'Ẏᵢ` is Hayashi's `feEstT` on within-transformed data
(`asyFE`); for `N > 0` it is Hansen's `(ΣẊᵢ'Ẋᵢ)⁻¹ΣẊᵢ'Ẏᵢ` (`asy_fe_eq_pnlFE`).

Proved:
* (17.54): a regressor without time variation makes `Q_T = E[Ẋᵢ'Ẋᵢ]` singular (`eq_17_54`);
* **Assumption 17.2** (`Assumption172`) and **Theorem 17.2** (`theorem_17_2`):
  `√N(β̂_fe − β) →d N(0, Q_T⁻¹Ω_TQ_T⁻¹)`, `Ω_T = E[Ẋᵢ'εᵢεᵢ'Ẋᵢ]`, with consistency
  (`asy_consistent`), as corollaries of Hayashi's generic engine `feasy_normal`,
  `feasy_consistent`; the mean-zero step `E[Ẋᵢ'εᵢ] = 0` of the proof is `asy_orth`;
* **Assumption 17.3** (`Assumption173`) and **Theorem 17.3** (`theorem_17_3`): unbalanced
  panels with random selection `sᵢ ∈ {0,1}^T` and `E[εᵢₜ | Xᵢ, sᵢ] = 0`, with Hansen's
  `Mᵢ = Sᵢ − sᵢ(sᵢ'sᵢ)⁻¹sᵢ'` (`asyM`, `asy_M_eq`, symmetric and idempotent), as a corollary of
  Hayashi's Proposition 5.4 (`prop_5_4_a`): the zero-filled data `SᵢXᵢ`, `Sᵢεᵢ` satisfy
  Hayashi's no-selectivity-bias condition (5.3.7) by the tower property (`asy_no_select`);
* **Exercise 17.9** (`exercise_17_9`): the same asymptotic normality for the first-difference
  estimator under the weaker orthogonality `E[(ΔXᵢ)'Δεᵢ] = 0`, which strict exogeneity implies
  (`asy_fd_orth_of_strict`) but which does not imply it (`asy_fd_weaker`);
* non-vacuity: Gaussian panels satisfying Assumptions 17.2 and 17.3
  (`asy_assumption172_instance`, `asy_assumption173_instance`).

Departures: `E‖Xᵢₜ‖⁴ < ∞` is stated coordinatewise (equivalent); in Assumption 17.3 the
condition `Tᵢ ≥ 2` of 17.3.1 is dropped (an individual observed once has `Ẋᵢ = 0` and does not
matter once `Q_T > 0`), which strengthens Theorem 17.3.
-/

namespace Hansen.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory Hayashi.PanelData
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι k O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype k] [DecidableEq k] [MeasurableSpace O]

/-! ### Objects -/

/-- Hansen, (17.54), p. 622, and Assumption 17.2.4, p. 623: `Q_T = E[Ẋᵢ'Ẋᵢ]`, `Ẋᵢ = MXᵢ`. -/
noncomputable def asyQT (P : Measure Ω) (xO : O → Matrix ι k ℝ) (X : ℕ → Ω → O) :
    Matrix k k ℝ :=
  feA P (fun o => withinQ ι * xO o) X

/-- Hansen, Theorem 17.2, p. 623: `Ω_T = E[Ẋᵢ'εᵢεᵢ'Ẋᵢ]`. -/
noncomputable def asyOmegaT (P : Measure Ω) (xO : O → Matrix ι k ℝ) (eO : O → ι → ℝ)
    (X : ℕ → Ω → O) : Matrix k k ℝ :=
  feS P (fun o => withinQ ι * xO o) eO X

/-- Hansen, Assumption 17.2.1, p. 623: `Yᵢ = Xᵢβ + 1ᵢuᵢ + εᵢ`, with arbitrary effects `uᵢ`. -/
def asyY (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (eO : O → ι → ℝ) (β : EuclideanSpace ℝ k)
    (u : ℕ → Ω → ℝ) : ℕ → Ω → ι → ℝ :=
  fun i ω => xO (X i ω) *ᵥ β.ofLp + (fun _ => u i ω) + eO (X i ω)

/-- Hansen, §17.20, p. 623: the fixed-effects estimator from the first `N` individuals,
`β̂_fe = ((1/N)ΣẊᵢ'Ẋᵢ)⁻¹(1/N)ΣẊᵢ'Ẏᵢ` (Hayashi's `feEstT` on within-transformed data). -/
noncomputable def asyFE (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (y : ℕ → Ω → ι → ℝ) :
    ℕ → Ω → EuclideanSpace ℝ k :=
  feEstT (fun i ω => withinQ ι * xO (X i ω)) (fun i ω => withinQ ι *ᵥ y i ω)

/-! ### Algebra -/

omit [Fintype k] [DecidableEq k] in
/-- `Ẋ'(Mε) = Ẋ'ε`, since `M` is symmetric and idempotent. -/
theorem asy_Fv_within (F : Matrix ι k ℝ) (e : ι → ℝ) :
    feFv (withinQ ι * F) (withinQ ι *ᵥ e) = feFv (withinQ ι * F) e := by
  simp only [feFv, Matrix.transpose_mul, within_Q_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, within_Q_idem]

omit mΩ [MeasurableSpace O] in
/-- Hansen, (17.22) and p. 624: `Ẏᵢ = Ẋᵢβ + Mεᵢ`, so the estimator built from
`Ẏᵢ = M(Xᵢβ + 1uᵢ + εᵢ)` is Hayashi's estimator with transformed regressor `Ẋᵢ` and error `εᵢ`,
whatever the fixed effects `uᵢ`. -/
theorem asy_fe_eq [Nonempty ι] (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (eO : O → ι → ℝ)
    (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) :
    asyFE X xO (asyY X xO eO β u) = feEstT (fun i ω => withinQ ι * xO (X i ω))
      (fun i ω => (withinQ ι * xO (X i ω)) *ᵥ β.ofLp + eO (X i ω)) := by
  have h : ∀ i ω, feFv (withinQ ι * xO (X i ω)) (withinQ ι *ᵥ asyY X xO eO β u i ω) =
      feFv (withinQ ι * xO (X i ω)) ((withinQ ι * xO (X i ω)) *ᵥ β.ofLp + eO (X i ω)) :=
    fun i ω => by
      rw [asyY, eq_5_2_1]
      have h2 : (withinQ ι * xO (X i ω))ᵀ *ᵥ (withinQ ι *ᵥ eO (X i ω)) =
          (withinQ ι * xO (X i ω))ᵀ *ᵥ eO (X i ω) :=
        congrArg WithLp.ofLp (asy_Fv_within (xO (X i ω)) (eO (X i ω)))
      simp only [feFv, Matrix.mulVec_add, h2]
  funext n ω
  simp only [asyFE, feEstT, feSFy, h]

omit [Fintype ι] [DecidableEq ι] [Fintype k] [MeasurableSpace O] in
/-- `(cA)⁻¹(cb) = A⁻¹b` for `c ≠ 0`, whether or not `A` is singular. -/
theorem asy_inv_smul_mulVec {p : Type*} [Fintype p] [DecidableEq p] (A : Matrix p p ℝ)
    (b : p → ℝ) {c : ℝ} (hc : c ≠ 0) : (c • A)⁻¹ *ᵥ (c • b) = A⁻¹ *ᵥ b := by
  by_cases hA : IsUnit A.det
  · have h := Matrix.inv_smul' (A := A) (Units.mk0 c hc) hA
    simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] at h
    rw [h, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · have h1 : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff, not_and_or]
      exact Or.inr (by simpa [isUnit_iff_ne_zero] using hA)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h1, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      Matrix.zero_mulVec, Matrix.zero_mulVec]

omit mΩ [MeasurableSpace O] in
/-- Hansen, §17.9, p. 611, and §17.20: for `N > 0` the estimator `asyFE` is Hansen's
`β̂_fe = (Σᵢ Xᵢ'MᵢXᵢ)⁻¹Σᵢ Xᵢ'MᵢYᵢ` (`pnlFE`) on the first `N` individuals. -/
theorem asy_fe_eq_pnlFE (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (y : ℕ → Ω → ι → ℝ) {n : ℕ}
    (hn : n ≠ 0) (ω : Ω) :
    (asyFE X xO y n ω).ofLp = pnlFE (N := Fin n) (τ := fun _ => ι)
      (fun i => xO (X i ω)) (fun i => y i ω) := by
  have hc : ((n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  have hA : feSFF (fun i ω => withinQ ι * xO (X i ω)) n ω =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (xO (X i ω))ᵀ * withinQ ι * xO (X i ω) := by
    rw [feSFF, sampleMeanMat, Finset.sum_range]
    simp only [(fe_Q_gram _ (0 : ι → ℝ)).1]
  have hb : (feSFy (fun i ω => withinQ ι * xO (X i ω)) (fun i ω => withinQ ι *ᵥ y i ω) n ω).ofLp
      = (n : ℝ)⁻¹ • ∑ i : Fin n, (xO (X i ω))ᵀ *ᵥ (withinQ ι *ᵥ y i ω) := by
    rw [feSFy, sampleMean, Finset.sum_range]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, feFv, (fe_Q_gram _ _).2]
  simp only [asyFE, feEstT, mulVecE, hA, hb, pnlFE]
  exact asy_inv_smul_mulVec _ _ hc

/-! ### Moments -/

omit [DecidableEq ι] [Fintype k] [DecidableEq k] [MeasurableSpace O] in
/-- Entries of `A·F` are in `Lᵖ` when the entries of `F` are (for a constant matrix `A`). -/
theorem asy_memLp_mul {κ : Type*} {p : ℝ≥0∞} {P : Measure Ω} (A : Matrix κ ι ℝ)
    {F : Ω → Matrix ι k ℝ} (hF : ∀ t a, MemLp (fun ω => F ω t a) p P) (m : κ) (a : k) :
    MemLp (fun ω => (A * F ω) m a) p P := by
  simp only [Matrix.mul_apply]
  exact memLp_finsetSum _ fun t _ => (hF t a).const_mul (A m t)

omit [DecidableEq ι] [MeasurableSpace O] in
/-- Entries of `A·e` are in `Lᵖ` when those of `e` are. -/
theorem asy_memLp_mulVec {κ : Type*} {p : ℝ≥0∞} {P : Measure Ω} (A : Matrix κ ι ℝ)
    {e : Ω → ι → ℝ} (he : ∀ t, MemLp (fun ω => e ω t) p P) (m : κ) :
    MemLp (fun ω => (A *ᵥ e ω) m) p P := by
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finsetSum _ fun t _ => (he t).const_mul (A m t)

omit [DecidableEq ι] [DecidableEq k] [MeasurableSpace O] in
/-- Hansen, p. 624: if the entries of `F` and of `e` have four moments, `F'e` has two
(Cauchy–Schwarz/Hölder). -/
theorem asy_memLp_Fv {P : Measure Ω} {F : Ω → Matrix ι k ℝ} {e : Ω → ι → ℝ}
    (hF : ∀ t a, MemLp (fun ω => F ω t a) 4 P) (he : ∀ t, MemLp (fun ω => e ω t) 4 P) :
    MemLp (fun ω => feFv (F ω) (e ω)) 2 P := by
  have := Hansen.AsymptoticLeastSquares.setup_holder_four
  refine memLp_piLp_iff.2 fun a => ?_
  simp only [feasy_feFv_apply]
  exact memLp_finsetSum _ fun t _ => (hF t a).mul (he t)

omit [DecidableEq ι] [DecidableEq k] [MeasurableSpace O] in
/-- Products of two `L⁴` (hence `L²`) variables are integrable. -/
theorem asy_integrable_mul {P : Measure Ω} [IsFiniteMeasure P] {f g : Ω → ℝ}
    (hf : MemLp f 4 P) (hg : MemLp g 4 P) : Integrable (fun ω => f ω * g ω) P :=
  (hf.mono_exponent (p := 2) (by norm_num)).integrable_mul
    (hg.mono_exponent (p := 2) (by norm_num))

/-! ### Identification (§17.19) -/

omit [DecidableEq k] [Fintype k] [MeasurableSpace O] in
/-- Hansen, **(17.54)**, p. 622: the identification condition `E[Ẋᵢ'Ẋᵢ] > 0` excludes regressors
without time variation at the individual level: if regressor `a` is constant over time for every
individual, `Q_T` is not positive definite. -/
theorem eq_17_54 [Nonempty ι] (P : Measure Ω) (xO : O → Matrix ι k ℝ) (X : ℕ → Ω → O) (a : k)
    (hX : ∀ o t s, xO o t a = xO o s a) : ¬ (asyQT P xO X).PosDef := by
  intro hPD
  have h0 : ∀ o m, (withinQ ι * xO o) m a = 0 := fun o m =>
    pnl_time_invariant (τ := fun _ : Unit => ι) () (xO o) a (hX o) m
  have hpos := hPD.diag_pos (i := a)
  have hzero : asyQT P xO X a a = 0 := by
    have h1 : ∀ ω, ((withinQ ι * xO (X 0 ω))ᵀ * (withinQ ι * xO (X 0 ω))) a a = 0 := fun ω => by
      rw [Matrix.mul_apply]
      simp [h0]
    simp only [asyQT, feA, Matrix.of_apply, h1, integral_zero]
  rw [hzero] at hpos
  exact lt_irrefl _ hpos

/-! ### Assumption 17.2 and Theorem 17.2 -/

variable (P : Measure Ω) (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (eO : O → ι → ℝ) in
/-- Hansen, **Assumption 17.2** (p. 623), for the balanced panel `Yᵢ = Xᵢβ + 1uᵢ + εᵢ`
(17.2.1, built into `asyY`; the effects `uᵢ` are arbitrary): the observations `oᵢ`, of which
`(εᵢ, Xᵢ)` are measurable functions, are i.i.d. (17.2.2); `E[Xᵢₛεᵢₜ] = 0` for all `s, t`
(17.2.3); `Q_T = E[Ẋᵢ'Ẋᵢ] > 0` (17.2.4); `E εᵢₜ⁴ < ∞` (17.2.5); `E‖Xᵢₜ‖⁴ < ∞` (17.2.6, stated
coordinatewise). -/
structure Assumption172 : Prop where
  /-- 17.2.1: `T ≥ 2`. -/
  two_le : 2 ≤ Fintype.card ι
  /-- 17.2.2: the individuals are i.i.d. -/
  iid : RandomSample P X
  /-- `Xᵢ` is a measurable function of the observation. -/
  meas_x : Measurable xO
  /-- `εᵢ` is a measurable function of the observation. -/
  meas_e : Measurable eO
  /-- 17.2.3, strict exogeneity: `E[Xᵢₛεᵢₜ] = 0` for all `s, t`. -/
  orth : ∀ s t a, ∫ ω, xO (X 0 ω) s a * eO (X 0 ω) t ∂P = 0
  /-- 17.2.4: `Q_T = E[Ẋᵢ'Ẋᵢ] > 0`. -/
  posDef : (asyQT P xO X).PosDef
  /-- 17.2.5: `E εᵢₜ⁴ < ∞`. -/
  e_four : ∀ t, MemLp (fun ω => eO (X 0 ω) t) 4 P
  /-- 17.2.6: `E‖Xᵢₜ‖⁴ < ∞`. -/
  x_four : ∀ t a, MemLp (fun ω => xO (X 0 ω) t a) 4 P

variable {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → Matrix ι k ℝ} {eO : O → ι → ℝ}

omit [DecidableEq k] [DecidableEq ι] [Fintype k] in
/-- `Ẋᵢ = MXᵢ` is a measurable function of the observation. -/
theorem asy_measurable_within {κ : Type*} (A : Matrix κ ι ℝ) (hx : Measurable xO) :
    Measurable fun o => A * xO o :=
  setup_measurable_matMul measurable_const hx

omit [DecidableEq k] [Fintype k] in
/-- Hansen, p. 624: under Assumption 17.2.3, `E[Ẋᵢ'εᵢ] = Σₜ E[Ẋᵢₜεᵢₜ] = 0`. -/
theorem asy_orth [IsProbabilityMeasure P] (h : Assumption172 P X xO eO) (a : k) :
    ∫ ω, feFv (withinQ ι * xO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0 := by
  have hint : ∀ t m, Integrable (fun ω => xO (X 0 ω) t a * eO (X 0 ω) m) P := fun t m =>
    asy_integrable_mul (h.x_four t a) (h.e_four m)
  have hexp : ∀ ω, feFv (withinQ ι * xO (X 0 ω)) (eO (X 0 ω)) a =
      ∑ m, ∑ t, withinQ ι m t * (xO (X 0 ω) t a * eO (X 0 ω) m) := fun ω => by
    rw [feasy_feFv_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ => by ring
  have hint2 : ∀ m t, Integrable (fun ω => withinQ ι m t * (xO (X 0 ω) t a *
      eO (X 0 ω) m)) P := fun m t => (hint t m).const_mul (withinQ ι m t)
  simp only [hexp]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun t _ => hint2 m t]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [integral_finsetSum _ fun t _ => hint2 m t]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [integral_const_mul, h.orth t m a, mul_zero]

omit [DecidableEq k] [Fintype k] in
/-- Hansen, p. 624: the entries of `Ẋᵢ'Ẋᵢ` are integrable. -/
theorem asy_integrable_FF [IsProbabilityMeasure P] (h : Assumption172 P X xO eO) (m : ι)
    (a b : k) : Integrable (fun ω => (withinQ ι * xO (X 0 ω)) m a *
      (withinQ ι * xO (X 0 ω)) m b) P :=
  asy_integrable_mul (asy_memLp_mul _ h.x_four m a) (asy_memLp_mul _ h.x_four m b)

omit [DecidableEq k] in
/-- Hansen, p. 624: Assumptions 17.2.5–17.2.6 give `E‖Ẋᵢ'εᵢ‖² < ∞`, so `Ω_T` is finite. -/
theorem asy_memLp_score (h : Assumption172 P X xO eO) :
    MemLp (fun ω => feFv (withinQ ι * xO (X 0 ω)) (eO (X 0 ω))) 2 P :=
  asy_memLp_Fv (asy_memLp_mul _ h.x_four) h.e_four

/-- Hansen, §17.20, p. 624: under Assumption 17.2, `β̂_fe →p β` (Hayashi's
`feasy_consistent`). -/
theorem asy_consistent [IsProbabilityMeasure P] (h : Assumption172 P X xO eO)
    (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) :
    TendstoInMeasure P (asyFE X xO (asyY X xO eO β u)) atTop (fun _ => β) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by have := h.two_le; omega)
  rw [asy_fe_eq]
  exact feasy_consistent h.iid (asy_measurable_within _ h.meas_x) h.meas_e
    (asy_integrable_FF h) (fun m a => asy_integrable_mul (asy_memLp_mul _ h.x_four m a)
      (h.e_four m)) (asy_orth h) h.posDef.det_pos.ne' β

/-- Hansen, **Theorem 17.2** (p. 623): under Assumption 17.2, as `N → ∞` with `T` fixed,
`√N(β̂_fe − β) →d N(0, V_β)`, `V_β = Q_T⁻¹Ω_TQ_T⁻¹`, `Ω_T = E[Ẋᵢ'εᵢεᵢ'Ẋᵢ]`, whatever the fixed
effects `uᵢ`. Proof as in the book: the WLLN, `E[Ẋᵢ'εᵢ] = 0` (`asy_orth`) and the CLT, through
Hayashi's `feasy_normal`. -/
theorem theorem_17_2 [IsProbabilityMeasure P] (h : Assumption172 P X xO eO)
    (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (asyFE X xO (asyY X xO eO β u) n ω - β))
      atTop id (fun _ => P)
      (multivariateGaussian 0 ((asyQT P xO X)⁻¹ * asyOmegaT P xO eO X * (asyQT P xO X)⁻¹)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by have := h.two_le; omega)
  rw [asy_fe_eq]
  exact feasy_normal h.iid (asy_measurable_within _ h.meas_x) h.meas_e (asy_integrable_FF h)
    (asy_orth h) (asy_memLp_score h) h.posDef.det_pos.ne' β

/-! ### Unbalanced panels (§17.21) -/

/-- Hansen, §17.21, p. 624: the within operator of an individual with selection vector `sᵢ`,
`Mᵢ = Sᵢ − sᵢ(sᵢ'sᵢ)⁻¹sᵢ'` with `Sᵢ = diag(sᵢ)` (`asy_M_eq`), written as Hayashi's annihilator
of `sᵢ` (5.3.5) applied to the zero-filled data: `Mᵢ = annihD(sᵢ)·Sᵢ`. -/
noncomputable def asyM (s : ι → ℝ) : Matrix ι ι ℝ := annihD s * diagonal s

/-- Hansen, §17.21, p. 624: for `sᵢ ∈ {0,1}^T`, `annihD(sᵢ)Sᵢ = Sᵢ − sᵢ(sᵢ'sᵢ)⁻¹sᵢ'`. -/
theorem asy_M_eq (s : ι → ℝ) (hs : ∀ t, s t = 0 ∨ s t = 1) :
    asyM s = diagonal s - (s ⬝ᵥ s)⁻¹ • vecMulVec s s := by
  ext m h
  rw [asyM, Matrix.mul_diagonal, unb_annihD_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  by_cases hmh : m = h
  · subst hmh
    rcases hs m with h0 | h1 <;> simp [*]
  · rcases hs h with h0 | h1 <;> simp [*]

/-- `Sᵢ` times its annihilator times `Sᵢ` is `Mᵢ`. -/
theorem asy_S_annihD_S (s : ι → ℝ) (hs : ∀ t, s t = 0 ∨ s t = 1) :
    diagonal s * annihD s * diagonal s = asyM s := by
  rw [asy_M_eq s hs]
  ext m h
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, unb_annihD_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  by_cases hmh : m = h
  · subst hmh
    rcases hs m with h0 | h1 <;> simp [*]
  · rcases hs m with h0 | h1 <;> rcases hs h with h0' | h1' <;> simp [*]

/-- Hansen, §17.21, p. 624: `Mᵢ` is symmetric. -/
theorem asy_M_transpose (s : ι → ℝ) (hs : ∀ t, s t = 0 ∨ s t = 1) : (asyM s)ᵀ = asyM s := by
  rw [asy_M_eq s hs, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.diagonal_transpose,
    transpose_vecMulVec]

/-- Hansen, §17.21, p. 624: `Mᵢ` is idempotent. -/
theorem asy_M_idem (s : ι → ℝ) (hs : ∀ t, s t = 0 ∨ s t = 1) : asyM s * asyM s = asyM s := by
  calc asyM s * asyM s = annihD s * (diagonal s * annihD s * diagonal s) := by
        simp only [asyM, Matrix.mul_assoc]
    _ = asyM s := by
        rw [asy_S_annihD_S s hs, asyM, ← Matrix.mul_assoc, unb_annihD_idem]

omit [Fintype k] [DecidableEq k] in
/-- `Ẋᵢ'(Mᵢεᵢ) = Ẋᵢ'εᵢ` for `Ẋᵢ = MᵢXᵢ`. -/
theorem asy_Fv_M (s : ι → ℝ) (hs : ∀ t, s t = 0 ∨ s t = 1) (F : Matrix ι k ℝ) (e : ι → ℝ) :
    feFv (asyM s * F) (asyM s *ᵥ e) = feFv (asyM s * F) e := by
  simp only [feFv, Matrix.transpose_mul, asy_M_transpose s hs, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, asy_M_idem s hs]

/-- Hansen, Assumption 17.3.4, p. 625: `Q_T = E[Ẋᵢ'Ẋᵢ]` with `Ẋᵢ = MᵢXᵢ`. -/
noncomputable def asyQTu (P : Measure Ω) (xO : O → Matrix ι k ℝ) (sO : O → ι → ℝ)
    (X : ℕ → Ω → O) : Matrix k k ℝ :=
  feA P (fun o => asyM (sO o) * xO o) X

/-- Hansen, Theorem 17.3, p. 625: `Ω_T = E[Ẋᵢ'εᵢεᵢ'Ẋᵢ]` with `Ẋᵢ = MᵢXᵢ`. -/
noncomputable def asyOmegaTu (P : Measure Ω) (xO : O → Matrix ι k ℝ) (sO : O → ι → ℝ)
    (eO : O → ι → ℝ) (X : ℕ → Ω → O) : Matrix k k ℝ :=
  feS P (fun o => asyM (sO o) * xO o) eO X

/-- Hansen, §17.21, p. 624: the fixed-effects estimator of the observed (unbalanced) sample,
`β̂_fe = ((1/N)ΣẊᵢ'Ẋᵢ)⁻¹(1/N)ΣẊᵢ'Ẏᵢ`, `Ẋᵢ = MᵢXᵢ`, `Ẏᵢ = MᵢYᵢ` (`Yᵢ`, `Xᵢ` the latent full
panel; the rows of missing periods are annihilated by `Mᵢ`). -/
noncomputable def asyFEu (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (sO : O → ι → ℝ)
    (y : ℕ → Ω → ι → ℝ) : ℕ → Ω → EuclideanSpace ℝ k :=
  feEstT (fun i ω => asyM (sO (X i ω)) * xO (X i ω)) (fun i ω => asyM (sO (X i ω)) *ᵥ y i ω)

variable (P : Measure Ω) (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (eO : O → ι → ℝ)
  (sO : O → ι → ℝ) in
/-- Hansen, **Assumption 17.3** (p. 625): the latent panel `Yᵢ = Xᵢβ + 1uᵢ + εᵢ` (17.3.1, built
into `asyY`) is observed in the periods with `sᵢₜ = 1`; `(εᵢ, Xᵢ, sᵢ)` are measurable functions of
i.i.d. observations (17.3.2); `E[εᵢₜ | Xᵢ, sᵢ] = 0` (17.3.3); `Q_T = E[Ẋᵢ'Ẋᵢ] > 0` (17.3.4);
`E εᵢₜ⁴ < ∞` (17.3.5); `E‖Xᵢₜ‖⁴ < ∞` (17.3.6). The condition `Tᵢ ≥ 2` of 17.3.1 is not needed. -/
structure Assumption173 : Prop where
  /-- 17.3.2: the individuals are i.i.d. -/
  iid : RandomSample P X
  /-- `Xᵢ` is measurable. -/
  meas_x : Measurable xO
  /-- `εᵢ` is measurable. -/
  meas_e : Measurable eO
  /-- `sᵢ` is measurable. -/
  meas_s : Measurable sO
  /-- `sᵢₜ ∈ {0, 1}`. -/
  s01 : ∀ o t, sO o t = 0 ∨ sO o t = 1
  /-- 17.3.3: `E[εᵢₜ | Xᵢ, sᵢ] = 0`. -/
  mean_indep : ∀ t, P[fun ω => eO (X 0 ω) t |
    MeasurableSpace.comap (fun ω => (xO (X 0 ω), sO (X 0 ω))) inferInstance] =ᵐ[P] 0
  /-- 17.3.4: `Q_T = E[Ẋᵢ'Ẋᵢ] > 0`. -/
  posDef : (asyQTu P xO sO X).PosDef
  /-- 17.3.5: `E εᵢₜ⁴ < ∞`. -/
  e_four : ∀ t, MemLp (fun ω => eO (X 0 ω) t) 4 P
  /-- 17.3.6: `E‖Xᵢₜ‖⁴ < ∞`. -/
  x_four : ∀ t a, MemLp (fun ω => xO (X 0 ω) t a) 4 P

variable {sO : O → ι → ℝ}

omit [DecidableEq ι] [MeasurableSpace O] in
/-- Zero-filling a `Lᵖ` variable keeps it in `Lᵖ`. -/
theorem asy_memLp_sel {p : ℝ≥0∞} {P : Measure Ω} {s f : Ω → ℝ} (hs : Measurable s)
    (h01 : ∀ ω, s ω = 0 ∨ s ω = 1) (hf : MemLp f p P) : MemLp (fun ω => s ω * f ω) p P :=
  hf.of_le (hs.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun ω => by
    rcases h01 ω with h | h <;> simp [h])

omit [DecidableEq k] [Fintype k] in
/-- The zero-filled regressors `SᵢXᵢ` are measurable. -/
theorem asy_measurable_SX {sO : O → ι → ℝ} (hs : Measurable sO) (hx : Measurable xO) :
    Measurable fun o => diagonal (sO o) * xO o := by
  refine Measurable.of_eval_matrix _ fun m a => ?_
  simp only [Matrix.diagonal_mul]
  exact ((measurable_pi_apply m).comp hs).mul hx.eval_matrix

omit [DecidableEq k] [Fintype k] in
/-- Hansen, p. 626, by the law of iterated expectations: Assumption 17.3.3 gives Hayashi's
no-selectivity-bias condition (5.3.7) for the zero-filled data,
`E[(SᵢXᵢ)ₘₐ(Sᵢεᵢ)ₕ | sᵢ] = 0`. -/
theorem asy_no_select [IsProbabilityMeasure P] (h : Assumption173 P X xO eO sO) (m t : ι)
    (a : k) :
    P[fun ω => (diagonal (sO (X 0 ω)) * xO (X 0 ω)) m a * (diagonal (sO (X 0 ω)) *ᵥ
      eO (X 0 ω)) t | MeasurableSpace.comap (fun ω => sO (X 0 ω)) inferInstance] =ᵐ[P] 0 := by
  have hpair : Measurable fun ω => (xO (X 0 ω), sO (X 0 ω)) :=
    (h.meas_x.comp (h.iid.measurable 0)).prodMk (h.meas_s.comp (h.iid.measurable 0))
  have hG : MeasurableSpace.comap (fun ω => (xO (X 0 ω), sO (X 0 ω))) inferInstance ≤ mΩ :=
    hpair.comap_le
  have hsG : MeasurableSpace.comap (fun ω => sO (X 0 ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω => (xO (X 0 ω), sO (X 0 ω))) inferInstance := by
    have e : (fun ω => sO (X 0 ω)) = Prod.snd ∘ fun ω => (xO (X 0 ω), sO (X 0 ω)) := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  set f : Ω → ℝ := fun ω => sO (X 0 ω) m * xO (X 0 ω) m a * sO (X 0 ω) t
  have hfm : StronglyMeasurable[MeasurableSpace.comap (fun ω => (xO (X 0 ω), sO (X 0 ω)))
      inferInstance] f := by
    have h1 : Measurable[MeasurableSpace.comap (fun ω => (xO (X 0 ω), sO (X 0 ω)))
        inferInstance] fun ω => (xO (X 0 ω), sO (X 0 ω)) := comap_measurable _
    have hq1 : Measurable fun q : Matrix ι k ℝ × (ι → ℝ) => q.1 m a :=
      measurable_fst.eval_matrix
    have hq2 : ∀ r, Measurable fun q : Matrix ι k ℝ × (ι → ℝ) => q.2 r := fun r =>
      (measurable_pi_apply r).comp measurable_snd
    exact ((((hq2 m).mul hq1).mul (hq2 t)).comp h1).stronglyMeasurable
  have hsm : ∀ r, Measurable fun ω => sO (X 0 ω) r := fun r =>
    (measurable_pi_apply r).comp (h.meas_s.comp (h.iid.measurable 0))
  have hint : Integrable (fun ω => eO (X 0 ω) t) P :=
    (h.e_four t).integrable (by norm_num)
  have hfint : Integrable (f * fun ω => eO (X 0 ω) t) P := by
    have h1 : MemLp (fun ω => sO (X 0 ω) m * xO (X 0 ω) m a) 4 P :=
      asy_memLp_sel (hsm m) (fun ω => h.s01 _ m) (h.x_four m a)
    have h2 : MemLp (fun ω => sO (X 0 ω) t * eO (X 0 ω) t) 4 P :=
      asy_memLp_sel (hsm t) (fun ω => h.s01 _ t) (h.e_four t)
    refine (asy_integrable_mul h1 h2).congr (ae_of_all _ fun ω => ?_)
    simp only [f, Pi.mul_apply]
    ring
  have hpull := condExp_mul_of_stronglyMeasurable_left hfm hfint hint
  have hzero : P[f * fun ω => eO (X 0 ω) t | MeasurableSpace.comap
      (fun ω => (xO (X 0 ω), sO (X 0 ω))) inferInstance] =ᵐ[P] 0 := by
    filter_upwards [hpull, h.mean_indep t] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
  have e : (fun ω => (diagonal (sO (X 0 ω)) * xO (X 0 ω)) m a *
      (diagonal (sO (X 0 ω)) *ᵥ eO (X 0 ω)) t) = f * fun ω => eO (X 0 ω) t := by
    funext ω
    simp only [Matrix.diagonal_mul, Matrix.mulVec_diagonal, f, Pi.mul_apply]
    ring
  rw [e]
  refine (condExp_condExp_of_le hsG hG).symm.trans ?_
  refine (condExp_congr_ae hzero).trans ?_
  rw [condExp_zero]

/-- Multiplying by the annihilator of a measurable `dᵢ` (entries bounded by `2`) keeps `Lᵖ`. -/
theorem asy_memLp_annihD {p : ℝ≥0∞} {P : Measure Ω} {D : Ω → ι → ℝ} (hD : Measurable D)
    {v : Ω → ι → ℝ} (hv : ∀ t, MemLp (fun ω => v ω t) p P) (m : ι) :
    MemLp (fun ω => (annihD (D ω) *ᵥ v ω) m) p P := by
  have e : ∀ ω, (annihD (D ω) *ᵥ v ω) m = ∑ t, annihD (D ω) m t * v ω t := fun ω => rfl
  simp only [e]
  exact memLp_finsetSum _ fun t _ => (memLp_top_of_bound
    ((unb_measurable_annihD_apply m t).comp hD).aestronglyMeasurable 2
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using unb_annihD_abs_le (D ω) m t)).fun_mul
    (hv t)

omit [Fintype ι] in
/-- `Sᵢ = diag(sᵢ)` is a measurable function of the observation. -/
theorem asy_measurable_diag {sO : O → ι → ℝ} (hs : Measurable sO) :
    Measurable fun o => diagonal (sO o) := by
  refine Measurable.of_eval_matrix _ fun m a => ?_
  by_cases hma : m = a
  · subst hma
    simp only [Matrix.diagonal_apply_eq]
    exact (measurable_pi_apply m).comp hs
  · simp [hma]

/-- Hansen, p. 626: under Assumption 17.3, the zero-filled panel `(SᵢXᵢ, Sᵢεᵢ, sᵢ)` satisfies the
hypotheses of Hayashi's Proposition 5.4 (`UnbModel`), with `Yᵢ = SᵢXᵢβ + Sᵢεᵢ` (the effects
`uᵢsᵢ` are annihilated, see `theorem_17_3`). -/
theorem asy_unbModel [IsProbabilityMeasure P] (h : Assumption173 P X xO eO sO)
    (β : EuclideanSpace ℝ k) :
    UnbModel P X sO (fun o => diagonal (sO o) * xO o) (fun o => diagonal (sO o) *ᵥ eO o)
      (fun _ => 0) (fun o => (diagonal (sO o) * xO o) *ᵥ β.ofLp + diagonal (sO o) *ᵥ eO o)
      β := by
  have hsX : Measurable fun ω => sO (X 0 ω) := h.meas_s.comp (h.iid.measurable 0)
  have hsm : ∀ r, Measurable fun ω => sO (X 0 ω) r := fun r => (measurable_pi_apply r).comp hsX
  have hSX : ∀ m a, MemLp (fun ω => (diagonal (sO (X 0 ω)) * xO (X 0 ω)) m a) 4 P :=
    fun m a => by
      simp only [Matrix.diagonal_mul]
      exact asy_memLp_sel (hsm m) (fun ω => h.s01 _ m) (h.x_four m a)
  have hSe : ∀ m, MemLp (fun ω => (diagonal (sO (X 0 ω)) *ᵥ eO (X 0 ω)) m) 4 P := fun m => by
    simp only [Matrix.mulVec_diagonal]
    exact asy_memLp_sel (hsm m) (fun ω => h.s01 _ m) (h.e_four m)
  have hFA : (fun o => annihD (sO o) * (diagonal (sO o) * xO o)) =
      fun o => asyM (sO o) * xO o := by
    funext o
    rw [asyM, Matrix.mul_assoc]
  refine ⟨h.iid, h.meas_s, asy_measurable_SX h.meas_s h.meas_x,
    feasy_measurable_mulVec (asy_measurable_diag h.meas_s) h.meas_e, h.s01,
    fun o m a h0 => by simp [Matrix.diagonal_mul, h0],
    fun o m h0 => by simp [Matrix.mulVec_diagonal, h0], fun o => by simp,
    fun m a => (hSX m a).mono_exponent (p := 2) (by norm_num),
    fun m => (hSe m).mono_exponent (p := 2) (by norm_num), fun m t a => asy_no_select h m t a,
    asy_memLp_Fv hSX (asy_memLp_annihD hsX hSe), ?_⟩
  rw [hFA]
  exact h.posDef.det_pos.ne'

/-- Hansen, **Theorem 17.3** (p. 625): under Assumption 17.3, the fixed-effects estimator of an
unbalanced panel with random selection is consistent and `√N(β̂_fe − β) →d N(0, V_β)`,
`V_β = Q_T⁻¹Ω_TQ_T⁻¹`, `Ω_T = E[Ẋᵢ'εᵢεᵢ'Ẋᵢ]`, `Ẋᵢ = MᵢXᵢ`, whatever the fixed effects `uᵢ`.
Corollary of Hayashi's Proposition 5.4 (`prop_5_4_a`) applied to the zero-filled data
(`asy_unbModel`), since `MᵢYᵢ = annihD(sᵢ)(SᵢXᵢβ + Sᵢεᵢ)`. -/
theorem theorem_17_3 [IsProbabilityMeasure P] (h : Assumption173 P X xO eO sO)
    (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) :
    TendstoInMeasure P (asyFEu X xO sO (asyY X xO eO β u)) atTop (fun _ => β) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (asyFEu X xO sO (asyY X xO eO β u) n ω - β)) atTop id (fun _ => P)
      (multivariateGaussian 0 ((asyQTu P xO sO X)⁻¹ * asyOmegaTu P xO sO eO X *
        (asyQTu P xO sO X)⁻¹)) := by
  have hp := prop_5_4_a (asy_unbModel h β)
  have h1 : ∀ o, asyM (sO o) * xO o = annihD (sO o) * (diagonal (sO o) * xO o) := fun o => by
    rw [asyM, Matrix.mul_assoc]
  have h2 : ∀ i ω, asyM (sO (X i ω)) *ᵥ asyY X xO eO β u i ω =
      annihD (sO (X i ω)) *ᵥ ((diagonal (sO (X i ω)) * xO (X i ω)) *ᵥ β.ofLp +
        diagonal (sO (X i ω)) *ᵥ eO (X i ω)) := fun i ω => by
    have hS : diagonal (sO (X i ω)) *ᵥ asyY X xO eO β u i ω =
        ((diagonal (sO (X i ω)) * xO (X i ω)) *ᵥ β.ofLp + diagonal (sO (X i ω)) *ᵥ
          eO (X i ω)) + u i ω • sO (X i ω) := by
      ext t
      simp only [asyY, Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ← Matrix.mulVec_mulVec]
      ring
    rw [asyM, ← Matrix.mulVec_mulVec, hS, Matrix.mulVec_add, Matrix.mulVec_smul,
      unb_annihD_mulVec_self, smul_zero, add_zero]
  have hest : asyFEu X xO sO (asyY X xO eO β u) = feEstT
      (fun i ω => annihD (sO (X i ω)) * (diagonal (sO (X i ω)) * xO (X i ω)))
      (fun i ω => annihD (sO (X i ω)) *ᵥ ((diagonal (sO (X i ω)) * xO (X i ω)) *ᵥ β.ofLp +
        diagonal (sO (X i ω)) *ᵥ eO (X i ω))) := by
    simp only [asyFEu, h1, h2]
  have hA : feA P (fun o => annihD (sO o) * (diagonal (sO o) * xO o)) X = asyQTu P xO sO X := by
    simp only [asyQTu, h1]
  have hv : ∀ o, feFv (annihD (sO o) * (diagonal (sO o) * xO o))
      (annihD (sO o) *ᵥ (diagonal (sO o) *ᵥ eO o)) = feFv (asyM (sO o) * xO o) (eO o) :=
    fun o => by
      rw [← h1, Matrix.mulVec_mulVec, ← asyM, asy_Fv_M _ (h.s01 o)]
  have hS : feS P (fun o => annihD (sO o) * (diagonal (sO o) * xO o))
      (fun o => annihD (sO o) *ᵥ (diagonal (sO o) *ᵥ eO o)) X = asyOmegaTu P xO sO eO X := by
    simp only [asyOmegaTu, feS, hv]
  rw [hest, ← hA, ← hS]
  exact hp

/-! ### Gaussian panels satisfying Assumptions 17.2 and 17.3 -/

/-- The instance regressor (`T = 2`, `k = 1`): `Xᵢ = (ξᵢ, −ξᵢ)'`, on Hayashi's Gaussian sample
space with observation `oᵢ = (εᵢ, ξᵢ, ζᵢ)`. -/
def asyInstX : ℝ × ℝ × ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun o => !![o.2.1; -o.2.1]

/-- The instance error `εᵢ = (εᵢ, −εᵢ)'` (serially correlated, as Theorem 17.2 allows). -/
def asyInstE : ℝ × ℝ × ℝ → Fin 2 → ℝ := fun o => ![o.1, -o.1]

/-- `Xᵢ = (ξᵢ, −ξᵢ)'` is already in deviations from its time mean: `MXᵢ = Xᵢ`. -/
theorem asy_inst_within (o : ℝ × ℝ × ℝ) : withinQ (Fin 2) * asyInstX o = asyInstX o := by
  ext m a
  fin_cases m <;> fin_cases a <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, within_Q_apply, asyInstX] <;> ring

open Hayashi.SingleEquationGMM in
/-- For the instance, `Q_T = E[Ẋᵢ'Ẋᵢ] = E[2ξᵢ²] = 2`. -/
theorem asy_inst_QT : asyQT ginstP asyInstX (fun t ω => ω t) = (2 : ℝ) • 1 := by
  have e : ∀ ω : ℕ → ℝ × ℝ × ℝ, ((asyInstX (ω 0))ᵀ * asyInstX (ω 0)) 0 0 =
      2 * ginstMono 0 2 0 0 ω := fun ω => by
    simp [Matrix.mul_apply, Fin.sum_univ_two, asyInstX, ginstMono]
    ring
  ext a b
  fin_cases a
  fin_cases b
  simp only [asyQT, feA, Matrix.of_apply, asy_inst_within]
  simp only [Fin.zero_eta, Fin.isValue, e]
  rw [integral_const_mul, ginst_E]
  simp [ginst_m2]

open Hayashi.SingleEquationGMM in
/-- `E[Xᵢₛεᵢₜ] = ±E[ξᵢεᵢ] = 0` for the instance. -/
theorem asy_inst_orth (s t : Fin 2) (a : Fin 1) :
    ∫ ω, asyInstX ((fun t ω => ω t : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) 0 ω) s a *
      asyInstE ((fun t ω => ω t : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) 0 ω) t ∂ginstP = 0 := by
  have e : (fun ω : ℕ → ℝ × ℝ × ℝ => asyInstX (ω 0) s a * asyInstE (ω 0) t) =
      fun ω => ((![1, -1] : Fin 2 → ℝ) s * (![1, -1] : Fin 2 → ℝ) t) * ginstMono 1 1 0 0 ω := by
    funext ω
    fin_cases s <;> fin_cases t <;> fin_cases a <;> simp [asyInstX, asyInstE, ginstMono] <;> ring
  change ∫ ω, asyInstX (ω 0) s a * asyInstE (ω 0) t ∂ginstP = 0
  rw [e, integral_const_mul, ginst_E]
  simp

open Hayashi.SingleEquationGMM in
/-- The instance has every moment: `E εᵢₜ⁴ < ∞`. -/
theorem asy_inst_e_four (t : Fin 2) :
    MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => asyInstE (ω 0) t) 4 ginstP := by
  fin_cases t
  · exact InstrumentalVariables.inst_memLp_e 4 (by simp)
  · exact (InstrumentalVariables.inst_memLp_e 4 (by simp)).neg

open Hayashi.SingleEquationGMM in
/-- The instance has every moment: `E Xᵢₜ⁴ < ∞`. -/
theorem asy_inst_x_four (t : Fin 2) (a : Fin 1) :
    MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => asyInstX (ω 0) t a) 4 ginstP := by
  fin_cases t <;> fin_cases a
  · exact InstrumentalVariables.inst_memLp_xi 4 (by simp)
  · exact (InstrumentalVariables.inst_memLp_xi 4 (by simp)).neg

/-- The instance regressor is measurable. -/
theorem asy_inst_meas_x : Measurable asyInstX := by
  refine Measurable.of_eval_matrix _ fun m a => ?_
  fin_cases m <;> fin_cases a <;> simp only [asyInstX] <;> fun_prop

/-- The instance error is measurable. -/
theorem asy_inst_meas_e : Measurable asyInstE := by
  refine measurable_pi_iff.2 fun t => ?_
  fin_cases t <;> simp only [asyInstE] <;> fun_prop

open Hayashi.SingleEquationGMM in
/-- **Non-vacuity of Assumption 17.2** (Hansen, p. 623): the i.i.d. Gaussian panel with `T = 2`,
`k = 1`, `Xᵢ = (ξᵢ, −ξᵢ)'`, `εᵢ = (εᵢ, −εᵢ)'` (`εᵢ`, `ξᵢ` independent `N(0, 1)`) satisfies
Assumption 17.2, with `Q_T = 2`; hence Theorem 17.2 applies to it. -/
theorem asy_assumption172_instance :
    Assumption172 ginstP (fun t ω => ω t) asyInstX asyInstE := by
  refine ⟨by simp, ginst_sample.1, asy_inst_meas_x, asy_inst_meas_e, asy_inst_orth, ?_,
    asy_inst_e_four, asy_inst_x_four⟩
  rw [asy_inst_QT]
  exact Matrix.PosDef.one.smul (by norm_num)

/-- With full selection `sᵢ = 1`, Hansen's `Mᵢ` is the balanced within operator. -/
theorem asy_M_one : asyM (fun _ : ι => (1 : ℝ)) = withinQ ι := by
  rw [asyM, unb_annihD_one, Matrix.diagonal_one, Matrix.mul_one]

open Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM in
/-- **Non-vacuity of Assumption 17.3** (Hansen, p. 625): the Gaussian panel of
`asy_assumption172_instance`, every period observed (`sᵢ = (1, 1)`), satisfies Assumption 17.3:
`εᵢ` is independent of `(ξᵢ, ζᵢ)`, so `E[εᵢₜ | Xᵢ, sᵢ] = 0`. -/
theorem asy_assumption173_instance :
    Assumption173 ginstP (fun t ω => ω t) asyInstX asyInstE (fun _ _ => 1) := by
  have := ginst_isProb
  have h172 := asy_assumption172_instance
  refine ⟨h172.iid, h172.meas_x, h172.meas_e, measurable_const, fun _ _ => Or.inr rfl,
    fun t => ?_, ?_, h172.e_four, h172.x_four⟩
  · have hm : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).2 :=
      (measurable_pi_apply 0).snd
    have hg : Measurable fun r : ℝ => (![r, -r] : Fin 2 → ℝ) t := by
      fin_cases t
      · exact measurable_id
      · exact measurable_neg
    have hind : IndepFun (fun ω : ℕ → ℝ × ℝ × ℝ => asyInstE (ω 0) t)
        (fun ω => (ω 0).2) ginstP :=
      (ginst_indep 0).comp hg measurable_id
    have hf : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => asyInstE (ω 0) t :=
      hg.comp (measurable_pi_apply 0).fst
    have hG : MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ =>
        (asyInstX (ω 0), fun _ : Fin 2 => (1 : ℝ))) inferInstance ≤
        MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).2) inferInstance := by
      have hφ : Measurable fun q : ℝ × ℝ =>
          ((!![q.1; -q.1] : Matrix (Fin 2) (Fin 1) ℝ), fun _ : Fin 2 => (1 : ℝ)) := by
        refine Measurable.prodMk (Measurable.of_eval_matrix _ fun m a => ?_) measurable_const
        fin_cases m <;> fin_cases a
        · exact measurable_fst
        · exact measurable_fst.neg
      have e : (fun ω : ℕ → ℝ × ℝ × ℝ =>
          (asyInstX (ω 0), fun _ : Fin 2 => (1 : ℝ))) =
          (fun q : ℝ × ℝ => ((!![q.1; -q.1] : Matrix (Fin 2) (Fin 1) ℝ),
            fun _ : Fin 2 => (1 : ℝ))) ∘ fun ω => (ω 0).2 := rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hφ.comap_le
    refine (minst_condExp_const hf hm hind hG).trans (Eventually.of_forall fun ω => ?_)
    have h0 : ∫ ω, asyInstE (ω 0) t ∂ginstP = 0 := by
      have e1 : ∫ ω, ginstMono 1 0 0 0 ω ∂ginstP = 0 := by
        rw [ginst_E]
        simp
      fin_cases t
      · simpa [asyInstE, ginstMono] using e1
      · simp only [asyInstE]
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [integral_neg]
        simpa [ginstMono] using e1
    simp [h0]
  · have h : asyQTu ginstP asyInstX (fun _ _ => 1) (fun t ω => ω t) =
        asyQT ginstP asyInstX (fun t ω => ω t) := by
      simp only [asyQTu, asyQT, asy_M_one]
    rw [h]
    exact h172.posDef

/-! ### Exercise 17.9: the differenced estimator -/

/-- Hansen, **(17.30)**, p. 612: the differenced estimator from the first `N` individuals,
`β̂_Δ = ((1/N)ΣΔXᵢ'ΔXᵢ)⁻¹(1/N)ΣΔXᵢ'ΔYᵢ`, `ΔXᵢ = DᵢXᵢ`, with `Dᵢ = C'` the transpose of Hayashi's
first-difference matrix `C = firstDiff m` (`T = m + 1`). -/
noncomputable def asyFD {m : ℕ} (X : ℕ → Ω → O) (xO : O → Matrix (Fin (m + 1)) k ℝ)
    (y : ℕ → Ω → Fin (m + 1) → ℝ) : ℕ → Ω → EuclideanSpace ℝ k :=
  feEstT (fun i ω => (firstDiff m)ᵀ * xO (X i ω)) (fun i ω => (firstDiff m)ᵀ *ᵥ y i ω)

omit [DecidableEq ι] [DecidableEq k] [MeasurableSpace O] [Fintype k] in
/-- `E[(AXᵢ)'(Bεᵢ)] = 0` for constant matrices `A`, `B` when `E[Xᵢₛεᵢₜ] = 0` for all `s, t`. -/
theorem asy_orth_lin {κ : Type*} [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Matrix ι k ℝ} {e : Ω → ι → ℝ} (hx : ∀ t a, MemLp (fun ω => x ω t a) 4 P)
    (he : ∀ t, MemLp (fun ω => e ω t) 4 P) (horth : ∀ s t a, ∫ ω, x ω s a * e ω t ∂P = 0)
    (A B : Matrix κ ι ℝ) (a : k) : ∫ ω, feFv (A * x ω) (B *ᵥ e ω) a ∂P = 0 := by
  have hint : ∀ r q c d, Integrable (fun ω => c * (d * (x ω r a * e ω q))) P := fun r q c d =>
    ((asy_integrable_mul (hx r a) (he q)).const_mul d).const_mul c
  have hexp : ∀ ω, feFv (A * x ω) (B *ᵥ e ω) a =
      ∑ j, ∑ r, ∑ q, A j q * (B j r * (x ω q a * e ω r)) := fun ω => by
    rw [feasy_feFv_apply]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun q _ => by ring
  simp only [hexp]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun r _ =>
    integrable_finsetSum _ fun q _ => hint q r _ _]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun q _ => hint q r _ _]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [integral_finsetSum _ fun q _ => hint q r _ _]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [integral_const_mul, integral_const_mul, horth q r a, mul_zero, mul_zero]

omit mΩ [MeasurableSpace O] in
/-- Hansen, (17.29), p. 612: `ΔYᵢ = ΔXᵢβ + Δεᵢ` (differencing removes `uᵢ`), so the differenced
estimator is Hayashi's estimator with regressor `ΔXᵢ` and error `Δεᵢ`. -/
theorem asy_fd_eq {m : ℕ} (X : ℕ → Ω → O) (xO : O → Matrix (Fin (m + 1)) k ℝ)
    (eO : O → Fin (m + 1) → ℝ) (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) :
    asyFD X xO (asyY X xO eO β u) = feEstT (fun i ω => (firstDiff m)ᵀ * xO (X i ω))
      (fun i ω => ((firstDiff m)ᵀ * xO (X i ω)) *ᵥ β.ofLp + (firstDiff m)ᵀ *ᵥ eO (X i ω)) := by
  have hu : ∀ c : ℝ, (firstDiff m)ᵀ *ᵥ (fun _ => c) = 0 := fun c => by
    have e : (fun _ : Fin (m + 1) => c) = c • fun _ => (1 : ℝ) := by
      funext t
      simp
    rw [e, Matrix.mulVec_smul, (exercise_5_2_a_diff m).2, smul_zero]
  have h : ∀ i ω, (firstDiff m)ᵀ *ᵥ asyY X xO eO β u i ω =
      ((firstDiff m)ᵀ * xO (X i ω)) *ᵥ β.ofLp + (firstDiff m)ᵀ *ᵥ eO (X i ω) := fun i ω => by
    rw [asyY, Matrix.mulVec_add, Matrix.mulVec_add, hu, add_zero, Matrix.mulVec_mulVec]
  funext n ω
  simp only [asyFD, h]

/-- Hansen, **Exercise 17.9** (p. 652): a version of Theorem 17.2 for the differenced estimator
(17.30). Strict exogeneity (17.2.3) can be weakened to the orthogonality of the differenced
regressors and errors, `E[ΔXᵢ'Δεᵢ] = Σₜ E[ΔXᵢₜΔεᵢₜ] = 0` (implied by 17.2.3,
`asy_fd_orth_of_strict`, but strictly weaker, `asy_fd_weaker`). Under it, with i.i.d.
individuals, `Q_Δ = E[ΔXᵢ'ΔXᵢ] > 0` and fourth moments, `β̂_Δ →p β` and
`√N(β̂_Δ − β) →d N(0, Q_Δ⁻¹Ω_ΔQ_Δ⁻¹)`, `Ω_Δ = E[ΔXᵢ'ΔεᵢΔεᵢ'ΔXᵢ]`, whatever the effects `uᵢ`. -/
theorem exercise_17_9 {m : ℕ} [IsProbabilityMeasure P] {xO : O → Matrix (Fin (m + 1)) k ℝ}
    {eO : O → Fin (m + 1) → ℝ} (hX : RandomSample P X) (hx : Measurable xO)
    (he : Measurable eO)
    (horth : ∀ a, ∫ ω, feFv ((firstDiff m)ᵀ * xO (X 0 ω)) ((firstDiff m)ᵀ *ᵥ eO (X 0 ω)) a ∂P
      = 0)
    (hQ : (feA P (fun o => (firstDiff m)ᵀ * xO o) X).PosDef)
    (he4 : ∀ t, MemLp (fun ω => eO (X 0 ω) t) 4 P)
    (hx4 : ∀ t a, MemLp (fun ω => xO (X 0 ω) t a) 4 P) (β : EuclideanSpace ℝ k)
    (u : ℕ → Ω → ℝ) :
    TendstoInMeasure P (asyFD X xO (asyY X xO eO β u)) atTop (fun _ => β) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (asyFD X xO (asyY X xO eO β u) n ω - β))
      atTop id (fun _ => P)
      (multivariateGaussian 0 ((feA P (fun o => (firstDiff m)ᵀ * xO o) X)⁻¹ *
        feS P (fun o => (firstDiff m)ᵀ * xO o) (fun o => (firstDiff m)ᵀ *ᵥ eO o) X *
        (feA P (fun o => (firstDiff m)ᵀ * xO o) X)⁻¹)) := by
  have hF := asy_measurable_within (firstDiff m)ᵀ hx
  have hE : Measurable fun o => (firstDiff m)ᵀ *ᵥ eO o :=
    feasy_measurable_mulVec measurable_const he
  have hF4 := asy_memLp_mul (firstDiff m)ᵀ hx4
  have hE4 := asy_memLp_mulVec (firstDiff m)ᵀ he4
  have hFF : ∀ j a b, Integrable (fun ω => ((firstDiff m)ᵀ * xO (X 0 ω)) j a *
      ((firstDiff m)ᵀ * xO (X 0 ω)) j b) P := fun j a b =>
    asy_integrable_mul (hF4 j a) (hF4 j b)
  rw [asy_fd_eq]
  exact ⟨feasy_consistent hX hF hE hFF (fun j a => asy_integrable_mul (hF4 j a) (hE4 j)) horth
    hQ.det_pos.ne' β,
    feasy_normal hX hF hE hFF horth (asy_memLp_Fv hF4 hE4) hQ.det_pos.ne' β⟩

omit [DecidableEq k] [Fintype k] [MeasurableSpace O] in
/-- Hansen, Exercise 17.9: strict exogeneity (Assumption 17.2.3) implies the orthogonality
`E[ΔXᵢ'Δεᵢ] = 0` used by `exercise_17_9`. -/
theorem asy_fd_orth_of_strict {m : ℕ} [IsProbabilityMeasure P]
    {xO : O → Matrix (Fin (m + 1)) k ℝ} {eO : O → Fin (m + 1) → ℝ}
    (he4 : ∀ t, MemLp (fun ω => eO (X 0 ω) t) 4 P)
    (hx4 : ∀ t a, MemLp (fun ω => xO (X 0 ω) t a) 4 P)
    (horth : ∀ s t a, ∫ ω, xO (X 0 ω) s a * eO (X 0 ω) t ∂P = 0) (a : k) :
    ∫ ω, feFv ((firstDiff m)ᵀ * xO (X 0 ω)) ((firstDiff m)ᵀ *ᵥ eO (X 0 ω)) a ∂P = 0 :=
  asy_orth_lin hx4 he4 horth _ _ a

/-- The panel of `asy_fd_weaker` (`T = 2`, `k = 1`): `Xᵢ = (0, ξᵢ)'`. -/
def asyFdX : ℝ × ℝ × ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun o => !![0; o.2.1]

/-- The panel of `asy_fd_weaker`: `εᵢ = (ξᵢ + εᵢ, ξᵢ + 2εᵢ)'`. -/
def asyFdE : ℝ × ℝ × ℝ → Fin 2 → ℝ := fun o => ![o.2.1 + o.1, o.2.1 + 2 * o.1]

/-- `ΔXᵢ = ξᵢ`. -/
theorem asy_fd_DX (o : ℝ × ℝ × ℝ) : (firstDiff 1)ᵀ * asyFdX o = !![o.2.1] := by
  ext j a
  fin_cases j
  fin_cases a
  simp [firstDiff, Matrix.mul_apply, Fin.sum_univ_two, asyFdX]

/-- `Δεᵢ = εᵢ`. -/
theorem asy_fd_De (o : ℝ × ℝ × ℝ) : (firstDiff 1)ᵀ *ᵥ asyFdE o = ![o.1] := by
  ext j
  fin_cases j
  simp [firstDiff, Matrix.mulVec, dotProduct, Fin.sum_univ_two, asyFdE]
  ring

open Hayashi.SingleEquationGMM in
/-- Hansen, Exercise 17.9: the orthogonality `E[ΔXᵢ'Δεᵢ] = 0` is strictly weaker than strict
exogeneity. For the Gaussian panel `Xᵢ = (0, ξᵢ)'`, `εᵢ = (ξᵢ + εᵢ, ξᵢ + 2εᵢ)'`, all the
hypotheses of `exercise_17_9` hold (`ΔXᵢ = ξᵢ`, `Δεᵢ = εᵢ`, `Q_Δ = 1`), but
`E[Xᵢ₂εᵢ₁] = E[ξᵢ²] = 1 ≠ 0`, so Assumption 17.2.3 fails. -/
theorem asy_fd_weaker :
    RandomSample ginstP (fun t ω => ω t) ∧ Measurable asyFdX ∧ Measurable asyFdE ∧
    (∀ a, ∫ ω, feFv ((firstDiff 1)ᵀ * asyFdX (ω 0)) ((firstDiff 1)ᵀ *ᵥ asyFdE (ω 0)) a
      ∂ginstP = 0) ∧
    (feA ginstP (fun o => (firstDiff 1)ᵀ * asyFdX o) (fun t ω => ω t)).PosDef ∧
    (∀ t, MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => asyFdE (ω 0) t) 4 ginstP) ∧
    (∀ t a, MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => asyFdX (ω 0) t a) 4 ginstP) ∧
    ∫ ω, asyFdX (ω 0) 1 0 * asyFdE (ω 0) 0 ∂ginstP ≠ 0 := by
  have := ginst_isProb
  have hxi := InstrumentalVariables.inst_memLp_xi 4 (by simp)
  have heps := InstrumentalVariables.inst_memLp_e 4 (by simp)
  refine ⟨ginst_sample.1, ?_, ?_, fun a => ?_, ?_, fun t => ?_, fun t a => ?_, ?_⟩
  · refine Measurable.of_eval_matrix _ fun m a => ?_
    fin_cases m <;> fin_cases a
    · exact measurable_const
    · exact measurable_fst.comp measurable_snd
  · refine measurable_pi_iff.2 fun t => ?_
    fin_cases t
    · exact (measurable_fst.comp measurable_snd).add measurable_fst
    · exact (measurable_fst.comp measurable_snd).add (measurable_fst.const_mul 2)
  · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => feFv ((firstDiff 1)ᵀ * asyFdX (ω 0))
        ((firstDiff 1)ᵀ *ᵥ asyFdE (ω 0)) a) = ginstMono 1 1 0 0 := by
      funext ω
      fin_cases a
      simp [asy_fd_DX, asy_fd_De, feasy_feFv_apply, ginstMono, mul_comm]
    rw [e, ginst_E]
    simp
  · have e : ∀ ω : ℕ → ℝ × ℝ × ℝ, (((firstDiff 1)ᵀ * asyFdX (ω 0))ᵀ *
        ((firstDiff 1)ᵀ * asyFdX (ω 0))) 0 0 = ginstMono 0 2 0 0 ω := fun ω => by
      simp [asy_fd_DX, Matrix.mul_apply, ginstMono, sq]
    have hA : feA ginstP (fun o => (firstDiff 1)ᵀ * asyFdX o) (fun t ω => ω t) = 1 := by
      ext a b
      fin_cases a
      fin_cases b
      simp only [feA, Matrix.of_apply]
      simp only [Fin.zero_eta, Fin.isValue, e]
      rw [ginst_E]
      simp [ginst_m2]
    rw [hA]
    exact Matrix.PosDef.one
  · fin_cases t
    · exact hxi.add heps
    · exact hxi.add (heps.const_mul 2)
  · fin_cases t <;> fin_cases a
    · exact memLp_const 0
    · exact hxi
  · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => asyFdX (ω 0) 1 0 * asyFdE (ω 0) 0) =
        fun ω => ginstMono 0 2 0 0 ω + ginstMono 1 1 0 0 ω := by
      funext ω
      simp [asyFdX, asyFdE, ginstMono]
      ring
    rw [e, integral_add (ginst_int_mono _ _ _ _) (ginst_int_mono _ _ _ _), ginst_E, ginst_E]
    simp [ginst_m2]

end Hansen.PanelData
