/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.Exercises

/-!
# Non-vacuity of the asymptotic normality and trinity results

The hypotheses of the pass-2 theorems are discharged for one concrete model, i.i.d. fair coin
tosses `y_t ∈ {0, 1}` (pass 1's `mlbLaw`, realised on the product space by F4's
`randomSample_coord`), with true mean `θ₀ = 1/2` (`mlbθ₀`) and `Θ = [0, 1]`:

* the M-estimator / quasi-ML model `m(w; θ) = −2(y − θ)²` (the Gaussian log likelihood of
  `N(θ, 1/4)` up to a constant). Its score is `s = 4(y − θ)`, its Hessian `H = −4`, and
  `E s(w; θ₀) = 0`, `E[s²] = 4 = −E H`: the information matrix equality (condition (D)) holds.
  It gives `prop_7_8_instance`, `prop_7_9_instance`, `theorem_22_4_instance` (with
  `ρ = 2(y − θ)²`), and, with the restriction `a(θ) = θ − 1/2` (`r = 1`) and the constrained
  estimator `θ̃ = θ₀`, `prop_7_11_a_instance` and `prop_7_11_instance`;
* pass 1's GMM-for-the-mean model `g(w; θ) = y − θ` (`gmmCoin`) with `Ŵ = W = 1`, giving
  `prop_7_10_instance`.

In each instance a measurable estimator is supplied (Lemma 7.1 via `prop_7_3` / `prop_7_7_exists`),
consistency is proved (Propositions 7.3 and 7.7), the central limit theorem comes from
`eq_7_3_12`, and the conclusion of the theorem is stated for the model.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Miao.StructuralEstimation Econometrics.Asymptotics Econometrics.ErgodicStationary
open Econometrics.SamplingDistributions
open scoped ENNReal

/-! ### The model -/

/-- The sample space of i.i.d. fair coin tosses. -/
noncomputable def instP : Measure (ℕ → Bool × Unit) := Measure.infinitePi fun _ : ℕ => mlbLaw

/-- The `t`-th toss. -/
def instW : ℕ → (ℕ → Bool × Unit) → Bool × Unit := fun t ω => ω t

/-- The outcome `y ∈ {0, 1}` of a toss. -/
def instY (w : Bool × Unit) : ℝ := if w.1 then 1 else 0

/-- The quasi-log-likelihood `m(w; θ) = −2(y − θ)²`. -/
noncomputable def instM (w : Bool × Unit) (θ : Fin 1 → ℝ) : ℝ := -2 * (instY w - θ 0) ^ 2

/-- Its derivative: the score `s(w; θ) = 4(y − θ)`. -/
noncomputable def instDm (w : Bool × Unit) (θ : Fin 1 → ℝ) : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (4 * (instY w - θ 0)) • ContinuousLinearMap.proj 0

/-- The Hessian rows: `H(w; θ) = −4`. -/
noncomputable def instD2 (_w : Bool × Unit) (_θ : Fin 1 → ℝ) (_i : Fin 1) :
    (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (-4 : ℝ) • ContinuousLinearMap.proj 0

/-- The parameter space `Θ = [0, 1]`. -/
def instΘ : Set (Fin 1 → ℝ) := Set.univ.pi fun _ => Set.Icc 0 1

/-- The restriction `a(θ) = θ − 1/2`. -/
noncomputable def instA (θ : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ => θ 0 - 1 / 2

/-- Its Jacobian. -/
noncomputable def instDa (_θ : Fin 1 → ℝ) (_i : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0

/-- The variance `Σ = E[s(w; θ₀)²] = 4`. -/
def instS : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ => 4

theorem inst_isProbabilityMeasure : IsProbabilityMeasure instP := by
  have := mlb_isProbabilityMeasure
  unfold instP
  infer_instance

theorem inst_randomSample : RandomSample instP instW := by
  have := mlb_isProbabilityMeasure
  exact (randomSample_coord mlbLaw).1

/-- Expectations of functions of one toss. -/
theorem inst_integral (h : Bool × Unit → ℝ) :
    ∫ ω, h (instW 0 ω) ∂instP = (h (true, ()) + h (false, ())) / 2 := by
  have := mlb_isProbabilityMeasure
  have hsf := (randomSample_coord mlbLaw).2
  have e := integral_map (μ := instP) (inst_randomSample.measurable 0).aemeasurable
    (measurable_of_countable h).aestronglyMeasurable
  rw [← e]
  have hm : instP.map (instW 0) = mlbLaw := (hsf 0).map_eq
  rw [hm, mlb_integral]

theorem inst_θ₀_mem : mlbθ₀ ∈ instΘ := fun i _ => by
  simp only [mlbθ₀, Set.mem_Icc]
  constructor <;> norm_num

theorem inst_mem {θ : Fin 1 → ℝ} (hθ : θ ∈ instΘ) : 0 ≤ θ 0 ∧ θ 0 ≤ 1 :=
  hθ 0 (Set.mem_univ _)

theorem inst_ball_sub : ball mlbθ₀ (1 / 2) ⊆ instΘ := by
  intro θ hθ i _
  rw [Subsingleton.elim i 0]
  have h := (dist_le_pi_dist θ mlbθ₀ 0).trans_lt (mem_ball.1 hθ)
  rw [Real.dist_eq, abs_lt] at h
  simp only [mlbθ₀] at h
  constructor <;> linarith

theorem inst_y (w : Bool × Unit) : 0 ≤ instY w ∧ instY w ≤ 1 := by
  unfold instY
  split_ifs <;> norm_num

theorem inst_hasStrictFDerivAt_m (w : Bool × Unit) (θ : Fin 1 → ℝ) :
    HasStrictFDerivAt (instM w) (instDm w θ) θ := by
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasStrictFDerivAt
    (x := θ)
  have h := ((h0.const_sub (instY w)).pow 2).const_mul (-2 : ℝ)
  convert h using 1
  · funext v
    simp [instM]
  · ext v
    simp [instDm]
    ring

theorem inst_hasFDerivAt_s (w : Bool × Unit) (θ : Fin 1 → ℝ) (i : Fin 1) :
    HasFDerivAt (fun θ' => instDm w θ' (Pi.single i 1)) (instD2 w θ i) θ := by
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
    (x := θ)
  have h := (h0.const_sub (instY w)).const_mul (4 : ℝ)
  convert h using 1
  · funext θ'
    simp [instDm]
  · ext v
    simp [instD2]

theorem inst_jac (w : Bool × Unit) (θ : Fin 1 → ℝ) (i j : Fin 1) :
    gm_jacobian (instD2 w θ) i j = -4 := by
  rw [Subsingleton.elim j 0]
  simp [gm_jacobian, instD2]

theorem inst_score (w : Bool × Unit) (θ : Fin 1 → ℝ) (i : Fin 1) :
    instDm w θ (Pi.single i 1) = 4 * (instY w - θ 0) := by
  rw [Subsingleton.elim i 0]
  simp [instDm]

theorem inst_popJac (θ : Fin 1 → ℝ) : gm_popJac instP instW instD2 θ = -instS := by
  have := inst_isProbabilityMeasure
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [gm_popJac, inst_jac, instS]

theorem inst_covMat :
    gm_covMat instP instW (fun x i => instDm x mlbθ₀ (Pi.single i 1)) = instS := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp only [gm_covMat, Matrix.of_apply, inst_score]
  rw [inst_integral (fun w => 4 * (instY w - mlbθ₀ 0) * (4 * (instY w - mlbθ₀ 0)))]
  simp [instY, mlbθ₀, instS]
  norm_num

theorem inst_S_posDef : instS.PosDef :=
  Matrix.posDef_diagonal_iff.2 fun _ => by norm_num

theorem inst_mean (i : Fin 1) : ∫ ω, instDm (instW 0 ω) mlbθ₀ (Pi.single i 1) ∂instP = 0 := by
  simp only [inst_score]
  rw [inst_integral (fun w => 4 * (instY w - mlbθ₀ 0))]
  simp [instY, mlbθ₀]
  norm_num

theorem inst_L2 (i : Fin 1) :
    MemLp (fun ω => instDm (instW 0 ω) mlbθ₀ (Pi.single i 1)) 2 instP := by
  have := inst_isProbabilityMeasure
  refine MemLp.of_bound ((measurable_of_countable (fun w => instDm w mlbθ₀ (Pi.single i 1))).comp
    (inst_randomSample.measurable 0)).aestronglyMeasurable 4 (ae_of_all _ fun ω => ?_)
  rw [inst_score, Real.norm_eq_abs, abs_le]
  obtain ⟨h0, h1⟩ := inst_y (instW 0 ω)
  simp only [mlbθ₀]
  constructor <;> linarith

theorem inst_θ_eq {θ : Fin 1 → ℝ} (h : θ 0 = 1 / 2) : θ = mlbθ₀ :=
  funext fun i => by rw [Subsingleton.elim i 0, h]; rfl

/-- `E m(w; θ) = −(1 − t)² − t²` with `t = θ`. -/
theorem inst_popM (θ : Fin 1 → ℝ) :
    ∫ ω, instM (instW 0 ω) θ ∂instP = -((1 - θ 0) ^ 2 + θ 0 ^ 2) := by
  rw [inst_integral (fun w => instM w θ)]
  simp [instM, instY]
  ring

theorem inst_bound {w : Bool × Unit} {θ : Fin 1 → ℝ} (hθ : θ ∈ instΘ) : |instM w θ| ≤ 2 := by
  obtain ⟨h0, h1⟩ := inst_mem hθ
  obtain ⟨y0, y1⟩ := inst_y w
  have hb : (instY w - θ 0) ^ 2 ≤ 1 := by nlinarith
  unfold instM
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (instY w - θ 0)]

/-- The M-estimator of the coin model exists measurably and every M-estimator is consistent
(Proposition 7.3). -/
theorem inst_mest :
    (∃ θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ), (∀ n, Measurable (θh n)) ∧
        IsExtremumEstimator (mObjective instM instW) instΘ θh) ∧
      ∀ θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ),
        IsExtremumEstimator (mObjective instM instW) instΘ θh →
        TendstoInMeasure instP θh atTop (fun _ => mlbθ₀) := by
  have := inst_isProbabilityMeasure
  obtain ⟨hst, herg⟩ := erg_randomSample inst_randomSample
  refine prop_7_3 inst_randomSample.measurable hst herg (isCompact_univ_pi fun _ => isCompact_Icc)
    (fun w => by unfold instM; fun_prop) (fun θ _ => measurable_of_countable _) inst_θ₀_mem
    (fun θ _ hne => ?_) (d := fun _ => 2) (integrable_const _) (fun w θ hθ => inst_bound hθ)
  rw [inst_popM, inst_popM]
  have h : θ 0 - 1 / 2 ≠ 0 := fun h => hne (inst_θ_eq (by linarith))
  have := sq_pos_of_ne_zero h
  simp only [mlbθ₀]
  nlinarith

theorem inst_jac_continuous (x : Bool × Unit) (i j : Fin 1) (s : Set (Fin 1 → ℝ)) :
    ContinuousOn (fun θ => gm_jacobian (instD2 x θ) i j) s := by
  simp only [inst_jac]
  exact continuousOn_const

theorem inst_det : (gm_popJac instP instW instD2 mlbθ₀).det ≠ 0 := by
  rw [inst_popJac, Matrix.det_neg, instS, Matrix.det_diagonal]
  norm_num

theorem inst_clt [IsProbabilityMeasure instP] :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
    (Real.sqrt n • gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1)) n ω mlbθ₀))
    atTop id (fun _ => instP) (multivariateGaussian 0 instS) := by
  have h := eq_7_3_12 inst_randomSample (s := fun x θ i => instDm x θ (Pi.single i 1))
    (measurable_of_countable _) inst_L2 inst_mean
  rwa [inst_covMat] at h

/-- Non-vacuity of **Proposition 7.8** (`prop_7_8`): in the coin model a measurable M-estimator
exists and all hypotheses hold, so its Taylor expansion and limit law follow. -/
theorem prop_7_8_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator (mObjective instM instW) instΘ θh ∧
    TendstoInMeasure instP (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀)) +
      mulVecE (gm_popJac instP instW instD2 mlbθ₀)⁻¹ (WithLp.toLp 2 (Real.sqrt n •
        gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1)) n ω mlbθ₀))) atTop 0 ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀)))
      atTop (fun ω => -mulVecE (gm_popJac instP instW instD2 mlbθ₀)⁻¹ (id ω)) (fun _ => instP)
      (multivariateGaussian 0 instS) ∧
    HasLaw (fun ω => -mulVecE (gm_popJac instP instW instD2 mlbθ₀)⁻¹ (id ω))
      (multivariateGaussian 0 ((gm_popJac instP instW instD2 mlbθ₀)⁻¹ * instS *
        ((gm_popJac instP instW instD2 mlbθ₀)⁻¹).transpose)) (multivariateGaussian 0 instS) := by
  have := inst_isProbabilityMeasure
  obtain ⟨⟨θh, hm, hθh⟩, hcons⟩ := inst_mest
  obtain ⟨hst, herg⟩ := erg_randomSample inst_randomSample
  exact ⟨this, θh, hm, hθh, prop_7_8 (P' := multivariateGaussian 0 instS)
    inst_randomSample.measurable
    hst herg hθh hm (hcons θh hθh) inst_ball_sub
    (fun x θ _ => (inst_hasStrictFDerivAt_m x θ).hasFDerivAt)
    (fun x θ _ i => inst_hasFDerivAt_s x θ i) (ρ := 1 / 4) (by norm_num) (by norm_num)
    (fun x i j => inst_jac_continuous x i j _)
    (fun θ _ i j => by simp only [inst_jac]; exact measurable_const)
    inst_S_posDef.posSemidef HasLaw.id inst_clt (d := fun _ => 4) (integrable_const _)
    (fun x θ _ i j => by rw [inst_jac]; norm_num) inst_det⟩

/-- Non-vacuity of **Proposition 7.9** (`prop_7_9`): the coin model with `m = −2(y − θ)²` has
`E s(w; θ₀) = 0` and `−E H = E[ss'] = 4` (the information matrix equality), and all other
hypotheses hold. -/
theorem prop_7_9_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator (mObjective instM instW) instΘ θh ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀))) atTop
      id (fun _ => instP) (multivariateGaussian 0 (-(gm_popJac instP instW instD2 mlbθ₀)⁻¹)) ∧
    -(gm_popJac instP instW instD2 mlbθ₀)⁻¹ =
      (gm_covMat instP instW fun x i => instDm x mlbθ₀ (Pi.single i 1))⁻¹ := by
  have := inst_isProbabilityMeasure
  obtain ⟨⟨θh, hm, hθh⟩, hcons⟩ := inst_mest
  obtain ⟨h1, h2⟩ := prop_7_9 inst_randomSample hθh hm (hcons θh hθh) inst_ball_sub
    (fun x θ _ => (inst_hasStrictFDerivAt_m x θ).hasFDerivAt)
    (fun x θ _ i => inst_hasFDerivAt_s x θ i) (ρ := 1 / 4) (by norm_num) (by norm_num)
    (fun x i j => inst_jac_continuous x i j _)
    (fun θ _ i j => by simp only [inst_jac]; exact measurable_const)
    (measurable_of_countable _) inst_L2 inst_mean
    (by rw [inst_popJac, inst_covMat, neg_neg]) (d := fun _ => 4) (integrable_const _)
    (fun x θ _ i j => by rw [inst_jac]; norm_num) inst_det
  exact ⟨this, θh, hm, hθh, h1, h2⟩

/-! ### Hansen's Theorem 22.4: `ρ = 2(y − θ)²` -/

theorem inst_jac_neg (x : Bool × Unit) (θ : Fin 1 → ℝ) (i j : Fin 1) :
    gm_jacobian (fun i => -instD2 x θ i) i j = 4 := by
  rw [Subsingleton.elim j 0]
  simp [gm_jacobian, instD2]

theorem inst_popJac_neg :
    gm_popJac instP instW (fun x θ i => -instD2 x θ i) mlbθ₀ = instS := by
  have := inst_isProbabilityMeasure
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [gm_popJac, inst_jac_neg, instS]

theorem inst_norm_Dm (w : Bool × Unit) {θ : Fin 1 → ℝ} (hθ : θ ∈ instΘ) :
    ‖-instDm w θ‖ ≤ 4 := by
  obtain ⟨h0, h1⟩ := inst_mem hθ
  obtain ⟨y0, y1⟩ := inst_y w
  rw [norm_neg, instDm, norm_smul]
  have hp : ‖(ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa using norm_le_pi_norm x 0
  have ha : ‖4 * (instY w - θ 0)‖ ≤ 4 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  calc ‖4 * (instY w - θ 0)‖ * ‖(ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)‖
      ≤ 4 * 1 := mul_le_mul ha hp (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

/-- Non-vacuity of **Hansen's Theorem 22.4** (`theorem_22_4`): i.i.d. fair coin tosses with
`ρ(Y, θ) = 2(Y − θ)²` on `Θ = [0, 1]` (`Q = Ω = 4`) satisfy all its hypotheses. -/
theorem theorem_22_4_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧
    IsMEstimatorMin (mObjective (fun w θ => -instM w θ) instW) instΘ θh ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀))) atTop
      id (fun _ => instP) (multivariateGaussian 0
        ((gm_popJac instP instW (fun x θ i => -instD2 x θ i) mlbθ₀)⁻¹ *
          (gm_covMat instP instW fun x i => (-instDm x mlbθ₀) (Pi.single i 1)) *
          (gm_popJac instP instW (fun x θ i => -instD2 x θ i) mlbθ₀)⁻¹)) := by
  have := inst_isProbabilityMeasure
  obtain ⟨⟨θh, hm, hθh⟩, hcons⟩ := inst_mest
  have hmin : IsMEstimatorMin (mObjective (fun w θ => -instM w θ) instW) instΘ θh := by
    rw [isMEstimatorMin_iff]
    have e : (fun n ω θ => -mObjective (fun w θ => -instM w θ) instW n ω θ) =
        mObjective instM instW := by
      funext n ω θ
      rw [mObjective_neg, neg_neg]
    rw [e]
    exact hθh
  have hball : ball mlbθ₀ (1 / 2) ⊆ instΘ := inst_ball_sub
  have hDm : (fun ω => -instDm (instW 0 ω) mlbθ₀) =
      fun ω => (-(4 * (instY (instW 0 ω) - mlbθ₀ 0))) • ContinuousLinearMap.proj 0 := by
    funext ω
    simp only [instDm]
    exact (neg_smul _ _).symm
  refine ⟨this, θh, hm, hmin, theorem_22_4 (ρf := fun w θ => -instM w θ)
    (Dρ := fun w θ => -instDm w θ) (D2ρ := fun w θ i => -instD2 w θ i)
    inst_randomSample hmin hm (hcons θh hθh)
    (fun θ hθ => ?_) (by norm_num : (0 : ℝ) < 1 / 2) hball
    (fun x θ _ => (inst_hasStrictFDerivAt_m x θ).hasFDerivAt.neg)
    (fun x θ _ i => (inst_hasFDerivAt_s x θ i).neg) (fun θ hθ => ?_) ?_
    (b := fun _ => 4) (integrable_const _) (fun ω θ hθ => inst_norm_Dm _ (hball hθ))
    (ρ₀ := 1 / 4) (by norm_num) (by norm_num)
    (fun x i j => by simp only [inst_jac_neg]; exact continuousOn_const)
    (fun θ _ i j => by simp only [inst_jac_neg]; exact measurable_const)
    (d := fun _ => 4) (integrable_const _) (fun x θ _ i j => by rw [inst_jac_neg]; norm_num)
    (measurable_of_countable _) (fun i => (inst_L2 i).neg) ?_⟩
  · rw [integral_neg, integral_neg, neg_le_neg_iff, inst_popM, inst_popM]
    obtain ⟨h0, h1⟩ := inst_mem hθ
    simp only [mlbθ₀]
    nlinarith [sq_nonneg (θ 0 - 1 / 2)]
  · refine Integrable.of_bound (C := 2) ((measurable_of_countable
      (fun w => -instM w θ)).comp (inst_randomSample.measurable 0)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_neg]
    exact inst_bound (hball hθ)
  · rw [hDm]
    exact (((measurable_of_countable fun w => -(4 * (instY w - mlbθ₀ 0))).comp
      (inst_randomSample.measurable 0)).aestronglyMeasurable).smul_const _
  · rw [inst_popJac_neg]
    exact inst_S_posDef

/-! ### Proposition 7.10: GMM for the mean -/

/-- The moment derivative `∂g/∂θ = −1`. -/
noncomputable def instDg (_w : Bool × Unit) (_θ : Fin 1 → ℝ) (_i : Fin 1) :
    (Fin 1 → ℝ) →L[ℝ] ℝ :=
  -ContinuousLinearMap.proj 0

theorem inst_jac_g (x : Bool × Unit) (θ : Fin 1 → ℝ) (i j : Fin 1) :
    gm_jacobian (instDg x θ) i j = -1 := by
  rw [Subsingleton.elim j 0]
  simp [gm_jacobian, instDg]

theorem inst_gmm_pop (θ : Fin 1 → ℝ) :
    gm_popMoment instP instW gmmCoin θ = fun _ => 1 / 2 - θ 0 := by
  funext i
  simp only [gm_popMoment]
  rw [inst_integral (fun w => gmmCoin w θ i)]
  simp only [gmmCoin, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Every GMM estimator of the coin mean on `[0, 1]` is consistent (Proposition 7.7, as in
pass 1's `gmm_instance`). -/
theorem inst_gmm_cons {θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)}
    (hθh : IsExtremumEstimator (gmmObjective instW gmmCoin fun _ _ => 1) instΘ θh) :
    TendstoInMeasure instP θh atTop (fun _ => mlbθ₀) := by
  have := inst_isProbabilityMeasure
  obtain ⟨hst, herg⟩ := erg_randomSample inst_randomSample
  refine prop_7_7 (Wh := fun _ _ => 1) (W := 1) inst_randomSample.measurable hst herg
    Matrix.PosDef.one (an_plimMat_const 1) inst_θ₀_mem ?_
    (isCompact_univ_pi fun _ => isCompact_Icc) (fun w => ?_)
    (fun θ _ => measurable_of_countable _) (fun θ hθ hne h0 => ?_) ?_ hθh
  · rw [inst_gmm_pop]
    funext i
    simp [mlbθ₀]
  · refine continuousOn_pi.2 fun i => ?_
    exact (continuous_const.sub (continuous_apply 0)).continuousOn
  · rw [inst_gmm_pop] at h0
    have h1 : 1 / 2 - θ 0 = 0 := congrFun h0 0
    exact hne (inst_θ_eq (by linarith))
  · refine ⟨fun _ => 2, measurable_const, integrable_const _, fun w θ hθ => ?_⟩
    obtain ⟨h0, h1⟩ := inst_mem hθ
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    unfold gmmCoin
    split_ifs <;> constructor <;> linarith

theorem inst_gmm_L2 (i : Fin 1) : MemLp (fun ω => gmmCoin (instW 0 ω) mlbθ₀ i) 2 instP := by
  have := inst_isProbabilityMeasure
  refine MemLp.of_bound ((measurable_of_countable (fun w => gmmCoin w mlbθ₀ i)).comp
    (inst_randomSample.measurable 0)).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]
  unfold gmmCoin mlbθ₀
  split_ifs <;> constructor <;> norm_num

theorem inst_gmm_popJac : gm_popJac instP instW instDg mlbθ₀ = -1 := by
  have := inst_isProbabilityMeasure
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [gm_popJac, inst_jac_g]

/-- Non-vacuity of **Proposition 7.10** (`prop_7_10`): GMM for the mean of i.i.d. fair coin
tosses (`g(w; θ) = y − θ`, `Ŵ = W = 1`, `Θ = [0, 1]`, `G = −1`) satisfies all its hypotheses. -/
theorem prop_7_10_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator (gmmObjective instW gmmCoin fun _ _ => 1)
      instΘ θh ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀))) atTop
      (fun ω => -mulVecE (gm_M (gm_popJac instP instW instDg mlbθ₀) 1) (id ω)) (fun _ => instP)
      (multivariateGaussian 0 (gm_covMat instP instW fun x => gmmCoin x mlbθ₀)) ∧
    HasLaw (fun ω => -mulVecE (gm_M (gm_popJac instP instW instDg mlbθ₀) 1) (id ω))
      (multivariateGaussian 0 (((gm_popJac instP instW instDg mlbθ₀).transpose * 1 *
        gm_popJac instP instW instDg mlbθ₀)⁻¹ *
        ((gm_popJac instP instW instDg mlbθ₀).transpose * 1 *
          (gm_covMat instP instW fun x => gmmCoin x mlbθ₀) * 1 *
          gm_popJac instP instW instDg mlbθ₀) *
        ((gm_popJac instP instW instDg mlbθ₀).transpose * 1 *
          gm_popJac instP instW instDg mlbθ₀)⁻¹))
      (multivariateGaussian 0 (gm_covMat instP instW fun x => gmmCoin x mlbθ₀)) := by
  have := inst_isProbabilityMeasure
  obtain ⟨hst, herg⟩ := erg_randomSample inst_randomSample
  obtain ⟨θh, hm, hθh⟩ := prop_7_7_exists (g := gmmCoin)
    (Wh := fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
    inst_randomSample.measurable (fun _ _ _ => measurable_const) ⟨mlbθ₀, inst_θ₀_mem⟩
    (isCompact_univ_pi fun _ => isCompact_Icc)
    (fun w => continuousOn_pi.2 fun i => (continuous_const.sub (continuous_apply 0)).continuousOn)
    (fun θ _ => measurable_of_countable _)
  have hclt := eq_7_3_12 inst_randomSample (s := gmmCoin) (measurable_of_countable _)
    inst_gmm_L2 (fun i => by
      rw [inst_integral (fun w => gmmCoin w mlbθ₀ i)]
      simp [gmmCoin, mlbθ₀]
      norm_num)
  have hS : (gm_covMat instP instW fun x => gmmCoin x mlbθ₀).PosSemidef :=
    gm_covMat_posSemidef (u := fun x => gmmCoin x mlbθ₀) inst_gmm_L2
  have hd : ∀ x, ∀ θ ∈ ball mlbθ₀ (1 / 2), ∀ i,
      HasFDerivAt (fun θ' => gmmCoin x θ' i) (instDg x θ i) θ := by
    intro x θ _ i
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
      (x := θ)
    have h := h0.const_sub (if x.1 then (1 : ℝ) else 0)
    convert h using 1
    · funext θ'
      simp [gmmCoin]
    · simp [instDg]
  have hrank : Function.Injective (gm_popJac instP instW instDg mlbθ₀).mulVec := by
    rw [inst_gmm_popJac]
    intro a b h
    simpa [Matrix.neg_mulVec] using h
  obtain ⟨h2, h3⟩ := prop_7_10 (P' := multivariateGaussian 0
    (gm_covMat instP instW fun x => gmmCoin x mlbθ₀)) inst_randomSample.measurable hst herg
    (fun _ _ => Matrix.isSymm_one) Matrix.PosDef.one (an_plimMat_const 1) hθh hm
    (inst_gmm_cons hθh) inst_ball_sub hd (ρ := 1 / 4) (by norm_num) (by norm_num)
    (fun x i j => by simp only [inst_jac_g]; exact continuousOn_const)
    (fun θ _ i j => by simp only [inst_jac_g]; exact measurable_const) hS HasLaw.id hclt
    (d := fun _ => 1) (integrable_const _) (fun x θ _ i j => by rw [inst_jac_g]; norm_num) hrank
  exact ⟨this, θh, hm, hθh, h2, h3⟩

/-! ### The trinity: the restriction `θ = 1/2` -/

theorem inst_hasStrictFDerivAt_a (θ : Fin 1 → ℝ) (i : Fin 1) :
    HasStrictFDerivAt (fun θ' => instA θ' i) (instDa θ i) θ := by
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasStrictFDerivAt
    (x := θ)
  exact h0.sub_const (1 / 2)

theorem inst_jac_a (θ : Fin 1 → ℝ) (i j : Fin 1) : gm_jacobian (instDa θ) i j = 1 := by
  rw [Subsingleton.elim j 0]
  simp [gm_jacobian, instDa]

theorem inst_rank : Function.Injective (gm_jacobian (instDa mlbθ₀)).transpose.mulVec := by
  intro u v h
  funext i
  have := congrFun h i
  rw [Subsingleton.elim i 0] at this ⊢
  simpa [Matrix.mulVec, dotProduct, inst_jac_a] using this

theorem inst_θt : IsExtremumEstimator (mObjective instM instW) (instΘ ∩ {θ | instA θ = 0})
    (fun _ _ => mlbθ₀) := by
  have ha : instA mlbθ₀ = 0 := by
    funext i
    simp [instA, mlbθ₀]
  refine fun n ω => ⟨⟨inst_θ₀_mem, ha⟩, fun θ hθ => ?_⟩
  have h : θ 0 - 1 / 2 = 0 := congrFun hθ.2 0
  rw [Set.mem_ofPred_eq, inst_θ_eq (by linarith : θ 0 = 1 / 2)]

theorem inst_hu (i j : Fin 1) :
    UnifTendstoInProb instP (fun n ω θ => gm_sampleJac instW instD2 n ω θ i j)
      (fun θ => gm_popJac instP instW instD2 θ i j) (ball mlbθ₀ (1 / 4)) ∧
      ContinuousAt (fun θ => gm_popJac instP instW instD2 θ i j) mlbθ₀ := by
  have := inst_isProbabilityMeasure
  obtain ⟨hst, herg⟩ := erg_randomSample inst_randomSample
  exact an_hessian_unif inst_randomSample.measurable hst herg (ρ := 1 / 4) (by norm_num)
    (fun x i j => inst_jac_continuous x i j _)
    (fun θ _ i j => by simp only [inst_jac]; exact measurable_const) (d := fun _ => 4)
    (integrable_const _) (fun x θ _ i j => by rw [inst_jac]; norm_num) i j

theorem inst_ball_sub' : ball mlbθ₀ (1 / 4) ⊆ instΘ :=
  (ball_subset_ball (by norm_num)).trans inst_ball_sub

theorem inst_const_cons :
    TendstoInMeasure instP (fun (_ : ℕ) (_ : ℕ → Bool × Unit) => mlbθ₀) atTop
      (fun _ => mlbθ₀) := by
  have := inst_isProbabilityMeasure
  exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (ae_of_all _ fun _ => tendsto_const_nhds)

/-- Non-vacuity of **Proposition 7.11 (a)** (`prop_7_11_a`): the coin model with
`m = −2(y − θ)²` (so `Ψ(θ₀) = −Σ = −4`, condition (D)), the restriction `a(θ) = θ − 1/2`
(`r = 1`, `A₀ = 1`) and the constrained estimator `θ̃ = θ₀` satisfies all its hypotheses. -/
theorem prop_7_11_a_instance : ∃ (_ : IsProbabilityMeasure instP)
    (γ : ℕ → (ℕ → Bool × Unit) → Fin 1 → ℝ),
    Tendsto (fun n => instP {ω | gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1))
      n ω mlbθ₀ + (gm_jacobian (instDa mlbθ₀)).transpose.mulVec (γ n ω) ≠ 0}) atTop (𝓝 0) ∧
    TendstoInMeasure instP (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (mlbθ₀ - mlbθ₀)) -
      mulVecE (instS⁻¹ - instS⁻¹ * (gm_jacobian (instDa mlbθ₀)).transpose *
        (gm_jacobian (instDa mlbθ₀) * instS⁻¹ * (gm_jacobian (instDa mlbθ₀)).transpose)⁻¹ *
        gm_jacobian (instDa mlbθ₀) * instS⁻¹)
        (WithLp.toLp 2 (Real.sqrt n •
          gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1)) n ω mlbθ₀))) atTop 0 ∧
    TendstoInMeasure instP (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • γ n ω) +
      mulVecE ((gm_jacobian (instDa mlbθ₀) * instS⁻¹ * (gm_jacobian (instDa mlbθ₀)).transpose)⁻¹ *
        gm_jacobian (instDa mlbθ₀) * instS⁻¹)
        (WithLp.toLp 2 (Real.sqrt n •
          gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1)) n ω mlbθ₀))) atTop 0 := by
  have := inst_isProbabilityMeasure
  obtain ⟨γ, h1, h2, h3⟩ := prop_7_11_a (P' := multivariateGaussian 0 instS) (a := instA)
    (Da := instDa) inst_θt inst_const_cons (by norm_num : (0 : ℝ) < 1 / 4) inst_ball_sub'
    (fun x θ _ => inst_hasStrictFDerivAt_m x θ) (fun x θ _ i => inst_hasFDerivAt_s x θ i)
    inst_S_posDef inst_clt (fun i j => (inst_hu i j).1) (fun i j => (inst_hu i j).2)
    (inst_popJac mlbθ₀) (by funext i; simp [instA, mlbθ₀])
    (fun θ _ i => inst_hasStrictFDerivAt_a θ i)
    (fun i j => by simp only [inst_jac_a]; exact continuousAt_const) inst_rank
  exact ⟨this, γ, h1, h2, h3⟩

/-- Non-vacuity of **Proposition 7.11 (b), (c)** (`prop_7_11`): in the coin model with
`m = −2(y − θ)²`, `a(θ) = θ − 1/2`, the measurable M-estimator `θ̂`, `θ̃ = θ₀` and
`Σ̂ = Σ̃ = Σ = 4`, all hypotheses hold, so the Wald, LM and LR statistics are each
`q*(dₙ) + o_p` with `q*(Z) ~ χ²(1)`. -/
theorem prop_7_11_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator (mObjective instM instW) instΘ θh ∧
    let d : ℕ → (ℕ → Bool × Unit) → EuclideanSpace ℝ (Fin 1) := fun n ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1)) n ω mlbθ₀)
    let W : ℕ → (ℕ → Bool × Unit) → ℝ := fun n ω => (n : ℝ) * (instA (θh n ω) ⬝ᵥ
      ((gm_jacobian (instDa (θh n ω)) * instS⁻¹ *
        (gm_jacobian (instDa (θh n ω))).transpose)⁻¹.mulVec (instA (θh n ω))))
    let LM : ℕ → (ℕ → Bool × Unit) → ℝ := fun n ω => (n : ℝ) *
      (gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1)) n ω mlbθ₀ ⬝ᵥ
        instS⁻¹.mulVec (gm_sampleMoment instW (fun x θ i => instDm x θ (Pi.single i 1)) n ω
          mlbθ₀))
    let LR : ℕ → (ℕ → Bool × Unit) → ℝ := fun n ω => 2 * (n : ℝ) *
      (mObjective instM instW n ω (θh n ω) - mObjective instM instW n ω mlbθ₀)
    TendstoInMeasure instP (fun n ω => W n ω - trinQ (gm_jacobian (instDa mlbθ₀)) instS (d n ω))
      atTop 0 ∧
    TendstoInMeasure instP (fun n ω => LM n ω - trinQ (gm_jacobian (instDa mlbθ₀)) instS (d n ω))
      atTop 0 ∧
    TendstoInMeasure instP (fun n ω => LR n ω - trinQ (gm_jacobian (instDa mlbθ₀)) instS (d n ω))
      atTop 0 ∧
    HasLaw (fun ω => trinQ (gm_jacobian (instDa mlbθ₀)) instS (id ω)) (chiSq 1)
      (multivariateGaussian 0 instS) ∧
    ((∀ n, AEMeasurable (W n) instP) → TendstoInDistribution W atTop
      (fun ω => trinQ (gm_jacobian (instDa mlbθ₀)) instS (id ω)) (fun _ => instP)
      (multivariateGaussian 0 instS)) ∧
    ((∀ n, AEMeasurable (LM n) instP) → TendstoInDistribution LM atTop
      (fun ω => trinQ (gm_jacobian (instDa mlbθ₀)) instS (id ω)) (fun _ => instP)
      (multivariateGaussian 0 instS)) ∧
    ((∀ n, AEMeasurable (LR n) instP) → TendstoInDistribution LR atTop
      (fun ω => trinQ (gm_jacobian (instDa mlbθ₀)) instS (id ω)) (fun _ => instP)
      (multivariateGaussian 0 instS)) := by
  have := inst_isProbabilityMeasure
  obtain ⟨⟨θh, hm, hθh⟩, hcons⟩ := inst_mest
  refine ⟨this, θh, hm, hθh, ?_⟩
  exact prop_7_11 (P' := multivariateGaussian 0 instS) (a := instA) (Da := instDa)
    (by norm_num : 0 < 1) hθh hm inst_θt (hcons θh hθh) inst_const_cons
    (by norm_num : (0 : ℝ) < 1 / 4) inst_ball_sub'
    (fun x θ _ => inst_hasStrictFDerivAt_m x θ) (fun x θ _ i => inst_hasFDerivAt_s x θ i)
    inst_S_posDef HasLaw.id inst_clt (fun i j => (inst_hu i j).1) (fun i j => (inst_hu i j).2)
    (inst_popJac mlbθ₀) (by funext i; simp [instA, mlbθ₀])
    (fun θ _ i => inst_hasStrictFDerivAt_a θ i)
    (fun i j => by simp only [inst_jac_a]; exact continuousAt_const) inst_rank
    (an_plimMat_const instS) (an_plimMat_const instS)

end Econometrics.ExtremumEstimators
