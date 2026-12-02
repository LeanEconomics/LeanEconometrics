/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANGMM.Tests
import EMFExtremumEstimators.Instances
import HAYExtremumEstimators.NLSGMM
import HANResampling.Moments

/-!
# Nonlinear GMM, the bootstrap for GMM and conditional moments (Hansen §§13.25–13.27)

Hansen, *Econometrics* (2022), §§13.25–13.27, pp. 432–435.

* **Proposition 13.1** (`prop_13_1`): Hansen states it "under general regularity conditions" and
  omits the proof. We supply the conditions (corrections, departure): an i.i.d. sample, a compact
  parameter set `B` containing `β` in its interior (a ball), `g(w; ·)` continuous on `B` and
  differentiable near `β` with a continuous, dominated Jacobian, identification
  (`E g(β') = 0` only at `β`), an integrable envelope, `E‖g(β)‖² < ∞`, `Q = E[∂g/∂β']` of full
  column rank and `Ŵ →p W > 0` (symmetric). Consistency is Hayashi's Proposition 7.7
  (F6 `prop_7_7`) and
  the distribution F6's `prop_13_1`; `V_β = (Q'WQ)⁻¹Q'WΩWQ(Q'WQ)⁻¹`, `Ω = E[gg']`, and with
  `W = Ω⁻¹`, `V_β = (Q'Ω⁻¹Q)⁻¹` (`prop_13_1_efficient`). Non-vacuity: `prop_13_1_instance` (GMM for
  the mean of fair coin tosses).
* §13.26, Hall–Horowitz recentring: in the bootstrap universe `E*[g(Wᵢ*, β̂)] = ḡₙ(β̂)`, so the
  recentred moments `gᵢ*(β̂) − ḡₙ(β̂)` have bootstrap mean zero at the bootstrap "true value" `β̂`
  (`gnl_boot_recentred`, Hansen Chapter 10's `eq_10_10`), as do their bootstrap averages
  (`gnl_boot_recentred_mean`); the recentred linear GMM bootstrap estimator
  `β̂** = (X*'Z*W*Z*'X*)⁻¹X*'Z*W*(Z*'Y* − Z'ê)` minimises the recentred criterion `J**`
  (`gnl_boot_linear`). The bootstrap asymptotics of GMM are beyond Hansen Chapter 10 (which covers
  the mean and least squares): not formalised.
* §13.27, conditional moments: `E[e(β) | Z] = 0` implies `E[φ(Z)e(β)] = 0` for every instrument
  function `φ` (`gnl_cond_to_uncond`, Hayashi Chapter 7's `ngmm_orth_of_condMean`); in the linear
  model `R = E[∂e/∂β | Z] = −E[X | Z]`, so the optimal instrument is `σ⁻²E[X | Z]`
  (`gnl_optimal_instrument_linear`), and in linear regression (`X = Z`) the GMM estimator with the
  optimal instrument `σᵢ⁻²Xᵢ` is GLS (`gnl_optimal_gls`). Chamberlain's (1987) optimality of `Aᵢ` is
  cited by Hansen: not formalised.
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Metric Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open Miao.StructuralEstimation Hayashi.SingleEquationGMM

/-! ### Proposition 13.1 -/

/-- Hansen, **Proposition 13.1** (p. 432), with the regularity conditions supplied (see the module
docstring; corrections): for a measurable GMM estimator `β̂` (a maximiser of `−½ ḡₙ'Ŵḡₙ` over the
compact `B`, equivalently a minimiser of `J`), `β̂ →p β` and
`√n(β̂ − β) →d N(0, (Q'WQ)⁻¹(Q'WΩWQ)(Q'WQ)⁻¹)`, `Q = E[∂g(β)/∂β']`, `Ω = E[g(β)g(β)']`.
(Consistency: F6 `prop_7_7`; distribution: F6 `prop_13_1`.) -/
theorem prop_13_1 {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → E} (hW : RandomSample P W) {p K : ℕ}
    {B : Set (Fin p → ℝ)} (hB : IsCompact B) {g : E → (Fin p → ℝ) → Fin K → ℝ}
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {Wm : Matrix (Fin K) (Fin K) ℝ}
    (hWs : ∀ n ω, (Wh n ω).IsSymm) (hWp : Wm.PosDef) (hWh : PlimMat P Wh Wm)
    {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : Econometrics.ExtremumEstimators.IsExtremumEstimator
      (Econometrics.ExtremumEstimators.gmmObjective W g Wh) B θh)
    (hθm : ∀ n, Measurable (θh n)) {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ B)
    (hc : ∀ w, ContinuousOn (g w) B) (hm : ∀ θ ∈ B, Measurable fun w => g w θ)
    (hid0 : gm_popMoment P W g θ₀ = 0) (hid : ∀ θ ∈ B, θ ≠ θ₀ → gm_popMoment P W g θ ≠ 0)
    (hdomB : Assumption_12_1_7 P W g B) {r : ℝ} (hball : ball θ₀ r ⊆ B)
    {Dg : E → (Fin p → ℝ) → Fin K → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i, HasFDerivAt (fun θ' => g x θ' i) (Dg x θ i) θ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hGc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (Dg x θ) i j) (closedBall θ₀ ρ))
    (hGm : ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, Measurable fun x => gm_jacobian (Dg x θ) i j)
    (hgm : Measurable fun x => g x θ₀) (hL2 : ∀ i, MemLp (fun ω => g (W 0 ω) θ₀ i) 2 P)
    {d : E → ℝ} (hdi : Integrable (fun ω => d (W 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, |gm_jacobian (Dg x θ) i j| ≤ d x)
    (hrank : Function.Injective (gm_popJac P W Dg θ₀).mulVec) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) ∧
      TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)))
        atTop id (fun _ => P) (multivariateGaussian 0
          (sandwich (gm_popJac P W Dg θ₀) Wm (gm_covMat P W (fun x => g x θ₀)))) := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  have hcons := Econometrics.ExtremumEstimators.prop_7_7 hW.measurable hst herg hWp hWh hθ₀
    hid0 hB hc hm hid hdomB hθh
  refine ⟨hcons, ?_⟩
  have hmean : ∀ i, ∫ ω, g (W 0 ω) θ₀ i ∂P = 0 := fun i => by
    have := congrFun hid0 i
    simpa [gm_popMoment] using this
  exact Econometrics.ExtremumEstimators.prop_13_1 hW hWs hWp hWh hθh hθm hcons hball hd hρ hρr
    hGc hGm hgm hL2 hmean hdi hdom hrank

/-- Hansen, Proposition 13.1, efficient weight (p. 432): with `W = Ω⁻¹` (`Ω > 0`) the asymptotic
variance is `(Q'Ω⁻¹Q)⁻¹` (`Q` of full column rank). -/
theorem prop_13_1_efficient {p K : ℕ} (Q : Matrix (Fin K) (Fin p) ℝ)
    (hQ : Function.Injective Q.mulVec) {Om : Matrix (Fin K) (Fin K) ℝ} (hOm : Om.PosDef) :
    sandwich Q Om⁻¹ Om = (Qᵀ * Om⁻¹ * Q)⁻¹ := by
  have hr := (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective Q).2 hQ
  exact gEff_sandwich_inv Q hOm.det_pos.ne' (gasy_QW_posDef hOm.inv hr).det_pos.ne'

open Econometrics.ExtremumEstimators in
/-- Non-vacuity of **Proposition 13.1** (`prop_13_1`): GMM for the mean of i.i.d. fair coin
tosses (`g(w; θ) = y − θ`, `Ŵ = W = 1`, `B = [0, 1]`, `Q = −1`) satisfies all its hypotheses, and
a measurable GMM estimator exists. -/
theorem prop_13_1_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator (gmmObjective instW gmmCoin fun _ _ => 1)
      instΘ θh ∧
    TendstoInMeasure instP θh atTop (fun _ => mlbθ₀) ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀)))
      atTop id (fun _ => instP) (multivariateGaussian 0
        (sandwich (gm_popJac instP instW instDg mlbθ₀) 1
          (gm_covMat instP instW (fun x => gmmCoin x mlbθ₀)))) := by
  have := inst_isProbabilityMeasure
  obtain ⟨θh, hm, hθh⟩ := prop_7_7_exists (g := gmmCoin)
    (Wh := fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
    inst_randomSample.measurable (fun _ _ _ => measurable_const) ⟨mlbθ₀, inst_θ₀_mem⟩
    (isCompact_univ_pi fun _ => isCompact_Icc)
    (fun w => continuousOn_pi.2 fun i => (continuous_const.sub (continuous_apply 0)).continuousOn)
    (fun θ _ => measurable_of_countable _)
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
  have h := prop_13_1 inst_randomSample (isCompact_univ_pi fun _ => isCompact_Icc)
    (fun _ _ => Matrix.isSymm_one) Matrix.PosDef.one (an_plimMat_const 1) hθh hm inst_θ₀_mem
    (fun w => continuousOn_pi.2 fun i => (continuous_const.sub (continuous_apply 0)).continuousOn)
    (fun θ _ => measurable_of_countable _)
    (by rw [inst_gmm_pop]; funext i; simp [mlbθ₀])
    (fun θ hθ hne h0 => by
      rw [inst_gmm_pop] at h0
      have h1 : 1 / 2 - θ 0 = 0 := congrFun h0 0
      exact hne (inst_θ_eq (by linarith)))
    ⟨fun _ => 2, measurable_const, integrable_const _, fun w θ hθ => by
      obtain ⟨h0, h1⟩ := inst_mem hθ
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
      rw [Real.norm_eq_abs, abs_le]
      unfold gmmCoin
      split_ifs <;> constructor <;> linarith⟩
    inst_ball_sub hd (ρ := 1 / 4) (by norm_num) (by norm_num)
    (fun x i j => by simp only [inst_jac_g]; exact continuousOn_const)
    (fun θ _ i j => by simp only [inst_jac_g]; exact measurable_const)
    (measurable_of_countable _) inst_gmm_L2 (d := fun _ => 1) (integrable_const _)
    (fun x θ _ i j => by rw [inst_jac_g]; norm_num) hrank
  exact ⟨this, θh, hm, hθh, h.1, h.2⟩

/-! ### §13.26 Bootstrap GMM: recentring -/

open Hansen.Resampling in
/-- Hansen, §13.26, p. 433 (Hall–Horowitz recentring): in the bootstrap universe each draw has
`E*[g(Wₖ*, β̂)] = ḡₙ(β̂)`, so the recentred moment `g(Wₖ*, β̂) − ḡₙ(β̂)` has bootstrap mean zero:
`β̂` satisfies the bootstrap moment condition (Hansen Chapter 10's `eq_10_10`). -/
theorem gnl_boot_recentred {E B V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (n : ℕ) (k : Fin (n + 1)) (w : Fin (n + 1) → E) (g : E → B → V)
    (βh : B) :
    ∫ b, (g (w (bootIdx n k b)) βh - smean n (fun i => g (w i) βh)) ∂bootMeasure = 0 := by
  have h := eq_10_10 n k (fun i => g (w i) βh - smean n (fun i => g (w i) βh))
  rw [h]
  simp only [smean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [show ((n : ℝ) + 1)⁻¹ * (((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1)⁻¹ by
    push_cast; field_simp, sub_self]

open Hansen.Resampling in
/-- Hansen, §13.26, p. 433: the recentred bootstrap sample moments `ḡₙ*(β̂) − ḡₙ(β̂)` have
bootstrap mean zero (Hansen Chapter 10's `eq_10_12`). -/
theorem gnl_boot_recentred_mean {E B V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (n : ℕ) (w : Fin (n + 1) → E) (g : E → B → V) (βh : B) :
    ∫ b, (bmean n (fun i => g (w i) βh) b - smean n (fun i => g (w i) βh)) ∂bootMeasure = 0 := by
  have h := eq_10_12 n (fun i => g (w i) βh - smean n (fun i => g (w i) βh))
  have e1 : ∀ b, bmean n (fun i => g (w i) βh - smean n (fun i => g (w i) βh)) b =
      bmean n (fun i => g (w i) βh) b - smean n (fun i => g (w i) βh) := fun b => by
    simp only [bmean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [show ((n : ℝ) + 1)⁻¹ * ((n + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp, one_smul]
  simp only [e1] at h
  rw [h]
  simp only [smean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [show ((n : ℝ) + 1)⁻¹ * (((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1)⁻¹ by
    push_cast; field_simp, sub_self]

/-- Hansen, §13.26, p. 433: for linear GMM the recentred bootstrap criterion is
`J**(β) = c(ḡ*(β) − ḡₙ(β̂))'W*(ḡ*(β) − ḡₙ(β̂))` with `ḡ*(β) = s* − A*β` (`A* = n⁻¹Z*'X*`,
`s* = n⁻¹Z*'Y*`, `ḡₙ(β̂) = n⁻¹Z'ê`); for `W* ≥ 0` and `A*'W*A*` nonsingular its minimiser is
`β̂** = (A*'W*A*)⁻¹A*'W*(s* − ḡₙ(β̂))`, Hansen's `(X*'Z*W*Z*'X*)⁻¹X*'Z*W*(Z*'Y* − Z'ê)`. -/
theorem gnl_boot_linear {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k] {c : ℝ}
    (hc : 0 ≤ c) (A : Matrix l k ℝ) {W : Matrix l l ℝ} (hW : W.PosSemidef)
    (hQ : (Aᵀ * W * A).det ≠ 0) (s gbar : EuclideanSpace ℝ l) (d : EuclideanSpace ℝ k) :
    c * inner ℝ ((s - mulVecE A (gmmCoef A W (s - gbar))) - gbar)
        (mulVecE W ((s - mulVecE A (gmmCoef A W (s - gbar))) - gbar)) ≤
      c * inner ℝ ((s - mulVecE A d) - gbar) (mulVecE W ((s - mulVecE A d) - gbar)) := by
  have h := eq_3_4_8 hc A hW hQ (s - gbar) d
  simp only [jStat] at h
  have e : ∀ v, (s - v) - gbar = (s - gbar) - v := fun v => sub_right_comm s v gbar
  simp only [e]
  exact h

/-! ### §13.27 Conditional moment equation models -/

/-- Hansen, p. 434: a conditional moment restriction `E[e | Z] = 0` gives the unconditional moment
equations `E[φ(Z)e] = 0` for every measurable instrument function `φ` (with `φ(Z)e` integrable)
(Hayashi Chapter 7's `ngmm_orth_of_condMean`). -/
theorem gnl_cond_to_uncond {Ω Zs : Type*} [MeasurableSpace Ω] [mZ : MeasurableSpace Zs]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → Zs} (hZ : Measurable Z) {e : Ω → ℝ}
    (he : Integrable e P) (h0 : P[e | MeasurableSpace.comap Z mZ] =ᵐ[P] fun _ => 0)
    {φ : Zs → ℝ} (hφ : Measurable φ) (hi : Integrable (fun ω => φ (Z ω) * e ω) P) :
    ∫ ω, φ (Z ω) * e ω ∂P = 0 :=
  Hayashi.ExtremumEstimators.ngmm_orth_of_condMean hZ he h0 hφ hi

/-- Hansen, p. 435: in the linear model `e(β) = Y − X'β` the derivative `∂e/∂β = −X` gives
`R = E[∂e/∂β | Z] = −E[X | Z]`, so the optimal instrument `A = −σ⁻²R` is `σ⁻²E[X | Z]`. -/
theorem gnl_optimal_instrument_linear {Ω : Type*} [MeasurableSpace Ω] {k : Type*}
    [Fintype k] {m : MeasurableSpace Ω} {P : Measure Ω} (X : Ω → EuclideanSpace ℝ k)
    (σ2 : Ω → ℝ) :
    (fun ω => -(σ2 ω)⁻¹ • (P[fun ω => -X ω | m]) ω) =ᵐ[P]
      fun ω => (σ2 ω)⁻¹ • (P[X | m]) ω := by
  have h := condExp_neg (μ := P) (m := m) X
  filter_upwards [h] with ω hω
  rw [show (fun ω => -X ω) = -X from rfl, hω, Pi.neg_apply, smul_neg, neg_smul, neg_neg]

/-- Hansen, p. 435: in linear regression (`X = Z`) the optimal instrument is `Aᵢ = σᵢ⁻²Xᵢ`, and
the just-identified GMM estimator solving `Σᵢ σᵢ⁻²Xᵢ(Yᵢ − Xᵢ'β) = 0` is the GLS (weighted least
squares) estimator `(X'D⁻¹X)⁻¹X'D⁻¹Y`, `D⁻¹ = diag(σᵢ⁻²)`: "efficient GMM is equivalent to
GLS". -/
theorem gnl_optimal_gls {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (σ2 : m → ℝ) (Y : m → ℝ)
    (hA : (Xᵀ * diagonal (fun i => (σ2 i)⁻¹) * X).det ≠ 0) (β : k → ℝ) :
    ∑ i, ((σ2 i)⁻¹ * (Y i - X i ⬝ᵥ β)) • X i = 0 ↔
      β = (Xᵀ * diagonal (fun i => (σ2 i)⁻¹) * X)⁻¹ *ᵥ
        ((Xᵀ * diagonal (fun i => (σ2 i)⁻¹)) *ᵥ Y) := by
  set Zw : Matrix m k ℝ := diagonal (fun i => (σ2 i)⁻¹) * X with hZw
  have hrow : ∀ i, Zw i = (σ2 i)⁻¹ • X i := fun i => by
    ext j
    simp [hZw, Matrix.diagonal_mul]
  have e : ∑ i, ((σ2 i)⁻¹ * (Y i - X i ⬝ᵥ β)) • X i = ∑ i, (Y i - X i ⬝ᵥ β) • Zw i :=
    Finset.sum_congr rfl fun i _ => by rw [hrow, smul_smul, mul_comm]
  have hZt : Zwᵀ = Xᵀ * diagonal (fun i => (σ2 i)⁻¹) := by
    rw [hZw, Matrix.transpose_mul, Matrix.diagonal_transpose]
  rw [e, mme_sum_eq_matrix, hZt]
  exact mme_solve _ hA _ _

end Hansen.GMM
