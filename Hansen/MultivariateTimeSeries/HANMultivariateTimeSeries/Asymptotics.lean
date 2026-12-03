/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultivariateTimeSeries.Regression
import HANMultivariateRegression.Asymptotics
import HANTimeSeries.Instances

/-!
# Asymptotic distribution, covariance matrix estimation and lag selection for VARs
(Hansen §§15.10–15.12, pp. 519–521)

Bruce E. Hansen, *Econometrics* (2022), Theorem 15.10, (15.9)–(15.11) and §15.12.

* The stacked coefficients `â = vec(Â)` (`asyAhat`) are Chapter 11's systems least squares
  estimator for every sample (`asy_meEst_eq`); `Q = I_m ⊗ E[X_tX_t']` is Hayashi's
  block-diagonal `Σ_xz` (`asy_sigmaXZ`) and `Ω = E[e_te_t' ⊗ X_tX_t']` (`asyOmega`, Kronecker
  indexing `(j, a)`, equation outer) is Hayashi's `S = E(g_tg_t')` (`asy_smat`).
* Bridges from Hansen's conditions to Hayashi's Assumptions 4.1–4.5: `E[e_t | ℱ_{t−1}] = 0`
  with `X_t` known at `t − 1` gives `E[X_te_{jt}] = 0` (`asy_orth`) and makes
  `g_t = e_t ⊗ X_t` a martingale difference sequence (`asy_assumption45`, F5's
  `mds_mul_predictable`); Assumptions 4.1–4.3 (`asy_meAssumptions`); the rank condition 4.4 from
  Theorem 15.8 (`asy_assumption44`).
* Hansen, **Theorem 15.10** (`theorem_15_10`): `√n(â − a) →d N(0, V)`,
  `V = (I_m ⊗ Q)⁻¹Ω(I_m ⊗ Q)⁻¹`, a corollary of HAN11 `theorem_11_1`. Under conditional
  homoskedasticity `E[e_te_t' | ℱ_{t−1}] = Σ`, `Ω = Σ ⊗ Q` and `V = Σ ⊗ Q⁻¹`
  (`asy_homoskedastic`, through Hayashi's Assumption 4.7 and (4.5.9)).
* (15.9)–(15.11): the homoskedastic, heteroskedasticity-robust and Newey–West covariance
  estimators (`asyVhom`, `asyVrobust`, `asyVNW`). `nV̂ →p Σ ⊗ Q⁻¹` for (15.9)
  (`asy_vhom_consistent`) and `nV̂ →p V` for (15.10) under the conditions of Theorem 15.10
  (`asy_vrobust_consistent`, HAN11 `theorem_11_3`).
* §15.12: the number of coefficients `K(p) = m(pm + 1)` (`asy_card_coef`) and `AIC(p)`
  (`asyAIC`); `AIC(p)/n` is Hayashi's multivariate criterion (6.4.12) with `C = 2`
  (`asy_aic_div`), so Stata's scaling does not change the ranking (`asy_aic_stata`).
* Non-vacuity (`asy_instance`, `asy_instance_applies`): the scalar VAR(1) with `A_1 = 0`,
  `Y_t = e_t` i.i.d. `N(0, 1)` on `ℤ`, satisfies every hypothesis of Theorems 15.8–15.10.

**Departures.** (1) Strict stationarity and ergodicity of `Y_t` are assumed directly (Hansen's
root condition gives them through Theorem 15.7, `theorem_15_7`, when `e_t` is stationary and
ergodic, which Hansen's statement leaves implicit). (2) `E‖Y_t‖⁴ < ∞` is assumed in place of
`E‖e_t‖⁴ < ∞` (it gives fourth moments of both `X_t` and `e_t`). (3) Hayashi's Assumption 4.5
requires `Ω` nonsingular, which Hansen does not state; it is assumed. (4) The martingale
difference condition is stated for a filtration `ℱ` with `X_t` `ℱ t`-measurable and `e_t`
`ℱ (t + 1)`-measurable (F5's indexing: `ℱ t` is the information before date `t`).
(5) In (15.10) and (15.11) Hansen prints `I_n ⊗ X'X`; the identity is `I_m`
(`docs/corrections.md`). The consistency of the Newey–West estimator (15.11) is not formalised;
Theorem 15.11 (mixing) is in `MixingCLT`.
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Matrix Econometrics.ErgodicStationary
  Econometrics.Asymptotics Hayashi.LargeSampleTheory Hayashi.SerialCorrelation
  Hayashi.MultipleEquationGMM Hayashi.SingleEquationGMM Hansen.AsymptoticLeastSquares
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {M : Type*} [Fintype M]
  [DecidableEq M]

/-! ### The stacked system -/

/-- Hansen, p. 519: `â = vec(Â) = (â_1', …, â_m')'`, the stacked equation-by-equation least
squares coefficients, indexed by `(j, a)`. -/
noncomputable def asyAhat (Y : ℤ → Ω → EuclideanSpace ℝ M) (p n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Σ _ : M, Option (Fin p × M)) :=
  WithLp.toLp 2 fun r => olsB (regDep Y r.1) (varRegressors p Y) n ω r.2

/-- Hansen, Theorem 15.10 (p. 519): `Ω = E[e_te_t' ⊗ X_tX_t']`, whose `((j, a), (k, b))` entry is
`E[e_{jt}e_{kt}X_{at}X_{bt}]`. -/
noncomputable def asyOmega (P : Measure Ω) (Y : ℤ → Ω → EuclideanSpace ℝ M) (p : ℕ)
    (a : M → EuclideanSpace ℝ (Option (Fin p × M))) :
    Matrix (Σ _ : M, Option (Fin p × M)) (Σ _ : M, Option (Fin p × M)) ℝ :=
  Matrix.of fun r s => ∫ ω, regErr Y p a r.1 0 ω * regErr Y p a s.1 0 ω *
    (varRegressors p Y 0 ω r.2 * varRegressors p Y 0 ω s.2) ∂P

omit [Fintype M] in
/-- Hansen, Theorem 15.10: `Q = I_m ⊗ E[X_tX_t']` is Hayashi's block-diagonal `Σ_xz` for the
system with common regressors and instruments `X_t`. -/
theorem asy_sigmaXZ (P : Measure Ω) (Y : ℤ → Ω → EuclideanSpace ℝ M) (p : ℕ) :
    meSigmaXZ P (fun _ : M => varRegressors p Y) (fun _ => varRegressors p Y) =
      kronS 1 (sigmaXX P (varRegressors p Y)) := by
  rw [meSigmaXZ, kronS_one_left]
  rfl

omit [DecidableEq M] in
/-- Hansen, Theorem 15.10: `Ω = E[e_te_t' ⊗ X_tX_t']` is Hayashi's `S = E(g_tg_t')`,
`g_t = e_t ⊗ X_t` (Hayashi's (4.5.8)). -/
theorem asy_smat (P : Measure Ω) (Y : ℤ → Ω → EuclideanSpace ℝ M) (p : ℕ)
    (a : M → EuclideanSpace ℝ (Option (Fin p × M))) :
    meSmat (kk := fun _ => Option (Fin p × M)) P (regDep Y) (fun _ => varRegressors p Y)
      (fun _ => varRegressors p Y) a = asyOmega P Y p a := by
  ext ⟨j, c⟩ ⟨k, d⟩
  simp only [meSmat, asyOmega, Matrix.of_apply, eq_4_5_8]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

omit mΩ in
/-- Hansen, p. 519: `â = vec(Â)` is Chapter 11's systems least squares estimator (multiple-
equation GMM with common regressors and the identity weight) on every sample: on samples where
`Σ_tX_tX_t'` is singular both are `0` (Lean's inverse of a singular matrix is `0`). -/
theorem asy_meEst_eq (Y : ℤ → Ω → EuclideanSpace ℝ M) (p n : ℕ) (ω : Ω) :
    meEst (kk := fun _ => Option (Fin p × M)) (ll := fun _ => Option (Fin p × M)) (regDep Y)
        (fun _ => varRegressors p Y) (fun _ => varRegressors p Y) (fun _ _ => 1) n ω =
      asyAhat Y p n ω := by
  by_cases hxx : (sxx (varRegressors p Y) n ω).det = 0
  · rcases isEmpty_or_nonempty M with hM | ⟨⟨m⟩⟩
    · ext r
      exact (IsEmpty.false r.1).elim
    have hinj : ¬ Function.Injective (sxx (varRegressors p Y) n ω).mulVec := by
      rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
        not_not]
      exact hxx
    have hbd : (meSxz (ι := M) (kk := fun _ => Option (Fin p × M))
        (ll := fun _ => Option (Fin p × M))
        (fun _ => varRegressors p Y) (fun _ => varRegressors p Y) n ω).det = 0 := by
      by_contra h
      have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
      rw [← Matrix.mulVec_injective_iff_isUnit, meSxz, me_blockDiag_injective_iff] at hu
      exact hinj (hu m)
    have hS : ¬ IsUnit ((meSxz (ι := M) (kk := fun _ => Option (Fin p × M))
        (ll := fun _ => Option (Fin p × M)) (fun _ => varRegressors p Y)
        (fun _ => varRegressors p Y) n ω).transpose * 1 *
        meSxz (ι := M) (kk := fun _ => Option (Fin p × M))
        (ll := fun _ => Option (Fin p × M)) (fun _ => varRegressors p Y)
        (fun _ => varRegressors p Y) n ω).det := by
      rw [Matrix.mul_one, Matrix.det_mul, Matrix.det_transpose, hbd, mul_zero]
      exact not_isUnit_zero
    have hS' : ¬ IsUnit (sxx (varRegressors p Y) n ω).det := by
      rw [hxx]
      exact not_isUnit_zero
    ext r
    simp only [meEst, lgmmEst, gmmCoef, Matrix.nonsing_inv_apply_not_isUnit _ hS, asyAhat, olsB,
      Matrix.nonsing_inv_apply_not_isUnit _ hS']
    simp [mulVecE]
  · ext ⟨m, a⟩
    exact reg_systems_ols Y p n ω hxx m a

/-! ### From Hansen's conditions to Hayashi's assumptions -/

omit [Fintype M] [DecidableEq M] in
/-- Hansen, §15.10, pp. 519–520: strict stationarity transfers moments of `(Y_{jt}, X_t)` from date
`0` to every date. -/
theorem asy_data_identDistrib [Finite M] [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (p : ℕ) (j : M) (t : ℕ) :
    IdentDistrib (fun ω => (regDep Y j t ω, varRegressors p Y t ω))
      (fun ω => (regDep Y j 0 ω, varRegressors p Y 0 ω)) P P :=
  stat_identDistrib (fun t : ℕ => ((covstat_measurable_coord j).comp (hY t)).prodMk
    (reg_measurable_X hY p t)) (reg_data_stat hY hst p j) t

omit [DecidableEq M] in
/-- Hansen, §15.10, pp. 519–520: with `E‖Y_t‖² < ∞`, the errors and the products `X_{at}e_{jt}` are
integrable at every date. -/
theorem asy_integrable [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (hL : MemLp (Y 0) 2 P)
    (p : ℕ) (a : M → EuclideanSpace ℝ (Option (Fin p × M))) (j : M) (t : ℕ) :
    Integrable (regErr Y p a j t) P ∧
      ∀ c, Integrable (fun ω => varRegressors p Y t ω c * regErr Y p a j t ω) P := by
  have hX2 := reg_X_memLp hY hst hL p 0
  have he2 := setup_err_memLp (y := regDep Y j) (setup_coord_memLp hL j) hX2 (a j)
  have hid := asy_data_identDistrib hY hst p j t
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ (Option (Fin p × M)) =>
      w.1 - inner ℝ w.2 (a j) :=
    measurable_fst.sub ((continuous_snd.inner continuous_const).measurable)
  refine ⟨(hid.comp hf).integrable_iff.2 (he2.integrable one_le_two), fun c => ?_⟩
  have hg : Measurable fun w : ℝ × EuclideanSpace ℝ (Option (Fin p × M)) =>
      w.2 c * (w.1 - inner ℝ w.2 (a j)) :=
    ((covstat_measurable_coord c).comp measurable_snd).mul hf
  exact (hid.comp hg).integrable_iff.2 ((setup_coord_memLp hX2 c).integrable_mul he2)

omit [DecidableEq M] in
/-- Hansen, p. 520: the martingale difference condition `E[e_t | ℱ_{t−1}] = 0` with `X_t` known
at `t − 1` implies the orthogonality `E[X_te_{jt}] = 0` at every date (F5's
`mds_mul_predictable`). -/
theorem asy_orth [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (hL : MemLp (Y 0) 2 P)
    {p : ℕ} {a : M → EuclideanSpace ℝ (Option (Fin p × M))} {ℱ : Filtration ℕ mΩ}
    (hXF : ∀ t c, StronglyMeasurable[ℱ t] fun ω => varRegressors p Y t ω c)
    (heF : ∀ j t, StronglyMeasurable[ℱ (t + 1)] (regErr Y p a j t))
    (hmds : ∀ j t, P[regErr Y p a j t | ℱ t] =ᵐ[P] 0) (j : M) (t : ℕ)
    (c : Option (Fin p × M)) :
    ∫ ω, varRegressors p Y t ω c * regErr Y p a j t ω ∂P = 0 := by
  have hi := asy_integrable hY hst hL p a j
  have he : IsMDS P ℱ (regErr Y p a j) := ⟨heF j, fun t => (hi t).1, hmds j⟩
  exact mds_integral_eq_zero (mds_mul_predictable he (fun t => hXF t c) fun t => (hi t).2 c) t

omit [DecidableEq M] in
/-- Hansen, §15.10, p. 520: the conditions of Theorem 15.10 give Hayashi's **Assumptions 4.1–4.3**
for the VAR system (common regressors and instruments `X_t`): measurability, joint ergodic
stationarity (`reg_meW_stat_erg`), the cross moments and `E(g_t)`, and the orthogonality conditions.
-/
theorem asy_meAssumptions [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y)
    (hL : MemLp (Y 0) 2 P) {p : ℕ} {a : M → EuclideanSpace ℝ (Option (Fin p × M))}
    (horth : ∀ j t c, ∫ ω, varRegressors p Y t ω c * regErr Y p a j t ω ∂P = 0) :
    MEAssumptions (kk := fun _ => Option (Fin p × M)) P (regDep Y) (fun _ => varRegressors p Y)
      (fun _ => varRegressors p Y) a := by
  have hX2 := reg_X_memLp hY hst hL p 0
  obtain ⟨hs, he⟩ := reg_meW_stat_erg hY hst herg p
  exact ⟨fun j t => (covstat_measurable_coord j).comp (hY t),
    fun _ t => reg_measurable_X hY p t, fun _ t => reg_measurable_X hY p t, hs, he,
    fun _ c d => (setup_coord_memLp hX2 c).integrable_mul (setup_coord_memLp hX2 d),
    fun j => setup_g_integrable (y := regDep Y j) (setup_coord_memLp hL j) hX2 (a j), horth⟩

omit [DecidableEq M] in
/-- Hansen, §15.10, pp. 519–520: Theorem 15.8's conclusion `Q > 0` gives Hayashi's **Assumption
4.4** (rank condition) for every equation. -/
theorem asy_assumption44 {Y : ℤ → Ω → EuclideanSpace ℝ M} {p : ℕ}
    (hQ : (sigmaXX P (varRegressors p Y)).PosDef) :
    Assumption44 (ι := M) P (fun _ => varRegressors p Y) (fun _ => varRegressors p Y) := by
  classical
  exact fun _ => Matrix.rank_of_isUnit _
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hQ.det_pos.ne'))

omit [DecidableEq M] in
/-- Hansen, §15.10, pp. 519–520: with `E‖Y_t‖⁴ < ∞`, `g_t = e_t ⊗ X_t` has finite second moments
(Hansen, p. 481). -/
theorem asy_g_memLp [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (hY4 : MemLp (Y 0) 4 P)
    (p : ℕ) (a : M → EuclideanSpace ℝ (Option (Fin p × M))) :
    MemLp (meG (kk := fun _ => Option (Fin p × M)) (regDep Y) (fun _ => varRegressors p Y)
      (fun _ => varRegressors p Y) a 0) 2 P := by
  have hX4 := reg_X_memLp hY hst hY4 p 0
  refine MemLp.of_eval_piLp fun r => ?_
  obtain ⟨j, c⟩ := r
  refine (setup_coord_memLp (Hansen.TimeSeries.ts_g_memLp_two (y := regDep Y j)
    (setup_coord_memLp hY4 j) hX4 (a j)) c).ae_eq (ae_of_all _ fun ω => ?_)
  simp [olsG, eq_4_5_8]

/-- Hansen, §15.10, p. 520: the martingale difference condition gives Hayashi's **Assumption 4.5**:
`g_t = e_t ⊗ X_t` is a martingale difference sequence (F5's `mds_mul_predictable`, coordinatewise),
it has finite second moments, and `S = Ω` is nonsingular (assumed; Hansen does not state it). -/
theorem asy_assumption45 [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (hY4 : MemLp (Y 0) 4 P)
    {p : ℕ} {a : M → EuclideanSpace ℝ (Option (Fin p × M))} {ℱ : Filtration ℕ mΩ}
    (hXF : ∀ t c, StronglyMeasurable[ℱ t] fun ω => varRegressors p Y t ω c)
    (heF : ∀ j t, StronglyMeasurable[ℱ (t + 1)] (regErr Y p a j t))
    (hmds : ∀ j t, P[regErr Y p a j t | ℱ t] =ᵐ[P] 0) (hΩ : (asyOmega P Y p a).det ≠ 0) :
    Assumption45 (kk := fun _ => Option (Fin p × M)) P (regDep Y) (fun _ => varRegressors p Y)
      (fun _ => varRegressors p Y) a := by
  have hL : MemLp (Y 0) 2 P := hY4.mono_exponent (by norm_num)
  have hi := asy_integrable hY hst hL p a
  refine ⟨⟨ℱ, fun r => ?_⟩, asy_g_memLp hY hst hY4 p a, by rw [asy_smat]; exact hΩ⟩
  obtain ⟨j, c⟩ := r
  have e : (fun k ω => meG (kk := fun _ => Option (Fin p × M)) (regDep Y)
      (fun _ => varRegressors p Y) (fun _ => varRegressors p Y) a k ω ⟨j, c⟩) =
      fun k ω => varRegressors p Y k ω c * regErr Y p a j k ω := by
    funext k ω
    rw [eq_4_5_8, mul_comm]
  change IsMDS P ℱ (fun k ω => meG (kk := fun _ => Option (Fin p × M)) (regDep Y)
    (fun _ => varRegressors p Y) (fun _ => varRegressors p Y) a k ω ⟨j, c⟩)
  rw [e]
  exact mds_mul_predictable ⟨heF j, fun t => (hi j t).1, hmds j⟩ (fun t => hXF t c)
    fun t => (hi j t).2 c

/-! ### Theorem 15.10 -/

/-- Hansen, **Theorem 15.10** (p. 519): if `Y_t` follows the VAR(p) model
`Y_{jt} = X_t'a_j + e_{jt}` with `Y_t` strictly stationary and ergodic (from the root condition
via Theorem 15.7), `E[e_t | ℱ_{t−1}] = 0`, `E‖Y_t‖⁴ < ∞` and `Σ > 0`, and `Ω` is nonsingular
(Hayashi's Assumption 4.5), then `√n(â − a) →d N(0, V)`,
`V = (I_m ⊗ Q)⁻¹Ω(I_m ⊗ Q)⁻¹`, `Q = E[X_tX_t']`, `Ω = E[e_te_t' ⊗ X_tX_t']`. A corollary of
HAN11 `theorem_11_1` (Hayashi's `mgmm_normal`), with `Q > 0` from Theorem 15.8. -/
theorem theorem_15_10 [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M} {p : ℕ}
    {a : M → EuclideanSpace ℝ (Option (Fin p × M))} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y) (hY4 : MemLp (Y 0) 4 P)
    {ℱ : Filtration ℕ mΩ} (hXF : ∀ t c, StronglyMeasurable[ℱ t] fun ω => varRegressors p Y t ω c)
    (heF : ∀ j t, StronglyMeasurable[ℱ (t + 1)] (regErr Y p a j t))
    (hmds : ∀ j t, P[regErr Y p a j t | ℱ t] =ᵐ[P] 0) (hSg : (regSigma P Y p a).PosDef)
    (hΩ : (asyOmega P Y p a).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (asyAhat Y p n ω - meStack a)) atTop id
      (fun _ => P) (multivariateGaussian 0 ((kronS 1 (sigmaXX P (varRegressors p Y)))⁻¹ *
        asyOmega P Y p a * (kronS 1 (sigmaXX P (varRegressors p Y)))⁻¹)) := by
  have hL : MemLp (Y 0) 2 P := hY4.mono_exponent (by norm_num)
  have horth := asy_orth hY hst hL hXF heF hmds
  obtain ⟨hQ, -⟩ := theorem_15_8 hY hst hL p (fun j c => horth j 0 c) hSg
  have hQd : (meSigmaXZ P (fun _ : M => varRegressors p Y)
      (fun _ => varRegressors p Y)).det ≠ 0 := by
    rw [asy_sigmaXZ, kronS_det, Matrix.det_one, one_pow, one_mul]
    exact pow_ne_zero _ hQ.det_pos.ne'
  have h1 := Hansen.MultivariateRegression.theorem_11_1
    (asy_meAssumptions hY hst herg hL horth) (asy_assumption44 hQ)
    (asy_assumption45 hY hst hY4 hXF heF hmds hΩ) hQd
  rw [asy_sigmaXZ, asy_smat] at h1
  have e : (fun (n : ℕ) ω => √(n : ℝ) • (meEst (kk := fun _ => Option (Fin p × M))
      (ll := fun _ => Option (Fin p × M)) (regDep Y) (fun _ => varRegressors p Y)
      (fun _ => varRegressors p Y) (fun _ _ => 1) n ω - meStack a)) =
      fun (n : ℕ) ω => √(n : ℝ) • (asyAhat Y p n ω - meStack a) := by
    funext n ω
    rw [asy_meEst_eq]
  rw [e] at h1
  exact h1

omit [DecidableEq M] in
/-- Hansen, §15.10, p. 520: conditional homoskedasticity `E[e_te_t' | ℱ_{t−1}] = Σ`, with `X_t`
known at `t − 1`, implies Hayashi's Assumption 4.7 (conditioning on `X_t` only, by the tower
property). -/
theorem asy_assumption47 [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (hL : MemLp (Y 0) 2 P)
    {p : ℕ} {a : M → EuclideanSpace ℝ (Option (Fin p × M))} {ℱ : Filtration ℕ mΩ}
    (hXF : ∀ t c, StronglyMeasurable[ℱ t] fun ω => varRegressors p Y t ω c) {Sg : Matrix M M ℝ}
    (hhom : ∀ j k t, P[fun ω => regErr Y p a j t ω * regErr Y p a k t ω | ℱ t] =ᵐ[P]
      fun _ => Sg j k) :
    Assumption47 (kk := fun _ => Option (Fin p × M)) P (regDep Y) (fun _ => varRegressors p Y)
      (fun _ => varRegressors p Y) a Sg := by
  have hX2 := reg_X_memLp hY hst hL p 0
  intro j k t
  have he2 : ∀ j, MemLp (regErr Y p a j t) 2 P := fun j => by
    have hid := asy_data_identDistrib hY hst p j t
    have hf : Measurable fun w : ℝ × EuclideanSpace ℝ (Option (Fin p × M)) =>
        w.1 - inner ℝ w.2 (a j) :=
      measurable_fst.sub ((continuous_snd.inner continuous_const).measurable)
    exact (hid.comp hf).memLp_iff.2
      (setup_err_memLp (y := regDep Y j) (setup_coord_memLp hL j) hX2 (a j))
  refine ⟨(he2 j).integrable_mul (he2 k), ?_⟩
  have hXc : Measurable[ℱ t] fun ω (c : Option (Fin p × M)) => varRegressors p Y t ω c :=
    (@measurable_pi_iff Ω (Option (Fin p × M)) (fun _ => ℝ) (ℱ t) _ _).2 fun c =>
      (hXF t c).measurable
  have hXm : Measurable[ℱ t] (varRegressors p Y t) := (WithLp.measurable_toLp 2 _).comp hXc
  have hle : MeasurableSpace.comap (fun ω => (varRegressors p Y t ω, varRegressors p Y t ω))
      inferInstance ≤ ℱ t := (hXm.prodMk hXm).comap_le
  have h1 := condExp_condExp_of_le (μ := P)
    (f := fun ω => regErr Y p a j t ω * regErr Y p a k t ω) hle (ℱ.le t)
  refine h1.symm.trans ?_
  refine (condExp_congr_ae (hhom j k t)).trans ?_
  rw [condExp_const (hle.trans (ℱ.le t))]

/-- Hansen, p. 520: under conditional homoskedasticity `E[e_te_t' | ℱ_{t−1}] = Σ`,
`Ω = Σ ⊗ Q` (Hayashi's (4.5.9)) and `V = Σ ⊗ Q⁻¹`. -/
theorem asy_homoskedastic [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (hY4 : MemLp (Y 0) 4 P)
    {p : ℕ} {a : M → EuclideanSpace ℝ (Option (Fin p × M))} {ℱ : Filtration ℕ mΩ}
    (hXF : ∀ t c, StronglyMeasurable[ℱ t] fun ω => varRegressors p Y t ω c) {Sg : Matrix M M ℝ}
    (hhom : ∀ j k t, P[fun ω => regErr Y p a j t ω * regErr Y p a k t ω | ℱ t] =ᵐ[P]
      fun _ => Sg j k)
    (hQ : (sigmaXX P (varRegressors p Y)).det ≠ 0) :
    asyOmega P Y p a = kronS Sg (sigmaXX P (varRegressors p Y)) ∧
      (kronS 1 (sigmaXX P (varRegressors p Y)))⁻¹ * asyOmega P Y p a *
        (kronS 1 (sigmaXX P (varRegressors p Y)))⁻¹ =
        kronS Sg (sigmaXX P (varRegressors p Y))⁻¹ := by
  have hL : MemLp (Y 0) 2 P := hY4.mono_exponent (by norm_num)
  have hΩ : asyOmega P Y p a = kronS Sg (sigmaXX P (varRegressors p Y)) := by
    rw [← asy_smat]
    exact eq_4_5_9 (reg_measurable_X hY p) (asy_g_memLp hY hst hY4 p a)
      (asy_assumption47 hY hst hL hXF hhom)
  refine ⟨hΩ, ?_⟩
  have hQu := isUnit_iff_ne_zero.2 hQ
  rw [hΩ, kronS_inv (by simp) hQ, inv_one, kronS_mul, kronS_mul, Matrix.one_mul, Matrix.mul_one,
    nonsing_inv_mul _ hQu, Matrix.one_mul]

/-! ### Covariance matrix estimation (15.9)–(15.11) -/

/-- Hansen, §15.11, p. 520: `X'X = Σ_tX_tX_t'` over the first `n` observations. -/
noncomputable def asyXtX (Y : ℤ → Ω → EuclideanSpace ℝ M) (p n : ℕ) (ω : Ω) :
    Matrix (Option (Fin p × M)) (Option (Fin p × M)) ℝ :=
  ∑ t ∈ Finset.range n, vecMulVec (varRegressors p Y t ω : Option (Fin p × M) → ℝ)
    (varRegressors p Y t ω : Option (Fin p × M) → ℝ)

/-- Hansen, **(15.9)**, p. 520: the homoskedastic covariance matrix estimator
`V̂_â = Σ̂ ⊗ (X'X)⁻¹`. -/
noncomputable def asyVhom (Y : ℤ → Ω → EuclideanSpace ℝ M) (p n : ℕ) (ω : Ω) :
    Matrix (Σ _ : M, Option (Fin p × M)) (Σ _ : M, Option (Fin p × M)) ℝ :=
  kronS (regSigmaHat Y p n ω) (asyXtX Y p n ω)⁻¹

/-- Hansen, p. 520: the scores `ê_t ⊗ X_t` with the least squares residuals of the first `n`
observations, entry `(j, a)` equal to `ê_{jt}X_{at}`. -/
noncomputable def asyGhat (Y : ℤ → Ω → EuclideanSpace ℝ M) (p n t : ℕ) (ω : Ω) :
    (Σ _ : M, Option (Fin p × M)) → ℝ :=
  fun r => (regDep Y r.1 t ω - inner ℝ (varRegressors p Y t ω)
    (olsB (regDep Y r.1) (varRegressors p Y) n ω)) * varRegressors p Y t ω r.2

/-- Hansen, **(15.10)**, p. 520: the heteroskedasticity-robust estimator
`V̂_â = (I_m ⊗ X'X)⁻¹(Σ_t ê_tê_t' ⊗ X_tX_t')(I_m ⊗ X'X)⁻¹` (Hansen prints `I_n`). -/
noncomputable def asyVrobust (Y : ℤ → Ω → EuclideanSpace ℝ M) (p n : ℕ) (ω : Ω) :
    Matrix (Σ _ : M, Option (Fin p × M)) (Σ _ : M, Option (Fin p × M)) ℝ :=
  (kronS 1 (asyXtX Y p n ω))⁻¹ *
    (∑ t ∈ Finset.range n, vecMulVec (asyGhat Y p n t ω) (asyGhat Y p n t ω)) *
      (kronS 1 (asyXtX Y p n ω))⁻¹

/-- Hansen, (15.11), p. 521: the Newey–West middle matrix
`Ω̂_L = Σ_{|ℓ| ≤ L} w_ℓ Σ_{0 ≤ t−ℓ < n} (ê_{t−ℓ} ⊗ X_{t−ℓ})(ê_t ⊗ X_t)'`,
`w_ℓ = 1 − |ℓ|/(L + 1)`, with lag truncation number `L` (Hansen's `M`). -/
noncomputable def asyOmegaNW (Y : ℤ → Ω → EuclideanSpace ℝ M) (p L n : ℕ) (ω : Ω) :
    Matrix (Σ _ : M, Option (Fin p × M)) (Σ _ : M, Option (Fin p × M)) ℝ :=
  ∑ l ∈ Finset.Icc (-(L : ℤ)) L, (1 - (|l| : ℝ) / ((L : ℝ) + 1)) •
    ∑ t ∈ Finset.range n, if 0 ≤ (t : ℤ) - l ∧ (t : ℤ) - l < n then
      vecMulVec (asyGhat Y p n ((t : ℤ) - l).toNat ω) (asyGhat Y p n t ω) else 0

/-- Hansen, **(15.11)**, p. 521: the Newey–West estimator
`V̂_â = (I_m ⊗ X'X)⁻¹Ω̂_L(I_m ⊗ X'X)⁻¹` (Hansen prints `I_n`). -/
noncomputable def asyVNW (Y : ℤ → Ω → EuclideanSpace ℝ M) (p L n : ℕ) (ω : Ω) :
    Matrix (Σ _ : M, Option (Fin p × M)) (Σ _ : M, Option (Fin p × M)) ℝ :=
  (kronS 1 (asyXtX Y p n ω))⁻¹ * asyOmegaNW Y p L n ω * (kronS 1 (asyXtX Y p n ω))⁻¹

omit mΩ [Fintype M] [DecidableEq M] in
/-- Hansen, §15.11, p. 520: the inverse of a nonzero multiple: `(cA)⁻¹ = c⁻¹A⁻¹` (both sides `0` if
`A` is singular). -/
theorem asy_inv_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0)
    (A : Matrix ι ι ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · let _ := invertibleOfNonzero hc
    rw [Matrix.inv_smul A c h, invOf_eq_inv]
  · have h' : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero, not_not]
      rw [isUnit_iff_ne_zero, not_not] at h
      rw [h, mul_zero]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      smul_zero]

omit mΩ [Fintype M] [DecidableEq M] in
/-- Hansen, §15.11, p. 520: `X'X = n·S_xx` for `n ≥ 1`. -/
theorem asy_XtX_eq (Y : ℤ → Ω → EuclideanSpace ℝ M) (p : ℕ) {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    asyXtX Y p n ω = (n : ℝ) • sxx (varRegressors p Y) n ω := by
  rw [sxx, sampleMeanMat, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn), one_smul]
  rfl

/-- Hansen, p. 520, (15.9): `nV̂_â = Σ̂ ⊗ (n⁻¹X'X)⁻¹ →p Σ ⊗ Q⁻¹` under the conditions of
Theorem 15.9 (`Σ ⊗ Q⁻¹` is `V` under conditional homoskedasticity, `asy_homoskedastic`). -/
theorem asy_vhom_consistent [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y)
    (hL : MemLp (Y 0) 2 P) (p : ℕ) {B : M → EuclideanSpace ℝ (Option (Fin p × M))}
    (horth : ∀ j a, ∫ ω, varRegressors p Y 0 ω a * regErr Y p B j 0 ω ∂P = 0)
    (hSg : (regSigma P Y p B).PosDef) :
    PlimMat P (fun n ω => (n : ℝ) • asyVhom Y p n ω)
      (kronS (regSigma P Y p B) (sigmaXX P (varRegressors p Y))⁻¹) := by
  obtain ⟨hQ, -⟩ := theorem_15_8 hY hst hL p horth hSg
  obtain ⟨-, hS⟩ := theorem_15_9 hY hst herg hL p horth hSg
  intro r s
  obtain ⟨hs, he⟩ := reg_data_stat_erg hY hst herg p r.1
  have hinv := cmt_plimMat_inv (setup_plim_sxx' (fun t => (covstat_measurable_coord r.1).comp
    (hY t)) (reg_measurable_X hY p) hs he (reg_X_memLp hY hst hL p 0)) hQ.det_pos.ne'
  refine (cmt_plim_mul (hS r.1 s.1) (hinv r.2 s.2)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ae_of_all _ fun ω => ?_
  simp only [asyVhom, asy_XtX_eq Y p hn, asy_inv_smul (Nat.cast_ne_zero.2 hn), Matrix.smul_apply,
    kronS, Matrix.of_apply, smul_eq_mul]
  field_simp

omit mΩ [Fintype M] in
/-- Hansen, §15.11, p. 520: `S_xz = diag(n⁻¹X'X)` is symmetric. -/
theorem asy_meSxz_transpose (Y : ℤ → Ω → EuclideanSpace ℝ M) (p n : ℕ) (ω : Ω) :
    (meSxz (ι := M) (kk := fun _ => Option (Fin p × M))
        (ll := fun _ => Option (Fin p × M))
      (fun _ => varRegressors p Y) (fun _ => varRegressors p Y) n ω).transpose =
      meSxz (ι := M) (kk := fun _ => Option (Fin p × M))
        (ll := fun _ => Option (Fin p × M))
        (fun _ => varRegressors p Y) (fun _ => varRegressors p Y) n ω := by
  rw [meSxz, blockDiagonal'_transpose]
  congr 1
  funext m
  exact sur_sxx_transpose (varRegressors p Y) n ω

omit mΩ [Fintype M] [DecidableEq M] in
/-- Hansen, §15.11, p. 520: `sandwich A 1 S = A⁻¹SA⁻¹` for symmetric `A`, nonsingular or not (both
sides are `0` when `A` is singular). -/
theorem asy_sandwich_one {q : Type*} [Fintype q] [DecidableEq q] {A : Matrix q q ℝ}
    (hAt : Aᵀ = A) (S : Matrix q q ℝ) : sandwich A 1 S = A⁻¹ * S * A⁻¹ := by
  by_cases hA : A.det = 0
  · have h1 : ¬ IsUnit (A.transpose * 1 * A).det := by
      rw [Matrix.mul_one, Matrix.det_mul, Matrix.det_transpose, hA, mul_zero]
      exact not_isUnit_zero
    have h2 : ¬ IsUnit A.det := by
      rw [hA]
      exact not_isUnit_zero
    simp only [sandwich, Matrix.nonsing_inv_apply_not_isUnit _ h1,
      Matrix.nonsing_inv_apply_not_isUnit _ h2, Matrix.zero_mul, Matrix.mul_zero]
  · exact Hansen.MultivariateRegression.msys_sandwich_one hAt hA S

omit mΩ in
/-- Hansen, §15.11, p. 520: the robust estimator (15.10) scaled by `n` is Hayashi's `S_xz⁻¹ŜS_xz⁻¹`
(Hansen's `Q̂⁻¹Ω̂Q̂⁻¹`) with the equation-by-equation least squares residuals, for `n ≥ 1`. -/
theorem asy_vrobust_eq (Y : ℤ → Ω → EuclideanSpace ℝ M) (p : ℕ) {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    (n : ℝ) • asyVrobust Y p n ω =
      sandwich (meSxz (ι := M) (kk := fun _ => Option (Fin p × M))
        (ll := fun _ => Option (Fin p × M))
        (fun _ => varRegressors p Y) (fun _ => varRegressors p Y) n ω) 1
        (meShat (kk := fun _ => Option (Fin p × M)) (regDep Y) (fun _ => varRegressors p Y)
          (fun _ => varRegressors p Y) (fun m => olsB (regDep Y m) (varRegressors p Y)) n ω) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hK : kronS 1 (asyXtX Y p n ω) = (n : ℝ) • meSxz (ι := M) (kk := fun _ => Option (Fin p × M))
      (ll := fun _ => Option (Fin p × M)) (fun _ => varRegressors p Y)
      (fun _ => varRegressors p Y) n ω := by
    rw [kronS_one_left, asy_XtX_eq Y p hn, meSxz, ← blockDiagonal'_smul]
    rfl
  have hG : (∑ t ∈ Finset.range n, vecMulVec (asyGhat Y p n t ω) (asyGhat Y p n t ω)) =
      (n : ℝ) • meShat (kk := fun _ => Option (Fin p × M)) (regDep Y)
        (fun _ => varRegressors p Y) (fun _ => varRegressors p Y)
        (fun m => olsB (regDep Y m) (varRegressors p Y)) n ω := by
    ext r s
    simp only [meShat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.sum_apply,
      vecMulVec_apply, asyGhat]
    rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [asy_sandwich_one (asy_meSxz_transpose Y p n ω), asyVrobust, hK, hG, asy_inv_smul hn']
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  convert one_smul ℝ _ using 2
  field_simp

/-- Hansen, p. 520, (15.10): under the conditions of Theorem 15.10 the robust estimator is
consistent, `nV̂_â →p V = (I_m ⊗ Q)⁻¹Ω(I_m ⊗ Q)⁻¹` (HAN11 `theorem_11_3`, with the
residuals of equation-by-equation least squares, consistent by Theorem 15.9). -/
theorem asy_vrobust_consistent [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    {p : ℕ} {a : M → EuclideanSpace ℝ (Option (Fin p × M))} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y) (hY4 : MemLp (Y 0) 4 P)
    {ℱ : Filtration ℕ mΩ} (hXF : ∀ t c, StronglyMeasurable[ℱ t] fun ω => varRegressors p Y t ω c)
    (heF : ∀ j t, StronglyMeasurable[ℱ (t + 1)] (regErr Y p a j t))
    (hmds : ∀ j t, P[regErr Y p a j t | ℱ t] =ᵐ[P] 0) (hSg : (regSigma P Y p a).PosDef)
    (hΩ : (asyOmega P Y p a).det ≠ 0) :
    PlimMat P (fun n ω => (n : ℝ) • asyVrobust Y p n ω)
      ((kronS 1 (sigmaXX P (varRegressors p Y)))⁻¹ * asyOmega P Y p a *
        (kronS 1 (sigmaXX P (varRegressors p Y)))⁻¹) := by
  have hL : MemLp (Y 0) 2 P := hY4.mono_exponent (by norm_num)
  have horth := asy_orth hY hst hL hXF heF hmds
  obtain ⟨hQ, -⟩ := theorem_15_8 hY hst hL p (fun j c => horth j 0 c) hSg
  obtain ⟨hcons, -⟩ := theorem_15_9 hY hst herg hL p (fun j c => horth j 0 c) hSg
  have hQd : (meSigmaXZ P (fun _ : M => varRegressors p Y)
      (fun _ => varRegressors p Y)).det ≠ 0 := by
    rw [asy_sigmaXZ, kronS_det, Matrix.det_one, one_pow, one_mul]
    exact pow_ne_zero _ hQ.det_pos.ne'
  have hX4 := reg_X_memLp hY hst hY4 p 0
  have h46 : Assumption46 (ι := M) P (fun _ => varRegressors p Y)
      (fun _ => varRegressors p Y) := by
    intro _ _ c d
    have := setup_holder_four
    exact (setup_coord_memLp hX4 c).mul (setup_coord_memLp hX4 d)
  have h1 := Hansen.MultivariateRegression.theorem_11_3
    (asy_meAssumptions hY hst herg hL horth) h46
    (asy_assumption45 hY hst hY4 hXF heF hmds hΩ) hQd hcons
  rw [asy_sigmaXZ, asy_smat] at h1
  intro r s
  refine (h1 r s).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact ae_of_all _ fun ω => by simp only [asy_vrobust_eq Y p hn ω]

/-! ### Lag selection (§15.12) -/

/-- Hansen, §15.12, p. 521: the number of parameters `K(p) = m(pm + 1)`. -/
def asyK (m p : ℕ) : ℕ := m * (p * m + 1)

omit [DecidableEq M] in
/-- Hansen, §15.12: `K(p)` counts the coefficients of the system, the entries of `(j, a)` with
`a` the constant or a lag-variable pair. -/
theorem asy_card_coef (p : ℕ) :
    Fintype.card (Σ _ : M, Option (Fin p × M)) = asyK (Fintype.card M) p := by
  simp only [Fintype.card_sigma, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, asyK]

/-- Hansen, §15.12, p. 521: `AIC(p) = n log det Σ̂(p) + 2K(p)`, for the residual covariance
matrices `Σ̂(p)` of the fitted VAR(p) models. -/
noncomputable def asyAIC (n : ℝ) (Sg : ℕ → Matrix M M ℝ) (p : ℕ) : ℝ :=
  n * Real.log (Sg p).det + 2 * (asyK (Fintype.card M) p : ℝ)

/-- Hansen, §15.12: `AIC(p)/n = log det Σ̂(p) + 2K(p)/n` is Hayashi's multivariate
criterion (6.4.12) with `C(n) = 2` (`infoCritVAR`). -/
theorem asy_aic_div {n : ℝ} (hn : n ≠ 0) (Sg : ℕ → Matrix M M ℝ) (p : ℕ) :
    asyAIC n Sg p / n = infoCritVAR n 2 (Fintype.card M) (fun k => Real.log (Sg k).det) p := by
  simp only [asyAIC, infoCritVAR, asyK]
  push_cast
  field_simp

/-- Hansen, §15.12: Stata's `AIC(p)/n` ranks the models as `AIC(p)` does (for `n > 0`). -/
theorem asy_aic_stata {n : ℝ} (hn : 0 < n) (Sg : ℕ → Matrix M M ℝ) (p q : ℕ) :
    asyAIC n Sg p / n ≤ asyAIC n Sg q / n ↔ asyAIC n Sg p ≤ asyAIC n Sg q :=
  div_le_div_iff_of_pos_right hn

/-! ### Non-vacuity -/

/-- Hansen, Theorems 15.8–15.10, non-vacuity: the scalar VAR(1) of the instance, `Y_t = e_t`
(`a_0 = 0`, `A_1 = 0`), with `e_t` the i.i.d. `N(0, 1)` coordinates of `ω ∈ ℝ^ℤ` (HAN14's
`instGauss`). -/
def asyInstY (t : ℤ) (ω : ℤ → ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => ω t

/-- Hansen, Theorems 15.8–15.10, non-vacuity: the information before date `t`, `σ(e_s : s < t)`. -/
noncomputable def asyInstFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℤ → ℝ)) where
  seq k := ⨆ s ∈ Set.Iio (k : ℤ), MeasurableSpace.comap (fun ω : ℤ → ℝ => ω s) inferInstance
  mono' := by
    intro i k hik
    exact iSup₂_le fun s hs => le_iSup₂ (f := fun s (_ : s ∈ Set.Iio (k : ℤ)) =>
      MeasurableSpace.comap (fun ω : ℤ → ℝ => ω s) inferInstance) s
      (Set.mem_Iio.2 (lt_of_lt_of_le (Set.mem_Iio.1 hs) (by exact_mod_cast hik)))
  le' := fun _ => iSup₂_le fun s _ => (measurable_pi_apply s).comap_le

/-- Hansen, Theorems 15.8–15.10, non-vacuity: in the instance, `e_s` is known at every later date.
-/
theorem asy_inst_meas {s : ℤ} {t : ℕ} (h : s < t) :
    Measurable[asyInstFiltration t] fun ω : ℤ → ℝ => ω s :=
  measurable_iff_comap_le.2 (le_iSup₂ (f := fun s (_ : s ∈ Set.Iio (t : ℤ)) =>
    MeasurableSpace.comap (fun ω : ℤ → ℝ => ω s) inferInstance) s (Set.mem_Iio.2 h))

/-- Hansen, Theorems 15.8–15.10, non-vacuity: in the instance the errors (with the true coefficients
`0`) are `e_t = ω_t`. -/
theorem asy_inst_err (j : Fin 1) (t : ℕ) :
    regErr asyInstY 1 0 j t = fun ω => ω t := by
  funext ω
  simp [regErr, olsErr, regDep, asyInstY]

/-- Hansen, Theorems 15.8–15.10, non-vacuity: in the instance the regressors are
`X_t = (1, ω_{t−1})`. -/
theorem asy_inst_X (t : ℕ) (ω : ℤ → ℝ) (i : Fin 1) (m : Fin 1) :
    varRegressors 1 asyInstY t ω (some (i, m)) = ω ((t : ℤ) - 1) := by
  rw [reg_X_some, Fin.fin_one_eq_zero i]
  simp [asyInstY]

/-- Hansen, Theorems 15.8–15.10, non-vacuity: the scalar VAR(1) `Y_t = e_t`, `e_t` i.i.d. `N(0, 1)`
(true coefficients `0`), is strictly stationary and ergodic with all moments, its errors are a
martingale difference sequence for `σ(e_s : s < t)` with `X_t = (1, e_{t−1})` known before
date `t`, and `Σ = 1 > 0`, `Ω = I_2` nonsingular. -/
theorem asy_instance :
    (∀ t, Measurable (asyInstY t)) ∧ IsStrictlyStationary Hansen.TimeSeries.instGauss asyInstY ∧
      IsErgodicProc Hansen.TimeSeries.instGauss asyInstY ∧
      MemLp (asyInstY 0) 2 Hansen.TimeSeries.instGauss ∧
      MemLp (asyInstY 0) 4 Hansen.TimeSeries.instGauss ∧
      (∀ t c, StronglyMeasurable[asyInstFiltration t] fun ω => varRegressors 1 asyInstY t ω c) ∧
      (∀ j t, StronglyMeasurable[asyInstFiltration (t + 1)] (regErr asyInstY 1 0 j t)) ∧
      (∀ j t, Hansen.TimeSeries.instGauss[regErr asyInstY 1 0 j t | asyInstFiltration t]
        =ᵐ[Hansen.TimeSeries.instGauss] 0) ∧
      (regSigma Hansen.TimeSeries.instGauss asyInstY 1 0).PosDef ∧
      (asyOmega Hansen.TimeSeries.instGauss asyInstY 1 0).det ≠ 0 := by
  set G := Hansen.TimeSeries.instGauss with hG
  obtain ⟨hm, hind, hid⟩ := as_gaussian_iid
  obtain ⟨⟨hcs, hmean0, -⟩, hvar⟩ := as_gaussian_whiteNoise
  have hmean : ∀ t : ℤ, ∫ ω, ω t ∂G = 0 := fun t => hmean0 t
  obtain ⟨hst0, herg0⟩ := as_iid_int hm hind hid
  have hf : Measurable fun r : ℝ => (WithLp.toLp 2 fun _ : Fin 1 => r : EuclideanSpace ℝ (Fin 1)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun _ => measurable_id)
  have hYm : ∀ t, Measurable (asyInstY t) := fun t => hf.comp (hm t)
  have hmem : ∀ q : ℝ≥0∞, MemLp (fun ω : ℤ → ℝ => ω 0) q G → MemLp (asyInstY 0) q G :=
    fun q h => MemLp.of_eval_piLp fun _ => h
  have hL2 : MemLp (fun ω : ℤ → ℝ => ω 0) 2 G := hcs.1 0
  have hL4 : MemLp (fun ω : ℤ → ℝ => ω 0) 4 G := by
    have h := Hansen.TimeSeries.inst_memLp 4
    rw [ENNReal.ofReal_ofNat] at h
    exact h
  -- second moments
  have h00 : ∫ ω, ω 0 * ω 0 ∂G = 1 := by
    have h := covariance_eq_sub hL2 hL2
    have hv : cov[fun ω : ℤ → ℝ => ω 0, fun ω : ℤ → ℝ => ω 0; G] = 1 := hvar
    rw [hv, hmean 0, mul_zero, sub_zero] at h
    exact h.symm
  have hindep : IndepFun (fun ω : ℤ → ℝ => ω 0) (fun ω : ℤ → ℝ => ω (-1)) G :=
    hind.indepFun (by norm_num)
  have hsq1 : ∫ ω, ω (-1) * ω (-1) ∂G = 1 := by
    rw [← h00]
    exact ((hid (-1)).comp (measurable_id.mul measurable_id)).integral_eq
  have hprod : ∀ φ ψ : ℝ → ℝ, Measurable φ → Measurable ψ →
      ∫ ω, φ (ω 0) * ψ (ω (-1)) ∂G = (∫ ω, φ (ω 0) ∂G) * ∫ ω, ψ (ω (-1)) ∂G := by
    intro φ ψ hφ hψ
    exact (hindep.comp hφ hψ).integral_fun_mul_eq_mul_integral
      (hφ.comp (hm 0)).aestronglyMeasurable (hψ.comp (hm (-1))).aestronglyMeasurable
  have hmd : ∀ t : ℕ, G[fun ω => ω (t : ℤ) | asyInstFiltration t] =ᵐ[G] 0 := by
    intro t
    have hiI := (iIndepFun_iff_iIndep _ _ _).1 hind
    have h := indep_iSup_of_disjoint (m := fun i : ℤ => MeasurableSpace.comap
      (fun ω : ℤ → ℝ => ω i) inferInstance) (fun i => (hm i).comap_le) hiI
      (S := {(t : ℤ)}) (T := Set.Iio (t : ℤ)) (Set.disjoint_singleton_left.2 (by simp))
    rw [iSup_singleton] at h
    have h2 := condExp_indep_eq (hm (t : ℤ)).comap_le (asyInstFiltration.le t)
      (comap_measurable (fun ω : ℤ → ℝ => ω t)).stronglyMeasurable h
    rw [hmean] at h2
    exact h2
  refine ⟨hYm, stat_comp hm hst0 hf, erg_comp herg0 hf, hmem 2 hL2, hmem 4 hL4,
    fun t c => ?_, fun j t => ?_, fun j t => ?_, ?_, ?_⟩
  · rcases c with _ | ⟨i, m⟩
    · exact stronglyMeasurable_const
    · have e : (fun ω => varRegressors 1 asyInstY t ω (some (i, m))) =
          fun ω : ℤ → ℝ => ω ((t : ℤ) - 1) := funext fun ω => asy_inst_X t ω i m
      rw [e]
      exact (asy_inst_meas (by omega)).stronglyMeasurable
  · rw [asy_inst_err]
    exact (asy_inst_meas (by push_cast; omega)).stronglyMeasurable
  · rw [asy_inst_err]
    exact hmd t
  · have e : regSigma G asyInstY 1 0 = 1 := by
      ext j k
      rw [Fin.fin_one_eq_zero j, Fin.fin_one_eq_zero k]
      simp only [regSigma, Matrix.of_apply, asy_inst_err, Nat.cast_zero, Matrix.one_apply_eq]
      exact h00
    rw [e]
    exact Matrix.PosDef.one
  · have e : asyOmega G asyInstY 1 0 = 1 := by
      ext ⟨j, c⟩ ⟨k, d⟩
      rw [Fin.fin_one_eq_zero j, Fin.fin_one_eq_zero k]
      simp only [asyOmega, Matrix.of_apply, asy_inst_err, Nat.cast_zero]
      rcases c with _ | ⟨i, m⟩ <;> rcases d with _ | ⟨i', m'⟩
      · simp only [reg_X_none, mul_one, Matrix.one_apply_eq]
        exact h00
      · simp only [reg_X_none, asy_inst_X, Nat.cast_zero, zero_sub, one_mul]
        rw [Matrix.one_apply_ne (by simp)]
        rw [hprod (fun x => x * x) (fun x => x) (measurable_id.mul measurable_id)
          measurable_id', hmean (-1), mul_zero]
      · simp only [reg_X_none, asy_inst_X, Nat.cast_zero, zero_sub, mul_one]
        rw [Matrix.one_apply_ne (by simp)]
        rw [hprod (fun x => x * x) (fun x => x) (measurable_id.mul measurable_id)
          measurable_id', hmean (-1), mul_zero]
      · simp only [asy_inst_X, Nat.cast_zero, zero_sub]
        rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero i', Fin.fin_one_eq_zero m,
          Fin.fin_one_eq_zero m', Matrix.one_apply_eq]
        rw [hprod (fun x => x * x) (fun x => x * x) (measurable_id.mul measurable_id)
          (measurable_id.mul measurable_id), h00, hsq1, one_mul]
    rw [e, Matrix.det_one]
    exact one_ne_zero

/-- Hansen, Theorems 15.8–15.10, non-vacuity, conclusions: Theorems 15.9 and 15.10 apply to the
instance `asy_instance`. -/
theorem asy_instance_applies :
    (∀ j, TendstoInMeasure Hansen.TimeSeries.instGauss
        (olsB (regDep asyInstY j) (varRegressors 1 asyInstY)) atTop (fun _ => 0)) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (asyAhat asyInstY 1 n ω - meStack 0))
        atTop id (fun _ => Hansen.TimeSeries.instGauss) (multivariateGaussian 0
          ((kronS 1 (sigmaXX Hansen.TimeSeries.instGauss (varRegressors 1 asyInstY)))⁻¹ *
            asyOmega Hansen.TimeSeries.instGauss asyInstY 1 0 *
            (kronS 1 (sigmaXX Hansen.TimeSeries.instGauss (varRegressors 1 asyInstY)))⁻¹)) := by
  obtain ⟨hm, hst, herg, hL2, hL4, hXF, heF, hmds, hSg, hΩ⟩ := asy_instance
  have horth := asy_orth hm hst hL2 hXF heF hmds
  exact ⟨(theorem_15_9 hm hst herg hL2 1 (fun j c => horth j 0 c) hSg).1,
    theorem_15_10 hm hst herg hL4 hXF heF hmds hSg hΩ⟩

end Hansen.MultivariateTimeSeries
