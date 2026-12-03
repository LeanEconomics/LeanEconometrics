/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSerialCorrelation.LagSelection
import HANTimeSeries.Estimation
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# VAR regression notation, identification and estimation (Hansen §§15.8–15.9, pp. 518–519)

Bruce E. Hansen, *Econometrics* (2022), §§15.8–15.9 and the proof of Theorem 15.8 (§15.31,
p. 544). The VAR(p) is a multivariate regression `Y_t = A'X_t + e_t` with the common regressors
`X_t = (1, Y_{t−1}', …, Y_{t−p}')'`, Hayashi's `varRegressors` (indexed by `none`, the
constant, and `(i, m)`, the `m`-th variable at lag `i + 1`), for a vector process `Y` on `ℤ`
and observations `t ∈ ℕ`.

* (15.5)–(15.7): the dependent variables `Y_{jt}` (`regDep`), the projection coefficients
  `a_j = E[X_tX_t']⁻¹E[X_tY_{jt}]` (`regCoef`, Hansen's `projCoef` equation by equation), the
  errors `e_{jt} = Y_{jt} − X_t'b_j` (`regErr`) and `Σ = E[e_te_t']` (`regSigma`); for a strictly
  stationary `Y` with `E‖Y_t‖² < ∞` and `Q` nonsingular, the projection errors satisfy
  `E[X_te_{jt}] = 0` at every date (`eq_15_7`, from Hayashi's (2.9.6)).
* Hansen, **Theorem 15.8** (`theorem_15_8`): if `Y_t` is strictly stationary with
  `E‖Y_t‖² < ∞` and the projection errors (any `b_j` with `E[X_0e_{j0}] = 0`; they exist in `L²`
  even when `Q` is singular) have `Σ > 0`, then `Q = E[X_tX_t'] > 0` and the coefficients are
  identified (`b_j = a_j`).
* Hansen, **Theorem 15.9** (`theorem_15_9`): if in addition `Y_t` is ergodic, least squares
  `â_j →p a_j` for every equation (HAN14 `theorem_14_35`) and `Σ̂ = n⁻¹Σ_t ê_tê_t' →p Σ`
  (`regSigmaHat`, (15.8); Hayashi's `prop_4_1`). The systems estimator is equation-by-equation
  least squares (`reg_systems_ols`, Hayashi's `eq_6_4_9`).

The joint process `(Y_{jt}, X_t)` (and the joint observation of the whole system) is a function
of the past path `(Y_t, Y_{t−1}, …)`, hence strictly stationary and ergodic when `Y_t` is
(`reg_window`, F5's Theorems 14.2 and 14.5 restricted to `t ≥ 0`).

**Proof of Theorem 15.8.** `Q` is the Gram matrix of the coordinates of `X_0` in `L²`, so it
suffices that `v'X_0 = 0` a.s. forces `v = 0`. By induction on the lag, if the coefficients of
lags `1, …, i` vanish, shifting the relation by `i + 1` dates (strict stationarity) gives
`c'Y_0 = d'X_0` a.s. for the lag-`(i + 1)` block `c`; then `c'e_0` lies in the span of the
coordinates of `X_0`, to which the errors are orthogonal, so `c'Σc = E(c'e_0)² = 0` and `c = 0`.
Finally the constant's coefficient vanishes. Hansen's proof (p. 544) speaks of regressing
`Y_{1t}` on "`Y_{2t}, …, Y_{pt}`"; the contemporaneous variables are `Y_{2t}, …, Y_{mt}`
(`docs/corrections.md`).
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
  Econometrics.Asymptotics Hayashi.LargeSampleTheory Hayashi.SerialCorrelation
  Hayashi.MultipleEquationGMM Hansen.AsymptoticLeastSquares
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {M : Type*} [Fintype M]
  [DecidableEq M]

/-! ### Notation (15.5)–(15.8) -/

/-- Hansen, (15.5), p. 518: the dependent variable `Y_{jt}` of the `j`-th VAR equation,
observations `t ≥ 0`. -/
def regDep (Y : ℤ → Ω → EuclideanSpace ℝ M) (j : M) : ℕ → Ω → ℝ := fun t ω => Y t ω j

/-- Hansen, (15.5), p. 518: the error `e_{jt} = Y_{jt} − X_t'b_j` of the `j`-th equation for
coefficient vectors `b_j`, with `X_t = (1, Y_{t−1}', …, Y_{t−p}')'`. -/
noncomputable abbrev regErr (Y : ℤ → Ω → EuclideanSpace ℝ M) (p : ℕ)
    (B : M → EuclideanSpace ℝ (Option (Fin p × M))) (j : M) : ℕ → Ω → ℝ :=
  olsErr (regDep Y j) (varRegressors p Y) (B j)

/-- Hansen, (15.6), p. 518: the error covariance matrix `Σ = E[e_te_t']`. -/
noncomputable def regSigma (P : Measure Ω) (Y : ℤ → Ω → EuclideanSpace ℝ M) (p : ℕ)
    (B : M → EuclideanSpace ℝ (Option (Fin p × M))) : Matrix M M ℝ :=
  Matrix.of fun j k => ∫ ω, regErr Y p B j 0 ω * regErr Y p B k 0 ω ∂P

/-- Hansen, p. 518: the projection coefficients `A = E[X_tX_t']⁻¹E[X_tY_t']`, column `a_j` for
equation `j` (Hansen's `projCoef`). -/
noncomputable def regCoef (P : Measure Ω) (Y : ℤ → Ω → EuclideanSpace ℝ M) (p : ℕ) (j : M) :
    EuclideanSpace ℝ (Option (Fin p × M)) :=
  projCoef P (regDep Y j) (varRegressors p Y)

/-- Hansen, (15.8), p. 519: `Σ̂ = n⁻¹Σ_t ê_tê_t'` with the least squares residuals
`ê_{jt} = Y_{jt} − X_t'â_j`. -/
noncomputable def regSigmaHat (Y : ℤ → Ω → EuclideanSpace ℝ M) (p : ℕ) (n : ℕ) (ω : Ω) :
    Matrix M M ℝ :=
  Matrix.of fun j k => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
    (regDep Y j t ω - inner ℝ (varRegressors p Y t ω)
        (olsB (regDep Y j) (varRegressors p Y) n ω)) *
      (regDep Y k t ω - inner ℝ (varRegressors p Y t ω)
        (olsB (regDep Y k) (varRegressors p Y) n ω))

/-- Hansen, p. 518: the regressors `X_t = (1, Y_{t−1}', …, Y_{t−p}')'` as a function of the past
path `z = (Y_t, Y_{t−1}, …)`. -/
noncomputable def regXmap (p : ℕ) (z : ℕ → EuclideanSpace ℝ M) :
    EuclideanSpace ℝ (Option (Fin p × M)) :=
  WithLp.toLp 2 fun a => match a with
    | none => 1
    | some (i, m) => z ((i : ℕ) + 1) m

omit [Fintype M] [DecidableEq M] mΩ in
/-- Hansen, §15.8, p. 518: `X_t` is `regXmap` of the past path at `t`. -/
theorem reg_varRegressors_eq (p : ℕ) (Y : ℤ → Ω → EuclideanSpace ℝ M) (t : ℕ) (ω : Ω) :
    varRegressors p Y t ω = regXmap p (pastPath (procPath Y ω) t) := by
  ext a
  rcases a with _ | ⟨i, m⟩ <;> rfl

omit [Fintype M] [DecidableEq M] in
/-- Hansen, §15.8, p. 518: the regressor map is measurable. -/
theorem reg_measurable_Xmap [Finite M] (p : ℕ) :
    Measurable (regXmap (M := M) p) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun a => ?_)
  rcases a with _ | ⟨i, m⟩
  · exact measurable_const
  · exact (covstat_measurable_coord m).comp (measurable_pi_apply _)

omit [Fintype M] [DecidableEq M] in
/-- Hansen, §15.8, p. 518: the regressors are measurable. -/
theorem reg_measurable_X [Finite M] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (p : ℕ) (t : ℕ) : Measurable (varRegressors p Y t) := by
  have e : varRegressors p Y t = fun ω => regXmap p (pastPath (procPath Y ω) t) :=
    funext fun ω => reg_varRegressors_eq p Y t ω
  rw [e]
  exact (reg_measurable_Xmap p).comp (measurable_pi_iff.2 fun j => hY _)

omit [Fintype M] [DecidableEq M] mΩ in
/-- Hansen, §15.8, p. 518: the `(i, m)` coordinate of `X_t` is `Y_{m, t−i−1}`. -/
theorem reg_X_some (p : ℕ) (Y : ℤ → Ω → EuclideanSpace ℝ M) (t : ℕ) (ω : Ω) (i : Fin p)
    (m : M) : varRegressors p Y t ω (some (i, m)) = Y ((t : ℤ) - ((i : ℕ) + 1)) ω m := by
  change Y ((t : ℤ) - (((i : ℕ) + 1 : ℕ) : ℤ)) ω m = _
  push_cast
  rfl

omit [Fintype M] [DecidableEq M] mΩ in
/-- Hansen, §15.8, p. 518: the constant coordinate of `X_t` is `1`. -/
theorem reg_X_none (p : ℕ) (Y : ℤ → Ω → EuclideanSpace ℝ M) (t : ℕ) (ω : Ω) :
    varRegressors p Y t ω none = 1 := rfl

/-! ### Stationarity and moments of the regression data -/

omit [Fintype M] [DecidableEq M] in
/-- Hansen, §15.9, p. 519: any measurable function of the past path, `φ(Y_t, Y_{t−1}, …)`, `t ≥ 0`,
is strictly stationary and ergodic when `Y_t` is (F5's Theorem 14.5, restricted to `t ≥ 0`). -/
theorem reg_window [IsProbabilityMeasure P] {F : Type*} [MeasurableSpace F]
    {Y : ℤ → Ω → EuclideanSpace ℝ M} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y)
    {φ : (ℕ → EuclideanSpace ℝ M) → F} (hφ : Measurable φ) :
    IsStrictlyStationary P (fun (t : ℕ) ω => φ (pastPath (procPath Y ω) t)) ∧
      IsErgodicProc P (fun (t : ℕ) ω => φ (pastPath (procPath Y ω) t)) := by
  obtain ⟨h1, h2⟩ := theorem_14_5 hY hst herg hφ
  have hmeas : ∀ t : ℤ, Measurable fun ω => φ (pastPath (procPath Y ω) t) := fun t =>
    hφ.comp (measurable_pi_iff.2 fun j => hY _)
  exact ⟨stat_restrict hmeas h1, erg_restrict h2⟩

omit [Fintype M] [DecidableEq M] in
/-- Hansen, §15.9, p. 519: strict stationarity alone (F5's Theorem 14.2, restricted to `t ≥ 0`). -/
theorem reg_window_stat [IsProbabilityMeasure P] {F : Type*} [MeasurableSpace F]
    {Y : ℤ → Ω → EuclideanSpace ℝ M} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) {φ : (ℕ → EuclideanSpace ℝ M) → F} (hφ : Measurable φ) :
    IsStrictlyStationary P (fun (t : ℕ) ω => φ (pastPath (procPath Y ω) t)) := by
  have hmeas : ∀ t : ℤ, Measurable fun ω => φ (pastPath (procPath Y ω) t) := fun t =>
    hφ.comp (measurable_pi_iff.2 fun j => hY _)
  exact stat_restrict hmeas (theorem_14_2 hY hst hφ)

omit mΩ [Fintype M] [DecidableEq M] in
/-- Hansen, §15.9, p. 519: the data `(Y_{jt}, X_t)` of the `j`-th equation as a function of the past
path. -/
theorem reg_data_eq (p : ℕ) (Y : ℤ → Ω → EuclideanSpace ℝ M) (j : M) :
    (fun (t : ℕ) ω => (regDep Y j t ω, varRegressors p Y t ω)) =
      fun (t : ℕ) ω => (fun z : ℕ → EuclideanSpace ℝ M => (z 0 j, regXmap p z))
        (pastPath (procPath Y ω) t) := by
  funext t ω
  simp only [reg_varRegressors_eq, regDep, pastPath, procPath, Nat.cast_zero, sub_zero]

omit [Fintype M] [DecidableEq M] in
/-- Hansen, §15.9, p. 519: the map `z ↦ (z_0j, X(z))` is measurable. -/
theorem reg_measurable_data [Finite M] (p : ℕ) (j : M) :
    Measurable fun z : ℕ → EuclideanSpace ℝ M => (z 0 j, regXmap p z) :=
  ((covstat_measurable_coord j).comp (measurable_pi_apply 0)).prodMk (reg_measurable_Xmap p)

omit [Fintype M] [DecidableEq M] in
/-- Hansen, §15.9, p. 519: the data `(Y_{jt}, X_t)` of each equation are strictly stationary when
`Y_t` is. -/
theorem reg_data_stat [Finite M] [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (p : ℕ) (j : M) :
    IsStrictlyStationary P (fun (t : ℕ) ω => (regDep Y j t ω, varRegressors p Y t ω)) := by
  rw [reg_data_eq]
  exact reg_window_stat hY hst (reg_measurable_data p j)

omit [Fintype M] [DecidableEq M] in
/-- Hansen, p. 519: the data `(Y_{jt}, X_t)` of each equation are strictly stationary and
ergodic when `Y_t` is. -/
theorem reg_data_stat_erg [Finite M] [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y)
    (p : ℕ) (j : M) :
    IsStrictlyStationary P (fun (t : ℕ) ω => (regDep Y j t ω, varRegressors p Y t ω)) ∧
      IsErgodicProc P (fun (t : ℕ) ω => (regDep Y j t ω, varRegressors p Y t ω)) := by
  rw [reg_data_eq]
  exact reg_window hY hst herg (reg_measurable_data p j)

omit [Fintype M] [DecidableEq M] in
/-- Hansen, §15.9, p. 519: the joint observation `w_t = (Y_{jt}, X_t, X_t)_j` of the VAR system
(Hayashi's Assumption 4.2 with common regressors and instruments `X_t`) is strictly stationary and
ergodic when `Y_t` is. -/
theorem reg_meW_stat_erg [Finite M] [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y)
    (p : ℕ) :
    IsStrictlyStationary P (meW (kk := fun _ => Option (Fin p × M))
      (ll := fun _ => Option (Fin p × M)) (regDep Y) (fun _ => varRegressors p Y)
      (fun _ => varRegressors p Y)) ∧
    IsErgodicProc P (meW (kk := fun _ => Option (Fin p × M))
      (ll := fun _ => Option (Fin p × M)) (regDep Y) (fun _ => varRegressors p Y)
      (fun _ => varRegressors p Y)) := by
  set φ : (ℕ → EuclideanSpace ℝ M) → (M → ℝ × EuclideanSpace ℝ (Option (Fin p × M)) ×
      EuclideanSpace ℝ (Option (Fin p × M))) := fun z m => (z 0 m, regXmap p z, regXmap p z)
  have hφ : Measurable φ := measurable_pi_iff.2 fun m =>
    ((covstat_measurable_coord m).comp (measurable_pi_apply 0)).prodMk
      ((reg_measurable_Xmap p).prodMk (reg_measurable_Xmap p))
  have e : meW (kk := fun _ => Option (Fin p × M)) (ll := fun _ => Option (Fin p × M))
      (regDep Y) (fun _ => varRegressors p Y) (fun _ => varRegressors p Y) =
      fun (t : ℕ) ω => φ (pastPath (procPath Y ω) t) := by
    funext t ω
    funext m
    simp only [meW, φ, reg_varRegressors_eq, regDep, pastPath, procPath, Nat.cast_zero,
      sub_zero]
  rw [e]
  exact reg_window hY hst herg hφ

omit [DecidableEq M] in
/-- Hansen, §15.9, p. 519: moments of `Y_t` give moments of the regressors: `E‖Y_t‖^q < ∞` implies
`E‖X_t‖^q < ∞`. -/
theorem reg_X_memLp [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) {q : ℝ≥0∞}
    (hL : MemLp (Y 0) q P) (p : ℕ) (t : ℕ) : MemLp (varRegressors p Y t) q P := by
  refine MemLp.of_eval_piLp fun a => ?_
  rcases a with _ | ⟨i, m⟩
  · exact memLp_const 1
  · simp only [reg_X_some]
    exact setup_coord_memLp ((stat_identDistrib hY hst _).memLp_iff.2 hL) m

/-! ### `L²` bookkeeping -/

omit [Fintype M] [DecidableEq M] in
/-- Hansen, §15.31, p. 544 (proof of Theorem 15.8): a finite linear combination of `L²` classes is
represented by the pointwise combination. -/
theorem reg_lp_sum {ι : Type*} [Fintype ι] {u : ι → Ω → ℝ} (hu : ∀ a, MemLp (u a) 2 P)
    (g : ι → ℝ) :
    ((∑ a, g a • (hu a).toLp (u a) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω => ∑ a, g a * u a ω := by
  classical
  suffices h : ∀ s : Finset ι, ((∑ a ∈ s, g a • (hu a).toLp (u a) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ a ∈ s, g a * u a ω from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a • (hu a).toLp (u a)) (∑ b ∈ s, g b • (hu b).toLp (u b)),
      Lp.coeFn_smul (g a) ((hu a).toLp (u a)), (hu a).coeFn_toLp, ih] with ω h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]

omit [Fintype M] [DecidableEq M] in
/-- Hansen, §15.31, p. 544 (proof of Theorem 15.8): a matrix of second moments `E[u_au_b]` is the
Gram matrix of the `L²` classes. -/
theorem reg_gram {ι : Type*} {u : ι → Ω → ℝ} (hu : ∀ a, MemLp (u a) 2 P) :
    (Matrix.of fun a b => ∫ ω, u a ω * u b ω ∂P) =
      Matrix.gram ℝ fun a => (hu a).toLp (u a) := by
  ext a b
  simp only [Matrix.of_apply, Matrix.gram_apply, linproc_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(hu a).coeFn_toLp, (hu b).coeFn_toLp] with ω h1 h2
  rw [h1, h2]

/-! ### Theorem 15.8 -/

omit mΩ [DecidableEq M] in
/-- Hansen, §15.31, p. 544 (proof of Theorem 15.8): the regression relation `Σ_a g_aX_{a,s}` at date
`s`, written out by lags. -/
theorem reg_relation_apply (p : ℕ) (Y : ℤ → Ω → EuclideanSpace ℝ M)
    (g : Option (Fin p × M) → ℝ) (s : ℤ) (ω : Ω) :
    ∑ a, g a * regXmap p (pastPath (procPath Y ω) s) a =
      g none + ∑ i : Fin p, ∑ m, g (some (i, m)) * Y (s - ((i : ℕ) + 1)) ω m := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type]
  simp [regXmap, pastPath, procPath]

/-- Hansen, **Theorem 15.8** (p. 518; proof p. 544): if `Y_t` is strictly stationary with
`E‖Y_t‖² < ∞`, and the projection errors `e_{jt} = Y_{jt} − X_t'b_j` (any coefficients with
`E[X_0e_{j0}] = 0`) have `Σ = E[e_te_t'] > 0`, then `Q = E[X_tX_t'] > 0` and the coefficient
vectors are identified: `b_j = E[X_tX_t']⁻¹E[X_tY_{jt}]`. -/
theorem theorem_15_8 [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (hL : MemLp (Y 0) 2 P)
    (p : ℕ) {B : M → EuclideanSpace ℝ (Option (Fin p × M))}
    (horth : ∀ j a, ∫ ω, varRegressors p Y 0 ω a * regErr Y p B j 0 ω ∂P = 0)
    (hSg : (regSigma P Y p B).PosDef) :
    (sigmaXX P (varRegressors p Y)).PosDef ∧ ∀ j, B j = regCoef P Y p j := by
  classical
  have hX2 : MemLp (varRegressors p Y 0) 2 P := reg_X_memLp hY hst hL p 0
  have hXa : ∀ a, MemLp (fun ω => varRegressors p Y 0 ω a) 2 P := fun a =>
    setup_coord_memLp hX2 a
  have he : ∀ j, MemLp (regErr Y p B j 0) 2 P := fun j =>
    setup_err_memLp (y := regDep Y j) (setup_coord_memLp hL j) hX2 (B j)
  -- the span of the coordinates of `X_0` is orthogonal to every error
  set V : Submodule ℝ (Ω → ℝ) :=
    Submodule.span ℝ (Set.range fun a ω => varRegressors p Y 0 ω a) with hVdef
  have hXV : ∀ a, (fun ω => varRegressors p Y 0 ω a) ∈ V := fun a =>
    Submodule.subset_span ⟨a, rfl⟩
  have hV : ∀ u ∈ V, MemLp u 2 P ∧ ∀ j, ∫ ω, u ω * regErr Y p B j 0 ω ∂P = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, rfl⟩ := hu
      exact ⟨hXa a, fun j => horth j a⟩
    | zero => exact ⟨MemLp.zero, fun j => by simp⟩
    | add u v _ _ hu hv =>
      refine ⟨hu.1.add hv.1, fun j => ?_⟩
      have h1 : Integrable (fun ω => u ω * regErr Y p B j 0 ω) P := hu.1.integrable_mul (he j)
      have h2 : Integrable (fun ω => v ω * regErr Y p B j 0 ω) P := hv.1.integrable_mul (he j)
      simp only [Pi.add_apply, add_mul]
      rw [integral_add h1 h2, hu.2 j, hv.2 j, add_zero]
    | smul c u _ hu =>
      refine ⟨hu.1.const_smul c, fun j => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, hu.2 j, mul_zero]
  have hinner : ∀ b : EuclideanSpace ℝ (Option (Fin p × M)),
      (fun ω => inner ℝ (varRegressors p Y 0 ω) b) ∈ V := by
    intro b
    have e : (fun ω => inner ℝ (varRegressors p Y 0 ω) b) =
        ∑ a, b a • fun ω => varRegressors p Y 0 ω a := by
      funext ω
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
    rw [e]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hXV a)
  have hQ : sigmaXX P (varRegressors p Y) =
      Matrix.gram ℝ fun a => (hXa a).toLp (fun ω => varRegressors p Y 0 ω a) := reg_gram hXa
  have hS : regSigma P Y p B = Matrix.gram ℝ fun j => (he j).toLp (regErr Y p B j 0) :=
    reg_gram he
  have hli : LinearIndependent ℝ fun a => (hXa a).toLp (fun ω => varRegressors p Y 0 ω a) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hz : ∀ᵐ ω ∂P, ∑ a, g a * varRegressors p Y 0 ω a = 0 := by
      have h1 : ((∑ a, g a • (hXa a).toLp (fun ω => varRegressors p Y 0 ω a) : Lp ℝ 2 P) :
          Ω → ℝ) =ᵐ[P] fun ω => ∑ a, g a * varRegressors p Y 0 ω a := reg_lp_sum hXa g
      rw [hg] at h1
      filter_upwards [h1, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
      rw [← h1, h2]
      rfl
    -- the relation holds at every date, by strict stationarity
    set φ : (ℕ → EuclideanSpace ℝ M) → ℝ := fun z => ∑ a, g a * regXmap p z a with hφdef
    have hφ : Measurable φ := Finset.measurable_sum _ fun a _ =>
      measurable_const.mul ((covstat_measurable_coord a).comp (reg_measurable_Xmap p))
    have hZm : ∀ s : ℤ, Measurable fun ω => φ (pastPath (procPath Y ω) s) := fun s =>
      hφ.comp (measurable_pi_iff.2 fun j => hY _)
    have hZ0 : ∀ᵐ ω ∂P, φ (pastPath (procPath Y ω) 0) = 0 := by
      filter_upwards [hz] with ω hω
      rw [← hω]
      have e := reg_varRegressors_eq p Y 0 ω
      rw [Nat.cast_zero] at e
      simp only [φ, e]
    have hZ : ∀ s : ℤ, ∀ᵐ ω ∂P, g none + ∑ i : Fin p, ∑ m,
        g (some (i, m)) * Y (s - ((i : ℕ) + 1)) ω m = 0 := by
      intro s
      have h := (stat_identDistrib hZm (theorem_14_2 hY hst hφ) s).symm.ae_snd
        (p := fun x : ℝ => x = 0) (measurableSet_singleton 0) hZ0
      filter_upwards [h] with ω hω
      rw [← reg_relation_apply p Y g s ω]
      exact hω
    -- by induction on the lag, every lag coefficient vanishes
    have hsome : ∀ n : ℕ, ∀ i : Fin p, (i : ℕ) = n → ∀ m, g (some (i, m)) = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro i hi
      set c : M → ℝ := fun m => g (some (i, m)) with hc
      set T : Fin p → Ω → ℝ := fun i' ω =>
        ∑ m, g (some (i', m)) * Y ((i : ℤ) + 1 - ((i' : ℕ) + 1)) ω m with hT
      have hTlt : ∀ i' : Fin p, i' < i → ∀ ω, T i' ω = 0 := by
        intro i' hi' ω
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [ih (i' : ℕ) (by rw [← hi]; exact hi') i' rfl m, zero_mul]
      have hTeq : ∀ ω, T i ω = ∑ m, c m * regDep Y m 0 ω := by
        intro ω
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [regDep, Nat.cast_zero, sub_self, c]
      -- the remaining lags lie in the span of `X_0`
      have hTV : ∀ i' : Fin p, i < i' → (fun ω => T i' ω) ∈ V := by
        intro i' hii'
        have hlt : (i : ℕ) < i' := hii'
        have e : (fun ω => T i' ω) = ∑ m, g (some (i', m)) • fun ω =>
            varRegressors p Y 0 ω (some (⟨(i' : ℕ) - i - 1, by omega⟩, m)) := by
          funext ω
          simp only [hT, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, reg_X_some]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hidx : ((i : ℕ) : ℤ) + 1 - (((i' : ℕ) : ℤ) + 1) =
              ((0 : ℕ) : ℤ) - ((((i' : ℕ) - (i : ℕ) - 1 : ℕ) : ℤ) + 1) := by omega
          rw [hidx]
        rw [e]
        exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hXV _)
      set u : Ω → ℝ := -((fun _ => g none) + ∑ i' : Fin p, if i < i' then (fun ω => T i' ω)
        else 0) with hu
      have huV : u ∈ V := by
        have hconst : (fun _ : Ω => g none) = g none • fun ω => varRegressors p Y 0 ω none := by
          funext ω
          simp [reg_X_none]
        refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i' _ => ?_))
        · rw [hconst]
          exact Submodule.smul_mem _ _ (hXV none)
        · split_ifs with h
          · exact hTV i' h
          · exact Submodule.zero_mem _
      have hu_apply : ∀ ω, u ω = -(g none + ∑ i' : Fin p, if i < i' then T i' ω else 0) := by
        intro ω
        simp only [hu, Pi.neg_apply, Pi.add_apply, Finset.sum_apply]
        congr 2
        refine Finset.sum_congr rfl fun i' _ => ?_
        split_ifs <;> rfl
      have hcY : ∀ᵐ ω ∂P, ∑ m, c m * regDep Y m 0 ω = u ω := by
        filter_upwards [hZ ((i : ℤ) + 1)] with ω hω
        have hsplit : ∑ i' : Fin p, T i' ω =
            T i ω + ∑ i' : Fin p, if i < i' then T i' ω else 0 := by
          have : ∀ i' : Fin p, T i' ω = (if i' = i then T i ω else 0) +
              if i < i' then T i' ω else 0 := by
            intro i'
            rcases lt_trichotomy i' i with h | h | h
            · rw [hTlt i' h ω]
              simp [h.ne, not_lt.2 h.le]
            · subst h
              simp
            · simp [h.ne', h]
          rw [Finset.sum_congr rfl fun i' _ => this i', Finset.sum_add_distrib,
            Finset.sum_ite_eq']
          simp
        have hω' : g none + ∑ i' : Fin p, T i' ω = 0 := hω
        rw [hu_apply, ← hTeq]
        linarith
      -- so `c'e_0` lies in the span, and `E(c'e_0)² = 0`
      set v : Ω → ℝ := u - ∑ j, c j • fun ω => inner ℝ (varRegressors p Y 0 ω) (B j) with hv
      have hvV : v ∈ V := Submodule.sub_mem _ huV
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hinner (B j)))
      set w : Ω → ℝ := fun ω => ∑ j, c j * regErr Y p B j 0 ω with hw
      have hwv : w =ᵐ[P] v := by
        filter_upwards [hcY] with ω hω
        simp only [hw, hv, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, regErr,
          olsErr, mul_sub, Finset.sum_sub_distrib]
        rw [hω]
      have hw2 : MemLp w 2 P := (hV v hvV).1.ae_eq hwv.symm
      have hww : ∫ ω, w ω * w ω ∂P = 0 := by
        have e1 : ∫ ω, w ω * w ω ∂P = ∫ ω, v ω * w ω ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hwv] with ω h
          exact congrArg (fun x => x * w ω) h
        have e2 : (fun ω => v ω * w ω) = fun ω => ∑ j, c j * (v ω * regErr Y p B j 0 ω) := by
          funext ω
          simp only [hw, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        have hint : ∀ j, Integrable (fun ω => c j * (v ω * regErr Y p B j 0 ω)) P := fun j =>
          ((hV v hvV).1.integrable_mul (he j)).const_mul (c j)
        rw [e1, e2, integral_finsetSum _ fun j _ => hint j]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [integral_const_mul, (hV v hvV).2 j, mul_zero]
      have hw0 : w =ᵐ[P] 0 := by
        have h1 : (fun ω => w ω * w ω) =ᵐ[P] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (w ω))
            (hw2.integrable_mul hw2)).1 hww
        filter_upwards [h1] with ω hω
        exact mul_self_eq_zero.1 hω
      have hsum0 : (∑ j, c j • (he j).toLp (regErr Y p B j 0) : Lp ℝ 2 P) = 0 := by
        rw [Lp.eq_zero_iff_ae_eq_zero]
        filter_upwards [reg_lp_sum he c, hw0] with ω h1 h2
        rw [h1]
        exact h2
      have hc0 : c = 0 := by
        by_contra hne
        have hpos := hSg.dotProduct_mulVec_pos hne
        rw [hS, Matrix.star_dotProduct_gram_mulVec, hsum0, inner_zero_left] at hpos
        exact lt_irrefl _ hpos
      intro m
      exact congrFun hc0 m
    have hnone : g none = 0 := by
      have h : ∀ᵐ ω ∂P, g none = 0 := by
        filter_upwards [hz] with ω hω
        rw [Fintype.sum_option, reg_X_none, mul_one] at hω
        have h0 : ∑ a : Fin p × M, g (some a) * varRegressors p Y 0 ω (some a) = 0 :=
          Finset.sum_eq_zero fun a _ => by rw [hsome a.1 a.1 rfl a.2, zero_mul]
        linarith
      obtain ⟨_, hω⟩ := h.exists
      exact hω
    intro a
    rcases a with _ | ⟨i, m⟩
    · exact hnone
    · exact hsome i i rfl m
  have hpd : (sigmaXX P (varRegressors p Y)).PosDef := by
    rw [hQ]
    exact Matrix.posDef_gram_of_linearIndependent hli
  refine ⟨hpd, fun j => ?_⟩
  exact (eq_2_9_6 (y := regDep Y j 0) (setup_coord_memLp hL j) hX2 hpd.det_pos.ne' (B j)).1
    (horth j)

/-- Hansen, (15.7), p. 518: for strictly stationary `Y_t` with `E‖Y_t‖² < ∞` and `Q`
nonsingular, the projection errors are orthogonal to the regressors at every date,
`E[X_te_{jt}] = 0`. -/
theorem eq_15_7 [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (hL : MemLp (Y 0) 2 P)
    (p : ℕ) (hQ : (sigmaXX P (varRegressors p Y)).det ≠ 0) (j : M) (t : ℕ)
    (a : Option (Fin p × M)) :
    ∫ ω, varRegressors p Y t ω a * regErr Y p (regCoef P Y p) j t ω ∂P = 0 := by
  have hm : ∀ t, Measurable fun ω => (regDep Y j t ω, varRegressors p Y t ω) := fun t =>
    ((covstat_measurable_coord j).comp (hY t)).prodMk (reg_measurable_X hY p t)
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ (Option (Fin p × M)) =>
      w.2 a * (w.1 - inner ℝ w.2 (regCoef P Y p j)) :=
    ((covstat_measurable_coord a).comp measurable_snd).mul
      (measurable_fst.sub ((continuous_snd.inner continuous_const).measurable))
  have h1 := ((stat_identDistrib hm (reg_data_stat hY hst p j) t).comp hf).integral_eq
  simp only [Function.comp_def] at h1
  simp only [regErr, olsErr]
  rw [h1]
  exact (eq_2_9_6 (y := regDep Y j 0) (setup_coord_memLp hL j) (reg_X_memLp hY hst hL p 0) hQ
    (regCoef P Y p j)).2 rfl a

/-! ### Theorem 15.9 -/

omit mΩ in
/-- Hansen, p. 518 ("from Chapter 11 the systems estimator … is least squares"): the systems
least squares estimator (multiple-equation GMM with common regressors and the identity weight)
is equation-by-equation least squares, `â_j = (Σ_tX_tX_t')⁻¹Σ_tX_tY_{jt}`, whenever `Σ_tX_tX_t'`
is nonsingular (Hayashi's (6.4.9), `eq_6_4_9`). -/
theorem reg_systems_ols (Y : ℤ → Ω → EuclideanSpace ℝ M) (p n : ℕ) (ω : Ω)
    (hxx : (sxx (varRegressors p Y) n ω).det ≠ 0) (m : M) (a : Option (Fin p × M)) :
    meEst (kk := fun _ => Option (Fin p × M)) (ll := fun _ => Option (Fin p × M)) (regDep Y)
        (fun _ => varRegressors p Y) (fun _ => varRegressors p Y) (fun _ _ => 1) n ω ⟨m, a⟩ =
      olsB (regDep Y m) (varRegressors p Y) n ω a :=
  eq_6_4_9 Y (fun _ _ => 1) n ω hxx (by simp) m a

/-- Hansen, **Theorem 15.9** (p. 519): if `Y_t` is strictly stationary and ergodic with
`E‖Y_t‖² < ∞` and the projection errors have `Σ > 0` (as in Theorem 15.8), then least squares is
consistent equation by equation, `â_j →p a_j` (HAN14 `theorem_14_35`), and `Σ̂ →p Σ`
entrywise (Hayashi's `prop_4_1`). -/
theorem theorem_15_9 [IsProbabilityMeasure P] {Y : ℤ → Ω → EuclideanSpace ℝ M}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y)
    (hL : MemLp (Y 0) 2 P) (p : ℕ) {B : M → EuclideanSpace ℝ (Option (Fin p × M))}
    (horth : ∀ j a, ∫ ω, varRegressors p Y 0 ω a * regErr Y p B j 0 ω ∂P = 0)
    (hSg : (regSigma P Y p B).PosDef) :
    (∀ j, TendstoInMeasure P (olsB (regDep Y j) (varRegressors p Y)) atTop (fun _ => B j)) ∧
      PlimMat P (regSigmaHat Y p) (regSigma P Y p B) := by
  obtain ⟨hQ, hB⟩ := theorem_15_8 hY hst hL p horth hSg
  have hX2 := reg_X_memLp hY hst hL p 0
  have hy : ∀ j t, Measurable (regDep Y j t) := fun j t =>
    (covstat_measurable_coord j).comp (hY t)
  have hcons : ∀ j, TendstoInMeasure P (olsB (regDep Y j) (varRegressors p Y)) atTop
      (fun _ => B j) := by
    intro j
    obtain ⟨hs, he⟩ := reg_data_stat_erg hY hst herg p j
    rw [hB j]
    exact (Hansen.TimeSeries.theorem_14_35 (hy j) (reg_measurable_X hY p) hs he
      (setup_coord_memLp hL j) hX2 hQ).2
  refine ⟨hcons, fun j k => ?_⟩
  obtain ⟨hs, he⟩ := reg_meW_stat_erg hY hst herg p
  exact prop_4_1 hy (fun _ t => reg_measurable_X hY p t) (fun _ t => reg_measurable_X hY p t)
    hs he (fun _ => hX2) (fun m => setup_err_memLp (y := regDep Y m) (setup_coord_memLp hL m)
      hX2 (B m)) hcons j k

end Hansen.MultivariateTimeSeries
