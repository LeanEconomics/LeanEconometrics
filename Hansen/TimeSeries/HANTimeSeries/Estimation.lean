/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.Setup
import HAYLargeSampleTheory.OLSAsymptotics
import EMFErgodicStationary.Projection

/-!
# Identification and least squares for autoregressions and time-series regressions
(Hansen §§14.29–14.31, 14.40, pp. 477–482, 489–490)

Bruce E. Hansen, *Econometrics* (2022). Hayashi's ergodic stationary OLS theory
(`Hayashi.LargeSampleTheory`) is the general setting (proposal decision 1); Hansen's statements
are corollaries.

* **Theorem 14.35** (p. 490): for jointly strictly stationary ergodic `(Y_t, X_t)` with finite
  second moments and `Q = E[X_tX_t'] > 0`, the projection coefficient (14.55) is the unique
  solution of `E[X_t(Y_t − X_t'β)] = 0` and least squares is consistent (`theorem_14_35`);
  under the MDS condition with fourth moments, `√n(β̂ − β) →d N(0, Q⁻¹ΩQ⁻¹)`,
  `Ω = E[X_tX_t'e_t²]` ((14.56), `theorem_14_35_mds`).
* **Theorem 14.28** (p. 479): for a strictly stationary non-deterministic `Y_t` with
  `E Y_t² < ∞`, the AR(p) design `Q = E[X_tX_t']`, `X_t = (1, Y_{t−1}, …, Y_{t−p})`, is positive
  definite for every `p` (`theorem_14_28`). Hansen's proof (p. 507): if `Q` were singular, the
  first lag with a nonzero coefficient would lie in the closed span of its own past, so its
  projection error (14.18) would vanish.
* **Theorem 14.29** (p. 480): `α̂ →p α` and `σ̂² →p σ²` for every `p` (`theorem_14_29`).

**Departure.** "Not purely deterministic" (`σ² > 0`, (14.19)) is assumed at every date
(`projErr (centLift P Y _) t ≠ 0` for all `t`); the constancy of `σ²` in `t` is F5's correction
21 (not formalised there).
-/

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
  Econometrics.Asymptotics Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {k : Type*} [Fintype k] [DecidableEq k]

/-! ### Theorem 14.35 -/

/-- Under Theorem 14.35's first set of conditions Hayashi's Assumptions 2.1–2.4 hold with `β` the
projection coefficient (14.55). -/
theorem ts_olsAssumptions {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω)))
    (hy2 : MemLp (y 0) 2 P) (hx2 : MemLp (x 0) 2 P) (hQ : (sigmaXX P x).PosDef) :
    OLSAssumptions P y x (projCoef P y x) := by
  have hm : ∀ t, Measurable fun ω => (y t ω, x t ω) := fun t => (hy t).prodMk (hx t)
  refine ⟨hy, hx, hst, herg, hx2, setup_g_integrable hy2 hx2 _, fun t a => ?_,
    hQ.det_pos.ne'⟩
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k =>
      w.2 a * (w.1 - inner ℝ w.2 (projCoef P y x)) :=
    ((covstat_measurable_coord a).comp measurable_snd).mul
      (measurable_fst.sub ((continuous_snd.inner continuous_const).measurable))
  have h1 := ((stat_identDistrib hm hst t).comp hf).integral_eq
  simp only [Function.comp_def] at h1
  simp only [olsErr]
  rw [h1]
  exact (eq_2_9_6 hy2 hx2 hQ.det_pos.ne' (projCoef P y x)).2 rfl a

/-- Hansen, **Theorem 14.35** (p. 490), first part: if `(Y_t, X_t)` is strictly stationary and
ergodic with finite second moments and `Q = E[X_tX_t'] > 0`, then `β` in (14.55) is the unique
solution of `E[X_t(Y_t − X_t'β)] = 0` and `β̂ →p β`. -/
theorem theorem_14_35 {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω)))
    (hy2 : MemLp (y 0) 2 P) (hx2 : MemLp (x 0) 2 P) (hQ : (sigmaXX P x).PosDef) :
    (∀ βs : EuclideanSpace ℝ k,
      (∀ a, ∫ ω, x 0 ω a * (y 0 ω - inner ℝ (x 0 ω) βs) ∂P = 0) ↔ βs = projCoef P y x) ∧
      TendstoInMeasure P (olsB y x) atTop (fun _ => projCoef P y x) :=
  ⟨fun βs => eq_2_9_6 hy2 hx2 hQ.det_pos.ne' βs,
    prop_2_1_a (ts_olsAssumptions hy hx hst herg hy2 hx2 hQ)⟩

omit [DecidableEq k] [IsProbabilityMeasure P] in
/-- Fourth moments of `Y` and `X` give `X_te_t ∈ L²` (Hansen, p. 481, Cauchy–Schwarz). -/
theorem ts_g_memLp_two {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy4 : MemLp (y 0) 4 P) (hx4 : MemLp (x 0) 4 P) (β : EuclideanSpace ℝ k) :
    MemLp (olsG y x β 0) 2 P := by
  have hb : MemLp (fun ω => inner ℝ (x 0 ω) β) 4 P := by
    have h1 := memLp_finsetSum' (μ := P) (p := 4) Finset.univ
      (f := fun a ω => β a * x 0 ω a) fun a _ => (setup_coord_memLp hx4 a).const_mul _
    convert h1 using 1
    funext ω
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_apply]
  have := setup_holder_four
  exact (hy4.sub hb).smul hx4

/-- Hansen, **Theorem 14.35** (p. 490), (14.56): if in addition `E[e_t | ℱ_{t−1}] = 0` for an
information set to which `(e_{t−1}, X_t)` is adapted (here: `X_t` is `ℱ t`-measurable and `e_t` is
`ℱ (t+1)`-measurable, F5's indexing), `E|Y_t|⁴ < ∞` and `E‖X_t‖⁴ < ∞`, then
`√n(β̂ − β) →d N(0, Q⁻¹ΩQ⁻¹)`, `Ω = E[X_tX_t'e_t²]`. -/
theorem theorem_14_35_mds {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω)))
    (hy4 : MemLp (y 0) 4 P) (hx4 : MemLp (x 0) 4 P) (hQ : (sigmaXX P x).PosDef)
    (ℱ : Filtration ℕ mΩ) (hxF : ∀ t a, StronglyMeasurable[ℱ t] fun ω => x t ω a)
    (heF : ∀ t, StronglyMeasurable[ℱ (t + 1)] (olsErr y x (projCoef P y x) t))
    (hmds : ∀ t, P[olsErr y x (projCoef P y x) t | ℱ t] =ᵐ[P] 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - projCoef P y x)) atTop
      id (fun _ => P) (multivariateGaussian 0 (avar P y x (projCoef P y x))) := by
  have hy2 : MemLp (y 0) 2 P := hy4.mono_exponent (by norm_num)
  have hx2 : MemLp (x 0) 2 P := hx4.mono_exponent (by norm_num)
  have hA := ts_olsAssumptions hy hx hst herg hy2 hx2 hQ
  have hm : ∀ t, Measurable fun ω => (y t ω, x t ω) := fun t => (hy t).prodMk (hx t)
  set β := projCoef P y x
  -- every `g_t` and `e_t` is integrable, by stationarity
  have hgint : ∀ t, Integrable (olsG y x β t) P := fun t => by
    have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => (w.1 - inner ℝ w.2 β) • w.2 :=
      (measurable_fst.sub ((continuous_snd.inner continuous_const).measurable)).smul
        measurable_snd
    have h1 := (stat_identDistrib hm hst t).comp hf
    exact h1.integrable_iff.2 (setup_g_integrable hy2 hx2 β)
  have heint : ∀ t, Integrable (olsErr y x β t) P := fun t => by
    have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.1 - inner ℝ w.2 β :=
      measurable_fst.sub ((continuous_snd.inner continuous_const).measurable)
    have h1 := (stat_identDistrib hm hst t).comp hf
    exact h1.integrable_iff.2 ((setup_err_memLp hy2 hx2 β).integrable one_le_two)
  have he : IsMDS P ℱ (olsErr y x β) := ⟨heF, heint, hmds⟩
  have hmdsv : IsMDSVec P ℱ (olsG y x β) := fun a => by
    have h := mds_mul_predictable he (fun t => hxF t a) fun t => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp (hgint t)
      refine this.congr (ae_of_all _ fun ω => ?_)
      simp [olsG, mul_comm]
    have e : (fun k ω => olsG y x β k ω a) = fun k ω => x k ω a * olsErr y x β k ω := by
      funext k ω
      simp [olsG, mul_comm]
    change IsMDS P ℱ (fun k ω => olsG y x β k ω a)
    rw [e]
    exact h
  exact ols_asymp_normal hA ⟨ℱ, hmdsv⟩ (ts_g_memLp_two hy4 hx4 β)

/-! ### Theorem 14.28: the AR(p) design matrix is positive definite -/

/-- Hansen, (14.45), p. 479: the AR(p) regressors `X_t = (1, Y_{t−1}, …, Y_{t−p})`. -/
noncomputable def arRegX (p : ℕ) (Y : ℤ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 (Fin.cons 1 fun j : Fin p => Y ((t : ℤ) - 1 - (j : ℕ)) ω)

/-- The dependent variable `Y_t` of the AR(p) regression, `t ≥ 0`. -/
def arRegY (Y : ℤ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ := Y t ω

omit [IsProbabilityMeasure P] mΩ in
/-- Coordinates of the AR(p) regressors. -/
theorem ts_arRegX_zero (p : ℕ) (Y : ℤ → Ω → ℝ) (t : ℕ) (ω : Ω) : arRegX p Y t ω 0 = 1 := rfl

omit [IsProbabilityMeasure P] mΩ in
/-- Coordinates of the AR(p) regressors. -/
theorem ts_arRegX_succ (p : ℕ) (Y : ℤ → Ω → ℝ) (t : ℕ) (ω : Ω) (j : Fin p) :
    arRegX p Y t ω j.succ = Y ((t : ℤ) - 1 - (j : ℕ)) ω := rfl

/-- Hansen, p. 507 (proof of Theorem 14.27): if every projection error (14.18) is nonzero,
the centred lags `Y_{−1}, …, Y_{−p}` are linearly independent in `L²`: otherwise the first lag
with a nonzero coefficient lies in the closed span of its own past. -/
theorem ts_linearIndependent_lags {Y : ℤ → Ω → ℝ} (h : IsCovStationary P Y)
    (hnd : ∀ t, projErr (centLift P Y h.1) t ≠ 0) (p : ℕ) :
    LinearIndependent ℝ (fun j : Fin p => centLift P Y h.1 (-1 - (j : ℕ))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  set S := Finset.univ.filter fun j : Fin p => g j ≠ 0 with hSdef
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, by simp [hSdef, hj]⟩
  set j0 := S.min' hS with hj0def
  have hj0 : g j0 ≠ 0 := (Finset.mem_filter.1 (S.min'_mem hS)).2
  have hmin : ∀ j, g j ≠ 0 → j0 ≤ j := fun j hj => S.min'_le j (by simp [hSdef, hj])
  set V := centLift P Y h.1 with hV
  set t0 : ℤ := -1 - (j0 : ℕ) with ht0
  have hmem : g j0 • V t0 ∈ pastSpan V t0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at hg
    rw [eq_neg_of_add_eq_zero_left hg]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    by_cases hgj : g j = 0
    · simp [hgj]
    · have hlt : j0 < j := lt_of_le_of_ne (hmin j hgj) (Finset.ne_of_mem_erase hj).symm
      refine Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨-1 - (j : ℕ), ?_, rfl⟩))
      have : (j0 : ℕ) < j := hlt
      simp only [Set.mem_Iio, ht0]
      omega
  have hmem' : V t0 ∈ pastSpan V t0 := by
    have := Submodule.smul_mem _ (g j0)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hj0, one_smul] at this
  apply hnd t0
  have := proj_complete V t0
  unfold projErr
  rw [Submodule.starProjection_eq_self_iff.2 hmem', sub_self]

/-- The `L²` representatives of the AR(p) regressors: `1` and `Y_{−j−1} = Ỹ_{−j−1} + μ`. -/
noncomputable def tsRegL2 {Y : ℤ → Ω → ℝ} (h : IsCovStationary P Y) (p : ℕ) :
    Fin (p + 1) → Lp ℝ 2 P :=
  Fin.cons (l2One P) fun j : Fin p => centLift P Y h.1 (-1 - (j : ℕ)) + (∫ ω, Y 0 ω ∂P) • l2One P

/-- The representatives agree with the regressors at date `0`. -/
theorem ts_regL2_ae {Y : ℤ → Ω → ℝ} (h : IsCovStationary P Y) (p : ℕ) (a : Fin (p + 1)) :
    (tsRegL2 h p a : Ω → ℝ) =ᵐ[P] fun ω => arRegX p Y 0 ω a := by
  have h1 : (l2One P : Ω → ℝ) =ᵐ[P] fun _ => (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [tsRegL2, Fin.cons_zero, ts_arRegX_zero]
    exact h1
  · simp only [tsRegL2, Fin.cons_succ, ts_arRegX_succ]
    filter_upwards [Lp.coeFn_add (centLift P Y h.1 (-1 - (j : ℕ)))
      ((∫ ω, Y 0 ω ∂P) • l2One P), Lp.coeFn_smul (∫ ω, Y 0 ω ∂P) (l2One P),
      linproc_centLift_ae h.1 (-1 - (j : ℕ)), h1] with ω e1 e2 e3 e4
    rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, smul_eq_mul, mul_one, sub_add_cancel]
    congr 1

/-- `Q = E[X_tX_t']` is the Gram matrix of the representatives. -/
theorem ts_sigmaXX_gram {Y : ℤ → Ω → ℝ} (h : IsCovStationary P Y) (p : ℕ) :
    sigmaXX P (arRegX p Y) = Matrix.gram ℝ (tsRegL2 h p) := by
  ext a b
  simp only [sigmaXX, Matrix.of_apply, Matrix.gram_apply, linproc_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ts_regL2_ae h p a, ts_regL2_ae h p b] with ω h1 h2
  rw [h1, h2]

/-- With linearly independent centred lags, `1, Y_{−1}, …, Y_{−p}` are linearly independent
(the constant is orthogonal to the centred lags). -/
theorem ts_regL2_linearIndependent {Y : ℤ → Ω → ℝ} (h : IsCovStationary P Y) (p : ℕ)
    (hli : LinearIndependent ℝ (fun j : Fin p => centLift P Y h.1 (-1 - (j : ℕ)))) :
    LinearIndependent ℝ (tsRegL2 h p) := by
  set μ := ∫ ω, Y 0 ω ∂P
  have hC1 : ∀ j : Fin p, inner ℝ (centLift P Y h.1 (-1 - (j : ℕ))) (l2One P) = 0 :=
    fun j => linproc_centLift_inner_one h _
  have h11 : inner ℝ (l2One P) (l2One P) = 1 := by
    rw [linproc_inner_eq_integral]
    rw [integral_congr_ae (g := fun _ => (1 : ℝ))]
    · simp
    · filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp (μ := P)] with ω hω
      rw [show (l2One P : Ω → ℝ) ω = 1 from hω, mul_one]
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  simp only [tsRegL2, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_add, smul_smul,
    Finset.sum_add_distrib] at hg
  have hsum : (∑ j : Fin p, (g j.succ * μ) • l2One P) =
      (∑ j : Fin p, g j.succ * μ) • l2One P := by rw [Finset.sum_smul]
  rw [hsum] at hg
  have hin := congrArg (fun v => inner ℝ v (l2One P)) hg
  simp only [inner_add_left, real_inner_smul_left, sum_inner, hC1, h11, mul_zero,
    Finset.sum_const_zero, inner_zero_left, mul_one, zero_add] at hin
  have hC0 : ∑ j : Fin p, g j.succ • centLift P Y h.1 (-1 - (j : ℕ)) = 0 := by
    have e : g 0 • l2One P + (∑ j : Fin p, g j.succ • centLift P Y h.1 (-1 - (j : ℕ)) +
        (∑ j : Fin p, g j.succ * μ) • l2One P) =
        ∑ j : Fin p, g j.succ • centLift P Y h.1 (-1 - (j : ℕ)) +
          (g 0 + ∑ j : Fin p, g j.succ * μ) • l2One P := by
      rw [add_smul]
      abel
    rw [e, hin, zero_smul, add_zero] at hg
    exact hg
  have hs : ∀ j : Fin p, g j.succ = 0 := hli (fun j => g j.succ) hC0
  intro a
  refine Fin.cases ?_ (fun j => hs j) a
  simp only [hs, zero_mul, Finset.sum_const_zero, add_zero] at hin
  exact hin

/-- Hansen, **Theorem 14.28** (p. 479): if `Y_t` is strictly stationary, not purely
deterministic (every projection error (14.18) nonzero) and `E Y_t² < ∞`, then for every `p`
`Q = E[X_tX_t'] > 0`, so the AR(p) projection coefficient (14.46) is identified. -/
theorem theorem_14_28 {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (hL : MemLp (Y 0) 2 P)
    (hnd : ∀ t, projErr (centLift P Y (covstat_of_stationary hY hst hL).1) t ≠ 0) (p : ℕ) :
    (sigmaXX P (arRegX p Y)).PosDef := by
  set h := covstat_of_stationary hY hst hL
  rw [ts_sigmaXX_gram h p]
  exact Matrix.posDef_gram_of_linearIndependent
    (ts_regL2_linearIndependent h p (ts_linearIndependent_lags h hnd p))

/-- The AR(p) regression data `(Y_t, X_t)` are jointly strictly stationary and ergodic when
`Y_t` is (Hansen, p. 480, via Theorems 14.2 and 14.5). -/
theorem ts_ar_stat_erg {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y) (p : ℕ) :
    IsStrictlyStationary P (fun t ω => (arRegY Y t ω, arRegX p Y t ω)) ∧
      IsErgodicProc P (fun t ω => (arRegY Y t ω, arRegX p Y t ω)) := by
  set F : (ℕ → ℝ) → ℝ × EuclideanSpace ℝ (Fin (p + 1)) := fun z =>
    (z 0, WithLp.toLp 2 (Fin.cons 1 fun j : Fin p => z ((j : ℕ) + 1)))
  have hF : Measurable F := by
    refine (measurable_pi_apply 0).prodMk ((WithLp.measurable_toLp 2 _).comp ?_)
    refine Measurable.of_eval fun a => ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Fin.cons_zero]
      exact measurable_const
    · simp only [Fin.cons_succ]
      exact measurable_pi_apply _
  obtain ⟨h1, h2⟩ := theorem_14_5 hY hst herg hF
  have hmeas : ∀ t, Measurable fun ω => F (pastPath (procPath Y ω) t) := fun t =>
    hF.comp (measurable_pi_iff.2 fun j => hY _)
  have e : (fun (t : ℕ) ω => (arRegY Y t ω, arRegX p Y t ω)) =
      fun (t : ℕ) ω => F (pastPath (procPath Y ω) t) := by
    funext t ω
    simp only [F, arRegY, arRegX, pastPath, procPath]
    congr 2
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    simp only [Fin.cons_succ]
    congr 1
    push_cast
    ring
  rw [e]
  exact ⟨stat_restrict hmeas h1, erg_restrict h2⟩

/-- The AR(p) regressors are square integrable when `Y_t` is. -/
theorem ts_arRegX_memLp {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (hL : MemLp (Y 0) 2 P) (p : ℕ) :
    MemLp (arRegX p Y 0) 2 P := by
  have hc := covstat_of_stationary hY hst hL
  refine MemLp.of_eval_piLp fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [ts_arRegX_zero]
    exact memLp_const 1
  · simp only [ts_arRegX_succ]
    exact hc.1 _

/-- Hansen, **Theorem 14.29** (p. 480): if `Y_t` is strictly stationary, ergodic, not purely
deterministic and `E Y_t² < ∞`, then for every `p` the least squares AR(p) coefficients converge
in probability to the projection coefficients (14.46), and
`σ̂² = n⁻¹ Σ ê_t² →p σ² = E e_t²`. -/
theorem theorem_14_29 {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y) (hL : MemLp (Y 0) 2 P)
    (hnd : ∀ t, projErr (centLift P Y (covstat_of_stationary hY hst hL).1) t ≠ 0) (p : ℕ) :
    TendstoInMeasure P (olsB (arRegY Y) (arRegX p Y)) atTop
        (fun _ => projCoef P (arRegY Y) (arRegX p Y)) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          (arRegY Y t ω - inner ℝ (arRegX p Y t ω) (olsB (arRegY Y) (arRegX p Y) n ω)) ^ 2)
        atTop (fun _ => ∫ ω, olsErr (arRegY Y) (arRegX p Y)
          (projCoef P (arRegY Y) (arRegX p Y)) 0 ω ^ 2 ∂P) := by
  obtain ⟨hs, he⟩ := ts_ar_stat_erg hY hst herg p
  have hy : ∀ t, Measurable (arRegY Y t) := fun t => hY _
  have hx : ∀ t, Measurable (arRegX p Y t) := fun t => by
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun a => ?_)
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Fin.cons_zero]
      exact measurable_const
    · simp only [Fin.cons_succ]
      exact hY _
  have hy2 : MemLp (arRegY Y 0) 2 P := hL
  have hx2 := ts_arRegX_memLp hY hst hL p
  have hQ := theorem_14_28 hY hst hL hnd p
  have hA := ts_olsAssumptions hy hx hs he hy2 hx2 hQ
  have hcons := prop_2_1_a hA
  exact ⟨hcons, ols_review_2_3_5 hy hx hs he hx2 hA.g_int
    ((setup_err_memLp hy2 hx2 _).integrable_sq) hcons⟩

end Hansen.TimeSeries
