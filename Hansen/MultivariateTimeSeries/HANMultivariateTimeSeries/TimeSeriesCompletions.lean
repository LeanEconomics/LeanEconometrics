/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultivariateTimeSeries.MixingCLT

/-!
# Chapter 14 completions: AR(p) asymptotics and the mixing regression CLT (Hansen §§14.31–14.33,
14.40, pp. 480–482, 490)

Bruce E. Hansen, *Econometrics* (2022), Theorems 14.30–14.32 and 14.35 (mixing part). Theorems
14.32 and 14.35 need the vector strong-mixing CLT `mclt_vector`, which is proved in this project
(Chapter 15), so they live here rather than in HAN14 (`Hansen.TimeSeries`), which this project
imports; Theorems 14.30–14.31 are added alongside.

* OLS asymptotic normality from any CLT for the scores (`tsc_ols_normal_of_clt`): under Hayashi's
  Assumptions 2.1–2.4, if `n^{−1/2}Σ X_te_t →d N(0, S)` with `S ≥ 0`, then
  `√n(β̂ − β) →d N(0, Q⁻¹SQ⁻¹)` (the proof of Hayashi's Proposition 2.1 (b) with the MDS CLT
  replaced by the hypothesis).
* Hansen, **Theorem 14.35**, mixing part (`theorem_14_35_mixing`): for a jointly strictly
  stationary `(Y_t, X_t)` (`t ∈ ℤ`) with `E|Y_t|^r < ∞`, `E‖X_t‖^r < ∞` (`r > 4`), `Q > 0` and
  summable mixing coefficients, the projection coefficient `β` (orthogonality `E[X_te_t] = 0`) is
  `projCoef`, `(Y_t, X_t)` is ergodic, `Ω = Σ_{ℓ ∈ ℤ} E[X_{t−ℓ}X_t'e_te_{t−ℓ}]` (`mcltLRV` of the
  score `X_te_t`, `tscScore`) converges absolutely and is positive semidefinite, and
  `√n(β̂ − β) →d N(0, Q⁻¹ΩQ⁻¹)`. The score is a function of `(Y_t, X_t)` alone, so its mixing
  coefficients are at most those of the data (Theorem 14.12 with `q = 0`); it lies in `L^{r/2}` by
  Hölder and has mean zero by orthogonality, so `mclt_vector` applies with moment order `r/2`.
* Hansen, **Theorem 14.32** (`theorem_14_32`): the AR(p) regression of a strictly stationary
  mixing `Y_t` on `X_t = (1, Y_{t−1}, …, Y_{t−p})` (`tscArX`, which is HAN14's `arRegX` on
  `t ≥ 0`: `tsc_arX_nat`). `(Y_t, X_t)` is a window function of `Y` with `q = p`
  (`tsc_ar_window`), so its mixing coefficients are bounded by those of `Y` (Theorem 14.12), and
  `Q > 0` is HAN14's Theorem 14.28 (`tsc_ar_hyps` collects the hypotheses of Theorem 14.35).
* Non-vacuity: the i.i.d. `N(0, 1)` process satisfies every hypothesis of Theorem 14.32 with
  `r = 5` (`theorem_14_32_instance`, `theorem_14_32_instance_applies`), and its AR(1) data every
  hypothesis of the mixing part of Theorem 14.35 (`theorem_14_35_mixing_instance`).
* Hansen, **Theorem 14.30** (`theorem_14_30`): the AR(p) model (14.38) with stable roots,
  strictly stationary ergodic white-noise errors that are an MDS for `ℱ_t` (`E[e_t | ℱ_{t−1}] = 0`,
  `e_t` known at `t`), `E e_t⁴ < ∞` and `E e_t² > 0`: `Q > 0`, the projection coefficient is the
  true `α` and `√n(α̂ − α) →d N(0, Q⁻¹ΣQ⁻¹)`. The two steps Hansen leaves to the reader are proved:
  `E Y_t⁴ < ∞` from `E e_t⁴ < ∞` by Minkowski's inequality (`tsc_asFilt_memLp`, with Fatou for
  the infinite sum), and `Y_t` is not purely deterministic, its projection error on the past being
  `e_t ≠ 0` (`tsc_ar_projErr`; Theorem 14.27 for MDS errors), so `Q > 0` by Theorem 14.28. The
  general form for any stationary ergodic adapted `Y_t` solving the AR equation is `tsc_ar_mds`.
* Hansen, **Theorem 14.31** (`theorem_14_31`, general form `tsc_ar_mds_homoskedastic`): if in
  addition `E[e_t² | ℱ_{t−1}] = σ²`, then `σ² = E e_t²` and the limit is `N(0, σ²Q⁻¹)` (Hayashi's
  (2.6.5), after conditioning down from `ℱ_{t−1}` to `X_t`). Non-vacuity: i.i.d. `N(0, 1)` errors
  with their natural information sets (`tscInfoFiltration`) and `Y_t = Y_{t−1}/2 + e_t`
  (`theorem_14_31_instance`, `theorem_14_31_instance_applies`).

**Departures.** (1) The mixing condition is `Σ_ℓ α(ℓ)^{1/2−2/r} < ∞` instead of Hansen's
`Σ_ℓ α(ℓ)^{1−4/r} < ∞` (stronger, since `α ≤ 1`): it is the condition of HAN14's scalar CLT
(`Σ α^{1/2−1/s}`, HAN14 corrections 6) with `s = r/2`, the moment order of `X_te_t`; as for
Theorem 15.11. (2) Hansen's "strictly stationary, ergodic" is weakened to "strictly stationary":
ergodicity follows from mixing (`mix_ergodic`) and is a conclusion. (3) Theorem 14.32 as printed
does not assume that `Y_t` is not purely deterministic; without it `Q` can be singular and
`α`, `Q⁻¹` are not defined (a constant `Y_t` satisfies every printed hypothesis). As in
Theorem 14.29, every projection error (14.18) is assumed nonzero, which gives `Q > 0` by
Theorem 14.28. (4) `Ω` is indexed as `Σ_{j ∈ ℤ} Γ(j)`, `Γ(j)_{ab} = cov(g_{j,a}, g_{0,b})`; as the
score has mean zero this is Hansen's `Σ_ℓ E[X_{t−ℓ}X_t'e_te_{t−ℓ}]` with `ℓ = −j`. (5) In
Theorems 14.30–14.31 Hansen's information set `ℱ_{t−1}` is a filtration on `ℤ` to which `e_t` is
adapted (so `Y_t` and `X_{t+1}` are known at `t`); the MDS property is used at every date `t ∈ ℤ`.
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Matrix Econometrics.ErgodicStationary
  Econometrics.Asymptotics Hansen.TimeSeries Hayashi.LargeSampleTheory
  Hansen.AsymptoticLeastSquares
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {k : Type*} [Fintype k] [DecidableEq k]

/-! ### OLS normality from a CLT for the scores -/

/-- Hayashi, **Proposition 2.1 (b)** (p. 113) with the MDS CLT replaced by any CLT for the scores:
under Assumptions 2.1–2.4, if `n^{−1/2}Σ_{t<n} gₜ →d N(0, S)` with `S` positive semidefinite, then
`√n(b − β) →d N(0, Σ_xx⁻¹SΣ_xx⁻¹)` (Hansen uses this step in Theorems 14.32 and 14.35). -/
theorem tsc_ols_normal_of_clt {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {β : EuclideanSpace ℝ k} (h : OLSAssumptions P y x β) {S : Matrix k k ℝ}
    (hS : S.PosSemidef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n,
      olsG y x β t ω) atTop id (fun _ => P) (multivariateGaussian 0 S)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 ((sigmaXX P x)⁻¹ * S * (sigmaXX P x)⁻¹)) := by
  have hgm := setup_measurable_g h.meas_y h.meas_x β
  have hA := cmt_plimMat_inv (setup_plim_sxx h) h.rank
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (sxx x n ω)⁻¹
      ((√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, olsG y x β t ω)) P := fun n => by
    have h1 : Measurable (fun ω => (sxx x n ω)⁻¹) :=
      setup_measurable_inv.comp (setup_measurable_sxx h.meas_x n)
    have h2 : Measurable (fun ω => (√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, olsG y x β t ω) :=
      (Finset.measurable_sum (Finset.range n) fun t _ => hgm t).const_smul ((√(n : ℝ))⁻¹)
    exact (setup_measurable_mulVecE.comp (h1.prodMk h2)).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS hclt hA hmeas
  rw [Matrix.transpose_nonsing_inv, ols_sigmaXX_transpose] at h1
  have hY : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) • (olsB y x n ω - β)) P := fun n =>
    (((setup_measurable_olsB h.meas_y h.meas_x n).sub measurable_const).const_smul
      (√(n : ℝ))).aemeasurable
  have h2 := setup_plim_inv_mul_sub (setup_plim_sxx h) h.rank (fun n => √(n : ℝ)) β
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hY
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, setup_b_sub_beta, smul_add, ← ols_mulVecE_smul, ols_sqrt_smul_gbar]
  abel

/-! ### Theorem 14.35: the mixing alternative -/

/-- Hansen, (14.54)–(14.56), p. 490: the regression score `X_te_t`, `e_t = Y_t − X_t'β`, at every
date `t ∈ ℤ`. -/
noncomputable def tscScore (y : ℤ → Ω → ℝ) (x : ℤ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (t : ℤ) (ω : Ω) : EuclideanSpace ℝ k :=
  (y t ω - inner ℝ (x t ω) β) • x t ω

/-- Hansen, **Theorem 14.35** (p. 490), mixing part: let `(Y_t, X_t)` (`t ∈ ℤ`) be strictly
stationary with `E|Y_t|^r < ∞` and `E‖X_t‖^r < ∞` for some `r > 4`, `Q = E[X_tX_t'] > 0`, `β` the
projection coefficient (`E[X_t(Y_t − X_t'β)] = 0`) and `Σ_ℓ α(ℓ)^{1/2−2/r} < ∞` for the mixing
coefficients of `(Y_t, X_t)`. Then `β` is `projCoef`, `(Y_t, X_t)` is ergodic,
`Ω = Σ_{ℓ ∈ ℤ} E[X_{t−ℓ}X_t'e_te_{t−ℓ}]` converges absolutely and is positive semidefinite, and
`√n(β̂ − β) →d N(0, Q⁻¹ΩQ⁻¹)`. Hansen's mixing condition is `Σ_ℓ α(ℓ)^{1−4/r} < ∞` (see the
module docstring). -/
theorem theorem_14_35_mixing {y : ℤ → Ω → ℝ} {x : ℤ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω))) {r : ℝ} (hr : 4 < r)
    (hyr : MemLp (y 0) (ENNReal.ofReal r) P) (hxr : MemLp (x 0) (ENNReal.ofReal r) P)
    (hsum : Summable fun ℓ : ℕ => alphaMix P (fun t ω => (y t ω, x t ω)) ℓ ^ (1 / 2 - 2 / r))
    (hQ : (sigmaXX P (fun n : ℕ => x n)).PosDef) {β : EuclideanSpace ℝ k}
    (horth : ∀ a, ∫ ω, x 0 ω a * (y 0 ω - inner ℝ (x 0 ω) β) ∂P = 0) :
    β = projCoef P (fun n : ℕ => y n) (fun n : ℕ => x n) ∧
      IsErgodicProc P (fun t ω => (y t ω, x t ω)) ∧
      (∀ a b, Summable fun j : ℤ => |autocovMat P (tscScore y x β) j a b|) ∧
      (mcltLRV P (tscScore y x β)).PosSemidef ∧
      TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (olsB (fun n : ℕ => y n) (fun n : ℕ => x n) n ω - β)) atTop id
        (fun _ => P) (multivariateGaussian 0 ((sigmaXX P (fun n : ℕ => x n))⁻¹ *
          mcltLRV P (tscScore y x β) * (sigmaXX P (fun n : ℕ => x n))⁻¹)) := by
  have hr0 : 0 < r := by linarith
  have hw : ∀ t, Measurable fun ω => (y t ω, x t ω) := fun t => (hy t).prodMk (hx t)
  have he : 0 < 1 / 2 - 2 / r := by
    have : 2 / r < 1 / 2 := by
      rw [div_lt_div_iff₀ hr0 (by norm_num)]
      linarith
    linarith
  have herg : IsErgodicProc P (fun t ω => (y t ω, x t ω)) :=
    mix_ergodic hw hst (mix_strongMixing_of_summable he hsum)
  have hy2 : MemLp (y 0) 2 P := by
    have := hyr.mono_exponent (ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ r by linarith))
    simpa using this
  have hx2 : MemLp (x 0) 2 P := by
    have := hxr.mono_exponent (ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ r by linarith))
    simpa using this
  have hβ : β = projCoef P (fun n : ℕ => y n) (fun n : ℕ => x n) :=
    (eq_2_9_6 hy2 hx2 hQ.det_pos.ne' β).1 horth
  have hA : OLSAssumptions P (fun n : ℕ => y n) (fun n : ℕ => x n) β := by
    rw [hβ]
    exact ts_olsAssumptions (fun t => hy t) (fun t => hx t) (stat_restrict hw hst)
      (erg_restrict herg) hy2 hx2 hQ
  -- the score: measurable, stationary, a window function of the data, in `L^{r/2}`, mean zero
  set φ0 : ℝ × EuclideanSpace ℝ k → EuclideanSpace ℝ k := fun w => (w.1 - inner ℝ w.2 β) • w.2
    with hφ0def
  have hφ0 : Measurable φ0 :=
    (measurable_fst.sub ((continuous_snd.inner continuous_const).measurable)).smul measurable_snd
  have hGm : ∀ t, Measurable (tscScore y x β t) := fun t => hφ0.comp (hw t)
  have hGst : IsStrictlyStationary P (tscScore y x β) := stat_comp hw hst hφ0
  have hwin : tscScore y x β = mixWindow 0 (fun v : Fin 1 → ℝ × EuclideanSpace ℝ k => φ0 (v 0))
      (fun t ω => (y t ω, x t ω)) := by
    funext t ω
    simp [mixWindow, tscScore, φ0]
  have hGr : MemLp (tscScore y x β 0) (ENNReal.ofReal (r / 2)) P := by
    refine MemLp.of_eval_piLp fun a => ?_
    have hb : MemLp (fun ω => inner ℝ (x 0 ω) β) (ENNReal.ofReal r) P := by
      have h1 := memLp_finsetSum' (μ := P) (p := ENNReal.ofReal r) Finset.univ
        (f := fun c ω => β c * x 0 ω c) fun c _ => (setup_coord_memLp hxr c).const_mul _
      convert h1 using 1
      funext ω
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_apply]
    have he' : MemLp (fun ω => y 0 ω - inner ℝ (x 0 ω) β) (ENNReal.ofReal r) P := hyr.sub hb
    have := mclt_holder hr0
    refine (he'.mul (setup_coord_memLp hxr a)).ae_eq (ae_of_all _ fun ω => ?_)
    simp [tscScore, mul_comm]
  have hGint : Integrable (tscScore y x β 0) P :=
    hGr.integrable (by rw [ENNReal.one_le_ofReal]; linarith)
  have hGmean : ∫ ω, tscScore y x β 0 ω ∂P = 0 := by
    ext a
    rw [clt_integral_euclidean_apply hGint]
    have e : (fun ω => tscScore y x β 0 ω a) =
        fun ω => x 0 ω a * (y 0 ω - inner ℝ (x 0 ω) β) := by
      funext ω
      simp [tscScore, mul_comm]
    rw [e, horth a]
    simp
  have hφ : Measurable fun v : Fin 1 → ℝ × EuclideanSpace ℝ k => φ0 (v 0) :=
    hφ0.comp (measurable_pi_apply 0)
  have hGsum : Summable fun ℓ : ℕ => alphaMix P (tscScore y x β) ℓ ^ (1 / 2 - 1 / (r / 2)) := by
    rw [one_div_div, hwin]
    exact theorem_14_12_summable hφ he.le hsum
  have hv := mclt_vector hGm hGst hGmean (by linarith : (2 : ℝ) < r / 2) hGr hGsum
  refine ⟨hβ, herg, hv.1, hv.2.1, ?_⟩
  exact tsc_ols_normal_of_clt hA hv.2.1 hv.2.2

/-! ### Theorem 14.32: the AR(p) regression under mixing -/

/-- Hansen, (14.45), p. 479, at every date `t ∈ ℤ`: the AR(p) regressors
`X_t = (1, Y_{t−1}, …, Y_{t−p})`. -/
noncomputable def tscArX (p : ℕ) (Y : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 (Fin.cons 1 fun j : Fin p => Y (t - 1 - (j : ℕ)) ω)

omit [IsProbabilityMeasure P] mΩ in
/-- On `t ≥ 0` the regressors are HAN14's `arRegX`. -/
theorem tsc_arX_nat (p : ℕ) (Y : ℤ → Ω → ℝ) : (fun n : ℕ => tscArX p Y n) = arRegX p Y := rfl

/-- The map `(Y_t, …, Y_{t−p}) ↦ (Y_t, X_t)`. -/
noncomputable def tscArMap (p : ℕ) (v : Fin (p + 1) → ℝ) : ℝ × EuclideanSpace ℝ (Fin (p + 1)) :=
  (v 0, WithLp.toLp 2 (Fin.cons 1 fun j : Fin p => v j.succ))

/-- The map `(Y_t, …, Y_{t−p}) ↦ (Y_t, X_t)` is measurable. -/
theorem tsc_measurable_arMap (p : ℕ) : Measurable (tscArMap p) := by
  refine (measurable_pi_apply 0).prodMk ((WithLp.measurable_toLp 2 _).comp ?_)
  refine Measurable.of_eval fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Fin.cons_zero]
    exact measurable_const
  · simp only [Fin.cons_succ]
    exact measurable_pi_apply _

omit [IsProbabilityMeasure P] mΩ in
/-- `(Y_t, X_t)` is a window function of `Y` with `q = p` (Hansen, Theorem 14.12). -/
theorem tsc_ar_window (p : ℕ) (Y : ℤ → Ω → ℝ) :
    (fun t ω => (Y t ω, tscArX p Y t ω)) = mixWindow p (tscArMap p) Y := by
  funext t ω
  simp only [mixWindow, tscArMap, tscArX, Fin.val_zero, Nat.cast_zero, sub_zero]
  congr 2
  funext j
  refine Fin.cases rfl (fun i => ?_) j
  simp only [Fin.cons_succ, Fin.val_succ]
  congr 1
  push_cast
  ring

/-- The AR(p) data satisfy the hypotheses of the mixing part of Theorem 14.35 when `Y_t` is
strictly stationary, not purely deterministic, `E|Y_t|^r < ∞` and `Σ_ℓ α_Y(ℓ)^s < ∞`. -/
theorem tsc_ar_hyps {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (hL : MemLp (Y 0) 2 P)
    (hnd : ∀ t, projErr (centLift P Y (covstat_of_stationary hY hst hL).1) t ≠ 0) (p : ℕ)
    {r : ℝ} (hYr : MemLp (Y 0) (ENNReal.ofReal r) P) {s : ℝ} (hs : 0 ≤ s)
    (hsum : Summable fun ℓ : ℕ => alphaMix P Y ℓ ^ s) :
    (∀ t, Measurable (tscArX p Y t)) ∧
      IsStrictlyStationary P (fun t ω => (Y t ω, tscArX p Y t ω)) ∧
      MemLp (tscArX p Y 0) (ENNReal.ofReal r) P ∧
      (Summable fun ℓ : ℕ => alphaMix P (fun t ω => (Y t ω, tscArX p Y t ω)) ℓ ^ s) ∧
      (sigmaXX P (fun n : ℕ => tscArX p Y n)).PosDef := by
  have hx : ∀ t, Measurable (tscArX p Y t) := fun t => by
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun a => ?_)
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Fin.cons_zero]
      exact measurable_const
    · simp only [Fin.cons_succ]
      exact hY _
  have hF : Measurable fun z : ℕ → ℝ => tscArMap p fun i : Fin (p + 1) => z i :=
    (tsc_measurable_arMap p).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  have hst2 : IsStrictlyStationary P (fun t ω => (Y t ω, tscArX p Y t ω)) := by
    have h := theorem_14_2 hY hst hF
    rw [tsc_ar_window]
    exact h
  have hYr' : ∀ t, MemLp (Y t) (ENNReal.ofReal r) P := fun t =>
    (stat_identDistrib hY hst t).memLp_iff.2 hYr
  have hxr : MemLp (tscArX p Y 0) (ENNReal.ofReal r) P := by
    refine MemLp.of_eval_piLp fun a => ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [tscArX, PiLp.toLp_apply, Fin.cons_zero]
      exact memLp_const 1
    · simp only [tscArX, PiLp.toLp_apply, Fin.cons_succ]
      exact hYr' _
  refine ⟨hx, hst2, hxr, ?_, ?_⟩
  · rw [tsc_ar_window]
    exact theorem_14_12_summable (tsc_measurable_arMap p) hs hsum
  · exact theorem_14_28 hY hst hL hnd p

/-- Hansen, **Theorem 14.32** (p. 482): let `Y_t` be strictly stationary, not purely deterministic
(every projection error (14.18) nonzero), with `E|Y_t|^r < ∞` for some `r > 4` and
`Σ_ℓ α(ℓ)^{1/2−2/r} < ∞`. Let `α` be the AR(p) projection coefficient (14.46) with projection
errors `e_t` and `α̂` the least squares estimator. Then `Y_t` is ergodic,
`Ω = Σ_{ℓ ∈ ℤ} E[X_{t−ℓ}X_t'e_te_{t−ℓ}]` converges absolutely and is positive semidefinite, and
`√n(α̂ − α) →d N(0, Q⁻¹ΩQ⁻¹)`. Hansen's mixing condition is `Σ_ℓ α(ℓ)^{1−4/r} < ∞` and he does
not state non-determinism (see the module docstring). -/
theorem theorem_14_32 {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (hL : MemLp (Y 0) 2 P)
    (hnd : ∀ t, projErr (centLift P Y (covstat_of_stationary hY hst hL).1) t ≠ 0) (p : ℕ)
    {r : ℝ} (hr : 4 < r) (hYr : MemLp (Y 0) (ENNReal.ofReal r) P)
    (hsum : Summable fun ℓ : ℕ => alphaMix P Y ℓ ^ (1 / 2 - 2 / r)) :
    IsErgodicProc P Y ∧
      (∀ a b, Summable fun j : ℤ => |autocovMat P
        (tscScore Y (tscArX p Y) (projCoef P (arRegY Y) (arRegX p Y))) j a b|) ∧
      (mcltLRV P (tscScore Y (tscArX p Y) (projCoef P (arRegY Y) (arRegX p Y)))).PosSemidef ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (olsB (arRegY Y) (arRegX p Y) n ω - projCoef P (arRegY Y) (arRegX p Y))) atTop id
        (fun _ => P) (multivariateGaussian 0 ((sigmaXX P (arRegX p Y))⁻¹ *
          mcltLRV P (tscScore Y (tscArX p Y) (projCoef P (arRegY Y) (arRegX p Y))) *
          (sigmaXX P (arRegX p Y))⁻¹)) := by
  have hr0 : 0 < r := by linarith
  have he : 0 < 1 / 2 - 2 / r := by
    have : 2 / r < 1 / 2 := by
      rw [div_lt_div_iff₀ hr0 (by norm_num)]
      linarith
    linarith
  obtain ⟨hx, hst2, hxr, hsum2, hQ⟩ := tsc_ar_hyps hY hst hL hnd p hYr he.le hsum
  have hx2 : MemLp (tscArX p Y 0) 2 P := by
    have := hxr.mono_exponent (ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ r by linarith))
    simpa using this
  have horth := (eq_2_9_6 (x := tscArX p Y 0) hL hx2 hQ.det_pos.ne'
    (projCoef P (arRegY Y) (arRegX p Y))).2 rfl
  obtain ⟨-, -, h1, h2, h3⟩ := theorem_14_35_mixing hY hx hst2 hr hYr hxr hsum2 hQ horth
  exact ⟨mix_ergodic hY hst (mix_strongMixing_of_summable he hsum), h1, h2, h3⟩

/-- Hansen, Theorem 14.32, non-vacuity: the i.i.d. `N(0, 1)` process satisfies every hypothesis
with `r = 5`. -/
theorem theorem_14_32_instance :
    ∃ (hm : ∀ t, Measurable (instU t)) (hst : IsStrictlyStationary instGauss instU)
      (hL : MemLp (instU 0) 2 instGauss),
      (∀ t, projErr (centLift instGauss instU (covstat_of_stationary hm hst hL).1) t ≠ 0) ∧
        MemLp (instU 0) (ENNReal.ofReal 5) instGauss ∧
        Summable fun ℓ : ℕ => alphaMix instGauss instU ℓ ^ (1 / 2 - 2 / 5 : ℝ) := by
  obtain ⟨hm, hind, -⟩ := as_gaussian_iid
  obtain ⟨hm', hst, hL, -, hnd⟩ := theorem_14_29_instance
  exact ⟨hm', hst, hL, hnd, inst_memLp 5, mix_summable_iid hm hind (by norm_num)⟩

/-- Hansen, Theorem 14.32, non-vacuity of the conclusion: it applies to the i.i.d. `N(0, 1)`
process for every `p`. -/
theorem theorem_14_32_instance_applies (p : ℕ) :
    ∃ V : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ, TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (olsB (arRegY instU) (arRegX p instU) n ω -
        projCoef instGauss (arRegY instU) (arRegX p instU))) atTop id (fun _ => instGauss)
      (multivariateGaussian 0 V) := by
  obtain ⟨hm, hst, hL, hnd, h5, hsum⟩ := theorem_14_32_instance
  exact ⟨_, (theorem_14_32 hm hst hL hnd p (by norm_num) h5 hsum).2.2.2⟩

/-- Hansen, Theorem 14.35 (mixing part), non-vacuity: the AR(1) data `(Y_t, (1, Y_{t−1}))` of the
i.i.d. `N(0, 1)` process satisfy every hypothesis with `r = 5`, `β` the projection
coefficient. -/
theorem theorem_14_35_mixing_instance :
    (∀ t, Measurable (instU t)) ∧ (∀ t, Measurable (tscArX 1 instU t)) ∧
      IsStrictlyStationary instGauss (fun t ω => (instU t ω, tscArX 1 instU t ω)) ∧
      MemLp (instU 0) (ENNReal.ofReal 5) instGauss ∧
      MemLp (tscArX 1 instU 0) (ENNReal.ofReal 5) instGauss ∧
      (Summable fun ℓ : ℕ => alphaMix instGauss (fun t ω => (instU t ω, tscArX 1 instU t ω)) ℓ ^
        (1 / 2 - 2 / 5 : ℝ)) ∧
      (sigmaXX instGauss (fun n : ℕ => tscArX 1 instU n)).PosDef ∧
      ∀ a, ∫ ω, tscArX 1 instU 0 ω a * (instU 0 ω - inner ℝ (tscArX 1 instU 0 ω)
        (projCoef instGauss (arRegY instU) (arRegX 1 instU))) ∂instGauss = 0 := by
  obtain ⟨hm, hst, hL, hnd, h5, hsum⟩ := theorem_14_32_instance
  obtain ⟨hx, hst2, hxr, hsum2, hQ⟩ :=
    tsc_ar_hyps hm hst hL hnd 1 h5 (by norm_num) hsum
  have hx2 : MemLp (tscArX 1 instU 0) 2 instGauss := by
    have := hxr.mono_exponent (ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ 5 by norm_num))
    simpa using this
  exact ⟨hm, hx, hst2, h5, hxr, hsum2, hQ, (eq_2_9_6 (x := tscArX 1 instU 0) hL hx2
    hQ.det_pos.ne' (projCoef instGauss (arRegY instU) (arRegX 1 instU))).2 rfl⟩

/-! ### Theorems 14.30–14.31: the correctly specified AR(p) with MDS errors -/

/-- Hansen, p. 481 (Minkowski's inequality): if `e_t` is strictly stationary with
`E|e_t|^q < ∞` (`q ≥ 1`) and `Σ|a_j| < ∞`, the almost surely convergent series
`Σ_j a_je_{t−j}` is in `L^q`, with `‖Σ_j a_je_{t−j}‖_q ≤ Σ_j|a_j| ‖e_0‖_q`. -/
theorem tsc_asFilt_memLp {a : ℕ → ℝ} {e : ℤ → Ω → ℝ} (he : ∀ t, Measurable (e t))
    (hst : IsStrictlyStationary P e) {q : ℝ≥0∞} (hq : 1 ≤ q) (heq : MemLp (e 0) q P)
    (ha : Summable fun j => |a j|) (t : ℤ)
    (hconv : ∀ᵐ ω ∂P, Summable fun j : ℕ => |a j * e (t - j) ω|) :
    MemLp (asFilt a e t) q P := by
  set f : ℕ → Ω → ℝ := fun j ω => a j * e (t - j) ω with hfdef
  have hfm : ∀ j, AEStronglyMeasurable (f j) P := fun j =>
    (measurable_const.mul (he _)).aestronglyMeasurable
  have hSm : ∀ n, AEStronglyMeasurable (∑ j ∈ Finset.range n, f j) P := fun n =>
    Finset.aestronglyMeasurable_sum _ fun j _ => hfm j
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => (∑ j ∈ Finset.range n, f j) ω) atTop
      (𝓝 (asFilt a e t ω)) := by
    filter_upwards [hconv] with ω hω
    simp only [Finset.sum_apply]
    exact hω.of_abs.hasSum.tendsto_sum_nat
  have hlimm : AEStronglyMeasurable (asFilt a e t) P :=
    aestronglyMeasurable_of_tendsto_ae atTop hSm hlim
  have hbd : ∀ n, eLpNorm (∑ j ∈ Finset.range n, f j) q P ≤
      ENNReal.ofReal (∑' j, |a j|) * eLpNorm (e 0) q P := by
    intro n
    calc eLpNorm (∑ j ∈ Finset.range n, f j) q P ≤ ∑ j ∈ Finset.range n, eLpNorm (f j) q P :=
          eLpNorm_sum_le hq
      _ = ∑ j ∈ Finset.range n, ENNReal.ofReal |a j| * eLpNorm (e 0) q P := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have e1 : f j = a j • e (t - j) := rfl
          rw [e1, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs,
            (stat_identDistrib he hst _).eLpNorm_eq]
      _ = ENNReal.ofReal (∑ j ∈ Finset.range n, |a j|) * eLpNorm (e 0) q P := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
      _ ≤ ENNReal.ofReal (∑' j, |a j|) * eLpNorm (e 0) q P := by
          gcongr
          exact ha.sum_le_tsum _ fun j _ => abs_nonneg _
  exact lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbd) hSm hlimm hlim)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top heq)

/-- Hansen, (14.38), p. 474: the AR(p) coefficient vector `(α₀, α₁, …, α_p)` (`α_i = φ i`). -/
noncomputable def tscArCoef (p : ℕ) (c : ℝ) (φ : ℕ → ℝ) : EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 (Fin.cons c fun j : Fin p => φ ((j : ℕ) + 1))

/-- Hansen, (14.38), p. 474: the AR(p) error `e_t = Y_t − α₀ − α₁Y_{t−1} − ⋯ − α_pY_{t−p}`. -/
noncomputable def tscArErr (p : ℕ) (c : ℝ) (φ : ℕ → ℝ) (Y : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  Y t ω - (c + ∑ i ∈ Finset.range p, φ (i + 1) * Y (t - (i + 1 : ℕ)) ω)

omit [IsProbabilityMeasure P] mΩ in
/-- `X_t'α = α₀ + α₁Y_{t−1} + ⋯ + α_pY_{t−p}`. -/
theorem tsc_inner_arCoef (p : ℕ) (c : ℝ) (φ : ℕ → ℝ) (Y : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    inner ℝ (tscArX p Y t ω) (tscArCoef p c φ) =
      c + ∑ i ∈ Finset.range p, φ (i + 1) * Y (t - (i + 1 : ℕ)) ω := by
  simp only [tscArX, tscArCoef, PiLp.inner_apply, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, RCLike.inner_apply, conj_trivial, mul_one]
  congr 1
  rw [Finset.sum_range (fun i => φ (i + 1) * Y (t - (i + 1 : ℕ)) ω)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : t - 1 - (((i : ℕ) : ℤ)) = t - (((i : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e1]

/-- Under `E[e_t | ℱ_{t−1}] = 0`, `e_t` is orthogonal to every square-integrable
`ℱ_{t−1}`-measurable variable: `E[fe_t] = E[fE(e_t | ℱ_{t−1})] = 0`. -/
theorem tsc_mds_orth {ℱ : Filtration ℤ mΩ} {s : ℤ} {f e : Ω → ℝ} (hf : StronglyMeasurable[ℱ s] f)
    (hf2 : MemLp f 2 P) (he2 : MemLp e 2 P) (hmds : P[e | ℱ s] =ᵐ[P] 0) :
    ∫ ω, f ω * e ω ∂P = 0 := by
  have hfe : Integrable (f * e) P := hf2.integrable_mul he2
  calc ∫ ω, f ω * e ω ∂P = ∫ ω, (P[f * e | ℱ s]) ω ∂P := (integral_condExp (ℱ.le s)).symm
    _ = ∫ ω, (f * P[e | ℱ s]) ω ∂P :=
        integral_congr_ae
          (condExp_mul_of_stronglyMeasurable_left hf hfe (he2.integrable one_le_two))
    _ = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
        · simp
        · filter_upwards [hmds] with ω hω
          simp [hω]

/-- Hansen, Theorem 14.27 (p. 479) for the AR(p) model with MDS errors: if
`Y_t = α₀ + α₁Y_{t−1} + ⋯ + α_pY_{t−p} + e_t` with `Y_t` strictly stationary, square integrable and
adapted to `ℱ_t`, `E[e_t | ℱ_{t−1}] = 0` and `E e_t² > 0`, then `Y_t` is not purely deterministic:
its projection error (14.18) on the past is `e_t ≠ 0`. Hence `Q > 0` (Theorem 14.28). -/
theorem tsc_ar_projErr {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (hL : MemLp (Y 0) 2 P) {p : ℕ} {c : ℝ} {φ : ℕ → ℝ}
    {ℱ : Filtration ℤ mΩ} (hYF : ∀ t, StronglyMeasurable[ℱ t] (Y t))
    (hmds : ∀ t, P[tscArErr p c φ Y t | ℱ (t - 1)] =ᵐ[P] 0)
    (hσ : 0 < ∫ ω, tscArErr p c φ Y 0 ω ^ 2 ∂P) (t : ℤ) :
    projErr (centLift P Y (covstat_of_stationary hY hst hL).1) t ≠ 0 := by
  set h := covstat_of_stationary hY hst hL
  set V := centLift P Y h.1 with hV
  set μ := ∫ ω, Y 0 ω ∂P with hμ
  have hY2 : ∀ s, MemLp (Y s) 2 P := h.1
  have he2 : ∀ s, MemLp (tscArErr p c φ Y s) 2 P := fun s =>
    (hY2 s).sub ((memLp_const c).add (memLp_finsetSum _ fun i _ => (hY2 _).const_mul _))
  -- `E e_s = 0` and `α₀ = μ(1 − Σα_i)`
  have hmean : ∀ s, ∫ ω, tscArErr p c φ Y s ω ∂P = 0 := fun s => by
    have := tsc_mds_orth (f := fun _ => (1 : ℝ)) stronglyMeasurable_const (memLp_const 1)
      (he2 s) (hmds s)
    simpa using this
  have hc : c = μ - ∑ i ∈ Finset.range p, φ (i + 1) * μ := by
    have h0 := hmean t
    have hint : ∀ s, Integrable (Y s) P := fun s => (hY2 s).integrable one_le_two
    simp only [tscArErr] at h0
    have hS : Integrable (fun ω => ∑ i ∈ Finset.range p, φ (i + 1) * Y (t - (i + 1 : ℕ)) ω) P :=
      integrable_finsetSum _ fun i _ => (hint _).const_mul _
    have hcS : Integrable (fun ω => c + ∑ i ∈ Finset.range p,
        φ (i + 1) * Y (t - (i + 1 : ℕ)) ω) P := (integrable_const c).add hS
    rw [integral_sub (hint t) hcS, integral_add (integrable_const c) hS,
      integral_finsetSum _ fun i _ => (hint _).const_mul _] at h0
    have hu : P.real Set.univ = 1 := by simp [measureReal_def]
    simp only [integral_const, hu, one_smul, integral_const_mul, h.2.1] at h0
    rw [← hμ] at h0
    linarith
  -- `e_t ∈ (past)ᗮ`
  set E : Lp ℝ 2 P := (he2 t).toLp _ with hEdef
  have hEae : (E : Ω → ℝ) =ᵐ[P] tscArErr p c φ Y t := (he2 t).coeFn_toLp
  have hEo : ∀ s, s < t → inner ℝ E (V s) = 0 := fun s hs => by
    rw [linproc_inner_eq_integral]
    have hf : StronglyMeasurable[ℱ (t - 1)] fun ω => Y s ω - μ :=
      ((hYF s).mono (ℱ.mono (by omega))).sub stronglyMeasurable_const
    have h0 := tsc_mds_orth hf ((hY2 s).sub (memLp_const μ)) (he2 t) (hmds t)
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [hEae, linproc_centLift_ae h.1 s] with ω h1 h2
    rw [h1, h2, mul_comm]
  have hsub : Submodule.span ℝ (V '' Set.Iio t) ≤ (Submodule.span ℝ {E})ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hEo s hs
  have hcl : pastSpan V t ≤ (Submodule.span ℝ {E})ᗮ :=
    Submodule.topologicalClosure_minimal _ hsub (Submodule.isClosed_orthogonal _)
  have hEperp : E ∈ (pastSpan V t)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have := hcl hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    rw [real_inner_comm]
    exact this
  -- `Ỹ_t = Σ α_iỸ_{t−i} + e_t` in `L²`
  set W : Lp ℝ 2 P := ∑ i ∈ Finset.range p, φ (i + 1) • V (t - (i + 1 : ℕ)) with hWdef
  have hW : W ∈ pastSpan V t := by
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t - (i + 1 : ℕ), ?_, rfl⟩))
    simp only [Set.mem_Iio]
    omega
  have hid : V t = W + E := by
    refine Lp.ext ?_
    have hall : ∀ᵐ ω ∂P, ∀ i : ℕ, (φ (i + 1) • V (t - (i + 1 : ℕ))) ω =
        φ (i + 1) * (Y (t - (i + 1 : ℕ)) ω - μ) := by
      rw [ae_all_iff]
      intro i
      filter_upwards [Lp.coeFn_smul (φ (i + 1)) (V (t - (i + 1 : ℕ))),
        linproc_centLift_ae h.1 (t - (i + 1 : ℕ))] with ω h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [linproc_centLift_ae h.1 t, Lp.coeFn_add W E, hEae, hall,
      Lp.coeFn_fun_finsetSum (Finset.range p) fun i => φ (i + 1) • V (t - (i + 1 : ℕ))]
      with ω h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, hWdef, h5]
    simp only [h4, tscArErr]
    have hs : ∑ i ∈ Finset.range p, φ (i + 1) * (Y (t - (i + 1 : ℕ)) ω - μ) =
        ∑ i ∈ Finset.range p, φ (i + 1) * Y (t - (i + 1 : ℕ)) ω -
          ∑ i ∈ Finset.range p, φ (i + 1) * μ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, hc]
    ring
  -- so the projection error is `e_t`, which is nonzero
  have hpe : projErr V t = E := by
    have := proj_complete V t
    unfold projErr
    rw [Submodule.eq_starProjection_of_mem_orthogonal' hW hEperp hid, hid, add_sub_cancel_left]
  rw [hpe]
  intro h0
  have hn := linproc_norm_sq_eq_integral E
  have hsqE : (fun ω => (E : Ω → ℝ) ω ^ 2) =ᵐ[P] fun ω => tscArErr p c φ Y t ω ^ 2 := by
    filter_upwards [hEae] with ω hω
    rw [hω]
  rw [integral_congr_ae hsqE, h0, norm_zero] at hn
  -- `E e_t² = E e_0²` by stationarity
  set G : (ℕ → ℝ) → ℝ := fun z => z 0 - (c + ∑ i ∈ Finset.range p, φ (i + 1) * z (i + 1))
  have hG : Measurable G := (measurable_pi_apply 0).sub (measurable_const.add
    (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply _)))
  have heG : tscArErr p c φ Y = fun s ω => G (pastPath (procPath Y ω) s) := by
    funext s ω
    simp [G, tscArErr, pastPath, procPath]
  have hest : IsStrictlyStationary P (tscArErr p c φ Y) := by
    rw [heG]
    exact theorem_14_2 hY hst hG
  have hem : ∀ s, Measurable (tscArErr p c φ Y s) := fun s => by
    rw [heG]
    exact hG.comp (measurable_pi_iff.2 fun j => hY _)
  have hsq := ((stat_identDistrib hem hest t).comp (measurable_id.pow_const 2)).integral_eq
  simp only [Function.comp_def, id] at hsq
  rw [hsq] at hn
  linarith

/-- The information sets `ℱ'_n = ℱ_{n−1}` (`n ∈ ℕ`): in F5's MDS indexing `X_t` is
`ℱ'_t`-measurable and `e_t` is `ℱ'_{t+1}`-measurable (Hansen, p. 490: `(e_{t−1}, X_t)` is adapted
to `ℱ_{t−1}`). -/
def tscLagFiltration (ℱ : Filtration ℤ mΩ) : Filtration ℕ mΩ where
  seq n := ℱ ((n : ℤ) - 1)
  mono' i j hij := ℱ.mono (by omega)
  le' n := ℱ.le _

/-- The AR(p) regression with MDS errors (the proof of Hansen's Theorem 14.30, pp. 480–481): if
`Y_t` is strictly stationary and ergodic with `E Y_t⁴ < ∞`, adapted to `ℱ_t`, and
`e_t = Y_t − α₀ − α₁Y_{t−1} − ⋯ − α_pY_{t−p}` satisfies `E[e_t | ℱ_{t−1}] = 0` and `E e_t² > 0`,
then `Q > 0`, the projection coefficient (14.46) is the true `α`, and
`√n(α̂ − α) →d N(0, Q⁻¹ΣQ⁻¹)`, `Σ = E[X_tX_t'e_t²]`. -/
theorem tsc_ar_mds {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y) (hY4 : MemLp (Y 0) 4 P)
    {p : ℕ} {c : ℝ} {φ : ℕ → ℝ} {ℱ : Filtration ℤ mΩ}
    (hYF : ∀ t, StronglyMeasurable[ℱ t] (Y t))
    (hmds : ∀ t, P[tscArErr p c φ Y t | ℱ (t - 1)] =ᵐ[P] 0)
    (hσ : 0 < ∫ ω, tscArErr p c φ Y 0 ω ^ 2 ∂P) :
    (sigmaXX P (arRegX p Y)).PosDef ∧ tscArCoef p c φ = projCoef P (arRegY Y) (arRegX p Y) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB (arRegY Y) (arRegX p Y) n ω -
        tscArCoef p c φ)) atTop id (fun _ => P)
        (multivariateGaussian 0 (avar P (arRegY Y) (arRegX p Y) (tscArCoef p c φ))) := by
  have hL : MemLp (Y 0) 2 P := hY4.mono_exponent (by norm_num)
  have hQ := theorem_14_28 hY hst hL (tsc_ar_projErr hY hst hL hYF hmds hσ) p
  have hXF : ∀ (t : ℤ) (a : Fin (p + 1)),
      StronglyMeasurable[ℱ (t - 1)] fun ω => tscArX p Y t ω a := by
    intro t a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [tscArX, PiLp.toLp_apply, Fin.cons_zero]
      exact stronglyMeasurable_const
    · simp only [tscArX, PiLp.toLp_apply, Fin.cons_succ]
      exact (hYF _).mono (ℱ.mono (by omega))
  have hYr : ∀ s, MemLp (Y s) 4 P := fun s => (stat_identDistrib hY hst s).memLp_iff.2 hY4
  have hx4 : MemLp (tscArX p Y 0) 4 P := by
    refine MemLp.of_eval_piLp fun a => ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [tscArX, PiLp.toLp_apply, Fin.cons_zero]
      exact memLp_const 1
    · simp only [tscArX, PiLp.toLp_apply, Fin.cons_succ]
      exact hYr _
  have hx2 : MemLp (tscArX p Y 0) 2 P := hx4.mono_exponent (by norm_num)
  have herr : ∀ t ω, tscArErr p c φ Y t ω =
      Y t ω - inner ℝ (tscArX p Y t ω) (tscArCoef p c φ) := fun t ω => by
    rw [tsc_inner_arCoef]
    rfl
  have he2 : MemLp (tscArErr p c φ Y 0) 2 P :=
    (hL.sub ((memLp_const c).add (memLp_finsetSum _ fun i _ =>
      ((hYr _).mono_exponent (by norm_num)).const_mul _)))
  have horth : ∀ a, ∫ ω, tscArX p Y 0 ω a *
      (Y 0 ω - inner ℝ (tscArX p Y 0 ω) (tscArCoef p c φ)) ∂P = 0 := by
    intro a
    have h := tsc_mds_orth (hXF 0 a) (setup_coord_memLp hx2 a) he2 (hmds 0)
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [herr])
  have hcoef : tscArCoef p c φ = projCoef P (arRegY Y) (arRegX p Y) :=
    (eq_2_9_6 (x := tscArX p Y 0) hL hx2 hQ.det_pos.ne' _).1 horth
  obtain ⟨hs2, he2'⟩ := ts_ar_stat_erg hY hst herg p
  have hx : ∀ t, Measurable (arRegX p Y t) := fun t => by
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun a => ?_)
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Fin.cons_zero]
      exact measurable_const
    · simp only [Fin.cons_succ]
      exact hY _
  have hE : ∀ t : ℕ, olsErr (arRegY Y) (arRegX p Y) (projCoef P (arRegY Y) (arRegX p Y)) t =
      tscArErr p c φ Y t := fun t => by
    rw [← hcoef]
    funext ω
    exact (herr t ω).symm
  have heF : ∀ t : ℕ, StronglyMeasurable[tscLagFiltration ℱ (t + 1)]
      (olsErr (arRegY Y) (arRegX p Y) (projCoef P (arRegY Y) (arRegX p Y)) t) := by
    intro t
    rw [hE t]
    have e1 : (((t + 1 : ℕ) : ℤ) - 1) = (t : ℤ) := by push_cast; ring
    change StronglyMeasurable[ℱ (((t + 1 : ℕ) : ℤ) - 1)] _
    rw [e1]
    have hm : Measurable[ℱ t] (tscArErr p c φ Y t) :=
      (hYF t).measurable.sub (measurable_const.add (Finset.measurable_sum _ fun i _ =>
        measurable_const.mul ((hYF _).measurable.mono (ℱ.mono (by omega)) le_rfl)))
    exact hm.stronglyMeasurable
  have h := theorem_14_35_mds (y := arRegY Y) (x := arRegX p Y) (fun t => hY _) hx hs2 he2' hY4
    hx4 hQ (tscLagFiltration ℱ) (fun t a => hXF t a) heF fun t => by
      rw [hE t]
      exact hmds t
  rw [← hcoef] at h
  exact ⟨hQ, hcoef, h⟩

/-- The homoskedastic case (the proof of Hansen's Theorem 14.31, p. 481): under the conditions of
`tsc_ar_mds`, if in addition `E[e_t² | ℱ_{t−1}] = σ²`, then `σ² = E e_t² > 0` and
`√n(α̂ − α) →d N(0, σ²Q⁻¹)`. -/
theorem tsc_ar_mds_homoskedastic {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hst : IsStrictlyStationary P Y) (herg : IsErgodicProc P Y) (hY4 : MemLp (Y 0) 4 P)
    {p : ℕ} {c : ℝ} {φ : ℕ → ℝ} {ℱ : Filtration ℤ mΩ}
    (hYF : ∀ t, StronglyMeasurable[ℱ t] (Y t))
    (hmds : ∀ t, P[tscArErr p c φ Y t | ℱ (t - 1)] =ᵐ[P] 0)
    (hσ : 0 < ∫ ω, tscArErr p c φ Y 0 ω ^ 2 ∂P) {σ2 : ℝ}
    (hhom : ∀ t, P[fun ω => tscArErr p c φ Y t ω ^ 2 | ℱ (t - 1)] =ᵐ[P] fun _ => σ2) :
    σ2 = ∫ ω, tscArErr p c φ Y 0 ω ^ 2 ∂P ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB (arRegY Y) (arRegX p Y) n ω -
        tscArCoef p c φ)) atTop id (fun _ => P)
        (multivariateGaussian 0 (σ2 • (sigmaXX P (arRegX p Y))⁻¹)) := by
  obtain ⟨hQ, hcoef, h⟩ := tsc_ar_mds hY hst herg hY4 hYF hmds hσ
  have hu : P.real Set.univ = 1 := by simp [measureReal_def]
  have hσ2 : σ2 = ∫ ω, tscArErr p c φ Y 0 ω ^ 2 ∂P := by
    rw [← integral_condExp (ℱ.le (0 - 1)), integral_congr_ae (hhom 0), integral_const, hu,
      one_smul]
  have hXm : ∀ t : ℕ, Measurable[ℱ ((t : ℤ) - 1)] (arRegX p Y t) := fun t => by
    let _ : MeasurableSpace Ω := ℱ ((t : ℤ) - 1)
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun a => ?_)
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Fin.cons_zero]
      exact measurable_const
    · simp only [Fin.cons_succ]
      exact (hYF _).measurable.mono (ℱ.mono (by omega)) le_rfl
  have hE : ∀ t : ℕ, olsErr (arRegY Y) (arRegX p Y) (tscArCoef p c φ) t =
      tscArErr p c φ Y t := fun t => by
    funext ω
    rw [tscArErr, ← tsc_inner_arCoef]
    rfl
  have h27 : Assumption27 P (arRegY Y) (arRegX p Y) (tscArCoef p c φ) σ2 := by
    refine ⟨hσ2 ▸ hσ, fun t => ?_⟩
    have hle : MeasurableSpace.comap (arRegX p Y t) inferInstance ≤ ℱ ((t : ℤ) - 1) :=
      measurable_iff_comap_le.1 (hXm t)
    have h1 := condExp_condExp_of_le (μ := P)
      (f := fun ω => tscArErr p c φ Y t ω ^ 2) hle (ℱ.le _)
    have h2 : P[P[fun ω => tscArErr p c φ Y t ω ^ 2 | ℱ ((t : ℤ) - 1)] |
        MeasurableSpace.comap (arRegX p Y t) inferInstance] =ᵐ[P]
        P[fun _ => σ2 | MeasurableSpace.comap (arRegX p Y t) inferInstance] :=
      condExp_congr_ae (hhom t)
    rw [condExp_const (hle.trans (ℱ.le _))] at h2
    simp only [hE t]
    exact h1.symm.trans h2
  have hx0 : Measurable (arRegX p Y 0) := (hXm 0).mono (ℱ.le _) le_rfl
  have hg2 := ts_g_memLp_two (y := arRegY Y) (x := arRegX p Y) hY4
    (by
      refine MemLp.of_eval_piLp fun a => ?_
      refine Fin.cases ?_ (fun j => ?_) a
      · simp only [arRegX, PiLp.toLp_apply, Fin.cons_zero]
        exact memLp_const 1
      · simp only [arRegX, PiLp.toLp_apply, Fin.cons_succ]
        exact (stat_identDistrib hY hst _).memLp_iff.2 hY4) (tscArCoef p c φ)
  refine ⟨hσ2, ?_⟩
  rw [← eq_2_6_5 hx0 hg2 h27]
  exact h

/-- Hansen, Theorem 14.23 (p. 474): the strictly stationary solution
`Y_t = μ + Σ_j b_je_{t−j}` of the AR(p) equation (14.38), `b(z) = α(z)⁻¹`, `μ = α₀/α(1)`. -/
noncomputable def tscArSol (p : ℕ) (c : ℝ) (φ : ℕ → ℝ) (e : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) + asFilt (filtInv (arLag p φ)) e t ω

/-- The common steps of Theorems 14.30–14.31: the AR(p) solution satisfies the hypotheses of
`tsc_ar_mds` (`E Y_t⁴ < ∞` by Minkowski's inequality, p. 481; `Y_t` is known at `t`; its AR(p)
error is `e_t`). -/
theorem tsc_arSol_hyps {e : ℤ → Ω → ℝ} (he : ∀ t, Measurable (e t))
    (hstat : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hwn : IsWhiteNoise P e)
    {p : ℕ} {φ : ℕ → ℝ} (hstab : IsStableAR p φ) (c : ℝ) {ℱ : Filtration ℤ mΩ}
    (heF : ∀ t, StronglyMeasurable[ℱ t] (e t)) (he4 : MemLp (e 0) 4 P) :
    (∀ t, Measurable (tscArSol p c φ e t)) ∧ IsStrictlyStationary P (tscArSol p c φ e) ∧
      IsErgodicProc P (tscArSol p c φ e) ∧ MemLp (tscArSol p c φ e 0) 4 P ∧
      (∀ t, StronglyMeasurable[ℱ t] (tscArSol p c φ e t)) ∧
      ∀ t, tscArErr p c φ (tscArSol p c φ e) t =ᵐ[P] e t := by
  obtain ⟨hconv, hstY, hergY, hsol⟩ := theorem_14_23 he hstat herg hwn hstab c
  obtain ⟨-, -, -, -, -, hsum⟩ := theorem_14_24 hstab
  set Φ : (ℕ → ℝ) → ℝ := fun z => c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)) +
    ∑' j, filtInv (arLag p φ) j * z j with hΦ
  have hΦm : Measurable Φ := measurable_const.add (as_measurable_coeff _)
  have hYe : ∀ t, tscArSol p c φ e t = fun ω => Φ (fun j : ℕ => e (t - j) ω) := fun t => rfl
  have hYm : ∀ t, Measurable (tscArSol p c φ e t) := fun t => by
    rw [hYe]
    exact hΦm.comp (measurable_pi_iff.2 fun j => he _)
  have hYF : ∀ t, StronglyMeasurable[ℱ t] (tscArSol p c φ e t) := fun t => by
    rw [hYe]
    let _ : MeasurableSpace Ω := ℱ t
    have hm : Measurable fun ω => Φ (fun j : ℕ => e (t - j) ω) :=
      hΦm.comp (measurable_pi_iff.2 fun j =>
        (heF _).measurable.mono (ℱ.mono (by omega)) le_rfl)
    exact hm.stronglyMeasurable
  have hA4 : MemLp (asFilt (filtInv (arLag p φ)) e 0) 4 P :=
    tsc_asFilt_memLp he hstat (by norm_num) he4 hsum 0 (hconv 0)
  have hY4 : MemLp (tscArSol p c φ e 0) 4 P := by
    have h := (memLp_const (μ := P) (p := 4) (c / (1 - ∑ i ∈ Finset.range p, φ (i + 1)))).add hA4
    refine h.ae_eq (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, tscArSol]
  refine ⟨hYm, hstY, hergY, hY4, hYF, fun t => ?_⟩
  filter_upwards [hsol t] with ω hω
  have hω' : tscArSol p c φ e t ω = c + ∑ i ∈ Finset.range p, φ (i + 1) *
      tscArSol p c φ e (t - (i + 1 : ℕ)) ω + ∑ j ∈ Finset.range (0 + 1), maLag 0 0 j *
      e (t - j) ω := hω
  simp only [tscArErr]
  rw [hω']
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, maLag, ↓reduceIte,
    Nat.cast_zero, sub_zero, one_mul, add_sub_cancel_left]

/-- Hansen, **Theorem 14.30** (p. 481): let `Y_t` follow the AR(p) model (14.38) with all roots
of `α(z)` outside the unit circle, where `e_t` is strictly stationary and ergodic white noise,
adapted to `ℱ_t`, with `E[e_t | ℱ_{t−1}] = 0`, `E e_t⁴ < ∞` and `E e_t² > 0`. Then
`Q = E[X_tX_t'] > 0`, the projection coefficient is the true `α`, and
`√n(α̂ − α) →d N(0, Q⁻¹ΣQ⁻¹)`, `Σ = E[X_tX_t'e_t²]` (Hayashi's `avar`). -/
theorem theorem_14_30 {e : ℤ → Ω → ℝ} (he : ∀ t, Measurable (e t))
    (hstat : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hwn : IsWhiteNoise P e)
    {p : ℕ} {φ : ℕ → ℝ} (hstab : IsStableAR p φ) (c : ℝ) {ℱ : Filtration ℤ mΩ}
    (heF : ∀ t, StronglyMeasurable[ℱ t] (e t)) (hmds : ∀ t, P[e t | ℱ (t - 1)] =ᵐ[P] 0)
    (he4 : MemLp (e 0) 4 P) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) :
    (sigmaXX P (arRegX p (tscArSol p c φ e))).PosDef ∧
      tscArCoef p c φ = projCoef P (arRegY (tscArSol p c φ e)) (arRegX p (tscArSol p c φ e)) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (olsB (arRegY (tscArSol p c φ e)) (arRegX p (tscArSol p c φ e)) n ω -
          tscArCoef p c φ)) atTop id (fun _ => P)
        (multivariateGaussian 0 (avar P (arRegY (tscArSol p c φ e))
          (arRegX p (tscArSol p c φ e)) (tscArCoef p c φ))) := by
  obtain ⟨hYm, hstY, hergY, hY4, hYF, herr⟩ :=
    tsc_arSol_hyps he hstat herg hwn hstab c heF he4
  have hmds' : ∀ t, P[tscArErr p c φ (tscArSol p c φ e) t | ℱ (t - 1)] =ᵐ[P] 0 := fun t =>
    (condExp_congr_ae (herr t)).trans (hmds t)
  have hsq : (fun ω => tscArErr p c φ (tscArSol p c φ e) 0 ω ^ 2) =ᵐ[P]
      fun ω => e 0 ω ^ 2 := (herr 0).fun_comp fun x => x ^ 2
  have hσ' : 0 < ∫ ω, tscArErr p c φ (tscArSol p c φ e) 0 ω ^ 2 ∂P := by
    rwa [integral_congr_ae hsq]
  exact tsc_ar_mds hYm hstY hergY hY4 hYF hmds' hσ'

/-- Hansen, **Theorem 14.31** (p. 481): under the assumptions of Theorem 14.30, if in addition
`E[e_t² | ℱ_{t−1}] = σ²`, then `σ² = E e_t²` and `√n(α̂ − α) →d N(0, V⁰)`, `V⁰ = σ²Q⁻¹`. -/
theorem theorem_14_31 {e : ℤ → Ω → ℝ} (he : ∀ t, Measurable (e t))
    (hstat : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hwn : IsWhiteNoise P e)
    {p : ℕ} {φ : ℕ → ℝ} (hstab : IsStableAR p φ) (c : ℝ) {ℱ : Filtration ℤ mΩ}
    (heF : ∀ t, StronglyMeasurable[ℱ t] (e t)) (hmds : ∀ t, P[e t | ℱ (t - 1)] =ᵐ[P] 0)
    (he4 : MemLp (e 0) 4 P) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {σ2 : ℝ}
    (hhom : ∀ t, P[fun ω => e t ω ^ 2 | ℱ (t - 1)] =ᵐ[P] fun _ => σ2) :
    σ2 = ∫ ω, e 0 ω ^ 2 ∂P ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (olsB (arRegY (tscArSol p c φ e)) (arRegX p (tscArSol p c φ e)) n ω -
          tscArCoef p c φ)) atTop id (fun _ => P)
        (multivariateGaussian 0 (σ2 • (sigmaXX P (arRegX p (tscArSol p c φ e)))⁻¹)) := by
  obtain ⟨hYm, hstY, hergY, hY4, hYF, herr⟩ :=
    tsc_arSol_hyps he hstat herg hwn hstab c heF he4
  have hmds' : ∀ t, P[tscArErr p c φ (tscArSol p c φ e) t | ℱ (t - 1)] =ᵐ[P] 0 := fun t =>
    (condExp_congr_ae (herr t)).trans (hmds t)
  have hsq : ∀ t, (fun ω => tscArErr p c φ (tscArSol p c φ e) t ω ^ 2) =ᵐ[P]
      fun ω => e t ω ^ 2 := fun t => (herr t).fun_comp fun x => x ^ 2
  have hσ' : 0 < ∫ ω, tscArErr p c φ (tscArSol p c φ e) 0 ω ^ 2 ∂P := by
    rwa [integral_congr_ae (hsq 0)]
  have hhom' : ∀ t, P[fun ω => tscArErr p c φ (tscArSol p c φ e) t ω ^ 2 | ℱ (t - 1)] =ᵐ[P]
      fun _ => σ2 := fun t => (condExp_congr_ae (hsq t)).trans (hhom t)
  obtain ⟨h1, h2⟩ := tsc_ar_mds_homoskedastic hYm hstY hergY hY4 hYF hmds' hσ' hhom'
  rw [integral_congr_ae (hsq 0)] at h1
  exact ⟨h1, h2⟩

/-- The natural information sets `ℱ_t = σ(e_t, e_{t−1}, …)` of a process (F5's `gordinInfo`). -/
noncomputable def tscInfoFiltration {e : ℤ → Ω → ℝ} (he : ∀ t, Measurable (e t)) :
    Filtration ℤ mΩ where
  seq t := gordinInfo e t
  mono' := gordin_info_mono e
  le' t := gordin_info_le he t

/-- Hansen, Theorems 14.30–14.31, non-vacuity: i.i.d. `N(0, 1)` errors with their natural
information sets satisfy every hypothesis (with `σ² = E e_t²`), for the stable AR(1)
`Y_t = Y_{t−1}/2 + e_t`. -/
theorem theorem_14_31_instance :
    ∃ (he : ∀ t, Measurable (instU t)),
      IsStrictlyStationary instGauss instU ∧ IsErgodicProc instGauss instU ∧
      IsWhiteNoise instGauss instU ∧ IsStableAR 1 (fun _ => 1 / 2) ∧
      (∀ t, StronglyMeasurable[tscInfoFiltration he t] (instU t)) ∧
      (∀ t, instGauss[instU t | tscInfoFiltration he (t - 1)] =ᵐ[instGauss] 0) ∧
      MemLp (instU 0) 4 instGauss ∧ 0 < ∫ ω, instU 0 ω ^ 2 ∂instGauss ∧
      ∀ t, instGauss[fun ω => instU t ω ^ 2 | tscInfoFiltration he (t - 1)] =ᵐ[instGauss]
        fun _ => ∫ ω, instU 0 ω ^ 2 ∂instGauss := by
  obtain ⟨hm, hind, hid⟩ := as_gaussian_iid
  obtain ⟨hst, herg⟩ := as_iid_int hm hind hid
  obtain ⟨hwn0, h10⟩ := as_gaussian_whiteNoise
  have hwn : IsWhiteNoise instGauss instU := hwn0
  have hU : ∀ t, MemLp (instU t) 4 instGauss := fun t => by
    have h := inst_memLp 4
    rw [ENNReal.ofReal_ofNat] at h
    exact (hid t).memLp_iff.2 h
  have hF : ∀ t, StronglyMeasurable[tscInfoFiltration hm t] (instU t) := fun t => by
    have e1 : instU t = fun ω => pastPath (procPath instU ω) t 0 := by
      funext ω
      simp [pastPath, procPath]
    rw [e1]
    exact ((measurable_pi_apply 0 : Measurable fun z : ℕ → ℝ => z 0).comp
      (comap_measurable _)).stronglyMeasurable
  have hind' : ∀ t, Indep (MeasurableSpace.comap (instU t) inferInstance)
      (tscInfoFiltration hm (t - 1)) instGauss := fun t =>
    gar_indep_past hm hind (by omega)
  have hsq : ∀ t, ∫ ω, instU t ω ^ 2 ∂instGauss = ∫ ω, instU 0 ω ^ 2 ∂instGauss := fun t =>
    ((hid t).comp (measurable_id.pow_const 2)).integral_eq
  refine ⟨hm, hst, herg, hwn, arma_stable_ar1 (by norm_num), hF, fun t => ?_, hU 0, ?_,
    fun t => ?_⟩
  · have h := condExp_indep_eq (hm t).comap_le ((tscInfoFiltration hm).le (t - 1))
      (comap_measurable (instU t)).stronglyMeasurable (hind' t)
    refine h.trans (ae_of_all _ fun ω => ?_)
    simp only [hwn.2.1 t, Pi.zero_apply]
  · have h1 : autocov instGauss instU 0 = 1 := h10
    have hc : cov[instU 0, instU 0; instGauss] = ∫ ω, instU 0 ω ^ 2 ∂instGauss := by
      rw [covariance, hwn.2.1 0]
      simp [sq]
    have : ∫ ω, instU 0 ω ^ 2 ∂instGauss = 1 := by
      rw [← hc]
      exact h1
    rw [this]
    norm_num
  · have h := condExp_indep_eq (f := fun ω => instU t ω ^ 2) (hm t).comap_le
      ((tscInfoFiltration hm).le (t - 1))
      (((measurable_id.pow_const 2).comp (comap_measurable (instU t))).stronglyMeasurable)
      (hind' t)
    refine h.trans (ae_of_all _ fun ω => ?_)
    simp only [hsq t]

/-- Hansen, Theorems 14.30–14.31, non-vacuity of the conclusion: they apply to the AR(1) with
i.i.d. `N(0, 1)` errors. -/
theorem theorem_14_31_instance_applies : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
    (olsB (arRegY (tscArSol 1 0 (fun _ => 1 / 2) instU))
      (arRegX 1 (tscArSol 1 0 (fun _ => 1 / 2) instU)) n ω - tscArCoef 1 0 (fun _ => 1 / 2)))
    atTop id (fun _ => instGauss) (multivariateGaussian 0 ((∫ ω, instU 0 ω ^ 2 ∂instGauss) •
      (sigmaXX instGauss (arRegX 1 (tscArSol 1 0 (fun _ => 1 / 2) instU)))⁻¹)) := by
  obtain ⟨he, hst, herg, hwn, hstab, hF, hmds, h4, hσ, hhom⟩ := theorem_14_31_instance
  exact (theorem_14_31 he hst herg hwn hstab 0 hF hmds h4 hσ hhom).2

end Hansen.MultivariateTimeSeries
