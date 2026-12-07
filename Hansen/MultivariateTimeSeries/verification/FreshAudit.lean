import EMFErgodicStationary.Projection
import EMFErgodicStationary.VectorLinear
import EMFErgodicStationary.AlmostSure
import EMFErgodicStationary.VARHAC
import Mathlib.RingTheory.PowerSeries.Basic
import EMFMatrixAlgebra.Decompositions
import HAYSerialCorrelation.LagSelection
import HANTimeSeries.Estimation
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import HANMultivariateRegression.Asymptotics
import HANTimeSeries.Instances
import EMFErgodicStationary.MDSCLT
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Multivariate projection and white noise (Hansen §15.3, p. 513)

Bruce E. Hansen, *Econometrics* (2022), §15.3. The vector version of F5's projection on the
infinite past (`Econometrics.ErgodicStationary.pastSpan`, Hansen Theorem 14.16).

* In a real Hilbert space, for a family `V_{a,t}` (`a ∈ ι` the coordinates of a vector series),
  `mvPastSpan V t` is the closed span of all past coordinates `{V_{b,s} : b ∈ ι, s < t}` (Hansen's
  `Ỹ_{t−1}`) and `mvProjErr V a t = V_{a,t} − P_{t−1}[V_{a,t}]` is the error of the
  orthogonal projection of the `a`-th coordinate. The errors are orthogonal to the past
  (`mvproj_err_orth`), errors at different dates are orthogonal for every pair of coordinates
  (`mvproj_err_uncorr`), and they are no longer than `V_{a,t}` (`mvproj_err_norm_le`).
* Hansen, **Theorem 15.1** (`theorem_15_1`): for a covariance-stationary vector series `Y_t`,
  `Y_t = μ + P_{t−1}[Y_t] + e_t` coordinatewise, with `E e_t = 0`, `E e_{t−ℓ}e_t' = 0` for
  `ℓ ≥ 1`, and `E e_{a,t}² ≤ var(Y_{a,t}) < ∞` (so `Σ = E e_te_t'` is finite).
* Hansen, **Definition 15.1** (`IsMultWhiteNoise`): multivariate white noise; it is F5's vector
  white noise (Hayashi (6.3.1)) with `Γ_0 = Σ` (`mwn_isVecWhiteNoise`), so F5's vector MA(∞)
  results apply to it; an instance is `mwn_instance`.

**Departure.** As in F5 (its correction 21 for the scalar Theorem 14.16), the strict
stationarity of `e_t` when `Y_t` is strictly stationary (the last sentence of Theorem 15.1) is
not formalised: it needs a measurable version of the `L²` projection.
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory ProbabilityTheory Econometrics.ErgodicStationary Econometrics.Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-! ### Projection on the multivariate past in a Hilbert space -/

/-- Hansen, §15.3, p. 513: the closed linear span of the multivariate infinite past
`Ỹ_{t−1} = (…, Y_{t−2}, Y_{t−1})`, i.e. of all coordinates `V_{b,s}`, `s < t`. -/
noncomputable def mvPastSpan (V : ι → ℤ → E) (t : ℤ) : Submodule ℝ E :=
  (Submodule.span ℝ {w | ∃ b, ∃ s < t, V b s = w}).topologicalClosure

/-- The closed multivariate past span is complete. -/
theorem mvproj_complete [CompleteSpace E] (V : ι → ℤ → E) (t : ℤ) :
    CompleteSpace (mvPastSpan V t) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Hansen, (15.2), p. 513: the projection error (innovation) `e_{a,t} = V_{a,t} − P_{t−1}[V_{a,t}]`
of the `a`-th coordinate. -/
noncomputable def mvProjErr [CompleteSpace E] (V : ι → ℤ → E) (a : ι) (t : ℤ) : E :=
  letI := mvproj_complete V t
  V a t - (mvPastSpan V t).starProjection (V a t)

/-- The multivariate past spans increase with `t`. -/
theorem mvproj_pastSpan_mono (V : ι → ℤ → E) {s t : ℤ} (h : s ≤ t) :
    mvPastSpan V s ≤ mvPastSpan V t := by
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro w ⟨b, r, hr, rfl⟩
  exact ⟨b, r, lt_of_lt_of_le hr h, rfl⟩

/-- Every past coordinate `V_{b,s}`, `s < t`, lies in the past span at `t`. -/
theorem mvproj_mem_pastSpan (V : ι → ℤ → E) (b : ι) {s t : ℤ} (h : s < t) :
    V b s ∈ mvPastSpan V t :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨b, s, h, rfl⟩)

/-- The innovations are orthogonal to the multivariate past. -/
theorem mvproj_err_orth [CompleteSpace E] (V : ι → ℤ → E) (a : ι) (t : ℤ) {w : E}
    (hw : w ∈ mvPastSpan V t) : inner ℝ (mvProjErr V a t) w = 0 := by
  have := mvproj_complete V t
  exact Submodule.starProjection_inner_eq_zero (V a t) w hw

/-- The innovation of any coordinate at `s < t` lies in the past span at `t`. -/
theorem mvproj_err_mem [CompleteSpace E] (V : ι → ℤ → E) (a : ι) {s t : ℤ} (h : s < t) :
    mvProjErr V a s ∈ mvPastSpan V t := by
  have := mvproj_complete V s
  refine Submodule.sub_mem _ (mvproj_mem_pastSpan V a h) ?_
  exact mvproj_pastSpan_mono V h.le (Submodule.starProjection_apply_mem _ _)

/-- Hansen, Theorem 15.1 (p. 513), in a Hilbert space: innovations at different dates are
orthogonal for every pair of coordinates (`E e_{t−ℓ}e_t' = 0`, `ℓ ≥ 1`). -/
theorem mvproj_err_uncorr [CompleteSpace E] (V : ι → ℤ → E) (a b : ι) {s t : ℤ} (h : s < t) :
    inner ℝ (mvProjErr V a s) (mvProjErr V b t) = 0 := by
  rw [real_inner_comm]
  exact mvproj_err_orth V b t (mvproj_err_mem V a h)

/-- The innovation is no longer than the coordinate: `‖e_{a,t}‖ ≤ ‖V_{a,t}‖`. -/
theorem mvproj_err_norm_le [CompleteSpace E] (V : ι → ℤ → E) (a : ι) (t : ℤ) :
    ‖mvProjErr V a t‖ ≤ ‖V a t‖ := by
  have := mvproj_complete V t
  have horth : inner ℝ ((mvPastSpan V t).starProjection (V a t)) (mvProjErr V a t) = 0 := by
    rw [real_inner_comm]
    exact mvproj_err_orth V a t (Submodule.starProjection_apply_mem _ _)
  have hsum : (mvPastSpan V t).starProjection (V a t) + mvProjErr V a t = V a t := by
    simp [mvProjErr]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hsum] at h
  nlinarith [norm_nonneg (mvProjErr V a t), norm_nonneg (V a t),
    mul_self_nonneg ‖(mvPastSpan V t).starProjection (V a t)‖]

/-- If `u` is orthogonal to every `V_{b,s}`, it is orthogonal to every innovation. -/
theorem mvproj_err_orth_of [CompleteSpace E] (V : ι → ℤ → E) {u : E}
    (hu : ∀ b s, inner ℝ (V b s) u = 0) (a : ι) (t : ℤ) : inner ℝ (mvProjErr V a t) u = 0 := by
  have := mvproj_complete V t
  have hle : mvPastSpan V t ≤ (ℝ ∙ u)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    rw [Submodule.span_le]
    rintro _ ⟨b, s, -, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact hu b s
  have h1 := (Submodule.mem_orthogonal_singleton_iff_inner_left).1
    (hle (Submodule.starProjection_apply_mem (mvPastSpan V t) (V a t)))
  rw [mvProjErr, inner_sub_left, hu a t, h1, sub_zero]

/-! ### Theorem 15.1 -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The coordinates of a covariance-stationary vector series are covariance stationary. -/
theorem mvproj_coord_covStat [Fintype ι] {Y : ℤ → Ω → EuclideanSpace ℝ ι}
    (h : IsCovStationaryVec P Y) (a : ι) : IsCovStationary P (fun t ω => Y t ω a) := by
  refine ⟨fun t => lln_memLp_two_coord (h.1 t) a, fun t => ?_, fun t j => ?_⟩
  · rw [← clt_integral_euclidean_apply ((h.1 t).integrable one_le_two) a,
      ← clt_integral_euclidean_apply ((h.1 0).integrable one_le_two) a, h.2.1 t]
  · have := congrArg (fun M : Matrix ι ι ℝ => M a a) (h.2.2 t j)
    simpa [crossCov] using this

/-- Hansen, **Theorem 15.1** (p. 513): if `Y_t ∈ ℝ^ι` is covariance stationary, then with
`P_{t−1}[Y_{a,t}]` the projection of the (centred) `a`-th coordinate on the closed span of the
multivariate past and `e_{a,t}` its error, `Y_t = μ + P_{t−1}[Y_t] + e_t` (coordinatewise,
almost surely), `E e_t = 0`, `E e_{t−ℓ}e_t' = 0` for `ℓ ≥ 1`, and
`E e_{a,t}² ≤ var(Y_{a,t}) < ∞`. -/
theorem theorem_15_1 [Fintype ι] {Y : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsCovStationaryVec P Y)
    (t : ℤ) :
    let V : ι → ℤ → Lp ℝ 2 P := fun a => centLift P (fun s ω => Y s ω a)
      (mvproj_coord_covStat h a).1
    (∀ a, ∀ᵐ ω ∂P, Y t ω a = ∫ ω, Y 0 ω a ∂P + (V a t - mvProjErr V a t : Lp ℝ 2 P) ω +
        mvProjErr V a t ω) ∧
      (∀ a, ∫ ω, mvProjErr V a t ω ∂P = 0) ∧
      (∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ a b, ∫ ω, mvProjErr V a (t - ℓ) ω * mvProjErr V b t ω ∂P = 0) ∧
      ∀ a, ∫ ω, mvProjErr V a t ω ^ 2 ∂P ≤ autocov P (fun s ω => Y s ω a) 0 := by
  intro V
  refine ⟨fun a => ?_, fun a => ?_, fun ℓ hℓ a b => ?_, fun a => ?_⟩
  · filter_upwards [linproc_centLift_ae (mvproj_coord_covStat h a).1 t,
      Lp.coeFn_sub (V a t) (mvProjErr V a t)] with ω h1 h2
    rw [h2, Pi.sub_apply]
    have h1' : V a t ω = Y t ω a - ∫ ω, Y 0 ω a ∂P := h1
    rw [h1']
    ring
  · rw [linproc_integral_eq_inner_one]
    exact mvproj_err_orth_of V
      (fun b s => linproc_centLift_inner_one (mvproj_coord_covStat h b) s) a t
  · rw [← linproc_inner_eq_integral]
    exact mvproj_err_uncorr V a b (by omega)
  · rw [← linproc_norm_sq_eq_integral]
    have h1 := mvproj_err_norm_le V a t
    have h2 : ‖V a t‖ ^ 2 = autocov P (fun s ω => Y s ω a) 0 := by
      rw [← real_inner_self_eq_norm_sq, linproc_gram (mvproj_coord_covStat h a), sub_self]
    rw [← h2]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-! ### Definition 15.1 -/

/-- Hansen, **Definition 15.1** (p. 513): `e_t ∈ ℝ^ι` is multivariate white noise with
covariance matrix `Σ` if `E e_t = 0`, `E e_te_t' = Σ < ∞` and `E e_te_{t−ℓ}' = 0` for
`ℓ ≠ 0`. -/
def IsMultWhiteNoise [Fintype ι] (P : Measure Ω) (e : ℤ → Ω → EuclideanSpace ℝ ι)
    (Sg : Matrix ι ι ℝ) : Prop :=
  (∀ t, MemLp (e t) 2 P) ∧ (∀ t a, ∫ ω, e t ω a ∂P = 0) ∧
    (∀ t a b, ∫ ω, e t ω a * e t ω b ∂P = Sg a b) ∧
    ∀ t (ℓ : ℤ), ℓ ≠ 0 → ∀ a b, ∫ ω, e t ω a * e (t - ℓ) ω b ∂P = 0

omit [IsProbabilityMeasure P] in
/-- The cross covariances of multivariate white noise: `Cov(e_{a,s}, e_{b,r}) = Σ_{ab}` if
`s = r` and `0` otherwise. -/
theorem mwn_cov [Fintype ι] {e : ℤ → Ω → EuclideanSpace ℝ ι} {Sg : Matrix ι ι ℝ}
    (h : IsMultWhiteNoise P e Sg) (s r : ℤ) (a b : ι) :
    cov[fun ω => e s ω a, fun ω => e r ω b; P] = if s = r then Sg a b else 0 := by
  have hc : cov[fun ω => e s ω a, fun ω => e r ω b; P] = ∫ ω, e s ω a * e r ω b ∂P := by
    simp [covariance, h.2.1]
  rw [hc]
  split_ifs with hsr
  · rw [hsr, h.2.2.1]
  · have := h.2.2.2 s (s - r) (sub_ne_zero.2 hsr) a b
    rwa [sub_sub_cancel] at this

/-- Multivariate white noise (Definition 15.1) is F5's vector white noise (Hayashi (6.3.1)) with
`Γ_0 = Σ`, so F5's vector MA(∞) results (`eq_6_3_4`, `var_stationary`) apply to it. -/
theorem mwn_isVecWhiteNoise [Fintype ι] {e : ℤ → Ω → EuclideanSpace ℝ ι} {Sg : Matrix ι ι ℝ}
    (h : IsMultWhiteNoise P e Sg) : IsVecWhiteNoise P e ∧ autocovMat P e 0 = Sg := by
  have hcm : ∀ s r a b, crossCov P (e s) (e r) a b = if s = r then Sg a b else 0 :=
    fun s r a b => by simp only [crossCov, Matrix.of_apply, mwn_cov h]
  have hint : ∀ t, ∫ ω, e t ω ∂P = 0 := fun t => by
    ext a
    rw [clt_integral_euclidean_apply ((h.1 t).integrable one_le_two) a, h.2.1]
    simp
  refine ⟨⟨⟨h.1, fun t => by rw [hint t, hint 0], fun t j => ?_⟩, h.2.1, fun j hj => ?_⟩, ?_⟩
  · ext a b
    rw [hcm, hcm]
    by_cases hj : j = 0
    · subst hj
      simp only [add_zero]
    · split_ifs <;> first | rfl | (exfalso; omega)
  · ext a b
    rw [autocovMat, hcm]
    simp [hj]
  · ext a b
    rw [autocovMat, hcm]
    simp

/-- Non-vacuity of Definition 15.1: `e_t = u_t v` for a scalar white noise `u_t` with variance
`σ²` and `v ∈ ℝ^ι` is multivariate white noise with `Σ = σ²vv'` (e.g. Gaussian i.i.d. `u_t`,
F5's `as_gaussian_whiteNoise`). -/
theorem mwn_instance [Fintype ι] {u : ℤ → Ω → ℝ} (hu : IsWhiteNoise P u)
    (v : EuclideanSpace ℝ ι) :
    IsMultWhiteNoise P (fun t ω => u t ω • v)
      (Matrix.of fun a b => (∫ ω, u 0 ω ^ 2 ∂P) * (v a * v b)) := by
  have hm : ∀ t, ∫ ω, u t ω ∂P = 0 := hu.2.1
  have hsq : ∀ s r, ∫ ω, u s ω * u r ω ∂P = cov[u s, u r; P] := fun s r => by
    simp [covariance, hm]
  have hv : ∀ s r, cov[u s, u r; P] = if s = r then ∫ ω, u 0 ω ^ 2 ∂P else 0 := by
    intro s r
    have hcs : cov[u s, u r; P] = autocov P u (s - r) := by
      have := hu.1.2.2 r (s - r)
      rw [add_sub_cancel] at this
      rw [this]
      rfl
    rw [hcs]
    split_ifs with hsr
    · rw [hsr, sub_self, autocov, ← hsq]
      simp [sq]
    · exact hu.2.2 _ (sub_ne_zero.2 hsr)
  refine ⟨fun t => (hu.1.1 t).smul (memLp_const v) (p := 2) (q := ⊤), fun t a => ?_,
    fun t a b => ?_, fun t ℓ hℓ a b => ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [integral_mul_const, hm, zero_mul]
  · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.of_apply]
    have e1 : (fun ω => u t ω * v a * (u t ω * v b)) = fun ω => (u t ω * u t ω) * (v a * v b) :=
      funext fun ω => by ring
    rw [e1, integral_mul_const, hsq, hv]
    simp
  · simp only [PiLp.smul_apply, smul_eq_mul]
    have e1 : (fun ω => u t ω * v a * (u (t - ℓ) ω * v b)) =
        fun ω => (u t ω * u (t - ℓ) ω) * (v a * v b) := funext fun ω => by ring
    rw [e1, integral_mul_const, hsq, hv]
    simp [show t ≠ t - ℓ by omega]

end Hansen.MultivariateTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Vector moving averages, the MA/AR recursion and impulse responses (Hansen §§15.4–15.5,
pp. 514–517)

Bruce E. Hansen, *Econometrics* (2022), §§15.4–15.5.

* Hansen, **Theorem 15.4** (p. 514) (`theorem_15_4`): if `e_t ∈ ℝ^ι` is strictly stationary,
  ergodic, `E‖e_t‖ < ∞` and `Σ_ℓ ‖Θ_ℓ‖ < ∞` (entrywise absolute summability), then
  `Y_t = Σ_ℓ Θ_ℓ e_{t−ℓ}` converges absolutely almost surely and is strictly stationary and
  ergodic. The process `vlinProc` is a measurable function of the past path, so this is F5's
  `theorem_14_5` (Hansen's Theorem 14.5 for any state space); the convergence is F5's
  `theorem_14_3` coordinate by coordinate.
* Hansen, **Theorem 15.5** (p. 515) for a general (VAR(∞)) lag polynomial
  `A(z) = I − Σ_{ℓ≥1} A_ℓz^ℓ`: the coefficients `maCoef A` defined by `Θ_0 = I`,
  `Θ_j = Σ_{ℓ=1}^j A_ℓΘ_{j−ℓ}` (`theorem_15_5`) satisfy `A(z)Θ(z) = I` and `Θ(z)A(z) = I` as
  formal power series with matrix coefficients (`ma_mul_left`, `ma_mul_right`), i.e.
  `Θ(z) = A(z)⁻¹` (two-sided), so also `Θ_j = Σ_{ℓ=1}^j Θ_{j−ℓ}A_ℓ` (`ma_coef_succ_right`). For
  a VAR(p) they are F5's `varPsi` (`ma_coef_eq_varPsi`). The worked illustration on p. 515
  prints `Θ_3 = A_1Θ_2 + A_2Θ_2 + A_2Θ_0`; the correct value is `ma_coef_three`, and the printed
  one is refuted by `ma_coef_three_printed_false` (F5's correction 27).
* §15.5 impulse responses: the projection `P_t[Y_{t+h}] = μ + Σ_{ℓ≥0} Θ_{h+ℓ}e_{t−ℓ}`
  (`irf_projection`, the reindexing on p. 516), the forecast-error split
  `Y_{t+h} = P_t[Y_{t+h}] + Σ_{ℓ<h} Θ_ℓe_{t+h−ℓ}` (`irf_forecast_split`), and
  `IRF(h) = ∂P_t[Y_{t+h}]/∂e_t' = Θ_h` (`irf_eq_theta`: changing `e_t` by `v` changes the
  projection by `Θ_h v`). The cumulative response `CIRF(h) = Σ_{ℓ=0}^h Θ_ℓ` and the long-run
  matrix `C = Σ_{ℓ≥0} Θ_ℓ = A(1)⁻¹` for a stable VAR(p) (`cirf_tendsto_longRun`, from F5's
  `varhac_psi_sum_mul`).

**Correction (p. 516, also p. 538).** Hansen writes `CIRF(h) = Σ_{ℓ=1}^h Θ_ℓ` and
`C = Σ_{ℓ=1}^∞ Θ_ℓ = Θ(1) = A(1)⁻¹`. Since `Θ(1) = Σ_{ℓ≥0} Θ_ℓ` with `Θ_0 = I`, the sums must
start at `ℓ = 0` (the response of `Y_t` itself to `e_t` is `Θ_0 = I`); with `ℓ = 1` the sum is
`A(1)⁻¹ − I` (`longRun_from_one`), which differs from `A(1)⁻¹` (`longRun_from_one_ne`). The
levels interpretation of the cumulative response for a VAR in differences (p. 516) also needs
`ℓ = 0` (`cirf_levels`).
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
  Econometrics.Asymptotics
open scoped Matrix

variable {ι : Type*} [Fintype ι]

/-! ### Theorem 15.4 -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, (15.3)/(Theorem 15.4), p. 514: the vector linear process `Y_t = Σ_ℓ Θ_ℓ e_{t−ℓ}`,
defined pathwise coordinate by coordinate (`Y_{a,t} = Σ_b Σ_ℓ Θ_{ℓ,ab} e_{b,t−ℓ}` with F5's
pathwise series `asFilt`). -/
noncomputable def vlinProc (Θ : ℕ → Matrix ι ι ℝ) (e : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ)
    (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun a => ∑ b, asFilt (fun ℓ => Θ ℓ a b) (fun s ω => e s ω b) t ω

/-- The map of the past path defining `vlinProc`. -/
noncomputable def vlinMap (Θ : ℕ → Matrix ι ι ℝ) (z : ℕ → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun a => ∑ b, ∑' ℓ, Θ ℓ a b * z ℓ b

/-- The map of the past path defining `vlinProc` is measurable. -/
theorem vlin_measurable_map (Θ : ℕ → Matrix ι ι ℝ) : Measurable (vlinMap Θ) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun a => ?_)
  refine Finset.measurable_sum _ fun b _ => ?_
  have hb : Measurable fun z : ℕ → EuclideanSpace ℝ ι => fun ℓ => z ℓ b :=
    measurable_pi_iff.2 fun ℓ => (covstat_measurable_coord b).comp (measurable_pi_apply ℓ)
  exact (as_measurable_coeff fun ℓ => Θ ℓ a b).comp hb

omit [MeasurableSpace Ω] in
/-- `vlinProc` is the function `vlinMap` of the past path. -/
theorem vlin_eq_map (Θ : ℕ → Matrix ι ι ℝ) (e : ℤ → Ω → EuclideanSpace ℝ ι) :
    vlinProc Θ e = fun t ω => vlinMap Θ (pastPath (procPath e ω) t) := rfl

/-- Hansen, **Theorem 15.4** (p. 514): if `e_t ∈ ℝ^ι` is strictly stationary, ergodic,
`E‖e_t‖ < ∞` and the coefficient matrices are absolutely summable, then
`Y_t = Σ_{ℓ≥0} Θ_ℓ e_{t−ℓ}` converges absolutely almost surely and is strictly stationary and
ergodic. -/
theorem theorem_15_4 {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → EuclideanSpace ℝ ι}
    (he : ∀ t, Measurable (e t)) (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hint : Integrable (e 0) P) {Θ : ℕ → Matrix ι ι ℝ}
    (hΘ : ∀ a b, Summable fun ℓ => |Θ ℓ a b|) :
    (∀ t, ∀ᵐ ω ∂P, ∀ a b, Summable fun ℓ : ℕ => |Θ ℓ a b * e (t - ℓ) ω b|) ∧
      IsStrictlyStationary P (vlinProc Θ e) ∧ IsErgodicProc P (vlinProc Θ e) := by
  refine ⟨fun t => ?_, ?_⟩
  · rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro b
    have hc : ∀ s, Measurable fun ω => e s ω b := fun s =>
      (covstat_measurable_coord b).comp (he s)
    have hsc := stat_comp he hst (covstat_measurable_coord b)
    have hic : Integrable (fun ω => e 0 ω b) P :=
      (EuclideanSpace.proj (𝕜 := ℝ) b).integrable_comp hint
    exact (theorem_14_3 hc hsc hic (hΘ a b)).1 t
  · rw [vlin_eq_map]
    exact theorem_14_5 he hst herg (vlin_measurable_map Θ)

/-! ### Theorem 15.5: the MA/AR recursion -/

variable [DecidableEq ι]

/-- Hansen, **Theorem 15.5** (p. 515): the moving-average coefficients of `A(z)⁻¹`,
`A(z) = I − Σ_{ℓ≥1} A_ℓz^ℓ`: `Θ_0 = I`, `Θ_{j+1} = Σ_{ℓ=0}^{j} A_{ℓ+1}Θ_{j−ℓ}`. -/
noncomputable def maCoef (A : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | j + 1 => ∑ ℓ ∈ Finset.range (j + 1), A (ℓ + 1) * maCoef A (j - ℓ)

/-- The coefficients of the left inverse: `Θ'_0 = I`, `Θ'_{j+1} = Σ_ℓ Θ'_{j−ℓ}A_{ℓ+1}`. -/
noncomputable def maCoefL (A : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | j + 1 => ∑ ℓ ∈ Finset.range (j + 1), maCoefL A (j - ℓ) * A (ℓ + 1)

/-- The lag polynomial `A(z) = I − Σ_{ℓ≥1} A_ℓz^ℓ` as a formal power series. -/
noncomputable def arPoly (A : ℕ → Matrix ι ι ℝ) : PowerSeries (Matrix ι ι ℝ) :=
  PowerSeries.mk fun ℓ => if ℓ = 0 then 1 else -A ℓ

/-- Hansen, **Theorem 15.5** (p. 515): `Θ_0 = I` and `Θ_j = Σ_{ℓ=1}^j A_ℓΘ_{j−ℓ}` for `j ≥ 1`. -/
theorem theorem_15_5 (A : ℕ → Matrix ι ι ℝ) :
    maCoef A 0 = 1 ∧ ∀ j, 1 ≤ j →
      maCoef A j = ∑ ℓ ∈ Finset.Ico 1 (j + 1), A ℓ * maCoef A (j - ℓ) := by
  refine ⟨by rw [maCoef], fun j hj => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [maCoef, Finset.sum_Ico_eq_sum_range, show k + 1 + 1 - 1 = k + 1 by omega]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [add_comm 1 ℓ, show k + 1 - (ℓ + 1) = k - ℓ by omega]

/-- The coefficient `j` of a product of two power series, as a sum over the first index. -/
theorem ma_coeff_mul_range (f g : PowerSeries (Matrix ι ι ℝ)) (j : ℕ) :
    PowerSeries.coeff j (f * g) =
      ∑ i ∈ Finset.range (j + 1), PowerSeries.coeff i f * PowerSeries.coeff (j - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => PowerSeries.coeff i f * PowerSeries.coeff k g) j

/-- The coefficient `j` of a product of two power series, as a sum over the second index. -/
theorem ma_coeff_mul_range' (f g : PowerSeries (Matrix ι ι ℝ)) (j : ℕ) :
    PowerSeries.coeff j (f * g) =
      ∑ i ∈ Finset.range (j + 1), PowerSeries.coeff (j - i) f * PowerSeries.coeff i g := by
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => PowerSeries.coeff k f * PowerSeries.coeff i g) j

/-- Hansen, p. 515: `A(z)Θ(z) = I` as formal power series. -/
theorem ma_mul_left (A : ℕ → Matrix ι ι ℝ) :
    arPoly A * PowerSeries.mk (maCoef A) = 1 := by
  ext1 j
  rw [ma_coeff_mul_range, PowerSeries.coeff_one]
  rcases j with _ | k
  · simp [arPoly, maCoef]
  · rw [Finset.sum_range_succ']
    simp only [arPoly, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, neg_mul, Finset.sum_neg_distrib, Nat.sub_zero, one_mul]
    have e : ∀ i ∈ Finset.range (k + 1), A (i + 1) * maCoef A (k + 1 - (i + 1)) =
        A (i + 1) * maCoef A (k - i) := fun i _ => by
      rw [show k + 1 - (i + 1) = k - i by omega]
    rw [Finset.sum_congr rfl e, maCoef]
    abel

/-- `Θ'(z)A(z) = I` for the left recursion. -/
theorem ma_mul_left_inv (A : ℕ → Matrix ι ι ℝ) :
    PowerSeries.mk (maCoefL A) * arPoly A = 1 := by
  ext1 j
  rw [ma_coeff_mul_range', PowerSeries.coeff_one]
  rcases j with _ | k
  · simp [arPoly, maCoefL]
  · rw [Finset.sum_range_succ']
    simp only [arPoly, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, mul_neg, Finset.sum_neg_distrib, Nat.sub_zero, mul_one]
    have e : ∀ i ∈ Finset.range (k + 1), maCoefL A (k + 1 - (i + 1)) * A (i + 1) =
        maCoefL A (k - i) * A (i + 1) := fun i _ => by
      rw [show k + 1 - (i + 1) = k - i by omega]
    rw [Finset.sum_congr rfl e, maCoefL]
    abel

/-- The left and right recursions give the same coefficients: `A(z)⁻¹` is two-sided. -/
theorem ma_coefL_eq (A : ℕ → Matrix ι ι ℝ) : maCoefL A = maCoef A := by
  have h : PowerSeries.mk (maCoefL A) = PowerSeries.mk (maCoef A) := by
    calc PowerSeries.mk (maCoefL A) = PowerSeries.mk (maCoefL A) *
          (arPoly A * PowerSeries.mk (maCoef A)) := by rw [ma_mul_left, mul_one]
      _ = (PowerSeries.mk (maCoefL A) * arPoly A) * PowerSeries.mk (maCoef A) := by
          rw [mul_assoc]
      _ = PowerSeries.mk (maCoef A) := by rw [ma_mul_left_inv, one_mul]
  funext j
  have := congrArg (PowerSeries.coeff j) h
  simpa using this

/-- Hansen, p. 515: `Θ(z) = A(z)⁻¹` is also a right inverse, `Θ(z)A(z) = I`. -/
theorem ma_mul_right (A : ℕ → Matrix ι ι ℝ) :
    PowerSeries.mk (maCoef A) * arPoly A = 1 := by
  rw [← ma_coefL_eq]
  exact ma_mul_left_inv A

/-- The recursion in the other order, `Θ_{j+1} = Σ_{ℓ=0}^j Θ_{j−ℓ}A_{ℓ+1}` (from
`Θ(z)A(z) = I`). -/
theorem ma_coef_succ_right (A : ℕ → Matrix ι ι ℝ) (j : ℕ) :
    maCoef A (j + 1) = ∑ ℓ ∈ Finset.range (j + 1), maCoef A (j - ℓ) * A (ℓ + 1) := by
  rw [← ma_coefL_eq, maCoefL]

/-- The VAR(p) lag coefficients (`p = q + 1`): `A_ℓ = Φ_ℓ` for `ℓ ≤ p` and `0` beyond. -/
noncomputable def varLag (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (ℓ : ℕ) : Matrix ι ι ℝ :=
  if ℓ ≤ q + 1 then Φ ℓ else 0

/-- For a VAR(p) the coefficients of Theorem 15.5 are F5's companion-form MA coefficients
`varPsi` (the top-left block of `F^j`). -/
theorem ma_coef_eq_varPsi (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (j : ℕ) :
    maCoef (varLag q Φ) j = varPsi q Φ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | k
    · rw [maCoef, var_psi_zero]
    · rw [maCoef, var_psi_succ]
      have hext : ∀ (N n : ℕ) (f : ℕ → Matrix ι ι ℝ), N ≤ n → (∀ i, N ≤ i → f i = 0) →
          ∑ i ∈ Finset.range N, f i = ∑ i ∈ Finset.range n, f i := fun N n f hNn hf =>
        Finset.sum_subset (Finset.range_subset_range.2 hNn) fun i hi hni => hf i (by
          simp only [Finset.mem_range, not_lt] at hni; exact hni)
      set g : ℕ → Matrix ι ι ℝ := fun i =>
        if i ≤ q ∧ i ≤ k then Φ (i + 1) * varPsi q Φ (k - i) else 0 with hg
      have h1 : ∑ ℓ ∈ Finset.range (k + 1), varLag q Φ (ℓ + 1) * maCoef (varLag q Φ) (k - ℓ) =
          ∑ i ∈ Finset.range (k + 1), g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [ih (k - i) (by omega), hg, varLag]
        by_cases hq : i ≤ q
        · simp [hq, show i ≤ k by omega, show i + 1 ≤ q + 1 by omega]
        · simp [hq, show ¬ i + 1 ≤ q + 1 by omega]
      have h2 : ∑ i ∈ Finset.range (q + 1),
          (if i ≤ k then Φ (i + 1) * varPsi q Φ (k - i) else 0) =
          ∑ i ∈ Finset.range (q + 1), g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp only [hg, show i ≤ q by omega, true_and]
      rw [h1, h2, hext (k + 1) (q + k + 2) g (by omega) (fun i hi => by simp [hg]; omega),
        hext (q + 1) (q + k + 2) g (by omega) (fun i hi => by simp [hg]; omega)]

/-- Hansen, p. 515, the third coefficient: `Θ_3 = A_1Θ_2 + A_2Θ_1 + A_3Θ_0`. -/
theorem ma_coef_three (A : ℕ → Matrix ι ι ℝ) :
    maCoef A 3 = A 1 * maCoef A 2 + A 2 * maCoef A 1 + A 3 * maCoef A 0 := by
  conv_lhs => rw [maCoef]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

/-- Hansen prints `Θ_3 = A_1Θ_2 + A_2Θ_2 + A_2Θ_0` (p. 515); this is false: for `m = 1`,
`A_1 = A_2 = 0`, `A_3 = 1` the printed expression is `0` but `Θ_3 = 1`. -/
theorem ma_coef_three_printed_false : ∃ A : ℕ → Matrix (Fin 1) (Fin 1) ℝ,
    maCoef A 3 ≠ A 1 * maCoef A 2 + A 2 * maCoef A 2 + A 2 * maCoef A 0 := by
  refine ⟨fun ℓ => if ℓ = 3 then 1 else 0, fun h => ?_⟩
  have h3 := ma_coef_three (fun ℓ : ℕ => if ℓ = 3 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0)
  have hm : maCoef (fun ℓ : ℕ => if ℓ = 3 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0) 0 = 1 := by
    rw [maCoef]
  rw [h3, hm] at h
  have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) h
  simp at this

/-! ### Impulse responses (§15.5) -/

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]

omit [Fintype ι] [DecidableEq ι] in
/-- Changing one term of a summable series by `w` changes the sum by `w`. -/
theorem irf_tsum_change {f f' : ℕ → V} (hf : Summable f) (k : ℕ) (w : V)
    (hk : f' k = f k + w) (hne : ∀ ℓ, ℓ ≠ k → f' ℓ = f ℓ) :
    Summable f' ∧ ∑' ℓ, f' ℓ - ∑' ℓ, f ℓ = w := by
  have e : f' = fun ℓ => f ℓ + if ℓ = k then w else 0 := by
    funext ℓ
    by_cases h : ℓ = k
    · subst h
      simp [hk]
    · simp [hne ℓ h, h]
  have hs : Summable fun ℓ => if ℓ = k then w else 0 :=
    summable_of_ne_finset_zero (s := {k}) fun ℓ hℓ => by
      simp only [Finset.mem_singleton] at hℓ
      simp [hℓ]
  rw [e]
  refine ⟨hf.add hs, ?_⟩
  rw [hf.tsum_add hs]
  simp

/-- Hansen, p. 516: the projection `P_t[Y_{t+h}] = μ + Σ_{ℓ≥0} Θ_{h+ℓ}e_{t−ℓ}` of the Wold
representation, for a path of innovations `e`. -/
noncomputable def maForecast (Θ : ℕ → Matrix ι ι ℝ) (μ : ι → ℝ) (e : ℤ → ι → ℝ) (h : ℕ)
    (t : ℤ) : ι → ℝ :=
  μ + ∑' ℓ : ℕ, Θ (h + ℓ) *ᵥ e (t - ℓ)

omit [DecidableEq ι] in
/-- Hansen, p. 516, the forecast split: `Σ_{ℓ≥0} Θ_ℓe_{t+h−ℓ} = Σ_{ℓ<h} Θ_ℓe_{t+h−ℓ} +
Σ_{ℓ≥0} Θ_{h+ℓ}e_{t−ℓ}`, so `Y_{t+h} = P_t[Y_{t+h}] + Σ_{ℓ<h} Θ_ℓe_{t+h−ℓ}` and the
projection is `Σ_{ℓ≥h} Θ_ℓe_{t+h−ℓ}` reindexed (`irf_projection`). -/
theorem irf_forecast_split {Θ : ℕ → Matrix ι ι ℝ} (μ : ι → ℝ) {e : ℤ → ι → ℝ} (t : ℤ) (h : ℕ)
    (hS : Summable fun ℓ : ℕ => Θ ℓ *ᵥ e (t + h - ℓ)) :
    μ + ∑' ℓ : ℕ, Θ ℓ *ᵥ e (t + h - ℓ) =
      maForecast Θ μ e h t + ∑ ℓ ∈ Finset.range h, Θ ℓ *ᵥ e (t + h - ℓ) := by
  rw [maForecast, ← hS.sum_add_tsum_nat_add h]
  have e1 : (fun ℓ : ℕ => Θ (ℓ + h) *ᵥ e (t + h - ((ℓ + h : ℕ) : ℤ))) =
      fun ℓ : ℕ => Θ (h + ℓ) *ᵥ e (t - ℓ) := by
    funext ℓ
    rw [add_comm ℓ h]
    congr 2
    push_cast
    ring
  rw [e1]
  abel

omit [DecidableEq ι] in
/-- Hansen, p. 516: `P_t[Y_{t+h}] = μ + Σ_{ℓ=h}^∞ Θ_ℓe_{t+h−ℓ} = μ + Σ_{ℓ=0}^∞ Θ_{h+ℓ}e_{t−ℓ}`. -/
theorem irf_projection (Θ : ℕ → Matrix ι ι ℝ) (μ : ι → ℝ) (e : ℤ → ι → ℝ) (t : ℤ) (h : ℕ) :
    μ + ∑' ℓ : ℕ, Θ (ℓ + h) *ᵥ e (t + h - ((ℓ + h : ℕ) : ℤ)) = maForecast Θ μ e h t := by
  rw [maForecast]
  congr 1
  refine tsum_congr fun ℓ => ?_
  rw [add_comm ℓ h]
  congr 2
  push_cast
  ring

omit [DecidableEq ι] in
/-- Hansen, p. 516, **`IRF(h) = Θ_h`**: `∂P_t[Y_{t+h}]/∂e_t' = Θ_h`. Changing the innovation
`e_t` by `v` (all other innovations fixed) changes the projection `P_t[Y_{t+h}]` by exactly
`Θ_hv`; the response is linear and symmetric in `v` (p. 516). -/
theorem irf_eq_theta {Θ : ℕ → Matrix ι ι ℝ} (μ : ι → ℝ) {e : ℤ → ι → ℝ} (t : ℤ) (h : ℕ)
    (hS : Summable fun ℓ : ℕ => Θ (h + ℓ) *ᵥ e (t - ℓ)) (v : ι → ℝ) :
    maForecast Θ μ (Function.update e t (e t + v)) h t - maForecast Θ μ e h t = Θ h *ᵥ v := by
  have hc := irf_tsum_change hS 0 (Θ h *ᵥ v)
    (f' := fun ℓ : ℕ => Θ (h + ℓ) *ᵥ Function.update e t (e t + v) (t - ℓ))
    (by simp [Matrix.mulVec_add]) (fun ℓ hℓ => by
      have : t - (ℓ : ℤ) ≠ t := by omega
      simp [Function.update_of_ne this])
  rw [maForecast, maForecast, add_sub_add_left_eq_sub]
  exact hc.2

/-- Hansen, p. 516 (corrected): the cumulative impulse response
`CIRF(h) = Σ_{ℓ=0}^h ∂P_t[Y_{t+ℓ}]/∂e_t' = Σ_{ℓ=0}^h Θ_ℓ`. -/
noncomputable def cirf (Θ : ℕ → Matrix ι ι ℝ) (h : ℕ) : Matrix ι ι ℝ :=
  ∑ ℓ ∈ Finset.range (h + 1), Θ ℓ

omit [Fintype ι] [DecidableEq ι] in
/-- Hansen, p. 516, levels and differences: `Y_{t+h} − Y_{t−1} = Σ_{k=0}^h ΔY_{t+k}`, so the
response of the level `Y_{t+h}` to `e_t` is the cumulative response of `ΔY` from `k = 0`. -/
theorem cirf_levels (Y : ℤ → ι → ℝ) (t : ℤ) (h : ℕ) :
    Y (t + h) - Y (t - 1) = ∑ k ∈ Finset.range (h + 1), (Y (t + k) - Y (t + k - 1)) := by
  have := Finset.sum_range_sub (fun k : ℕ => Y (t + k - 1)) (h + 1)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at this
  have e1 : ∀ k : ℕ, Y (t + (k + 1) - 1) = Y (t + k) := fun k => by
    congr 1
    ring
  simp only [e1] at this
  rw [this, add_zero]

omit [DecidableEq ι] in
/-- The response of `Σ_{k=0}^h ΔY_{t+k}` to `e_t`, when `ΔY_s = Σ_ℓ Θ_ℓe_{s−ℓ}`, is
`CIRF(h) = Σ_{ℓ=0}^h Θ_ℓ` (Hansen p. 516, corrected; with the sum from `ℓ = 1` it would miss the
impact response `Θ_0`). -/
theorem cirf_response {Θ : ℕ → Matrix ι ι ℝ} {e : ℤ → ι → ℝ} (t : ℤ) (h : ℕ)
    (hS : ∀ s : ℤ, Summable fun ℓ : ℕ => Θ ℓ *ᵥ e (s - ℓ)) (v : ι → ℝ) :
    ∑ k ∈ Finset.range (h + 1), ∑' ℓ : ℕ, Θ ℓ *ᵥ Function.update e t (e t + v) (t + k - ℓ) -
      ∑ k ∈ Finset.range (h + 1), ∑' ℓ : ℕ, Θ ℓ *ᵥ e (t + k - ℓ) = cirf Θ h *ᵥ v := by
  rw [← Finset.sum_sub_distrib, cirf, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc := irf_tsum_change (hS (t + k)) k (Θ k *ᵥ v)
    (f' := fun ℓ : ℕ => Θ ℓ *ᵥ Function.update e t (e t + v) (t + k - ℓ))
    (by simp [Matrix.mulVec_add]) (fun ℓ hℓ => by
      have : t + (k : ℤ) - ℓ ≠ t := by omega
      simp [Function.update_of_ne this])
  exact hc.2

/-- Hansen, p. 516 (corrected): for a VAR(p) with stable companion matrix the cumulative
responses converge to the long-run matrix `C = Σ_{ℓ≥0} Θ_ℓ = Θ(1) = A(1)⁻¹`,
`A(1) = I − Σ_{i=1}^p Φ_i` (F5's `varhac_psi_sum_mul`). -/
theorem cirf_tendsto_longRun {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hst : LS.TimeSeries.lss_IsStable (varCompanion q Φ)) :
    Tendsto (cirf (varPsi q Φ)) atTop
      (𝓝 (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1))⁻¹) := by
  have hΨ : ∀ a b, Summable fun j => |varPsi q Φ j a b| := fun a b =>
    (var_psi_summable hst a b).choose_spec.choose_spec.2.2.2
  rw [(varhac_psi_sum_mul hΨ).2]
  have h := (varhac_psi_summable hΨ).hasSum.tendsto_sum_nat
  exact h.comp (tendsto_add_atTop_nat 1)

/-- Hansen prints `C = Σ_{ℓ=1}^∞ Θ_ℓ` (pp. 516, 538); this sum is `A(1)⁻¹ − I`. -/
theorem longRun_from_one {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hst : LS.TimeSeries.lss_IsStable (varCompanion q Φ)) :
    ∑' ℓ : ℕ, varPsi q Φ (ℓ + 1) = (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1))⁻¹ - 1 := by
  have hΨ : ∀ a b, Summable fun j => |varPsi q Φ j a b| := fun a b =>
    (var_psi_summable hst a b).choose_spec.choose_spec.2.2.2
  rw [(varhac_psi_sum_mul hΨ).2, (varhac_psi_summable hΨ).tsum_eq_zero_add, var_psi_zero]
  abel

/-- The printed long-run sum from `ℓ = 1` is not `A(1)⁻¹` (for `m ≥ 1`), e.g. for any stable
VAR (F5's `var_stable_zero` is one). -/
theorem longRun_from_one_ne [Nonempty ι] {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hst : LS.TimeSeries.lss_IsStable (varCompanion q Φ)) :
    ∑' ℓ : ℕ, varPsi q Φ (ℓ + 1) ≠ (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1))⁻¹ := by
  rw [longRun_from_one hst]
  intro h
  have h1 : (1 : Matrix ι ι ℝ) = 0 := by
    have := congrArg (fun M => (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1))⁻¹ - M) h
    simpa using this.symm
  obtain ⟨a⟩ := ‹Nonempty ι›
  have := congrArg (fun M : Matrix ι ι ℝ => M a a) h1
  simp at this

end Hansen.MultivariateTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# VAR(1) and VAR(p) stationarity (Hansen §§15.6–15.7, p. 517, and §15.31, p. 544)

Bruce E. Hansen, *Econometrics* (2022), Theorems 15.6 and 15.7.

* Roots and eigenvalues: if `μ ∈ ℂ` is an eigenvalue of the companion matrix `F` of
  `A(z) = I − A_1z − ⋯ − A_pz^p` then `det(μ^pI − μ^{p−1}A_1 − ⋯ − A_p) = 0`
  (`var_companion_eigen`, by reading the eigenvector equation block by block), so for `μ ≠ 0`,
  `r = 1/μ` is a root of `det A(z)`. Hence if all roots of `det A(z)` lie outside the unit circle,
  the companion matrix is stable (`var_stable_of_roots`): Hansen's determinantal condition implies
  the companion-eigenvalue condition used by F5 (`var_psi_summable`, `var_stationary`).
* The pathwise solution: the MA(∞) `Y_t = μ + Σ_ℓ Θ_ℓe_{t−ℓ}` with `Θ_ℓ` the VAR(p) coefficients
  (F5's `varPsi`) and `μ = A(1)⁻¹a_0` solves `Y_t = a_0 + A_1Y_{t−1} + ⋯ + A_pY_{t−p} + e_t`
  wherever the series converge absolutely (`var_ma_solves`, deterministic).
* Hansen, **Theorem 15.7** (`theorem_15_7`): if `e_t` is strictly stationary, ergodic,
  `E‖e_t‖ < ∞`, and all roots of `det A(z)` satisfy `|r| > 1`, then `Y_t = μ + Σ_ℓ Θ_ℓe_{t−ℓ}`
  converges absolutely a.s., is strictly stationary and ergodic (Theorem 15.4) and solves the
  VAR(p) almost surely.
* Hansen, **Theorem 15.6** (`theorem_15_6`): the VAR(1) case, with the hypothesis that every
  eigenvalue of `A_1` has modulus below one (`var1_stable`), and `Θ_ℓ = A_1^ℓ` (`var1_psi`).

**Departure.** Hansen's proof of Theorem 15.6 (p. 544) goes through the Jordan form; the proof
here uses the geometric decay of the powers of a stable matrix (Miao's
`hasGeomDecay_of_isStableMatrix`, through F5's `var_psi_summable`) and Theorem 15.4, which covers
all Jordan block sizes at once (Hansen treats blocks of size two and says larger blocks are
"similar but more tedious"). In his displayed solution for a size-two block the coefficient of
`u_{2i,t−ℓ}` is printed `ℓλ_i^ℓ`; it is `ℓλ_i^{ℓ−1}`, the `(1,2)` entry of `J_i^ℓ` displayed just
above it (`docs/corrections.md`).
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
  Econometrics.Asymptotics
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Companion eigenvalues and the roots of `det A(z)` -/

/-- The rows below the first block of the companion matrix shift the stacked vector:
`(Fv)_{(i, a)} = v_{(i−1, a)}` for `i ≥ 1`. -/
theorem var_companion_row {q : ℕ} (Φ : ℕ → Matrix ι ι ℝ) (v : Fin (q + 1) × ι → ℂ)
    (i : Fin (q + 1)) (hi : (i : ℕ) ≠ 0) (a : ι) :
    ((varCompanion q Φ).map Complex.ofRealHom *ᵥ v) (i, a) =
      v (⟨(i : ℕ) - 1, by omega⟩, a) := by
  have hi' : i ≠ 0 := fun h => hi (by simp [h])
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin (q + 1))]
  · rw [Finset.sum_eq_single a]
    · simp [varCompanion, hi', show (i : ℕ) - 1 + 1 = i by omega]
    · intro c _ hc
      simp [varCompanion, hi', Ne.symm hc]
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun c _ => ?_
    have : ¬ ((k : ℕ) + 1 = i) := fun h => hk (Fin.ext (by simp only; omega))
    simp [varCompanion, hi', this]
  · simp

/-- The first block row of the companion matrix: `(Fv)_{(0, a)} = Σ_k Σ_c A_{k+1,ac}v_{(k, c)}`. -/
theorem var_companion_row_zero {q : ℕ} (Φ : ℕ → Matrix ι ι ℝ) (v : Fin (q + 1) × ι → ℂ)
    (a : ι) :
    ((varCompanion q Φ).map Complex.ofRealHom *ᵥ v) (0, a) =
      ∑ k : Fin (q + 1), ∑ c, (Φ ((k : ℕ) + 1) a c : ℂ) * v (k, c) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [varCompanion]

/-- If `μ` is an eigenvalue of the companion matrix of `A(z) = I − Σ_{k=1}^p A_kz^k`
(`p = q + 1`), then `det(μ^pI − Σ_{k=1}^p μ^{p−k}A_k) = 0`. -/
theorem var_companion_eigen {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((varCompanion q Φ).map Complex.ofRealHom)) μ) :
    (μ ^ (q + 1) • (1 : Matrix ι ι ℂ) - ∑ k ∈ Finset.range (q + 1),
      μ ^ (q - k) • (Φ (k + 1)).map Complex.ofRealHom).det = 0 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hev := hv.apply_eq_smul
  rw [Matrix.toLin'_apply] at hev
  have hrow : ∀ r, ((varCompanion q Φ).map Complex.ofRealHom *ᵥ v) r = μ * v r := fun r => by
    rw [hev]
    rfl
  set w : ι → ℂ := fun a => v (Fin.last q, a) with hw
  have hpow : ∀ n, n ≤ q → ∀ a, v (⟨q - n, by omega⟩, a) = μ ^ n * w a := by
    intro n
    induction n with
    | zero =>
      intro _ a
      simp [hw, Fin.last]
    | succ n ih =>
      intro hn a
      have h1 := var_companion_row Φ v ⟨q - n, by omega⟩ (by simp only; omega) a
      rw [hrow, ih (by omega) a] at h1
      have e : (⟨q - (n + 1), by omega⟩ : Fin (q + 1)) = ⟨(q - n) - 1, by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [e, ← h1, pow_succ]
      ring
  have hvk : ∀ (k : Fin (q + 1)) c, v (k, c) = μ ^ (q - k) * w c := by
    intro k c
    have := hpow (q - k) (by omega) c
    have e : (⟨q - (q - k), by omega⟩ : Fin (q + 1)) = k := Fin.ext (by simp only; omega)
    rwa [e] at this
  have hw0 : w ≠ 0 := by
    intro h0
    apply hv.2
    funext r
    rw [show r = (r.1, r.2) from rfl, hvk, show w r.2 = 0 from congrFun h0 r.2, mul_zero]
    rfl
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw0, ?_⟩
  funext a
  have h0 := var_companion_row_zero Φ v a
  rw [hrow] at h0
  simp only [hvk] at h0
  rw [Matrix.sub_mulVec, Matrix.sum_mulVec, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  have e1 : ∑ k ∈ Finset.range (q + 1),
      ((μ ^ (q - k) • (Φ (k + 1)).map Complex.ofRealHom) *ᵥ w) a =
      ∑ k : Fin (q + 1), ∑ c, (Φ ((k : ℕ) + 1) a c : ℂ) * (μ ^ (q - k) * w c) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ((μ ^ (q - k) •
      (Φ (k + 1)).map Complex.ofRealHom) *ᵥ w) a)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe]
    ring
  rw [e1, ← h0]
  simp only [Fin.val_zero, Nat.sub_zero, pow_succ]
  ring

/-- Hansen, **Theorem 15.7** (p. 517), the root condition: if every root `r ∈ ℂ` of
`det A(z) = det(I − A_1z − ⋯ − A_pz^p)` satisfies `|r| > 1`, then every eigenvalue of the
companion matrix has modulus below one. -/
theorem var_stable_of_roots {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hroots : ∀ r : ℂ, (1 - ∑ k ∈ Finset.range (q + 1),
      r ^ (k + 1) • (Φ (k + 1)).map Complex.ofRealHom).det = 0 → 1 < ‖r‖) :
    LS.TimeSeries.lss_IsStable (varCompanion q Φ) := by
  intro μ hμ
  by_cases h0 : μ = 0
  · rw [h0, norm_zero]
    exact zero_lt_one
  have hdet := var_companion_eigen hμ
  have hr : (1 - ∑ k ∈ Finset.range (q + 1),
      μ⁻¹ ^ (k + 1) • (Φ (k + 1)).map Complex.ofRealHom) =
      μ⁻¹ ^ (q + 1) • (μ ^ (q + 1) • (1 : Matrix ι ι ℂ) - ∑ k ∈ Finset.range (q + 1),
        μ ^ (q - k) • (Φ (k + 1)).map Complex.ofRealHom) := by
    rw [smul_sub, smul_smul, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [smul_smul]
    congr 1
    have e : μ⁻¹ ^ (q + 1) * μ ^ (q - k) = μ⁻¹ ^ (k + 1) := by
      rw [show q + 1 = (k + 1) + (q - k) by omega, pow_add μ⁻¹ (k + 1) (q - k), mul_assoc,
        ← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one]
    exact e.symm
  have hroot := hroots μ⁻¹ (by rw [hr, Matrix.det_smul, hdet, mul_zero])
  rw [norm_inv] at hroot
  have hpos : 0 < ‖μ‖ := norm_pos_iff.2 h0
  rw [lt_inv_comm₀ zero_lt_one hpos, inv_one] at hroot
  exact hroot

/-- Hansen, Theorem 15.6 (p. 517), the eigenvalue condition: if every eigenvalue of `A_1` has
modulus below one, the companion matrix of the VAR(1) is stable. -/
theorem var1_stable {A : Matrix ι ι ℝ} (hA : LS.TimeSeries.lss_IsStable A) :
    LS.TimeSeries.lss_IsStable (varCompanion 0 fun _ => A) := by
  intro μ hμ
  have hdet := var_companion_eigen hμ
  simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero,
    one_smul] at hdet
  obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine hA μ (Module.End.hasEigenvalue_of_hasEigenvector (x := w) ⟨?_, hw⟩)
  rw [Module.End.mem_genEigenspace_one, Matrix.toLin'_apply]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMw
  exact hMw.symm

/-! ### The MA(∞) solves the VAR -/

/-- The MA(∞) with the VAR(p) coefficients solves the VAR recursion, pathwise: if the series
`Σ_ℓ Θ_{ℓ,cb}x_{b,s−ℓ}` converge absolutely for all `s, c, b`, then
`Σ_b Σ_ℓ Θ_{ℓ,ab}x_{b,t−ℓ} = Σ_{i=0}^{q} Σ_c A_{i+1,ac} Σ_b Σ_ℓ Θ_{ℓ,cb}x_{b,t−1−i−ℓ} + x_{a,t}`
(the algebra behind "the MA(∞) is a solution", from `Θ_0 = I` and Theorem 15.5). -/
theorem var_ma_solves {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ} {x : ℤ → ι → ℝ}
    (hS : ∀ s c b, Summable fun ℓ : ℕ => |varPsi q Φ ℓ c b * x (s - ℓ) b|) (t : ℤ) (a : ι) :
    ∑ b, ∑' ℓ : ℕ, varPsi q Φ ℓ a b * x (t - ℓ) b =
      ∑ i ∈ Finset.range (q + 1), ∑ c, Φ (i + 1) a c *
        ∑ b, ∑' ℓ : ℕ, varPsi q Φ ℓ c b * x (t - 1 - i - ℓ) b + x t a := by
  set ψ := varPsi q Φ with hψ
  have hs : ∀ s c b, Summable fun ℓ : ℕ => ψ ℓ c b * x (s - ℓ) b := fun s c b =>
    (hS s c b).of_abs
  -- the shifted terms
  set T : ι → ℕ → ℕ → ℝ := fun b i ℓ =>
    if i ≤ ℓ then (Φ (i + 1) * ψ (ℓ - i)) a b * x (t - ((ℓ + 1 : ℕ) : ℤ)) b else 0 with hT
  have hTshift : ∀ b i ℓ', T b i (ℓ' + i) =
      ∑ c, Φ (i + 1) a c * (ψ ℓ' c b * x (t - 1 - i - ℓ') b) := by
    intro b i ℓ'
    simp only [hT, show i ≤ ℓ' + i by omega, ↓reduceIte, Nat.add_sub_cancel, Matrix.mul_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : t - ((ℓ' + i + 1 : ℕ) : ℤ) = t - 1 - i - ℓ' := by push_cast; ring
    rw [this]
    ring
  have hTs : ∀ b i, Summable (T b i) := by
    intro b i
    refine (summable_nat_add_iff i).1 ?_
    simp only [hTshift]
    exact summable_sum fun c _ => (hs (t - 1 - i) c b).mul_left _
  have hsucc : ∀ b ℓ, ψ (ℓ + 1) a b * x (t - ((ℓ + 1 : ℕ) : ℤ)) b =
      ∑ i ∈ Finset.range (q + 1), T b i ℓ := by
    intro b ℓ
    rw [hψ, var_psi_succ, Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hT]
    split_ifs <;> simp [hψ]
  have hb : ∀ b, ∑' ℓ : ℕ, ψ ℓ a b * x (t - ℓ) b =
      ψ 0 a b * x t b + ∑ i ∈ Finset.range (q + 1), ∑ c, Φ (i + 1) a c *
        ∑' ℓ : ℕ, ψ ℓ c b * x (t - 1 - i - ℓ) b := by
    intro b
    rw [(hs t a b).tsum_eq_zero_add]
    simp only [Nat.cast_zero, sub_zero]
    congr 1
    simp only [hsucc]
    rw [Summable.tsum_finsetSum fun i _ => hTs b i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (hTs b i).sum_add_tsum_nat_add i]
    have h0 : ∑ ℓ ∈ Finset.range i, T b i ℓ = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ => by
        rw [Finset.mem_range] at hℓ
        simp [hT, show ¬ i ≤ ℓ by omega]
    rw [h0, zero_add]
    simp only [hTshift]
    rw [Summable.tsum_finsetSum fun c _ => (hs (t - 1 - i) c b).mul_left _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [tsum_mul_left]
  simp only [hb]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ b, ψ 0 a b * x t b = x t a := by
    simp [hψ, var_psi_zero, Matrix.one_apply]
  rw [h1, add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]

/-- The mean of the stationary VAR(p) solution, `μ = A(1)⁻¹a_0 = Θ(1)a_0`. -/
noncomputable def varMean (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (a0 : ι → ℝ) : ι → ℝ :=
  (∑' j, varPsi q Φ j) *ᵥ a0

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The stationary VAR(p) solution `Y_t = μ + Σ_{ℓ≥0} Θ_ℓe_{t−ℓ}` (Hansen §15.7, pathwise). -/
noncomputable def varSol (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (a0 : ι → ℝ)
    (e : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (varMean q Φ a0) + vlinProc (varPsi q Φ) e t ω

/-- The stationary VAR(p) solution under companion stability: absolute convergence almost
surely, strict stationarity, ergodicity, and the VAR equation
`Y_t = a_0 + Σ_{i=1}^p A_iY_{t−i} + e_t` almost surely (Theorems 15.6–15.7 with the companion
condition). -/
theorem var_solution {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → EuclideanSpace ℝ ι}
    (he : ∀ t, Measurable (e t)) (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hint : Integrable (e 0) P) {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hstab : LS.TimeSeries.lss_IsStable (varCompanion q Φ)) (a0 : ι → ℝ) :
    (∀ t, ∀ᵐ ω ∂P, ∀ a b, Summable fun ℓ : ℕ => |varPsi q Φ ℓ a b * e (t - ℓ) ω b|) ∧
      IsStrictlyStationary P (varSol q Φ a0 e) ∧ IsErgodicProc P (varSol q Φ a0 e) ∧
      ∀ t, ∀ᵐ ω ∂P, ∀ a, varSol q Φ a0 e t ω a = a0 a +
        ∑ i ∈ Finset.range (q + 1), (Φ (i + 1) *ᵥ (varSol q Φ a0 e (t - 1 - i) ω).ofLp) a +
          e t ω a := by
  have hΨ : ∀ a b, Summable fun j => |varPsi q Φ j a b| := fun a b =>
    (var_psi_summable hstab a b).choose_spec.choose_spec.2.2.2
  obtain ⟨hconv, hs, herg'⟩ := theorem_15_4 he hst herg hint hΨ
  have hf : Measurable fun y : EuclideanSpace ℝ ι => WithLp.toLp 2 (varMean q Φ a0) + y :=
    measurable_const.add measurable_id
  refine ⟨hconv, ?_, ?_, fun t => ?_⟩
  · have hm : ∀ t, Measurable (vlinProc (varPsi q Φ) e t) := fun t => by
      rw [vlin_eq_map]
      exact (vlin_measurable_map _).comp (measurable_pi_iff.2 fun j => he _)
    exact stat_comp hm hs hf
  · exact erg_comp herg' hf
  · have hall : ∀ᵐ ω ∂P, ∀ s : ℤ, ∀ a b,
        Summable fun ℓ : ℕ => |varPsi q Φ ℓ a b * e (s - ℓ) ω b| := ae_all_iff.2 hconv
    filter_upwards [hall] with ω hω a
    have hsol := var_ma_solves (x := fun s => (e s ω).ofLp) hω t a
    -- the mean solves `μ = a_0 + Σ A_iμ`
    have hmean : varMean q Φ a0 = a0 + ∑ i ∈ Finset.range (q + 1), Φ (i + 1) *ᵥ varMean q Φ a0 := by
      have h1 := (varhac_psi_sum_mul hΨ).1
      have h2 : (1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1)) *ᵥ varMean q Φ a0 = a0 := by
        rw [varMean, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec] at h2
      exact sub_eq_iff_eq_add.1 h2
    have hm_a := congrFun hmean a
    simp only [Pi.add_apply, Finset.sum_apply] at hm_a
    simp only [varSol, vlinProc, asFilt, PiLp.add_apply, WithLp.ofLp_add, Matrix.mulVec_add,
      Pi.add_apply, Finset.sum_add_distrib]
    rw [hm_a, hsol]
    simp only [Matrix.mulVec, dotProduct]
    ring

/-- Hansen, **Theorem 15.7** (p. 517): if `e_t` is strictly stationary, ergodic, `E‖e_t‖ < ∞`,
and all roots `r ∈ ℂ` of `det A(z) = det(I − A_1z − ⋯ − A_pz^p)` satisfy `|r| > 1`, then the
VAR(p) process `Y_t = μ + Σ_ℓ Θ_ℓe_{t−ℓ}` (`μ = A(1)⁻¹a_0`) converges absolutely almost surely,
is strictly stationary and ergodic, and solves the VAR(p) equation almost surely. -/
theorem theorem_15_7 {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → EuclideanSpace ℝ ι}
    (he : ∀ t, Measurable (e t)) (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hint : Integrable (e 0) P) {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ}
    (hroots : ∀ r : ℂ, (1 - ∑ k ∈ Finset.range (q + 1),
      r ^ (k + 1) • (Φ (k + 1)).map Complex.ofRealHom).det = 0 → 1 < ‖r‖) (a0 : ι → ℝ) :
    (∀ t, ∀ᵐ ω ∂P, ∀ a b, Summable fun ℓ : ℕ => |varPsi q Φ ℓ a b * e (t - ℓ) ω b|) ∧
      IsStrictlyStationary P (varSol q Φ a0 e) ∧ IsErgodicProc P (varSol q Φ a0 e) ∧
      ∀ t, ∀ᵐ ω ∂P, ∀ a, varSol q Φ a0 e t ω a = a0 a +
        ∑ i ∈ Finset.range (q + 1), (Φ (i + 1) *ᵥ (varSol q Φ a0 e (t - 1 - i) ω).ofLp) a +
          e t ω a :=
  var_solution he hst herg hint (var_stable_of_roots hroots) a0

/-- Hansen, Exercise 15.5 / Theorem 15.6: for a VAR(1) the moving-average matrices are
`Θ_ℓ = A_1^ℓ`. -/
theorem var1_psi (A : Matrix ι ι ℝ) (ℓ : ℕ) : varPsi 0 (fun _ => A) ℓ = A ^ ℓ := by
  induction ℓ with
  | zero => rw [var_psi_zero, pow_zero]
  | succ ℓ ih =>
    rw [var_psi_succ, Finset.sum_range_one]
    simp [ih, pow_succ']

/-- Hansen, **Theorem 15.6** (p. 517): if `e_t` is strictly stationary, ergodic,
`E‖e_t‖ < ∞`, and every eigenvalue of `A_1` has modulus below one, the VAR(1)
`Y_t = a_0 + A_1Y_{t−1} + e_t` has the solution `Y_t = μ + Σ_ℓ A_1^ℓe_{t−ℓ}`, which converges
absolutely almost surely and is strictly stationary and ergodic. -/
theorem theorem_15_6 {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → EuclideanSpace ℝ ι}
    (he : ∀ t, Measurable (e t)) (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e)
    (hint : Integrable (e 0) P) {A : Matrix ι ι ℝ} (hA : LS.TimeSeries.lss_IsStable A)
    (a0 : ι → ℝ) :
    (∀ ℓ, varPsi 0 (fun _ => A) ℓ = A ^ ℓ) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ a b, Summable fun ℓ : ℕ => |(A ^ ℓ) a b * e (t - ℓ) ω b|) ∧
      IsStrictlyStationary P (varSol 0 (fun _ => A) a0 e) ∧
      IsErgodicProc P (varSol 0 (fun _ => A) a0 e) ∧
      ∀ t, ∀ᵐ ω ∂P, ∀ a, varSol 0 (fun _ => A) a0 e t ω a = a0 a +
        (A *ᵥ (varSol 0 (fun _ => A) a0 e (t - 1) ω).ofLp) a + e t ω a := by
  obtain ⟨h1, h2, h3, h4⟩ := var_solution he hst herg hint (var1_stable hA) a0
  refine ⟨var1_psi A, fun t => ?_, h2, h3, fun t => ?_⟩
  · filter_upwards [h1 t] with ω hω a b
    simpa [var1_psi] using hω a b
  · filter_upwards [h4 t] with ω hω a
    simpa using hω a

end Hansen.MultivariateTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Orthogonalised shocks and structural VARs (Hansen §§15.18–15.30, pp. 527–544)

Bruce E. Hansen, *Econometrics* (2022), §§15.18–15.30.

* §15.18 orthogonalised shocks: `Σ = BB′` gives `B⁻¹ΣB⁻¹′ = I` (`eq_15_15`); for innovations
  with `∫ e_ae_b = Σ_ab` the shocks `ε = B⁻¹e` satisfy `∫ ε_aε_b = δ_ab` (`svar_orth_shocks`,
  through the covariance rule `svar_cov_transform`). The Cholesky factor exists
  (`eq_15_16`, F1's `decomp_cholesky`) and is **unique for every `m`** (`svar_chol_unique`);
  `A = B⁻¹` is lower triangular (`eq_15_17`); square roots are not unique (`svar_sqrt_mul_orth`,
  `svar_sqrt_not_unique`).
* §15.19 `OIRF(h) = Θ_hB` (`oirf`, `svar_oirf_apply`, `svar_wold_shocks`, and the derivative
  of the projection with respect to `ε_t`, `svar_oirf_response`); the cumulative response
  `coirf` from `ℓ = 0`.
* §15.22 the forecast error decomposition: (15.18) as a variance for orthonormal shocks
  (`eq_15_18`, `svar_var_orth`), (15.20) (`eq_15_20`), `0 ≤ FE_ij(h) ≤ 1` and
  `Σ_j FE_ij(h) = 1` (`svar_fevd_nonneg`, `svar_fevd_le_one`, `svar_fevd_sum_one`,
  `svar_fev_pos`).
* §15.23 recursive identification: the last shock (impact column and the shock itself) does not
  depend on the ordering of the first `m − 1` variables (`svar_recursive_last`).
* §§15.25–15.26 SVARs: `AΣA′ = BB′` (`eq_15_23`, `svar_eq_15_23_alg`); the order-condition
  counts (`svar_order_count`) and a system satisfying the order condition that is not identified
  (`svar_order_rotation`, `svar_order_not_sufficient`); **identification of the Blanchard–Perotti
  system** by Hansen's IV argument (`svar_bp_identified`), and of Keating's system under a
  corrected condition (`svar_keating_identified`).
* §15.27 long-run restrictions: (15.25) (`eq_15_25`), existence and uniqueness of a lower
  triangular `C` (`svar_lr_exists`, `svar_lr_unique`), `B = A(1)C` (`svar_lr_B`) and
  `Σ_{h≥0} SIRF(h) = C` (`svar_sirf_sum`).
* §15.29 external instruments: the moment equations `A·E[Ze] = (E[Zε₁], 0, 0)′` (`eq_15_29`),
  the IV estimands `a₂₁ = −g₂/g₁`, `a₃₁ = −g₃/g₁` (`svar_proxy_iv`), `E[Ze] ∝ A⁻¹e₁`
  (`svar_proxy_col`).
* §15.30 dynamic factor models: the stacking identity (`eq_15_35`) and the static form
  (`svar_dfm_lag`, `eq_15_36`) for finite lag polynomials.

**Corrections.**
* p. 527: the third recursive equation is printed `e₃ = b₃₁ε₁ + b₃₁ε₂ + b₃₃ε₃`; the coefficient
  of `ε₂` is `b₃₂` (`svar_recursive_three`, `svar_recursive_three_printed_false`).
* p. 528: `COIRF(h) = Σ_{ℓ=1}^h OIRF(ℓ)` omits the impact response `B`; `coirf` sums from
  `ℓ = 0` (`svar_coirf_from_one`, `svar_coirf_from_one_ne`), as for `CIRF` in `MovingAverage`.
  The same applies to `C = Σ_{ℓ=1}^∞ Θ_ℓB` on p. 538 (`longRun_from_one`).
* p. 538: Keating's system is **not** identified by `a₃₁ ≠ 0` alone: with `a₄₁ = −1` the
  instrument `ε_AS` is irrelevant and two different parameter vectors with `a₃₁ = 1` give the
  same `Σ` (`svar_keating_printed_false`). The correct sufficient condition is
  `a₃₁ ≠ 0` and `a₄₁ ≠ −1` (`svar_keating_identified`); `a₃₁ = 0` also fails
  (`svar_keating_a31_zero`).
* p. 539: `C = chol(A(1)⁻¹ΣA(1)⁻¹)` lacks a transpose; the untransposed matrix need not be
  symmetric and then has no square root (`svar_lr_printed_false`); and `Σ_{ℓ=1}^∞ SIRF(h) = C`
  must start at `h = 0` (the printed sum is `C − A(1)C`: `svar_sirf_from_one`,
  `svar_sirf_from_one_ne`).
* p. 543: the stacked loading for `Λ(L)` with `ℓ` lags is `(Λ_0, …, Λ_ℓ)` (Hansen:
  `(Λ_1, …, Λ_ℓ)`) and `H` is `k × r(ℓ+1)` (Hansen: `k × rℓ`) (`eq_15_35`, `eq_15_36`).
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Orthogonalised shocks (§15.18) -/

/-- Hansen, (15.15), p. 527: if `Σ = BB′` with `B` invertible then `B⁻¹ΣB⁻¹′ = I`. -/
theorem eq_15_15 {Sg B : Matrix ι ι ℝ} (hB : IsUnit B.det) (hS : Sg = B * Bᵀ) :
    B⁻¹ * Sg * (B⁻¹)ᵀ = 1 := by
  subst hS
  have hBt : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  rw [Matrix.transpose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hBt, Matrix.mul_one, Matrix.nonsing_inv_mul _ hB]

omit [DecidableEq ι] in
/-- Hansen, §15.18, p. 527: if the innovations have second moments `∫ e_a e_b = Σ_ab`, then
for any matrix `G` the transformed vector `Ge` has `∫ (Ge)_a (Ge)_b = (GΣG′)_ab`. -/
theorem svar_cov_transform {κ Ω : Type*} [Finite κ] [MeasurableSpace Ω] {P : Measure Ω}
    {e : ι → Ω → ℝ} {Sg : Matrix ι ι ℝ}
    (hint : ∀ a b, Integrable (fun ω => e a ω * e b ω) P)
    (hcov : ∀ a b, ∫ ω, e a ω * e b ω ∂P = Sg a b) (G : Matrix κ ι ℝ) (a b : κ) :
    ∫ ω, (G *ᵥ fun c => e c ω) a * (G *ᵥ fun c => e c ω) b ∂P = (G * Sg * Gᵀ) a b := by
  have h : ∀ ω, (G *ᵥ fun c => e c ω) a * (G *ᵥ fun c => e c ω) b =
      ∑ c, ∑ d, G a c * G b d * (e c ω * e d ω) := by
    intro ω
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  simp_rw [h]
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
    (hint c d).const_mul _]
  have h2 : ∀ c, ∫ ω, ∑ d, G a c * G b d * (e c ω * e d ω) ∂P =
      ∑ d, G a c * G b d * Sg c d := by
    intro c
    rw [integral_finsetSum _ fun d _ => (hint c d).const_mul _]
    exact Finset.sum_congr rfl fun d _ => by rw [integral_const_mul, hcov]
  simp_rw [h2]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring

/-- Hansen, §15.18, p. 527: the orthogonalised shocks `ε = B⁻¹e` of innovations with
`∫ e_a e_b = Σ_ab`, `Σ = BB′`, are mutually uncorrelated with unit variances:
`∫ ε_a ε_b = δ_ab`. -/
theorem svar_orth_shocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : ι → Ω → ℝ} {Sg B : Matrix ι ι ℝ}
    (hint : ∀ a b, Integrable (fun ω => e a ω * e b ω) P)
    (hcov : ∀ a b, ∫ ω, e a ω * e b ω ∂P = Sg a b) (hB : IsUnit B.det) (hS : Sg = B * Bᵀ)
    (a b : ι) :
    ∫ ω, (B⁻¹ *ᵥ fun c => e c ω) a * (B⁻¹ *ᵥ fun c => e c ω) b ∂P =
      (1 : Matrix ι ι ℝ) a b := by
  rw [svar_cov_transform hint hcov, eq_15_15 hB hS]

/-- Hansen, (15.16), p. 527: a positive definite `Σ` has a Cholesky factor `B = chol(Σ)`: lower
triangular with positive diagonal and `Σ = BB′` (F1's `decomp_cholesky`). -/
theorem eq_15_16 {m : ℕ} {Sg : Matrix (Fin m) (Fin m) ℝ} (hS : Sg.PosDef) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ, B.IsLowerTriangular ∧ (∀ i, 0 < B i i) ∧ Sg = B * Bᵀ :=
  Econometrics.MatrixAlgebra.decomp_cholesky hS

/-- Hansen, (15.16), p. 527, uniqueness of `chol(Σ)` for any `m`: two lower triangular matrices
with positive diagonals and `LL′ = MM′` are equal. (`D = L⁻¹M` is lower triangular and equals
`L′M′⁻¹`, upper triangular, so it is diagonal; `DD′ = I` and `D_ii = M_ii/L_ii > 0` give
`D = I`.) -/
theorem svar_chol_unique {n : Type*} [Fintype n] [LinearOrder n] {L M : Matrix n n ℝ}
    (hL : L.IsLowerTriangular) (hM : M.IsLowerTriangular) (hLp : ∀ i, 0 < L i i)
    (hMp : ∀ i, 0 < M i i) (h : L * Lᵀ = M * Mᵀ) : L = M := by
  classical
  have hLd : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact (Finset.prod_pos fun i _ => hLp i).ne'.isUnit
  have hMd : IsUnit M.det := by
    rw [Matrix.det_of_isLowerTriangular M hM]
    exact (Finset.prod_pos fun i _ => hMp i).ne'.isUnit
  have hMt : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  set D := L⁻¹ * M with hD
  have hLM : M = L * D := by
    rw [hD, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hLd, Matrix.one_mul]
  have hDl : D.IsLowerTriangular := by
    have := L.invertibleOfIsUnitDet hLd
    exact (Matrix.blockTriangular_inv_of_blockTriangular hL).mul hM
  have hD2 : D = Lᵀ * (Mᵀ)⁻¹ := by
    calc D = L⁻¹ * M * (Mᵀ * (Mᵀ)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hMt, Matrix.mul_one]
      _ = L⁻¹ * (M * Mᵀ) * (Mᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Lᵀ * (Mᵀ)⁻¹ := by
        rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLd, Matrix.one_mul]
  have hDu : D.IsUpperTriangular := by
    have := Mᵀ.invertibleOfIsUnitDet hMt
    have hMtu : Mᵀ.IsUpperTriangular := hM.transpose
    have hLtu : Lᵀ.IsUpperTriangular := hL.transpose
    rw [hD2]
    exact hLtu.mul (Matrix.blockTriangular_inv_of_blockTriangular hMtu)
  have hoff : ∀ i j, i ≠ j → D i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hDl (OrderDual.toDual_lt_toDual.2 hlt)
    · exact hDu hlt
  have hdiag : ∀ i, M i i = L i i * D i i := by
    intro i
    rw [hLM, Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [hoff k i hk,
      mul_zero]) (fun hi => absurd (Finset.mem_univ i) hi)]
  have hDD : D * Dᵀ = 1 := by
    calc D * Dᵀ = L⁻¹ * (M * Mᵀ) * (L⁻¹)ᵀ := by
          rw [hD, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← h, eq_15_15 hLd rfl]
  have hD1 : D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hii := congrFun (congrFun hDD i) i
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by
        rw [Matrix.transpose_apply, hoff i k (Ne.symm hk), zero_mul]) (fun hi =>
          absurd (Finset.mem_univ i) hi), Matrix.transpose_apply, Matrix.one_apply_eq] at hii
      have hpos : 0 < D i i := by
        have := hdiag i
        have hl := hLp i
        have hm := hMp i
        by_contra hneg
        have := not_lt.1 hneg
        nlinarith
      rw [Matrix.one_apply_eq]
      nlinarith
    · rw [hoff i j hij, Matrix.one_apply_ne hij]
  rw [hLM, hD1, Matrix.mul_one]

/-- Hansen, (15.17), p. 528: `A = B⁻¹` is lower triangular when `B` is (and invertible). -/
theorem eq_15_17 {n : Type*} [Fintype n] [LinearOrder n] {B : Matrix n n ℝ}
    (hB : B.IsLowerTriangular) (hBd : IsUnit B.det) : (B⁻¹).IsLowerTriangular := by
  classical
  have := B.invertibleOfIsUnitDet hBd
  exact Matrix.blockTriangular_inv_of_blockTriangular hB

/-- Hansen, (15.15) ⇔ (15.17), p. 528: `Ae = ε` with `A = B⁻¹` if and only if `e = Bε`. -/
theorem svar_ae_iff {B : Matrix ι ι ℝ} (hB : IsUnit B.det) (e ε : ι → ℝ) :
    B⁻¹ *ᵥ e = ε ↔ e = B *ᵥ ε := by
  constructor
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]

omit [DecidableEq ι] in
/-- Hansen, §15.18, p. 527 (corrected): for a lower triangular `B` on three variables,
`e = Bε` reads `e₁ = b₁₁ε₁`, `e₂ = b₂₁ε₁ + b₂₂ε₂`, `e₃ = b₃₁ε₁ + b₃₂ε₂ + b₃₃ε₃`. Hansen prints
the coefficient of `ε₂` in `e₃` as `b₃₁` (`svar_recursive_three_printed_false`). -/
theorem svar_recursive_three {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.IsLowerTriangular)
    (ε : Fin 3 → ℝ) :
    (B *ᵥ ε) 0 = B 0 0 * ε 0 ∧ (B *ᵥ ε) 1 = B 1 0 * ε 0 + B 1 1 * ε 1 ∧
      (B *ᵥ ε) 2 = B 2 0 * ε 0 + B 2 1 * ε 1 + B 2 2 * ε 2 := by
  have h01 : B 0 1 = 0 := hB (by decide)
  have h02 : B 0 2 = 0 := hB (by decide)
  have h12 : B 1 2 = 0 := hB (by decide)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h01, h02, h12]

/-- Hansen, p. 527, prints `e₃ = b₃₁ε₁ + b₃₁ε₂ + b₃₃ε₃`; this fails for the lower triangular
`B = [[1, 0, 0], [0, 1, 0], [0, 1, 1]]` and `ε = (0, 1, 0)`. -/
theorem svar_recursive_three_printed_false :
    ¬ ∀ B : Matrix (Fin 3) (Fin 3) ℝ, B.IsLowerTriangular → ∀ ε : Fin 3 → ℝ,
      (B *ᵥ ε) 2 = B 2 0 * ε 0 + B 2 0 * ε 1 + B 2 2 * ε 2 := by
  intro h
  have hB : (!![1, 0, 0; 0, 1, 0; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ).IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
  have := h _ hB ![0, 1, 0]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this

/-- Hansen, §15.18, p. 527 ("there is not a unique square root"): if `B` is a square root of
`Σ` and `QQ′ = I` then `BQ` is also a square root: `(BQ)(BQ)′ = BB′`. -/
theorem svar_sqrt_mul_orth (B Q : Matrix ι ι ℝ) (hQ : Q * Qᵀ = 1) :
    (B * Q) * (B * Q)ᵀ = B * Bᵀ := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul]

/-- Hansen, §15.18, p. 527: an explicit example for `m = 2` of two different square roots of
the same `Σ = I`: `B = I` and the (non-triangular) permutation matrix `[[0, 1], [1, 0]]`. -/
theorem svar_sqrt_not_unique :
    ∃ B C : Matrix (Fin 2) (Fin 2) ℝ, B * Bᵀ = 1 ∧ C * Cᵀ = 1 ∧ B ≠ C := by
  refine ⟨1, !![0, 1; 1, 0], by simp, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this

/-! ### Orthogonalised impulse responses (§15.19) -/

/-- Hansen, §15.19, p. 528: the orthogonalised impulse response `OIRF(h) = Θ_hB = IRF(h)B`. -/
noncomputable def oirf (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (h : ℕ) : Matrix ι ι ℝ :=
  Θ h * B

omit [DecidableEq ι] in
/-- Hansen, §15.19, p. 528: `OIRF_ij(h) = θ_ih′b_j`, row `i` of `Θ_h` times column `j` of
`B`. -/
theorem svar_oirf_apply (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (h : ℕ) (i j : ι) :
    oirf Θ B h i j = (fun k => Θ h i k) ⬝ᵥ fun k => B k j :=
  rfl

omit [DecidableEq ι] in
/-- Hansen, §15.19, p. 528: the Wold representation in the shocks: if `e_s = Bε_s` for all `s`
then `Σ_ℓ Θ_ℓe_{t−ℓ} = Σ_ℓ Θ_ℓBε_{t−ℓ}` (termwise, so no summability is needed). -/
theorem svar_wold_shocks (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) {e ε : ℤ → ι → ℝ}
    (he : ∀ s, e s = B *ᵥ ε s) (t : ℤ) :
    ∑' ℓ : ℕ, Θ ℓ *ᵥ e (t - ℓ) = ∑' ℓ : ℕ, oirf Θ B ℓ *ᵥ ε (t - ℓ) := by
  refine tsum_congr fun ℓ => ?_
  rw [he, oirf, Matrix.mulVec_mulVec]

omit [DecidableEq ι] in
/-- Hansen, §15.19, p. 528, `OIRF(h) = ∂P_t[Y_{t+h}]/∂ε_t′`: with innovations `e_s = Bε_s`,
changing the shock `ε_t` by `v` changes the projection `P_t[Y_{t+h}]` by `Θ_hBv`. -/
theorem svar_oirf_response {Θ : ℕ → Matrix ι ι ℝ} (B : Matrix ι ι ℝ) (μ : ι → ℝ)
    {ε : ℤ → ι → ℝ} (t : ℤ) (h : ℕ)
    (hS : Summable fun ℓ : ℕ => Θ (h + ℓ) *ᵥ (B *ᵥ ε (t - ℓ))) (v : ι → ℝ) :
    maForecast Θ μ (fun s => B *ᵥ Function.update ε t (ε t + v) s) h t -
      maForecast Θ μ (fun s => B *ᵥ ε s) h t = oirf Θ B h *ᵥ v := by
  have e1 : (fun s => B *ᵥ Function.update ε t (ε t + v) s) =
      Function.update (fun s => B *ᵥ ε s) t ((fun s => B *ᵥ ε s) t + B *ᵥ v) := by
    funext s
    by_cases hs : s = t
    · subst hs
      simp [Matrix.mulVec_add]
    · simp [Function.update_of_ne hs]
  rw [e1, irf_eq_theta (e := fun s => B *ᵥ ε s) μ t h hS, oirf, Matrix.mulVec_mulVec]

/-- Hansen, §15.19, p. 528 (corrected): the cumulative orthogonalised impulse response
`COIRF(h) = Σ_{ℓ=0}^h OIRF(ℓ)`. Hansen prints the sum from `ℓ = 1`, which omits the impact
response `OIRF(0) = Θ_0B = B` (the same correction as for `CIRF`, `cirf`). -/
noncomputable def coirf (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (h : ℕ) : Matrix ι ι ℝ :=
  ∑ ℓ ∈ Finset.range (h + 1), oirf Θ B ℓ

omit [DecidableEq ι] in
/-- Hansen, §15.19, p. 528: `COIRF(h) = CIRF(h)B = Σ_{ℓ=0}^h Θ_ℓB`. -/
theorem svar_coirf_eq (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (h : ℕ) :
    coirf Θ B h = cirf Θ h * B := by
  rw [coirf, cirf, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- Hansen, p. 528, the printed `COIRF(h) = Σ_{ℓ=1}^h OIRF(ℓ)`: when `Θ_0 = I` it equals
`COIRF(h) − B`, so it misses the impact response `B`. -/
theorem svar_coirf_from_one {Θ : ℕ → Matrix ι ι ℝ} (hΘ : Θ 0 = 1) (B : Matrix ι ι ℝ) (h : ℕ) :
    ∑ ℓ ∈ Finset.range h, oirf Θ B (ℓ + 1) = coirf Θ B h - B := by
  rw [coirf, Finset.sum_range_succ', oirf, hΘ, Matrix.one_mul, add_sub_cancel_right]

/-- Hansen, p. 528: the printed `COIRF` differs from the corrected one whenever `B ≠ 0`. -/
theorem svar_coirf_from_one_ne {Θ : ℕ → Matrix ι ι ℝ} (hΘ : Θ 0 = 1) {B : Matrix ι ι ℝ}
    (hB : B ≠ 0) (h : ℕ) : ∑ ℓ ∈ Finset.range h, oirf Θ B (ℓ + 1) ≠ coirf Θ B h := by
  rw [svar_coirf_from_one hΘ]
  intro h'
  exact hB (by simpa using h')

/-! ### Forecast error decomposition (§15.22) -/

/-- Hansen, (15.18), p. 530: the `h`-step forecast error variance of variable `i`,
`Σ_{ℓ<h} θ_i(ℓ)′BB′θ_i(ℓ)`, where `θ_i(ℓ)′` is row `i` of `Θ_ℓ`. -/
noncomputable def fevTotal (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i : ι) (h : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range h, (fun k => Θ ℓ i k) ⬝ᵥ ((B * Bᵀ) *ᵥ fun k => Θ ℓ i k)

/-- Hansen, (15.19), p. 530: the contribution of shock `j`, `Σ_{ℓ<h} (θ_i(ℓ)′b_j)²`. -/
noncomputable def fevContrib (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i j : ι) (h : ℕ) :
    ℝ :=
  ∑ ℓ ∈ Finset.range h, ((fun k => Θ ℓ i k) ⬝ᵥ fun k => B k j) ^ 2

/-- Hansen, §15.22, p. 531: the forecast error decomposition `FE_ij(h)`, the ratio of (15.19)
to (15.20). -/
noncomputable def fevd (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i j : ι) (h : ℕ) : ℝ :=
  fevContrib Θ B i j h / ∑ j', fevContrib Θ B i j' h

omit [DecidableEq ι] in
/-- Hansen, (15.20), p. 531: `Σ_{ℓ<h} θ_i(ℓ)′BB′θ_i(ℓ) = Σ_j Σ_{ℓ<h} (θ_i(ℓ)′b_j)²`. -/
theorem eq_15_20 (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i : ι) (h : ℕ) :
    fevTotal Θ B i h = ∑ j, fevContrib Θ B i j h := by
  unfold fevTotal fevContrib
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simp only [dotProduct, sq]
  rfl

omit [DecidableEq ι] in
/-- Hansen, §15.22, p. 531: `FE_ij(h) ≥ 0`. -/
theorem svar_fevd_nonneg (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i j : ι) (h : ℕ) :
    0 ≤ fevd Θ B i j h :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq ι] in
/-- Hansen, §15.22, p. 531: `FE_ij(h) ≤ 1`. -/
theorem svar_fevd_le_one (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i j : ι) (h : ℕ) :
    fevd Θ B i j h ≤ 1 :=
  div_le_one_of_le₀ (Finset.single_le_sum (f := fun j' => fevContrib Θ B i j' h)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq ι] in
/-- Hansen, §15.22, p. 531: the decomposition is exhaustive, `Σ_j FE_ij(h) = 1`, whenever the
forecast error variance (15.20) is positive. -/
theorem svar_fevd_sum_one (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i : ι) (h : ℕ)
    (h0 : 0 < fevTotal Θ B i h) : ∑ j, fevd Θ B i j h = 1 := by
  rw [eq_15_20] at h0
  unfold fevd
  rw [← Finset.sum_div, div_self h0.ne']

/-- Hansen, §15.22, p. 531: the forecast error variance is positive for every `h ≥ 1` when
`Θ_0 = I` and `B` is invertible (the `ℓ = 0` term alone is `Σ_j B_ij² > 0`), so the row sums of
`FE(h)` are one. -/
theorem svar_fev_pos {Θ : ℕ → Matrix ι ι ℝ} (hΘ : Θ 0 = 1) {B : Matrix ι ι ℝ}
    (hB : IsUnit B.det) (i : ι) {h : ℕ} (hh : 0 < h) : 0 < fevTotal Θ B i h := by
  rw [eq_15_20]
  obtain ⟨j, hj⟩ : ∃ j, B i j ≠ 0 := by
    by_contra hc
    exact hB.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i fun j => not_not.1 fun hj => hc ⟨j, hj⟩)
  have h1 : ((fun k => Θ 0 i k) ⬝ᵥ fun k => B k j) = B i j := by
    rw [hΘ]
    simp [dotProduct, Matrix.one_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j' => fevContrib Θ B i j' h)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun ℓ => ((fun k => Θ ℓ i k) ⬝ᵥ fun k => B k j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.2 hh))
  simp only [h1]
  positivity

/-- Hansen, §15.22, p. 530: for orthonormal shocks (`∫ x_k x_l = δ_kl`, a finite family),
`∫ (Σ_k c_kx_k)² = Σ_k c_k²`. -/
theorem svar_var_orth {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    {P : Measure Ω} {x : κ → Ω → ℝ} (hint : ∀ k l, Integrable (fun ω => x k ω * x l ω) P)
    (horth : ∀ k l, ∫ ω, x k ω * x l ω ∂P = (1 : Matrix κ κ ℝ) k l) (c : κ → ℝ) :
    ∫ ω, (∑ k, c k * x k ω) ^ 2 ∂P = ∑ k, c k ^ 2 := by
  have h := svar_cov_transform hint horth (Matrix.of fun (_ : Unit) k => c k) () ()
  rw [Matrix.mul_one] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply] at h
  simpa only [sq] using h

/-- Hansen, (15.18), p. 530: if the shocks `ε_{s,a}` are orthonormal across dates and
coordinates, the `h`-step forecast error of variable `i`, `Σ_{ℓ<h} θ_i(ℓ)′Bε_{t+h−ℓ}`, has
variance `Σ_{ℓ<h} θ_i(ℓ)′BB′θ_i(ℓ)`. -/
theorem eq_15_18 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : ℤ → ι → Ω → ℝ}
    (hint : ∀ s a s' b, Integrable (fun ω => ε s a ω * ε s' b ω) P)
    (horth : ∀ s a s' b, ∫ ω, ε s a ω * ε s' b ω ∂P = if s = s' ∧ a = b then 1 else 0)
    (Θ : ℕ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (i : ι) (t : ℤ) (h : ℕ) :
    ∫ ω, (∑ ℓ ∈ Finset.range h, ((Θ ℓ * B) *ᵥ fun a => ε (t + h - ℓ) a ω) i) ^ 2 ∂P =
      fevTotal Θ B i h := by
  have hx : ∀ ω, (∑ ℓ ∈ Finset.range h, ((Θ ℓ * B) *ᵥ fun a => ε (t + h - ℓ) a ω) i) =
      ∑ k : Fin h × ι, (Θ k.1 * B) i k.2 * ε (t + h - (k.1 : ℕ)) k.2 ω := by
    intro ω
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range
      (fun ℓ => ((Θ ℓ * B) *ᵥ fun a => ε (t + h - ℓ) a ω) i)]
    rfl
  simp_rw [hx]
  have horth' : ∀ k l : Fin h × ι, ∫ ω, ε (t + h - (k.1 : ℕ)) k.2 ω *
      ε (t + h - (l.1 : ℕ)) l.2 ω ∂P = (1 : Matrix (Fin h × ι) (Fin h × ι) ℝ) k l := by
    intro k l
    rw [horth]
    by_cases hkl : k = l
    · subst hkl
      simp
    · have hne : ¬ (t + h - ((k.1 : ℕ) : ℤ) = t + h - ((l.1 : ℕ) : ℤ) ∧ k.2 = l.2) :=
        fun ⟨h1, h2⟩ => hkl (Prod.ext (Fin.ext (by omega)) h2)
      simp only [hne, ↓reduceIte, Matrix.one_apply_ne hkl]
  rw [svar_var_orth (fun k l => hint _ _ _ _) horth' (fun k => (Θ k.1 * B) i k.2),
    eq_15_20, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fevContrib, ← Fin.sum_univ_eq_sum_range
    (fun ℓ => ((fun k => Θ ℓ i k) ⬝ᵥ fun k => B k j) ^ 2)]
  rfl

/-! ### Structural VARs (§§15.25–15.26) -/

/-- Hansen, (15.23), p. 535: if the innovations satisfy `Ae_t = Bε_t` (15.21) pointwise, with
`∫ e_ae_b = Σ_ab` and orthonormal shocks `∫ ε_aε_b = δ_ab`, then `AΣA′ = BB′`. -/
theorem eq_15_23 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e ε : ι → Ω → ℝ}
    {Sg A B : Matrix ι ι ℝ} (hinte : ∀ a b, Integrable (fun ω => e a ω * e b ω) P)
    (hcov : ∀ a b, ∫ ω, e a ω * e b ω ∂P = Sg a b)
    (hintε : ∀ a b, Integrable (fun ω => ε a ω * ε b ω) P)
    (horth : ∀ a b, ∫ ω, ε a ω * ε b ω ∂P = (1 : Matrix ι ι ℝ) a b)
    (hstr : ∀ ω, (A *ᵥ fun a => e a ω) = B *ᵥ fun a => ε a ω) : A * Sg * Aᵀ = B * Bᵀ := by
  ext a b
  rw [← svar_cov_transform hinte hcov A a b]
  have h := svar_cov_transform hintε horth B a b
  rw [Matrix.mul_one] at h
  rw [← h]
  simp_rw [hstr]

/-- Hansen, (15.23), p. 535, algebraic form: if `Σ = A⁻¹BB′A⁻¹′` (the covariance of
`e = A⁻¹Bε` with `var(ε) = I`) then `AΣA′ = BB′`. -/
theorem svar_eq_15_23_alg {Sg A B : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (hS : Sg = A⁻¹ * B * Bᵀ * (A⁻¹)ᵀ) : A * Sg * Aᵀ = B * Bᵀ := by
  subst hS
  calc A * (A⁻¹ * B * Bᵀ * (A⁻¹)ᵀ) * Aᵀ = (A * A⁻¹) * (B * Bᵀ) * (A * A⁻¹)ᵀ := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = B * Bᵀ := by rw [Matrix.mul_nonsing_inv _ hA]; simp

/-- Hansen, §15.25, p. 534, the counts for `m = 3`: `Σ` provides `m(m+1)/2 = 6` moments (the
entries on and above the diagonal), (15.22) has `6 + 9 = 15` free parameters (the off-diagonal
entries of `A` and all entries of `B`), so `15 − 6 = 9` restrictions are needed. -/
theorem svar_order_count :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 ≤ p.2).card = 6 ∧
      (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 ≠ p.2).card +
        Fintype.card (Fin 3 × Fin 3) = 15 ∧ 15 - 6 = 9 := by
  decide

/-- Hansen, §15.26, p. 537, "the order condition is necessary, but not sufficient": for `m = 2`
with `A = I` and the single restriction `b₁₁ = b₂₂`, there are `4 − 1 = 3 = m(m+1)/2` free
parameters, yet every rotation `B = [[c, s], [−s, c]]` with `c² + s² = 1` satisfies the
restriction and `AΣA′ = BB′` for the same `Σ = I`. -/
theorem svar_order_rotation (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    !![c, s; -s, c] 0 0 = !![c, s; -s, c] 1 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 * 1ᵀ = !![c, s; -s, c] * (!![c, s; -s, c])ᵀ := by
  refine ⟨rfl, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- Hansen, §15.26, p. 537: so the system of the previous theorem is not identified: two
different `B` (the rotations with `(c, s) = (1, 0)` and `(0, 1)`) both satisfy `b₁₁ = b₂₂` and
`AΣA′ = BB′` for `A = I`, `Σ = I`. -/
theorem svar_order_not_sufficient :
    ∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ, B₁ ≠ B₂ ∧ B₁ 0 0 = B₁ 1 1 ∧ B₂ 0 0 = B₂ 1 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 * 1ᵀ = B₁ * B₁ᵀ ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 * 1ᵀ = B₂ * B₂ᵀ := by
  obtain ⟨h1, h1'⟩ := svar_order_rotation 1 0 (by norm_num)
  obtain ⟨h2, h2'⟩ := svar_order_rotation 0 1 (by norm_num)
  refine ⟨_, _, ?_, h1, h2, h1', h2'⟩
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this

/-- Hansen, §15.26, p. 537, the Blanchard–Perotti system `e₁ = ε₁`, `e₂ = κe₃ + b₂₁ε₁ + ε₂`,
`e₃ = −a₃₁e₁ − a₃₂e₂ + ε₃` (Hansen: `κ = 2.08`), i.e. `Ae = Bε` with
`A = [[1, 0, 0], [0, 1, −κ], [a₃₁, a₃₂, 1]]`, `B = [[1, 0, 0], [b₂₁, 1, 0], [0, 0, 1]]` and
`var(ε) = diag(σ₁², σ₂², σ₃²)`: the six equations `AΣA′ = BDB′` for a symmetric `Σ`. -/
theorem svar_bp_eqs {κ b x y s1 s2 s3 p q r u v w : ℝ}
    (h : !![1, 0, 0; 0, 1, -κ; x, y, 1] * !![p, q, r; q, u, v; r, v, w] *
        (!![1, 0, 0; 0, 1, -κ; x, y, 1])ᵀ =
      !![1, 0, 0; b, 1, 0; 0, 0, 1] * Matrix.diagonal ![s1, s2, s3] *
        (!![1, 0, 0; b, 1, 0; 0, 0, 1])ᵀ) :
    p = s1 ∧ q - κ * r = b * s1 ∧ (u - κ * v) - κ * (v - κ * w) = b ^ 2 * s1 + s2 ∧
      p * x + q * y + r = 0 ∧ x * (q - κ * r) + y * (u - κ * v) + (v - κ * w) = 0 ∧
      x * (p * x + q * y + r) + y * (q * x + u * y + v) + (r * x + v * y + w) = s3 := by
  have e : ∀ i j, (!![1, 0, 0; 0, 1, -κ; x, y, 1] * !![p, q, r; q, u, v; r, v, w] *
      (!![1, 0, 0; 0, 1, -κ; x, y, 1])ᵀ) i j = (!![1, 0, 0; b, 1, 0; 0, 0, 1] *
        Matrix.diagonal ![s1, s2, s3] * (!![1, 0, 0; b, 1, 0; 0, 0, 1])ᵀ) i j :=
    fun i j => by rw [h]
  have e00 := e 0 0
  have e10 := e 1 0
  have e11 := e 1 1
  have e20 := e 2 0
  have e21 := e 2 1
  have e22 := e 2 2
  simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
    Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero,
    neg_smul, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.neg_cons, Matrix.neg_empty,
    Matrix.add_cons, Matrix.empty_add_empty, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply,
    Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Matrix.transpose_apply, Fin.sum_univ_three, mul_one, Matrix.cons_val_one,
    mul_zero, Matrix.cons_val, Matrix.vecMul_diagonal, one_mul, zero_mul,
    mul_neg] at e00 e10 e11 e20 e21 e22
  refine ⟨by linear_combination e00, by linear_combination e10, by linear_combination e11,
    by linear_combination e20, by linear_combination e21, by linear_combination e22⟩

/-- Hansen, §15.26, p. 537, **the Blanchard–Perotti system is identified**: two parameter
vectors `(b₂₁, a₃₁, a₃₂, σ₁², σ₂², σ₃²)` generating the same symmetric `Σ` through
`AΣA′ = BDB′` are equal (for any calibrated `κ`, Hansen's `2.08`), provided `σ₁², σ₂² > 0`.
The proof follows Hansen's instrumental-variable argument: `σ₁² = Σ₁₁`; `b₂₁` is the regression
coefficient of `e₂ − κe₃` on `ε₁ = e₁`; and `(a₃₁, a₃₂)` solve the two IV moment equations with
instruments `(ε₁, ε₂)`, whose relevance determinant `Δ` satisfies
`Δ(1 + κa₃₂) = σ₁²σ₂² ≠ 0`. -/
theorem svar_bp_identified {κ b x y s1 s2 s3 b' x' y' s1' s2' s3' p q r u v w : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2)
    (h : !![1, 0, 0; 0, 1, -κ; x, y, 1] * !![p, q, r; q, u, v; r, v, w] *
        (!![1, 0, 0; 0, 1, -κ; x, y, 1])ᵀ =
      !![1, 0, 0; b, 1, 0; 0, 0, 1] * Matrix.diagonal ![s1, s2, s3] *
        (!![1, 0, 0; b, 1, 0; 0, 0, 1])ᵀ)
    (h' : !![1, 0, 0; 0, 1, -κ; x', y', 1] * !![p, q, r; q, u, v; r, v, w] *
        (!![1, 0, 0; 0, 1, -κ; x', y', 1])ᵀ =
      !![1, 0, 0; b', 1, 0; 0, 0, 1] * Matrix.diagonal ![s1', s2', s3'] *
        (!![1, 0, 0; b', 1, 0; 0, 0, 1])ᵀ) :
    b = b' ∧ x = x' ∧ y = y' ∧ s1 = s1' ∧ s2 = s2' ∧ s3 = s3' := by
  obtain ⟨E00, E10, E11, E20, E21, E22⟩ := svar_bp_eqs h
  obtain ⟨F00, F10, F11, F20, F21, F22⟩ := svar_bp_eqs h'
  have hs1' : s1 = s1' := by rw [← E00, ← F00]
  subst hs1'
  have hb : b = b' := mul_right_cancel₀ hs1.ne' (by rw [← E10, ← F10])
  subst hb
  have hs2' : s2 = s2' := by linear_combination F11 - E11
  subst hs2'
  have hd : (1 + κ * y) * (u - κ * v) = b ^ 2 * s1 + s2 - κ * x * b * s1 := by
    linear_combination E11 + κ * E21 - κ * x * E10
  have hq : (1 + κ * y) * q = b * s1 - κ * x * s1 := by
    linear_combination E10 + κ * E20 - κ * x * E00
  have hΔ : (p * (u - κ * v) - q * (q - κ * r)) * (1 + κ * y) = s1 * s2 := by
    linear_combination p * hd - (q - κ * r) * hq + (b ^ 2 * s1 + s2 - κ * x * b * s1) * E00 -
      (b * s1 - κ * x * s1) * E10
  have hΔ0 : p * (u - κ * v) - q * (q - κ * r) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hΔ
    exact (mul_pos hs1 hs2).ne' hΔ.symm
  have hx : x = x' := by
    have : (p * (u - κ * v) - q * (q - κ * r)) * (x - x') = 0 := by
      linear_combination (u - κ * v) * (E20 - F20) - q * (E21 - F21)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hΔ0
    · linarith
  subst hx
  have hy : y = y' := by
    have : (p * (u - κ * v) - q * (q - κ * r)) * (y - y') = 0 := by
      linear_combination p * (E21 - F21) - (q - κ * r) * (E20 - F20)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hΔ0
    · linarith
  subst hy
  exact ⟨rfl, rfl, rfl, rfl, rfl, by rw [← E22, ← F22]⟩

/-- Hansen, §15.26, pp. 537–538, Keating's system `Ae = ε`, `var(ε) = diag(σ₁², …, σ₄²)`, with
`e = (e_P, e_FF, e_M, e_GDP)`, `e_P = ε_AS`, `e_FF = a₂₃e_M + ε_MS`,
`e_M = a₃₁(e_P + e_GDP) + a₃₂e_FF + ε_MD`, `e_GDP = a₄₁e_P + a₄₂e_FF + a₄₃e_M + ε_IS`: the
equations `AΣA′ = D` (the rows `(i, j)` with `i ≤ j`) for a symmetric `Σ`. -/
theorem svar_keating_eqs {a23 a31 a32 a41 a42 a43 s1 s2 s3 s4 p0 p1 p2 p3 u1 u2 u3 w2 w3 z3 : ℝ}
    (h : !![1, 0, 0, 0; 0, 1, -a23, 0; -a31, -a32, 1, -a31; -a41, -a42, -a43, 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, 0, 0; 0, 1, -a23, 0; -a31, -a32, 1, -a31; -a41, -a42, -a43, 1])ᵀ =
      Matrix.diagonal ![s1, s2, s3, s4]) :
    p0 = s1 ∧ p1 - a23 * p2 = 0 ∧ -a31 * p0 - a32 * p1 + p2 - a31 * p3 = 0 ∧
      -a41 * p0 - a42 * p1 - a43 * p2 + p3 = 0 ∧
      (u1 - a23 * u2) - a23 * (u2 - a23 * w2) = s2 ∧
      -a31 * (p1 - a23 * p2) - a32 * (u1 - a23 * u2) + (u2 - a23 * w2) -
        a31 * (u3 - a23 * w3) = 0 ∧
      -a41 * (p1 - a23 * p2) - a42 * (u1 - a23 * u2) - a43 * (u2 - a23 * w2) +
        (u3 - a23 * w3) = 0 ∧
      -a31 * (-a31 * p0 - a32 * p1 + p2 - a31 * p3) -
        a32 * (-a31 * p1 - a32 * u1 + u2 - a31 * u3) + (-a31 * p2 - a32 * u2 + w2 - a31 * w3) -
        a31 * (-a31 * p3 - a32 * u3 + w3 - a31 * z3) = s3 ∧
      -a41 * (-a31 * p0 - a32 * p1 + p2 - a31 * p3) -
        a42 * (-a31 * p1 - a32 * u1 + u2 - a31 * u3) -
        a43 * (-a31 * p2 - a32 * u2 + w2 - a31 * w3) +
        (-a31 * p3 - a32 * u3 + w3 - a31 * z3) = 0 ∧
      -a41 * (-a41 * p0 - a42 * p1 - a43 * p2 + p3) -
        a42 * (-a41 * p1 - a42 * u1 - a43 * u2 + u3) -
        a43 * (-a41 * p2 - a42 * u2 - a43 * w2 + w3) +
        (-a41 * p3 - a42 * u3 - a43 * w3 + z3) = s4 := by
  have e : ∀ i j, (!![1, 0, 0, 0; 0, 1, -a23, 0; -a31, -a32, 1, -a31; -a41, -a42, -a43, 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, 0, 0; 0, 1, -a23, 0; -a31, -a32, 1, -a31; -a41, -a42, -a43, 1])ᵀ) i j =
      Matrix.diagonal ![s1, s2, s3, s4] i j := fun i j => by rw [h]
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e03 := e 0 3
  have e11 := e 1 1
  have e12 := e 1 2
  have e13 := e 1 3
  have e22 := e 2 2
  have e23 := e 2 3
  have e33 := e 3 3
  simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
    Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero,
    neg_smul, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.neg_cons, Matrix.neg_empty,
    Matrix.add_cons, Matrix.empty_add_empty, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply,
    Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Matrix.transpose_apply, Fin.sum_univ_four, mul_one, Matrix.cons_val_one,
    mul_zero, Matrix.cons_val, Matrix.diagonal_apply_eq, mul_neg, ne_eq, zero_ne_one,
    not_false_eq_true, Matrix.diagonal_apply_ne,
    Fin.reduceEq] at e00 e01 e02 e03 e11 e12 e13 e22 e23 e33
  refine ⟨by linear_combination e00, by linear_combination e01, by linear_combination e02,
    by linear_combination e03, by linear_combination e11, by linear_combination e12,
    by linear_combination e13, by linear_combination e22, by linear_combination e23,
    by linear_combination e33⟩

/-- Hansen, §15.26, p. 538, **Keating's system, corrected identification condition**: two
parameter vectors `(a₂₃, a₃₁, a₃₂, a₄₁, a₄₂, a₄₃, σ₁², …, σ₄²)` generating the same symmetric
`Σ` through `AΣA′ = D` are equal provided `σ₁², σ₂², σ₃² > 0`, `a₃₁ ≠ 0` **and `a₄₁ ≠ −1`**.
Hansen's IV argument: `e_P = ε_AS` is a relevant instrument for `e_M` in the `e_FF` equation iff
`Σ_{P,M} ≠ 0`, and `Σ_{P,M}·det A = a₃₁(1 + a₄₁)σ₁²`; the relevance determinant `R` of the
money-demand equation (instruments `ε_AS, ε_MS`) satisfies `R·det A = (1 + a₄₁)σ₁²σ₂²`; the
I-S equation is always identified (`Σ`-moments with `ε_MD` give `t·det A = σ₃²`). -/
theorem svar_keating_identified
    {a23 a31 a32 a41 a42 a43 s1 s2 s3 s4 a23' a31' a32' a41' a42' a43' s1' s2' s3' s4'
      p0 p1 p2 p3 u1 u2 u3 w2 w3 z3 : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (ha31 : a31 ≠ 0) (ha41 : a41 ≠ -1)
    (h : !![1, 0, 0, 0; 0, 1, -a23, 0; -a31, -a32, 1, -a31; -a41, -a42, -a43, 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, 0, 0; 0, 1, -a23, 0; -a31, -a32, 1, -a31; -a41, -a42, -a43, 1])ᵀ =
      Matrix.diagonal ![s1, s2, s3, s4])
    (h' : !![1, 0, 0, 0; 0, 1, -a23', 0; -a31', -a32', 1, -a31'; -a41', -a42', -a43', 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, 0, 0; 0, 1, -a23', 0; -a31', -a32', 1, -a31'; -a41', -a42', -a43', 1])ᵀ =
      Matrix.diagonal ![s1', s2', s3', s4']) :
    a23 = a23' ∧ a31 = a31' ∧ a32 = a32' ∧ a41 = a41' ∧ a42 = a42' ∧ a43 = a43' ∧
      s1 = s1' ∧ s2 = s2' ∧ s3 = s3' ∧ s4 = s4' := by
  obtain ⟨E00, E01, E02, E03, E11, E12, E13, E22, E23, E33⟩ := svar_keating_eqs h
  obtain ⟨F00, F01, F02, F03, F11, F12, F13, F22, F23, F33⟩ := svar_keating_eqs h'
  subst E00
  subst F00
  have hp2 : p2 * (1 - a32 * a23 - a31 * a42 * a23 - a31 * a43) = a31 * (1 + a41) * p0 := by
    linear_combination E02 + (a32 + a31 * a42) * E01 + a31 * E03
  have hc : a31 * (1 + a41) * p0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha31 fun h0 => ha41 (by linarith)) hs1.ne'
  have hp2ne : p2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hp2
    exact hc hp2.symm
  have ha23 : a23 = a23' := by
    have : (a23 - a23') * p2 = 0 := by linear_combination F01 - E01
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact absurd h0 hp2ne
  subst ha23
  have hs2' : s2 = s2' := by linear_combination F11 - E11
  subst hs2'
  have hq2 : (u2 - a23 * w2) * (1 - a32 * a23 - a31 * a42 * a23 - a31 * a43) =
      s2 * (a32 + a31 * a42) := by
    linear_combination E12 + a31 * E13 + a31 * (1 + a41) * E01 + (a32 + a31 * a42) * E11
  have hR : ((p0 + p3) * (u1 - a23 * u2) - p1 * ((p1 - a23 * p2) + (u3 - a23 * w3))) *
      (1 - a32 * a23 - a31 * a42 * a23 - a31 * a43) = (1 + a41) * p0 * s2 := by
    have hp3 : p3 = a41 * p0 + a42 * p1 + a43 * p2 := by linear_combination E03
    have hu3 : u3 = a23 * w3 + a41 * (p1 - a23 * p2) + a42 * (u1 - a23 * u2) +
        a43 * (u2 - a23 * w2) := by linear_combination E13
    have hu1 : u1 = s2 + 2 * a23 * u2 - a23 ^ 2 * w2 := by linear_combination E11
    have hp1 : p1 = a23 * p2 := by linear_combination E01
    subst hp3 hu3 hu1 hp1
    linear_combination (a43 * s2) * hp2 + ((1 + a41) * p0 * a23) * hq2
  have hRne : (p0 + p3) * (u1 - a23 * u2) - p1 * ((p1 - a23 * p2) + (u3 - a23 * w3)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hR
    exact mul_ne_zero (mul_ne_zero (fun h1 => ha41 (by linarith)) hs1.ne') hs2.ne' hR.symm
  have ha31' : a31 = a31' := by
    have : ((p0 + p3) * (u1 - a23 * u2) - p1 * ((p1 - a23 * p2) + (u3 - a23 * w3))) *
        (a31 - a31') = 0 := by
      linear_combination (u1 - a23 * u2) * (F02 - E02) - p1 * (F12 - E12)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hRne
    · linarith
  subst ha31'
  have ha32' : a32 = a32' := by
    have : ((p0 + p3) * (u1 - a23 * u2) - p1 * ((p1 - a23 * p2) + (u3 - a23 * w3))) *
        (a32 - a32') = 0 := by
      linear_combination (p0 + p3) * (F12 - E12) - ((p1 - a23 * p2) + (u3 - a23 * w3)) *
        (F02 - E02)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hRne
    · linarith
  subst ha32'
  have ht2 : (-a31 * p2 - a32 * u2 + w2 - a31 * w3) *
      (1 - a32 * a23 - a31 * a42 * a23 - a31 * a43) = s3 := by
    linear_combination E22 + a31 * E23 + a31 * (1 + a41) * E02 + (a32 + a31 * a42) * E12
  have ht2ne : -a31 * p2 - a32 * u2 + w2 - a31 * w3 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ht2
    exact hs3.ne' ht2.symm
  have hH : a23 * (a42 - a42') + (a43 - a43') = 0 := by
    have : (-a31 * p2 - a32 * u2 + w2 - a31 * w3) * (a23 * (a42 - a42') + (a43 - a43')) = 0 := by
      linear_combination F23 - E23 - (a41 - a41') * E02 - (a42 - a42') * E12
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 ht2ne
    · exact h0
  have ha42' : a42 = a42' := by
    have : (a42 - a42') * s2 = 0 := by
      linear_combination F13 - E13 - (a41 - a41') * E01 - (a42 - a42') * E11 -
        (u2 - a23 * w2) * hH
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact absurd h0 hs2.ne'
  subst ha42'
  have ha43' : a43 = a43' := by linarith
  subst ha43'
  have ha41' : a41 = a41' := by
    have : (a41 - a41') * p0 = 0 := by linear_combination F03 - E03
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact absurd h0 hs1.ne'
  subst ha41'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by linear_combination F22 - E22,
    by linear_combination F33 - E33⟩

/-- Hansen, p. 538, prints "the system is identified if `a₃₁ ≠ 0`". This is false: with
`a₃₁ = 1 ≠ 0` and `a₄₁ = −1` the parameter vectors
`(a₂₃, a₃₁, a₃₂, a₄₁, a₄₂, a₄₃; σ²) = (0, 1, 0, −1, 0, 0; 1, 1, 1, 1)` and
`(1, 1, −1, −1, −1/3, 1/3; 1, 3, 2, 2/3)` (the matrices `A` below are Keating's
`[[1, 0, 0, 0], [0, 1, −a₂₃, 0], [−a₃₁, −a₃₂, 1, −a₃₁], [−a₄₁, −a₄₂, −a₄₃, 1]]`) generate the
same `Σ`. With `a₄₁ = −1` nominal GDP `e_P + e_GDP` does not respond to `ε_AS`, so `ε_AS` is
an irrelevant instrument for `e_M` (the corrected condition is `svar_keating_identified`). -/
theorem svar_keating_printed_false :
    !![1, 0, 0, 0; 0, 1, 0, 0; -1, 0, 1, -1; 1, 0, 0, 1] *
        !![1, 0, 0, -1; 0, 1, 0, 0; 0, 0, 2, 1; -1, 0, 1, 2] *
        (!![1, 0, 0, 0; 0, 1, 0, 0; -1, 0, 1, -1; 1, 0, 0, 1])ᵀ =
      (Matrix.diagonal ![1, 1, 1, 1] : Matrix (Fin 4) (Fin 4) ℝ) ∧
    !![1, 0, 0, 0; 0, 1, -1, 0; -1, 1, 1, -1; 1, 1 / 3, -1 / 3, 1] *
        !![1, 0, 0, -1; 0, 1, 0, 0; 0, 0, 2, 1; -1, 0, 1, 2] *
        (!![1, 0, 0, 0; 0, 1, -1, 0; -1, 1, 1, -1; 1, 1 / 3, -1 / 3, 1])ᵀ =
      (Matrix.diagonal ![1, 3, 2, 2 / 3] : Matrix (Fin 4) (Fin 4) ℝ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Hansen, p. 538: with `a₃₁ = 0` Keating's system is not identified either: the parameter
vectors `(a₂₃, a₃₂; σ²) = (0, 0; 1, 1, 1, 1)` and `(1, −1; 1, 2, 2, 1)` (all other
coefficients zero) both generate `Σ = I`. -/
theorem svar_keating_a31_zero :
    !![1, 0, 0, 0; 0, 1, -1, 0; 0, 1, 1, 0; 0, 0, 0, 1] * (1 : Matrix (Fin 4) (Fin 4) ℝ) *
        (!![1, 0, 0, 0; 0, 1, -1, 0; 0, 1, 1, 0; 0, 0, 0, 1])ᵀ =
      (Matrix.diagonal ![1, 2, 2, 1] : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-! ### Long-run restrictions (§15.27) -/

/-- Hansen, (15.25), p. 539: `C = A(1)⁻¹B` and `BB′ = Σ` imply
`CC′ = A(1)⁻¹ΣA(1)⁻¹′`. -/
theorem eq_15_25 {Sg A1 B C : Matrix ι ι ℝ} (hC : C = A1⁻¹ * B) (hS : B * Bᵀ = Sg) :
    C * Cᵀ = A1⁻¹ * Sg * (A1⁻¹)ᵀ := by
  rw [hC, Matrix.transpose_mul, ← hS]
  simp only [Matrix.mul_assoc]

/-- Hansen, §15.27, p. 539: if `C` is lower triangular (with positive diagonal) it is the
Cholesky factor of `A(1)⁻¹ΣA(1)⁻¹′`, which exists for `Σ > 0`, `A(1)` invertible; and then
`B = A(1)C` is a square root of `Σ`. -/
theorem svar_lr_exists {m : ℕ} {Sg A1 : Matrix (Fin m) (Fin m) ℝ} (hS : Sg.PosDef)
    (hA : IsUnit A1.det) :
    ∃ C : Matrix (Fin m) (Fin m) ℝ, C.IsLowerTriangular ∧ (∀ i, 0 < C i i) ∧
      C * Cᵀ = A1⁻¹ * Sg * (A1⁻¹)ᵀ ∧ (A1 * C) * (A1 * C)ᵀ = Sg := by
  have hinj : Function.Injective (A1⁻¹).vecMul :=
    Matrix.vecMul_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_nonsing_inv_det _ hA))
  have hpd : (A1⁻¹ * Sg * (A1⁻¹)ᵀ).PosDef := by
    have := hS.mul_mul_conjTranspose_same hinj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨C, hCl, hCp, hCS⟩ := Econometrics.MatrixAlgebra.decomp_cholesky hpd
  refine ⟨C, hCl, hCp, hCS.symm, ?_⟩
  calc A1 * C * (A1 * C)ᵀ = A1 * (C * Cᵀ) * A1ᵀ := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = (A1 * A1⁻¹) * Sg * (A1 * A1⁻¹)ᵀ := by
        rw [← hCS, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = Sg := by rw [Matrix.mul_nonsing_inv _ hA]; simp

/-- Hansen, §15.27, p. 539: the long-run identification is unique: two lower triangular `C`
with positive diagonals solving (15.25) are equal (`svar_chol_unique`). -/
theorem svar_lr_unique {n : Type*} [Fintype n] [LinearOrder n] {Sg A1 C C' : Matrix n n ℝ}
    (hC : C.IsLowerTriangular) (hC' : C'.IsLowerTriangular) (hCp : ∀ i, 0 < C i i)
    (hCp' : ∀ i, 0 < C' i i) (h : C * Cᵀ = A1⁻¹ * Sg * (A1⁻¹)ᵀ)
    (h' : C' * C'ᵀ = A1⁻¹ * Sg * (A1⁻¹)ᵀ) : C = C' :=
  svar_chol_unique hC hC' hCp hCp' (h.trans h'.symm)

/-- Hansen, §15.27, p. 539: from `C = A(1)⁻¹B`, the impact matrix is recovered as
`B = A(1)C`. -/
theorem svar_lr_B {A1 B C : Matrix ι ι ℝ} (hA : IsUnit A1.det) (hC : C = A1⁻¹ * B) :
    B = A1 * C := by
  rw [hC, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]

/-- Hansen, p. 539, prints `C = chol(A(1)⁻¹ΣA(1)⁻¹)` and `Ĉ = chol(Â(1)⁻¹Σ̂Â(1)⁻¹)`, without
the transpose of (15.25). The untransposed matrix need not even be symmetric, so it has no
Cholesky factor: with `Σ = I` and `A(1)⁻¹ = [[1, 1], [0, 1]]`, `A(1)⁻¹ΣA(1)⁻¹ = [[1, 2],
[0, 1]]` is not of the form `CC′`. -/
theorem svar_lr_printed_false :
    ¬ ∃ C : Matrix (Fin 2) (Fin 2) ℝ, !![1, 1; 0, 1] * 1 * !![1, 1; 0, 1] = C * Cᵀ := by
  rintro ⟨C, hC⟩
  have h1 := congrFun (congrFun hC 0) 1
  have h2 := congrFun (congrFun hC 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  linarith

/-- Hansen, p. 539 (corrected): with `Σ_{h≥0} Θ_h = A(1)⁻¹`, the long-run structural response
is `Σ_{h≥0} SIRF(h) = Σ_{h≥0} Θ_hA(1)C = A(1)⁻¹A(1)C = C`. -/
theorem svar_sirf_sum {Θ : ℕ → Matrix ι ι ℝ} {A1 : Matrix ι ι ℝ} (hΘ : HasSum Θ A1⁻¹)
    (hA : IsUnit A1.det) (C : Matrix ι ι ℝ) : HasSum (fun h => Θ h * (A1 * C)) C := by
  have h := hΘ.mul_right (A1 * C)
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul] at h

/-- Hansen, p. 539, prints `Σ_{ℓ=1}^∞ SIRF(h) = C`; with `Θ_0 = I` the sum from `h = 1` is
`C − A(1)C`. -/
theorem svar_sirf_from_one {Θ : ℕ → Matrix ι ι ℝ} {A1 : Matrix ι ι ℝ} (hΘ : HasSum Θ A1⁻¹)
    (hΘ0 : Θ 0 = 1) (hA : IsUnit A1.det) (C : Matrix ι ι ℝ) :
    HasSum (fun h => Θ (h + 1) * (A1 * C)) (C - A1 * C) := by
  have h := (hasSum_nat_add_iff' 1).2 (svar_sirf_sum hΘ hA C)
  rwa [Finset.sum_range_one, hΘ0, Matrix.one_mul] at h

/-- Hansen, p. 539: the printed sum `C − A(1)C` differs from `C` whenever `A(1)` and `C` are
invertible (`m ≥ 1`). -/
theorem svar_sirf_from_one_ne [Nonempty ι] {A1 C : Matrix ι ι ℝ} (hA : IsUnit A1.det)
    (hC : IsUnit C.det) : C - A1 * C ≠ C := by
  intro h
  have h0 : A1 * C = 0 := by
    have := congrArg (fun M => C - M) h
    simpa using this
  have := congrArg Matrix.det h0
  rw [Matrix.det_mul, Matrix.det_zero] at this
  exact (hA.mul hC).ne_zero this

/-! ### External instruments (§15.29) -/

/-- Hansen, (15.26)–(15.31), p. 541: with `e₁ + a₁₂e₂ + a₁₃e₃ = ε₁`,
`a₂₁e₁ + e₂ = ε₂ + b₂₃ε₃`, `a₃₁e₁ + e₃ = b₃₂ε₂ + ε₃` and an external instrument `Z` with
`E[Zε₂] = E[Zε₃] = 0` (15.30)–(15.31), the moments `g = E[Ze]` satisfy
`Ag = (E[Zε₁], 0, 0)′`. -/
theorem eq_15_29 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {e ε : Fin 3 → Ω → ℝ} {a12 a13 a21 a31 b23 b32 : ℝ}
    (hZe : ∀ i, Integrable (fun ω => Z ω * e i ω) P)
    (hZε : ∀ i, Integrable (fun ω => Z ω * ε i ω) P)
    (h26 : ∀ ω, e 0 ω + a12 * e 1 ω + a13 * e 2 ω = ε 0 ω)
    (h27 : ∀ ω, a21 * e 0 ω + e 1 ω = ε 1 ω + b23 * ε 2 ω)
    (h28 : ∀ ω, a31 * e 0 ω + e 2 ω = b32 * ε 1 ω + ε 2 ω)
    (h30 : ∫ ω, Z ω * ε 1 ω ∂P = 0) (h31 : ∫ ω, Z ω * ε 2 ω ∂P = 0) :
    (∫ ω, Z ω * e 0 ω ∂P) + a12 * (∫ ω, Z ω * e 1 ω ∂P) + a13 * (∫ ω, Z ω * e 2 ω ∂P) =
        ∫ ω, Z ω * ε 0 ω ∂P ∧
      a21 * (∫ ω, Z ω * e 0 ω ∂P) + (∫ ω, Z ω * e 1 ω ∂P) = 0 ∧
      a31 * (∫ ω, Z ω * e 0 ω ∂P) + (∫ ω, Z ω * e 2 ω ∂P) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have k : (fun ω => Z ω * ε 0 ω) = fun ω => Z ω * e 0 ω + a12 * (Z ω * e 1 ω) +
        a13 * (Z ω * e 2 ω) := by
      funext ω
      rw [← h26]
      ring
    have := congrArg (fun f => ∫ ω, f ω ∂P) k
    simp only at this
    rw [this, integral_add (f := fun ω => Z ω * e 0 ω + a12 * (Z ω * e 1 ω))
      ((hZe 0).add ((hZe 1).const_mul a12)) ((hZe 2).const_mul a13),
      integral_add (hZe 0) ((hZe 1).const_mul a12), integral_const_mul, integral_const_mul]
  · have k : (fun ω => a21 * (Z ω * e 0 ω) + Z ω * e 1 ω) = fun ω => Z ω * ε 1 ω +
        b23 * (Z ω * ε 2 ω) := by
      funext ω
      linear_combination Z ω * h27 ω
    have := congrArg (fun f => ∫ ω, f ω ∂P) k
    simp only at this
    rw [integral_add ((hZe 0).const_mul a21) (hZe 1), integral_add (hZε 1)
      ((hZε 2).const_mul b23), integral_const_mul, integral_const_mul, h30, h31] at this
    linarith
  · have k : (fun ω => a31 * (Z ω * e 0 ω) + Z ω * e 2 ω) = fun ω => b32 * (Z ω * ε 1 ω) +
        Z ω * ε 2 ω := by
      funext ω
      linear_combination Z ω * h28 ω
    have := congrArg (fun f => ∫ ω, f ω ∂P) k
    simp only at this
    rw [integral_add ((hZe 0).const_mul a31) (hZe 2), integral_add ((hZε 1).const_mul b32)
      (hZε 2), integral_const_mul, integral_const_mul, h30, h31] at this
    linarith

/-- Hansen, §15.29, pp. 541–542: the IV estimands. If `Ag = (c, 0, 0)′` for the matrix `A` of
(15.26)–(15.28) and the relevance condition `c = E[Zε₁] ≠ 0` (15.29) holds, then
`g₁ = E[Ze₁] ≠ 0` and `a₂₁ = −g₂/g₁`, `a₃₁ = −g₃/g₁` (the IV regressions of `e₂` and `e₃` on
`e₁` with instrument `Z`). -/
theorem svar_proxy_iv {a12 a13 a21 a31 c g0 g1 g2 : ℝ} (h0 : g0 + a12 * g1 + a13 * g2 = c)
    (h1 : a21 * g0 + g1 = 0) (h2 : a31 * g0 + g2 = 0) (hc : c ≠ 0) :
    g0 ≠ 0 ∧ a21 = -g1 / g0 ∧ a31 = -g2 / g0 := by
  have hg0 : g0 ≠ 0 := by
    intro hz
    subst hz
    apply hc
    rw [← h0]
    have e1 : g1 = 0 := by linarith
    have e2 : g2 = 0 := by linarith
    rw [e1, e2]
    ring
  refine ⟨hg0, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

/-- Hansen, §15.29, p. 541: `E[Ze]` is proportional to the first column of `A⁻¹`: if
`A *ᵥ g = (c, 0, 0)′` with `A` invertible then `g = c · A⁻¹e₁`. -/
theorem svar_proxy_col {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det) {g : Fin 3 → ℝ}
    {c : ℝ} (hg : A *ᵥ g = ![c, 0, 0]) : g = c • (A⁻¹ *ᵥ ![1, 0, 0]) := by
  have hv : (![c, 0, 0] : Fin 3 → ℝ) = c • ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp
  rw [← Matrix.mulVec_smul, ← hv, ← hg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA,
    Matrix.one_mulVec]

/-! ### Recursive identification of the last shock (§15.23) -/

/-- Hansen, §15.23, p. 532: **the last shock is identified by any ordering of the first `m − 1`
variables**. Let `L = chol(Σ)` and `M = chol(Σ_σ)` for `Σ_σ = Σ.submatrix σ σ`, the covariance
of the reordered innovations `e_{σ(1)}, …, e_{σ(m)}`, where `σ` fixes the last variable. Then
the impact responses to the last shock agree, `M_{a,m} = L_{σ(a),m}`, and so does the last
shock itself: the last row of `M⁻¹` is the last row of `L⁻¹` reindexed by `σ`, i.e.
`ε'_m = Σ_b (M⁻¹)_{mb}e_{σ(b)} = Σ_c (L⁻¹)_{mc}e_c = ε_m`. (Proof: `C = M` with rows reordered
back is a square root of `Σ`, `Q = L⁻¹C` is orthogonal, and its last column is
`(L⁻¹)_{mm}M_{mm}` times the last basis vector, so `Q` fixes it.) -/
theorem svar_recursive_last {n : ℕ} {Sg L M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (σ : Equiv.Perm (Fin (n + 1))) (hσ : σ (Fin.last n) = Fin.last n)
    (hL : L.IsLowerTriangular) (hM : M.IsLowerTriangular) (hLp : ∀ i, 0 < L i i)
    (hMp : ∀ i, 0 < M i i) (hLS : Sg = L * Lᵀ) (hMS : Sg.submatrix σ σ = M * Mᵀ) :
    (∀ a, M a (Fin.last n) = L (σ a) (Fin.last n)) ∧
      ∀ b, M⁻¹ (Fin.last n) b = L⁻¹ (Fin.last n) (σ b) := by
  have hLd : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact (Finset.prod_pos fun i _ => hLp i).ne'.isUnit
  have hMd : IsUnit M.det := by
    rw [Matrix.det_of_isLowerTriangular M hM]
    exact (Finset.prod_pos fun i _ => hMp i).ne'.isUnit
  have hlt : ∀ i : Fin (n + 1), i ≠ Fin.last n → i < Fin.last n :=
    fun i hi => lt_of_le_of_ne (Fin.le_last i) hi
  have hLinv : (L⁻¹).IsLowerTriangular := eq_15_17 hL hLd
  have hLinv0 : ∀ i, i ≠ Fin.last n → L⁻¹ i (Fin.last n) = 0 :=
    fun i hi => hLinv (OrderDual.toDual_lt_toDual.2 (hlt i hi))
  have hL0 : ∀ i, i ≠ Fin.last n → L i (Fin.last n) = 0 :=
    fun i hi => hL (OrderDual.toDual_lt_toDual.2 (hlt i hi))
  have hM0 : ∀ i, i ≠ Fin.last n → M i (Fin.last n) = 0 :=
    fun i hi => hM (OrderDual.toDual_lt_toDual.2 (hlt i hi))
  obtain ⟨C, hC⟩ : ∃ C, C = M.submatrix σ.symm id := ⟨_, rfl⟩
  have hCC : C * Cᵀ = Sg := by
    ext i j
    have := congrFun (congrFun hMS (σ.symm i)) (σ.symm j)
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
    rw [this, hC]
    simp [Matrix.mul_apply]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = L⁻¹ * C := ⟨_, rfl⟩
  have hQQ : Q * Qᵀ = 1 := by
    rw [hQ, Matrix.transpose_mul]
    calc L⁻¹ * C * (Cᵀ * (L⁻¹)ᵀ) = L⁻¹ * (C * Cᵀ) * (L⁻¹)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hCC, eq_15_15 hLd hLS]
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.1 hQQ
  have hLll : L⁻¹ (Fin.last n) (Fin.last n) * L (Fin.last n) (Fin.last n) = 1 := by
    have := congrFun (congrFun (Matrix.nonsing_inv_mul L hLd) (Fin.last n)) (Fin.last n)
    rwa [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)
      (fun k _ hk => by rw [hL0 k hk, mul_zero]) (by simp), Matrix.one_apply_eq] at this
  have hCl : ∀ i, C i (Fin.last n) =
      if i = Fin.last n then M (Fin.last n) (Fin.last n) else 0 := by
    intro i
    rw [hC, Matrix.submatrix_apply, id]
    by_cases hi : i = Fin.last n
    · subst hi
      have : σ.symm (Fin.last n) = Fin.last n := (Equiv.symm_apply_eq σ).2 hσ.symm
      simp [this]
    · have : σ.symm i ≠ Fin.last n := fun h => hi (by rw [← σ.apply_symm_apply i, h, hσ])
      simp [hi, hM0 _ this]
  have hQl : ∀ i, Q i (Fin.last n) =
      if i = Fin.last n then L⁻¹ (Fin.last n) (Fin.last n) * M (Fin.last n) (Fin.last n)
      else 0 := by
    intro i
    rw [hQ, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)
      (fun k _ hk => by simp [hCl k, hk]) (by simp), hCl (Fin.last n)]
    by_cases hi : i = Fin.last n
    · subst hi
      simp
    · simp [hi, hLinv0 i hi]
  have hsq : (L⁻¹ (Fin.last n) (Fin.last n) * M (Fin.last n) (Fin.last n)) ^ 2 = 1 := by
    have := congrFun (congrFun hQtQ (Fin.last n)) (Fin.last n)
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)
      (fun k _ hk => by simp [hQl k, hk]) (by simp), Matrix.transpose_apply, hQl,
      Matrix.one_apply_eq] at this
    simpa [sq] using this
  have hpos : 0 < L⁻¹ (Fin.last n) (Fin.last n) := by
    have := hLp (Fin.last n)
    by_contra hneg
    have := not_lt.1 hneg
    nlinarith
  have h1 : L⁻¹ (Fin.last n) (Fin.last n) * M (Fin.last n) (Fin.last n) = 1 := by
    have hp : 0 < L⁻¹ (Fin.last n) (Fin.last n) * M (Fin.last n) (Fin.last n) :=
      mul_pos hpos (hMp _)
    nlinarith
  have hMLl : M (Fin.last n) (Fin.last n) = L (Fin.last n) (Fin.last n) := by
    have : L⁻¹ (Fin.last n) (Fin.last n) *
        (M (Fin.last n) (Fin.last n) - L (Fin.last n) (Fin.last n)) = 0 := by
      linear_combination h1 - hLll
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  refine ⟨fun a => ?_, fun b => ?_⟩
  · by_cases ha : a = Fin.last n
    · rw [ha, hσ, hMLl]
    · have hσa : σ a ≠ Fin.last n := fun h => ha (σ.injective (h.trans hσ.symm))
      rw [hM0 a ha, hL0 _ hσa]
  · have hQrow : ∀ j, Q (Fin.last n) j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) j
        (Fin.last n) := by
      intro j
      have := congrFun (congrFun hQtQ j) (Fin.last n)
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)
        (fun k _ hk => by simp [hQl k, hk]) (by simp), Matrix.transpose_apply, hQl] at this
      simpa [h1] using this
    have hCinv : C * M⁻¹.submatrix id σ.symm = 1 := by
      rw [hC, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
        Matrix.mul_nonsing_inv _ hMd, Matrix.submatrix_one_equiv]
    have hLQ : L⁻¹ = Q * M⁻¹.submatrix id σ.symm := by
      rw [hQ, Matrix.mul_assoc, hCinv, Matrix.mul_one]
    rw [hLQ, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)
      (fun k _ hk => by rw [hQrow k, Matrix.one_apply_ne hk, zero_mul]) (by simp), hQrow,
      Matrix.one_apply_eq, one_mul]
    simp

/-! ### Dynamic factor models (§15.30) -/

/-- Hansen, (15.35), p. 543 (corrected): the distributed lag `Λ(L)F_t = Σ_{j=0}^ℓ Λ_jF_{t−j}`
is a static loading on the stacked factor `F̄_t = (F_t′, …, F_{t−ℓ}′)′`:
`Λ(L)F_t = Λ̄F̄_t` with `Λ̄ = (Λ_0, Λ_1, …, Λ_ℓ)`, a `k × r(ℓ+1)` matrix. Hansen writes
`(Λ_1, …, Λ_ℓ)`, omitting the contemporaneous loading `Λ_0` (the stacked vector has `ℓ + 1`
blocks). -/
theorem eq_15_35 {k r : Type*} [Fintype r] (ℓ : ℕ) (Lam : ℕ → Matrix k r ℝ)
    (F : ℤ → r → ℝ) (t : ℤ) :
    ∑ j ∈ Finset.range (ℓ + 1), Lam j *ᵥ F (t - j) =
      (Matrix.of fun a (s : Fin (ℓ + 1) × r) => Lam s.1 a s.2) *ᵥ
        fun s => F (t - (s.1 : ℕ)) s.2 := by
  ext a
  rw [Finset.sum_apply, ← Fin.sum_univ_eq_sum_range (fun j => (Lam j *ᵥ F (t - j)) a)]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]

/-- Hansen, §15.30, p. 543: the coefficients `H_n = Σ_{i+j=n} C_jΛD_i` of the product
`C(L)ΛD(L)` of finite lag polynomials `C(L) = Σ_{j≤p} C_jL^j` and `D(L) = Σ_{i≤q} D_iL^i`. -/
noncomputable def dfmH {k r : Type*} [Fintype k] [Fintype r] (p q : ℕ) (C : ℕ → Matrix k k ℝ)
    (Lam : Matrix k r ℝ) (D : ℕ → Matrix r r ℝ) (n : ℕ) : Matrix k r ℝ :=
  ∑ j ∈ Finset.range (p + 1), ∑ i ∈ Finset.range (q + 1),
    if i + j = n then C j * Lam * D i else 0

/-- Hansen, §15.30, p. 543: with `X_t = ΛF_t + u_t` (15.32), `F_t = D(L)v_t` and
`C(L)u_t = e_t` (finite lag polynomials, `D(L)` standing for `A(L)⁻¹` of (15.33) and `C(L)` for
`B(L)` of (15.34)), `C(L)X_t = C(L)ΛD(L)v_t + e_t = Σ_n H_nv_{t−n} + e_t`. -/
theorem svar_dfm_lag {k r : Type*} [Fintype k] [Fintype r] (p q : ℕ) (C : ℕ → Matrix k k ℝ)
    (Lam : Matrix k r ℝ) (D : ℕ → Matrix r r ℝ) {X u e : ℤ → k → ℝ} {F v : ℤ → r → ℝ}
    (hX : ∀ t, X t = Lam *ᵥ F t + u t)
    (hF : ∀ t, F t = ∑ i ∈ Finset.range (q + 1), D i *ᵥ v (t - i))
    (hu : ∀ t, ∑ j ∈ Finset.range (p + 1), C j *ᵥ u (t - j) = e t) (t : ℤ) :
    ∑ j ∈ Finset.range (p + 1), C j *ᵥ X (t - j) =
      ∑ n ∈ Finset.range (p + q + 1), dfmH p q C Lam D n *ᵥ v (t - n) + e t := by
  have hL : ∑ j ∈ Finset.range (p + 1), C j *ᵥ X (t - j) =
      ∑ j ∈ Finset.range (p + 1), ∑ i ∈ Finset.range (q + 1),
        (C j * Lam * D i) *ᵥ v (t - ((i + j : ℕ) : ℤ)) + e t := by
    rw [← hu t, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hX, Matrix.mulVec_add, hF, Matrix.mulVec_sum, Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 2
    push_cast
    ring
  have hR : ∑ n ∈ Finset.range (p + q + 1), dfmH p q C Lam D n *ᵥ v (t - n) =
      ∑ j ∈ Finset.range (p + 1), ∑ i ∈ Finset.range (q + 1),
        (C j * Lam * D i) *ᵥ v (t - ((i + j : ℕ) : ℤ)) := by
    simp only [dfmH, Matrix.sum_mulVec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hmem : i + j ∈ Finset.range (p + q + 1) := by
      simp only [Finset.mem_range] at hi hj ⊢
      omega
    have hite : ∀ n : ℕ, (if i + j = n then C j * Lam * D i else 0) *ᵥ v (t - n) =
        if i + j = n then (C j * Lam * D i) *ᵥ v (t - ((i + j : ℕ) : ℤ)) else 0 := by
      intro n
      split_ifs with h
      · subst h
        rfl
      · simp
    simp only [hite]
    rw [Finset.sum_ite_eq]
    simp [hmem]
  rw [hL, hR]

/-- Hansen, (15.36), p. 543 (corrected): the static form of the dynamic factor model,
`C(L)X_t = HV_t + e_t` with `V_t = (v_t′, …, v_{t−p−q}′)′` stacking `p + q + 1` lags and
`H = (H_0, …, H_{p+q})`, a `k × r(p+q+1)` matrix (Hansen writes `k × rℓ` for a lag polynomial
`Λ(L)` with `ℓ` lags; the stacked vector has `ℓ + 1` blocks). -/
theorem eq_15_36 {k r : Type*} [Fintype k] [Fintype r] (p q : ℕ) (C : ℕ → Matrix k k ℝ)
    (Lam : Matrix k r ℝ) (D : ℕ → Matrix r r ℝ) {X u e : ℤ → k → ℝ} {F v : ℤ → r → ℝ}
    (hX : ∀ t, X t = Lam *ᵥ F t + u t)
    (hF : ∀ t, F t = ∑ i ∈ Finset.range (q + 1), D i *ᵥ v (t - i))
    (hu : ∀ t, ∑ j ∈ Finset.range (p + 1), C j *ᵥ u (t - j) = e t) (t : ℤ) :
    ∑ j ∈ Finset.range (p + 1), C j *ᵥ X (t - j) =
      (Matrix.of fun a (s : Fin (p + q + 1) × r) => dfmH p q C Lam D s.1 a s.2) *ᵥ
        (fun s => v (t - (s.1 : ℕ)) s.2) + e t := by
  rw [svar_dfm_lag p q C Lam D hX hF hu t, eq_15_35]

end Hansen.MultivariateTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Predictive regressions and local projections (Hansen §§15.14, 15.16–15.17, pp. 522–527,
and the proof of Theorem 15.12, pp. 544–545)

Bruce E. Hansen, *Econometrics* (2022).

* The companion (state-space) form of a VAR(p) path (`pred_companion_step`, Exercise 15.7): the
  stacked vector `ξ_t = (Y_t, …, Y_{t−p+1})` satisfies `ξ_t = c + Fξ_{t−1} + E_t`, and by
  iteration `ξ_{t+h} = Σ_{k<h} F^k(c + E_{t+h−k}) + F^hξ_t` (`pred_companion_iter`).
* Hansen, **Theorem 15.12** (p. 522) (`theorem_15_12`): if `Y_t` is a VAR(p) path then
  `Y_{t+h} = b_0 + B_1Y_t + ⋯ + B_pY_{t−p+1} + u_t` with `b_0 = (Σ_{k<h}Θ_k)a_0`,
  `B_j` the `(1, j)` block of `F^h`, and `u_t = Σ_{k=0}^{h−1} Θ_k e_{t+h−k}` a moving average of
  order `h − 1` in the innovations; the leading coefficient is `B_1 = Θ_h = IRF(h)`
  (`pred_B_zero`). If the future innovations are uncorrelated with the regressors
  (`E e_s = 0`, `E e_{a,s}Y_{b,r} = 0` for `r < s`), `u_t` is orthogonal to
  `(1, Y_t, …, Y_{t−p+1})` (`theorem_15_12_orth`), so `(b_0, B_1, …, B_p)` solve the normal
  equations of the `h`-step predictive regression; with `Q > 0` they are the projection
  coefficients (Hayashi's `eq_2_9_6`, `pred_proj_unique`).
* §15.16 local projections: the population value of the local-projection estimator
  `IRF(h) = B̂_1` is `Θ_h` (`pred_local_projection`).
* §15.17 regression on residuals (Chang–Sakata): `Y_{t+h} = μ + Θ_he_t + v_{t+h}` with
  `v_{t+h} = Σ_{ℓ<h}Θ_ℓe_{t+h−ℓ} + Σ_{ℓ>h}Θ_ℓe_{t+h−ℓ}` (`pred_chang_sakata`).

**Correction (proof of Theorem 15.12, p. 545).** After the first substitution the coefficient of
`Y_{t+h−p−1}` is printed `A_pA_p`; it is `A_1A_p` (`pred_two_last`, the two-step coefficients
`pred_two`; counterexample `pred_two_printed_false`). The errors are printed `A_1e_{t−1} + e_t`
where `A_1e_{t+h−1} + e_{t+h}` is meant (the timing of `theorem_15_12`).
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory ProbabilityTheory Econometrics.ErgodicStationary
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Companion form of a VAR(p) path -/

/-- Exercise 15.7 / §15.7: the stacked vector `ξ_t = (Y_t, Y_{t−1}, …, Y_{t−q})` of a path. -/
def predStack (q : ℕ) (y : ℤ → ι → ℝ) (t : ℤ) : Fin (q + 1) × ι → ℝ :=
  fun r => y (t - (r.1 : ℕ)) r.2

/-- The first-block embedding `(v, 0, …, 0)` of `v ∈ ℝ^ι`. -/
def predTop (q : ℕ) (v : ι → ℝ) : Fin (q + 1) × ι → ℝ :=
  fun r => if (r.1 : ℕ) = 0 then v r.2 else 0

/-- Hansen, Exercise 15.7 (p. 546), the VAR(1) (companion) form of a VAR(p): if
`y_t = a_0 + Σ_{i=0}^{q} A_{i+1}y_{t−1−i} + e_t` then `ξ_t = (a_0, 0, …) + Fξ_{t−1} + (e_t, 0, …)`
with `F` the companion matrix (F5's `varCompanion`). -/
theorem pred_companion_step {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ} {a0 : ι → ℝ} {y e : ℤ → ι → ℝ}
    (hvar : ∀ t, y t = a0 + ∑ i ∈ Finset.range (q + 1), Φ (i + 1) *ᵥ y (t - 1 - i) + e t)
    (t : ℤ) :
    predStack q y t = predTop q a0 + varCompanion q Φ *ᵥ predStack q y (t - 1) +
      predTop q (e t) := by
  funext r
  obtain ⟨i, a⟩ := r
  simp only [Pi.add_apply, predTop, predStack]
  by_cases hi : (i : ℕ) = 0
  · have hi' : i = 0 := Fin.ext hi
    simp only [hi, ↓reduceIte, Nat.cast_zero, sub_zero]
    rw [hvar t]
    simp only [Pi.add_apply]
    congr 2
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
      ← Fin.sum_univ_eq_sum_range (fun i => (Φ (i + 1) *ᵥ y (t - 1 - i)) a)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [varCompanion, hi', predStack, Matrix.mulVec, dotProduct, sub_sub]
  · have hi' : i ≠ 0 := fun h => hi (by simp [h])
    simp only [hi, ↓reduceIte, zero_add, add_zero]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin (q + 1))]
    · rw [Finset.sum_eq_single a]
      · simp only [varCompanion, Matrix.of_apply, hi, ↓reduceIte,
          show (i : ℕ) - 1 + 1 = i by omega, and_self, one_mul]
        congr 1
        push_cast [show 1 ≤ (i : ℕ) by omega]
        ring
      · intro c _ hc
        simp [varCompanion, hi', Ne.symm hc]
      · simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun c _ => ?_
      have : ¬ ((k : ℕ) + 1 = i) := fun h => hk (Fin.ext (by simp only; omega))
      simp [varCompanion, hi', this]
    · simp

/-- Iterating the companion form: `ξ_{t+h} = Σ_{k<h} F^k(c + E_{t+h−k}) + F^hξ_t`. -/
theorem pred_companion_iter {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ} {a0 : ι → ℝ} {y e : ℤ → ι → ℝ}
    (hvar : ∀ t, y t = a0 + ∑ i ∈ Finset.range (q + 1), Φ (i + 1) *ᵥ y (t - 1 - i) + e t)
    (t : ℤ) (h : ℕ) :
    predStack q y (t + h) = ∑ k ∈ Finset.range h, (varCompanion q Φ ^ k) *ᵥ
      (predTop q a0 + predTop q (e (t + h - k))) + (varCompanion q Φ ^ h) *ᵥ predStack q y t := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hs := pred_companion_step hvar (t + (h + 1 : ℕ))
    rw [show t + ((h + 1 : ℕ) : ℤ) - 1 = t + h by push_cast; ring, ih] at hs
    rw [hs, Finset.sum_range_succ', pow_zero, Matrix.one_mulVec, pow_succ',
      ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_mulVec, ← pow_succ', Nat.cast_zero, sub_zero]
    have e1 : ∀ k ∈ Finset.range h, (varCompanion q Φ ^ (k + 1)) *ᵥ
        (predTop q a0 + predTop q (e (t + h - k))) = (varCompanion q Φ ^ (k + 1)) *ᵥ
        (predTop q a0 + predTop q (e (t + ((h + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)))) := by
      intro k _
      congr 4
      push_cast
      ring
    rw [Finset.sum_congr rfl e1]
    abel

/-- The `(1, j)` block of `F^h`: the coefficient `B_{j+1}` of `Y_{t−j}` in the `h`-step
predictive regression (15.12). -/
noncomputable def predB (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (h : ℕ) (j : Fin (q + 1)) :
    Matrix ι ι ℝ :=
  Matrix.of fun a b => (varCompanion q Φ ^ h) (0, a) (j, b)

/-- Hansen, Theorem 15.12 (p. 522): the leading coefficient is `B_1 = Θ_h = IRF(h)`. -/
theorem pred_B_zero (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (h : ℕ) : predB q Φ h 0 = varPsi q Φ h := by
  ext a b
  rfl

/-- The top block of `F^kv`. -/
theorem pred_top_pow (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (k : ℕ) (v : Fin (q + 1) × ι → ℝ)
    (a : ι) : ((varCompanion q Φ ^ k) *ᵥ v) (0, a) = ∑ j : Fin (q + 1), (predB q Φ k j *ᵥ
      fun b => v (j, b)) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rfl

/-- Hansen, **Theorem 15.12** (p. 522): for a VAR(p) path,
`Y_{t+h} = b_0 + Σ_{j=0}^{q} B_{j+1}Y_{t−j} + u_t` with `b_0 = (Σ_{k<h}Θ_k)a_0`,
`u_t = Σ_{k=0}^{h−1}Θ_ke_{t+h−k}` (an MA(h−1) in the innovations) and `B_1 = Θ_h`. -/
theorem theorem_15_12 {q : ℕ} {Φ : ℕ → Matrix ι ι ℝ} {a0 : ι → ℝ} {y e : ℤ → ι → ℝ}
    (hvar : ∀ t, y t = a0 + ∑ i ∈ Finset.range (q + 1), Φ (i + 1) *ᵥ y (t - 1 - i) + e t)
    (t : ℤ) (h : ℕ) :
    y (t + h) = (∑ k ∈ Finset.range h, varPsi q Φ k) *ᵥ a0 +
      ∑ j : Fin (q + 1), predB q Φ h j *ᵥ y (t - (j : ℕ)) +
        ∑ k ∈ Finset.range h, varPsi q Φ k *ᵥ e (t + h - k) ∧
      predB q Φ h 0 = varPsi q Φ h := by
  refine ⟨?_, pred_B_zero q Φ h⟩
  funext a
  have hit := congrFun (pred_companion_iter hvar t h) (0, a)
  simp only [predStack, Fin.val_zero, Nat.cast_zero, sub_zero, Pi.add_apply,
    Finset.sum_apply] at hit
  rw [hit]
  have h1 : ∀ c ∈ Finset.range h, ((varCompanion q Φ ^ c) *ᵥ
      (predTop q a0 + predTop q (e (t + h - c)))) (0, a) =
      (varPsi q Φ c *ᵥ a0) a + (varPsi q Φ c *ᵥ e (t + h - c)) a := by
    intro c _
    rw [pred_top_pow, Fin.sum_univ_succ, pred_B_zero]
    simp [predTop, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, pred_top_pow]
  have h2 : ∑ j : Fin (q + 1), (predB q Φ h j *ᵥ fun b => predStack q y t (j, b)) a =
      ∑ j : Fin (q + 1), (predB q Φ h j *ᵥ y (t - (j : ℕ))) a := rfl
  rw [h2]
  simp only [Pi.add_apply, Matrix.sum_mulVec, Finset.sum_apply]
  ring

/-- The two-step coefficients (first substitution in the proof of Theorem 15.12, p. 545):
`B_{j+1} = A_1A_{j+1} + A_{j+2}` for `j < q`. -/
theorem pred_two (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (j : Fin (q + 1)) (hj : (j : ℕ) < q) :
    predB q Φ 2 j = Φ 1 * Φ ((j : ℕ) + 1) + Φ ((j : ℕ) + 2) := by
  ext a b
  simp only [predB, Matrix.of_apply, pow_two, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.add_apply]
  rw [Fin.sum_univ_succ]
  simp only [varCompanion, Matrix.of_apply, Fin.val_zero, ↓reduceIte, Fin.val_succ,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add]
  congr 1
  rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin q)]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      simp [hc]
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun c _ => ?_
    have : (j : ℕ) ≠ (k : ℕ) := fun h => hk (Fin.ext (by simp only; omega))
    simp [this]
  · simp

/-- The last two-step coefficient (proof of Theorem 15.12, p. 545): the coefficient of
`Y_{t+h−p−1}` after the first substitution is `A_1A_p`. -/
theorem pred_two_last (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) :
    predB q Φ 2 (Fin.last q) = Φ 1 * Φ (q + 1) := by
  ext a b
  simp only [predB, Matrix.of_apply, pow_two, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Fin.sum_univ_succ]
  simp only [varCompanion, Matrix.of_apply, Fin.val_zero, ↓reduceIte, Fin.val_succ,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, Fin.val_last]
  have hz : ∀ k : Fin q, ∑ c, Φ ((k : ℕ) + 1 + 1) a c *
      (if q + 1 = (k : ℕ) + 1 ∧ c = b then (1 : ℝ) else 0) = 0 := fun k =>
    Finset.sum_eq_zero fun c _ => by
      simp [show q ≠ (k : ℕ) by omega]
  simp only [hz, Finset.sum_const_zero, add_zero]

/-- Hansen prints the coefficient `A_pA_p` (p. 545); it is false: for `m = 1`, `p = 2`,
`A_1 = 1`, `A_2 = 2` the coefficient is `A_1A_2 = 2 ≠ 4 = A_2A_2`. -/
theorem pred_two_printed_false : ∃ Φ : ℕ → Matrix (Fin 1) (Fin 1) ℝ,
    predB 1 Φ 2 (Fin.last 1) ≠ Φ 2 * Φ 2 := by
  refine ⟨fun ℓ => !![if ℓ = 1 then (1 : ℝ) else 2], fun h => ?_⟩
  rw [pred_two_last] at h
  have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) h
  simp [Matrix.mul_apply] at this

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Hansen, Theorem 15.12 (p. 522), projection: if the VAR(p) equation holds almost surely and the
innovations are mean zero and uncorrelated with the past (`E e_{a,s} = 0`,
`E e_{a,s}Y_{b,r} = 0` for `r < s`), the predictive-regression error
`u_t = Σ_{k<h}Θ_ke_{t+h−k}` has mean zero and is uncorrelated with the regressors
`Y_t, …, Y_{t−q}`: `(b_0, B_1, …, B_p)` satisfy the normal equations of (15.12). -/
theorem theorem_15_12_orth {Y e : ℤ → Ω → ι → ℝ} {q : ℕ} (Φ : ℕ → Matrix ι ι ℝ)
    (he0 : ∀ s a, ∫ ω, e s ω a ∂P = 0)
    (heY : ∀ s r, r < s → ∀ a b, ∫ ω, e s ω a * Y r ω b ∂P = 0)
    (hint : ∀ s a, Integrable (fun ω => e s ω a) P)
    (hintY : ∀ s r a b, Integrable (fun ω => e s ω a * Y r ω b) P) (t : ℤ) (h : ℕ) (a : ι) :
    ∫ ω, (∑ k ∈ Finset.range h, varPsi q Φ k *ᵥ e (t + h - k) ω) a ∂P = 0 ∧
      ∀ (j : ℕ) (b : ι), ∫ ω, (∑ k ∈ Finset.range h, varPsi q Φ k *ᵥ e (t + h - k) ω) a *
        Y (t - j) ω b ∂P = 0 := by
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine ⟨?_, fun j b => ?_⟩
  · rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun c _ =>
      (hint _ c).const_mul _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_finsetSum _ fun c _ => (hint _ c).const_mul _]
    exact Finset.sum_eq_zero fun c _ => by rw [integral_const_mul, he0, mul_zero]
  · simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun c _ => by
      simp only [mul_assoc]; exact (hintY _ _ c b).const_mul _]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [integral_finsetSum _ fun c _ => by
      simp only [mul_assoc]; exact (hintY _ _ c b).const_mul _]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [mul_assoc]
    rw [integral_const_mul, heY _ _ (by rw [Finset.mem_range] at hk; omega), mul_zero]

/-- Hansen, §15.16 (p. 525), local projections: the population coefficient of the leading
regressor `Y_t` in the `h`-step predictive regression of a VAR(p) is `Θ_h = IRF(h)`, the target
of the local-projection estimator `IRF(h) = B̂_1` (Jordà). -/
theorem pred_local_projection (q : ℕ) (Φ : ℕ → Matrix ι ι ℝ) (h : ℕ) :
    predB q Φ h 0 = varPsi q Φ h ∧ varPsi q Φ h = maCoef (varLag q Φ) h :=
  ⟨pred_B_zero q Φ h, (ma_coef_eq_varPsi q Φ h).symm⟩

omit [DecidableEq ι] in
/-- Hansen, §15.17 (p. 526), the Chang–Sakata regression: in the Wold representation
`Y_{t+h} = μ + Θ_he_t + v_{t+h}` with
`v_{t+h} = Σ_{ℓ=0}^{h−1}Θ_ℓe_{t+h−ℓ} + Σ_{ℓ≥h+1}Θ_ℓe_{t+h−ℓ}`. -/
theorem pred_chang_sakata {Θ : ℕ → Matrix ι ι ℝ} (μ : ι → ℝ) {e : ℤ → ι → ℝ} (t : ℤ) (h : ℕ)
    (hS : Summable fun ℓ : ℕ => Θ ℓ *ᵥ e (t + h - ℓ)) :
    μ + ∑' ℓ : ℕ, Θ ℓ *ᵥ e (t + h - ℓ) = μ + Θ h *ᵥ e t +
      (∑ ℓ ∈ Finset.range h, Θ ℓ *ᵥ e (t + h - ℓ) +
        ∑' ℓ : ℕ, Θ (ℓ + (h + 1)) *ᵥ e (t + h - ((ℓ + (h + 1) : ℕ) : ℤ))) := by
  rw [← hS.sum_add_tsum_nat_add (h + 1), Finset.sum_range_succ]
  simp only [show (t + h - h : ℤ) = t by ring]
  abel

end Hansen.MultivariateTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises (Hansen §15.32, pp. 545–548)

Bruce E. Hansen, *Econometrics* (2022), Exercises 15.1–15.12, 15.17, 15.18 and 15.20 (the
analytic parts).

* 15.1–15.2 stability: an eigenvalue of a real `2 × 2` matrix solves its characteristic quadratic
  (`ex15_eig_two`), and a real monic quadratic `μ² + pμ + r` has all roots in the open unit disc
  when `r < 1` and `|p| < 1 + r` (`ex15_quad_stable`). Hence (a) and (c) are stable
  (`exercise_15_1_a`, eigenvalues `0.9, 0.5`: `exercise_15_1_a_eigen`; `exercise_15_1_c`,
  eigenvalues `0.8 ± 0.4i`) and the VAR(1) solutions are strictly stationary and ergodic
  (`exercise_15_1_a_stationary`, `exercise_15_1_c_stationary`, Theorem 15.6); (b) has the
  eigenvalue `1.2` (`exercise_15_1_b`). For 15.2 the companion eigenvalues solve
  `(μ² − 0.5μ − 0.3)(μ² − 0.1μ − 0.5) = 0` (`exercise_15_2`), so the VAR(2) is stationary
  (`exercise_15_2_stationary`).
* 15.3 `Y_t = (A + B)Y_{t−1} − BAY_{t−2} + e_t` (`exercise_15_3`); 15.4 diagonal lag matrices
  (`exercise_15_4`) and diagonal error covariance (`exercise_15_4_cov`); 15.5 `Θ_h = A^h`
  (`exercise_15_5`); 15.6 `Θ_1, …, Θ_4` of a VAR(2) (`exercise_15_6`); 15.7 the companion form
  (`exercise_15_7_companion`) and `IRF(h) = S′F^hS = Θ_h` (`exercise_15_7_irf`).
* 15.8–15.9 Granger non-causality in a VAR(2) (`ex15_noGrangerCause`): `Y_j ↛ Y_i` iff
  `(A_1)_{ij} = (A_2)_{ij} = 0` (`exercise_15_8`), both directions iff `A_1, A_2` diagonal
  (`exercise_15_9`); 15.10 the parameter counts (`exercise_15_10`).
* 15.11 `chol(Σ̂)` by recursive least squares: the regression coefficients and residual
  variances of `ê_2` on `ê_1` and of `ê_3` on `(ê_1, ê_2)` give the rows of the Cholesky factor
  (`exercise_15_11_two`, `exercise_15_11_three_coef`, `exercise_15_11_three`).
* 15.12 the `2 × 2` Cholesky factor (`exercise_15_12_a`, `exercise_15_12_b`), the upper
  triangular factor (`exercise_15_12_c`, `exercise_15_12_e_reorder`), and the two OIRFs
  `[[1, 0], [1.8, 0.6]]` and `[[0.6, 0.8], [0.6, 1.8]]` (`exercise_15_12_d`, `exercise_15_12_e`),
  which differ (`exercise_15_12_f`).
* 15.17 (investment, prices, GDP, funds rate): the matrix `A` and the order condition
  `6 + 4 = 10` (`exercise_15_17_a`); identification when `a₃₁ ≠ 0` (`exercise_15_17_b`, after
  `ex15_17_eqs`) and failure when `a₃₁ = 0` (`exercise_15_17_b_a31_zero`); output and prices are
  simultaneous (`exercise_15_17_c`, from `ex15_simultaneous`).
* 15.18 Kilian's system: `A` and the count `3 + 3 = 6` (`exercise_15_18_a`); identified if
  `a₃₁ ≠ 0` (`exercise_15_18_b`, after `ex15_18_eqs`), not if `a₃₁ = 0`
  (`exercise_15_18_b_a31_zero`).
* 15.20 the long-run restrictions say `C` is lower triangular (`exercise_15_20_a`), and `C` is
  then unique, so the model is identified (`exercise_15_20_b`).

**Corrections and precisions.**
* Exercise 15.12(a), p. 546: the covariance matrix is printed `[[σ₁², ρσ₁σ₂], [ρσ₁σ₂, σ₁²]]`;
  the `(2, 2)` entry must be `σ₂²` (part (b)'s "special case `σ₁² = 1` and `σ₂² = 1`"). The
  printed matrix differs from the covariance matrix of `(Y₁, Y₂)` whenever `σ₁ ≠ σ₂`
  (`exercise_15_12_a_printed`); the Cholesky factor of the corrected matrix is
  `[[σ₁, 0], [ρσ₂, σ₂√(1 − ρ²)]]` (`exercise_15_12_a`).
* Exercise 15.1(b): "`Y_t` is not strictly stationary" holds in the sense that there is no
  solution with time-invariant second moments in which `Y_{t−1}` is uncorrelated with `e_t`
  (`exercise_15_1_b_no_stationary_solution`, whenever `var((1, 1)′e_t) > 0`); an explosive VAR
  does have a stationary non-causal solution `−Σ_{ℓ≥1}A^{−ℓ}e_{t+ℓ}`.
* Exercise 15.4: the joint error covariance is diagonal because independent innovations are
  uncorrelated; for the second-moment matrix `E[ee′]` this uses the zero means
  (`exercise_15_4_cov`).

Not formalised: Exercises 15.13–15.16 and 15.19, 15.17(d)–(e), 15.18(c)–(d) and 15.20(c)–(e)
(estimation with FRED-QD/FRED-MD/Kilian data and interpretation); the judgment in 15.10 is
recorded only through the counts.
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory ProbabilityTheory Econometrics.ErgodicStationary
open scoped Matrix

/-! ### Exercises 15.1–15.2: stability -/

/-- Hansen, Exercise 15.1, p. 545: (helper) an eigenvalue `μ ∈ ℂ` of a real `2 × 2` matrix
`[[a, b], [c, d]]` is a root of its characteristic polynomial: `(μ − a)(μ − d) − bc = 0`. -/
theorem ex15_eig_two {a b c d : ℝ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom)) μ) :
    (μ - a) * (μ - d) - b * c = 0 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hev := hv.apply_eq_smul
  rw [Matrix.toLin'_apply] at hev
  have h0 := congrFun hev 0
  have h1 := congrFun hev 1
  simp only [Matrix.mulVec, dotProduct, Fin.isValue, Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Complex.ofRealHom_eq_coe,
    Fin.sum_univ_two, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0 h1
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv.2
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases hne with h | h
  · refine (mul_left_inj' h).1 ?_
    linear_combination (d - μ) * h0 - b * h1
  · refine (mul_left_inj' h).1 ?_
    linear_combination (a - μ) * h1 - c * h0

/-- Hansen, Exercise 15.1, p. 545: (helper, also for 15.2) the Schur–Cohn (Jury) test for a
real monic quadratic: if `μ ∈ ℂ` solves `μ² + pμ + r = 0` with `r < 1`, `1 + p + r > 0` and
`1 − p + r > 0`, then `|μ| < 1`. (A real root `x` has `|x| < 1` because the quadratic is positive
at `±1` and monotone beyond; a non-real root has `Re μ = −p/2` and `|μ|² = r`.) -/
theorem ex15_quad_stable {p r : ℝ} {μ : ℂ} (hμ : μ ^ 2 + p * μ + r = 0) (hr : r < 1)
    (h1 : 0 < 1 + p + r) (h2 : 0 < 1 - p + r) : ‖μ‖ < 1 := by
  have hre := congrArg Complex.re hμ
  have him := congrArg Complex.im hμ
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re, Complex.add_im, Complex.mul_im, add_zero,
    Complex.zero_im] at hre him
  have hn : ‖μ‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    by_cases hy : μ.im = 0
    · rw [hy] at hre ⊢
      have hlo : -1 < μ.re := by
        by_contra hc
        push Not at hc
        nlinarith
      have hhi : μ.re < 1 := by
        by_contra hc
        push Not at hc
        nlinarith
      nlinarith
    · have hx : 2 * μ.re + p = 0 := by
        have : μ.im * (2 * μ.re + p) = 0 := by linear_combination him
        exact (mul_eq_zero.1 this).resolve_left hy
      have : μ.re * μ.re + μ.im * μ.im = r := by linear_combination -hre + μ.re * hx
      linarith
  nlinarith [norm_nonneg μ]

/-- Hansen, Exercise 15.1, p. 545: (helper) a real `2 × 2` matrix `[[a, b], [c, d]]` is stable
when its determinant `δ = ad − bc` and trace `τ = a + d` satisfy `δ < 1` and `|τ| < 1 + δ`. -/
theorem ex15_stable_two {a b c d : ℝ} (hr : a * d - b * c < 1)
    (h1 : 0 < 1 - (a + d) + (a * d - b * c)) (h2 : 0 < 1 + (a + d) + (a * d - b * c)) :
    LS.TimeSeries.lss_IsStable (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro μ hμ
  have h := ex15_eig_two hμ
  refine ex15_quad_stable (p := -(a + d)) (r := a * d - b * c) ?_ hr (by linarith)
    (by linarith)
  push_cast
  linear_combination h

/-- Hansen, Exercise 15.1(a), p. 545: the eigenvalues of `A = [[0.7, 0.2], [0.2, 0.7]]` are
`0.9` and `0.5`. -/
theorem exercise_15_1_a_eigen {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin'
      ((!![7 / 10, 2 / 10; 2 / 10, 7 / 10] : Matrix (Fin 2) (Fin 2) ℝ).map
        Complex.ofRealHom)) μ) :
    μ = 9 / 10 ∨ μ = 1 / 2 := by
  have h := ex15_eig_two hμ
  have h' : (μ - 9 / 10) * (μ - 1 / 2) = 0 := by
    push_cast at h
    linear_combination h
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact Or.inl (sub_eq_zero.1 h0)
  · exact Or.inr (sub_eq_zero.1 h0)

/-- Hansen, Exercise 15.1(a), p. 545: `A = [[0.7, 0.2], [0.2, 0.7]]` is stable (its eigenvalues
`0.9` and `0.5` lie inside the unit circle). -/
theorem exercise_15_1_a :
    LS.TimeSeries.lss_IsStable (!![7 / 10, 2 / 10; 2 / 10, 7 / 10] : Matrix (Fin 2) (Fin 2) ℝ) :=
  ex15_stable_two (by norm_num) (by norm_num) (by norm_num)

/-- Hansen, Exercise 15.1(b), p. 545: `A = [[0.8, 0.4], [0.4, 0.8]]` is **not** stable: `1.2` is
an eigenvalue, with eigenvector `(1, 1)`. -/
theorem exercise_15_1_b :
    ¬ LS.TimeSeries.lss_IsStable (!![4 / 5, 2 / 5; 2 / 5, 4 / 5] : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have hev : Module.End.HasEigenvalue (Matrix.toLin'
      ((!![4 / 5, 2 / 5; 2 / 5, 4 / 5] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom))
      (6 / 5) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun _ => 1) ⟨?_, ?_⟩
    · rw [Module.End.mem_genEigenspace_one, Matrix.toLin'_apply]
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · exact fun h0 => one_ne_zero (congrFun h0 0)
  have := h _ hev
  norm_num at this

/-- Hansen, Exercise 15.1(c), p. 545: `A = [[0.8, 0.4], [−0.4, 0.8]]` is stable: its eigenvalues
`0.8 ± 0.4i` have modulus `√0.8 < 1`. -/
theorem exercise_15_1_c :
    LS.TimeSeries.lss_IsStable (!![4 / 5, 2 / 5; -2 / 5, 4 / 5] : Matrix (Fin 2) (Fin 2) ℝ) :=
  ex15_stable_two (by norm_num) (by norm_num) (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, Exercise 15.1(a), p. 545: the answer: with `A = [[0.7, 0.2], [0.2, 0.7]]` and any
strictly stationary ergodic integrable innovation sequence `e_t` (an i.i.d. integrable sequence
qualifies), the VAR(1) solution `Y_t = μ + Σ_ℓ A^ℓe_{t−ℓ}` is strictly stationary and ergodic and
solves `Y_t = a_0 + AY_{t−1} + e_t` almost surely (Theorem 15.6). -/
theorem exercise_15_1_a_stationary {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℤ → Ω → EuclideanSpace ℝ (Fin 2)} (he : ∀ t, Measurable (e t))
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hint : Integrable (e 0) P)
    (a0 : Fin 2 → ℝ) :
    IsStrictlyStationary P (varSol 0 (fun _ => !![7 / 10, 2 / 10; 2 / 10, 7 / 10]) a0 e) ∧
      IsErgodicProc P (varSol 0 (fun _ => !![7 / 10, 2 / 10; 2 / 10, 7 / 10]) a0 e) ∧
      ∀ t, ∀ᵐ ω ∂P, ∀ a,
        varSol 0 (fun _ => !![7 / 10, 2 / 10; 2 / 10, 7 / 10]) a0 e t ω a = a0 a +
          (!![7 / 10, 2 / 10; 2 / 10, 7 / 10] *ᵥ
            (varSol 0 (fun _ => !![7 / 10, 2 / 10; 2 / 10, 7 / 10]) a0 e (t - 1) ω).ofLp) a +
          e t ω a := by
  obtain ⟨-, -, h2, h3, h4⟩ := theorem_15_6 he hst herg hint exercise_15_1_a a0
  exact ⟨h2, h3, h4⟩

/-- Hansen, Exercise 15.1(c), p. 545: the answer: with `A = [[0.8, 0.4], [−0.4, 0.8]]` the
VAR(1) solution is strictly stationary and ergodic and solves the VAR almost surely, for any
strictly stationary ergodic integrable innovations (Theorem 15.6). -/
theorem exercise_15_1_c_stationary {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℤ → Ω → EuclideanSpace ℝ (Fin 2)} (he : ∀ t, Measurable (e t))
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hint : Integrable (e 0) P)
    (a0 : Fin 2 → ℝ) :
    IsStrictlyStationary P (varSol 0 (fun _ => !![4 / 5, 2 / 5; -2 / 5, 4 / 5]) a0 e) ∧
      IsErgodicProc P (varSol 0 (fun _ => !![4 / 5, 2 / 5; -2 / 5, 4 / 5]) a0 e) ∧
      ∀ t, ∀ᵐ ω ∂P, ∀ a,
        varSol 0 (fun _ => !![4 / 5, 2 / 5; -2 / 5, 4 / 5]) a0 e t ω a = a0 a +
          (!![4 / 5, 2 / 5; -2 / 5, 4 / 5] *ᵥ
            (varSol 0 (fun _ => !![4 / 5, 2 / 5; -2 / 5, 4 / 5]) a0 e (t - 1) ω).ofLp) a +
          e t ω a := by
  obtain ⟨-, -, h2, h3, h4⟩ := theorem_15_6 he hst herg hint exercise_15_1_c a0
  exact ⟨h2, h3, h4⟩

/-- Hansen, Exercise 15.1(b), p. 545: the answer made precise: with `A = [[0.8, 0.4], [0.4, 0.8]]`
there is **no** solution `Y_t` of `Y_t = AY_{t−1} + e_t` (a.s.) with finite and time-invariant
second moments `E[Y_{it}Y_{jt}]` and with `Y_{t−1}` uncorrelated with `e_t`
(`E[Y_{i,t−1}e_{jt}] = 0`, as when `e` is i.i.d. with mean zero and `Y_{t−1}` is a function of
past shocks), as soon as `E[((1, 1)′e_t)²] > 0` at one date. Indeed `z_t = Y_{1t} + Y_{2t}`
satisfies `z_t = 1.2z_{t−1} + u_t`, `u_t = e_{1t} + e_{2t}`, so
`E z_t² = 1.44 E z_{t−1}² + E u_t²`, impossible with `E z_t² = E z_{t−1}² ≥ 0`.
(An explosive VAR does have a stationary but non-causal solution `Y_t = −Σ_{ℓ≥1}A^{−ℓ}e_{t+ℓ}`,
in which `Y_{t−1}` is correlated with `e_t`; so "not stationary" in Hansen's intended answer
means: no stationary solution driven by past shocks.) -/
theorem exercise_15_1_b_no_stationary_solution {P : Measure Ω} {e : ℤ → Fin 2 → Ω → ℝ} {t0 : ℤ}
    (he : ∀ i, MemLp (e t0 i) 2 P) (hpos : 0 < ∫ ω, (e t0 0 ω + e t0 1 ω) ^ 2 ∂P) :
    ¬ ∃ Y : ℤ → Fin 2 → Ω → ℝ, (∀ t i, MemLp (Y t i) 2 P) ∧
      (∀ t i j, ∫ ω, Y t i ω * Y t j ω ∂P = ∫ ω, Y 0 i ω * Y 0 j ω ∂P) ∧
      (∀ t i j, ∫ ω, Y (t - 1) i ω * e t j ω ∂P = 0) ∧
      ∀ t, ∀ᵐ ω ∂P, (fun i => Y t i ω) =
        (!![4 / 5, 2 / 5; 2 / 5, 4 / 5] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun i => Y (t - 1) i ω) +
          fun i => e t i ω := by
  rintro ⟨Y, hY, hst, horth, hvar⟩
  have hII : ∀ t i j, Integrable (fun ω => Y t i ω * Y t j ω) P := fun t i j =>
    (hY t i).integrable_mul (hY t j)
  have hIE : ∀ i j, Integrable (fun ω => Y (t0 - 1) i ω * e t0 j ω) P := fun i j =>
    (hY (t0 - 1) i).integrable_mul (he j)
  have hEE : ∀ i j, Integrable (fun ω => e t0 i ω * e t0 j ω) P := fun i j =>
    (he i).integrable_mul (he j)
  -- the second moment of `z_t = Y_{1t} + Y_{2t}`
  have hz2 : ∀ t, ∫ ω, (Y t 0 ω + Y t 1 ω) ^ 2 ∂P = ∫ ω, Y t 0 ω * Y t 0 ω ∂P +
      2 * ∫ ω, Y t 0 ω * Y t 1 ω ∂P + ∫ ω, Y t 1 ω * Y t 1 ω ∂P := by
    intro t
    have hf : (fun ω => (Y t 0 ω + Y t 1 ω) ^ 2) = fun ω =>
        (Y t 0 ω * Y t 0 ω + 2 * (Y t 0 ω * Y t 1 ω)) + Y t 1 ω * Y t 1 ω := by
      funext ω
      ring
    have I1 : Integrable (fun ω => Y t 0 ω * Y t 0 ω + 2 * (Y t 0 ω * Y t 1 ω)) P :=
      (hII t 0 0).add ((hII t 0 1).const_mul 2)
    rw [hf, integral_add I1 (hII t 1 1), integral_add (hII t 0 0) ((hII t 0 1).const_mul 2),
      integral_const_mul]
  have hconst : ∫ ω, (Y t0 0 ω + Y t0 1 ω) ^ 2 ∂P =
      ∫ ω, (Y (t0 - 1) 0 ω + Y (t0 - 1) 1 ω) ^ 2 ∂P := by
    rw [hz2, hz2, hst t0, hst t0, hst t0, hst (t0 - 1), hst (t0 - 1), hst (t0 - 1)]
  -- the recursion `z_t = 1.2 z_{t−1} + u_t`
  have hrec : ∀ᵐ ω ∂P, (Y t0 0 ω + Y t0 1 ω) ^ 2 =
      36 / 25 * (Y (t0 - 1) 0 ω + Y (t0 - 1) 1 ω) ^ 2 +
        12 / 5 * (Y (t0 - 1) 0 ω * e t0 0 ω + Y (t0 - 1) 0 ω * e t0 1 ω +
          Y (t0 - 1) 1 ω * e t0 0 ω + Y (t0 - 1) 1 ω * e t0 1 ω) +
        (e t0 0 ω + e t0 1 ω) ^ 2 := by
    filter_upwards [hvar t0] with ω hω
    have h0 := congrFun hω 0
    have h1 := congrFun hω 1
    simp only [Fin.isValue, Matrix.cons_mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_mulVec,
      Pi.add_apply] at h0 h1
    rw [h0, h1]
    ring
  have hIz : Integrable (fun ω => (Y (t0 - 1) 0 ω + Y (t0 - 1) 1 ω) ^ 2) P :=
    ((hY (t0 - 1) 0).add (hY (t0 - 1) 1)).integrable_sq
  have hIu : Integrable (fun ω => (e t0 0 ω + e t0 1 ω) ^ 2) P :=
    ((he 0).add (he 1)).integrable_sq
  have hcross : Integrable (fun ω => Y (t0 - 1) 0 ω * e t0 0 ω + Y (t0 - 1) 0 ω * e t0 1 ω +
      Y (t0 - 1) 1 ω * e t0 0 ω + Y (t0 - 1) 1 ω * e t0 1 ω) P :=
    (((hIE 0 0).add (hIE 0 1)).add (hIE 1 0)).add (hIE 1 1)
  have I4 : Integrable (fun ω => 36 / 25 * (Y (t0 - 1) 0 ω + Y (t0 - 1) 1 ω) ^ 2 +
      12 / 5 * (Y (t0 - 1) 0 ω * e t0 0 ω + Y (t0 - 1) 0 ω * e t0 1 ω +
        Y (t0 - 1) 1 ω * e t0 0 ω + Y (t0 - 1) 1 ω * e t0 1 ω)) P :=
    (hIz.const_mul _).add (hcross.const_mul _)
  have hcross0 : ∫ ω, (Y (t0 - 1) 0 ω * e t0 0 ω + Y (t0 - 1) 0 ω * e t0 1 ω +
      Y (t0 - 1) 1 ω * e t0 0 ω + Y (t0 - 1) 1 ω * e t0 1 ω) ∂P = 0 := by
    have I2 : Integrable (fun ω => Y (t0 - 1) 0 ω * e t0 0 ω + Y (t0 - 1) 0 ω * e t0 1 ω) P :=
      (hIE 0 0).add (hIE 0 1)
    have I3 : Integrable (fun ω => Y (t0 - 1) 0 ω * e t0 0 ω + Y (t0 - 1) 0 ω * e t0 1 ω +
        Y (t0 - 1) 1 ω * e t0 0 ω) P := I2.add (hIE 1 0)
    rw [integral_add I3 (hIE 1 1), integral_add I2 (hIE 1 0), integral_add (hIE 0 0) (hIE 0 1),
      horth, horth, horth, horth]
    norm_num
  have hint := integral_congr_ae hrec
  rw [integral_add I4 hIu,
    integral_add (hIz.const_mul _) (hcross.const_mul _), integral_const_mul, integral_const_mul,
    hcross0, ← hconst] at hint
  have hnn : 0 ≤ ∫ ω, (Y t0 0 ω + Y t0 1 ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  linarith

/-- Hansen, Exercise 15.2, p. 545: the VAR(2) lag matrices `A_1 = [[0.3, 0.2], [0.2, 0.3]]`,
`A_2 = [[0.4, −0.1], [−0.1, 0.4]]` (as `Φ 1`, `Φ 2`). -/
noncomputable def ex15_2_lags : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k =>
  if k = 1 then !![3 / 10, 2 / 10; 2 / 10, 3 / 10]
  else if k = 2 then !![4 / 10, -1 / 10; -1 / 10, 4 / 10] else 0

/-- Hansen, Exercise 15.2, p. 545: the companion matrix of the VAR(2) is stable. An eigenvalue
`μ` satisfies `det(μ²I − μA_1 − A_2) = (μ² − 0.5μ − 0.3)(μ² − 0.1μ − 0.5) = 0`
(`var_companion_eigen`); the roots `(0.5 ± √1.45)/2` and `(0.1 ± √2.01)/2` all have modulus
below one (the largest is `≈ 0.852`), by the quadratic test `ex15_quad_stable`. -/
theorem exercise_15_2 : LS.TimeSeries.lss_IsStable (varCompanion 1 ex15_2_lags) := by
  intro μ hμ
  have h := var_companion_eigen hμ
  simp only [Nat.reduceAdd, ex15_2_lags, Nat.add_eq_right, Nat.reduceEqDiff,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, tsub_zero, pow_one, ↓reduceIte,
    tsub_self, pow_zero, one_ne_zero, one_smul, Matrix.det_fin_two, Fin.isValue, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.add_apply,
    Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, map_div₀, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat,
    Matrix.cons_val_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero,
    Complex.ofReal_neg, Complex.ofReal_one, zero_sub, neg_add_rev] at h
  have hf : (μ ^ 2 + ((-1 / 2 : ℝ) : ℂ) * μ + ((-3 / 10 : ℝ) : ℂ)) *
      (μ ^ 2 + ((-1 / 10 : ℝ) : ℂ) * μ + ((-1 / 2 : ℝ) : ℂ)) = 0 := by
    push_cast
    linear_combination h
  rcases mul_eq_zero.1 hf with h1 | h1
  · exact ex15_quad_stable h1 (by norm_num) (by norm_num) (by norm_num)
  · exact ex15_quad_stable h1 (by norm_num) (by norm_num) (by norm_num)

/-- Hansen, Exercise 15.2, p. 545: the answer: yes. For any strictly stationary ergodic
integrable innovations (i.i.d. integrable qualifies) the VAR(2) solution
`Y_t = μ + Σ_ℓ Θ_ℓe_{t−ℓ}` converges absolutely a.s., is strictly stationary and ergodic, and
solves `Y_t = a_0 + A_1Y_{t−1} + A_2Y_{t−2} + e_t` almost surely (`var_solution`). -/
theorem exercise_15_2_stationary {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℤ → Ω → EuclideanSpace ℝ (Fin 2)} (he : ∀ t, Measurable (e t))
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hint : Integrable (e 0) P)
    (a0 : Fin 2 → ℝ) :
    IsStrictlyStationary P (varSol 1 ex15_2_lags a0 e) ∧
      IsErgodicProc P (varSol 1 ex15_2_lags a0 e) ∧
      ∀ t, ∀ᵐ ω ∂P, ∀ a, varSol 1 ex15_2_lags a0 e t ω a = a0 a +
        ∑ i ∈ Finset.range 2, (ex15_2_lags (i + 1) *ᵥ
          (varSol 1 ex15_2_lags a0 e (t - 1 - i) ω).ofLp) a + e t ω a := by
  obtain ⟨-, h2, h3, h4⟩ := var_solution he hst herg hint exercise_15_2 a0
  exact ⟨h2, h3, h4⟩

/-! ### Exercises 15.3–15.7: VAR algebra, moving-average matrices and the companion form -/

/-- Hansen, Exercise 15.3, p. 545: if `Y_t = AY_{t−1} + u_t` and `u_t = Bu_{t−1} + e_t` then
`Y_t` is a VAR(2), `Y_t = (A + B)Y_{t−1} − BAY_{t−2} + e_t`: coefficient matrices `A_1 = A + B`,
`A_2 = −BA`, equation error `e_t`. -/
theorem exercise_15_3 {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {Y u e : ℤ → ι → ℝ}
    (hY : ∀ t, Y t = A *ᵥ Y (t - 1) + u t) (hu : ∀ t, u t = B *ᵥ u (t - 1) + e t) (t : ℤ) :
    Y t = (A + B) *ᵥ Y (t - 1) + (-(B * A)) *ᵥ Y (t - 2) + e t := by
  have hu1 : u (t - 1) = Y (t - 1) - A *ᵥ Y (t - 2) := by
    rw [hY (t - 1), show t - 1 - 1 = t - 2 by ring]
    abel
  rw [hY t, hu t, hu1, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec]
  abel

/-- Hansen, Exercise 15.4, p. 545: `m` autoregressions
`Y_{it} = Σ_{ℓ=1}^{p} α_{iℓ}Y_{i,t−ℓ} + e_{it}` stack into the VAR(p)
`Y_t = Σ_{ℓ=1}^{p} A_ℓY_{t−ℓ} + e_t` with **diagonal** coefficient matrices
`A_ℓ = diag(α_{1ℓ}, …, α_{mℓ})`. -/
theorem exercise_15_4 {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {α : ι → ℕ → ℝ}
    {Y e : ℤ → ι → ℝ}
    (hAR : ∀ i t, Y t i = ∑ ℓ ∈ Finset.range p, α i (ℓ + 1) * Y (t - 1 - ℓ) i + e t i) (t : ℤ) :
    Y t = ∑ ℓ ∈ Finset.range p, Matrix.diagonal (fun i => α i (ℓ + 1)) *ᵥ Y (t - 1 - ℓ) +
      e t := by
  funext i
  rw [hAR i t, Pi.add_apply, Finset.sum_apply]
  simp only [Matrix.mulVec_diagonal]

/-- Hansen, Exercise 15.4, p. 545: the error covariance: if the innovations of the separate
autoregressions are independent with mean zero, `E[e_ie_j] = E[e_i]E[e_j] = 0` for `i ≠ j`, so the
second-moment matrix `Σ = E[ee′]` of the joint VAR is diagonal. -/
theorem exercise_15_4_cov {ι : Type*} [DecidableEq ι] {P : Measure Ω}
    {e : ι → Ω → ℝ} (hind : ∀ i j, i ≠ j → IndepFun (e i) (e j) P)
    (hm : ∀ i, AEStronglyMeasurable (e i) P) (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) :
    (Matrix.of fun i j => ∫ ω, e i ω * e j ω ∂P) =
      Matrix.diagonal fun i => ∫ ω, e i ω * e i ω ∂P := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij,
      (hind i j hij).integral_fun_mul_eq_mul_integral (hm i) (hm j), h0, zero_mul]

/-- Hansen, Exercise 15.5, p. 545: in the VAR(1) `Y_t = A_1Y_{t−1} + e_t` the moving-average
matrices are `Θ_h = A_1^h`, both from the recursion of Theorem 15.5 (`maCoef`) and as the
top-left block of the companion power (`varPsi`, `var1_psi`). -/
theorem exercise_15_5 {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (h : ℕ) :
    maCoef (varLag 0 fun _ => A) h = A ^ h ∧ varPsi 0 (fun _ => A) h = A ^ h :=
  ⟨by rw [ma_coef_eq_varPsi, var1_psi], var1_psi A h⟩

/-- Hansen, Exercise 15.6, p. 546: in the VAR(2) `Y_t = A_1Y_{t−1} + A_2Y_{t−2} + e_t` (with
`A_ℓ = 0` for `ℓ ≥ 3`) the moving-average matrices of Theorem 15.5 are `Θ_1 = A_1`,
`Θ_2 = A_1² + A_2`, `Θ_3 = A_1³ + A_1A_2 + A_2A_1` and
`Θ_4 = A_1⁴ + A_1²A_2 + A_1A_2A_1 + A_2A_1² + A_2²` (matrices do not commute). -/
theorem exercise_15_6 {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : ℕ → Matrix ι ι ℝ) :
    maCoef (varLag 1 Φ) 1 = Φ 1 ∧ maCoef (varLag 1 Φ) 2 = Φ 1 ^ 2 + Φ 2 ∧
      maCoef (varLag 1 Φ) 3 = Φ 1 ^ 3 + Φ 1 * Φ 2 + Φ 2 * Φ 1 ∧
      maCoef (varLag 1 Φ) 4 = Φ 1 ^ 4 + Φ 1 ^ 2 * Φ 2 + Φ 1 * Φ 2 * Φ 1 + Φ 2 * Φ 1 ^ 2 +
        Φ 2 ^ 2 := by
  have h0 : maCoef (varLag 1 Φ) 0 = 1 := by rw [maCoef]
  have h1 : maCoef (varLag 1 Φ) 1 = Φ 1 := by
    rw [maCoef, Finset.sum_range_one, h0]
    simp [varLag]
  have h2 : maCoef (varLag 1 Φ) 2 = Φ 1 ^ 2 + Φ 2 := by
    rw [maCoef, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
    simp [varLag, sq]
  have h3 : maCoef (varLag 1 Φ) 3 = Φ 1 ^ 3 + Φ 1 * Φ 2 + Φ 2 * Φ 1 := by
    rw [maCoef, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
    simp only [varLag, zero_add, Nat.reduceAdd, Nat.one_le_ofNat, ↓reduceIte, Std.le_refl,
      Nat.reduceLeDiff, mul_one, add_zero, add_left_inj]
    noncomm_ring
  refine ⟨h1, h2, h3, ?_⟩
  rw [maCoef, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h0, h1, h2, h3]
  simp only [varLag, zero_add, Nat.reduceAdd, Nat.one_le_ofNat, ↓reduceIte, Std.le_refl,
    Nat.reduceLeDiff, zero_mul, add_zero, mul_one]
  noncomm_ring

/-- Hansen, Exercise 15.7, p. 546: the selector `S = (I, 0, …, 0)′` of the first block of the
stacked vector `ξ_t = (Y_t, …, Y_{t−p+1})`. -/
def ex15_sel (ι : Type*) [DecidableEq ι] (q : ℕ) : Matrix (Fin (q + 1) × ι) ι ℝ :=
  Matrix.of fun r b => if r = (0, b) then 1 else 0

/-- Hansen, Exercise 15.7, p. 546: the VAR(1) (companion) representation of a VAR(p):
`ξ_t = (a_0, 0, …) + Fξ_{t−1} + (e_t, 0, …)` (`pred_companion_step`). -/
theorem exercise_15_7_companion {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    {Φ : ℕ → Matrix ι ι ℝ} {a0 : ι → ℝ} {y e : ℤ → ι → ℝ}
    (hvar : ∀ t, y t = a0 + ∑ i ∈ Finset.range (q + 1), Φ (i + 1) *ᵥ y (t - 1 - i) + e t)
    (t : ℤ) :
    predStack q y t = predTop q a0 + varCompanion q Φ *ᵥ predStack q y (t - 1) +
      predTop q (e t) :=
  pred_companion_step hvar t

/-- Hansen, Exercise 15.7, p. 546: (the analogue of (14.42)) `IRF(h) = S′F^hS`, the top-left
block of the `h`-th power of the companion matrix, equals the moving-average matrix `Θ_h` of
Theorem 15.5. -/
theorem exercise_15_7_irf {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ)
    (Φ : ℕ → Matrix ι ι ℝ) (h : ℕ) :
    (ex15_sel ι q)ᵀ * varCompanion q Φ ^ h * ex15_sel ι q = maCoef (varLag q Φ) h := by
  rw [ma_coef_eq_varPsi]
  ext a b
  simp [Matrix.mul_apply, ex15_sel, varPsi]

/-! ### Exercises 15.8–15.10: Granger causality and parameter counts -/

/-- Hansen, Exercise 15.8, p. 546: (also 15.9) in a VAR(2) (intercept omitted; it does not
affect the comparison), variable `j` **does not Granger-cause** variable `i` when the
one-step forecast `(a_0 + A_1Y_{t−1} + A_2Y_{t−2})_i` (the best linear predictor of `Y_{it}`
given the whole past when `e_t` is a projection error) does not depend on the history of
`Y_j`: two histories that agree except in component `j` give the same forecast. -/
def ex15_noGrangerCause {ι : Type*} [Fintype ι] (A1 A2 : Matrix ι ι ℝ) (i j : ι) : Prop :=
  ∀ x1 x2 y1 y2 : ι → ℝ, (∀ k, k ≠ j → x1 k = y1 k) → (∀ k, k ≠ j → x2 k = y2 k) →
    (A1 *ᵥ x1 + A2 *ᵥ x2) i = (A1 *ᵥ y1 + A2 *ᵥ y2) i

/-- Hansen, Exercise 15.8, p. 546: `Y_j` does not Granger-cause `Y_i` in a VAR(2) if and only if
the `(i, j)` entries of both coefficient matrices vanish, `(A_1)_{ij} = (A_2)_{ij} = 0` (for
Hansen's bivariate case `i = 1`, `j = 2`: `a_{1,12} = a_{2,12} = 0`). -/
theorem exercise_15_8 {ι : Type*} [Fintype ι] (A1 A2 : Matrix ι ι ℝ)
    (i j : ι) : ex15_noGrangerCause A1 A2 i j ↔ A1 i j = 0 ∧ A2 i j = 0 := by
  classical
  constructor
  · intro h
    have h1 := h (Pi.single j 1) 0 0 0 (fun k hk => by simp [hk]) (fun k _ => rfl)
    have h2 := h 0 (Pi.single j 1) 0 0 (fun k _ => rfl) (fun k hk => by simp [hk])
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.mulVec_zero,
      Pi.add_apply, Matrix.col_apply, Pi.zero_apply, add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ x1 x2 y1 y2 hx1 hx2
    have key : ∀ (M : Matrix ι ι ℝ) (x y : ι → ℝ), M i j = 0 → (∀ k, k ≠ j → x k = y k) →
        (M *ᵥ x) i = (M *ᵥ y) i := by
      intro M x y hM hxy
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · rw [hk, hM, zero_mul, zero_mul]
      · rw [hxy k hk]
    simp only [Pi.add_apply]
    rw [key A1 x1 y1 h1 hx1, key A2 x2 y2 h2 hx2]

/-- Hansen, Exercise 15.9, p. 546: in a bivariate VAR(2), if `Y_2` does not Granger-cause `Y_1`
and `Y_1` does not Granger-cause `Y_2`, both coefficient matrices are diagonal (the VAR is two
separate AR(2) equations, with possibly correlated errors). -/
theorem exercise_15_9 (A1 A2 : Matrix (Fin 2) (Fin 2) ℝ) :
    ex15_noGrangerCause A1 A2 0 1 ∧ ex15_noGrangerCause A1 A2 1 0 ↔
      A1 = Matrix.diagonal (fun i => A1 i i) ∧ A2 = Matrix.diagonal (fun i => A2 i i) := by
  rw [exercise_15_8, exercise_15_8]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [h1, h2, h3, h4]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [h1]
      simp
    · rw [h2]
      simp
    · rw [h1]
      simp
    · rw [h2]
      simp

/-- Hansen, Exercise 15.10, p. 546: with `m = 8` variables and `p = 12` lags each equation has
`1 + mp = 97` coefficients; 20 years of monthly data give `240` observations (`228` after
conditioning on the 12 initial lags); the system has `m(1 + mp) = 776` coefficients, more than
three times the number of observations per equation. So an unrestricted VAR(12) in all eight
variables is not sensible. -/
theorem exercise_15_10 :
    1 + 8 * 12 = 97 ∧ 20 * 12 = 240 ∧ 240 - 12 = 228 ∧ 8 * (1 + 8 * 12) = 776 ∧ 3 * 240 < 776 := by
  norm_num

/-! ### Exercise 15.11: the Cholesky factor by recursive least squares -/

/-- Hansen, Exercise 15.11, p. 546: two variables. Let `Σ̂` be the residual second-moment matrix
and `B̂ = chol(Σ̂)`, so `b₁₁² = Σ̂₁₁`, `b₁₁b₂₁ = Σ̂₂₁`, `b₂₁² + b₂₂² = Σ̂₂₂`. The least squares
regression of `ê₂` on `ê₁` has coefficient `β = Σ̂₂₁/Σ̂₁₁ = b₂₁/b₁₁` and residual variance
`Σ̂₂₂ − βΣ̂₂₁ = b₂₂²`; hence `B̂` is computed recursively: `b₁₁ = sd(ê₁)`, `b₂₁ = βb₁₁`,
`b₂₂ = sd(residual)`. -/
theorem exercise_15_11_two {S11 S21 S22 L11 L21 L22 : ℝ} (p1 : 0 < L11) (p2 : 0 < L22)
    (e1 : L11 ^ 2 = S11) (e21 : L11 * L21 = S21) (e22 : L21 ^ 2 + L22 ^ 2 = S22) :
    S21 / S11 = L21 / L11 ∧ S22 - S21 / S11 * S21 = L22 ^ 2 ∧ L11 = √S11 ∧
      L21 = S21 / S11 * L11 ∧ L22 = √(S22 - S21 / S11 * S21) := by
  subst e1 e21 e22
  have hb : L11 * L21 / L11 ^ 2 = L21 / L11 := by field_simp
  refine ⟨hb, ?_, (Real.sqrt_sq p1.le).symm, ?_, ?_⟩
  · rw [hb]
    field_simp
    ring
  · rw [hb]
    field_simp
  · rw [hb, show L21 ^ 2 + L22 ^ 2 - L21 / L11 * (L11 * L21) = L22 ^ 2 by field_simp; ring,
      Real.sqrt_sq p2.le]

/-- Hansen, Exercise 15.11, p. 546: three variables, the regression step: with `B̂ = chol(Σ̂)`
(the entry equations of `Σ̂ = B̂B̂′`, as in F1's `decomp_cholesky_three`), the least squares
normal equations of `ê₃` on `(ê₁, ê₂)`, `Σ̂₁₁c₁ + Σ̂₁₂c₂ = Σ̂₁₃`, `Σ̂₂₁c₁ + Σ̂₂₂c₂ = Σ̂₂₃`, have the
unique solution `c₂ = b₃₂/b₂₂`, `c₁ = (b₃₁ − b₂₁c₂)/b₁₁`. -/
theorem exercise_15_11_three_coef {S11 S21 S31 S22 S32 L11 L21 L31 L22 L32 c1 c2 : ℝ}
    (p1 : 0 < L11) (p2 : 0 < L22) (e1 : L11 ^ 2 = S11) (e21 : L11 * L21 = S21)
    (e31 : L11 * L31 = S31) (e22 : L21 ^ 2 + L22 ^ 2 = S22)
    (e32 : L31 * L21 + L32 * L22 = S32) :
    (S11 * c1 + S21 * c2 = S31 ∧ S21 * c1 + S22 * c2 = S32) ↔
      (c2 = L32 / L22 ∧ c1 = (L31 - L21 * c2) / L11) := by
  subst e1 e21 e31 e22 e32
  constructor
  · rintro ⟨n1, n2⟩
    have hA : L11 * c1 + L21 * c2 = L31 := by
      have : L11 * (L11 * c1 + L21 * c2 - L31) = 0 := by linear_combination n1
      have := (mul_eq_zero.1 this).resolve_left p1.ne'
      linarith
    have hB : L22 * c2 = L32 := by
      have : L22 * (L22 * c2 - L32) = 0 := by linear_combination n2 - L21 * hA
      have := (mul_eq_zero.1 this).resolve_left p2.ne'
      linarith
    constructor
    · field_simp
      linarith
    · field_simp
      linarith
  · rintro ⟨h2, h1⟩
    have hB : L22 * c2 = L32 := by rw [h2]; field_simp
    have hA : L11 * c1 + L21 * c2 = L31 := by rw [h1]; field_simp; ring
    constructor
    · linear_combination L11 * hA
    · linear_combination L21 * hA + L22 * hB

/-- Hansen, Exercise 15.11, p. 546: three variables, the recursion: if `(c₁, c₂)` are the least
squares coefficients of `ê₃` on `(ê₁, ê₂)`, the residual variance is
`Σ̂₃₃ − c₁Σ̂₃₁ − c₂Σ̂₃₂ = b₃₃²`, and the third row of `B̂` is recovered as `b₃₁ = b₁₁c₁ + b₂₁c₂`,
`b₃₂ = b₂₂c₂`, `b₃₃ = sd(residual)`. With `exercise_15_11_two` for the first two rows, `B̂`
is computed by recursive least squares on the residuals. -/
theorem exercise_15_11_three
    {S11 S21 S31 S22 S32 S33 L11 L21 L31 L22 L32 L33 c1 c2 : ℝ}
    (p1 : 0 < L11) (p2 : 0 < L22) (p3 : 0 < L33) (e1 : L11 ^ 2 = S11) (e21 : L11 * L21 = S21)
    (e31 : L11 * L31 = S31) (e22 : L21 ^ 2 + L22 ^ 2 = S22)
    (e32 : L31 * L21 + L32 * L22 = S32) (e33 : L31 ^ 2 + L32 ^ 2 + L33 ^ 2 = S33)
    (n1 : S11 * c1 + S21 * c2 = S31) (n2 : S21 * c1 + S22 * c2 = S32) :
    S33 - c1 * S31 - c2 * S32 = L33 ^ 2 ∧ L31 = L11 * c1 + L21 * c2 ∧ L32 = L22 * c2 ∧
      L33 = √(S33 - c1 * S31 - c2 * S32) := by
  obtain ⟨h2, h1⟩ := (exercise_15_11_three_coef p1 p2 e1 e21 e31 e22 e32).1 ⟨n1, n2⟩
  have hB : L22 * c2 = L32 := by rw [h2]; field_simp
  have hA : L11 * c1 + L21 * c2 = L31 := by rw [h1]; field_simp; ring
  have hres : S33 - c1 * S31 - c2 * S32 = L33 ^ 2 := by
    rw [← e33, ← e31, ← e32]
    linear_combination (-L31) * hA - L32 * hB
  exact ⟨hres, hA.symm, hB.symm, by rw [hres, Real.sqrt_sq p3.le]⟩

/-! ### Exercise 15.12: Cholesky factorisations and orthogonalised impulse responses -/

/-- Hansen, Exercise 15.12(a), p. 546: the Cholesky factor
`[[σ₁, 0], [ρσ₂, σ₂√(1 − ρ²)]]` of the covariance matrix `[[σ₁², ρσ₁σ₂], [ρσ₁σ₂, σ₂²]]`. -/
noncomputable def ex15_cholTwo (s1 s2 ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![s1, 0; ρ * s2, s2 * √(1 - ρ ^ 2)]

/-- Hansen, Exercise 15.12(a), p. 546: (corrected) for `σ₁, σ₂ > 0` and `|ρ| < 1`,
`chol([[σ₁², ρσ₁σ₂], [ρσ₁σ₂, σ₂²]]) = [[σ₁, 0], [ρσ₂, σ₂√(1 − ρ²)]]`: this matrix is lower
triangular with positive diagonal, factors the covariance matrix, and is the only such factor
(`svar_chol_unique`). Hansen prints the `(2, 2)` entry of the covariance matrix as `σ₁²`
(`exercise_15_12_a_printed`). -/
theorem exercise_15_12_a {s1 s2 ρ : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (hρ : |ρ| < 1) :
    (ex15_cholTwo s1 s2 ρ).IsLowerTriangular ∧ (∀ i, 0 < ex15_cholTwo s1 s2 ρ i i) ∧
      ex15_cholTwo s1 s2 ρ * (ex15_cholTwo s1 s2 ρ)ᵀ =
        !![s1 ^ 2, ρ * s1 * s2; ρ * s1 * s2, s2 ^ 2] ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.IsLowerTriangular → (∀ i, 0 < M i i) →
        M * Mᵀ = !![s1 ^ 2, ρ * s1 * s2; ρ * s1 * s2, s2 ^ 2] → M = ex15_cholTwo s1 s2 ρ := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one ρ).2 hρ
    linarith
  have hL : (ex15_cholTwo s1 s2 ρ).IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [ex15_cholTwo]
  have hLp : ∀ i, 0 < ex15_cholTwo s1 s2 ρ i i := by
    intro i
    fin_cases i
    · simpa [ex15_cholTwo] using h1
    · simpa [ex15_cholTwo] using mul_pos h2 (Real.sqrt_pos.2 hρ2)
  have hLL : ex15_cholTwo s1 s2 ρ * (ex15_cholTwo s1 s2 ρ)ᵀ =
      !![s1 ^ 2, ρ * s1 * s2; ρ * s1 * s2, s2 ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ex15_cholTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
      first | ring1 | linear_combination s2 ^ 2 * Real.mul_self_sqrt hρ2.le
  refine ⟨hL, hLp, hLL, fun M hM hMp hMM => ?_⟩
  exact svar_chol_unique hM hL hMp hLp (hMM.trans hLL.symm)

/-- Hansen, Exercise 15.12(a), p. 546: the printed matrix. Hansen prints the covariance matrix as
`[[σ₁², ρσ₁σ₂], [ρσ₁σ₂, σ₁²]]`, with `σ₁²` in the `(2, 2)` position. Whenever `σ₁ ≠ σ₂` this is
not the covariance matrix `[[σ₁², ρσ₁σ₂], [ρσ₁σ₂, σ₂²]]` of `(Y₁, Y₂)` (its `(2, 2)` entry should be
`var(Y₂) = σ₂²`), as part (b)'s "special case `σ₁² = 1` and `σ₂² = 1`" confirms. -/
theorem exercise_15_12_a_printed {s1 s2 ρ : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (h12 : s1 ≠ s2) :
    (!![s1 ^ 2, ρ * s1 * s2; ρ * s1 * s2, s1 ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) ≠
      !![s1 ^ 2, ρ * s1 * s2; ρ * s1 * s2, s2 ^ 2] := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h11
  apply h12
  nlinarith

/-- Hansen, Exercise 15.12(b), p. 546: for the correlation matrix (`σ₁ = σ₂ = 1`),
`chol([[1, ρ], [ρ, 1]]) = [[1, 0], [ρ, √(1 − ρ²)]]`. -/
theorem exercise_15_12_b {ρ : ℝ} (hρ : |ρ| < 1) :
    ex15_cholTwo 1 1 ρ = !![1, 0; ρ, √(1 - ρ ^ 2)] ∧
      ex15_cholTwo 1 1 ρ * (ex15_cholTwo 1 1 ρ)ᵀ = !![1, ρ; ρ, 1] := by
  have h := (exercise_15_12_a one_pos one_pos hρ).2.2.1
  simp only [one_pow, mul_one] at h
  refine ⟨?_, h⟩
  simp [ex15_cholTwo]

/-- Hansen, Exercise 15.12(c), p. 546: the upper triangular `R = [[√(1 − ρ²), ρ], [0, 1]]`
satisfies `RR′ = [[1, ρ], [ρ, 1]]`. -/
theorem exercise_15_12_c {ρ : ℝ} (hρ : |ρ| < 1) :
    (!![√(1 - ρ ^ 2), ρ; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsUpperTriangular ∧
      !![√(1 - ρ ^ 2), ρ; 0, 1] * (!![√(1 - ρ ^ 2), ρ; 0, 1])ᵀ =
        (!![1, ρ; ρ, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one ρ).2 hρ
    linarith
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
      first | ring1 | linear_combination Real.mul_self_sqrt hρ2.le

/-- Hansen, Exercise 15.12(e), p. 546: reversing the ordering is the upper triangular
decomposition of part (c): with the permutation `P = [[0, 1], [1, 0]]`, `PΣP′ = Σ` for the
correlation matrix, and `P·chol(PΣP′)·P = R`. -/
theorem exercise_15_12_e_reorder (ρ : ℝ) :
    !![0, 1; 1, 0] * !![1, ρ; ρ, 1] * (!![0, 1; 1, 0])ᵀ =
      (!![1, ρ; ρ, 1] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      !![0, 1; 1, 0] * !![1, 0; ρ, √(1 - ρ ^ 2)] * !![0, 1; 1, 0] =
        (!![√(1 - ρ ^ 2), ρ; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Hansen, Exercise 15.12(d), p. 546: (helper, also for (e)) `√(1 − 0.8²) = 0.6`. -/
theorem ex15_sqrt_036 : √(1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
  rw [show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Hansen, Exercise 15.12(d), p. 546: with `Θ_h = [[1, 0], [1, 1]]`, unit variances and
`ρ = 0.8`, the Cholesky factor is `B = [[1, 0], [0.8, 0.6]]` and
`OIRF(h) = Θ_hB = [[1, 0], [1.8, 0.6]]`. -/
theorem exercise_15_12_d (h : ℕ) :
    oirf (fun _ => !![1, 0; 1, 1]) (ex15_cholTwo 1 1 (4 / 5)) h =
      (!![1, 0; 9 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [oirf, ex15_cholTwo, ex15_sqrt_036]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Hansen, Exercise 15.12(e), p. 546: with the reversed ordering (the upper triangular
`R = [[0.6, 0.8], [0, 1]]` of part (c)), `OIRF(h) = Θ_hR = [[0.6, 0.8], [0.6, 1.8]]`. -/
theorem exercise_15_12_e (h : ℕ) :
    oirf (fun _ => !![1, 0; 1, 1]) !![√(1 - (4 / 5) ^ 2), 4 / 5; 0, 1] h =
      (!![3 / 5, 4 / 5; 3 / 5, 9 / 5] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [oirf, ex15_sqrt_036]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Hansen, Exercise 15.12(f), p. 546: the two orthogonalised impulse responses differ (already
the impact of the first shock on the first variable is `1` versus `0.6`): the OIRF depends on
the ordering. -/
theorem exercise_15_12_f (h : ℕ) :
    oirf (fun _ => !![1, 0; 1, 1]) (ex15_cholTwo 1 1 (4 / 5)) h ≠
      oirf (fun _ => !![1, 0; 1, 1]) !![√(1 - (4 / 5) ^ 2), 4 / 5; 0, 1] h := by
  rw [exercise_15_12_d, exercise_15_12_e]
  intro h0
  have := congrFun (congrFun h0 0) 0
  norm_num at this

/-! ### Exercises 15.17, 15.18, 15.20: identification -/

/-- Hansen, Exercise 15.17(a), p. 547: with the ordering (investment, prices, GDP, fed funds) the
restrictions (the first three variables do not react to the funds rate: `a₁₄ = a₂₄ = a₃₄ = 0`;
investment does not respond to prices, `a₁₂ = 0`; prices do not respond to investment,
`a₂₁ = 0`; investment is unit elastic in GDP, `a₁₃ = −1`) give
`A = [[1, 0, −1, 0], [0, 1, a₂₃, 0], [a₃₁, a₃₂, 1, 0], [a₄₁, a₄₂, a₄₃, 1]]`: six free
coefficients and four shock variances, `6 + 4 = 10 = m(m + 1)/2` moments of `Σ` for `m = 4`,
so the order condition holds with equality. -/
theorem exercise_15_17_a (a x y f g k : ℝ) :
    let A : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1]
    A 0 3 = 0 ∧ A 1 3 = 0 ∧ A 2 3 = 0 ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 2 = -1 ∧
      6 + 4 = 4 * (4 + 1) / 2 := by
  intro A
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by norm_num⟩

/-- Hansen, Exercise 15.17(b), p. 547: (helper) the equations `AΣA′ = diag(σ₁², …, σ₄²)` for the
system of part (a) and a symmetric `Σ`, entry by entry, in terms of the rows `R_i = (AΣ)_i`
(`R₀ = (p₀ − p₂, p₁ − u₂, p₂ − w₂, p₃ − w₃)`, `R₁ = Σ₁ + aΣ₂`, `R₂ = xΣ₀ + yΣ₁ + Σ₂`, `R₃`). -/
theorem ex15_17_eqs {a x y f g k s1 s2 s3 s4 p0 p1 p2 p3 u1 u2 u3 w2 w3 z3 : ℝ}
    (h : !![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1])ᵀ =
      Matrix.diagonal ![s1, s2, s3, s4]) :
    (p0 - p2) - (p2 - w2) = s1 ∧ (p1 - u2) + a * (p2 - w2) = 0 ∧
      x * (p0 - p2) + y * (p1 - u2) + (p2 - w2) = 0 ∧
      f * (p0 - p2) + g * (p1 - u2) + k * (p2 - w2) + (p3 - w3) = 0 ∧
      (p1 + a * p2) - (u2 + a * w2) = 0 ∧ (u1 + a * u2) + a * (u2 + a * w2) = s2 ∧
      x * (p1 + a * p2) + y * (u1 + a * u2) + (u2 + a * w2) = 0 ∧
      f * (p1 + a * p2) + g * (u1 + a * u2) + k * (u2 + a * w2) + (u3 + a * w3) = 0 ∧
      (x * p0 + y * p1 + p2) - (x * p2 + y * u2 + w2) = 0 ∧
      (x * p1 + y * u1 + u2) + a * (x * p2 + y * u2 + w2) = 0 ∧
      x * (x * p0 + y * p1 + p2) + y * (x * p1 + y * u1 + u2) + (x * p2 + y * u2 + w2) = s3 ∧
      f * (x * p0 + y * p1 + p2) + g * (x * p1 + y * u1 + u2) + k * (x * p2 + y * u2 + w2) +
        (x * p3 + y * u3 + w3) = 0 ∧
      f * (f * p0 + g * p1 + k * p2 + p3) + g * (f * p1 + g * u1 + k * u2 + u3) +
        k * (f * p2 + g * u2 + k * w2 + w3) + (f * p3 + g * u3 + k * w3 + z3) = s4 := by
  have e : ∀ i j, (!![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1])ᵀ) i j =
      Matrix.diagonal ![s1, s2, s3, s4] i j := fun i j => by rw [h]
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e03 := e 0 3
  have e10 := e 1 0
  have e11 := e 1 1
  have e12 := e 1 2
  have e13 := e 1 3
  have e20 := e 2 0
  have e21 := e 2 1
  have e22 := e 2 2
  have e23 := e 2 3
  have e33 := e 3 3
  simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
    Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, neg_smul, Matrix.neg_cons,
    Matrix.neg_empty, Matrix.empty_vecMul, add_zero, zero_add, Matrix.add_cons,
    Matrix.empty_add_empty, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.empty_mul,
    Equiv.symm_apply_apply, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.transpose_apply, Fin.sum_univ_four,
    mul_one, Matrix.cons_val_one, mul_zero, Matrix.cons_val, mul_neg, neg_add_rev, neg_neg,
    Matrix.diagonal_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.diagonal_apply_ne,
    Fin.reduceEq, one_ne_zero] at e00 e01 e02 e03 e10 e11 e12 e13 e20 e21 e22 e23 e33
  refine ⟨by linear_combination e00, by linear_combination e01, by linear_combination e02,
    by linear_combination e03, by linear_combination e10, by linear_combination e11,
    by linear_combination e12, by linear_combination e13, by linear_combination e20,
    by linear_combination e21, by linear_combination e22, by linear_combination e23,
    by linear_combination e33⟩

/-- Hansen, Exercise 15.18(b), p. 548: (helper) the equations `AΣA′ = diag(σ₁², σ₂², σ₃²)` for
Kilian's system `A = [[1, 0, 0], [0, 1, a₂₃], [a₃₁, a₃₂, 1]]` and a symmetric `Σ`. -/
theorem ex15_18_eqs {b x y s1 s2 s3 p q r u v w : ℝ}
    (h : !![1, 0, 0; 0, 1, b; x, y, 1] * !![p, q, r; q, u, v; r, v, w] *
        (!![1, 0, 0; 0, 1, b; x, y, 1])ᵀ = Matrix.diagonal ![s1, s2, s3]) :
    p = s1 ∧ q + b * r = 0 ∧ x * p + y * q + r = 0 ∧ (u + b * v) + b * (v + b * w) = s2 ∧
      x * (q + b * r) + y * (u + b * v) + (v + b * w) = 0 ∧
      x * (x * p + y * q + r) + y * (x * q + y * u + v) + (x * r + y * v + w) = s3 := by
  have e : ∀ i j, (!![1, 0, 0; 0, 1, b; x, y, 1] * !![p, q, r; q, u, v; r, v, w] *
        (!![1, 0, 0; 0, 1, b; x, y, 1])ᵀ) i j = Matrix.diagonal ![s1, s2, s3] i j :=
    fun i j => by rw [h]
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e11 := e 1 1
  have e12 := e 1 2
  have e22 := e 2 2
  simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
    Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero,
    Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.add_cons, Matrix.empty_add_empty,
    zero_add, Matrix.empty_mul, Equiv.symm_apply_apply, Fin.isValue, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Matrix.transpose_apply, Fin.sum_univ_three, mul_one, Matrix.cons_val_one, mul_zero,
    Matrix.cons_val, Matrix.diagonal_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.diagonal_apply_ne, Fin.reduceEq] at e00 e01 e02 e11 e12 e22
  refine ⟨by linear_combination e00, by linear_combination e01, by linear_combination e02,
    by linear_combination e11, by linear_combination e12, by linear_combination e22⟩

/-- Hansen, Exercise 15.17(b), p. 547: **the system is identified when `a₃₁ ≠ 0`**. Two parameter
vectors `(a₂₃, a₃₁, a₃₂, a₄₁, a₄₂, a₄₃; σ₁², …, σ₄²)` generating the same symmetric `Σ` through
`AΣA′ = D` are equal, provided `σ₁², σ₂², σ₃² > 0` and `a₃₁ ≠ 0`. The IV argument:
`ε_I = e_I − e_GDP` is observed (`σ₁²` identified); it is a relevant instrument for `e_GDP` in the
price equation because `Cov(e_GDP, ε_I)·det A = −a₃₁σ₁²` (this is where `a₃₁ ≠ 0` enters), which
identifies `a₂₃` and `σ₂²`; the GDP equation has instruments `(ε_I, ε_P)` with relevance
determinant `R` satisfying `R·det A = σ₁²σ₂²`; and the funds-rate equation is the projection of
`e_FF` on the other three innovations. -/
theorem exercise_15_17_b
    {a x y f g k s1 s2 s3 s4 a' x' y' f' g' k' s1' s2' s3' s4'
      p0 p1 p2 p3 u1 u2 u3 w2 w3 z3 : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (hx : x ≠ 0)
    (h : !![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1])ᵀ =
      Matrix.diagonal ![s1, s2, s3, s4])
    (h' : !![1, 0, -1, 0; 0, 1, a', 0; x', y', 1, 0; f', g', k', 1] *
        !![p0, p1, p2, p3; p1, u1, u2, u3; p2, u2, w2, w3; p3, u3, w3, z3] *
        (!![1, 0, -1, 0; 0, 1, a', 0; x', y', 1, 0; f', g', k', 1])ᵀ =
      Matrix.diagonal ![s1', s2', s3', s4']) :
    a = a' ∧ x = x' ∧ y = y' ∧ f = f' ∧ g = g' ∧ k = k' ∧
      s1 = s1' ∧ s2 = s2' ∧ s3 = s3' ∧ s4 = s4' := by
  obtain ⟨E00, E01, E02, E03, E10, E11, E12, E13, E20, E21, E22, E23, E33⟩ := ex15_17_eqs h
  obtain ⟨F00, F01, F02, F03, F10, F11, F12, F13, F20, F21, F22, F23, F33⟩ := ex15_17_eqs h'
  have hs1' : s1 = s1' := by linarith
  subst hs1'
  -- relevance of `ε_I` for `e_GDP`
  have hm2 : (p2 - w2) * (1 - a * y + x) = -x * s1 := by
    linear_combination E02 - x * E00 - y * E01
  have hm2ne : p2 - w2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm2
    exact mul_ne_zero (neg_ne_zero.2 hx) hs1.ne' hm2.symm
  have hΔ : 1 - a * y + x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm2
    exact mul_ne_zero (neg_ne_zero.2 hx) hs1.ne' hm2.symm
  have ha : a = a' := by
    have : (a - a') * (p2 - w2) = 0 := by linear_combination E01 - F01
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hm2ne)
  subst ha
  have hs2' : s2 = s2' := by linarith
  subst hs2'
  -- relevance determinant of the GDP equation
  have hN2 : (u2 + a * w2) * (1 - a * y + x) = -y * s2 := by
    linear_combination E12 - x * E10 - y * E11
  have hD : ((p0 - p2) * (u1 + a * u2) - (p1 - u2) * (p1 + a * p2)) * (1 - a * y + x) =
      s1 * s2 := by
    linear_combination (1 - a * y + x) * ((s1 + (p2 - w2)) * E11 +
      (u1 + a * u2) * E00 + a * (p2 - w2) * E10 - (p1 + a * p2) * E01) -
      a * s1 * hN2 + s2 * hm2
  have hDne : (p0 - p2) * (u1 + a * u2) - (p1 - u2) * (p1 + a * p2) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hD
    exact (mul_pos hs1 hs2).ne' hD.symm
  have hxx : x = x' := by
    have : ((p0 - p2) * (u1 + a * u2) - (p1 - u2) * (p1 + a * p2)) * (x - x') = 0 := by
      linear_combination (u1 + a * u2) * (E02 - F02) - (p1 - u2) * (E12 - F12)
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hDne)
  subst hxx
  have hyy : y = y' := by
    have : ((p0 - p2) * (u1 + a * u2) - (p1 - u2) * (p1 + a * p2)) * (y - y') = 0 := by
      linear_combination (p0 - p2) * (E12 - F12) - (p1 + a * p2) * (E02 - F02)
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hDne)
  subst hyy
  have hs3' : s3 = s3' := by linarith
  subst hs3'
  -- the funds-rate equation: write `d = A₃′c`
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 * (1 - a * y + x) = (f - f') - a * (g - g') + (k - k') :=
    ⟨((f - f') - a * (g - g') + (k - k')) / (1 - a * y + x), by field_simp⟩
  obtain ⟨c0, hd0⟩ : ∃ c0, f - f' = c0 + x * c2 := ⟨f - f' - x * c2, by ring⟩
  obtain ⟨c1, hd1⟩ : ∃ c1, g - g' = c1 + y * c2 := ⟨g - g' - y * c2, by ring⟩
  have hd2 : k - k' = -c0 + a * c1 + c2 := by linear_combination -hc2 - hd0 + a * hd1
  have h0 : s1 * c0 = 0 := by
    linear_combination (E03 - F03) - (p0 - p2) * hd0 - (p1 - u2) * hd1 - (p2 - w2) * hd2 -
      c0 * E00 - c1 * E01 - c2 * E02
  have h1 : s2 * c1 = 0 := by
    linear_combination (E13 - F13) - (p1 + a * p2) * hd0 - (u1 + a * u2) * hd1 -
      (u2 + a * w2) * hd2 - c0 * E10 - c1 * E11 - c2 * E12
  have h2 : s3 * c2 = 0 := by
    linear_combination (E23 - F23) - (x * p0 + y * p1 + p2) * hd0 -
      (x * p1 + y * u1 + u2) * hd1 - (x * p2 + y * u2 + w2) * hd2 - c0 * E20 - c1 * E21 -
      c2 * E22
  have hc0z : c0 = 0 := (mul_eq_zero.1 h0).resolve_left hs1.ne'
  have hc1z : c1 = 0 := (mul_eq_zero.1 h1).resolve_left hs2.ne'
  have hc2z : c2 = 0 := (mul_eq_zero.1 h2).resolve_left hs3.ne'
  have hf : f = f' := by linear_combination hd0 + hc0z + x * hc2z
  have hg : g = g' := by linear_combination hd1 + hc1z + y * hc2z
  have hk : k = k' := by linear_combination hd2 - hc0z + a * hc1z + hc2z
  subst hf hg hk
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by linear_combination F33 - E33⟩

/-- Hansen, Exercise 15.17(b), p. 547: the condition `a₃₁ ≠ 0` cannot be dropped: with
`a₃₁ = 0` the parameter vectors `(a₂₃, a₃₂; σ²) = (0, 0; 1, 1, 1, 1)` and `(1, −1; 1, 2, 2, 1)`
(all other free coefficients zero) generate the same
`Σ = [[2, 0, 1, 0], [0, 1, 0, 0], [1, 0, 1, 0], [0, 0, 0, 1]]`. -/
theorem exercise_15_17_b_a31_zero :
    !![1, 0, -1, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] *
        !![2, 0, 1, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1] *
        (!![1, 0, -1, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1])ᵀ =
      (Matrix.diagonal ![1, 1, 1, 1] : Matrix (Fin 4) (Fin 4) ℝ) ∧
    !![1, 0, -1, 0; 0, 1, 1, 0; 0, -1, 1, 0; 0, 0, 0, 1] *
        !![2, 0, 1, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1] *
        (!![1, 0, -1, 0; 0, 1, 1, 0; 0, -1, 1, 0; 0, 0, 0, 1])ᵀ =
      (Matrix.diagonal ![1, 2, 2, 1] : Matrix (Fin 4) (Fin 4) ℝ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Hansen, Exercise 15.17(c), p. 547: (general form) if `a_{ij} ≠ 0` and `a_{ji} ≠ 0` for some
`i ≠ j`, the variables `i` and `j` are **simultaneous**: no reordering of the variables makes
`A` lower triangular (recursive). -/
theorem ex15_simultaneous {n : Type*} [LinearOrder n] {A : Matrix n n ℝ} {i j : n}
    (hij : i ≠ j) (h1 : A i j ≠ 0) (h2 : A j i ≠ 0) :
    ¬ ∃ σ : Equiv.Perm n, (A.submatrix σ σ).IsLowerTriangular := by
  rintro ⟨σ, hσ⟩
  have hne : σ.symm i ≠ σ.symm j := fun h0 => hij (σ.symm.injective h0)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hσ (OrderDual.toDual_lt_toDual.2 hlt)
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
    exact h1 this
  · have := hσ (OrderDual.toDual_lt_toDual.2 hlt)
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
    exact h2 this

/-- Hansen, Exercise 15.17(c), p. 547: output and prices are **simultaneous**, not recursive as in
§15.23: prices respond to GDP (`a₂₃`) and GDP responds to prices (`a₃₂`), so whenever both are
non-zero no ordering of the four variables makes `A` lower triangular. -/
theorem exercise_15_17_c {a x y f g k : ℝ} (ha : a ≠ 0) (hy : y ≠ 0) :
    ¬ ∃ σ : Equiv.Perm (Fin 4),
      ((!![1, 0, -1, 0; 0, 1, a, 0; x, y, 1, 0; f, g, k, 1] : Matrix (Fin 4) (Fin 4) ℝ).submatrix
        σ σ).IsLowerTriangular :=
  ex15_simultaneous (i := 1) (j := 2) (by decide) (by simpa using ha) (by simpa using hy)

/-- Hansen, Exercise 15.18(a), p. 547: with the ordering (oil production, output, price) the
restrictions (oil production does not respond to output or price, `a₁₂ = a₁₃ = 0`; output does
not respond to oil production, `a₂₁ = 0`) give `A = [[1, 0, 0], [0, 1, a₂₃], [a₃₁, a₃₂, 1]]`:
three free coefficients and three variances, `3 + 3 = 6 = m(m + 1)/2` for `m = 3`. -/
theorem exercise_15_18_a (b x y : ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, b; x, y, 1]
    A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 0 = 0 ∧ 3 + 3 = 3 * (3 + 1) / 2 := by
  intro A
  exact ⟨rfl, rfl, rfl, by norm_num⟩

/-- Hansen, Exercise 15.18(b), p. 548: **Kilian's system is identified iff `a₃₁ ≠ 0`**; this is
the "if" part. Two parameter vectors `(a₂₃, a₃₁, a₃₂; σ₁², σ₂², σ₃²)` generating the same
symmetric `Σ` are equal when `σ₁², σ₂² > 0` and `a₃₁ ≠ 0`. The IV argument: `ε₁ = e₁`; it is a
relevant instrument for `e₃` in the output equation since `Σ₁₃(1 − a₂₃a₃₂) = −a₃₁σ₁²`, which
identifies `a₂₃`; then `(a₃₁, a₃₂)` from the price equation with instruments `(ε₁, ε₂)`, whose
relevance rests on `(Σ₂₂ + a₂₃Σ₂₃)(1 − a₂₃a₃₂) = σ₂²`. -/
theorem exercise_15_18_b {b x y s1 s2 s3 b' x' y' s1' s2' s3' p q r u v w : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hx : x ≠ 0)
    (h : !![1, 0, 0; 0, 1, b; x, y, 1] * !![p, q, r; q, u, v; r, v, w] *
        (!![1, 0, 0; 0, 1, b; x, y, 1])ᵀ = Matrix.diagonal ![s1, s2, s3])
    (h' : !![1, 0, 0; 0, 1, b'; x', y', 1] * !![p, q, r; q, u, v; r, v, w] *
        (!![1, 0, 0; 0, 1, b'; x', y', 1])ᵀ = Matrix.diagonal ![s1', s2', s3']) :
    b = b' ∧ x = x' ∧ y = y' ∧ s1 = s1' ∧ s2 = s2' ∧ s3 = s3' := by
  obtain ⟨E00, E01, E02, E11, E12, E22⟩ := ex15_18_eqs h
  obtain ⟨F00, F01, F02, F11, F12, F22⟩ := ex15_18_eqs h'
  have hs1' : s1 = s1' := by rw [← E00, ← F00]
  subst hs1'
  have hr : r * (1 - b * y) = -x * s1 := by linear_combination E02 - y * E01 - x * E00
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hr
    exact mul_ne_zero (neg_ne_zero.2 hx) hs1.ne' hr.symm
  have hb : b = b' := by
    have : (b - b') * r = 0 := by linear_combination E01 - F01
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hr0)
  subst hb
  have hs2' : s2 = s2' := by rw [← E11, ← F11]
  subst hs2'
  have hk : (u + b * v) * (1 - b * y) = s2 := by
    linear_combination E11 - b * E12 + b * x * E01
  have hk0 : u + b * v ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hk
    exact hs2.ne hk
  have hy : y = y' := by
    have : (y - y') * (u + b * v) = 0 := by linear_combination E12 - F12 - (x - x') * E01
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hk0)
  subst hy
  have hxx : x = x' := by
    have : (x - x') * s1 = 0 := by linear_combination E02 - F02 - (x - x') * E00
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hs1.ne')
  subst hxx
  exact ⟨rfl, rfl, rfl, rfl, rfl, by rw [← E22, ← F22]⟩

/-- Hansen, Exercise 15.18(b), p. 548: the "only if" part: with `a₃₁ = 0` the system is not
identified: `(a₂₃, a₃₁, a₃₂; σ²) = (0, 0, 0; 1, 1, 1)` and `(1, 0, −1; 1, 2, 2)` both generate
`Σ = I`. -/
theorem exercise_15_18_b_a31_zero :
    !![1, 0, 0; 0, 1, 0; 0, 0, 1] * (1 : Matrix (Fin 3) (Fin 3) ℝ) *
        (!![1, 0, 0; 0, 1, 0; 0, 0, 1])ᵀ =
      (Matrix.diagonal ![1, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) ∧
    !![1, 0, 0; 0, 1, 1; 0, -1, 1] * (1 : Matrix (Fin 3) (Fin 3) ℝ) *
        (!![1, 0, 0; 0, 1, 1; 0, -1, 1])ᵀ =
      (Matrix.diagonal ![1, 2, 2] : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Hansen, Exercise 15.20(a), p. 548: with the ordering (hours growth, GDP growth, differenced
inflation), "hours are long-run unaffected by the output and inflation shocks" (`c₁₂ = c₁₃ = 0`)
and "GDP is long-run unaffected by the demand shock" (`c₂₃ = 0`) say exactly that the long-run
impact matrix `C` is lower triangular. -/
theorem exercise_15_20_a (C : Matrix (Fin 3) (Fin 3) ℝ) :
    (C 0 1 = 0 ∧ C 0 2 = 0 ∧ C 1 2 = 0) ↔ C.IsLowerTriangular := by
  constructor
  · rintro ⟨h01, h02, h12⟩ i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
  · intro hC
    exact ⟨hC (by decide), hC (by decide), hC (by decide)⟩

/-- Hansen, Exercise 15.20(b), p. 548: **the model is identified**: for `Σ > 0` and `A(1)`
invertible there is exactly one lower triangular `C` with positive diagonal and
`CC′ = A(1)⁻¹ΣA(1)⁻¹′` (the Cholesky factor, `svar_lr_exists`, `svar_lr_unique`), and then the
impact matrix is `B = A(1)C`, a square root of `Σ`. -/
theorem exercise_15_20_b {Sg A1 : Matrix (Fin 3) (Fin 3) ℝ} (hS : Sg.PosDef)
    (hA : IsUnit A1.det) :
    (∃! C : Matrix (Fin 3) (Fin 3) ℝ, C.IsLowerTriangular ∧ (∀ i, 0 < C i i) ∧
      C * Cᵀ = A1⁻¹ * Sg * (A1⁻¹)ᵀ) ∧
      ∀ C : Matrix (Fin 3) (Fin 3) ℝ, C * Cᵀ = A1⁻¹ * Sg * (A1⁻¹)ᵀ →
        (A1 * C) * (A1 * C)ᵀ = Sg := by
  obtain ⟨C, hCl, hCp, hCS, -⟩ := svar_lr_exists hS hA
  refine ⟨⟨C, ⟨hCl, hCp, hCS⟩, fun C' hC' => svar_lr_unique hC'.1 hCl hC'.2.1 hCp hC'.2.2 hCS⟩,
    fun C' hC' => ?_⟩
  calc A1 * C' * (A1 * C')ᵀ = A1 * (C' * C'ᵀ) * A1ᵀ := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = (A1 * A1⁻¹) * Sg * (A1 * A1⁻¹)ᵀ := by
        rw [hC', Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = Sg := by rw [Matrix.mul_nonsing_inv _ hA]; simp

end Hansen.MultivariateTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A vector CLT for strong mixing processes and the misspecified VAR (Hansen §§15.10, 15.14,
pp. 520, 524)

Bruce E. Hansen, *Econometrics* (2022), Theorems 15.11 and 15.13.

* **Vector mixing CLT** (`mclt_vector`, the vector form of Theorem 14.15 left open in HAN14): if
  `g_t ∈ ℝ^ι` is strictly stationary, `E g_t = 0`, `E‖g_t‖^r < ∞` (`r > 2`) and
  `Σ_ℓ α(ℓ)^{1/2−1/r} < ∞`, the entries of `Γ(j) = cov(g_{t+j}, g_t)` are absolutely summable
  over `j ∈ ℤ` (`mclt_summable`, Davydov's inequality for cross-covariances, `mclt_cross_bound`),
  `Ω = Σ_j Γ(j)` (`mcltLRV`) is positive semidefinite (`mclt_posSemidef`, the limit of
  `Var(√n ḡ)`, F5's `vlin_prop_6_8_b`) and `n^{−1/2}Σ_{t<n} g_t →d N(0, Ω)`. Proof by
  Cramér–Wold: each `λ'g_t` is a window function of `g` with `q = 0`, so its mixing coefficients
  are at most those of `g` (Theorem 14.12), HAN14's scalar `theorem_14_15` applies, and its
  long-run variance is `λ'Ωλ` (`mclt_quad`). Non-vacuity: the i.i.d. `N(0, 1)` process
  (`mclt_vector_instance`, `mclt_vector_instance_applies`).
* Hansen, **Theorem 15.11** (`theorem_15_11`): the misspecified VAR(p) under mixing,
  `√n(â − a) →d N(0, (I_m ⊗ Q)⁻¹Ω(I_m ⊗ Q)⁻¹)` with
  `Ω = Σ_ℓ E[(e_{t−ℓ} ⊗ X_{t−ℓ})(e_t ⊗ X_t)']`. `g_t = e_t ⊗ X_t` (`mcltG`) is a window function
  of `(Y_t, …, Y_{t−p})` (`mclt_G_window`), so its mixing coefficients are bounded by those of
  `Y` (Theorem 14.12 with `q = p`); it has mean zero by the projection orthogonality, lies in
  `L^{r/2}` by Hölder (`mclt_holder`), and coincides with Hayashi's `g_t` for `t ≥ 0`
  (`mclt_G_nat`). The CLT then feeds Hayashi's Proposition 3.1 (b) (`mclt_lgmm_normal`).
  Non-vacuity: `theorem_15_11_instance`, `theorem_15_11_instance_applies`.

**Departures.** (1) The mixing condition is `Σ_ℓ α(ℓ)^{1/2−2/r} < ∞` instead of Hansen's
`Σ_ℓ α(ℓ)^{1−4/r} < ∞`. Since `α(ℓ)^{1/2−2/r} = (α(ℓ)^{1−4/r})^{1/2} ≥ α(ℓ)^{1−4/r}`, it is
stronger; it is the condition of HAN14's scalar CLT (`Σ α^{1/2−1/s}`, HAN14 corrections item 6)
applied with `s = r/2`, the moment order of `g_t = e_t ⊗ X_t`. (2) Hansen's "strictly stationary,
ergodic" is weakened to "strictly stationary": ergodicity follows from mixing (HAN14's
`mix_ergodic`) and is a conclusion. (3) Hansen does not state `Σ > 0`; it is assumed, to obtain
`Q > 0` from Theorem 15.8 (as in Theorem 15.10). (4) The projection coefficients are
characterized by the orthogonality `E[X_te_{jt}] = 0`; that they equal `regCoef` is a
conclusion. (5) `Ω` need not be nonsingular: the Slutsky step `mclt_lgmm_normal` only uses
`Ω ≥ 0` (Hayashi's `lgmm_normal` asks for `Ω > 0`). (6) `Ω` is indexed as `Σ_{j ∈ ℤ} Γ(j)`,
`Γ(j)_{(a, b)} = cov(g_{j, a}, g_{0, b})`, Hansen's sum with `ℓ = −j`.

**Not formalised.** Theorem 15.13 (h-step predictive regressions and local projections under
mixing). The proof is that of Theorem 15.11 with the dependent variable `Y_{t+h}` and regressors
`(1, Y_t', …, Y_{t−p+1}')'` (`g_t` is then a window function with `q = h + p − 1`), but the
library's regression set-up (`regDep`, `varRegressors`, `asy_meEst_eq`, Theorem 15.8) is that of
the VAR, with dependent variable `Y_t` and regressors starting at lag one; a general window
regression set-up is not available. In Hansen's display of `Ω` (p. 524) the estimated residuals
`û_t` appear where the population errors `u_t` are meant.
-/

namespace Hansen.MultivariateTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Matrix Econometrics.ErgodicStationary
  Econometrics.Asymptotics Hansen.TimeSeries Hayashi.LargeSampleTheory Hayashi.MultipleEquationGMM
  Hayashi.SingleEquationGMM Hayashi.SerialCorrelation Hansen.AsymptoticLeastSquares
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} [Fintype ι]

/-- The long-run covariance matrix `Ω = Σ_{j ∈ ℤ} Γ(j)`, `Γ(j) = cov(g_{t+j}, g_t)`, of a vector
process (Hansen, Theorem 15.11, p. 520, with `g_t = e_t ⊗ X_t`). -/
noncomputable def mcltLRV (P : Measure Ω) (g : ℤ → Ω → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun a b => ∑' j : ℤ, autocovMat P g j a b

/-- Davydov's inequality (Hansen, Theorem 14.13.2) for the cross-autocovariances of a strictly
stationary vector process: `|Γ_{ab}(±ℓ)| ≤ 8‖g_a‖_r‖g_b‖_r α(ℓ)^{1−2/r}`. -/
theorem mclt_cross_bound {g : ℤ → Ω → EuclideanSpace ℝ ι} (hg : ∀ t, Measurable (g t))
    (hst : IsStrictlyStationary P g) {r : ℝ} (hr : 2 < r)
    (hgr : MemLp (g 0) (ENNReal.ofReal r) P) (a b : ι) (ℓ : ℕ) :
    |autocovMat P g ℓ a b| ≤ 8 * mixNorm P (fun ω => g 0 ω a) r *
        mixNorm P (fun ω => g 0 ω b) r * alphaMix P g ℓ ^ (1 - 2 / r) ∧
      |autocovMat P g (-ℓ) a b| ≤ 8 * mixNorm P (fun ω => g 0 ω a) r *
        mixNorm P (fun ω => g 0 ω b) r * alphaMix P g ℓ ^ (1 - 2 / r) := by
  have hum : ∀ c t, Measurable fun ω => g t ω c := fun c t =>
    (covstat_measurable_coord c).comp (hg t)
  have hust : ∀ c, IsStrictlyStationary P (fun t ω => g t ω c) := fun c =>
    stat_comp hg hst (covstat_measurable_coord c)
  have hc0 : ∀ c, MemLp (fun ω => g 0 ω c) (ENNReal.ofReal r) P := fun c => by
    have hc : LipschitzWith 1 fun x : EuclideanSpace ℝ ι => x c :=
      (LipschitzWith.eval c).comp (PiLp.lipschitzWith_ofLp 2 _) |>.weaken (by simp)
    exact hc.comp_memLp (by simp) hgr
  have hcr : ∀ c t, MemLp (fun ω => g t ω c) (ENNReal.ofReal r) P := fun c t =>
    (stat_identDistrib (hum c) (hust c) t).memLp_iff.2 (hc0 c)
  have hc2 : ∀ c t, MemLp (fun ω => g t ω c) 2 P := fun c t => by
    have := (hcr c t).mono_exponent (ENNReal.ofReal_le_ofReal hr.le)
    simpa using this
  have hN : ∀ c t, mixNorm P (fun ω => g t ω c) r = mixNorm P (fun ω => g 0 ω c) r :=
    fun c t => mix_norm_stationary (u := fun t ω => g t ω c) (hum c) (hust c) r t
  have hr1 : 1 < r := by linarith
  have hrq : 1 / r + 1 / r < 1 := by
    have : 1 / r < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hexp : 1 - 1 / r - 1 / r = 1 - 2 / r := by ring
  constructor
  · have hD := mix_cov_Lr_Lq (mix_pastSigma_le hg _) (mix_futSigma_le hg (ℓ : ℤ))
      (mix_alphaMix_nonneg g ℓ) (mix_isAlphaBound_alphaMix ℓ (ℓ : ℤ))
      ((covstat_measurable_coord b).comp
        (mix_measurable_past (X := g) (le_of_eq (by ring : (0 : ℤ) = ℓ - ℓ))))
      ((covstat_measurable_coord a).comp (mix_measurable_fut (X := g) (le_refl (ℓ : ℤ))))
      hr1 hr1 hrq (hcr b 0) (hcr a ℓ)
    have hD' : |mixCov P (fun ω => g 0 ω b) (fun ω => g ℓ ω a)| ≤
        8 * mixNorm P (fun ω => g 0 ω b) r * mixNorm P (fun ω => g ℓ ω a) r *
          alphaMix P g ℓ ^ (1 - 1 / r - 1 / r) := hD
    have e : autocovMat P g ℓ a b =
        mixCov P (fun ω => g 0 ω b) (fun ω => g ℓ ω a) := by
      simp only [autocovMat, crossCov, Matrix.of_apply]
      rw [covariance_comm, covariance_eq_sub (hc2 b 0) (hc2 a ℓ)]
      rfl
    rw [hN a ℓ, hexp] at hD'
    rw [e]
    calc _ ≤ _ := hD'
      _ = _ := by ring
  · have hD := mix_cov_Lr_Lq (mix_pastSigma_le hg _) (mix_futSigma_le hg 0)
      (mix_alphaMix_nonneg g ℓ) (mix_isAlphaBound_alphaMix ℓ 0)
      ((covstat_measurable_coord a).comp
        (mix_measurable_past (X := g) (le_of_eq (by ring : -(ℓ : ℤ) = 0 - ℓ))))
      ((covstat_measurable_coord b).comp (mix_measurable_fut (X := g) (le_refl (0 : ℤ))))
      hr1 hr1 hrq (hcr a (-ℓ)) (hcr b 0)
    have hD' : |mixCov P (fun ω => g (-ℓ) ω a) (fun ω => g 0 ω b)| ≤
        8 * mixNorm P (fun ω => g (-ℓ) ω a) r * mixNorm P (fun ω => g 0 ω b) r *
          alphaMix P g ℓ ^ (1 - 1 / r - 1 / r) := hD
    have e : autocovMat P g (-ℓ) a b =
        mixCov P (fun ω => g (-ℓ) ω a) (fun ω => g 0 ω b) := by
      simp only [autocovMat, crossCov, Matrix.of_apply]
      rw [covariance_eq_sub (hc2 a (-ℓ)) (hc2 b 0)]
      rfl
    rw [hN a (-ℓ), hexp] at hD'
    rw [e]
    exact hD'

/-- Hansen, (14.17) for a vector process: under `E‖g‖^r < ∞` (`r > 2`) and
`Σ_ℓ α(ℓ)^{1/2−1/r} < ∞` every entry of `Γ(j)` is absolutely summable over `j ∈ ℤ`. -/
theorem mclt_summable {g : ℤ → Ω → EuclideanSpace ℝ ι} (hg : ∀ t, Measurable (g t))
    (hst : IsStrictlyStationary P g) {r : ℝ} (hr : 2 < r)
    (hgr : MemLp (g 0) (ENNReal.ofReal r) P)
    (hsum : Summable fun ℓ : ℕ => alphaMix P g ℓ ^ (1 / 2 - 1 / r)) (a b : ι) :
    Summable fun j : ℤ => |autocovMat P g j a b| := by
  set C := 8 * mixNorm P (fun ω => g 0 ω a) r * mixNorm P (fun ω => g 0 ω b) r with hCdef
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (mix_norm_nonneg _ _ _))
    (mix_norm_nonneg _ _ _)
  have hr' : 1 / r < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h2 : 2 / r = 2 * (1 / r) := by ring
  have hle : ∀ ℓ : ℕ, alphaMix P g ℓ ^ (1 - 2 / r) ≤ alphaMix P g ℓ ^ (1 / 2 - 1 / r) :=
    fun ℓ => Real.rpow_le_rpow_of_exponent_ge' (mix_alphaMix_nonneg g ℓ)
      (mix_alphaMix_le_one g ℓ) (by linarith) (by linarith)
  have hbd : Summable fun ℓ : ℕ => C * alphaMix P g ℓ ^ (1 / 2 - 1 / r) := hsum.mul_left C
  refine Summable.of_nat_of_neg ?_ ?_
  · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ℓ => ?_) hbd
    exact (mclt_cross_bound hg hst hr hgr a b ℓ).1.trans (mul_le_mul_of_nonneg_left (hle ℓ) hC)
  · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ℓ => ?_) hbd
    exact (mclt_cross_bound hg hst hr hgr a b ℓ).2.trans (mul_le_mul_of_nonneg_left (hle ℓ) hC)

/-- The long-run covariance matrix of a strictly stationary vector process with summable
autocovariances is positive semidefinite: it is the limit of `Var(√n ḡ_n)` (F5's
`vlin_prop_6_8_b`). -/
theorem mclt_posSemidef {g : ℤ → Ω → EuclideanSpace ℝ ι} (hg : ∀ t, Measurable (g t))
    (hst : IsStrictlyStationary P g) (hL : MemLp (g 0) 2 P)
    (hs : ∀ a b, Summable fun j : ℤ => autocovMat P g j a b) : (mcltLRV P g).PosSemidef := by
  have hcs := covstat_vec_of_stationary hg hst hL
  have hlim := vlin_prop_6_8_b hcs hs
  have hAL : ∀ (n : ℕ) a, MemLp (fun ω => √(n : ℝ) * sampleMean (fun k : ℕ => g k) n ω a) 2 P :=
    fun n a => by
      have hS0 : MemLp (fun ω => ∑ k ∈ Finset.range n, g k ω) 2 P :=
        memLp_finsetSum (Finset.range n) fun k _ => hcs.1 k
      have hS : MemLp (fun ω => sampleMean (fun k : ℕ => g k) n ω) 2 P :=
        hS0.const_smul ((n : ℝ)⁻¹)
      exact (lln_memLp_two_coord hS a).const_mul _
  have hherm : (mcltLRV P g).IsHermitian := by
    ext a c
    rw [conjTranspose_apply, star_trivial]
    refine tendsto_nhds_unique (hlim c a) ?_
    exact (hlim a c).congr fun n => covariance_comm _ _
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_
  rw [star_trivial]
  have hq : Tendsto (fun n : ℕ => ∑ a, ∑ c, x a *
      (cov[fun ω => √(n : ℝ) * sampleMean (fun k : ℕ => g k) n ω a,
        fun ω => √(n : ℝ) * sampleMean (fun k : ℕ => g k) n ω c; P] * x c)) atTop
      (𝓝 (∑ a, ∑ c, x a * (mcltLRV P g a c * x c))) :=
    tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun c _ =>
      ((hlim a c).mul_const (x c)).const_mul (x a)
  have e : x ⬝ᵥ (mcltLRV P g) *ᵥ x = ∑ a, ∑ c, x a * (mcltLRV P g a c * x c) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [e]
  refine ge_of_tendsto' hq fun n => ?_
  have hv := covariance_fun_sum_fun_sum (μ := P)
    (X := fun a ω => x a * (√(n : ℝ) * sampleMean (fun k : ℕ => g k) n ω a))
    (Y := fun a ω => x a * (√(n : ℝ) * sampleMean (fun k : ℕ => g k) n ω a))
    (fun a => (hAL n a).const_mul _) (fun a => (hAL n a).const_mul _)
  simp only [covariance_const_mul_left, covariance_const_mul_right] at hv
  have h0 : 0 ≤ cov[fun ω => ∑ a, x a * (√(n : ℝ) * sampleMean (fun k : ℕ => g k) n ω a),
      fun ω => ∑ a, x a * (√(n : ℝ) * sampleMean (fun k : ℕ => g k) n ω a); P] := by
    rw [covariance_self (memLp_finsetSum _ fun a _ =>
      (hAL n a).const_mul (x a)).aestronglyMeasurable.aemeasurable]
    exact variance_nonneg _ _
  rw [hv] at h0
  refine h0.trans_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_)
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- The long-run variance of a projection: `Σ_j γ_{t'g}(j) = t'Ωt`. -/
theorem mclt_quad {g : ℤ → Ω → EuclideanSpace ℝ ι}
    (hc2 : ∀ a t, MemLp (fun ω => g t ω a) 2 P)
    (hs : ∀ a b, Summable fun j : ℤ => autocovMat P g j a b) (t : EuclideanSpace ℝ ι) :
    ∑' j : ℤ, autocov P (fun k ω => ∑ a, t a * g k ω a) j =
      t.ofLp ⬝ᵥ (mcltLRV P g).mulVec t.ofLp := by
  have hj : ∀ j : ℤ, autocov P (fun k ω => ∑ a, t a * g k ω a) j =
      ∑ a, ∑ b, t a * (autocovMat P g j a b * t b) := fun j => by
    change cov[fun ω => ∑ a, t a * g j ω a, fun ω => ∑ a, t a * g 0 ω a; P] = _
    have hv := covariance_fun_sum_fun_sum (μ := P) (X := fun a ω => t a * g j ω a)
      (Y := fun b ω => t b * g 0 ω b) (fun a => (hc2 a j).const_mul _)
      (fun b => (hc2 b 0).const_mul _)
    simp only [covariance_const_mul_left, covariance_const_mul_right] at hv
    rw [hv]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [autocovMat, crossCov, Matrix.of_apply]
    ring
  simp_rw [hj]
  rw [Summable.tsum_finsetSum (fun a _ => summable_sum fun b _ =>
    ((hs a b).mul_right (t b)).mul_left (t a))]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Summable.tsum_finsetSum (fun b _ => ((hs a b).mul_right (t b)).mul_left (t a))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tsum_mul_left, tsum_mul_right]
  rfl

/-- **Vector CLT for strong mixing processes** (the vector form of Hansen's Theorem 14.15, used
in Theorems 15.11 and 15.13): if `g_t ∈ ℝ^ι` is strictly stationary, `E g_t = 0`,
`E‖g_t‖^r < ∞` for some `r > 2` and `Σ_ℓ α(ℓ)^{1/2−1/r} < ∞`, then the entries of `Γ(j)` are
absolutely summable, `Ω = Σ_{j ∈ ℤ} Γ(j)` is positive semidefinite and
`n^{−1/2} Σ_{t<n} g_t →d N(0, Ω)`. -/
theorem mclt_vector [DecidableEq ι] {g : ℤ → Ω → EuclideanSpace ℝ ι}
    (hg : ∀ t, Measurable (g t)) (hst : IsStrictlyStationary P g) (hmean : ∫ ω, g 0 ω ∂P = 0)
    {r : ℝ} (hr : 2 < r) (hgr : MemLp (g 0) (ENNReal.ofReal r) P)
    (hsum : Summable fun ℓ : ℕ => alphaMix P g ℓ ^ (1 / 2 - 1 / r)) :
    (∀ a b, Summable fun j : ℤ => |autocovMat P g j a b|) ∧ (mcltLRV P g).PosSemidef ∧
      TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, g k ω)
        atTop id (fun _ => P) (multivariateGaussian 0 (mcltLRV P g)) := by
  have hL : MemLp (g 0) 2 P := by
    have := hgr.mono_exponent (ENNReal.ofReal_le_ofReal hr.le)
    simpa using this
  have habs := mclt_summable hg hst hr hgr hsum
  have hs : ∀ a b, Summable fun j : ℤ => autocovMat P g j a b := fun a b => (habs a b).of_abs
  have hS := mclt_posSemidef hg hst hL hs
  refine ⟨habs, hS, ?_⟩
  set S := mcltLRV P g with hSdef
  have hcs := covstat_vec_of_stationary hg hst hL
  have hc2 : ∀ a t, MemLp (fun ω => g t ω a) 2 P := fun a t => lln_memLp_two_coord (hcs.1 t) a
  have hcr : ∀ a, MemLp (fun ω => g 0 ω a) (ENNReal.ofReal r) P := fun a => by
    have hc : LipschitzWith 1 fun x : EuclideanSpace ℝ ι => x a :=
      (LipschitzWith.eval a).comp (PiLp.lipschitzWith_ofLp 2 _) |>.weaken (by simp)
    exact hc.comp_memLp (by simp) hgr
  have hmean0 : ∀ a, ∫ ω, g 0 ω a ∂P = 0 := fun a => by
    rw [← clt_integral_euclidean_apply (hL.integrable one_le_two), hmean]
    simp
  have hmeas : ∀ n : ℕ, AEMeasurable
      (fun ω => (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, g k ω) P := fun n =>
    (show Measurable (fun ω => (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, g k ω) from
      Measurable.const_smul (g := fun ω => ∑ k ∈ Finset.range n, g k ω)
        (Finset.measurable_fun_sum (Finset.range n) fun k _ => hg k) (√(n : ℝ))⁻¹).aemeasurable
  rw [tendstoInDistribution_iff_tendstoInDistribution_inner aemeasurable_id hmeas]
  intro t
  set f : EuclideanSpace ℝ ι → ℝ := fun y => ∑ j, t j * y j with hfdef
  have hfm : Measurable f :=
    Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (covstat_measurable_coord j)
  set u : ℤ → Ω → ℝ := fun k ω => f (g k ω) with hudef
  have hum : ∀ k, Measurable (u k) := fun k => hfm.comp (hg k)
  have hust : IsStrictlyStationary P u := stat_comp hg hst hfm
  have hu0 : ∫ ω, u 0 ω ∂P = 0 := by
    simp only [hudef, hfdef]
    rw [integral_finsetSum _ fun j _ => ((hc2 j 0).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, hmean0, mul_zero]
  have hur : MemLp (u 0) (ENNReal.ofReal r) P :=
    memLp_finsetSum (μ := P) Finset.univ fun j _ => (hcr j).const_mul (t j)
  have hφ : Measurable fun v : Fin 1 → EuclideanSpace ℝ ι => f (v 0) :=
    hfm.comp (measurable_pi_apply 0)
  have hwin : u = mixWindow 0 (fun v : Fin 1 → EuclideanSpace ℝ ι => f (v 0)) g := by
    funext k ω
    simp [hudef, mixWindow]
  have he : 0 ≤ 1 / 2 - 1 / r := by
    have : 1 / r < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have husum : Summable fun ℓ : ℕ => alphaMix P u ℓ ^ (1 / 2 - 1 / r) := by
    rw [hwin]
    exact theorem_14_12_summable hφ he hsum
  have hquad : ∑' j : ℤ, autocov P u j = t.ofLp ⬝ᵥ S.mulVec t.ofLp := mclt_quad hc2 hs t
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ ι => inner ℝ z t)
      (gaussianReal 0 (∑' j : ℤ, autocov P u j).toNNReal) (multivariateGaussian 0 S) := by
    refine ⟨by fun_prop, ?_⟩
    have hL' := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian 0 S) (innerSL ℝ t)
    have hm0 : ∫ z, (innerSL ℝ t) z ∂(multivariateGaussian 0 S) = 0 := by
      rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
        integral_id_multivariateGaussian, map_zero]
    have hfun : (⇑(innerSL ℝ t) : EuclideanSpace ℝ ι → ℝ) = fun z => inner ℝ z t := by
      funext z
      rw [innerSL_apply_apply, real_inner_comm]
    have hfun' : (⇑(innerSL ℝ t) : EuclideanSpace ℝ ι → ℝ) = fun z => inner ℝ t z := by
      funext z
      rw [innerSL_apply_apply]
    have hv0 : Var[⇑(innerSL ℝ t); multivariateGaussian 0 S] =
        t.ofLp ⬝ᵥ S.mulVec t.ofLp := by
      have hc := covarianceBilin_self (μ := multivariateGaussian 0 S) IsGaussian.memLp_two_id t
      rw [covarianceBilin_multivariateGaussian hS] at hc
      rw [hfun', ← hc]
    rw [hm0, hv0, ← hquad, hfun] at hL'
    exact hL'
  have hclt := (theorem_14_15 hum hust hu0 hr hur husum hlaw).2
  have heq : (fun (n : ℕ) ω => inner ℝ ((√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, g k ω) t) =
      fun (n : ℕ) ω => √(n : ℝ) * sampleMean (fun k : ℕ => u k) n ω := by
    funext n ω
    rw [inner_smul_left, sum_inner]
    simp only [RCLike.conj_to_real, sampleMean, smul_eq_mul, hudef, hfdef]
    rw [← mul_assoc, clt_sqrt_mul_inv]
    congr 1
  rw [heq]
  exact hclt

/-! ### Non-vacuity of the vector mixing CLT -/

/-- The scalar i.i.d. `N(0, 1)` process `asyInstY` of HAN15 `asy_instance` has
`Σ_ℓ α(ℓ)^e < ∞` for every `e > 0` (a window of HAN14's `instU`, Theorems 14.12 and 14.14). -/
theorem mclt_inst_summable {e : ℝ} (he : 0 < e) :
    Summable fun ℓ : ℕ => alphaMix instGauss asyInstY ℓ ^ e := by
  obtain ⟨hm, hind, -⟩ := as_gaussian_iid
  have hw : asyInstY = mixWindow 0 (fun v : Fin 1 → ℝ =>
      (WithLp.toLp 2 fun _ : Fin 1 => v 0 : EuclideanSpace ℝ (Fin 1))) instU := by
    funext t ω
    simp [asyInstY, mixWindow, instU]
  have hφ : Measurable fun v : Fin 1 → ℝ =>
      (WithLp.toLp 2 fun _ : Fin 1 => v 0 : EuclideanSpace ℝ (Fin 1)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun _ => measurable_pi_apply 0)
  rw [hw]
  exact theorem_14_12_summable hφ he.le (mix_summable_iid hm hind he)

/-- Non-vacuity of `mclt_vector`: the i.i.d. `N(0, 1)` process `asyInstY` (as a vector in
`ℝ^1`) is measurable, strictly stationary, mean zero, has `E‖Y‖³ < ∞` and
`Σ_ℓ α(ℓ)^{1/2−1/3} < ∞`. -/
theorem mclt_vector_instance :
    (∀ t, Measurable (asyInstY t)) ∧ IsStrictlyStationary instGauss asyInstY ∧
      ∫ ω, asyInstY 0 ω ∂instGauss = 0 ∧ MemLp (asyInstY 0) (ENNReal.ofReal 3) instGauss ∧
      Summable fun ℓ : ℕ => alphaMix instGauss asyInstY ℓ ^ (1 / 2 - 1 / 3 : ℝ) := by
  obtain ⟨hm, hst, -, hL2, -⟩ := asy_instance
  obtain ⟨-, -, hmean, -, -⟩ := theorem_14_15_instance
  refine ⟨hm, hst, ?_, MemLp.of_eval_piLp fun _ => inst_memLp 3,
    mclt_inst_summable (by norm_num)⟩
  ext i
  rw [clt_integral_euclidean_apply (hL2.integrable one_le_two) i]
  simpa [asyInstY, instU] using hmean

/-- Non-vacuity of `mclt_vector`, conclusion: the vector mixing CLT applies to `asyInstY`. -/
theorem mclt_vector_instance_applies :
    (mcltLRV instGauss asyInstY).PosSemidef ∧
      TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, asyInstY k ω)
        atTop id (fun _ => instGauss) (multivariateGaussian 0 (mcltLRV instGauss asyInstY)) := by
  obtain ⟨hm, hst, hmean, hmem, hsum⟩ := mclt_vector_instance
  exact (mclt_vector hm hst hmean (by norm_num) hmem hsum).2

/-! ### Theorem 15.11 -/

/-- Hayashi, **Proposition 3.1 (b)** (p. 209) for a linear GMM structure, with a positive
semidefinite `S`: the proof of Hayashi's `lgmm_normal` uses only the measurability of `S_xz` and
`ḡ`, the sampling identity, `S_xz →p Σ_xz` and `√n ḡ →d N(0, S)`, not `S > 0`. -/
theorem mclt_lgmm_normal {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]
    {A : ℕ → Ω → Matrix k l ℝ} {b g : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {A₀ : Matrix k l ℝ} {S : Matrix k k ℝ} (hA : ∀ n, Measurable (A n))
    (hg : ∀ n, Measurable (g n)) (hsamp : ∀ n ω, b n ω = mulVecE (A n ω) δ + g n ω)
    (hplim : PlimMat P A A₀) (hS : S.PosSemidef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • g n ω) atTop id (fun _ => P)
      (multivariateGaussian 0 S))
    {W : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (W n)) {W₀ : Matrix k k ℝ}
    (hW : PlimMat P W W₀) (hWt : W₀.transpose = W₀) (hQ : (A₀.transpose * W₀ * A₀).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (lgmmEst A W b n ω - δ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (sandwich A₀ W₀ S)) := by
  have hb : ∀ n, Measurable (b n) := fun n => by
    have e : b n = fun ω => mulVecE (A n ω) δ + g n ω := funext fun ω => hsamp n ω
    rw [e]
    exact (setup_measurable_mulVecE.comp ((hA n).prodMk measurable_const)).add (hg n)
  have hM := gasy_plim_M hplim hW hQ
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (((A n ω).transpose * W n ω *
      A n ω)⁻¹ * (A n ω).transpose * W n ω) (√(n : ℝ) • g n ω)) P := fun n => by
    have hAt := lgmm_measurable_transpose (hA n)
    have h1 : Measurable fun ω => ((A n ω).transpose * W n ω * A n ω)⁻¹ * (A n ω).transpose *
        W n ω :=
      setup_measurable_matMul (setup_measurable_matMul (setup_measurable_inv.comp
        (setup_measurable_matMul (setup_measurable_matMul hAt (hWm n)) (hA n))) hAt)
        (hWm n)
    exact (setup_measurable_mulVecE.comp (h1.prodMk ((hg n).const_smul
      (√(n : ℝ))))).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS hclt hM hmeas
  rw [gasy_MSM _ hWt] at h1
  have hY : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) • (lgmmEst A W b n ω - δ)) P :=
    fun n => (((gset_measurable_gmmCoef (hA n) (hWm n) (hb n)).sub measurable_const).const_smul
      (√(n : ℝ))).aemeasurable
  have h2 := gasy_plim_remainder hplim hW hQ (fun n => √(n : ℝ)) δ
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hY
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, lgmmEst, hsamp n ω, galg_coef_sub, smul_add, ols_mulVecE_smul]
  abel

/-- `E‖Y‖^r < ∞` gives `E|XZ|^{r/2} < ∞` for products of coordinates: `(r, r, r/2)` is a Hölder
triple. -/
theorem mclt_holder {r : ℝ} (hr : 0 < r) :
    ENNReal.HolderTriple (ENNReal.ofReal r) (ENNReal.ofReal r) (ENNReal.ofReal (r / 2)) := ⟨by
  rw [← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), inv_div]
  congr 1
  ring⟩

/-- Hansen, Theorem 15.11 (p. 520): the map from the past path `z = (Y_t, Y_{t−1}, …)` to
`g_t = e_t ⊗ X_t`, whose `(j, c)` entry is `e_{jt}X_{ct}` with `e_{jt} = Y_{jt} − X_t'a_j`. -/
noncomputable def mcltGmap {M : Type*} [Fintype M] (p : ℕ)
    (a : M → EuclideanSpace ℝ (Option (Fin p × M))) (z : ℕ → EuclideanSpace ℝ M) :
    EuclideanSpace ℝ (Σ _ : M, Option (Fin p × M)) :=
  WithLp.toLp 2 fun q => (z 0 q.1 - inner ℝ (regXmap p z) (a q.1)) * regXmap p z q.2

/-- Hansen, Theorem 15.11 (p. 520): `g_t = e_t ⊗ X_t` at every date `t ∈ ℤ`. -/
noncomputable def mcltG {M : Type*} [Fintype M] (Y : ℤ → Ω → EuclideanSpace ℝ M) (p : ℕ)
    (a : M → EuclideanSpace ℝ (Option (Fin p × M))) (t : ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Σ _ : M, Option (Fin p × M)) :=
  mcltGmap p a (pastPath (procPath Y ω) t)

/-- The map `z ↦ g` is measurable. -/
theorem mclt_measurable_Gmap {M : Type*} [Fintype M] (p : ℕ)
    (a : M → EuclideanSpace ℝ (Option (Fin p × M))) : Measurable (mcltGmap p a) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun q => ?_)
  have hin : Measurable fun x : EuclideanSpace ℝ (Option (Fin p × M)) => inner ℝ x (a q.1) :=
    (continuous_id.inner continuous_const).measurable
  exact (((covstat_measurable_coord q.1).comp (measurable_pi_apply 0)).sub
    (hin.comp (reg_measurable_Xmap p))).mul
    ((covstat_measurable_coord q.2).comp (reg_measurable_Xmap p))

omit [IsProbabilityMeasure P] mΩ in
/-- For `t ≥ 0`, the `(j, c)` entry of `g_t` is `e_{jt}X_{ct}` (Hansen's notation (15.5)). -/
theorem mclt_G_apply {M : Type*} [Fintype M] (Y : ℤ → Ω → EuclideanSpace ℝ M) (p : ℕ)
    (a : M → EuclideanSpace ℝ (Option (Fin p × M))) (t : ℕ) (ω : Ω) (j : M)
    (c : Option (Fin p × M)) :
    mcltG Y p a t ω ⟨j, c⟩ = regErr Y p a j t ω * varRegressors p Y t ω c := by
  simp only [mcltG, mcltGmap, regErr, olsErr, regDep, reg_varRegressors_eq]
  simp [pastPath, procPath]

omit [IsProbabilityMeasure P] mΩ in
/-- For `t ≥ 0`, `g_t` is Hayashi's `g_t` (`meG`) of the VAR system. -/
theorem mclt_G_nat {M : Type*} [Fintype M] (Y : ℤ → Ω → EuclideanSpace ℝ M)
    (p : ℕ) (a : M → EuclideanSpace ℝ (Option (Fin p × M))) (t : ℕ) :
    mcltG Y p a t = meG (kk := fun _ => Option (Fin p × M)) (regDep Y)
      (fun _ => varRegressors p Y) (fun _ => varRegressors p Y) a t := by
  funext ω
  ext q
  obtain ⟨j, c⟩ := q
  rw [mclt_G_apply]
  simp [meG, meGmap, meW, regErr, olsErr]

omit [IsProbabilityMeasure P] mΩ in
/-- `g_t = φ(Y_t, …, Y_{t−p})` is a window function of `Y` with `q = p` (Hansen, Theorem 14.12):
`X_t` uses `Y_{t−1}, …, Y_{t−p}` and `e_t` uses `Y_t`. -/
theorem mclt_G_window {M : Type*} [Fintype M] (Y : ℤ → Ω → EuclideanSpace ℝ M) (p : ℕ)
    (a : M → EuclideanSpace ℝ (Option (Fin p × M))) :
    mcltG Y p a = mixWindow p (fun v : Fin (p + 1) → EuclideanSpace ℝ M =>
      mcltGmap p a fun i => if h : i < p + 1 then v ⟨i, h⟩ else 0) Y := by
  have key : ∀ z z' : ℕ → EuclideanSpace ℝ M, (∀ i ≤ p, z i = z' i) →
      mcltGmap p a z = mcltGmap p a z' := by
    intro z z' h
    have hX : regXmap p z = regXmap p z' := by
      ext c
      rcases c with _ | ⟨i, m⟩
      · rfl
      · change z ((i : ℕ) + 1) m = z' ((i : ℕ) + 1) m
        rw [h _ (by omega)]
    simp only [mcltGmap, hX, h 0 (Nat.zero_le _)]
  funext t ω
  simp only [mcltG, mixWindow]
  exact key _ _ fun i hi => by simp [pastPath, procPath, Nat.lt_succ_of_le hi]

/-- Hansen, **Theorem 15.11** (p. 520): the misspecified VAR under mixing. Let `Y_t ∈ ℝ^m` be
strictly stationary with `E‖Y_t‖^r < ∞` for some `r > 4`, let `a` be the projection coefficients
(the errors `e_t = Y_t − A'X_t` are orthogonal to `X_t = (1, Y_{t−1}', …, Y_{t−p}')'`) and `Σ > 0`.
If `Σ_ℓ α(ℓ)^{1/2−2/r} < ∞`, then `a` is the projection coefficient (`regCoef`), `Y_t` is ergodic,
`Ω = Σ_{ℓ ∈ ℤ} E[(e_{t−ℓ} ⊗ X_{t−ℓ})(e_t ⊗ X_t)']` (`mcltLRV` of `g_t = e_t ⊗ X_t`) is positive
semidefinite and `√n(â − a) →d N(0, (I_m ⊗ Q)⁻¹Ω(I_m ⊗ Q)⁻¹)`, `Q = E[X_tX_t']`. Hansen's mixing
condition is `Σ_ℓ α(ℓ)^{1−4/r} < ∞` (see the module docstring). -/
theorem theorem_15_11 {M : Type*} [Fintype M] [DecidableEq M]
    {Y : ℤ → Ω → EuclideanSpace ℝ M} {p : ℕ} {a : M → EuclideanSpace ℝ (Option (Fin p × M))}
    (hY : ∀ t, Measurable (Y t)) (hst : IsStrictlyStationary P Y) {r : ℝ} (hr : 4 < r)
    (hYr : MemLp (Y 0) (ENNReal.ofReal r) P)
    (hsum : Summable fun ℓ : ℕ => alphaMix P Y ℓ ^ (1 / 2 - 2 / r))
    (horth : ∀ j c, ∫ ω, varRegressors p Y 0 ω c * regErr Y p a j 0 ω ∂P = 0)
    (hSg : (regSigma P Y p a).PosDef) :
    (∀ j, a j = regCoef P Y p j) ∧ IsErgodicProc P Y ∧ (mcltLRV P (mcltG Y p a)).PosSemidef ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (asyAhat Y p n ω - meStack a)) atTop
        id (fun _ => P) (multivariateGaussian 0 ((kronS 1 (sigmaXX P (varRegressors p Y)))⁻¹ *
          mcltLRV P (mcltG Y p a) * (kronS 1 (sigmaXX P (varRegressors p Y)))⁻¹)) := by
  have hr0 : 0 < r := by linarith
  have hL : MemLp (Y 0) 2 P := by
    have := hYr.mono_exponent (ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ r by linarith))
    simpa using this
  obtain ⟨hQ, hcoef⟩ := theorem_15_8 hY hst hL p horth hSg
  have he : 0 < 1 / 2 - 2 / r := by
    have : 2 / r < 1 / 2 := by
      rw [div_lt_div_iff₀ hr0 (by norm_num)]
      linarith
    linarith
  have herg : IsErgodicProc P Y := mix_ergodic hY hst (mix_strongMixing_of_summable he hsum)
  -- orthogonality at every date, by stationarity
  have horthT : ∀ j (t : ℕ) c, ∫ ω, varRegressors p Y t ω c * regErr Y p a j t ω ∂P = 0 := by
    intro j t c
    have hid := asy_data_identDistrib hY hst p j t
    have hf : Measurable fun w : ℝ × EuclideanSpace ℝ (Option (Fin p × M)) =>
        w.2 c * (w.1 - inner ℝ w.2 (a j)) :=
      ((covstat_measurable_coord c).comp measurable_snd).mul
        (measurable_fst.sub ((continuous_snd.inner continuous_const).measurable))
    rw [← horth j c]
    exact (hid.comp hf).integral_eq
  have h := asy_meAssumptions hY hst herg hL horthT
  -- `g_t = e_t ⊗ X_t` on `ℤ`: measurable, stationary, in `L^{r/2}`, mean zero, mixing
  have hGm : ∀ t, Measurable (mcltG Y p a t) := fun t =>
    (mclt_measurable_Gmap p a).comp (measurable_pi_iff.2 fun j => hY _)
  have hGst : IsStrictlyStationary P (mcltG Y p a) :=
    theorem_14_2 hY hst (mclt_measurable_Gmap p a)
  have hXr : MemLp (varRegressors p Y 0) (ENNReal.ofReal r) P := reg_X_memLp hY hst hYr p 0
  have hGr : MemLp (mcltG Y p a 0) (ENNReal.ofReal (r / 2)) P := by
    refine MemLp.of_eval_piLp fun q => ?_
    obtain ⟨j, c⟩ := q
    have hb : MemLp (fun ω => inner ℝ (varRegressors p Y 0 ω) (a j)) (ENNReal.ofReal r) P := by
      have h1 := memLp_finsetSum' (μ := P) (p := ENNReal.ofReal r) Finset.univ
        (f := fun c ω => a j c * varRegressors p Y 0 ω c) fun c _ =>
          (setup_coord_memLp hXr c).const_mul _
      convert h1 using 1
      funext ω
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_apply]
    have he' : MemLp (regErr Y p a j 0) (ENNReal.ofReal r) P :=
      (setup_coord_memLp hYr j).sub hb
    have := mclt_holder hr0
    refine (he'.mul (setup_coord_memLp hXr c)).ae_eq (ae_of_all _ fun ω => ?_)
    exact (mclt_G_apply Y p a 0 ω j c).symm
  have hGint : Integrable (mcltG Y p a 0) P :=
    hGr.integrable (by rw [ENNReal.one_le_ofReal]; linarith)
  have hGmean : ∫ ω, mcltG Y p a 0 ω ∂P = 0 := by
    ext q
    obtain ⟨j, c⟩ := q
    rw [clt_integral_euclidean_apply hGint]
    have e : (fun ω => mcltG Y p a 0 ω ⟨j, c⟩) =
        fun ω => varRegressors p Y 0 ω c * regErr Y p a j 0 ω := by
      funext ω
      rw [mul_comm]
      exact mclt_G_apply Y p a 0 ω j c
    rw [e, horth j c]
    simp
  have hφ : Measurable fun v : Fin (p + 1) → EuclideanSpace ℝ M =>
      mcltGmap p a fun i => if h : i < p + 1 then v ⟨i, h⟩ else 0 := by
    refine (mclt_measurable_Gmap p a).comp (measurable_pi_iff.2 fun i => ?_)
    by_cases hi : i < p + 1
    · simp only [hi, ↓reduceDIte]
      exact measurable_pi_apply _
    · simp only [hi, ↓reduceDIte]
      exact measurable_const
  have hGsum : Summable fun ℓ : ℕ => alphaMix P (mcltG Y p a) ℓ ^ (1 / 2 - 1 / (r / 2)) := by
    rw [one_div_div, mclt_G_window]
    exact theorem_14_12_summable hφ he.le hsum
  have hv := mclt_vector hGm hGst hGmean (by linarith : (2 : ℝ) < r / 2) hGr hGsum
  -- the CLT for `√n ḡ`
  have hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      meGbar (kk := fun _ => Option (Fin p × M)) (regDep Y) (fun _ => varRegressors p Y)
        (fun _ => varRegressors p Y) a n ω) atTop id (fun _ => P)
      (multivariateGaussian 0 (mcltLRV P (mcltG Y p a))) := by
    refine hv.2.2.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
    simp only [meGbar, sampleMean, smul_smul, clt_sqrt_mul_inv, mclt_G_nat]
  -- Slutsky, as in Hayashi's Proposition 3.1 (b)
  have hQd : (meSigmaXZ P (fun _ : M => varRegressors p Y)
      (fun _ => varRegressors p Y)).det ≠ 0 := by
    rw [asy_sigmaXZ, kronS_det, Matrix.det_one, one_pow, one_mul]
    exact pow_ne_zero _ hQ.det_pos.ne'
  have hd : ((meSigmaXZ P (fun _ : M => varRegressors p Y)
      (fun _ => varRegressors p Y)).transpose * 1 * meSigmaXZ P (fun _ : M => varRegressors p Y)
      (fun _ => varRegressors p Y)).det ≠ 0 := by
    rw [Matrix.mul_one, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hQd hQd
  have h1 := mclt_lgmm_normal (me_measurable_sxz h) (me_measurable_gbar h a)
    (eq_4_2_5 (regDep Y) (fun _ => varRegressors p Y) (fun _ => varRegressors p Y) a)
    (me_plim_sxz h) hv.2.1 hclt (W := fun _ _ => 1) (fun _ => measurable_const)
    (gasy_plimMat_const 1) transpose_one hd
  rw [Hansen.MultivariateRegression.msys_sandwich_one
    (Hansen.MultivariateRegression.msys_Q_transpose _) hQd, asy_sigmaXZ] at h1
  refine ⟨hcoef, herg, hv.2.1, h1.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl⟩
  dsimp only
  rw [← asy_meEst_eq]
  rfl

/-- Non-vacuity of Theorem 15.11: the scalar VAR(1) instance `asyInstY` (`Y_t` i.i.d. `N(0, 1)`,
true coefficients `0`) satisfies every hypothesis with `r = 5`. -/
theorem theorem_15_11_instance :
    (∀ t, Measurable (asyInstY t)) ∧ IsStrictlyStationary instGauss asyInstY ∧
      MemLp (asyInstY 0) (ENNReal.ofReal 5) instGauss ∧
      (Summable fun ℓ : ℕ => alphaMix instGauss asyInstY ℓ ^ (1 / 2 - 2 / 5 : ℝ)) ∧
      (∀ j c, ∫ ω, varRegressors 1 asyInstY 0 ω c * regErr asyInstY 1 0 j 0 ω ∂instGauss = 0) ∧
      (regSigma instGauss asyInstY 1 0).PosDef := by
  obtain ⟨hm, hst, -, hL2, -, hXF, heF, hmds, hSg, -⟩ := asy_instance
  exact ⟨hm, hst, MemLp.of_eval_piLp fun _ => inst_memLp 5, mclt_inst_summable (by norm_num),
    fun j c => asy_orth hm hst hL2 hXF heF hmds j 0 c, hSg⟩

/-- Non-vacuity of Theorem 15.11, conclusion: it applies to `asyInstY`. -/
theorem theorem_15_11_instance_applies : ∃ V : Matrix (Σ _ : Fin 1, Option (Fin 1 × Fin 1))
    (Σ _ : Fin 1, Option (Fin 1 × Fin 1)) ℝ, TendstoInDistribution
      (fun (n : ℕ) ω => √(n : ℝ) • (asyAhat asyInstY 1 n ω - meStack 0)) atTop id
      (fun _ => instGauss) (multivariateGaussian 0 V) := by
  obtain ⟨hm, hst, hmem, hsum, horth, hSg⟩ := theorem_15_11_instance
  exact ⟨_, (theorem_15_11 hm hst (by norm_num) hmem hsum horth hSg).2.2.2⟩

end Hansen.MultivariateTimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

set_option linter.style.longLine false
#print axioms Hansen.MultivariateTimeSeries.mvPastSpan
#print axioms Hansen.MultivariateTimeSeries.mvproj_complete
#print axioms Hansen.MultivariateTimeSeries.mvProjErr
#print axioms Hansen.MultivariateTimeSeries.mvproj_pastSpan_mono
#print axioms Hansen.MultivariateTimeSeries.mvproj_mem_pastSpan
#print axioms Hansen.MultivariateTimeSeries.mvproj_err_orth
#print axioms Hansen.MultivariateTimeSeries.mvproj_err_mem
#print axioms Hansen.MultivariateTimeSeries.mvproj_err_uncorr
#print axioms Hansen.MultivariateTimeSeries.mvproj_err_norm_le
#print axioms Hansen.MultivariateTimeSeries.mvproj_err_orth_of
#print axioms Hansen.MultivariateTimeSeries.mvproj_coord_covStat
#print axioms Hansen.MultivariateTimeSeries.theorem_15_1
#print axioms Hansen.MultivariateTimeSeries.IsMultWhiteNoise
#print axioms Hansen.MultivariateTimeSeries.mwn_cov
#print axioms Hansen.MultivariateTimeSeries.mwn_isVecWhiteNoise
#print axioms Hansen.MultivariateTimeSeries.mwn_instance
#print axioms Hansen.MultivariateTimeSeries.vlinProc
#print axioms Hansen.MultivariateTimeSeries.vlinMap
#print axioms Hansen.MultivariateTimeSeries.vlin_measurable_map
#print axioms Hansen.MultivariateTimeSeries.vlin_eq_map
#print axioms Hansen.MultivariateTimeSeries.theorem_15_4
#print axioms Hansen.MultivariateTimeSeries.maCoef
#print axioms Hansen.MultivariateTimeSeries.maCoefL
#print axioms Hansen.MultivariateTimeSeries.arPoly
#print axioms Hansen.MultivariateTimeSeries.theorem_15_5
#print axioms Hansen.MultivariateTimeSeries.ma_coeff_mul_range
#print axioms Hansen.MultivariateTimeSeries.ma_coeff_mul_range'
#print axioms Hansen.MultivariateTimeSeries.ma_mul_left
#print axioms Hansen.MultivariateTimeSeries.ma_mul_left_inv
#print axioms Hansen.MultivariateTimeSeries.ma_coefL_eq
#print axioms Hansen.MultivariateTimeSeries.ma_mul_right
#print axioms Hansen.MultivariateTimeSeries.ma_coef_succ_right
#print axioms Hansen.MultivariateTimeSeries.varLag
#print axioms Hansen.MultivariateTimeSeries.ma_coef_eq_varPsi
#print axioms Hansen.MultivariateTimeSeries.ma_coef_three
#print axioms Hansen.MultivariateTimeSeries.ma_coef_three_printed_false
#print axioms Hansen.MultivariateTimeSeries.irf_tsum_change
#print axioms Hansen.MultivariateTimeSeries.maForecast
#print axioms Hansen.MultivariateTimeSeries.irf_forecast_split
#print axioms Hansen.MultivariateTimeSeries.irf_projection
#print axioms Hansen.MultivariateTimeSeries.irf_eq_theta
#print axioms Hansen.MultivariateTimeSeries.cirf
#print axioms Hansen.MultivariateTimeSeries.cirf_levels
#print axioms Hansen.MultivariateTimeSeries.cirf_response
#print axioms Hansen.MultivariateTimeSeries.cirf_tendsto_longRun
#print axioms Hansen.MultivariateTimeSeries.longRun_from_one
#print axioms Hansen.MultivariateTimeSeries.longRun_from_one_ne
#print axioms Hansen.MultivariateTimeSeries.var_companion_row
#print axioms Hansen.MultivariateTimeSeries.var_companion_row_zero
#print axioms Hansen.MultivariateTimeSeries.var_companion_eigen
#print axioms Hansen.MultivariateTimeSeries.var_stable_of_roots
#print axioms Hansen.MultivariateTimeSeries.var1_stable
#print axioms Hansen.MultivariateTimeSeries.var_ma_solves
#print axioms Hansen.MultivariateTimeSeries.varMean
#print axioms Hansen.MultivariateTimeSeries.varSol
#print axioms Hansen.MultivariateTimeSeries.var_solution
#print axioms Hansen.MultivariateTimeSeries.theorem_15_7
#print axioms Hansen.MultivariateTimeSeries.var1_psi
#print axioms Hansen.MultivariateTimeSeries.theorem_15_6
#print axioms Hansen.MultivariateTimeSeries.eq_15_15
#print axioms Hansen.MultivariateTimeSeries.svar_cov_transform
#print axioms Hansen.MultivariateTimeSeries.svar_orth_shocks
#print axioms Hansen.MultivariateTimeSeries.eq_15_16
#print axioms Hansen.MultivariateTimeSeries.svar_chol_unique
#print axioms Hansen.MultivariateTimeSeries.eq_15_17
#print axioms Hansen.MultivariateTimeSeries.svar_ae_iff
#print axioms Hansen.MultivariateTimeSeries.svar_recursive_three
#print axioms Hansen.MultivariateTimeSeries.svar_recursive_three_printed_false
#print axioms Hansen.MultivariateTimeSeries.svar_sqrt_mul_orth
#print axioms Hansen.MultivariateTimeSeries.svar_sqrt_not_unique
#print axioms Hansen.MultivariateTimeSeries.oirf
#print axioms Hansen.MultivariateTimeSeries.svar_oirf_apply
#print axioms Hansen.MultivariateTimeSeries.svar_wold_shocks
#print axioms Hansen.MultivariateTimeSeries.svar_oirf_response
#print axioms Hansen.MultivariateTimeSeries.coirf
#print axioms Hansen.MultivariateTimeSeries.svar_coirf_eq
#print axioms Hansen.MultivariateTimeSeries.svar_coirf_from_one
#print axioms Hansen.MultivariateTimeSeries.svar_coirf_from_one_ne
#print axioms Hansen.MultivariateTimeSeries.fevTotal
#print axioms Hansen.MultivariateTimeSeries.fevContrib
#print axioms Hansen.MultivariateTimeSeries.fevd
#print axioms Hansen.MultivariateTimeSeries.eq_15_20
#print axioms Hansen.MultivariateTimeSeries.svar_fevd_nonneg
#print axioms Hansen.MultivariateTimeSeries.svar_fevd_le_one
#print axioms Hansen.MultivariateTimeSeries.svar_fevd_sum_one
#print axioms Hansen.MultivariateTimeSeries.svar_fev_pos
#print axioms Hansen.MultivariateTimeSeries.svar_var_orth
#print axioms Hansen.MultivariateTimeSeries.eq_15_18
#print axioms Hansen.MultivariateTimeSeries.eq_15_23
#print axioms Hansen.MultivariateTimeSeries.svar_eq_15_23_alg
#print axioms Hansen.MultivariateTimeSeries.svar_order_count
#print axioms Hansen.MultivariateTimeSeries.svar_order_rotation
#print axioms Hansen.MultivariateTimeSeries.svar_order_not_sufficient
#print axioms Hansen.MultivariateTimeSeries.svar_bp_eqs
#print axioms Hansen.MultivariateTimeSeries.svar_bp_identified
#print axioms Hansen.MultivariateTimeSeries.svar_keating_eqs
#print axioms Hansen.MultivariateTimeSeries.svar_keating_identified
#print axioms Hansen.MultivariateTimeSeries.svar_keating_printed_false
#print axioms Hansen.MultivariateTimeSeries.svar_keating_a31_zero
#print axioms Hansen.MultivariateTimeSeries.eq_15_25
#print axioms Hansen.MultivariateTimeSeries.svar_lr_exists
#print axioms Hansen.MultivariateTimeSeries.svar_lr_unique
#print axioms Hansen.MultivariateTimeSeries.svar_lr_B
#print axioms Hansen.MultivariateTimeSeries.svar_lr_printed_false
#print axioms Hansen.MultivariateTimeSeries.svar_sirf_sum
#print axioms Hansen.MultivariateTimeSeries.svar_sirf_from_one
#print axioms Hansen.MultivariateTimeSeries.svar_sirf_from_one_ne
#print axioms Hansen.MultivariateTimeSeries.eq_15_29
#print axioms Hansen.MultivariateTimeSeries.svar_proxy_iv
#print axioms Hansen.MultivariateTimeSeries.svar_proxy_col
#print axioms Hansen.MultivariateTimeSeries.svar_recursive_last
#print axioms Hansen.MultivariateTimeSeries.eq_15_35
#print axioms Hansen.MultivariateTimeSeries.dfmH
#print axioms Hansen.MultivariateTimeSeries.svar_dfm_lag
#print axioms Hansen.MultivariateTimeSeries.eq_15_36
#print axioms Hansen.MultivariateTimeSeries.predStack
#print axioms Hansen.MultivariateTimeSeries.predTop
#print axioms Hansen.MultivariateTimeSeries.pred_companion_step
#print axioms Hansen.MultivariateTimeSeries.pred_companion_iter
#print axioms Hansen.MultivariateTimeSeries.predB
#print axioms Hansen.MultivariateTimeSeries.pred_B_zero
#print axioms Hansen.MultivariateTimeSeries.pred_top_pow
#print axioms Hansen.MultivariateTimeSeries.theorem_15_12
#print axioms Hansen.MultivariateTimeSeries.pred_two
#print axioms Hansen.MultivariateTimeSeries.pred_two_last
#print axioms Hansen.MultivariateTimeSeries.pred_two_printed_false
#print axioms Hansen.MultivariateTimeSeries.theorem_15_12_orth
#print axioms Hansen.MultivariateTimeSeries.pred_local_projection
#print axioms Hansen.MultivariateTimeSeries.pred_chang_sakata
#print axioms Hansen.MultivariateTimeSeries.ex15_eig_two
#print axioms Hansen.MultivariateTimeSeries.ex15_quad_stable
#print axioms Hansen.MultivariateTimeSeries.ex15_stable_two
#print axioms Hansen.MultivariateTimeSeries.exercise_15_1_a_eigen
#print axioms Hansen.MultivariateTimeSeries.exercise_15_1_a
#print axioms Hansen.MultivariateTimeSeries.exercise_15_1_b
#print axioms Hansen.MultivariateTimeSeries.exercise_15_1_c
#print axioms Hansen.MultivariateTimeSeries.exercise_15_1_a_stationary
#print axioms Hansen.MultivariateTimeSeries.exercise_15_1_c_stationary
#print axioms Hansen.MultivariateTimeSeries.exercise_15_1_b_no_stationary_solution
#print axioms Hansen.MultivariateTimeSeries.ex15_2_lags
#print axioms Hansen.MultivariateTimeSeries.exercise_15_2
#print axioms Hansen.MultivariateTimeSeries.exercise_15_2_stationary
#print axioms Hansen.MultivariateTimeSeries.exercise_15_3
#print axioms Hansen.MultivariateTimeSeries.exercise_15_4
#print axioms Hansen.MultivariateTimeSeries.exercise_15_4_cov
#print axioms Hansen.MultivariateTimeSeries.exercise_15_5
#print axioms Hansen.MultivariateTimeSeries.exercise_15_6
#print axioms Hansen.MultivariateTimeSeries.ex15_sel
#print axioms Hansen.MultivariateTimeSeries.exercise_15_7_companion
#print axioms Hansen.MultivariateTimeSeries.exercise_15_7_irf
#print axioms Hansen.MultivariateTimeSeries.ex15_noGrangerCause
#print axioms Hansen.MultivariateTimeSeries.exercise_15_8
#print axioms Hansen.MultivariateTimeSeries.exercise_15_9
#print axioms Hansen.MultivariateTimeSeries.exercise_15_10
#print axioms Hansen.MultivariateTimeSeries.exercise_15_11_two
#print axioms Hansen.MultivariateTimeSeries.exercise_15_11_three_coef
#print axioms Hansen.MultivariateTimeSeries.exercise_15_11_three
#print axioms Hansen.MultivariateTimeSeries.ex15_cholTwo
#print axioms Hansen.MultivariateTimeSeries.exercise_15_12_a
#print axioms Hansen.MultivariateTimeSeries.exercise_15_12_a_printed
#print axioms Hansen.MultivariateTimeSeries.exercise_15_12_b
#print axioms Hansen.MultivariateTimeSeries.exercise_15_12_c
#print axioms Hansen.MultivariateTimeSeries.exercise_15_12_e_reorder
#print axioms Hansen.MultivariateTimeSeries.ex15_sqrt_036
#print axioms Hansen.MultivariateTimeSeries.exercise_15_12_d
#print axioms Hansen.MultivariateTimeSeries.exercise_15_12_e
#print axioms Hansen.MultivariateTimeSeries.exercise_15_12_f
#print axioms Hansen.MultivariateTimeSeries.exercise_15_17_a
#print axioms Hansen.MultivariateTimeSeries.ex15_17_eqs
#print axioms Hansen.MultivariateTimeSeries.ex15_18_eqs
#print axioms Hansen.MultivariateTimeSeries.exercise_15_17_b
#print axioms Hansen.MultivariateTimeSeries.exercise_15_17_b_a31_zero
#print axioms Hansen.MultivariateTimeSeries.ex15_simultaneous
#print axioms Hansen.MultivariateTimeSeries.exercise_15_17_c
#print axioms Hansen.MultivariateTimeSeries.exercise_15_18_a
#print axioms Hansen.MultivariateTimeSeries.exercise_15_18_b
#print axioms Hansen.MultivariateTimeSeries.exercise_15_18_b_a31_zero
#print axioms Hansen.MultivariateTimeSeries.exercise_15_20_a
#print axioms Hansen.MultivariateTimeSeries.exercise_15_20_b
#print axioms Hansen.MultivariateTimeSeries.regDep
#print axioms Hansen.MultivariateTimeSeries.regErr
#print axioms Hansen.MultivariateTimeSeries.regSigma
#print axioms Hansen.MultivariateTimeSeries.regCoef
#print axioms Hansen.MultivariateTimeSeries.regSigmaHat
#print axioms Hansen.MultivariateTimeSeries.regXmap
#print axioms Hansen.MultivariateTimeSeries.reg_varRegressors_eq
#print axioms Hansen.MultivariateTimeSeries.reg_measurable_Xmap
#print axioms Hansen.MultivariateTimeSeries.reg_measurable_X
#print axioms Hansen.MultivariateTimeSeries.reg_X_some
#print axioms Hansen.MultivariateTimeSeries.reg_X_none
#print axioms Hansen.MultivariateTimeSeries.reg_window
#print axioms Hansen.MultivariateTimeSeries.reg_window_stat
#print axioms Hansen.MultivariateTimeSeries.reg_data_eq
#print axioms Hansen.MultivariateTimeSeries.reg_measurable_data
#print axioms Hansen.MultivariateTimeSeries.reg_data_stat
#print axioms Hansen.MultivariateTimeSeries.reg_data_stat_erg
#print axioms Hansen.MultivariateTimeSeries.reg_meW_stat_erg
#print axioms Hansen.MultivariateTimeSeries.reg_X_memLp
#print axioms Hansen.MultivariateTimeSeries.reg_lp_sum
#print axioms Hansen.MultivariateTimeSeries.reg_gram
#print axioms Hansen.MultivariateTimeSeries.reg_relation_apply
#print axioms Hansen.MultivariateTimeSeries.theorem_15_8
#print axioms Hansen.MultivariateTimeSeries.eq_15_7
#print axioms Hansen.MultivariateTimeSeries.reg_systems_ols
#print axioms Hansen.MultivariateTimeSeries.theorem_15_9
#print axioms Hansen.MultivariateTimeSeries.asyAhat
#print axioms Hansen.MultivariateTimeSeries.asyOmega
#print axioms Hansen.MultivariateTimeSeries.asy_sigmaXZ
#print axioms Hansen.MultivariateTimeSeries.asy_smat
#print axioms Hansen.MultivariateTimeSeries.asy_meEst_eq
#print axioms Hansen.MultivariateTimeSeries.asy_data_identDistrib
#print axioms Hansen.MultivariateTimeSeries.asy_integrable
#print axioms Hansen.MultivariateTimeSeries.asy_orth
#print axioms Hansen.MultivariateTimeSeries.asy_meAssumptions
#print axioms Hansen.MultivariateTimeSeries.asy_assumption44
#print axioms Hansen.MultivariateTimeSeries.asy_g_memLp
#print axioms Hansen.MultivariateTimeSeries.asy_assumption45
#print axioms Hansen.MultivariateTimeSeries.theorem_15_10
#print axioms Hansen.MultivariateTimeSeries.asy_assumption47
#print axioms Hansen.MultivariateTimeSeries.asy_homoskedastic
#print axioms Hansen.MultivariateTimeSeries.asyXtX
#print axioms Hansen.MultivariateTimeSeries.asyVhom
#print axioms Hansen.MultivariateTimeSeries.asyGhat
#print axioms Hansen.MultivariateTimeSeries.asyVrobust
#print axioms Hansen.MultivariateTimeSeries.asyOmegaNW
#print axioms Hansen.MultivariateTimeSeries.asyVNW
#print axioms Hansen.MultivariateTimeSeries.asy_inv_smul
#print axioms Hansen.MultivariateTimeSeries.asy_XtX_eq
#print axioms Hansen.MultivariateTimeSeries.asy_vhom_consistent
#print axioms Hansen.MultivariateTimeSeries.asy_meSxz_transpose
#print axioms Hansen.MultivariateTimeSeries.asy_sandwich_one
#print axioms Hansen.MultivariateTimeSeries.asy_vrobust_eq
#print axioms Hansen.MultivariateTimeSeries.asy_vrobust_consistent
#print axioms Hansen.MultivariateTimeSeries.asyK
#print axioms Hansen.MultivariateTimeSeries.asy_card_coef
#print axioms Hansen.MultivariateTimeSeries.asyAIC
#print axioms Hansen.MultivariateTimeSeries.asy_aic_div
#print axioms Hansen.MultivariateTimeSeries.asy_aic_stata
#print axioms Hansen.MultivariateTimeSeries.asyInstY
#print axioms Hansen.MultivariateTimeSeries.asyInstFiltration
#print axioms Hansen.MultivariateTimeSeries.asy_inst_meas
#print axioms Hansen.MultivariateTimeSeries.asy_inst_err
#print axioms Hansen.MultivariateTimeSeries.asy_inst_X
#print axioms Hansen.MultivariateTimeSeries.asy_instance
#print axioms Hansen.MultivariateTimeSeries.asy_instance_applies
#print axioms Hansen.MultivariateTimeSeries.mcltLRV
#print axioms Hansen.MultivariateTimeSeries.mclt_cross_bound
#print axioms Hansen.MultivariateTimeSeries.mclt_summable
#print axioms Hansen.MultivariateTimeSeries.mclt_posSemidef
#print axioms Hansen.MultivariateTimeSeries.mclt_quad
#print axioms Hansen.MultivariateTimeSeries.mclt_vector
#print axioms Hansen.MultivariateTimeSeries.mclt_inst_summable
#print axioms Hansen.MultivariateTimeSeries.mclt_vector_instance
#print axioms Hansen.MultivariateTimeSeries.mclt_vector_instance_applies
#print axioms Hansen.MultivariateTimeSeries.mclt_lgmm_normal
#print axioms Hansen.MultivariateTimeSeries.mclt_holder
#print axioms Hansen.MultivariateTimeSeries.mcltGmap
#print axioms Hansen.MultivariateTimeSeries.mcltG
#print axioms Hansen.MultivariateTimeSeries.mclt_measurable_Gmap
#print axioms Hansen.MultivariateTimeSeries.mclt_G_apply
#print axioms Hansen.MultivariateTimeSeries.mclt_G_nat
#print axioms Hansen.MultivariateTimeSeries.mclt_G_window
#print axioms Hansen.MultivariateTimeSeries.theorem_15_11
#print axioms Hansen.MultivariateTimeSeries.theorem_15_11_instance
#print axioms Hansen.MultivariateTimeSeries.theorem_15_11_instance_applies
#print axioms Hansen.MultivariateTimeSeries.tsc_ols_normal_of_clt
#print axioms Hansen.MultivariateTimeSeries.tscScore
#print axioms Hansen.MultivariateTimeSeries.theorem_14_35_mixing
#print axioms Hansen.MultivariateTimeSeries.tscArX
#print axioms Hansen.MultivariateTimeSeries.tsc_arX_nat
#print axioms Hansen.MultivariateTimeSeries.tscArMap
#print axioms Hansen.MultivariateTimeSeries.tsc_measurable_arMap
#print axioms Hansen.MultivariateTimeSeries.tsc_ar_window
#print axioms Hansen.MultivariateTimeSeries.tsc_ar_hyps
#print axioms Hansen.MultivariateTimeSeries.theorem_14_32
#print axioms Hansen.MultivariateTimeSeries.theorem_14_32_instance
#print axioms Hansen.MultivariateTimeSeries.theorem_14_32_instance_applies
#print axioms Hansen.MultivariateTimeSeries.theorem_14_35_mixing_instance
#print axioms Hansen.MultivariateTimeSeries.tsc_asFilt_memLp
#print axioms Hansen.MultivariateTimeSeries.tscArCoef
#print axioms Hansen.MultivariateTimeSeries.tscArErr
#print axioms Hansen.MultivariateTimeSeries.tsc_inner_arCoef
#print axioms Hansen.MultivariateTimeSeries.tsc_mds_orth
#print axioms Hansen.MultivariateTimeSeries.tsc_ar_projErr
#print axioms Hansen.MultivariateTimeSeries.tscLagFiltration
#print axioms Hansen.MultivariateTimeSeries.tsc_ar_mds
#print axioms Hansen.MultivariateTimeSeries.tsc_ar_mds_homoskedastic
#print axioms Hansen.MultivariateTimeSeries.tscArSol
#print axioms Hansen.MultivariateTimeSeries.tsc_arSol_hyps
#print axioms Hansen.MultivariateTimeSeries.theorem_14_30
#print axioms Hansen.MultivariateTimeSeries.theorem_14_31
#print axioms Hansen.MultivariateTimeSeries.tscInfoFiltration
#print axioms Hansen.MultivariateTimeSeries.theorem_14_31_instance
#print axioms Hansen.MultivariateTimeSeries.theorem_14_31_instance_applies
