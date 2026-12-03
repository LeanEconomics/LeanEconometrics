/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.Projection
import EMFErgodicStationary.VectorLinear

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
