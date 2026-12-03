/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMultivariateTimeSeries.Asymptotics
import EMFErgodicStationary.MDSCLT
import EMFErgodicStationary.VectorLinear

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
