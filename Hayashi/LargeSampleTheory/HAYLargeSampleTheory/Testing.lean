/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.OLSAsymptotics
import EMFSamplingDistributions.GaussianQuadratic
import EMFMatrixAlgebra.Loewner
import EMFAsymptotics.DeltaMethod

/-!
# Hypothesis testing: robust `t`, Wald and nonlinear Wald statistics

Hayashi, *Econometrics* (2000), §2.4, pp. 117–123.

Proved:
* `Avar(b) = Σ_xx⁻¹SΣ_xx⁻¹` is positive definite under Assumptions 2.4–2.5 (`test_avar_posDef`);
* a quadratic form `cₙ'Qₙ⁻¹cₙ` with `cₙ →d N(0, Q)`, `Q > 0`, `Qₙ →p Q` converges to `χ²(#)`
  (`test_wald_core`, Lemma 2.4(d) with F3's `gq_mahalanobis`);
* **Proposition 2.3**: (a) the robust `t`-ratio (2.4.1) is asymptotically `N(0, 1)` under
  `H₀ : βₖ = β̄ₖ` (`prop_2_3_a`); (b) the Wald statistic (2.4.2) is asymptotically `χ²(#r)` under
  `H₀ : Rβ = r` (`prop_2_3_b`); (c) the nonlinear Wald statistic (2.4.11) is asymptotically
  `χ²(#a)` under `H₀ : a(β) = 0`, with (2.4.7)–(2.4.9) (`eq_2_4_7`, `prop_2_3_c`);
* the `t`-test is consistent (p. 120): under a fixed alternative `βₖ ≠ β̄ₖ`,
  `P(|tₖ| > c) → 1` for every `c` (`test_t_consistent`);
* local alternatives (2.4.3)–(2.4.5): along a Pitman drift the `t`-ratio converges to
  `N(μ, 1)`, `μ = γ/√Avar(bₖ)` (`eq_2_4_4`).

The nonlinear Wald test is stated with a matrix function `A(·)` that is continuous at `β` and
equals the derivative of `a` at `β`, which is what the proof uses (the book assumes continuous
first derivatives).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.SamplingDistributions
open Econometrics.MatrixAlgebra
open scoped ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

/-! ### Gaussian facts -/

/-- `t'Z ~ N(0, t'St)` for `Z ~ N(0, S)`. -/
theorem test_inner_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t : EuclideanSpace ℝ ι) :
    HasLaw (fun z : EuclideanSpace ℝ ι => inner ℝ z t)
      (gaussianReal 0 (t.ofLp ⬝ᵥ S.mulVec t.ofLp).toNNReal) (multivariateGaussian 0 S) := by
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
  have hv0 : Var[⇑(innerSL ℝ t); multivariateGaussian 0 S] = t.ofLp ⬝ᵥ S.mulVec t.ofLp := by
    have hc := covarianceBilin_self (μ := multivariateGaussian 0 S) IsGaussian.memLp_two_id t
    rw [covarianceBilin_multivariateGaussian hS] at hc
    rw [hfun', ← hc]
  rw [hm0, hv0, hfun] at hL'
  exact hL'

/-- Hayashi, p. 119: `Avar(b) = Σ_xx⁻¹SΣ_xx⁻¹` is positive definite under Assumptions 2.4–2.5. -/
theorem test_avar_posDef [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) : (avar P y x β).PosDef := by
  obtain ⟨ℱ, hmds⟩ := h5.mds
  have hS : (smat P y x β).PosSemidef := by
    have h1 := clt_covMat_posSemidef h5.g_sq
    rw [mdsclt_covMat_eq hmds 0] at h1
    exact h1
  have hSd : (smat P y x β).PosDef := hS.posDef_iff_det_ne_zero.2 h5.S_nonsing
  have hrk : ((sigmaXX P x)⁻¹).rank = Fintype.card k :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2
      (Matrix.isUnit_nonsing_inv_det_iff.2 (isUnit_iff_ne_zero.2 h.rank)))
  have h2 := (theorem_A_4_1 (smat P y x β) (sigmaXX P x)⁻¹).2 hSd hrk
  rwa [Matrix.transpose_nonsing_inv, ols_sigmaXX_transpose] at h2

/-- Hayashi, Lemma 2.4(d) with a normal limit (pp. 93, 119): if `cₙ →d N(0, Q)` with `Q`
positive definite and `Qₙ →p Q`, then `cₙ'Qₙ⁻¹cₙ →d χ²(#)` (`c'Q⁻¹c ~ χ²`, F3's
`gq_mahalanobis`). -/
theorem test_wald_core {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] [IsProbabilityMeasure P]
    {Q : Matrix q q ℝ} (hQ : Q.PosDef) {c : ℕ → Ω → EuclideanSpace ℝ q}
    (hc : TendstoInDistribution c atTop id (fun _ => P) (multivariateGaussian 0 Q))
    {Qn : ℕ → Ω → Matrix q q ℝ} (hQn : PlimMat P Qn Q)
    (hm : ∀ n, AEMeasurable (fun ω => inner ℝ (c n ω) (mulVecE (Qn n ω)⁻¹ (c n ω))) P) :
    TendstoInDistribution (fun n ω => inner ℝ (c n ω) (mulVecE (Qn n ω)⁻¹ (c n ω))) atTop id
      (fun _ => P) (chiSq (Fintype.card q)) := by
  have h1 := lemma_2_4_d hc hQn (theorem_A_4_2 hQ).1 hm
  refine slutsky_tendstoInDistribution_id_of_hasLaw h1 ?_
  have h2 := gq_mahalanobis hQ (HasLaw.id (μ := multivariateGaussian 0 Q))
  have he : (fun ω : EuclideanSpace ℝ q =>
      WithLp.ofLp (id ω - 0) ⬝ᵥ (Q⁻¹ *ᵥ WithLp.ofLp (id ω - 0)))
      = fun z => inner ℝ (id z) (mulVecE Q⁻¹ (id z)) := by
    funext z
    simp only [id, sub_zero, EuclideanSpace.inner_eq_star_dotProduct, mulVecE, star_trivial]
    exact dotProduct_comm _ _
  rwa [he] at h2

/-! ### Proposition 2.3 -/

/-- Hayashi, (2.4.1), p. 117: the robust `t`-ratio `tₖ = √n(bₖ − β̄ₖ)/√(Avar(b)^ₖₖ)`. -/
noncomputable def tRobust (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (Shat : ℕ → Ω → Matrix k k ℝ) (j : k) (βbar : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  √(n : ℝ) * (olsB y x n ω j - βbar) / √(avarHat x Shat n ω j j)

/-- Hayashi, (2.4.2), p. 118: the Wald statistic `W = n(Rb − r)'{R Avar(b)^ R'}⁻¹(Rb − r)`. -/
noncomputable def waldStat {q : Type*} [Fintype q] [DecidableEq q] (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Shat : ℕ → Ω → Matrix k k ℝ) (R : Matrix q k ℝ)
    (r : EuclideanSpace ℝ q) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * inner ℝ (mulVecE R (olsB y x n ω) - r)
    (mulVecE (R * avarHat x Shat n ω * R.transpose)⁻¹ (mulVecE R (olsB y x n ω) - r))

/-- `avarHat` is measurable when `Ŝ` is. -/
theorem test_measurable_avarHat {Shat : ℕ → Ω → Matrix k k ℝ} (hx : ∀ t, Measurable (x t))
    (hS : ∀ n, Measurable (Shat n)) (n : ℕ) : Measurable (avarHat x Shat n) := by
  have hi : Measurable fun ω => (sxx x n ω)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_sxx hx n)
  exact setup_measurable_matMul (setup_measurable_matMul hi (hS n)) hi

/-- Hayashi, **Proposition 2.3 (b)** (p. 118): under Assumptions 2.1–2.5, a consistent `Ŝ`, and
`H₀ : Rβ = r` with `R` (`#r × K`) of full row rank, `W →d χ²(#r)` (2.4.2). -/
theorem prop_2_3_b {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] [IsProbabilityMeasure P]
    (h : OLSAssumptions P y x β) (h5 : Assumption25 P y x β) {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat (smat P y x β)) (hSm : ∀ n, Measurable (Shat n)) (R : Matrix q k ℝ)
    (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q) (h0 : mulVecE R β = r) :
    TendstoInDistribution (waldStat y x Shat R r) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  have hb := prop_2_1_b h h5
  have hV := (test_avar_posDef h h5)
  have hc := hb.continuous_comp (slutsky_continuous_mulVecE R)
  have hc' := slutsky_tendstoInDistribution_id_of_hasLaw hc
    ⟨(slutsky_continuous_mulVecE R).aemeasurable,
      slutsky_map_multivariateGaussian_mulVecE R hV.posSemidef⟩
  have hQ : (R * avar P y x β * R.transpose).PosDef := by
    have := (theorem_A_4_1 (avar P y x β) R.transpose).2 hV (by rw [Matrix.rank_transpose, hR])
    rwa [Matrix.transpose_transpose] at this
  have hQn : PlimMat P (fun n ω => R * avarHat x Shat n ω * R.transpose)
      (R * avar P y x β * R.transpose) :=
    cmt_plimMat_mul (cmt_plimMat_mul (fun i j => modes_tendstoInMeasure_of_tendsto_const
      tendsto_const_nhds) (prop_2_1_c h hS)) (fun i j => modes_tendstoInMeasure_of_tendsto_const
      tendsto_const_nhds)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (mulVecE R (√(n : ℝ) • (olsB y x n ω - β)))
      (mulVecE (R * avarHat x Shat n ω * R.transpose)⁻¹
        (mulVecE R (√(n : ℝ) • (olsB y x n ω - β))))) P := fun (n : ℕ) => by
    have hv : Measurable fun ω => mulVecE R (√(n : ℝ) • (olsB y x n ω - β)) :=
      (slutsky_continuous_mulVecE R).measurable.comp
        (((setup_measurable_olsB h.meas_y h.meas_x n).sub measurable_const).const_smul
          (√(n : ℝ)))
    have hA : Measurable fun ω => (R * avarHat x Shat n ω * R.transpose)⁻¹ :=
      setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul
        measurable_const (test_measurable_avarHat h.meas_x hSm n)) measurable_const)
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hA.prodMk hv)))).aemeasurable
  have hW := test_wald_core hQ hc' hQn hm
  refine hW.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  have he : mulVecE R (√(n : ℝ) • (olsB y x n ω - β)) =
      √(n : ℝ) • (mulVecE R (olsB y x n ω) - r) := by
    rw [ols_mulVecE_smul, ← h0]
    congr 1
    ext a
    simp [mulVecE, Matrix.mulVec_sub]
  simp only [Function.comp_apply, he, ols_mulVecE_smul, real_inner_smul_left,
    real_inner_smul_right, waldStat]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Scalar Slutsky for the `t`-ratio: if `Xₙ →d N(0, v)` with `v > 0` and `Dₙ →p v`, then
`Xₙ/√Dₙ →d N(0, 1)` (Lemma 2.4(c), p. 92). -/
theorem test_div_sqrt {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X D : ℕ → Ω' → ℝ} {v : ℝ} (hv : 0 < v)
    (hX : TendstoInDistribution X atTop id (fun _ => Q) (gaussianReal 0 v.toNNReal))
    (hD : TendstoInMeasure Q D atTop (fun _ => v)) (hDm : ∀ n, Measurable (D n)) :
    TendstoInDistribution (fun n ω => X n ω / √(D n ω)) atTop id (fun _ => Q)
      (gaussianReal 0 1) := by
  have hc : ContinuousAt (fun z : ℝ => (√z)⁻¹) v :=
    (Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_ne_zero'.2 hv)
  have hU := theorem_6_6 hD hc
  have hUm : ∀ n, AEMeasurable (fun ω => (√(D n ω))⁻¹) Q := fun n =>
    (Real.continuous_sqrt.measurable.comp (hDm n)).inv.aemeasurable
  have h1 := hX.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd) hU hUm
  have hlaw : HasLaw (fun z : ℝ => id z * (√v)⁻¹) (gaussianReal 0 1)
      (gaussianReal 0 v.toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun z : ℝ => id z * (√v)⁻¹) = (· * (√v)⁻¹) from rfl,
      gaussianReal_map_mul_const, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv.le, NNReal.coe_one, inv_pow,
      Real.sq_sqrt hv.le]
    exact inv_mul_cancel₀ hv.ne'
  exact (slutsky_tendstoInDistribution_id_of_hasLaw h1 hlaw).congr
    (fun n => Eventually.of_forall fun ω => by simp [div_eq_mul_inv]) .rfl

/-- `e_j'Ve_j = V_jj`. -/
theorem test_single_quad (V : Matrix k k ℝ) (j : k) :
    (EuclideanSpace.single j (1 : ℝ)).ofLp ⬝ᵥ V.mulVec (EuclideanSpace.single j (1 : ℝ)).ofLp =
      V j j := by
  simp [EuclideanSpace.single, Matrix.mulVec, dotProduct]

/-- `√n(bⱼ − βⱼ) →d N(0, Avar(b)ⱼⱼ)`, from Proposition 2.1(b). -/
theorem test_coord_clt [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (j : k) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (olsB y x n ω j - β j)) atTop id
      (fun _ => P) (gaussianReal 0 (avar P y x β j j).toNNReal) := by
  have hb := prop_2_1_b h h5
  have hV := test_avar_posDef h h5
  have h1 := hb.continuous_comp (g := fun z => inner ℝ z (EuclideanSpace.single j (1 : ℝ)))
    (continuous_id.inner continuous_const)
  have hl := test_inner_gaussian hV.posSemidef (EuclideanSpace.single j (1 : ℝ))
  rw [test_single_quad] at hl
  refine (slutsky_tendstoInDistribution_id_of_hasLaw h1 hl).congr
    (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp [EuclideanSpace.inner_single_right]

/-- Hayashi, **Proposition 2.3 (a)** (p. 118): under Assumptions 2.1–2.5 and a consistent `Ŝ`,
under `H₀ : βⱼ = β̄ⱼ` the robust `t`-ratio (2.4.1) satisfies `tⱼ →d N(0, 1)`. -/
theorem prop_2_3_a [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat (smat P y x β)) (hSm : ∀ n, Measurable (Shat n)) (j : k) :
    TendstoInDistribution (tRobust y x Shat j (β j)) atTop id (fun _ => P) (gaussianReal 0 1) :=
  test_div_sqrt (test_avar_posDef h h5).diag_pos (test_coord_clt h h5 j) (prop_2_1_c h hS j j)
    fun n => (test_measurable_avarHat h.meas_x hSm n).eval_matrix

/-- Hayashi, p. 120: the `t`-test is consistent. If the true `βⱼ` differs from the hypothesised
`β̄ⱼ`, then for every critical value `c`, `P(|tⱼ| ≤ c) → 0`: the power tends to one. -/
theorem test_t_consistent [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat (smat P y x β)) (j : k) {βbar : ℝ} (hne : β j ≠ βbar) (c : ℝ) :
    Tendsto (fun n => P {ω | |tRobust y x Shat j βbar n ω| ≤ c}) atTop (𝓝 0) := by
  set v := avar P y x β j j
  have hv : 0 < v := (test_avar_posDef h h5).diag_pos
  set d := (β j - βbar) / √v
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.2 hne) (Real.sqrt_ne_zero'.2 hv)
  have hb := (modes_tendstoInMeasure_euclidean_iff.1 (prop_2_1_a h)) j
  have hY : TendstoInMeasure P (fun n ω => (olsB y x n ω j - βbar) / √(avarHat x Shat n ω j j))
      atTop (fun _ => d) :=
    theorem_6_6_pair hb (prop_2_1_c h hS j j) (g := fun p : ℝ × ℝ => (p.1 - βbar) / √p.2)
      ((continuous_fst.sub continuous_const).continuousAt.div
        (Real.continuous_sqrt.comp continuous_snd).continuousAt (Real.sqrt_ne_zero'.2 hv))
  rw [tendstoInMeasure_iff_dist] at hY
  have hY2 := hY (|d| / 2) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, c < √(n : ℝ) * (|d| / 2) := by
    have ht : Tendsto (fun n : ℕ => √(n : ℝ) * (|d| / 2)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity)
    exact (eventually_atTop.1 (ht.eventually_gt_atTop c))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hY2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  refine measure_mono fun ω hω => ?_
  change |tRobust y x Shat j βbar n ω| ≤ c at hω
  change |d| / 2 ≤ dist ((olsB y x n ω j - βbar) / √(avarHat x Shat n ω j j)) d
  by_contra hlt
  rw [not_le] at hlt
  rw [Real.dist_eq] at hlt
  have hY' : |d| / 2 < |(olsB y x n ω j - βbar) / √(avarHat x Shat n ω j j)| := by
    have := abs_sub_abs_le_abs_sub d ((olsB y x n ω j - βbar) / √(avarHat x Shat n ω j j))
    rw [abs_sub_comm] at this
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have ht : |tRobust y x Shat j βbar n ω| =
      √(n : ℝ) * |(olsB y x n ω j - βbar) / √(avarHat x Shat n ω j j)| := by
    rw [tRobust, mul_div_assoc, abs_mul, abs_of_pos hs]
  have := hN n (le_of_max_le_left hn)
  nlinarith

/-- Hayashi, (2.4.4)–(2.4.5), pp. 120–121 (local alternatives): along a Pitman drift
`βₖ⁽ⁿ⁾ = β̄ₖ + γ/√n`, write `tₖ = √n(bₖ − βₖ⁽ⁿ⁾)/√Avar(bₖ)^ + γ/√Avar(bₖ)^`. If the first term
is asymptotically `N(0, 1)` (Proposition 2.3(a) for the `n`-th DGP) and `Avar(bₖ)^ →p Avar(bₖ)`,
then `tₖ →d N(μ, 1)` with `μ = γ/√Avar(bₖ)`. -/
theorem eq_2_4_4 {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {T D : ℕ → Ω' → ℝ} {v γ : ℝ} (hv : 0 < v)
    (hT : TendstoInDistribution T atTop id (fun _ => Q) (gaussianReal 0 1))
    (hD : TendstoInMeasure Q D atTop (fun _ => v)) (hDm : ∀ n, Measurable (D n)) :
    TendstoInDistribution (fun n ω => T n ω + γ / √(D n ω)) atTop id (fun _ => Q)
      (gaussianReal (γ / √v) 1) := by
  have hc : ContinuousAt (fun z : ℝ => γ / √z) v :=
    continuousAt_const.div (Real.continuous_sqrt.continuousAt) (Real.sqrt_ne_zero'.2 hv)
  have h1 := hT.add_of_tendstoInMeasure_const (theorem_6_6 hD hc) fun n =>
    (measurable_const.div (Real.continuous_sqrt.measurable.comp (hDm n))).aemeasurable
  refine slutsky_tendstoInDistribution_id_of_hasLaw h1 ⟨by fun_prop, ?_⟩
  rw [show (fun z : ℝ => id z + γ / √v) = (· + γ / √v) from rfl, gaussianReal_map_add_const,
    zero_add]


/-! ### Nonlinear restrictions -/

/-- Hayashi, (2.4.11), p. 122: the nonlinear Wald statistic
`W = n·a(b)'{A(b) Avar(b)^ A(b)'}⁻¹a(b)`, with `A(·)` the matrix of first derivatives. -/
noncomputable def waldNL {q : Type*} [Fintype q] [DecidableEq q] (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Shat : ℕ → Ω → Matrix k k ℝ)
    (a : EuclideanSpace ℝ k → EuclideanSpace ℝ q) (A : EuclideanSpace ℝ k → Matrix q k ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * inner ℝ (a (olsB y x n ω))
    (mulVecE (A (olsB y x n ω) * avarHat x Shat n ω * (A (olsB y x n ω)).transpose)⁻¹
      (a (olsB y x n ω)))

/-- Hayashi, (2.4.7), p. 122 (Lemma 2.5 with Proposition 2.1(b)):
`√n[a(b) − a(β)] →d N(0, A(β)Avar(b)A(β)')`. -/
theorem eq_2_4_7 {q : Type*} [Fintype q] [DecidableEq q] [IsProbabilityMeasure P]
    (h : OLSAssumptions P y x β) (h5 : Assumption25 P y x β)
    {a : EuclideanSpace ℝ k → EuclideanSpace ℝ q} (ham : Measurable a)
    {G : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ q} (ha : HasFDerivAt a G β)
    {Aβ : Matrix q k ℝ} (hAG : ∀ v, G v = mulVecE Aβ v) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (a (olsB y x n ω) - a β)) atTop id
      (fun _ => P) (multivariateGaussian 0 (Aβ * avar P y x β * Aβ.transpose)) :=
  theorem_6_8_gaussian (test_avar_posDef h h5).posSemidef (prop_2_1_b h h5) ha hAG
    fun n => (ham.comp (setup_measurable_olsB h.meas_y h.meas_x n)).aemeasurable

/-- Hayashi, **Proposition 2.3 (c)** (p. 122): under Assumptions 2.1–2.5, a consistent `Ŝ`, and
`H₀ : a(β) = 0` with `#a` restrictions, where `a` is differentiable at `β` with derivative
`A(β)` of full row rank and `A(·)` is continuous at `β` (entry by entry), the nonlinear Wald
statistic (2.4.11)
satisfies `W →d χ²(#a)`. -/
theorem prop_2_3_c {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] [IsProbabilityMeasure P]
    (h : OLSAssumptions P y x β) (h5 : Assumption25 P y x β) {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat (smat P y x β)) (hSm : ∀ n, Measurable (Shat n))
    {a : EuclideanSpace ℝ k → EuclideanSpace ℝ q} (ham : Measurable a)
    {G : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ q} (ha : HasFDerivAt a G β)
    {A : EuclideanSpace ℝ k → Matrix q k ℝ} (hAm : Measurable A)
    (hAc : ∀ i j, ContinuousAt (fun z => A z i j) β)
    (hAG : ∀ v, G v = mulVecE (A β) v) (hrank : (A β).rank = Fintype.card q) (h0 : a β = 0) :
    TendstoInDistribution (waldNL y x Shat a A) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  have hV := test_avar_posDef h h5
  have hc := eq_2_4_7 h h5 ham ha hAG
  have hQ : (A β * avar P y x β * (A β).transpose).PosDef := by
    have := (theorem_A_4_1 (avar P y x β) (A β).transpose).2 hV
      (by rw [Matrix.rank_transpose, hrank])
    rwa [Matrix.transpose_transpose] at this
  have hb1 := prop_2_1_a h
  have hAb : PlimMat P (fun n ω => A (olsB y x n ω)) (A β) := by
    intro i j
    exact theorem_6_6 hb1 (hAc i j)
  have hAbt : PlimMat P (fun n ω => (A (olsB y x n ω)).transpose) (A β).transpose := by
    intro i j
    exact hAb j i
  have hQn := cmt_plimMat_mul (cmt_plimMat_mul hAb (prop_2_1_c h hS)) hAbt
  have hbm := setup_measurable_olsB h.meas_y h.meas_x
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • (a (olsB y x n ω) - a β))
      (mulVecE (A (olsB y x n ω) * avarHat x Shat n ω * (A (olsB y x n ω)).transpose)⁻¹
        (√(n : ℝ) • (a (olsB y x n ω) - a β)))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • (a (olsB y x n ω) - a β) :=
      ((ham.comp (hbm n)).sub measurable_const).const_smul (√(n : ℝ))
    have hAn : Measurable fun ω => A (olsB y x n ω) := hAm.comp (hbm n)
    have hAt : Measurable fun ω => (A (olsB y x n ω)).transpose :=
      Measurable.of_eval_matrix _ fun i j => hAn.eval_matrix
    have hQm : Measurable fun ω =>
        (A (olsB y x n ω) * avarHat x Shat n ω * (A (olsB y x n ω)).transpose)⁻¹ :=
      setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAn
        (test_measurable_avarHat h.meas_x hSm n)) hAt)
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hQm.prodMk hv)))).aemeasurable
  have hW := test_wald_core hQ hc hQn hm
  refine hW.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [h0, sub_zero, ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right,
    waldNL]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-! ### Review Questions 2.4.1–2.4.3 -/

/-- Hayashi, **Review Question 2.4.1** (p. 123): `SE*(bⱼ) = √(Avar(b)^ⱼⱼ/n) →p 0`. -/
theorem test_review_2_4_1 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smat P y x β)) (j : k) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(avarHat x Shat n ω j j / n)) atTop (fun _ => 0) := by
  have h1 := cmt_plim_mul (prop_2_1_c h hS j j)
    (modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  have h2 := theorem_6_6 h1 Real.continuous_sqrt.continuousAt
  simp only [mul_zero, Real.sqrt_zero] at h2
  exact h2.congr_left fun n => Eventually.of_forall fun ω => by
    simp [div_eq_mul_inv, Function.comp_apply]

/-- Hayashi, **Review Question 2.4.2** (p. 123): with `K = 1` and `λ = −log β`, the delta-method
standard error of `λ̂ = −log b` (derivative `−1/b`) is `(1/b)·√(Avar(b)^/n)` when `b > 0`. -/
theorem test_review_2_4_2 {b v : ℝ} (hb : 0 < b) (n : ℝ) :
    √((-1 / b) * v * (-1 / b) / n) = (1 / b) * √(v / n) := by
  have h : (-1 / b) * v * (-1 / b) / n = (1 / b) ^ 2 * (v / n) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

omit [DecidableEq k] in
/-- Hayashi, **Review Question 2.4.3** (p. 123): the Wald statistic is invariant to the
representation of a linear hypothesis: with `R̃ = FR`, `r̃ = Fr` for a nonsingular `F`, `W` is
numerically unchanged (so are its finite-sample and asymptotic distributions). -/
theorem test_review_2_4_3 {q : Type*} [Fintype q] [DecidableEq q] (V : Matrix k k ℝ)
    (R : Matrix q k ℝ) (F : Matrix q q ℝ) (hF : F.det ≠ 0) (hQ : (R * V * R.transpose).det ≠ 0)
    (b : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ q) (c : ℝ) :
    c * inner ℝ (mulVecE (F * R) b - mulVecE F r)
        (mulVecE ((F * R) * V * (F * R).transpose)⁻¹ (mulVecE (F * R) b - mulVecE F r)) =
      c * inner ℝ (mulVecE R b - r) (mulVecE (R * V * R.transpose)⁻¹ (mulVecE R b - r)) := by
  congr 1
  have hFu : IsUnit F.det := isUnit_iff_ne_zero.2 hF
  have hQu : IsUnit (R * V * R.transpose).det := isUnit_iff_ne_zero.2 hQ
  have hinv : ((F * R) * V * (F * R).transpose)⁻¹ =
      F.transpose⁻¹ * (R * V * R.transpose)⁻¹ * F⁻¹ := by
    rw [Matrix.transpose_mul, show F * R * V * (R.transpose * F.transpose) =
      F * (R * V * R.transpose) * F.transpose by simp only [Matrix.mul_assoc],
      Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    exact (Matrix.mul_assoc _ _ _).symm
  have hd : mulVecE (F * R) b - mulVecE F r = mulVecE F (mulVecE R b - r) := by
    ext a
    simp [mulVecE, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [hd, hinv]
  have hFt : IsUnit F.transpose.det := by rwa [Matrix.det_transpose]
  have key : ∀ u : q → ℝ,
      (F.transpose⁻¹ * (R * V * R.transpose)⁻¹ * F⁻¹) *ᵥ (F *ᵥ u) ⬝ᵥ (F *ᵥ u) =
        (R * V * R.transpose)⁻¹ *ᵥ u ⬝ᵥ u := by
    intro u
    have hu : F⁻¹ *ᵥ (F *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hFu, Matrix.one_mulVec]
    have hw : ∀ w : q → ℝ, (F.transpose⁻¹ *ᵥ w) ᵥ* F = w := fun w => by
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hFt,
        Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu, Matrix.dotProduct_mulVec, hw]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, mulVecE, star_trivial, WithLp.ofLp_toLp]
  exact key _

end Hayashi.LargeSampleTheory
