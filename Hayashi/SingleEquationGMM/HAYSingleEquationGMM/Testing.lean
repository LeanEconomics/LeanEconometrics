/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.EstimatingS
import HAYLargeSampleTheory.Testing

/-!
# Hypothesis testing: robust `t`, Wald and nonlinear Wald statistics for GMM

Hayashi, *Econometrics* (2000), §3.5, pp. 211–214.

The `t`, Wald and nonlinear Wald statistics are defined for an arbitrary estimator `θ̂` with an
arbitrary estimate `V̂` of its asymptotic variance (`tStat`, `waldLin`, `waldNLin`), and their
limits are proved once for any `θ̂` with `√n(θ̂ − θ) →d N(0, V)`, `V` positive definite and
`V̂ →p V` (`gtest_t`, `gtest_wald`, `gtest_wald_nl`, with test consistency `gtest_t_consistent`).
They are then applied to GMM (and, in later modules, to efficient GMM and 2SLS).

Proved:
* `Avar(δ̂(Ŵ))` (3.5.1) is positive definite when `S` is, `W` is symmetric and `Σ_xz'WΣ_xz`
  nonsingular (`gtest_sandwich_posDef`);
* **Proposition 3.3**: (a) the robust `t`-ratio (3.5.7) is asymptotically `N(0, 1)`
  (`prop_3_3_a`); (b) the Wald statistic (3.5.8) is asymptotically `χ²(#r)` (`prop_3_3_b`);
  (c) the nonlinear Wald statistic (3.5.9) is asymptotically `χ²(#a)` (`prop_3_3_c`);
* p. 214: the `t`-test is consistent for any choice of `Ŵ` (`gtest_gmm_t_consistent`), and
  under a Pitman drift (3.5.18) the `t`-ratio (3.5.19) converges to `N(μ, 1)` with
  `μ = γ/√Avar(δ̂ₗ(Ŵ))` (3.5.20) (`eq_3_5_20`), so that `|μ|` (the asymptotic power) is
  largest for the smallest asymptotic variance (`gtest_mu_antitone`).

As in Chapter 2, the nonlinear restriction is stated with a matrix function `A(·)` continuous at
`δ` that equals the derivative of `a` at `δ`, which is what the proof uses (the book assumes
continuous first derivatives).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open scoped ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-! ### The statistics for a general estimator -/

/-- Hayashi, (3.5.7), p. 211: the robust `t`-ratio `tₗ = √n(θ̂ₗ − θ̄ₗ)/√(V̂ₗₗ)` for an estimator
`θ̂` with estimated asymptotic variance `V̂`. -/
noncomputable def tStat (θhat : ℕ → Ω → EuclideanSpace ℝ l) (Vhat : ℕ → Ω → Matrix l l ℝ)
    (j : l) (θbar : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  √(n : ℝ) * (θhat n ω j - θbar) / √(Vhat n ω j j)

/-- Hayashi, (3.5.8), p. 211: `W = n(Rθ̂ − r)'{RV̂R'}⁻¹(Rθ̂ − r)`. -/
noncomputable def waldLin {q : Type*} [Fintype q] [DecidableEq q] (R : Matrix q l ℝ)
    (r : EuclideanSpace ℝ q) (θhat : ℕ → Ω → EuclideanSpace ℝ l) (Vhat : ℕ → Ω → Matrix l l ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * inner ℝ (mulVecE R (θhat n ω) - r)
    (mulVecE (R * Vhat n ω * R.transpose)⁻¹ (mulVecE R (θhat n ω) - r))

/-- Hayashi, (3.5.9), p. 211: `W = n·a(θ̂)'{A(θ̂)V̂A(θ̂)'}⁻¹a(θ̂)`. -/
noncomputable def waldNLin {q : Type*} [Fintype q] [DecidableEq q]
    (a : EuclideanSpace ℝ l → EuclideanSpace ℝ q) (A : EuclideanSpace ℝ l → Matrix q l ℝ)
    (θhat : ℕ → Ω → EuclideanSpace ℝ l) (Vhat : ℕ → Ω → Matrix l l ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * inner ℝ (a (θhat n ω))
    (mulVecE (A (θhat n ω) * Vhat n ω * (A (θhat n ω)).transpose)⁻¹ (a (θhat n ω)))

/-- `√n(θ̂ⱼ − θⱼ) →d N(0, Vⱼⱼ)` from `√n(θ̂ − θ) →d N(0, V)`. -/
theorem gtest_coord_clt {P : Measure Ω} [IsProbabilityMeasure P]
    {θhat : ℕ → Ω → EuclideanSpace ℝ l} {θ : EuclideanSpace ℝ l} {V : Matrix l l ℝ}
    (hV : V.PosSemidef)
    (hb : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (θhat n ω - θ)) atTop id
      (fun _ => P) (multivariateGaussian 0 V)) (j : l) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (θhat n ω j - θ j)) atTop id
      (fun _ => P) (gaussianReal 0 (V j j).toNNReal) := by
  have h1 := hb.continuous_comp (g := fun z => inner ℝ z (EuclideanSpace.single j (1 : ℝ)))
    (continuous_id.inner continuous_const)
  have hl := test_inner_gaussian hV (EuclideanSpace.single j (1 : ℝ))
  rw [test_single_quad] at hl
  refine (slutsky_tendstoInDistribution_id_of_hasLaw h1 hl).congr
    (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp [EuclideanSpace.inner_single_right]

/-- Proposition 3.3(a) for a general estimator: if `√n(θ̂ − θ) →d N(0, V)` with `V` positive
definite and `V̂ →p V`, then under `H₀ : θⱼ = θ̄ⱼ` the `t`-ratio is asymptotically `N(0, 1)`. -/
theorem gtest_t {P : Measure Ω} [IsProbabilityMeasure P] {θhat : ℕ → Ω → EuclideanSpace ℝ l}
    {θ : EuclideanSpace ℝ l} {V : Matrix l l ℝ} (hV : V.PosDef)
    (hb : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (θhat n ω - θ)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    {Vhat : ℕ → Ω → Matrix l l ℝ} (hVh : PlimMat P Vhat V) (hVm : ∀ n, Measurable (Vhat n))
    (j : l) :
    TendstoInDistribution (tStat θhat Vhat j (θ j)) atTop id (fun _ => P) (gaussianReal 0 1) :=
  test_div_sqrt hV.diag_pos (gtest_coord_clt hV.posSemidef hb j) (hVh j j)
    fun n => (hVm n).eval_matrix

/-- Proposition 3.3(b) for a general estimator: under `H₀ : Rθ = r` with `R` of full row rank,
`W = n(Rθ̂ − r)'{RV̂R'}⁻¹(Rθ̂ − r) →d χ²(#r)`. -/
theorem gtest_wald {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {θhat : ℕ → Ω → EuclideanSpace ℝ l} (hθm : ∀ n, Measurable (θhat n))
    {θ : EuclideanSpace ℝ l} {V : Matrix l l ℝ} (hV : V.PosDef)
    (hb : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (θhat n ω - θ)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    {Vhat : ℕ → Ω → Matrix l l ℝ} (hVh : PlimMat P Vhat V) (hVm : ∀ n, Measurable (Vhat n))
    (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q)
    (h0 : mulVecE R θ = r) :
    TendstoInDistribution (waldLin R r θhat Vhat) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  have hc := hb.continuous_comp (slutsky_continuous_mulVecE R)
  have hc' := slutsky_tendstoInDistribution_id_of_hasLaw hc
    ⟨(slutsky_continuous_mulVecE R).aemeasurable,
      slutsky_map_multivariateGaussian_mulVecE R hV.posSemidef⟩
  have hQ : (R * V * R.transpose).PosDef := by
    have := (theorem_A_4_1 V R.transpose).2 hV (by rw [Matrix.rank_transpose, hR])
    rwa [Matrix.transpose_transpose] at this
  have hQn : PlimMat P (fun n ω => R * Vhat n ω * R.transpose) (R * V * R.transpose) :=
    cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_const R) hVh) (gasy_plimMat_const _)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (mulVecE R (√(n : ℝ) • (θhat n ω - θ)))
      (mulVecE (R * Vhat n ω * R.transpose)⁻¹
        (mulVecE R (√(n : ℝ) • (θhat n ω - θ))))) P := fun (n : ℕ) => by
    have hv : Measurable fun ω => mulVecE R (√(n : ℝ) • (θhat n ω - θ)) :=
      (slutsky_continuous_mulVecE R).measurable.comp
        (((hθm n).sub measurable_const).const_smul (√(n : ℝ)))
    have hA : Measurable fun ω => (R * Vhat n ω * R.transpose)⁻¹ :=
      setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul
        measurable_const (hVm n)) measurable_const)
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hA.prodMk hv)))).aemeasurable
  have hW := test_wald_core hQ hc' hQn hm
  refine hW.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  have he : mulVecE R (√(n : ℝ) • (θhat n ω - θ)) =
      √(n : ℝ) • (mulVecE R (θhat n ω) - r) := by
    rw [ols_mulVecE_smul, ← h0]
    congr 1
    ext a
    simp [mulVecE, Matrix.mulVec_sub]
  simp only [Function.comp_apply, he, ols_mulVecE_smul, real_inner_smul_left,
    real_inner_smul_right, waldLin]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Proposition 3.3(c) for a general estimator: under `H₀ : a(θ) = 0`, with `a` differentiable
at `θ` with derivative `A(θ)` of full row rank and `A(·)` continuous at `θ`,
`W = n·a(θ̂)'{A(θ̂)V̂A(θ̂)'}⁻¹a(θ̂) →d χ²(#a)`. -/
theorem gtest_wald_nl {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {θhat : ℕ → Ω → EuclideanSpace ℝ l} (hθm : ∀ n, Measurable (θhat n))
    {θ : EuclideanSpace ℝ l} (hθ : TendstoInMeasure P θhat atTop (fun _ => θ))
    {V : Matrix l l ℝ} (hV : V.PosDef)
    (hb : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (θhat n ω - θ)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    {Vhat : ℕ → Ω → Matrix l l ℝ} (hVh : PlimMat P Vhat V) (hVm : ∀ n, Measurable (Vhat n))
    {a : EuclideanSpace ℝ l → EuclideanSpace ℝ q} (ham : Measurable a)
    {G : EuclideanSpace ℝ l →L[ℝ] EuclideanSpace ℝ q} (ha : HasFDerivAt a G θ)
    {A : EuclideanSpace ℝ l → Matrix q l ℝ} (hAm : Measurable A)
    (hAc : ∀ i j, ContinuousAt (fun z => A z i j) θ)
    (hAG : ∀ v, G v = mulVecE (A θ) v) (hrank : (A θ).rank = Fintype.card q) (h0 : a θ = 0) :
    TendstoInDistribution (waldNLin a A θhat Vhat) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  have hc : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (a (θhat n ω) - a θ)) atTop id
      (fun _ => P) (multivariateGaussian 0 (A θ * V * (A θ).transpose)) :=
    theorem_6_8_gaussian hV.posSemidef hb ha hAG
      fun n => (ham.comp (hθm n)).aemeasurable
  have hQ : (A θ * V * (A θ).transpose).PosDef := by
    have := (theorem_A_4_1 V (A θ).transpose).2 hV (by rw [Matrix.rank_transpose, hrank])
    rwa [Matrix.transpose_transpose] at this
  have hAb : PlimMat P (fun n ω => A (θhat n ω)) (A θ) := fun i j => theorem_6_6 hθ (hAc i j)
  have hQn := cmt_plimMat_mul (cmt_plimMat_mul hAb hVh) (gasy_plimMat_transpose hAb)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • (a (θhat n ω) - a θ))
      (mulVecE (A (θhat n ω) * Vhat n ω * (A (θhat n ω)).transpose)⁻¹
        (√(n : ℝ) • (a (θhat n ω) - a θ)))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • (a (θhat n ω) - a θ) :=
      ((ham.comp (hθm n)).sub measurable_const).const_smul (√(n : ℝ))
    have hAn : Measurable fun ω => A (θhat n ω) := hAm.comp (hθm n)
    have hAt : Measurable fun ω => (A (θhat n ω)).transpose :=
      Measurable.of_eval_matrix _ fun i j => hAn.eval_matrix
    have hQm : Measurable fun ω =>
        (A (θhat n ω) * Vhat n ω * (A (θhat n ω)).transpose)⁻¹ :=
      setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAn
        (hVm n)) hAt)
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hQm.prodMk hv)))).aemeasurable
  have hW := test_wald_core hQ hc hQn hm
  refine hW.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [h0, sub_zero, ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right,
    waldNLin]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

omit [DecidableEq l] in
/-- Test consistency for a general estimator (Hayashi, p. 214): if `θ̂ →p θ`, `V̂ →p V` with
`Vⱼⱼ > 0` and the true `θⱼ` differs from the hypothesised `θ̄ⱼ`, then `P(|tⱼ| ≤ c) → 0` for every
critical value `c`. -/
theorem gtest_t_consistent {P : Measure Ω} [IsProbabilityMeasure P]
    {θhat : ℕ → Ω → EuclideanSpace ℝ l} {θ : EuclideanSpace ℝ l}
    (hθ : TendstoInMeasure P θhat atTop (fun _ => θ)) {V : Matrix l l ℝ}
    {Vhat : ℕ → Ω → Matrix l l ℝ} (hVh : PlimMat P Vhat V) (j : l) (hv : 0 < V j j)
    {θbar : ℝ} (hne : θ j ≠ θbar) (c : ℝ) :
    Tendsto (fun n => P {ω | |tStat θhat Vhat j θbar n ω| ≤ c}) atTop (𝓝 0) := by
  set v := V j j
  set d := (θ j - θbar) / √v
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.2 hne) (Real.sqrt_ne_zero'.2 hv)
  have hb := (modes_tendstoInMeasure_euclidean_iff.1 hθ) j
  have hY : TendstoInMeasure P (fun n ω => (θhat n ω j - θbar) / √(Vhat n ω j j))
      atTop (fun _ => d) :=
    theorem_6_6_pair hb (hVh j j) (g := fun p : ℝ × ℝ => (p.1 - θbar) / √p.2)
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
  change |tStat θhat Vhat j θbar n ω| ≤ c at hω
  change |d| / 2 ≤ dist ((θhat n ω j - θbar) / √(Vhat n ω j j)) d
  by_contra hlt
  rw [not_le, Real.dist_eq] at hlt
  have hY' : |d| / 2 < |(θhat n ω j - θbar) / √(Vhat n ω j j)| := by
    have := abs_sub_abs_le_abs_sub d ((θhat n ω j - θbar) / √(Vhat n ω j j))
    rw [abs_sub_comm] at this
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have ht : |tStat θhat Vhat j θbar n ω| =
      √(n : ℝ) * |(θhat n ω j - θbar) / √(Vhat n ω j j)| := by
    rw [tStat, mul_div_assoc, abs_mul, abs_of_pos hs]
  have := hN n (le_of_max_le_left hn)
  nlinarith

/-! ### Proposition 3.3 -/

omit [DecidableEq k] in
/-- Hayashi, p. 211: `Avar(δ̂(Ŵ)) = MSM'` (3.5.1) is positive definite when `S` is positive
definite, `W` symmetric and `Σ_xz'WΣ_xz` nonsingular (`M = (Σ'WΣ)⁻¹Σ'W` has full row rank since
`MΣ_xz = I`). -/
theorem gtest_sandwich_posDef (A : Matrix k l ℝ) {W : Matrix k k ℝ} (hW : W.transpose = W)
    (hQ : (A.transpose * W * A).det ≠ 0) {S : Matrix k k ℝ} (hS : S.PosDef) :
    (sandwich A W S).PosDef := by
  set M := (A.transpose * W * A)⁻¹ * A.transpose * W
  have hMA : M * A = 1 := galg_M_mul A W hQ
  have hrk : M.rank = Fintype.card l := by
    apply le_antisymm (Matrix.rank_le_card_height M)
    have h1 : (M * A).rank ≤ M.rank := Matrix.rank_mul_le_left M A
    rw [hMA, Matrix.rank_one] at h1
    exact h1
  have h := (theorem_A_4_1 S M.transpose).2 hS (by rw [Matrix.rank_transpose, hrk])
  rw [Matrix.transpose_transpose, gasy_MSM A hW S] at h
  exact h

/-- Hayashi, **Proposition 3.3 (a)** (p. 211): under Assumptions 3.1–3.5, `Ŵ →p W` (symmetric,
with `Σ_xz'WΣ_xz` nonsingular), a consistent (measurable) `Ŝ`, and `H₀ : δₗ = δ̄ₗ`, the robust
`t`-ratio `tₗ = √n(δ̂ₗ(Ŵ) − δ̄ₗ)/√(Avar(δ̂(Ŵ))^ₗₗ)` (3.5.7) is asymptotically `N(0, 1)`. -/
theorem prop_3_3_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (j : l) :
    TendstoInDistribution
      (tStat (gmmEst y z x What) (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω)) j
        (δ j)) atTop id (fun _ => P) (gaussianReal 0 1) := by
  refine gtest_t (gtest_sandwich_posDef _ hWt hQ (gset_smat_posDef h5))
    (prop_3_1_b h h5 hWm hW hWt hQ) (prop_3_1_c h hW hQ hS) (fun n => ?_) j
  have hA := gset_measurable_sxz h.meas_x h.meas_z n
  have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  have hQi : Measurable fun ω => ((sxz x z n ω).transpose * What n ω * sxz x z n ω)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAt (hWm n)) hA)
  exact setup_measurable_matMul (setup_measurable_matMul hQi (setup_measurable_matMul
    (setup_measurable_matMul (setup_measurable_matMul (setup_measurable_matMul hAt (hWm n))
      (hSm n)) (hWm n)) hA)) hQi

omit [DecidableEq k] in
/-- The estimated sandwich (3.5.2) is measurable. -/
theorem gtest_measurable_sandwich {x : ℕ → Ω → EuclideanSpace ℝ k}
    {z : ℕ → Ω → EuclideanSpace ℝ l} (hx : ∀ t, Measurable (x t)) (hz : ∀ t, Measurable (z t))
    {What Shat : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n))
    (hSm : ∀ n, Measurable (Shat n)) (n : ℕ) :
    Measurable fun ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω) := by
  have hA := gset_measurable_sxz hx hz n
  have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  have hQi : Measurable fun ω => ((sxz x z n ω).transpose * What n ω * sxz x z n ω)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAt (hWm n)) hA)
  exact setup_measurable_matMul (setup_measurable_matMul hQi (setup_measurable_matMul
    (setup_measurable_matMul (setup_measurable_matMul (setup_measurable_matMul hAt (hWm n))
      (hSm n)) (hWm n)) hA)) hQi

/-- Hayashi, **Proposition 3.3 (b)** (p. 211): under Assumptions 3.1–3.5, `Ŵ →p W` (symmetric,
with `Σ_xz'WΣ_xz` nonsingular), a consistent `Ŝ`, and `H₀ : Rδ = r` with `R` (`#r × L`) of full
row rank, the Wald statistic (3.5.8) satisfies `W →d χ²(#r)`. -/
theorem prop_3_3_b {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n)) (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q)
    (r : EuclideanSpace ℝ q) (h0 : mulVecE R δ = r) :
    TendstoInDistribution (waldLin R r (gmmEst y z x What)
      (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω))) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) :=
  gtest_wald (gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x hWm)
    (gtest_sandwich_posDef _ hWt hQ (gset_smat_posDef h5)) (prop_3_1_b h h5 hWm hW hWt hQ)
    (prop_3_1_c h hW hQ hS) (gtest_measurable_sandwich h.meas_x h.meas_z hWm hSm) R hR r h0

/-- Hayashi, **Proposition 3.3 (c)** (p. 211): under Assumptions 3.1–3.5, `Ŵ →p W` (symmetric,
with `Σ_xz'WΣ_xz` nonsingular), a consistent `Ŝ`, and `H₀ : a(δ) = 0` where `a` has derivative
`A(δ)` of full row rank at `δ` and `A(·)` is continuous at `δ`, the nonlinear Wald statistic
(3.5.9) satisfies `W →d χ²(#a)`. -/
theorem prop_3_3_c {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ))
    (hSm : ∀ n, Measurable (Shat n))
    {a : EuclideanSpace ℝ l → EuclideanSpace ℝ q} (ham : Measurable a)
    {G : EuclideanSpace ℝ l →L[ℝ] EuclideanSpace ℝ q} (ha : HasFDerivAt a G δ)
    {A : EuclideanSpace ℝ l → Matrix q l ℝ} (hAm : Measurable A)
    (hAc : ∀ i j, ContinuousAt (fun z => A z i j) δ)
    (hAG : ∀ v, G v = mulVecE (A δ) v) (hrank : (A δ).rank = Fintype.card q) (h0 : a δ = 0) :
    TendstoInDistribution (waldNLin a A (gmmEst y z x What)
      (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω))) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) :=
  gtest_wald_nl (gset_measurable_gmmEst h.meas_y h.meas_z h.meas_x hWm) (prop_3_1_a h hW hQ)
    (gtest_sandwich_posDef _ hWt hQ (gset_smat_posDef h5)) (prop_3_1_b h h5 hWm hW hWt hQ)
    (prop_3_1_c h hW hQ hS) (gtest_measurable_sandwich h.meas_x h.meas_z hWm hSm) ham ha hAm
    hAc hAG hrank h0

/-! ### Asymptotic power -/

/-- Hayashi, p. 214: the GMM `t`-test is consistent for any choice of `Ŵ`. Under a fixed
alternative `δₗ ≠ δ̄ₗ`, `P(|tₗ| ≤ c) → 0` for every critical value `c`. -/
theorem gtest_gmm_t_consistent {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    {What : ℕ → Ω → Matrix k k ℝ} {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hWt : W.transpose = W)
    (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ)) (j : l) {δbar : ℝ}
    (hne : δ j ≠ δbar) (c : ℝ) :
    Tendsto (fun n => P {ω | |tStat (gmmEst y z x What)
      (fun n ω => sandwich (sxz x z n ω) (What n ω) (Shat n ω)) j δbar n ω| ≤ c}) atTop
      (𝓝 0) :=
  gtest_t_consistent (prop_3_1_a h hW hQ) (prop_3_1_c h hW hQ hS) j
    ((gtest_sandwich_posDef _ hWt hQ (gset_smat_posDef h5)).diag_pos) hne c

/-- Hayashi, (3.5.19)–(3.5.20), p. 214 (local alternatives): along the Pitman drift (3.5.18)
`δₗ⁽ⁿ⁾ = δ̄ₗ + γ/√n`, `tₗ = √n(δ̂ₗ − δₗ⁽ⁿ⁾)/√(Avar̂ₗₗ) + γ/√(Avar̂ₗₗ)`; if the first term is
asymptotically `N(0, 1)` (Proposition 3.3(a) for the `n`-th DGP) and `Avar̂ₗₗ →p Avarₗₗ > 0`,
then `tₗ →d N(μ, 1)` with `μ = γ/√Avar(δ̂ₗ(Ŵ))` (Chapter 2's (2.4.4)). -/
theorem eq_3_5_20 {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {T D : ℕ → Ω' → ℝ} {v γ : ℝ} (hv : 0 < v)
    (hT : TendstoInDistribution T atTop id (fun _ => Q) (gaussianReal 0 1))
    (hD : TendstoInMeasure Q D atTop (fun _ => v)) (hDm : ∀ n, Measurable (D n)) :
    TendstoInDistribution (fun n ω => T n ω + γ / √(D n ω)) atTop id (fun _ => Q)
      (gaussianReal (γ / √v) 1) :=
  eq_2_4_4 hv hT hD hDm

/-- Hayashi, p. 214: `|μ| = |γ|/√Avar(δ̂ₗ(Ŵ))` decreases with the asymptotic variance, so the
asymptotic power against local alternatives is largest for the smallest `Avar(δ̂ₗ(Ŵ))`, which
the efficient GMM estimator attains (Proposition 3.5). -/
theorem gtest_mu_antitone {v₁ v₂ γ : ℝ} (h₁ : 0 < v₁) (h12 : v₁ ≤ v₂) :
    |γ / √v₂| ≤ |γ / √v₁| := by
  rw [abs_div, abs_div, abs_of_pos (Real.sqrt_pos.2 h₁),
    abs_of_pos (Real.sqrt_pos.2 (lt_of_lt_of_le h₁ h12))]
  exact div_le_div_of_nonneg_left (abs_nonneg γ) (Real.sqrt_pos.2 h₁) (Real.sqrt_le_sqrt h12)

end Hayashi.SingleEquationGMM
