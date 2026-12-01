/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.ConditionalML

/-!
# Asymptotic normality of GMM (Hayashi §7.3, pp. 478–486; Hansen Proposition 13.1, p. 432)

* `eq_7_3_28`: the first-order condition `Gₙ(θ̂)'Ŵgₙ(θ̂) = 0` at an interior maximiser of
  `Qₙ = −½ gₙ'Ŵgₙ` (Ŵ symmetric; Miao's `eq_12_2`).
* `prop_7_10_unif`: **Proposition 7.10** (a) with condition (4) in uniform form: the Taylor
  expansion `√n(θ̂ − θ₀) = −(G'WG)⁻¹G'W √n gₙ(θ₀) + o_p`, `√n(θ̂ − θ₀) →d −MZ`,
  `M = (G'WG)⁻¹G'W` (Miao's `gm_M`), and the law
  `N(0, (G'WG)⁻¹G'WSWG(G'WG)⁻¹)`. The mean value expansion (7.3.30) of `gₙ` is row-wise
  (`eq_7_3_5`), so `Ḡ` has rows at different points; the "technicalities" are handled by
  `an_taylor`. This generalises Miao's `theorem_12_1_2` (no compactness or stationarity is used
  beyond consistency and the stated conditions).
* `prop_7_10`: Proposition 7.10 (a) as printed: ergodic stationary data with the local dominance
  condition (4) on the Jacobian.
* `eq_7_3_34`: Proposition 7.10 (b), the consistent estimator of the asymptotic variance.
* `eq_7_3_36`: efficient GMM (`W = S⁻¹` attains the bound `(G'S⁻¹G)⁻¹`; Miao's `gm_efficiency`).
* Table 7.1: `review_7_3_5` (the GMM Taylor expansion (7.3.43) with `Ψ = −G'WG`, (7.3.48), and
  `√n ∂Qₙ(θ₀)/∂θ = −Gₙ(θ₀)'Ŵ √n gₙ(θ₀)`, (7.3.45)), `eq_7_3_49` (`Σ = −Ψ` for efficient GMM),
  `review_7_3_6` (the factor `½`) and `review_7_3_4` (score moments attain the inverse
  information).
* `prop_13_1`: Hansen's Proposition 13.1 (distribution half) with the conditions supplied.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Miao.StructuralEstimation Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

omit [MeasurableSpace Ω] in
/-- Hayashi, (7.3.28), p. 479: if `θ̂` maximises the GMM objective `−½ gₙ(θ)'Ŵgₙ(θ)` over `Θ`,
`θ̂` is interior, `Ŵ` is symmetric and `g(w; ·)` is differentiable at `θ̂` (row derivatives `Dg`),
then `Gₙ(θ̂)'Ŵgₙ(θ̂) = 0`, `Gₙ = ∂gₙ/∂θ'`. -/
theorem eq_7_3_28 {p K : ℕ} {X : ℕ → Ω → E} {g : E → (Fin p → ℝ) → Fin K → ℝ}
    {Dg : E → (Fin p → ℝ) → Fin K → (Fin p → ℝ) →L[ℝ] ℝ}
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {n : ℕ} {ω : Ω} {Θ : Set (Fin p → ℝ)}
    {θh : Fin p → ℝ} (hW : (Wh n ω).IsSymm)
    (hd : ∀ x i, HasFDerivAt (fun θ => g x θ i) (Dg x θh i) θh)
    (hint : Θ ∈ 𝓝 θh) (hmax : IsMaxOn (gmmObjective X g Wh n ω) Θ θh) :
    (gm_sampleJac X Dg n ω θh).transpose.mulVec
      ((Wh n ω).mulVec (gm_sampleMoment X g n ω θh)) = 0 := by
  have hmin := ((gmmObjective_isMaxOn_iff X g Wh n ω Θ θh).1 hmax).isLocalMin hint
  exact eq_12_2 hW (fun i => gm_hasFDerivAt_sampleMoment hd n ω i) hmin

/-- **Proposition 7.10 (a)** (asymptotic normality of GMM; Hayashi, p. 480), with condition (4)
in uniform form. Let `θ̂` be a measurable GMM estimator (maximising `−½ gₙ'Ŵgₙ` over `Θ`),
consistent for `θ₀`, with `Ŵ` symmetric and `Ŵ →p W` positive definite. Suppose (1)
`B(θ₀, r) ⊆ Θ`; (2) `g(w; ·)` is differentiable on the ball (row derivatives `Dg`);
(3) `√n gₙ(θ₀) →d Z ~ N(0, S)`; (4) the sample Jacobian `Gₙ(θ)` converges uniformly in
probability on the ball to `G(θ)`, continuous at `θ₀`; (5) `G = G(θ₀)` has full column rank.
Then `√n(θ̂ − θ₀) + M√n gₙ(θ₀) →p 0`, `√n(θ̂ − θ₀) →d −MZ`, and `−MZ ~ N(0, MSM')`,
`M = (G'WG)⁻¹G'W`; `MSM' = (G'WG)⁻¹G'WSWG(G'WG)⁻¹` is `gm_asymVar_eq`. -/
theorem prop_7_10_unif {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {p K : ℕ} {Θ : Set (Fin p → ℝ)}
    {g : E → (Fin p → ℝ) → Fin K → ℝ} {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ}
    {W : Matrix (Fin K) (Fin K) ℝ} (hWs : ∀ n ω, (Wh n ω).IsSymm) (hWp : W.PosDef)
    (hWh : PlimMat P Wh W) {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (gmmObjective X g Wh) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    {r : ℝ} (hr : 0 < r) (hball : ball θ₀ r ⊆ Θ)
    {Dg : E → (Fin p → ℝ) → Fin K → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i, HasFDerivAt (fun θ' => g x θ' i) (Dg x θ i) θ)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef) {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X g n ω θ₀)) atTop Z (fun _ => P) P')
    {G : (Fin p → ℝ) → Matrix (Fin K) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X Dg n ω θ i j)
      (fun θ => G θ i j) (ball θ₀ r))
    (hGc : ∀ i j, ContinuousAt (fun θ => G θ i j) θ₀)
    (hrank : Function.Injective (G θ₀).mulVec) :
    TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) +
      mulVecE (gm_M (G θ₀) W) (WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X g n ω θ₀)))
      atTop 0 ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      (fun ω => -mulVecE (gm_M (G θ₀) W) (Z ω)) (fun _ => P) P' ∧
    HasLaw (fun ω => -mulVecE (gm_M (G θ₀) W) (Z ω))
      (multivariateGaussian 0 (gm_M (G θ₀) W * S * (gm_M (G θ₀) W).transpose)) P' := by
  classical
  set G₀ := G θ₀ with hG₀
  -- the row-wise mean values of `gₙ`
  have hsx : ∀ n ω, ∃ s : Fin K → ℝ, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      (θh n ω ∈ ball θ₀ r → gm_sampleMoment X g n ω (θh n ω) = gm_sampleMoment X g n ω θ₀ +
        (mvJac (gm_sampleDeriv X Dg n ω) θ₀ (θh n ω) s).mulVec (θh n ω - θ₀)) := by
    intro n ω
    by_cases hb : θh n ω ∈ ball θ₀ r
    · obtain ⟨s, hs, heq⟩ := eq_7_3_5 (h := gm_sampleMoment X g n ω)
        (Dh := gm_sampleDeriv X Dg n ω) (fun θ hθ i =>
          gm_hasFDerivAt_sampleMoment (fun x i' => hd x θ hθ i') n ω i) hb
      exact ⟨s, hs, fun _ => heq⟩
    · exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun h' => absurd h' hb⟩
  choose s hs01 hsexp using hsx
  set θb : Fin K → ℕ → Ω → Fin p → ℝ := fun i n ω => θ₀ + s n ω i • (θh n ω - θ₀) with hθbdef
  set Gb : ℕ → Ω → Matrix (Fin K) (Fin p) ℝ :=
    fun n ω => Matrix.of fun i j => gm_sampleJac X Dg n ω (θb i n ω) i j with hGbdef
  set Gh : ℕ → Ω → Matrix (Fin K) (Fin p) ℝ := fun n ω => gm_sampleJac X Dg n ω (θh n ω)
    with hGhdef
  have hGbm : ∀ n ω, mvJac (gm_sampleDeriv X Dg n ω) θ₀ (θh n ω) (s n ω) = Gb n ω :=
    fun n ω => rfl
  have hGb : PlimMat P Gb G₀ := footnote_11_rows (ball_mem_nhds θ₀ hr) hu hGc
    fun i => mv_consistent hcons fun n ω => mv_dist_le (hs01 n ω i)
  have hGh : PlimMat P Gh G₀ := footnote_11_mat (ball_mem_nhds θ₀ hr) hu hGc hcons
  have hGht : PlimMat P (fun n ω => (Gh n ω).transpose) G₀.transpose :=
    cmt_plimMat_comp hGh (g := Matrix.transpose)
      (Continuous.matrix_transpose continuous_id).continuousAt
  have hB : PlimMat P (fun n ω => (Gh n ω).transpose * Wh n ω) (G₀.transpose * W) :=
    cmt_plimMat_mul hGht hWh
  have hA : PlimMat P (fun n ω => (Gh n ω).transpose * Wh n ω * Gb n ω)
      (G₀.transpose * W * G₀) := cmt_plimMat_mul hB hGb
  have hA₀ : (G₀.transpose * W * G₀).det ≠ 0 := (gm_isUnit_det_GWG hWp hrank).ne_zero
  set U : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) with hUdef
  set c : ℕ → Ω → EuclideanSpace ℝ (Fin K) :=
    fun n ω => WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X g n ω θ₀) with hcdef
  have hgood : Tendsto (fun n => P {ω | mulVecE ((Gh n ω).transpose * Wh n ω * Gb n ω) (U n ω) ≠
      -mulVecE ((Gh n ω).transpose * Wh n ω) (c n ω)}) atTop (𝓝 0) := by
    have hc := (tendstoInMeasure_iff_dist.1 hcons) r hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    have hb : θh n ω ∈ ball θ₀ r := mem_ball.2 (not_le.1 hlt)
    apply hω
    have hfoc := eq_7_3_28 (Dg := Dg) (hWs n ω) (fun x i => hd x _ hb i)
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hb) hball) ((hθh n ω).2)
    have hexp := hsexp n ω hb
    rw [hexp, hGbm] at hfoc
    have hmv : ((Gh n ω).transpose * Wh n ω * Gb n ω).mulVec (θh n ω - θ₀) =
        -((Gh n ω).transpose * Wh n ω).mulVec (gm_sampleMoment X g n ω θ₀) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add] at hfoc
      simp only [← Matrix.mulVec_mulVec]
      exact eq_neg_of_add_eq_zero_right hfoc
    simp only [hUdef, hcdef, mulVecE, WithLp.ofLp_toLp, Matrix.mulVec_smul, hmv, smul_neg]
    simp
  have hUm : ∀ n, AEMeasurable (U n) P := fun n =>
    ((PiLp.continuous_toLp 2 _).measurable.comp
      (((hθm n).sub measurable_const).const_smul (Real.sqrt (n : ℝ)))).aemeasurable
  have hM : (G₀.transpose * W * G₀)⁻¹ * (G₀.transpose * W) = gm_M G₀ W := by
    rw [gm_M, Matrix.mul_assoc _ G₀.transpose W]
  have h1 := an_taylor hclt hA hA₀ hB hgood
  have h2 := an_limit hclt hA hA₀ hB hgood hUm
  rw [hM] at h1 h2
  exact ⟨h1, h2, an_law hS hZ _⟩

/-- **Proposition 7.10 (a)** (asymptotic normality of GMM; Hayashi, p. 480), as printed: ergodic
stationary `{w_t}`, a measurable GMM estimator consistent for `θ₀` (Proposition 7.7), `Ŵ`
symmetric with `Ŵ →p W > 0`; (1) `B(θ₀, r) ⊆ Θ`; (2) `g(w; ·)` differentiable on the ball with
Jacobian entries continuous on `B̄(θ₀, ρ)`, `ρ < r`; (3) `√n gₙ(θ₀) →d N(0, S)`; (4) the local
dominance condition on `∂g/∂θ'` on `B̄(θ₀, ρ)` (envelope form); (5) `G = E[∂g(w_t; θ₀)/∂θ']` of
full column rank. Then `√n(θ̂ − θ₀) →d N(0, (G'WG)⁻¹G'WSWG(G'WG)⁻¹)`. -/
theorem prop_7_10 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace E] {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X) {p K : ℕ}
    {Θ : Set (Fin p → ℝ)} {g : E → (Fin p → ℝ) → Fin K → ℝ}
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {W : Matrix (Fin K) (Fin K) ℝ}
    (hWs : ∀ n ω, (Wh n ω).IsSymm) (hWp : W.PosDef) (hWh : PlimMat P Wh W)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsExtremumEstimator (gmmObjective X g Wh) Θ θh)
    (hθm : ∀ n, Measurable (θh n)) {θ₀ : Fin p → ℝ}
    (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hball : ball θ₀ r ⊆ Θ)
    {Dg : E → (Fin p → ℝ) → Fin K → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i, HasFDerivAt (fun θ' => g x θ' i) (Dg x θ i) θ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hGc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (Dg x θ) i j) (closedBall θ₀ ρ))
    (hGm : ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, Measurable fun x => gm_jacobian (Dg x θ) i j)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef) {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X g n ω θ₀)) atTop Z (fun _ => P) P')
    {d : E → ℝ} (hdi : Integrable (fun ω => d (X 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, |gm_jacobian (Dg x θ) i j| ≤ d x)
    (hrank : Function.Injective (gm_popJac P X Dg θ₀).mulVec) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      (fun ω => -mulVecE (gm_M (gm_popJac P X Dg θ₀) W) (Z ω)) (fun _ => P) P' ∧
    HasLaw (fun ω => -mulVecE (gm_M (gm_popJac P X Dg θ₀) W) (Z ω))
      (multivariateGaussian 0 (((gm_popJac P X Dg θ₀).transpose * W * gm_popJac P X Dg θ₀)⁻¹ *
        ((gm_popJac P X Dg θ₀).transpose * W * S * W * gm_popJac P X Dg θ₀) *
        ((gm_popJac P X Dg θ₀).transpose * W * gm_popJac P X Dg θ₀)⁻¹)) P' := by
  have hsub : ball θ₀ ρ ⊆ ball θ₀ r := ball_subset_ball hρr.le
  have hG := an_hessian_unif hX hst herg hρ hGc hGm hdi hdom
  obtain ⟨-, h2, h3⟩ := prop_7_10_unif hWs hWp hWh hθh hθm hcons hρ (hsub.trans hball)
    (fun x θ hθ => hd x θ (hsub hθ)) hS hZ hclt (fun i j => (hG i j).1) (fun i j => (hG i j).2)
    hrank
  rw [gm_asymVar_eq _ hWp.isHermitian.isSymm S] at h3
  exact ⟨h2, h3⟩

/-- **Proposition 7.10 (b)**, (7.3.34), p. 480: with `Ĝ = Gₙ(θ̂)` and a consistent `Ŝ`,
`(Ĝ'ŴĜ)⁻¹Ĝ'ŴŜŴĜ(Ĝ'ŴĜ)⁻¹` is consistent for `(G'WG)⁻¹G'WSWG(G'WG)⁻¹` (condition (4) in uniform
form). -/
theorem eq_7_3_34 {P : Measure Ω} {X : ℕ → Ω → E} {p K : ℕ} {θh : ℕ → Ω → (Fin p → ℝ)}
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hr : 0 < r)
    {Dg : E → (Fin p → ℝ) → Fin K → (Fin p → ℝ) →L[ℝ] ℝ}
    {G : (Fin p → ℝ) → Matrix (Fin K) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X Dg n ω θ i j)
      (fun θ => G θ i j) (ball θ₀ r))
    (hGc : ∀ i j, ContinuousAt (fun θ => G θ i j) θ₀)
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {W : Matrix (Fin K) (Fin K) ℝ} (hWp : W.PosDef)
    (hWh : PlimMat P Wh W) (hrank : Function.Injective (G θ₀).mulVec)
    {Sh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hSh : PlimMat P Sh S) :
    PlimMat P (fun n ω =>
      ((gm_sampleJac X Dg n ω (θh n ω)).transpose * Wh n ω * gm_sampleJac X Dg n ω (θh n ω))⁻¹ *
        ((gm_sampleJac X Dg n ω (θh n ω)).transpose * Wh n ω * Sh n ω * Wh n ω *
          gm_sampleJac X Dg n ω (θh n ω)) *
        ((gm_sampleJac X Dg n ω (θh n ω)).transpose * Wh n ω * gm_sampleJac X Dg n ω (θh n ω))⁻¹)
      (((G θ₀).transpose * W * G θ₀)⁻¹ * ((G θ₀).transpose * W * S * W * G θ₀) *
        ((G θ₀).transpose * W * G θ₀)⁻¹) := by
  have hG := footnote_11_mat (ball_mem_nhds θ₀ hr) hu hGc hcons
  have hGt := cmt_plimMat_comp hG (g := Matrix.transpose)
    (Continuous.matrix_transpose continuous_id).continuousAt
  have hN := cmt_plimMat_mul (cmt_plimMat_mul hGt hWh) hG
  have hNi := cmt_plimMat_inv hN (gm_isUnit_det_GWG hWp hrank).ne_zero
  have hmid := cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul hGt hWh) hSh)
    hWh) hG
  exact cmt_plimMat_mul (cmt_plimMat_mul hNi hmid) hNi

/-- Hayashi, (7.3.36), p. 481 (efficient nonlinear GMM): for `W`, `S` positive definite and `G`
of full column rank, `(G'WG)⁻¹G'WSWG(G'WG)⁻¹ − (G'S⁻¹G)⁻¹` is positive semidefinite; the lower
bound is attained at `W = S⁻¹`. From Miao's `gm_efficiency` and `gm_efficient_var`. -/
theorem eq_7_3_36 {p K : ℕ} {G : Matrix (Fin K) (Fin p) ℝ} (hG : Function.Injective G.mulVec)
    {W S : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef) (hS : S.PosDef) :
    ((G.transpose * W * G)⁻¹ * (G.transpose * W * S * W * G) * (G.transpose * W * G)⁻¹ -
      (G.transpose * S⁻¹ * G)⁻¹).PosSemidef ∧
    (G.transpose * S⁻¹ * G)⁻¹ * (G.transpose * S⁻¹ * S * S⁻¹ * G) *
      (G.transpose * S⁻¹ * G)⁻¹ = (G.transpose * S⁻¹ * G)⁻¹ := by
  have h := gm_efficiency hG hW hS
  rw [gm_asymVar_eq G hW.isHermitian.isSymm S] at h
  refine ⟨h, ?_⟩
  have h2 := gm_efficient_var G hS (gm_isUnit_det_GWG hS.inv hG)
  rwa [gm_asymVar_eq G hS.inv.isHermitian.isSymm S] at h2

/-- Hayashi, (7.3.49), p. 486 (`Σ = −Ψ` for efficient GMM): with `W = S⁻¹`, the variance
`Σ = G'WSWG` of `√n ∂Qₙ(θ₀)/∂θ` (7.3.46) equals `G'S⁻¹G = −Ψ`, `Ψ = −G'WG` (7.3.48). -/
theorem eq_7_3_49 {p K : ℕ} (G : Matrix (Fin K) (Fin p) ℝ) {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : IsUnit S.det) :
    G.transpose * S⁻¹ * S * S⁻¹ * G = -(-(G.transpose * S⁻¹ * G)) := by
  rw [neg_neg, Matrix.mul_assoc (G.transpose * S⁻¹) S, Matrix.mul_nonsing_inv _ hS,
    Matrix.mul_one]

/-- Hayashi, Review Question 7.3.6 (p. 487): without the factor `½` in the GMM objective
(`Qₙ = −gₙ'Ŵgₙ`), `Ψ` doubles to `−2G'WG` and `Σ` quadruples to `4G'WSWG`, so with `W = S⁻¹`,
`Σ = 4G'S⁻¹G ≠ 2G'S⁻¹G = −Ψ` unless `G'S⁻¹G = 0`: `Σ = −Ψ` would fail. -/
theorem review_7_3_6 {p K : ℕ} (G : Matrix (Fin K) (Fin p) ℝ) {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : IsUnit S.det) (hne : G.transpose * S⁻¹ * G ≠ 0) :
    (4 : ℝ) • (G.transpose * S⁻¹ * S * S⁻¹ * G) ≠ -(-(2 : ℝ) • (G.transpose * S⁻¹ * G)) := by
  rw [Matrix.mul_assoc (G.transpose * S⁻¹) S, Matrix.mul_nonsing_inv _ hS, Matrix.mul_one,
    neg_smul, neg_neg]
  intro h
  apply hne
  have h2 : (2 : ℝ) • (G.transpose * S⁻¹ * G) = 0 := by
    have : (4 : ℝ) • (G.transpose * S⁻¹ * G) - (2 : ℝ) • (G.transpose * S⁻¹ * G) = 0 := by
      rw [h, sub_self]
    rw [← sub_smul] at this
    norm_num at this
    rw [this, smul_zero]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Hayashi, Review Question 7.3.4 (p. 486): GMM with the score as moment function (`K = p`,
(7.3.38)) attains the inverse information. If `G = E[H]` is square and nonsingular, `W` is
nonsingular, `S = E[ss']` is symmetric and the information matrix equality `S = −G` holds, then
`Avar = MSM' = G⁻¹SG⁻¹' = S⁻¹` (`M = (G'WG)⁻¹G'W = G⁻¹`). -/
theorem review_7_3_4 {p : ℕ} {G W S : Matrix (Fin p) (Fin p) ℝ} (hG : G.det ≠ 0)
    (hW : W.det ≠ 0) (hS : S.transpose = S) (hime : -G = S) :
    gm_M G W * S * (gm_M G W).transpose = S⁻¹ := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
  have hGt : IsUnit G.transpose.det := by rwa [Matrix.det_transpose]
  have hinv : IsUnit (G.transpose * W * G).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hGt.mul hWu).mul hGu
  have hM : gm_M G W = G⁻¹ := (Matrix.inv_eq_left_inv (gm_M_mul hinv)).symm
  obtain ⟨e1, e2⟩ := eq_7_3_13 hG hS hime
  rw [hM, e1, e2]

/-- Hayashi, Review Question 7.3.5 (p. 487) and (7.3.43), (7.3.47)–(7.3.48), the GMM row of Table
7.1 (p. 485): under the hypotheses of `prop_7_10_unif`, with `Ψ = −G'WG`,
`√n(θ̂ − θ₀) = −Ψ⁻¹ √n ∂Qₙ(θ₀)/∂θ + o_p` where `√n ∂Qₙ(θ₀)/∂θ = −Gₙ(θ₀)'Ŵ √n gₙ(θ₀)` (7.3.45):
the sampling error has the common Taylor-expansion format. -/
theorem review_7_3_5 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {p K : ℕ} {Θ : Set (Fin p → ℝ)}
    {g : E → (Fin p → ℝ) → Fin K → ℝ} {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ}
    {W : Matrix (Fin K) (Fin K) ℝ} (hWs : ∀ n ω, (Wh n ω).IsSymm) (hWp : W.PosDef)
    (hWh : PlimMat P Wh W) {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (gmmObjective X g Wh) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    {r : ℝ} (hr : 0 < r) (hball : ball θ₀ r ⊆ Θ)
    {Dg : E → (Fin p → ℝ) → Fin K → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i, HasFDerivAt (fun θ' => g x θ' i) (Dg x θ i) θ)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef) {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X g n ω θ₀)) atTop Z (fun _ => P) P')
    {G : (Fin p → ℝ) → Matrix (Fin K) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X Dg n ω θ i j)
      (fun θ => G θ i j) (ball θ₀ r))
    (hGc : ∀ i j, ContinuousAt (fun θ => G θ i j) θ₀)
    (hrank : Function.Injective (G θ₀).mulVec) :
    TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) -
      mulVecE (-(-((G θ₀).transpose * W * G θ₀))⁻¹)
        (mulVecE (-((gm_sampleJac X Dg n ω θ₀).transpose * Wh n ω))
          (WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X g n ω θ₀)))) atTop 0 := by
  obtain ⟨h1, -, -⟩ := prop_7_10_unif hWs hWp hWh hθh hθm hcons hr hball hd hS hZ hclt hu hGc
    hrank
  set G₀ := G θ₀ with hG₀
  have hdet : (G₀.transpose * W * G₀).det ≠ 0 := (gm_isUnit_det_GWG hWp hrank).ne_zero
  -- `Gₙ(θ₀) →p G` (footnote 11 at the constant point `θ₀`)
  have hG : PlimMat P (fun n ω => gm_sampleJac X Dg n ω θ₀) G₀ :=
    footnote_11_mat (θt := fun _ _ => θ₀) (ball_mem_nhds θ₀ hr) hu hGc
      (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (ae_of_all _ fun _ => tendsto_const_nhds))
  have hD : PlimMat P (fun n ω => (G₀.transpose * W * G₀)⁻¹ *
      ((gm_sampleJac X Dg n ω θ₀).transpose * Wh n ω) - gm_M G₀ W) 0 := by
    have hGt := cmt_plimMat_comp hG (g := Matrix.transpose)
      (Continuous.matrix_transpose continuous_id).continuousAt
    have h := cmt_plimMat_comp (cmt_plimMat_mul hGt hWh)
      (g := fun B => (G₀.transpose * W * G₀)⁻¹ * B - gm_M G₀ W) (by fun_prop)
    simpa [gm_M, Matrix.mul_assoc] using h
  have h2 := slutsky_isop_mulVecE hclt hD
  have h3 := stochorder_isop_add h1 h2
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  have e1 : -(-(G₀.transpose * W * G₀))⁻¹ = (G₀.transpose * W * G₀)⁻¹ := by
    rw [cml_inv_neg hdet, neg_neg]
  rw [e1]
  simp only [an_neg_mulVecE, an_mulVecE_neg, an_mulVecE_mulVecE, slutsky_mulVecE_sub]
  abel

/-- **Proposition 13.1** (Hansen, p. 432), the distribution half, with the "general regularity
conditions" supplied (those of `prop_7_10`, for i.i.d. data): if `E g(w; β₀) = 0`,
`E g(w; β₀)ᵢ² < ∞`, `Ŵ →p W > 0` and `β̂` is a consistent nonlinear GMM estimator, then
`√n(β̂ − β₀) →d N(0, V_β)`, `V_β = (Q'WQ)⁻¹(Q'WΩWQ)(Q'WQ)⁻¹`, `Q = E[∂g(w; β₀)/∂β']`,
`Ω = E[g(w; β₀)g(w; β₀)']`. A corollary of `prop_7_10` and `eq_7_3_12`. -/
theorem prop_13_1 [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → E} (hW : RandomSample P W) {p K : ℕ} {Θ : Set (Fin p → ℝ)}
    {g : E → (Fin p → ℝ) → Fin K → ℝ} {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ}
    {Wm : Matrix (Fin K) (Fin K) ℝ} (hWs : ∀ n ω, (Wh n ω).IsSymm) (hWp : Wm.PosDef)
    (hWh : PlimMat P Wh Wm) {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (gmmObjective W g Wh) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ}
    (hball : ball θ₀ r ⊆ Θ) {Dg : E → (Fin p → ℝ) → Fin K → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i, HasFDerivAt (fun θ' => g x θ' i) (Dg x θ i) θ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hGc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (Dg x θ) i j) (closedBall θ₀ ρ))
    (hGm : ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, Measurable fun x => gm_jacobian (Dg x θ) i j)
    (hgm : Measurable fun x => g x θ₀) (hL2 : ∀ i, MemLp (fun ω => g (W 0 ω) θ₀ i) 2 P)
    (hmean : ∀ i, ∫ ω, g (W 0 ω) θ₀ i ∂P = 0)
    {d : E → ℝ} (hdi : Integrable (fun ω => d (W 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, |gm_jacobian (Dg x θ) i j| ≤ d x)
    (hrank : Function.Injective (gm_popJac P W Dg θ₀).mulVec) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      id (fun _ => P) (multivariateGaussian 0
        (((gm_popJac P W Dg θ₀).transpose * Wm * gm_popJac P W Dg θ₀)⁻¹ *
          ((gm_popJac P W Dg θ₀).transpose * Wm * gm_covMat P W (fun x => g x θ₀) * Wm *
            gm_popJac P W Dg θ₀) *
          ((gm_popJac P W Dg θ₀).transpose * Wm * gm_popJac P W Dg θ₀)⁻¹)) := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  have hclt := eq_7_3_12 hW hgm hL2 hmean
  have hS : (gm_covMat P W fun x => g x θ₀).PosSemidef :=
    gm_covMat_posSemidef (u := fun x => g x θ₀) hL2
  obtain ⟨h2, h3⟩ := prop_7_10 (P' := multivariateGaussian 0 (gm_covMat P W fun x => g x θ₀))
    hW.measurable hst herg hWs hWp hWh hθh hθm hcons hball hd hρ hρr hGc hGm hS HasLaw.id hclt
    hdi hdom hrank
  exact slutsky_tendstoInDistribution_id_of_hasLaw h2 h3

end Econometrics.ExtremumEstimators
