/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.GMMNormality
import EMFSamplingDistributions.GaussianQuadratic

/-!
# The Wald statistic and the `o_p` bookkeeping of the trinity (Hayashi §7.4, pp. 487–491)

The null hypothesis (7.4.1) is `a(θ₀) = 0` with `a : ℝ^p → ℝ^r` continuously differentiable and
`A₀ = ∂a(θ₀)/∂θ'` of full row rank (7.4.3). Throughout, the working assumptions (A), (B), (D)
of p. 489 are in force: (A) `√n(θ̂ − θ₀) = −Ψ⁻¹ √n ∂Qₙ(θ₀)/∂θ + o_p`, (B)
`dₙ = √n ∂Qₙ(θ₀)/∂θ →d N(0, Σ)` with `Σ` positive definite, and (D) `Σ = −Ψ`. For ML they come
from `prop_7_9` and for efficient GMM from `review_7_3_5` with `eq_7_3_49`.

* `o_p` calculus: `trin_isop_mulVecE` (`Dₙ →p D₀`, `eₙ →p 0` give `Dₙeₙ →p 0`),
  `trin_isop_near` (`Dₙ →p 0` and `yₙ = xₙ + o_p` with `xₙ` convergent in distribution give
  `Dₙyₙ →p 0`), `trin_quad` (`yₙ'Mₙyₙ − xₙ'M₀xₙ →p 0`), `trin_inner_smul`
  (`n a'Ma = (√n a)'M(√n a)`).
* `trin_chisq`, `trin_qstar`: the common limit. With `V = A₀Σ⁻¹A₀'`, the quadratic form
  `q*ₙ = (A₀Σ⁻¹dₙ)'V⁻¹(A₀Σ⁻¹dₙ)` converges in distribution to `χ²(r)` (F3's `gq_mahalanobis`).
  All three statistics differ from `q*ₙ` by `o_p` (Proposition 7.11 (c)).
* `eq_7_4_7`: `√n a(θ̌) = A₀ √n(θ̌ − θ₀) + o_p` under the null for any `θ̌` with
  `√n(θ̌ − θ₀)` convergent (mean value theorem row by row, `eq_7_3_5`).
* `eq_7_4_9`: `A₀Ψ⁻¹ΣΨ⁻¹A₀' = A₀Σ⁻¹A₀'` under (D).
* `eq_7_4_11`: the Wald statistic `W = n a(θ̂)'[A(θ̂)Σ̂⁻¹A(θ̂)']⁻¹a(θ̂)` of Table 7.2 satisfies
  `W − q*ₙ →p 0`, so `W →d χ²(r)` (`trin_limit`).
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Miao.StructuralEstimation Econometrics.Asymptotics Econometrics.SamplingDistributions
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-! ### `o_p` calculus -/

/-- `Dₙ →p D₀` and `eₙ →p 0` give `Dₙeₙ →p 0` (no measurability needed). -/
theorem trin_isop_mulVecE {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Measure Ω}
    {D : ℕ → Ω → Matrix ι κ ℝ} {D₀ : Matrix ι κ ℝ} (hD : PlimMat P D D₀)
    {e : ℕ → Ω → EuclideanSpace ℝ κ} (he : TendstoInMeasure P e atTop 0) :
    TendstoInMeasure P (fun n ω => mulVecE (D n ω) (e n ω)) atTop 0 := by
  rw [modes_tendstoInMeasure_euclidean_iff] at he ⊢
  intro i
  have hsum := slutsky_isop_finset_sum Finset.univ (P := P)
    (u := fun j n ω => D n ω i j * e n ω j) fun j _ => by
      have hej : TendstoInMeasure P (fun n ω => e n ω j) atTop (fun _ => 0) := by
        simpa using he j
      have h := cmt_plim_mul (hD i j) hej
      rw [mul_zero] at h
      exact h
  exact hsum

/-- `M(u + v) = Mu + Mv`. -/
theorem trin_mulVecE_add {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ)
    (u v : EuclideanSpace ℝ κ) : mulVecE M (u + v) = mulVecE M u + mulVecE M v := by
  simp [mulVecE, Matrix.mulVec_add]

/-- `M(u − v) = Mu − Mv`. -/
theorem trin_mulVecE_sub {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ)
    (u v : EuclideanSpace ℝ κ) : mulVecE M (u - v) = mulVecE M u - mulVecE M v := by
  simp [mulVecE, Matrix.mulVec_sub]

/-- Hayashi, Lemma 2.4(b) with an `o_p` perturbation: if `Dₙ →p 0`, `xₙ →d x` and
`yₙ − xₙ →p 0`, then `Dₙyₙ →p 0`. -/
theorem trin_isop_near {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {x y : ℕ → Ω → EuclideanSpace ℝ κ} {X : Ω' → EuclideanSpace ℝ κ}
    (hx : TendstoInDistribution x atTop X (fun _ => P) P')
    (hyx : TendstoInMeasure P (fun n ω => y n ω - x n ω) atTop 0)
    {D : ℕ → Ω → Matrix ι κ ℝ} (hD : PlimMat P D 0) :
    TendstoInMeasure P (fun n ω => mulVecE (D n ω) (y n ω)) atTop 0 := by
  have h := stochorder_isop_add (E := EuclideanSpace ℝ ι) (slutsky_isop_mulVecE hx hD)
    (trin_isop_mulVecE hD hyx)
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  rw [← trin_mulVecE_add, add_sub_cancel]

/-- `Dₙ →p D₀`, `xₙ →d x` and `yₙ − xₙ →p 0` give `Dₙyₙ − D₀xₙ →p 0`. -/
theorem trin_mul_near {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {x y : ℕ → Ω → EuclideanSpace ℝ κ} {X : Ω' → EuclideanSpace ℝ κ}
    (hx : TendstoInDistribution x atTop X (fun _ => P) P')
    (hyx : TendstoInMeasure P (fun n ω => y n ω - x n ω) atTop 0)
    {D : ℕ → Ω → Matrix ι κ ℝ} {D₀ : Matrix ι κ ℝ} (hD : PlimMat P D D₀) :
    TendstoInMeasure P (fun n ω => mulVecE (D n ω) (y n ω) - mulVecE D₀ (x n ω)) atTop 0 := by
  have hD0 : PlimMat P (fun n ω => D n ω - D₀) 0 := fun i j =>
    modes_tendstoInMeasure_iff_sub.1 (hD i j)
  have h := stochorder_isop_add (E := EuclideanSpace ℝ ι) (trin_isop_near hx hyx hD0)
    (trin_isop_mulVecE (an_plimMat_const D₀) hyx)
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  rw [slutsky_mulVecE_sub, trin_mulVecE_sub, sub_add_sub_cancel]

/-- Quadratic forms of nearby sequences: if `xₙ →d x`, `yₙ − xₙ →p 0` and `Mₙ →p M₀`, then
`yₙ'Mₙyₙ − xₙ'M₀xₙ →p 0`. -/
theorem trin_quad {κ : Type*} [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {x y : ℕ → Ω → EuclideanSpace ℝ κ}
    {X : Ω' → EuclideanSpace ℝ κ} (hx : TendstoInDistribution x atTop X (fun _ => P) P')
    (hyx : TendstoInMeasure P (fun n ω => y n ω - x n ω) atTop 0)
    {M : ℕ → Ω → Matrix κ κ ℝ} {M₀ : Matrix κ κ ℝ} (hM : PlimMat P M M₀) :
    TendstoInMeasure P (fun n ω => inner ℝ (y n ω) (mulVecE (M n ω) (y n ω)) -
      inner ℝ (x n ω) (mulVecE M₀ (x n ω))) atTop 0 := by
  have hmy := trin_mul_near hx hyx hM
  -- `⟨y − x, My − M₀x⟩ →p 0` (both `o_p`)
  have h1 := theorem_6_6_pair (g := fun q : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ =>
    inner ℝ q.1 q.2) hyx hmy (continuous_fst.inner continuous_snd).continuousAt
  replace h1 : TendstoInMeasure P (fun n ω => inner ℝ (y n ω - x n ω)
      (mulVecE (M n ω) (y n ω) - mulVecE M₀ (x n ω))) atTop 0 := by
    convert h1 using 1
    funext ω
    simp
  -- `⟨y − x, M₀x⟩ →p 0` and `⟨x, My − M₀x⟩ →p 0` (Lemma 2.4(b))
  have hM0x : TendstoInDistribution (fun n ω => mulVecE M₀ (x n ω)) atTop
      (fun ω => mulVecE M₀ (X ω)) (fun _ => P) P' :=
    hx.continuous_comp (g := mulVecE M₀) (slutsky_continuous_mulVecE M₀)
  have h2 := lemma_2_4_b hM0x hyx
  have h3 := lemma_2_4_b hx hmy
  have h := stochorder_isop_add (E := ℝ) (stochorder_isop_add (E := ℝ) h1 h2) h3
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [inner_sub_left, inner_sub_right]
  rw [real_inner_comm (x n ω) (mulVecE (M n ω) (y n ω)),
    real_inner_comm (x n ω) (mulVecE M₀ (x n ω))]
  ring

/-- `n a'Ma = (√n a)'M(√n a)`: the statistics of Table 7.2 as quadratic forms in `√n`-scaled
vectors. -/
theorem trin_inner_smul {κ : Type*} [Fintype κ] (n : ℕ) (M : Matrix κ κ ℝ) (v : κ → ℝ) :
    (n : ℝ) * (v ⬝ᵥ M.mulVec v) = inner ℝ (WithLp.toLp 2 (Real.sqrt n • v))
      (mulVecE M (WithLp.toLp 2 (Real.sqrt n • v))) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, mulVecE, star_trivial,
    Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-! ### The common chi-squared limit -/

/-- Hayashi, (7.4.10), p. 490 (and the χ² laws of (7.4.24), (7.4.30)): if `Z ~ N(0, Σ)` and
`V = KΣK'` is positive definite (`K` is `r × p`, `r ≥ 1`), then `(KZ)'V⁻¹(KZ) ~ χ²(r)` (F3's
`gq_mahalanobis`). -/
theorem trin_chisq {p r : ℕ} (hr : 0 < r) {P' : Measure Ω'}
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') (K : Matrix (Fin r) (Fin p) ℝ)
    (hV : (K * S * K.transpose).PosDef) :
    HasLaw (fun ω => inner ℝ (mulVecE K (Z ω)) (mulVecE (K * S * K.transpose)⁻¹
      (mulVecE K (Z ω)))) (chiSq r) P' := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hKZ : HasLaw (fun ω => mulVecE K (Z ω)) (multivariateGaussian 0 (K * S * K.transpose))
      P' := by
    have hf : (fun ω => mulVecE K (Z ω)) = mulVecE K ∘ Z := rfl
    rw [hf]
    exact HasLaw.comp ⟨(slutsky_continuous_mulVecE K).aemeasurable,
      slutsky_map_multivariateGaussian_mulVecE K hS⟩ hZ
  have h := gq_mahalanobis hV hKZ
  rw [Fintype.card_fin] at h
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only [sub_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mulVecE,
    WithLp.ofLp_toLp]
  rw [dotProduct_comm]

/-- The common quadratic form of the trinity: `q*(d) = (A₀Σ⁻¹d)'V⁻¹(A₀Σ⁻¹d)`,
`V = A₀Σ⁻¹A₀'` (the last line of (7.4.30) and, by (7.4.8), the limit form of (7.4.10)). -/
noncomputable def trinQ {p r : ℕ} (A₀ : Matrix (Fin r) (Fin p) ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  inner ℝ (mulVecE (A₀ * S⁻¹) v) (mulVecE (A₀ * S⁻¹ * A₀.transpose)⁻¹ (mulVecE (A₀ * S⁻¹) v))

/-- Hayashi, p. 490: if `Σ > 0` and `A₀` has full row rank (7.4.3) then `V = A₀Σ⁻¹A₀'` is
positive definite, and `(A₀Σ⁻¹)Σ(A₀Σ⁻¹)' = V`. -/
theorem trin_V {p r : ℕ} {A₀ : Matrix (Fin r) (Fin p) ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hrank : Function.Injective A₀.transpose.mulVec) :
    (A₀ * S⁻¹ * A₀.transpose).PosDef ∧
      A₀ * S⁻¹ * S * (A₀ * S⁻¹).transpose = A₀ * S⁻¹ * A₀.transpose := by
  refine ⟨?_, ?_⟩
  · have h := hS.inv.conjTranspose_mul_mul_same hrank
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at h
  · have hSu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
    have hSt : S.transpose = S := by
      have h := hS.isHermitian.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSt,
      Matrix.mul_assoc (A₀ * S⁻¹) S, ← Matrix.mul_assoc S, Matrix.mul_nonsing_inv _ hSu,
      Matrix.one_mul]

/-- Hayashi, (7.4.10), p. 490 and Proposition 7.11 (b): under (B) the common quadratic form
`q*ₙ = q*(dₙ)` converges in distribution to `q*(Z)`, and `q*(Z) ~ χ²(r)`. -/
theorem trin_qstar {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {p r : ℕ} (hr : 0 < r) {d : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} (hd : TendstoInDistribution d atTop Z (fun _ => P) P')
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    {A₀ : Matrix (Fin r) (Fin p) ℝ} (hrank : Function.Injective A₀.transpose.mulVec) :
    TendstoInDistribution (fun n ω => trinQ A₀ S (d n ω)) atTop (fun ω => trinQ A₀ S (Z ω))
      (fun _ => P) P' ∧ HasLaw (fun ω => trinQ A₀ S (Z ω)) (chiSq r) P' := by
  obtain ⟨hV, hVe⟩ := trin_V hS hrank
  have hcont : Continuous (trinQ A₀ S) := by
    unfold trinQ
    exact (slutsky_continuous_mulVecE _).inner
      ((slutsky_continuous_mulVecE _).comp (slutsky_continuous_mulVecE _))
  have hlaw := trin_chisq hr hS.posSemidef hZ (A₀ * S⁻¹) (by rw [hVe]; exact hV)
  rw [hVe] at hlaw
  exact ⟨hd.continuous_comp (g := trinQ A₀ S) hcont, hlaw⟩

/-- Proposition 7.11 (b) from (c): a measurable statistic within `o_p` of `q*ₙ` converges in
distribution to `q*(Z) ~ χ²(r)`. -/
theorem trin_limit {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {p r : ℕ} (hr : 0 < r) {d : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} (hd : TendstoInDistribution d atTop Z (fun _ => P) P')
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    {A₀ : Matrix (Fin r) (Fin p) ℝ} (hrank : Function.Injective A₀.transpose.mulVec)
    {T : ℕ → Ω → ℝ} (hT : TendstoInMeasure P (fun n ω => T n ω - trinQ A₀ S (d n ω)) atTop 0)
    (hTm : ∀ n, AEMeasurable (T n) P) :
    TendstoInDistribution T atTop (fun ω => trinQ A₀ S (Z ω)) (fun _ => P) P' ∧
      HasLaw (fun ω => trinQ A₀ S (Z ω)) (chiSq r) P' := by
  obtain ⟨h1, h2⟩ := trin_qstar hr hd hS hZ hrank
  exact ⟨tendstoInDistribution_of_tendstoInMeasure_sub T _ h1 hT hTm, h2⟩

/-! ### The Wald statistic -/

/-- A deterministic function converges uniformly in probability to itself. -/
theorem trin_unif_self {T F : Type*} [PseudoMetricSpace F] {P : Measure Ω} (f : T → F)
    (N : Set T) : UnifTendstoInProb P (fun _ _ θ => f θ) f N := fun ε hε => by
  have he : {ω : Ω | ∃ θ ∈ N, ε ≤ dist (f θ) (f θ)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω ⟨θ, _, h⟩ => absurd (h.trans_eq (dist_self _))
      (not_le.2 hε)
  simp only [he, measure_empty]
  exact tendsto_const_nhds

/-- Hayashi, (7.4.6)–(7.4.7), pp. 489–490: under the null `a(θ₀) = 0`, for `a` differentiable
near `θ₀` with Jacobian `A(θ)` continuous at `θ₀`, and any consistent `θ̌` whose
`√n(θ̌ − θ₀)` is within `o_p` of a sequence `xₙ` convergent in distribution,
`√n a(θ̌) − A₀ √n(θ̌ − θ₀) →p 0` (the mean value expansion (7.4.6) becomes the Taylor expansion
(7.4.7); the rows of `A(θ̄)` are evaluated at different mean values, `eq_7_3_5`). -/
theorem eq_7_4_7 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {p r : ℕ} {θc : ℕ → Ω → (Fin p → ℝ)} {θ₀ : Fin p → ℝ}
    (hcons : TendstoInMeasure P θc atTop (fun _ => θ₀))
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {X : Ω' → EuclideanSpace ℝ (Fin p)}
    (hx : TendstoInDistribution x atTop X (fun _ => P) P')
    (hU : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θc n ω - θ₀)) -
      x n ω) atTop 0)
    {a : (Fin p → ℝ) → Fin r → ℝ} (hnull : a θ₀ = 0)
    {Da : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hda : ∀ θ ∈ ball θ₀ ρ, ∀ i, HasFDerivAt (fun θ' => a θ' i) (Da θ i) θ)
    (hAc : ∀ i j, ContinuousAt (fun θ => gm_jacobian (Da θ) i j) θ₀) :
    TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • a (θc n ω)) -
      mulVecE (gm_jacobian (Da θ₀)) (WithLp.toLp 2 (Real.sqrt n • (θc n ω - θ₀)))) atTop 0 := by
  classical
  have hsx : ∀ n ω, ∃ s : Fin r → ℝ, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      (θc n ω ∈ ball θ₀ ρ → a (θc n ω) = a θ₀ + (mvJac Da θ₀ (θc n ω) s).mulVec (θc n ω - θ₀)) := by
    intro n ω
    by_cases hb : θc n ω ∈ ball θ₀ ρ
    · obtain ⟨s, hs, heq⟩ := eq_7_3_5 hda hb
      exact ⟨s, hs, fun _ => heq⟩
    · exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun h' => absurd h' hb⟩
  choose s hs01 hsexp using hsx
  set Ab : ℕ → Ω → Matrix (Fin r) (Fin p) ℝ := fun n ω => mvJac Da θ₀ (θc n ω) (s n ω)
    with hAbdef
  have hAb : PlimMat P Ab (gm_jacobian (Da θ₀)) := by
    have h := footnote_11_rows (H := fun _ _ θ => gm_jacobian (Da θ)) (ball_mem_nhds θ₀ hρ)
      (fun i j => trin_unif_self (fun θ => gm_jacobian (Da θ) i j) _) hAc
      (θb := fun i n ω => θ₀ + s n ω i • (θc n ω - θ₀))
      (fun i => mv_consistent hcons fun n ω => mv_dist_le (hs01 n ω i))
    exact h
  have hD : PlimMat P (fun n ω => Ab n ω - gm_jacobian (Da θ₀)) 0 := fun i j =>
    modes_tendstoInMeasure_iff_sub.1 (hAb i j)
  have h1 := trin_isop_near hx hU hD
  refine an_tendstoInMeasure_of_eq h1 ?_
  have hc := (tendstoInMeasure_iff_dist.1 hcons) ρ hρ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  have hb : θc n ω ∈ ball θ₀ ρ := mem_ball.2 (not_le.1 hlt)
  apply hω
  rw [slutsky_mulVecE_sub, hsexp n ω hb, hnull, zero_add]
  simp [mvJac, Ab, mulVecE, Matrix.mulVec_smul]

/-- Hayashi, (7.4.9), p. 490: under (D) (`Ψ = −Σ`) the asymptotic variance `A₀Ψ⁻¹ΣΨ⁻¹A₀'` of
`√n a(θ̂)` is `A₀Σ⁻¹A₀'`. -/
theorem eq_7_4_9 {p r : ℕ} (A₀ : Matrix (Fin r) (Fin p) ℝ) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.det ≠ 0) (hSt : S.transpose = S) :
    A₀ * (-S)⁻¹ * S * ((-S)⁻¹).transpose * A₀.transpose = A₀ * S⁻¹ * A₀.transpose := by
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hS
  rw [cml_inv_neg hS, Matrix.transpose_neg, Matrix.transpose_nonsing_inv, hSt]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  rw [Matrix.mul_assoc (A₀ * S⁻¹) S, Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one]

/-- `A(θ̌) →p A₀` for a consistent `θ̌` and a Jacobian continuous at `θ₀`. -/
theorem trin_jac_plim {P : Measure Ω} {p r : ℕ} {θc : ℕ → Ω → (Fin p → ℝ)} {θ₀ : Fin p → ℝ}
    (hcons : TendstoInMeasure P θc atTop (fun _ => θ₀))
    {Da : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ}
    (hAc : ∀ i j, ContinuousAt (fun θ => gm_jacobian (Da θ) i j) θ₀) :
    PlimMat P (fun n ω => gm_jacobian (Da (θc n ω))) (gm_jacobian (Da θ₀)) :=
  footnote_11_mat (H := fun _ _ θ => gm_jacobian (Da θ)) Filter.univ_mem
    (fun i j => trin_unif_self (fun θ => gm_jacobian (Da θ) i j) _) hAc hcons

/-- Hayashi, (7.4.8) and (7.4.11), pp. 490–491 (the Wald statistic of Table 7.2): under the null
(7.4.1)–(7.4.3) and the working assumptions (A), (B), (D) (`Ψ = −Σ`), with `Σ̂ →p Σ`, the Wald
statistic `W = n a(θ̂)'[A(θ̂)Σ̂⁻¹A(θ̂)']⁻¹a(θ̂)` differs from the common quadratic form
`q*(dₙ) = (A₀Σ⁻¹dₙ)'(A₀Σ⁻¹A₀')⁻¹(A₀Σ⁻¹dₙ)` by `o_p`. -/
theorem eq_7_4_11 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {p r : ℕ} {θh : ℕ → Ω → (Fin p → ℝ)} {θ₀ : Fin p → ℝ}
    (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {d : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} (hd : TendstoInDistribution d atTop Z (fun _ => P) P')
    {S Ψ : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hD : Ψ = -S)
    (hA : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) +
      mulVecE Ψ⁻¹ (d n ω)) atTop 0)
    {a : (Fin p → ℝ) → Fin r → ℝ} (hnull : a θ₀ = 0)
    {Da : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hda : ∀ θ ∈ ball θ₀ ρ, ∀ i, HasFDerivAt (fun θ' => a θ' i) (Da θ i) θ)
    (hAc : ∀ i j, ContinuousAt (fun θ => gm_jacobian (Da θ) i j) θ₀)
    (hrank : Function.Injective (gm_jacobian (Da θ₀)).transpose.mulVec)
    {Sh : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} (hSh : PlimMat P Sh S) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) * (a (θh n ω) ⬝ᵥ
      ((gm_jacobian (Da (θh n ω)) * (Sh n ω)⁻¹ * (gm_jacobian (Da (θh n ω))).transpose)⁻¹.mulVec
        (a (θh n ω)))) - trinQ (gm_jacobian (Da θ₀)) S (d n ω)) atTop 0 := by
  set A₀ := gm_jacobian (Da θ₀) with hA₀
  have hSd : S.det ≠ 0 := hS.det_pos.ne'
  obtain ⟨hV, -⟩ := trin_V hS hrank
  -- `√n(θ̂ − θ₀) = Σ⁻¹dₙ + o_p`
  have hx : TendstoInDistribution (fun n ω => mulVecE S⁻¹ (d n ω)) atTop
      (fun ω => mulVecE S⁻¹ (Z ω)) (fun _ => P) P' :=
    hd.continuous_comp (g := mulVecE S⁻¹) (slutsky_continuous_mulVecE _)
  have hU : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) -
      mulVecE S⁻¹ (d n ω)) atTop 0 := by
    refine hA.congr_left fun n => Eventually.of_forall fun ω => ?_
    beta_reduce
    rw [hD, cml_inv_neg hSd, an_neg_mulVecE]
    exact (sub_eq_add_neg _ _).symm
  -- `√n a(θ̂) = A₀Σ⁻¹dₙ + o_p`
  have h1 := eq_7_4_7 hcons hx hU hnull hρ hda hAc
  rw [← hA₀] at h1
  have h2 := trin_isop_mulVecE (an_plimMat_const (P := P) A₀) hU
  have hy : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • a (θh n ω)) -
      mulVecE A₀ (mulVecE S⁻¹ (d n ω))) atTop 0 := by
    refine (stochorder_isop_add (E := EuclideanSpace ℝ (Fin r)) h1 h2).congr_left
      fun n => Eventually.of_forall fun ω => ?_
    rw [trin_mulVecE_sub, sub_add_sub_cancel]
  have hxx : TendstoInDistribution (fun n ω => mulVecE A₀ (mulVecE S⁻¹ (d n ω))) atTop
      (fun ω => mulVecE A₀ (mulVecE S⁻¹ (Z ω))) (fun _ => P) P' :=
    hx.continuous_comp (g := mulVecE A₀) (slutsky_continuous_mulVecE _)
  -- `[A(θ̂)Σ̂⁻¹A(θ̂)']⁻¹ →p (A₀Σ⁻¹A₀')⁻¹`
  have hAh := trin_jac_plim hcons hAc
  have hAt := cmt_plimMat_comp hAh (g := Matrix.transpose)
    (Continuous.matrix_transpose continuous_id).continuousAt
  have hM := cmt_plimMat_inv (cmt_plimMat_mul (cmt_plimMat_mul hAh (cmt_plimMat_inv hSh hSd)) hAt)
    hV.det_pos.ne'
  have hq := trin_quad hxx hy hM
  refine hq.congr_left fun n => Eventually.of_forall fun ω => ?_
  beta_reduce
  rw [trin_inner_smul, trinQ, an_mulVecE_mulVecE]

end Econometrics.ExtremumEstimators
