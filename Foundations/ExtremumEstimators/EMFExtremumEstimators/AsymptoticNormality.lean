/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.MeanValue

/-!
# Asymptotic normality of M-estimators (Hayashi §7.3, pp. 469–474; Hansen §22.6)

* The common engine (`an_taylor`, `an_limit`, `an_law`): if, with probability approaching one,
  `Aₙ Uₙ = −Bₙ cₙ` where `Aₙ →p A` (nonsingular), `Bₙ →p B` and `cₙ →d Z`, then
  `Uₙ + A⁻¹B cₙ →p 0` (a Taylor expansion in the sense of Hayashi (7.3.43)) and, for measurable
  `Uₙ`, `Uₙ →d −A⁻¹BZ`, which is `N(0, A⁻¹BSB'A⁻¹')` when `Z ~ N(0, S)`. The random matrices need
  not be measurable, so the row-wise mean value matrices of `eq_7_3_5` can be used directly.
  This makes rigorous the two "technicalities" Hayashi sets aside on p. 473 (that `θ̂` is interior
  and `(1/n) Σ H(w_t; θ̄)` is nonsingular only hold with probability approaching one).
* `prop_7_8_unif`: **Proposition 7.8** with condition (4) in the form (7.3.8) (uniform
  convergence of the sample Hessian on a neighbourhood of `θ₀`, as the text allows on p. 472).
  It gives the Taylor expansion (7.3.43) with `Ψ = E[H(w_t; θ₀)]`, `√n(θ̂ − θ₀) →d −Ψ⁻¹Z` and the
  sandwich law `N(0, Ψ⁻¹ΣΨ⁻¹)` of (7.3.10).
* `prop_7_8`: **Proposition 7.8** as printed, with the local dominance condition (4) on a
  closed ball around `θ₀` and ergodic stationary data (the uniform convergence then comes from
  Lemma 7.2, `lemma_7_2`).
* `eq_7_3_11`: the sandwich estimator `Ĥ⁻¹Σ̂Ĥ⁻¹` is consistent.

The mean value theorem is used row by row (footnote 10; `eq_7_3_5`), consistency of `θ̂` is a
hypothesis (supplied by `prop_7_3` or `prop_7_4`), and so is the central limit theorem (3), as
in the book.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Miao.StructuralEstimation Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-! ### The engine -/

/-- Two random vectors that agree with probability approaching one have the same plim `0`. -/
theorem an_tendstoInMeasure_of_eq {F : Type*} [SeminormedAddCommGroup F] {P : Measure Ω}
    {X Y : ℕ → Ω → F} (hY : TendstoInMeasure P Y atTop 0)
    (hXY : Tendsto (fun n => P {ω | X n ω ≠ Y n ω}) atTop (𝓝 0)) :
    TendstoInMeasure P X atTop 0 := by
  rw [tendstoInMeasure_iff_dist] at hY ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => P {ω | ε ≤ dist (Y n ω) ((0 : Ω → F) ω)} + P {ω | X n ω ≠ Y n ω}) ?_
    (fun _ => zero_le) fun n => ?_
  · simpa using (hY ε hε).add hXY
  · refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases h : X n ω = Y n ω
    · left
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rwa [← h]
    · exact Or.inr h

/-- If `Aₙ →p A₀` with `A₀` nonsingular, then `P[det Aₙ = 0] → 0`. -/
theorem an_det_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {A : ℕ → Ω → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ} (hA : PlimMat P A A₀) (hA₀ : A₀.det ≠ 0) :
    Tendsto (fun n => P {ω | (A n ω).det = 0}) atTop (𝓝 0) := by
  have h := cmt_plimMat_comp hA (g := fun A : Matrix ι ι ℝ => Matrix.of fun (_ _ : Unit) => A.det)
    (continuous_pi fun _ => continuous_pi fun _ => continuous_id.matrix_det).continuousAt
  have hd := h () ()
  simp only [Matrix.of_apply] at hd
  rw [tendstoInMeasure_iff_dist] at hd
  have hpos : 0 < |A₀.det| := abs_pos.2 hA₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hd _ hpos)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [hω, Real.dist_eq, zero_sub, abs_neg]

/-- `A(Bx) = (AB)x`. -/
theorem an_mulVecE_mulVecE {ι κ μ : Type*} [Fintype κ] [Fintype μ] (A : Matrix ι κ ℝ)
    (B : Matrix κ μ ℝ) (x : EuclideanSpace ℝ μ) :
    mulVecE A (mulVecE B x) = mulVecE (A * B) x := by
  simp [mulVecE, Matrix.mulVec_mulVec]

/-- `A(−x) = −Ax`. -/
theorem an_mulVecE_neg {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    mulVecE A (-x) = -mulVecE A x := by
  simp [mulVecE, Matrix.mulVec_neg]

/-- `(−A)x = −Ax`. -/
theorem an_neg_mulVecE {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    mulVecE (-A) x = -mulVecE A x := by
  simp [mulVecE, Matrix.neg_mulVec]

/-- `1x = x`. -/
theorem an_one_mulVecE {ι : Type*} [Fintype ι] [DecidableEq ι] (x : EuclideanSpace ℝ ι) :
    mulVecE (1 : Matrix ι ι ℝ) x = x := by
  simp [mulVecE]

/-- Hayashi, (7.3.43), p. 483, the engine of all the asymptotic normality arguments of §§7.3–7.4:
if with probability approaching one `Aₙ Uₙ = −Bₙ cₙ`, where `Aₙ →p A₀` (nonsingular),
`Bₙ →p B₀` and `cₙ` converges in distribution, then `Uₙ = −A₀⁻¹B₀ cₙ + o_p`. Neither `Aₙ` nor
`Bₙ` need be measurable. -/
theorem an_taylor {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U : ℕ → Ω → EuclideanSpace ℝ ι} {c : ℕ → Ω → EuclideanSpace ℝ κ}
    {Z : Ω' → EuclideanSpace ℝ κ} (hc : TendstoInDistribution c atTop Z (fun _ => P) P')
    {A : ℕ → Ω → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ} (hA : PlimMat P A A₀) (hA₀ : A₀.det ≠ 0)
    {B : ℕ → Ω → Matrix ι κ ℝ} {B₀ : Matrix ι κ ℝ} (hB : PlimMat P B B₀)
    (hgood : Tendsto (fun n => P {ω | mulVecE (A n ω) (U n ω) ≠ -mulVecE (B n ω) (c n ω)})
      atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => U n ω + mulVecE (A₀⁻¹ * B₀) (c n ω)) atTop 0 := by
  have hg : ContinuousAt (fun q : Matrix ι ι ℝ × Matrix ι κ ℝ => A₀⁻¹ * B₀ - q.1⁻¹ * q.2)
      (A₀, B₀) := by
    refine continuousAt_const.sub ?_
    exact (continuous_fst.matrix_mul continuous_snd).continuousAt.comp
      (((cmt_continuousAt_matrix_inv hA₀).comp continuousAt_fst).prodMk continuousAt_snd)
  have hD : PlimMat P (fun n ω => A₀⁻¹ * B₀ - (A n ω)⁻¹ * B n ω) 0 := by
    have h := cmt_plimMat_comp₂ hA hB hg
    simpa using h
  have hX := slutsky_isop_mulVecE hc hD
  refine an_tendstoInMeasure_of_eq hX ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => P {ω | mulVecE (A n ω) (U n ω) ≠ -mulVecE (B n ω) (c n ω)} +
      P {ω | (A n ω).det = 0}) ?_ (fun _ => zero_le) fun n => ?_
  · simpa using hgood.add (an_det_eq_zero hA hA₀)
  · refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn hω
    obtain ⟨h1, h2⟩ := hn
    apply hω
    have hu : IsUnit (A n ω).det := isUnit_iff_ne_zero.2 h2
    have hU : U n ω = -mulVecE ((A n ω)⁻¹ * B n ω) (c n ω) := by
      calc U n ω = mulVecE ((A n ω)⁻¹ * A n ω) (U n ω) := by
            rw [Matrix.nonsing_inv_mul _ hu, an_one_mulVecE]
        _ = _ := by rw [← an_mulVecE_mulVecE, h1, an_mulVecE_neg, an_mulVecE_mulVecE]
    rw [hU, slutsky_mulVecE_sub]
    abel

/-- Hayashi, p. 484 (from (7.3.43) "by Lemma 2.4(a)"): under the hypotheses of `an_taylor`, if the
`Uₙ` are measurable then `Uₙ →d −A₀⁻¹B₀Z`. -/
theorem an_limit {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U : ℕ → Ω → EuclideanSpace ℝ ι} {c : ℕ → Ω → EuclideanSpace ℝ κ}
    {Z : Ω' → EuclideanSpace ℝ κ} (hc : TendstoInDistribution c atTop Z (fun _ => P) P')
    {A : ℕ → Ω → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ} (hA : PlimMat P A A₀) (hA₀ : A₀.det ≠ 0)
    {B : ℕ → Ω → Matrix ι κ ℝ} {B₀ : Matrix ι κ ℝ} (hB : PlimMat P B B₀)
    (hgood : Tendsto (fun n => P {ω | mulVecE (A n ω) (U n ω) ≠ -mulVecE (B n ω) (c n ω)})
      atTop (𝓝 0)) (hU : ∀ n, AEMeasurable (U n) P) :
    TendstoInDistribution U atTop (fun ω => -mulVecE (A₀⁻¹ * B₀) (Z ω)) (fun _ => P) P' := by
  have hV := hc.continuous_comp (g := fun z => -mulVecE (A₀⁻¹ * B₀) z)
    (slutsky_continuous_mulVecE _).neg
  refine tendstoInDistribution_of_tendstoInMeasure_sub U _ hV ?_ hU
  refine (an_taylor hc hA hA₀ hB hgood).congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [sub_eq_add_neg]

/-- The limit law: if `Z ~ N(0, S)` then `−MZ ~ N(0, MSM')`. -/
theorem an_law {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P' : Measure Ω'} {Z : Ω' → EuclideanSpace ℝ κ} {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') (M : Matrix ι κ ℝ) :
    HasLaw (fun ω => -mulVecE M (Z ω)) (multivariateGaussian 0 (M * S * M.transpose)) P' := by
  have h := slutsky_map_multivariateGaussian_mulVecE (-M) hS
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at h
  have hf : (fun ω => -mulVecE M (Z ω)) = mulVecE (-M) ∘ Z := by
    funext ω
    simp [an_neg_mulVecE]
  rw [hf]
  exact HasLaw.comp ⟨(slutsky_continuous_mulVecE _).aemeasurable, h⟩ hZ

/-- Plims of constant random matrices. -/
theorem an_plimMat_const {ι κ : Type*} {P : Measure Ω} (A : Matrix ι κ ℝ) :
    PlimMat P (fun _ _ => A) A := fun i j => by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have he : {ω : Ω | ε ≤ dist (A i j) (A i j)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω h => absurd (h.trans_eq (dist_self _)) (not_le.2 hε)
  simp only [he, measure_empty]
  exact tendsto_const_nhds

/-! ### Proposition 7.8 -/

omit [MeasurableSpace Ω] in
/-- The sample Hessian of the M-estimator objective is the M-estimator objective of the Hessian
entries: `∂²Qₙ(θ)/∂θᵢ∂θⱼ = (1/n) Σ H(w_t; θ)ᵢⱼ`. -/
theorem an_sampleJac_eq {p q : ℕ} (X : ℕ → Ω → E)
    (D2 : E → (Fin p → ℝ) → Fin q → (Fin p → ℝ) →L[ℝ] ℝ) (n : ℕ) (ω : Ω) (θ : Fin p → ℝ)
    (i : Fin q) (j : Fin p) :
    gm_sampleJac X D2 n ω θ i j = mObjective (fun x θ => gm_jacobian (D2 x θ) i j) X n ω θ := by
  simp [gm_sampleJac, gm_jacobian, gm_sampleDeriv, mObjective]

/-- **Proposition 7.8** (asymptotic normality of M-estimators; Hayashi, pp. 472–473), with
condition (4) in its uniform form (7.3.8) (p. 472: "if you can directly verify (7.3.8), then
there is no need to verify the dominance condition"). Let `θ̂` be a measurable M-estimator,
maximising `Qₙ(θ) = (1/n) Σ m(w_t; θ)` over `Θ`, consistent for `θ₀`. Suppose (1) a ball
`B(θ₀, r)` lies in `Θ`; (2) `m(w; ·)` is twice differentiable on the ball, with gradient `Dm`
(score `s(w; θ)ᵢ = Dm(w; θ)eᵢ`) and Hessian rows `D2`; (3) `√n (1/n) Σ s(w_t; θ₀) →d Z` with
`Z ~ N(0, Σ)`; (4) the sample Hessian `(1/n) Σ H(w_t; θ)` converges uniformly in probability on
the ball to `Ψ(θ)`, continuous at `θ₀`; (5) `Ψ = Ψ(θ₀)` is nonsingular. Then
(a) the Taylor expansion (7.3.43): `√n(θ̂ − θ₀) = −Ψ⁻¹ √n (1/n) Σ s(w_t; θ₀) + o_p`;
(b) `√n(θ̂ − θ₀) →d −Ψ⁻¹Z`; (c) the limit is `N(0, Ψ⁻¹ΣΨ⁻¹')` ((7.3.10); `Ψ⁻¹' = Ψ⁻¹` for a
symmetric Hessian, `prop_7_8_symm`). -/
theorem prop_7_8_unif {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {p : ℕ} {Θ : Set (Fin p → ℝ)}
    {m : E → (Fin p → ℝ) → ℝ} {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (mObjective m X) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    {r : ℝ} (hr : 0 < r) (hball : ball θ₀ r ⊆ Θ)
    {Dm : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i,
      HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2 x θ i) θ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)) atTop Z
      (fun _ => P) P')
    {Ψ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => Ψ θ i j) (ball θ₀ r))
    (hΨc : ∀ i j, ContinuousAt (fun θ => Ψ θ i j) θ₀) (hΨ : (Ψ θ₀).det ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) +
      mulVecE (Ψ θ₀)⁻¹ (WithLp.toLp 2
        (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)))
      atTop 0 ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      (fun ω => -mulVecE (Ψ θ₀)⁻¹ (Z ω)) (fun _ => P) P' ∧
    HasLaw (fun ω => -mulVecE (Ψ θ₀)⁻¹ (Z ω))
      (multivariateGaussian 0 ((Ψ θ₀)⁻¹ * S * ((Ψ θ₀)⁻¹).transpose)) P' := by
  classical
  set sc : E → (Fin p → ℝ) → Fin p → ℝ := fun x θ i => Dm x θ (Pi.single i 1) with hscdef
  -- the row-wise mean values of the sample score
  have hsx : ∀ n ω, ∃ s : Fin p → ℝ, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      (θh n ω ∈ ball θ₀ r → gm_sampleMoment X sc n ω (θh n ω) = gm_sampleMoment X sc n ω θ₀ +
        (mvJac (gm_sampleDeriv X D2 n ω) θ₀ (θh n ω) s).mulVec (θh n ω - θ₀)) := by
    intro n ω
    by_cases hb : θh n ω ∈ ball θ₀ r
    · obtain ⟨s, hs, heq⟩ := eq_7_3_5 (h := gm_sampleMoment X sc n ω)
        (Dh := gm_sampleDeriv X D2 n ω) (fun θ hθ i =>
          gm_hasFDerivAt_sampleMoment (fun x i' => hd2 x θ hθ i') n ω i) hb
      exact ⟨s, hs, fun _ => heq⟩
    · exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun h' => absurd h' hb⟩
  choose s hs01 hsexp using hsx
  set θb : Fin p → ℕ → Ω → Fin p → ℝ := fun i n ω => θ₀ + s n ω i • (θh n ω - θ₀) with hθbdef
  set A : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω => Matrix.of fun i j => gm_sampleJac X D2 n ω (θb i n ω) i j with hAdef
  have hAm : ∀ n ω, mvJac (gm_sampleDeriv X D2 n ω) θ₀ (θh n ω) (s n ω) = A n ω := by
    intro n ω
    rfl
  have hA : PlimMat P A (Ψ θ₀) := footnote_11_rows (ball_mem_nhds θ₀ hr) hu hΨc
    fun i => mv_consistent hcons fun n ω => mv_dist_le (hs01 n ω i)
  set U : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) with hUdef
  set c : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω => WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X sc n ω θ₀) with hcdef
  have hgood : Tendsto (fun n => P {ω | mulVecE (A n ω) (U n ω) ≠
      -mulVecE ((fun _ _ => (1 : Matrix (Fin p) (Fin p) ℝ)) n ω) (c n ω)}) atTop (𝓝 0) := by
    have hc := (tendstoInMeasure_iff_dist.1 hcons) r hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    have hb : θh n ω ∈ ball θ₀ r := mem_ball.2 (not_le.1 hlt)
    apply hω
    have hfoc := eq_7_3_4 (Dm := Dm) (fun x => hd1 x _ hb) (Filter.mem_of_superset
      (isOpen_ball.mem_nhds hb) hball) ((hθh n ω).2)
    have hexp := hsexp n ω hb
    rw [hfoc, hAm] at hexp
    have hmv : (A n ω).mulVec (θh n ω - θ₀) = -gm_sampleMoment X sc n ω θ₀ := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hexp.symm
    simp only [hUdef, hcdef, mulVecE, WithLp.ofLp_toLp, Matrix.mulVec_smul, hmv,
      smul_neg]
    simp [Matrix.one_mulVec]
  have hB := an_plimMat_const (P := P) (1 : Matrix (Fin p) (Fin p) ℝ)
  have hUm : ∀ n, AEMeasurable (U n) P := fun n =>
    ((PiLp.continuous_toLp 2 _).measurable.comp
      (((hθm n).sub measurable_const).const_smul (Real.sqrt (n : ℝ)))).aemeasurable
  have h1 := an_taylor hclt hA hΨ hB hgood
  have h2 := an_limit hclt hA hΨ hB hgood hUm
  rw [Matrix.mul_one] at h1 h2
  exact ⟨h1, h2, an_law hS hZ _⟩

/-- Hayashi, (7.3.10), p. 472: for a symmetric `Ψ` (a Hessian, by the symmetry of second
derivatives) the sandwich `Ψ⁻¹ΣΨ⁻¹'` of `prop_7_8_unif` is the printed `Ψ⁻¹ΣΨ⁻¹`. -/
theorem prop_7_8_symm {p : ℕ} {Ψ : Matrix (Fin p) (Fin p) ℝ} (hΨ : Ψ.transpose = Ψ)
    (S : Matrix (Fin p) (Fin p) ℝ) : Ψ⁻¹ * S * (Ψ⁻¹).transpose = Ψ⁻¹ * S * Ψ⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hΨ]

/-- Uniform convergence in probability over a set gives it over every subset. -/
theorem an_unif_mono {T F : Type*} [PseudoMetricSpace F] {P : Measure Ω} {Q : ℕ → Ω → T → F}
    {Q₀ : T → F} {N N' : Set T} (hu : UnifTendstoInProb P Q Q₀ N) (hN : N' ⊆ N) :
    UnifTendstoInProb P Q Q₀ N' := fun ε hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hu ε hε) (fun _ => zero_le)
    fun _ => measure_mono fun _ ⟨θ, hθ, h⟩ => ⟨θ, hN hθ, h⟩

/-- Hayashi, p. 472 and condition (4) of Proposition 7.8 (p. 473) (and condition (4) of
Proposition 7.10, p. 480, for a `q × p` Jacobian): with ergodic stationary data, Hessian
(Jacobian) entries `H(w; θ)ᵢⱼ` continuous on a closed ball `B̄(θ₀, ρ)` and measurable in `w`,
and the local dominance condition `|H(w; θ)ᵢⱼ| ≤ d(w)`, `E d(w_t) < ∞` (envelope form of
`E sup_N ‖H(w_t; θ)‖ < ∞`), the sample Hessian converges uniformly in probability to `E H(w_t; θ)`
on the open ball `B(θ₀, ρ)`, and `E H(w_t; θ)` is continuous at `θ₀` (Lemma 7.2). -/
theorem an_hessian_unif {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace E]
    {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t)) (hst : IsStrictlyStationary P X)
    (herg : IsErgodicProc P X) {p q : ℕ} {D2 : E → (Fin p → ℝ) → Fin q → (Fin p → ℝ) →L[ℝ] ℝ}
    {θ₀ : Fin p → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hHc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (D2 x θ) i j) (closedBall θ₀ ρ))
    (hHm : ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, Measurable fun x => gm_jacobian (D2 x θ) i j)
    {d : E → ℝ} (hdi : Integrable (fun ω => d (X 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, |gm_jacobian (D2 x θ) i j| ≤ d x) (i : Fin q)
    (j : Fin p) :
    UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => gm_popJac P X D2 θ i j) (ball θ₀ ρ) ∧
      ContinuousAt (fun θ => gm_popJac P X D2 θ i j) θ₀ := by
  obtain ⟨hu, hc⟩ := lemma_7_2 hX hst herg (isCompact_closedBall θ₀ ρ) (fun x => hHc x i j)
    (fun θ hθ => hHm θ hθ i j) hdi (fun x θ hθ => hdom x θ hθ i j)
  refine ⟨?_, ?_⟩
  · have h := an_unif_mono hu ball_subset_closedBall
    simp only [UnifTendstoInProb, an_sampleJac_eq] at h ⊢
    simpa [gm_popJac] using h
  · have h := hc.continuousAt (closedBall_mem_nhds θ₀ hρ)
    simpa [gm_popJac] using h

/-- **Proposition 7.8** (asymptotic normality of M-estimators; Hayashi, pp. 472–473), as printed:
ergodic stationary `{w_t}`, a measurable M-estimator `θ̂` consistent for `θ₀` (by Proposition 7.3
or 7.4), (1) `θ₀` interior (`B(θ₀, r) ⊆ Θ`), (2) `m(w; θ)` twice differentiable on the ball with
Hessian entries continuous on `B̄(θ₀, ρ)`, `ρ < r`, (3) `√n (1/n) Σ s(w_t; θ₀) →d N(0, Σ)`,
(4) the local dominance condition on the Hessian on `B̄(θ₀, ρ)` (envelope form), and (5)
`E[H(w_t; θ₀)]` nonsingular. Then `√n(θ̂ − θ₀) = −E[H]⁻¹ √n (1/n) Σ s(w_t; θ₀) + o_p` and
`√n(θ̂ − θ₀) →d N(0, E[H]⁻¹ Σ E[H]⁻¹')`. -/
theorem prop_7_8 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace E] {X : ℕ → Ω → E} (hX : ∀ t, Measurable (X t))
    (hst : IsStrictlyStationary P X) (herg : IsErgodicProc P X) {p : ℕ} {Θ : Set (Fin p → ℝ)}
    {m : E → (Fin p → ℝ) → ℝ} {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (mObjective m X) Θ θh) (hθm : ∀ n, Measurable (θh n))
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    {r : ℝ} (hball : ball θ₀ r ⊆ Θ)
    {Dm : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r, HasFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i,
      HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2 x θ i) θ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hHc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (D2 x θ) i j) (closedBall θ₀ ρ))
    (hHm : ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, Measurable fun x => gm_jacobian (D2 x θ) i j)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)) atTop Z
      (fun _ => P) P')
    {d : E → ℝ} (hdi : Integrable (fun ω => d (X 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, |gm_jacobian (D2 x θ) i j| ≤ d x)
    (hΨ : (gm_popJac P X D2 θ₀).det ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) +
      mulVecE (gm_popJac P X D2 θ₀)⁻¹ (WithLp.toLp 2
        (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)))
      atTop 0 ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      (fun ω => -mulVecE (gm_popJac P X D2 θ₀)⁻¹ (Z ω)) (fun _ => P) P' ∧
    HasLaw (fun ω => -mulVecE (gm_popJac P X D2 θ₀)⁻¹ (Z ω))
      (multivariateGaussian 0 ((gm_popJac P X D2 θ₀)⁻¹ * S *
        ((gm_popJac P X D2 θ₀)⁻¹).transpose)) P' := by
  have hsub : ball θ₀ ρ ⊆ ball θ₀ r := ball_subset_ball hρr.le
  have hH := an_hessian_unif hX hst herg hρ hHc hHm hdi hdom
  exact prop_7_8_unif hθh hθm hcons hρ (hsub.trans hball) (fun x θ hθ => hd1 x θ (hsub hθ))
    (fun x θ hθ => hd2 x θ (hsub hθ)) hS hZ hclt (fun i j => (hH i j).1) (fun i j => (hH i j).2)
    hΨ

/-- Hayashi, (7.3.11), p. 474: with `θ̂ →p θ₀`, condition (4) of Proposition 7.8 (here in its
uniform form) and a consistent `Σ̂`, the sandwich estimator
`{(1/n) Σ H(w_t; θ̂)}⁻¹ Σ̂ {(1/n) Σ H(w_t; θ̂)}⁻¹` is consistent for `Ψ⁻¹ΣΨ⁻¹`. -/
theorem eq_7_3_11 {P : Measure Ω} {X : ℕ → Ω → E} {p : ℕ} {θh : ℕ → Ω → (Fin p → ℝ)}
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hr : 0 < r)
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    {Ψ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => Ψ θ i j) (ball θ₀ r))
    (hΨc : ∀ i j, ContinuousAt (fun θ => Ψ θ i j) θ₀) (hΨ : (Ψ θ₀).det ≠ 0)
    {Sh : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hSh : PlimMat P Sh S) :
    PlimMat P (fun n ω => (gm_sampleJac X D2 n ω (θh n ω))⁻¹ * Sh n ω *
      (gm_sampleJac X D2 n ω (θh n ω))⁻¹) ((Ψ θ₀)⁻¹ * S * (Ψ θ₀)⁻¹) := by
  have hH := footnote_11_mat (ball_mem_nhds θ₀ hr) hu hΨc hcons
  have hinv := cmt_plimMat_inv hH hΨ
  exact cmt_plimMat_mul (cmt_plimMat_mul hinv hSh) hinv

end Econometrics.ExtremumEstimators
