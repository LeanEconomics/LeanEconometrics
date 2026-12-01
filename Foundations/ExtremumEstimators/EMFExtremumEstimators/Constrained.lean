/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFExtremumEstimators.Trinity
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The constrained estimator, the LM and LR statistics and the trinity (Hayashi §7.4,
pp. 488–495)

* `eq_7_4_4`: consistency of the constrained extremum estimator `θ̃` (7.4.4), which maximises
  `Qₙ` over `Θ ∩ {a = 0}` (Hayashi cites Newey–McFadden Theorem 9.1 and Gallant–White).
* `eq_7_4_15`: the Lagrange first-order conditions (7.4.15) `∂Qₙ(θ̃)/∂θ + A(θ̃)'γₙ = 0` at an
  interior constrained maximiser with `A(θ̃)` of full row rank (Mathlib's Lagrange multiplier
  theorem).
* `trin_taylor2`: the second-order mean value expansion (Review Question 7.4.6) along a segment
  (by Rolle's theorem twice).
* `prop_7_11_a`: **Proposition 7.11 (a)** for M-estimators: under the null, with (D), `θ̃` is
  consistent and `√n(θ̃ − θ₀) = (Σ⁻¹ − Σ⁻¹A₀'V⁻¹A₀Σ⁻¹)dₙ + o_p`, `√nγₙ = −V⁻¹A₀Σ⁻¹dₙ + o_p`
  ((7.4.21)–(7.4.22); `V = A₀Σ⁻¹A₀'`), from the bordered system (7.4.20) solved with the
  partitioned inverse (`trin_bordered`), via the engine `an_taylor` on `ℝ^{p+r}`.
* `eq_7_4_25` (LM), `eq_7_4_30` (LR), and **Proposition 7.11 (b), (c)** (`prop_7_11`): each of the
  Wald, LM and LR statistics of Table 7.2 is `q*(dₙ) + o_p`, so their differences vanish in
  probability and all converge in distribution to `χ²(r)`.
-/

namespace Econometrics.ExtremumEstimators

open MeasureTheory ProbabilityTheory Filter Topology Metric
open Miao.StructuralEstimation Econometrics.Asymptotics Econometrics.SamplingDistributions
open scoped ENNReal

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-! ### Consistency and the first-order conditions of the constrained estimator -/

/-- Hayashi, (7.4.4), p. 488 (cited there to Newey–McFadden, Theorem 9.1): the constrained
extremum estimator `θ̃`, maximising `Qₙ(θ)` over `Θ ∩ {a(θ) = 0}`, is consistent when `Qₙ → Q₀`
uniformly in probability over `Θ` and `θ₀` (which satisfies `a(θ₀) = 0` under the null) is a
well-separated maximum of `Q₀` on `Θ`: the limit constrained problem is solved by `θ₀`. -/
theorem eq_7_4_4 {T : Type*} [MetricSpace T] {P : Measure Ω} {Q : ℕ → Ω → T → ℝ}
    {Q₀ : T → ℝ} {Θ : Set T} {θ₀ : T} {r : ℕ} {a : T → Fin r → ℝ}
    (hunif : UnifTendstoInProb P Q Q₀ Θ) (hsep : IsWellSeparatedMax Q₀ Θ θ₀) (hnull : a θ₀ = 0)
    {θt : ℕ → Ω → T} (hθt : IsExtremumEstimator Q (Θ ∩ {θ | a θ = 0}) θt) :
    TendstoInMeasure P θt atTop (fun _ => θ₀) := by
  refine theorem_22_1_max (an_unif_mono hunif Set.inter_subset_left) ?_ hθt
  obtain ⟨hθ₀, hsep⟩ := hsep
  exact ⟨⟨hθ₀, hnull⟩, fun ε hε => (hsep ε hε).imp fun η ⟨hη, h⟩ =>
    ⟨hη, fun θ hθ hd => h θ hθ.1 hd⟩⟩

/-- Full row rank of `A` (`A'` injective) makes `AA'` nonsingular. -/
theorem trin_det_mul_transpose {p r : ℕ} {A : Matrix (Fin r) (Fin p) ℝ}
    (hA : Function.Injective A.transpose.mulVec) : (A * A.transpose).det ≠ 0 := by
  have h := (trin_V (S := 1) Matrix.PosDef.one hA).1
  simp only [inv_one, Matrix.mul_one] at h
  exact h.det_pos.ne'

/-- Hayashi, (7.4.15), p. 491 (the first-order conditions of the constrained problem (7.4.4)):
if `θ̃` maximises `Q` over `Θ ∩ {a = 0}`, `θ̃` is interior to `Θ`, `Q` and the constraints are
strictly differentiable at `θ̃` and `A(θ̃) = ∂a(θ̃)/∂θ'` has full row rank (`det A(θ̃)A(θ̃)' ≠ 0`),
then there is a Lagrange multiplier `γ ∈ ℝ^r` with `∂Q(θ̃)/∂θ + A(θ̃)'γ = 0`. -/
theorem eq_7_4_15 {p r : ℕ} {Q : (Fin p → ℝ) → ℝ} {DQ : (Fin p → ℝ) →L[ℝ] ℝ}
    {a : (Fin p → ℝ) → Fin r → ℝ} {Da : Fin r → (Fin p → ℝ) →L[ℝ] ℝ} {Θ : Set (Fin p → ℝ)}
    {θt : Fin p → ℝ} (hmax : IsMaxOn Q (Θ ∩ {θ | a θ = 0}) θt) (ha : a θt = 0)
    (hint : Θ ∈ 𝓝 θt) (hQ : HasStrictFDerivAt Q DQ θt)
    (hda : ∀ i, HasStrictFDerivAt (fun θ => a θ i) (Da i) θt)
    (hrank : (gm_jacobian Da * (gm_jacobian Da).transpose).det ≠ 0) :
    ∃ γ : Fin r → ℝ, ∀ j, DQ (Pi.single j 1) + ∑ i, γ i * gm_jacobian Da i j = 0 := by
  have hextr : IsLocalExtrOn Q {θ | ∀ i, a θ i = a θt i} θt := by
    refine Or.inr ?_
    refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hint) fun θ ⟨hθs, hθΘ⟩ => ?_
    have hθa : a θ = 0 := funext fun i => by rw [hθs i, ha]
    exact hmax ⟨hθΘ, hθa⟩
  obtain ⟨Λ, Λ₀, hne, hsum⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt hda hQ
  have hrow : ∀ j, ∑ i, Λ i * gm_jacobian Da i j + Λ₀ * DQ (Pi.single j 1) = 0 := fun j => by
    have := congrArg (fun L : (Fin p → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) hsum
    simpa [gm_jacobian] using this
  have hΛ₀ : Λ₀ ≠ 0 := by
    intro h0
    apply hne
    have hAt : (gm_jacobian Da).transpose.mulVec Λ = 0 := funext fun j => by
      have := hrow j
      rw [h0, zero_mul, add_zero] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    have hAA : (gm_jacobian Da * (gm_jacobian Da).transpose).mulVec Λ = 0 := by
      rw [← Matrix.mulVec_mulVec, hAt, Matrix.mulVec_zero]
    have hΛ : Λ = 0 := by
      have hu : IsUnit (gm_jacobian Da * (gm_jacobian Da).transpose) :=
        (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hrank)
      exact (Matrix.mulVec_injective_iff_isUnit.2 hu) (hAA.trans (Matrix.mulVec_zero _).symm)
    rw [hΛ, h0]
    rfl
  refine ⟨Λ₀⁻¹ • Λ, fun j => ?_⟩
  have h := hrow j
  have e : DQ (Pi.single j 1) + ∑ i, (Λ₀⁻¹ • Λ) i * gm_jacobian Da i j =
      Λ₀⁻¹ * (∑ i, Λ i * gm_jacobian Da i j + Λ₀ * DQ (Pi.single j 1)) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum, ← mul_assoc Λ₀⁻¹ Λ₀, inv_mul_cancel₀ hΛ₀, one_mul, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, h, mul_zero]

/-! ### The second-order mean value expansion -/

/-- Hayashi, Review Question 7.4.6 (p. 496, "take for granted the second-order mean value
expansion"), proved: if `f` is twice differentiable on a convex set containing `x` and `y`
(gradient `Df`, Hessian rows `D2`), then for some `t ∈ [0, 1]`
`f(y) = f(x) + Df(x)(y − x) + ½ (y − x)'H(x + t(y − x))(y − x)`. -/
theorem trin_taylor2 {p : ℕ} {f : (Fin p → ℝ) → ℝ} {Df : (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2 : (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ} {C : Set (Fin p → ℝ)} (hC : Convex ℝ C)
    (hd1 : ∀ θ ∈ C, HasFDerivAt f (Df θ) θ)
    (hd2 : ∀ θ ∈ C, ∀ i, HasFDerivAt (fun θ' => Df θ' (Pi.single i 1)) (D2 θ i) θ)
    {x y : Fin p → ℝ} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, f y = f x + Df x (y - x) +
      (1 / 2) * ((y - x) ⬝ᵥ (gm_jacobian (D2 (x + t • (y - x)))).mulVec (y - x)) := by
  set v := y - x with hv
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • v ∈ C := fun s hs => by
    have := hC.add_smul_sub_mem hx hy hs
    simpa [hv] using this
  have hl : ∀ s : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  set g : ℝ → ℝ := fun s => f (x + s • v) with hgdef
  set g1 : ℝ → ℝ := fun s => Df (x + s • v) v with hg1def
  set g2 : ℝ → ℝ := fun s => v ⬝ᵥ (gm_jacobian (D2 (x + s • v))).mulVec v with hg2def
  have hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g1 s) s := fun s hs =>
    (hd1 _ (hmem s hs)).comp_hasDerivAt_of_eq s (hl s) rfl
  have hg1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g1 (g2 s) s := by
    intro s hs
    have hsum : g1 = fun t => ∑ i, Df (x + t • v) (Pi.single i 1) * v i := by
      funext t
      exact gm_clm_apply_eq_sum _ _
    rw [hsum]
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((hd2 _ (hmem s hs) i).comp_hasDerivAt_of_eq s (hl s) rfl).mul_const (v i)
    refine h.congr_deriv ?_
    rw [hg2def]
    simp only [dotProduct, Matrix.mulVec, gm_jacobian, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gm_clm_apply_eq_sum (D2 (x + s • v) i) v, mul_comm]
  -- Rolle on `φ(s) = g(s) − g(0) − s g'(0) − s² K`
  set K := g 1 - g 0 - g1 0 with hK
  set φ : ℝ → ℝ := fun s => g s - g 0 - s * g1 0 - s ^ 2 * K with hφdef
  have hφ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (g1 s - g1 0 - 2 * s * K) s := by
    intro s hs
    have h := (((hg s hs).sub_const (g 0)).sub ((hasDerivAt_id s).mul_const (g1 0))).sub
      ((hasDerivAt_pow 2 s).mul_const K)
    convert h using 1
    · funext t
      simp [hφdef]
    · simp
  obtain ⟨s₁, hs₁, hs₁eq⟩ := exists_hasDerivAt_eq_slope φ
    (fun s => g1 s - g1 0 - 2 * s * K) zero_lt_one
    (fun s hs => (hφ s hs).continuousAt.continuousWithinAt)
    (fun s hs => hφ s (Set.Ioo_subset_Icc_self hs))
  have hφ1 : φ 1 = 0 := by simp [hφdef, hK]
  have hφ0 : φ 0 = 0 := by simp [hφdef]
  rw [hφ1, hφ0, sub_zero, zero_div] at hs₁eq
  have hIcc : Set.Icc 0 s₁ ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc le_rfl hs₁.2.le
  obtain ⟨s₂, hs₂, hs₂eq⟩ := exists_hasDerivAt_eq_slope g1 g2 hs₁.1
    (fun s hs => (hg1 s (hIcc hs)).continuousAt.continuousWithinAt)
    (fun s hs => hg1 s (hIcc (Set.Ioo_subset_Icc_self hs)))
  have hs₁0 : s₁ ≠ 0 := hs₁.1.ne'
  have hK2 : K = (1 / 2) * g2 s₂ := by
    rw [hs₂eq, sub_zero]
    field_simp
    linarith
  refine ⟨s₂, ⟨hs₂.1.le, (hs₂.2.trans hs₁.2).le⟩, ?_⟩
  have hg0 : g 0 = f x := by simp [hgdef]
  have hg1' : g 1 = f y := by simp [hgdef, hv]
  have hg10 : g1 0 = Df x v := by simp [hg1def]
  rw [← hg0, ← hg1', ← hg10]
  have : g 1 = g 0 + g1 0 + K := by rw [hK]; ring
  rw [this, hK2]

/-! ### The bordered system (7.4.20) -/

/-- Element-by-element plims of the four blocks give the plim of the block matrix. -/
theorem trin_plim_fromBlocks {l m n o : Type*} {P : Measure Ω} {A : ℕ → Ω → Matrix n l ℝ}
    {B : ℕ → Ω → Matrix n m ℝ} {C : ℕ → Ω → Matrix o l ℝ} {D : ℕ → Ω → Matrix o m ℝ}
    {A₀ : Matrix n l ℝ} {B₀ : Matrix n m ℝ} {C₀ : Matrix o l ℝ} {D₀ : Matrix o m ℝ}
    (hA : PlimMat P A A₀) (hB : PlimMat P B B₀) (hC : PlimMat P C C₀) (hD : PlimMat P D D₀) :
    PlimMat P (fun n ω => Matrix.fromBlocks (A n ω) (B n ω) (C n ω) (D n ω))
      (Matrix.fromBlocks A₀ B₀ C₀ D₀) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

/-- Hayashi, (7.4.20)–(7.4.21), p. 492, under (D) (`Ψ = −Σ`): the bordered matrix
`[[−Σ, A₀'], [A₀, 0]]` is nonsingular when `Σ > 0` and `A₀` has full row rank, and by the
partitioned inverse its inverse times `[I; 0]` is `[[−Σ⁻¹ + Σ⁻¹A₀'V⁻¹A₀Σ⁻¹], [V⁻¹A₀Σ⁻¹]]`,
`V = A₀Σ⁻¹A₀'`. -/
theorem trin_bordered {p r : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {A₀ : Matrix (Fin r) (Fin p) ℝ} (hrank : Function.Injective A₀.transpose.mulVec) :
    (Matrix.fromBlocks (-S) A₀.transpose A₀ 0).det ≠ 0 ∧
    (Matrix.fromBlocks (-S) A₀.transpose A₀ 0)⁻¹ *
        Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin r) (Fin p) ℝ) =
      Matrix.fromRows (-S⁻¹ + S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹)
        ((A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹) := by
  obtain ⟨hV, -⟩ := trin_V hS hrank
  have hSd : S.det ≠ 0 := hS.det_pos.ne'
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hSd
  have hVu : IsUnit (A₀ * S⁻¹ * A₀.transpose).det := isUnit_iff_ne_zero.2 hV.det_pos.ne'
  have hnS : IsUnit (-S).det := by
    rw [Matrix.det_neg]
    exact (IsUnit.pow _ (isUnit_iff_ne_zero.2 (by norm_num))).mul hSu
  have hdet : (Matrix.fromBlocks (-S) A₀.transpose A₀ 0).det ≠ 0 := by
    let _inst := Matrix.invertibleOfIsUnitDet (-S) hnS
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, cml_inv_neg hSd]
    simp only [Matrix.mul_neg, Matrix.neg_mul, zero_sub, neg_neg]
    exact mul_ne_zero hnS.ne_zero hV.det_pos.ne'
  refine ⟨hdet, ?_⟩
  have hmul : Matrix.fromBlocks (-S) A₀.transpose A₀ 0 *
      Matrix.fromRows (-S⁻¹ + S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹)
        ((A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹) =
      Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin r) (Fin p) ℝ) := by
    rw [Matrix.fromBlocks_mul_fromRows]
    congr 1
    · simp only [Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hSu, Matrix.one_mul]
      abel
    · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.zero_mul, add_zero, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hVu, Matrix.one_mul]
      abel
  rw [← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
    Matrix.one_mul]

/-- The bordered system (7.4.20) in coordinates: from the expanded first-order conditions
`H̄δ + A'γ = −s₀` and the expanded constraint `Āδ = 0`, the stacked vector `c(δ, γ)` solves
`[[H̄, A'], [Ā, 0]] c(δ, γ) = −[I; 0] c s₀`. -/
theorem trin_border_eq {p r : ℕ} {Hb : Matrix (Fin p) (Fin p) ℝ}
    {At Ab : Matrix (Fin r) (Fin p) ℝ} {δ s₀ : Fin p → ℝ} {γ : Fin r → ℝ} (c : ℝ)
    (h1 : Hb.mulVec δ + At.transpose.mulVec γ = -s₀) (h2 : Ab.mulVec δ = 0) :
    mulVecE (Matrix.fromBlocks Hb At.transpose Ab 0)
        (WithLp.toLp 2 (Sum.elim (c • δ) (c • γ))) =
      -mulVecE (Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin r) (Fin p) ℝ))
        (WithLp.toLp 2 (c • s₀)) := by
  unfold mulVecE
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec,
    ← WithLp.toLp_neg]
  congr 1
  funext i
  rcases i with i | i
  · simp only [Sum.elim_inl, Pi.neg_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.mulVec_smul, Matrix.one_mulVec]
    rw [← smul_add, h1]
    simp
  · simp only [Sum.elim_inr, Pi.neg_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.mulVec_smul, h2]
    simp

/-- The first block of a stacked vector. -/
theorem trin_proj1 {p r : ℕ} (u : Fin p → ℝ) (v : Fin r → ℝ) :
    mulVecE (Matrix.fromCols (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin p) (Fin r) ℝ))
      (WithLp.toLp 2 (Sum.elim u v)) = WithLp.toLp 2 u := by
  simp [mulVecE]

/-- The second block of a stacked vector. -/
theorem trin_proj2 {p r : ℕ} (u : Fin p → ℝ) (v : Fin r → ℝ) :
    mulVecE (Matrix.fromCols (0 : Matrix (Fin r) (Fin p) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ))
      (WithLp.toLp 2 (Sum.elim u v)) = WithLp.toLp 2 v := by
  simp [mulVecE]

/-- **Proposition 7.11 (a)** (Hayashi, p. 494; the constrained estimator (7.4.4) is consistent,
`eq_7_4_4`, and asymptotically normal), for M-estimators under the null and (D). Let `θ̃`
maximise `Qₙ = (1/n) Σ m(w_t; θ)` over `Θ ∩ {a = 0}`, consistent for `θ₀`, with
`B(θ₀, r₀) ⊆ Θ`; `m(w; ·)` strictly differentiable with Hessian rows `D2` on the ball, the sample
Hessian converging uniformly in probability on the ball to `Ψ(θ)` continuous at `θ₀`,
`Ψ(θ₀) = −Σ` ((D)), `dₙ = √n (1/n) Σ s(w_t; θ₀) →d Z`; `a` strictly differentiable near `θ₀` with
Jacobian continuous at `θ₀`, `a(θ₀) = 0` and `A₀` of full row rank. Then there are Lagrange
multipliers `γₙ` satisfying the first-order conditions (7.4.15) with probability approaching one,
and (7.4.21)–(7.4.22):
`√n(θ̃ − θ₀) = (Σ⁻¹ − Σ⁻¹A₀'V⁻¹A₀Σ⁻¹)dₙ + o_p` and `√nγₙ = −V⁻¹A₀Σ⁻¹dₙ + o_p`, `V = A₀Σ⁻¹A₀'`. -/
theorem prop_7_11_a {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {p r : ℕ} {Θ : Set (Fin p → ℝ)}
    {m : E → (Fin p → ℝ) → ℝ} {a : (Fin p → ℝ) → Fin r → ℝ} {θt : ℕ → Ω → (Fin p → ℝ)}
    (hθt : IsExtremumEstimator (mObjective m X) (Θ ∩ {θ | a θ = 0}) θt)
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θt atTop (fun _ => θ₀))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball θ₀ r₀ ⊆ Θ)
    {Dm : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r₀, HasStrictFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r₀, ∀ i,
      HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2 x θ i) θ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)) atTop Z
      (fun _ => P) P')
    {Ψ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => Ψ θ i j) (ball θ₀ r₀))
    (hΨc : ∀ i j, ContinuousAt (fun θ => Ψ θ i j) θ₀) (hD : Ψ θ₀ = -S)
    (hnull : a θ₀ = 0) {Da : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ}
    (hda : ∀ θ ∈ ball θ₀ r₀, ∀ i, HasStrictFDerivAt (fun θ' => a θ' i) (Da θ i) θ)
    (hAc : ∀ i j, ContinuousAt (fun θ => gm_jacobian (Da θ) i j) θ₀)
    (hrank : Function.Injective (gm_jacobian (Da θ₀)).transpose.mulVec) :
    ∃ γ : ℕ → Ω → Fin r → ℝ,
      Tendsto (fun n => P {ω | gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω
        (θt n ω) + (gm_jacobian (Da (θt n ω))).transpose.mulVec (γ n ω) ≠ 0}) atTop (𝓝 0) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θt n ω - θ₀)) -
        mulVecE (S⁻¹ - S⁻¹ * (gm_jacobian (Da θ₀)).transpose * (gm_jacobian (Da θ₀) * S⁻¹ *
          (gm_jacobian (Da θ₀)).transpose)⁻¹ * gm_jacobian (Da θ₀) * S⁻¹)
          (WithLp.toLp 2 (Real.sqrt n •
            gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀))) atTop 0 ∧
      TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • γ n ω) +
        mulVecE ((gm_jacobian (Da θ₀) * S⁻¹ * (gm_jacobian (Da θ₀)).transpose)⁻¹ *
          gm_jacobian (Da θ₀) * S⁻¹)
          (WithLp.toLp 2 (Real.sqrt n •
            gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀))) atTop 0 := by
  classical
  set sc : E → (Fin p → ℝ) → Fin p → ℝ := fun x θ i => Dm x θ (Pi.single i 1) with hscdef
  set A₀ := gm_jacobian (Da θ₀) with hA₀
  -- the good event: `θ̃` interior and `A(θ̃)` of full row rank
  have hsx : ∀ n ω, ∃ (s1 : Fin p → ℝ) (s2 : Fin r → ℝ) (γ : Fin r → ℝ),
      (∀ i, s1 i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, s2 i ∈ Set.Icc (0 : ℝ) 1) ∧
      (θt n ω ∈ ball θ₀ r₀ → (gm_jacobian (Da (θt n ω)) *
          (gm_jacobian (Da (θt n ω))).transpose).det ≠ 0 →
        gm_sampleMoment X sc n ω (θt n ω) = gm_sampleMoment X sc n ω θ₀ +
          (mvJac (gm_sampleDeriv X D2 n ω) θ₀ (θt n ω) s1).mulVec (θt n ω - θ₀) ∧
        a (θt n ω) = a θ₀ + (mvJac Da θ₀ (θt n ω) s2).mulVec (θt n ω - θ₀) ∧
        gm_sampleMoment X sc n ω (θt n ω) +
          (gm_jacobian (Da (θt n ω))).transpose.mulVec γ = 0) := by
    intro n ω
    by_cases hb : θt n ω ∈ ball θ₀ r₀
    · by_cases hdet : (gm_jacobian (Da (θt n ω)) * (gm_jacobian (Da (θt n ω))).transpose).det
          ≠ 0
      · obtain ⟨s1, hs1, he1⟩ := eq_7_3_5 (h := gm_sampleMoment X sc n ω)
          (Dh := gm_sampleDeriv X D2 n ω) (fun θ hθ i =>
            gm_hasFDerivAt_sampleMoment (fun x i' => hd2 x θ hθ i') n ω i) hb
        obtain ⟨s2, hs2, he2⟩ := eq_7_3_5 (h := a) (Dh := Da)
          (fun θ hθ i => (hda θ hθ i).hasFDerivAt) hb
        have hQ : HasStrictFDerivAt (mObjective m X n ω)
            ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, Dm (X t ω) (θt n ω)) (θt n ω) := by
          have h := (HasStrictFDerivAt.fun_sum (u := Finset.range n)
            fun t _ => hd1 (X t ω) _ hb).const_mul ((n : ℝ)⁻¹)
          exact h
        obtain ⟨γ, hγ⟩ := eq_7_4_15 ((hθt n ω).2) ((hθt n ω).1.2)
          (Filter.mem_of_superset (isOpen_ball.mem_nhds hb) hball) hQ
          (fun i => hda _ hb i) hdet
        refine ⟨s1, s2, γ, hs1, hs2, fun _ _ => ⟨he1, he2, funext fun j => ?_⟩⟩
        have := hγ j
        simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul] at this
        simp only [Pi.add_apply, Pi.zero_apply, gm_sampleMoment, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, hscdef]
        rw [← this]
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · exact ⟨0, 0, 0, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => ⟨le_rfl, zero_le_one⟩,
          fun _ h => absurd h hdet⟩
    · exact ⟨0, 0, 0, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => ⟨le_rfl, zero_le_one⟩,
        fun h => absurd h hb⟩
  choose s1 s2 γ hs1 hs2 hgood using hsx
  set At : ℕ → Ω → Matrix (Fin r) (Fin p) ℝ := fun n ω => gm_jacobian (Da (θt n ω)) with hAtdef
  set Hb : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω => mvJac (gm_sampleDeriv X D2 n ω) θ₀ (θt n ω) (s1 n ω) with hHbdef
  set Ab : ℕ → Ω → Matrix (Fin r) (Fin p) ℝ := fun n ω => mvJac Da θ₀ (θt n ω) (s2 n ω)
    with hAbdef
  -- plims of the blocks
  have hHb : PlimMat P Hb (-S) := by
    have h := footnote_11_rows (ball_mem_nhds θ₀ hr₀) hu hΨc
      (θb := fun i n ω => θ₀ + s1 n ω i • (θt n ω - θ₀))
      (fun i => mv_consistent hcons fun n ω => mv_dist_le (hs1 n ω i))
    rw [hD] at h
    exact h
  have hAt := trin_jac_plim hcons hAc
  have hAtt := cmt_plimMat_comp hAt (g := Matrix.transpose)
    (Continuous.matrix_transpose continuous_id).continuousAt
  have hAb : PlimMat P Ab A₀ := by
    have h := footnote_11_rows (H := fun _ _ θ => gm_jacobian (Da θ)) (ball_mem_nhds θ₀ hr₀)
      (fun i j => trin_unif_self (fun θ => gm_jacobian (Da θ) i j) _) hAc
      (θb := fun i n ω => θ₀ + s2 n ω i • (θt n ω - θ₀))
      (fun i => mv_consistent hcons fun n ω => mv_dist_le (hs2 n ω i))
    exact h
  have hM := trin_plim_fromBlocks hHb hAtt hAb (an_plimMat_const (P := P) 0)
  obtain ⟨hdet, hinv⟩ := trin_bordered hS hrank
  -- the good event has probability approaching one
  have hAA : Tendsto (fun n => P {ω | (At n ω * (At n ω).transpose).det = 0}) atTop (𝓝 0) :=
    an_det_eq_zero (cmt_plimMat_mul hAt hAtt) (trin_det_mul_transpose hrank)
  have hball' := (tendstoInMeasure_iff_dist.1 hcons) r₀ hr₀
  have hbad : ∀ n, P {ω | ¬ (θt n ω ∈ ball θ₀ r₀ ∧
      (At n ω * (At n ω).transpose).det ≠ 0)} ≤
      P {ω | r₀ ≤ dist (θt n ω) θ₀} + P {ω | (At n ω * (At n ω).transpose).det = 0} := by
    intro n
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq, not_and_or, not_not, mem_ball, not_lt] at hω
    exact hω
  have hbad0 : Tendsto (fun n => P {ω | ¬ (θt n ω ∈ ball θ₀ r₀ ∧
      (At n ω * (At n ω).transpose).det ≠ 0)}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hball'.add hAA) (fun _ => zero_le) hbad
  set U : ℕ → Ω → EuclideanSpace ℝ (Fin p ⊕ Fin r) := fun n ω =>
    WithLp.toLp 2 (Sum.elim (Real.sqrt n • (θt n ω - θ₀)) (Real.sqrt n • γ n ω)) with hUdef
  set d : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω =>
    WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X sc n ω θ₀) with hddef
  have hgoodU : Tendsto (fun n => P {ω | mulVecE (Matrix.fromBlocks (Hb n ω)
      (At n ω).transpose (Ab n ω) 0) (U n ω) ≠
      -mulVecE ((fun _ _ => Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ)
        (0 : Matrix (Fin r) (Fin p) ℝ)) n ω) (d n ω)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad0
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hG
    apply hω
    obtain ⟨e1, e2, e3⟩ := hgood n ω hG.1 hG.2
    refine trin_border_eq (Real.sqrt n) ?_ ?_
    · rw [e1] at e3
      have : (Hb n ω).mulVec (θt n ω - θ₀) + (At n ω).transpose.mulVec (γ n ω) =
          -gm_sampleMoment X sc n ω θ₀ := by
        rw [eq_neg_iff_add_eq_zero, ← e3]
        simp only [hHbdef, hAtdef]
        abel
      exact this
    · rw [hnull, zero_add, (hθt n ω).1.2] at e2
      exact e2.symm
  have h1 := an_taylor hclt hM hdet (an_plimMat_const (P := P) _) hgoodU
  rw [hinv] at h1
  refine ⟨γ, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad0
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hG
    exact hω (hgood n ω hG.1 hG.2).2.2
  · have h2 := trin_isop_mulVecE (an_plimMat_const (P := P) (Matrix.fromCols
      (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin p) (Fin r) ℝ))) h1
    refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
    have hL : -S⁻¹ + S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹ =
        -(S⁻¹ - S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹) := by abel
    rw [trin_mulVecE_add, trin_proj1, an_mulVecE_mulVecE, Matrix.fromCols_mul_fromRows,
      Matrix.one_mul, Matrix.zero_mul, add_zero, hL, an_neg_mulVecE, ← sub_eq_add_neg]
  · have h2 := trin_isop_mulVecE (an_plimMat_const (P := P) (Matrix.fromCols
      (0 : Matrix (Fin r) (Fin p) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ))) h1
    refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
    rw [trin_mulVecE_add, trin_proj2, an_mulVecE_mulVecE, Matrix.fromCols_mul_fromRows,
      Matrix.one_mul, Matrix.zero_mul, zero_add]

/-! ### The LM and LR statistics -/

/-- `(Mv)'N(Mv) = v'(M'NM)v`. -/
theorem trin_inner_mat {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ)
    (N : Matrix ι ι ℝ) (v : EuclideanSpace ℝ κ) :
    inner ℝ (mulVecE M v) (mulVecE N (mulVecE M v)) =
      v.ofLp ⬝ᵥ (M.transpose * N * M).mulVec v.ofLp := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, mulVecE, WithLp.ofLp_toLp, star_trivial]
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  rw [dotProduct_comm]

/-- The matrix of the common quadratic form: `q*(v) = v'Tv` with `T = Σ⁻¹A₀'V⁻¹A₀Σ⁻¹`. -/
theorem trin_trinQ_eq {p r : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hSt : S.transpose = S)
    (A₀ : Matrix (Fin r) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    trinQ A₀ S v = v.ofLp ⬝ᵥ (S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹).mulVec
      v.ofLp := by
  rw [trinQ, trin_inner_mat, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSt]
  simp only [Matrix.mul_assoc]

/-- The algebra behind (7.4.24) and (7.4.30): with `V = A₀Σ⁻¹A₀'` and
`T = Σ⁻¹A₀'V⁻¹A₀Σ⁻¹`, `T'ΣT = T` and `(ΣT)'Σ⁻¹(ΣT) = T`. -/
theorem trin_T_alg {p r : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {A₀ : Matrix (Fin r) (Fin p) ℝ} (hrank : Function.Injective A₀.transpose.mulVec) :
    (S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹).transpose * S *
        (S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹) =
      S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹ ∧
    (A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹).transpose * S⁻¹ *
        (A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹) =
      S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹ := by
  obtain ⟨hV, -⟩ := trin_V hS hrank
  have hSu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
  have hVu : IsUnit (A₀ * S⁻¹ * A₀.transpose).det := isUnit_iff_ne_zero.2 hV.det_pos.ne'
  have hSt : S.transpose = S := by
    have h := hS.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hVt : (A₀ * S⁻¹ * A₀.transpose).transpose = A₀ * S⁻¹ * A₀.transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hSt, Matrix.mul_assoc]
  set V := A₀ * S⁻¹ * A₀.transpose with hVdef
  have hVi : V⁻¹.transpose = V⁻¹ := by rw [Matrix.transpose_nonsing_inv, hVt]
  have hSi : S⁻¹.transpose = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
  have hVV : A₀ * S⁻¹ * A₀.transpose * V⁻¹ = 1 := Matrix.mul_nonsing_inv _ hVu
  have hSS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hSu
  constructor
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hVi, hSi]
    calc S⁻¹ * (A₀.transpose * (V⁻¹ * (A₀ * S⁻¹))) * S * (S⁻¹ * A₀.transpose * V⁻¹ * A₀ * S⁻¹)
        = S⁻¹ * A₀.transpose * V⁻¹ * (A₀ * (S⁻¹ * S) * S⁻¹ * A₀.transpose * V⁻¹) * A₀ * S⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSS, Matrix.mul_one, hVV, Matrix.mul_one]
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hVi, hSi]
    calc S⁻¹ * (A₀.transpose * (V⁻¹ * A₀)) * S⁻¹ * (A₀.transpose * V⁻¹ * A₀ * S⁻¹)
        = S⁻¹ * A₀.transpose * V⁻¹ * (A₀ * S⁻¹ * A₀.transpose * V⁻¹) * A₀ * S⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVV, Matrix.mul_one]

/-- Hayashi, (7.4.23)–(7.4.25), pp. 492–493 (the LM statistic of Table 7.2, score form): given
Lagrange multipliers satisfying the first-order conditions (7.4.15) with probability approaching
one and the expansion (7.4.22) `√nγₙ = −V⁻¹A₀Σ⁻¹dₙ + o_p` (both from `prop_7_11_a`), and
`Σ̃ →p Σ`, the statistic `LM = n s̄ₙ(θ̃)'Σ̃⁻¹s̄ₙ(θ̃)` (`s̄ₙ = ∂Qₙ/∂θ`) is `q*(dₙ) + o_p`. -/
theorem eq_7_4_25 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {p r : ℕ} {sc : E → (Fin p → ℝ) → Fin p → ℝ}
    {θt : ℕ → Ω → (Fin p → ℝ)} {θ₀ : Fin p → ℝ}
    (hcons : TendstoInMeasure P θt atTop (fun _ => θ₀)) {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X sc n ω θ₀)) atTop Z (fun _ => P) P')
    {Da : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ}
    (hAc : ∀ i j, ContinuousAt (fun θ => gm_jacobian (Da θ) i j) θ₀)
    (hrank : Function.Injective (gm_jacobian (Da θ₀)).transpose.mulVec)
    {γ : ℕ → Ω → Fin r → ℝ}
    (hfoc : Tendsto (fun n => P {ω | gm_sampleMoment X sc n ω (θt n ω) +
      (gm_jacobian (Da (θt n ω))).transpose.mulVec (γ n ω) ≠ 0}) atTop (𝓝 0))
    (hγ : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • γ n ω) +
      mulVecE ((gm_jacobian (Da θ₀) * S⁻¹ * (gm_jacobian (Da θ₀)).transpose)⁻¹ *
        gm_jacobian (Da θ₀) * S⁻¹) (WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X sc n ω θ₀)))
      atTop 0)
    {St : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} (hSt : PlimMat P St S) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) * (gm_sampleMoment X sc n ω (θt n ω) ⬝ᵥ
      (St n ω)⁻¹.mulVec (gm_sampleMoment X sc n ω (θt n ω))) -
      trinQ (gm_jacobian (Da θ₀)) S (WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X sc n ω θ₀)))
      atTop 0 := by
  set A₀ := gm_jacobian (Da θ₀) with hA₀
  set K₂ := (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹ with hK₂
  set d : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω =>
    WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X sc n ω θ₀) with hddef
  set g : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω => WithLp.toLp 2 (Real.sqrt n • γ n ω)
    with hgdef
  have hSd : S.det ≠ 0 := hS.det_pos.ne'
  have hSt' : S.transpose = S := by
    have h := hS.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hxg : TendstoInDistribution (fun n ω => -mulVecE K₂ (d n ω)) atTop
      (fun ω => -mulVecE K₂ (Z ω)) (fun _ => P) P' :=
    hclt.continuous_comp (g := fun z => -mulVecE K₂ z) (slutsky_continuous_mulVecE _).neg
  have hγ' : TendstoInMeasure P (fun n ω => g n ω - -mulVecE K₂ (d n ω)) atTop 0 :=
    hγ.congr_left fun n => Eventually.of_forall fun ω => by
      beta_reduce
      rw [sub_neg_eq_add]
  have hAt := cmt_plimMat_comp (trin_jac_plim hcons hAc) (g := fun A => -A.transpose)
    (Continuous.matrix_transpose continuous_id).neg.continuousAt
  have h1 := trin_mul_near hxg hγ' hAt
  set xx : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω =>
    mulVecE (A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹) (d n ω) with hxxdef
  have hxx : TendstoInDistribution xx atTop
      (fun ω => mulVecE (A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹) (Z ω))
      (fun _ => P) P' :=
    hclt.continuous_comp (g := mulVecE _) (slutsky_continuous_mulVecE _)
  have hy : TendstoInMeasure P (fun (n : ℕ) ω =>
      WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X sc n ω (θt n ω)) - xx n ω) atTop 0 := by
    refine an_tendstoInMeasure_of_eq h1 ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfoc
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hf
    apply hω
    have hs : gm_sampleMoment X sc n ω (θt n ω) =
        -(gm_jacobian (Da (θt n ω))).transpose.mulVec (γ n ω) := eq_neg_of_add_eq_zero_left hf
    have e2 : mulVecE (-A₀.transpose) (-mulVecE K₂ (d n ω)) = xx n ω := by
      rw [an_neg_mulVecE, an_mulVecE_neg, neg_neg, an_mulVecE_mulVecE, hxxdef, hK₂]
      simp only [Matrix.mul_assoc]
    rw [← e2, hs]
    simp [mulVecE, hgdef, Matrix.neg_mulVec, Matrix.mulVec_smul]
    rfl
  have hM := cmt_plimMat_inv hSt hSd
  have hq := trin_quad hxx hy hM
  refine hq.congr_left fun n => Eventually.of_forall fun ω => ?_
  beta_reduce
  rw [trin_inner_smul, hxxdef, trin_inner_mat, (trin_T_alg hS hrank).2, trin_trinQ_eq hSt']

/-- Points between two consistent estimators are consistent. -/
theorem trin_consistent_between {P : Measure Ω} {p : ℕ} {θ₀ : Fin p → ℝ}
    {θ₁ θ₂ θm : ℕ → Ω → (Fin p → ℝ)} (h₁ : TendstoInMeasure P θ₁ atTop (fun _ => θ₀))
    (h₂ : TendstoInMeasure P θ₂ atTop (fun _ => θ₀))
    (hle : ∀ n ω, dist (θm n ω) θ₀ ≤ dist (θ₁ n ω) θ₀ + dist (θ₂ n ω) θ₀) :
    TendstoInMeasure P θm atTop (fun _ => θ₀) := by
  rw [tendstoInMeasure_iff_dist] at h₁ h₂ ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => P {ω | ε / 2 ≤ dist (θ₁ n ω) θ₀} + P {ω | ε / 2 ≤ dist (θ₂ n ω) θ₀})
    (by simpa using (h₁ _ (half_pos hε)).add (h₂ _ (half_pos hε))) (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hn
  push Not at hn
  linarith [hle n ω]

/-- Hayashi, (7.4.27)–(7.4.30), p. 493 (the LR statistic of Table 7.2) for M-estimators: under
(D) and with both estimators interior with probability approaching one, given the expansions
`√n(θ̂ − θ₀) = Σ⁻¹dₙ + o_p` ((A) with (D)) and `√n(θ̃ − θ₀) = (Σ⁻¹ − T)dₙ + o_p` ((7.4.21);
`T = Σ⁻¹A₀'V⁻¹A₀Σ⁻¹`, `prop_7_11_a`), `LR = 2n(Qₙ(θ̂) − Qₙ(θ̃))` is
`n(θ̂ − θ̃)'Σ(θ̂ − θ̃) + o_p = q*(dₙ) + o_p` (the second-order mean value expansion,
`trin_taylor2`, replaces the Taylor expansion of Review Question 7.4.6). -/
theorem eq_7_4_30 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {p r : ℕ} {Θ : Set (Fin p → ℝ)}
    {m : E → (Fin p → ℝ) → ℝ} {θh θt : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (mObjective m X) Θ θh)
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    (hconst : TendstoInMeasure P θt atTop (fun _ => θ₀))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball θ₀ r₀ ⊆ Θ)
    {Dm : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r₀, HasFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r₀, ∀ i,
      HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2 x θ i) θ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)) atTop Z
      (fun _ => P) P')
    {Ψ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => Ψ θ i j) (ball θ₀ r₀))
    (hΨc : ∀ i j, ContinuousAt (fun θ => Ψ θ i j) θ₀) (hD : Ψ θ₀ = -S)
    {A₀ : Matrix (Fin r) (Fin p) ℝ} (hrank : Function.Injective A₀.transpose.mulVec)
    (hU : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) -
      mulVecE S⁻¹ (WithLp.toLp 2 (Real.sqrt n •
        gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀))) atTop 0)
    (hUt : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θt n ω - θ₀)) -
      mulVecE (S⁻¹ - S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹)
        (WithLp.toLp 2 (Real.sqrt n •
          gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀))) atTop 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => 2 * (n : ℝ) *
      (mObjective m X n ω (θh n ω) - mObjective m X n ω (θt n ω)) - trinQ A₀ S
        (WithLp.toLp 2 (Real.sqrt n •
          gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀))) atTop 0 := by
  classical
  set sc : E → (Fin p → ℝ) → Fin p → ℝ := fun x θ i => Dm x θ (Pi.single i 1) with hscdef
  set T := S⁻¹ * A₀.transpose * (A₀ * S⁻¹ * A₀.transpose)⁻¹ * A₀ * S⁻¹ with hTdef
  set d : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω =>
    WithLp.toLp 2 (Real.sqrt n • gm_sampleMoment X sc n ω θ₀) with hddef
  have hSt : S.transpose = S := by
    have h := hS.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  -- the second-order mean values
  have hsx : ∀ n ω, ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ (θh n ω ∈ ball θ₀ r₀ →
      θt n ω ∈ ball θ₀ r₀ → mObjective m X n ω (θt n ω) = mObjective m X n ω (θh n ω) +
        (1 / 2) * ((θt n ω - θh n ω) ⬝ᵥ (gm_sampleJac X D2 n ω
          (θh n ω + t • (θt n ω - θh n ω))).mulVec (θt n ω - θh n ω))) := by
    intro n ω
    by_cases hb : θh n ω ∈ ball θ₀ r₀ ∧ θt n ω ∈ ball θ₀ r₀
    · have hD1 : ∀ θ ∈ ball θ₀ r₀, HasFDerivAt (mObjective m X n ω)
          ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, Dm (X t ω) θ) θ := fun θ hθ => by
        have h := (HasFDerivAt.fun_sum (u := Finset.range n)
          fun t _ => hd1 (X t ω) θ hθ).const_mul ((n : ℝ)⁻¹)
        exact h
      have hfun : ∀ i, (fun θ' => ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, Dm (X t ω) θ')
          (Pi.single i 1)) = fun θ' => gm_sampleMoment X sc n ω θ' i := fun i => by
        funext θ'
        simp [gm_sampleMoment, hscdef]
      have hD2 : ∀ θ ∈ ball θ₀ r₀, ∀ i, HasFDerivAt (fun θ' => ((n : ℝ)⁻¹ •
          ∑ t ∈ Finset.range n, Dm (X t ω) θ') (Pi.single i 1)) (gm_sampleDeriv X D2 n ω θ i) θ :=
        fun θ hθ i => by
          rw [hfun i]
          exact gm_hasFDerivAt_sampleMoment (fun x i' => hd2 x θ hθ i') n ω i
      obtain ⟨t, ht, heq⟩ := trin_taylor2 (convex_ball θ₀ r₀) hD1 hD2 hb.1 hb.2
      refine ⟨t, ht, fun _ _ => ?_⟩
      have hfoc := eq_7_3_4 (Dm := Dm) (fun x => hd1 x _ hb.1)
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hb.1) hball) ((hθh n ω).2)
      have h0 : ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, Dm (X t ω) (θh n ω)) (θt n ω - θh n ω) = 0 := by
        rw [gm_clm_apply_eq_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have := congrFun hfoc j
        have e := congrFun (hfun j) (θh n ω)
        rw [e, this, Pi.zero_apply, zero_mul]
      rw [heq, h0, add_zero]
      rfl
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
  choose t ht hexp using hsx
  set θm : ℕ → Ω → (Fin p → ℝ) := fun n ω => θh n ω + t n ω • (θt n ω - θh n ω) with hθmdef
  have hθm : TendstoInMeasure P θm atTop (fun _ => θ₀) := by
    refine trin_consistent_between hcons hconst fun n ω => ?_
    have e : θm n ω - θ₀ = (1 - t n ω) • (θh n ω - θ₀) + t n ω • (θt n ω - θ₀) := by
      simp only [hθmdef, smul_sub, sub_smul, one_smul]
      abel
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(ht n ω).2])]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(ht n ω).1])
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht n ω).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (ht n ω).2
  have hH : PlimMat P (fun n ω => -gm_sampleJac X D2 n ω (θm n ω)) S := by
    have h := footnote_11_mat (ball_mem_nhds θ₀ hr₀) hu hΨc hθm
    rw [hD] at h
    have h2 := cmt_plimMat_comp h (g := fun M => -M) continuous_neg.continuousAt
    simpa using h2
  -- the vector `√n(θ̃ − θ̂) = −T dₙ + o_p`
  have hxv : TendstoInDistribution (fun n ω => mulVecE (-T) (d n ω)) atTop
      (fun ω => mulVecE (-T) (Z ω)) (fun _ => P) P' :=
    hclt.continuous_comp (g := mulVecE (-T)) (slutsky_continuous_mulVecE _)
  have hUn : TendstoInMeasure P (fun (n : ℕ) ω => -(WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) -
      mulVecE S⁻¹ (d n ω))) atTop 0 := by
    rw [tendstoInMeasure_iff_dist] at hU ⊢
    intro ε hε
    refine (hU ε hε).congr fun n => ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, dist_zero_right, norm_neg]
    exact Iff.rfl
  have hy : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θt n ω - θh n ω)) -
      mulVecE (-T) (d n ω)) atTop 0 := by
    refine (stochorder_isop_add (E := EuclideanSpace ℝ (Fin p)) hUt hUn).congr_left
      fun n => Eventually.of_forall fun ω => ?_
    beta_reduce
    rw [slutsky_mulVecE_sub, an_neg_mulVecE]
    have e : WithLp.toLp 2 (Real.sqrt n • (θt n ω - θh n ω)) =
        WithLp.toLp 2 (Real.sqrt n • (θt n ω - θ₀)) -
          WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) := by
      rw [← WithLp.toLp_sub, ← smul_sub, sub_sub_sub_cancel_right]
    rw [e]
    abel
  have hq := trin_quad hxv hy hH
  refine an_tendstoInMeasure_of_eq hq ?_
  have hb1 := (tendstoInMeasure_iff_dist.1 hcons) r₀ hr₀
  have hb2 := (tendstoInMeasure_iff_dist.1 hconst) r₀ hr₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => P {ω | r₀ ≤ dist (θh n ω) θ₀} + P {ω | r₀ ≤ dist (θt n ω) θ₀})
    (by simpa using hb1.add hb2) (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hn
  push Not at hn
  apply hω
  rw [hexp n ω (mem_ball.2 hn.1) (mem_ball.2 hn.2), trin_trinQ_eq hSt, trin_inner_mat]
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [(trin_T_alg hS hrank).1, ← trin_inner_smul]
  simp only [hθmdef, Matrix.neg_mulVec, dotProduct_neg]
  ring

/-- **Proposition 7.11** (the trinity; Hayashi, p. 494) for M-estimators (ML in particular),
parts (b) and (c). Under the null (7.4.1)–(7.4.3) (`a` strictly differentiable near `θ₀` with
Jacobian continuous at `θ₀`, `a(θ₀) = 0`, `A₀` of full row rank), with `θ̂` the measurable
unconstrained and `θ̃` the constrained M-estimator, both consistent, `B(θ₀, r₀) ⊆ Θ`, `m(w; ·)`
strictly differentiable with Hessian rows on the ball, the sample Hessian converging uniformly in
probability on the ball to `Ψ(θ)` continuous at `θ₀` with `Ψ(θ₀) = −Σ` (condition (D), the
information matrix equality for ML), `dₙ = √n (1/n) Σ s(w_t; θ₀) →d Z ~ N(0, Σ)`, `Σ > 0`, and
`Σ̂, Σ̃ →p Σ`: the statistics of Table 7.2,
`W = n a(θ̂)'[A(θ̂)Σ̂⁻¹A(θ̂)']⁻¹a(θ̂)`, `LM = n s̄ₙ(θ̃)'Σ̃⁻¹s̄ₙ(θ̃)` and `LR = 2n(Qₙ(θ̂) − Qₙ(θ̃))`,
each equal `q*(dₙ) + o_p` (so their pairwise differences vanish in probability, (c)), and, if
measurable, each converges in distribution to `q*(Z) ~ χ²(r)` ((b)). Part (a) is
`prop_7_11_a` (and `eq_7_4_4`). -/
theorem prop_7_11 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {p r : ℕ} (hr : 0 < r) {Θ : Set (Fin p → ℝ)}
    {m : E → (Fin p → ℝ) → ℝ} {a : (Fin p → ℝ) → Fin r → ℝ} {θh θt : ℕ → Ω → (Fin p → ℝ)}
    (hθh : IsExtremumEstimator (mObjective m X) Θ θh) (hθm : ∀ n, Measurable (θh n))
    (hθt : IsExtremumEstimator (mObjective m X) (Θ ∩ {θ | a θ = 0}) θt)
    {θ₀ : Fin p → ℝ} (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀))
    (hconst : TendstoInMeasure P θt atTop (fun _ => θ₀))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball θ₀ r₀ ⊆ Θ)
    {Dm : E → (Fin p → ℝ) → (Fin p → ℝ) →L[ℝ] ℝ}
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd1 : ∀ x, ∀ θ ∈ ball θ₀ r₀, HasStrictFDerivAt (m x) (Dm x θ) θ)
    (hd2 : ∀ x, ∀ θ ∈ ball θ₀ r₀, ∀ i,
      HasFDerivAt (fun θ' => Dm x θ' (Pi.single i 1)) (D2 x θ i) θ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)) atTop Z
      (fun _ => P) P')
    {Ψ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => Ψ θ i j) (ball θ₀ r₀))
    (hΨc : ∀ i j, ContinuousAt (fun θ => Ψ θ i j) θ₀) (hD : Ψ θ₀ = -S)
    (hnull : a θ₀ = 0) {Da : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ}
    (hda : ∀ θ ∈ ball θ₀ r₀, ∀ i, HasStrictFDerivAt (fun θ' => a θ' i) (Da θ i) θ)
    (hAc : ∀ i j, ContinuousAt (fun θ => gm_jacobian (Da θ) i j) θ₀)
    (hrank : Function.Injective (gm_jacobian (Da θ₀)).transpose.mulVec)
    {Sh St : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} (hSh : PlimMat P Sh S) (hSt : PlimMat P St S) :
    let d : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω => WithLp.toLp 2
      (Real.sqrt n • gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω θ₀)
    let W : ℕ → Ω → ℝ := fun n ω => (n : ℝ) * (a (θh n ω) ⬝ᵥ
      ((gm_jacobian (Da (θh n ω)) * (Sh n ω)⁻¹ * (gm_jacobian (Da (θh n ω))).transpose)⁻¹.mulVec
        (a (θh n ω))))
    let LM : ℕ → Ω → ℝ := fun n ω => (n : ℝ) *
      (gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω (θt n ω) ⬝ᵥ
        (St n ω)⁻¹.mulVec (gm_sampleMoment X (fun x θ i => Dm x θ (Pi.single i 1)) n ω (θt n ω)))
    let LR : ℕ → Ω → ℝ := fun n ω => 2 * (n : ℝ) *
      (mObjective m X n ω (θh n ω) - mObjective m X n ω (θt n ω))
    TendstoInMeasure P (fun n ω => W n ω - trinQ (gm_jacobian (Da θ₀)) S (d n ω)) atTop 0 ∧
    TendstoInMeasure P (fun n ω => LM n ω - trinQ (gm_jacobian (Da θ₀)) S (d n ω)) atTop 0 ∧
    TendstoInMeasure P (fun n ω => LR n ω - trinQ (gm_jacobian (Da θ₀)) S (d n ω)) atTop 0 ∧
    HasLaw (fun ω => trinQ (gm_jacobian (Da θ₀)) S (Z ω)) (chiSq r) P' ∧
    ((∀ n, AEMeasurable (W n) P) → TendstoInDistribution W atTop
      (fun ω => trinQ (gm_jacobian (Da θ₀)) S (Z ω)) (fun _ => P) P') ∧
    ((∀ n, AEMeasurable (LM n) P) → TendstoInDistribution LM atTop
      (fun ω => trinQ (gm_jacobian (Da θ₀)) S (Z ω)) (fun _ => P) P') ∧
    ((∀ n, AEMeasurable (LR n) P) → TendstoInDistribution LR atTop
      (fun ω => trinQ (gm_jacobian (Da θ₀)) S (Z ω)) (fun _ => P) P') := by
  intro d W LM LR
  have hSd : S.det ≠ 0 := hS.det_pos.ne'
  -- (A): the unconstrained Taylor expansion (Proposition 7.8)
  have hΨd : (Ψ θ₀).det ≠ 0 := by
    rw [hD, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hSd
  obtain ⟨hA, -, -⟩ := prop_7_8_unif hθh hθm hcons hr₀ hball
    (fun x θ hθ => (hd1 x θ hθ).hasFDerivAt) hd2 hS.posSemidef hZ hclt hu hΨc hΨd
  have hU : TendstoInMeasure P (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)) -
      mulVecE S⁻¹ (d n ω)) atTop 0 := by
    refine hA.congr_left fun n => Eventually.of_forall fun ω => ?_
    beta_reduce
    rw [hD, cml_inv_neg hSd, an_neg_mulVecE]
    exact (sub_eq_add_neg _ _).symm
  -- (a): the constrained estimator
  obtain ⟨γ, hfoc, hUt, hγ⟩ := prop_7_11_a hθt hconst hr₀ hball hd1 hd2 hS hclt hu hΨc hD hnull
    hda hAc hrank
  have hW := eq_7_4_11 hcons hclt hS hD hA hnull hr₀ (fun θ hθ i => (hda θ hθ i).hasFDerivAt)
    hAc hrank hSh
  have hLM := eq_7_4_25 hconst hS hclt hAc hrank hfoc hγ hSt
  have hLR := eq_7_4_30 hθh hcons hconst hr₀ hball (fun x θ hθ => (hd1 x θ hθ).hasFDerivAt) hd2
    hS hclt hu hΨc hD hrank hU hUt
  have hlaw := (trin_qstar hr hclt hS hZ hrank).2
  exact ⟨hW, hLM, hLR, hlaw, fun hm => (trin_limit hr hclt hS hZ hrank hW hm).1,
    fun hm => (trin_limit hr hclt hS hZ hrank hLM hm).1,
    fun hm => (trin_limit hr hclt hS hZ hrank hLR hm).1⟩

end Econometrics.ExtremumEstimators
