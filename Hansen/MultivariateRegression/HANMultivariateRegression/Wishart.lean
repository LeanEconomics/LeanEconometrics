/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.Wishart
import EMFMatrixAlgebra.Idempotent
import EMFMatrixAlgebra.Decompositions
import Mathlib.Topology.Instances.Matrix
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# The Wishart distribution: Hansen's Theorems 11.11 and 11.12

Hansen, *Econometrics* (2022), §11.17, pp. 328–330. Foundations F3
(`Econometrics.SamplingDistributions`) defines the Wishart law `W_m(n, Σ)` (`wishart`, the
law of `Y'Y` for an `n × m` matrix `Y ~ N(0, Iₙ ⊗ Σ)`, stored as a vector indexed by
(row, column)), proves Theorem 11.10 (`wish_sampleCov`) and the independence of `Ȳ` and `Σ̂`
(`wish_mean_indep`), and Theorem 11.12 for `m = 1`. This module proves Theorems 11.11 and 11.12
for every `m`.

Infrastructure proved here:
* `Y'Y` and its column transformations: `(Y B)'(Y B) = B'(Y'Y)B`, hence
  `B'W B ~ W_m(n, B'ΣB)` for `W ~ W_m(n, Σ)` (`wsh_congr`);
* the column split: the first column `Y₁` and the remaining columns `Y₂` of a standard normal
  matrix are independent standard normal (`wsh_split`);
* a mixture principle: if `ν(g(x, ·) ∈ ·) = κ` for `μ`-almost every `x`, then `(X, g(X, Y))` has
  law `μ ⊗ κ` (`wsh_map_prod_section`);
* `Y₁'M₂Y₁ ~ χ²_{n−m+1}` given that `Y₂` has full column rank, with
  `M₂ = Iₙ − Y₂(Y₂'Y₂)⁻¹Y₂'` (`wsh_quad_law`), and from it, by induction on the number of
  columns, a standard normal `n × m` matrix with `m ≤ n` has full column rank almost surely
  (`wsh_ae_det`);
* the Schur identity `((Y'Y)⁻¹)₁₁⁻¹ = Y₁'M₂Y₁` (`wsh_inv_entry`);
* a Householder reflection carrying a unit vector to a coordinate vector (`wsh_householder`).
-/

namespace Hansen.MultivariateRegression

open MeasureTheory ProbabilityTheory Matrix WithLp Econometrics.SamplingDistributions
  Econometrics.MatrixAlgebra
open scoped Kronecker

variable {r c : Type*} [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c]

/-- The `n × m` data matrix `Y` of a stacked sample `y` indexed by (row, column). -/
def wshMat {r c : Type*} (y : EuclideanSpace ℝ (r × c)) : Matrix r c ℝ :=
  Matrix.of fun i a => y (i, a)

/-- The column `Y₁ = Y e_{a₀}` of a stacked sample. -/
def wshCol {r c : Type*} (a0 : c) (y : EuclideanSpace ℝ (r × c)) : EuclideanSpace ℝ r :=
  toLp 2 fun i => y (i, a0)

/-- The remaining columns `Y₂` (the columns `b ≠ a₀`) of a stacked sample. -/
def wshRest {r c : Type*} (a0 : c) (y : EuclideanSpace ℝ (r × c)) :
    EuclideanSpace ℝ (r × {b // b ≠ a0}) :=
  toLp 2 fun p => y (p.1, p.2.1)

/-- The quadratic form `Y₁'M₂Y₁`, `M₂ = Iₙ − Y₂(Y₂'Y₂)⁻¹Y₂'` (Hansen, proof of Theorem 11.11). -/
noncomputable def wshQuad {r d : Type*} [Fintype r] [DecidableEq r] [Fintype d] [DecidableEq d]
    (y2 : EuclideanSpace ℝ (r × d)) (y1 : EuclideanSpace ℝ r) : ℝ :=
  ofLp y1 ⬝ᵥ (annMat (wshMat y2) *ᵥ ofLp y1)

omit [DecidableEq r] [Fintype c] [DecidableEq c] in
/-- `W = Y'Y`. -/
theorem wsh_stat_eq (y : EuclideanSpace ℝ (r × c)) :
    wishartStat y = (wshMat y)ᵀ * wshMat y := by
  ext a b
  simp [wishartStat, wshMat, mul_apply]

omit [DecidableEq r] [Fintype c] [DecidableEq c] in
/-- `X'X` is nonsingular exactly when `X` has trivial kernel. -/
theorem wsh_gram_det_iff {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix r k ℝ) :
    (Xᵀ * X).det ≠ 0 ↔ ∀ x, X *ᵥ x = 0 → x = 0 := by
  constructor
  · intro h x hx
    have hu : IsUnit (Xᵀ * X) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
    have : (Xᵀ * X) *ᵥ x = 0 := by rw [← mulVec_mulVec, hx, mulVec_zero]
    exact (mulVec_injective_iff_isUnit.mpr hu) (this.trans (mulVec_zero _).symm)
  · intro h
    have hinj : Function.Injective (Xᵀ * X).mulVec := by
      intro x z hxz
      have h0 : (Xᵀ * X) *ᵥ (x - z) = 0 := by rw [mulVec_sub, hxz, sub_self]
      have h1 : X *ᵥ (x - z) ⬝ᵥ X *ᵥ (x - z) = 0 := by
        rw [← mulVec_mulVec] at h0
        have key : (x - z) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ (x - z))) = X *ᵥ (x - z) ⬝ᵥ X *ᵥ (x - z) := by
          rw [dotProduct_mulVec, vecMul_transpose]
        rw [← key, h0, dotProduct_zero]
      exact sub_eq_zero.mp (h _ (dotProduct_self_eq_zero.mp h1))
    have hu := mulVec_injective_iff_isUnit.mp hinj
    exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero

omit [Fintype r] [DecidableEq r] in
/-- A sum over the columns splits into the column `a₀` and the others. -/
theorem wsh_sum_split {M : Type*} [AddCommMonoid M] (a0 : c) (f : c → M) :
    ∑ b, f b = f a0 + ∑ b : {b // b ≠ a0}, f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
  congr 1
  exact Finset.sum_subtype _ (fun b => by simp) f

omit [Fintype r] [DecidableEq r] in
/-- `Y x = x_{a₀}Y₁ + Y₂x₂`. -/
theorem wsh_mulVec_split (a0 : c) (y : EuclideanSpace ℝ (r × c)) (x : c → ℝ) :
    wshMat y *ᵥ x = x a0 • ofLp (wshCol a0 y) +
      wshMat (wshRest a0 y) *ᵥ fun b => x b.1 := by
  ext i
  simp only [mulVec, dotProduct, wshMat, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    wshCol, wshRest, PiLp.toLp_apply]
  rw [wsh_sum_split a0 (fun b => (ofLp y) (i, b) * x b)]
  ring

omit [DecidableEq r] in
/-- If `Y` has full column rank so do its columns `b ≠ a₀`. -/
theorem wsh_rest_det (a0 : c) (y : EuclideanSpace ℝ (r × c))
    (hY : ((wshMat y)ᵀ * wshMat y).det ≠ 0) :
    ((wshMat (wshRest a0 y))ᵀ * wshMat (wshRest a0 y)).det ≠ 0 := by
  rw [wsh_gram_det_iff] at hY ⊢
  intro x hx
  set z : c → ℝ := fun b => if h : b = a0 then 0 else x ⟨b, h⟩
  have hz : wshMat y *ᵥ z = 0 := by
    have : (fun b : {b // b ≠ a0} => z b.1) = x := by
      funext b; simp [z, b.2]
    rw [wsh_mulVec_split a0, this, hx]
    simp [z]
  have h0 := hY z hz
  funext b
  have := congrFun h0 b.1
  simpa [z, b.2] using this

/-- If `Y₂` has full column rank and `Y₁'M₂Y₁ ≠ 0`, then `Y = [Y₁, Y₂]` has full column rank. -/
theorem wsh_det_of_quad (a0 : c) (y : EuclideanSpace ℝ (r × c))
    (h2 : ((wshMat (wshRest a0 y))ᵀ * wshMat (wshRest a0 y)).det ≠ 0)
    (hq : wshQuad (wshRest a0 y) (wshCol a0 y) ≠ 0) :
    ((wshMat y)ᵀ * wshMat y).det ≠ 0 := by
  rw [wsh_gram_det_iff]
  intro x hx
  rw [wsh_mulVec_split a0] at hx
  set Y2 := wshMat (wshRest a0 y)
  have hM : annMat Y2 *ᵥ (x a0 • ofLp (wshCol a0 y)) = 0 := by
    have := congrArg (fun v => annMat Y2 *ᵥ v) hx
    rw [mulVec_add, mulVec_mulVec, idem_annMat_mul_self Y2 h2, zero_mulVec, add_zero,
      mulVec_zero] at this
    exact this
  have ha0 : x a0 = 0 := by
    by_contra hne
    rw [mulVec_smul] at hM
    have hM' : annMat Y2 *ᵥ ofLp (wshCol a0 y) = 0 :=
      (smul_eq_zero.mp hM).resolve_left hne
    exact hq (by rw [wshQuad, hM', dotProduct_zero])
  rw [ha0, zero_smul, zero_add] at hx
  have hx2 := (wsh_gram_det_iff Y2).mp h2 _ hx
  funext b
  by_cases hb : b = a0
  · subst hb; exact ha0
  · exact congrFun hx2 ⟨b, hb⟩

/-- **Hansen, proof of Theorem 11.11** (p. 329): for `Y` of full column rank,
`((Y'Y)⁻¹)_{a₀a₀}⁻¹ = Y₁'Y₁ − Y₁'Y₂(Y₂'Y₂)⁻¹Y₂'Y₁ = Y₁'M₂Y₁`. -/
theorem wsh_inv_entry (a0 : c) (y : EuclideanSpace ℝ (r × c))
    (hY : ((wshMat y)ᵀ * wshMat y).det ≠ 0) :
    ((wishartStat y)⁻¹ a0 a0)⁻¹ = wshQuad (wshRest a0 y) (wshCol a0 y) := by
  have h2 := wsh_rest_det a0 y hY
  set Y := wshMat y
  set Y2 := wshMat (wshRest a0 y)
  set y1 := ofLp (wshCol a0 y)
  set v := (Y2ᵀ * Y2)⁻¹ *ᵥ (Y2ᵀ *ᵥ y1)
  set x : c → ℝ := fun b => if h : b = a0 then 1 else -v ⟨b, h⟩
  set s := wshQuad (wshRest a0 y) (wshCol a0 y)
  have hYx : Y *ᵥ x = annMat Y2 *ᵥ y1 := by
    rw [wsh_mulVec_split a0]
    have : (fun b : {b // b ≠ a0} => x b.1) = -v := by
      funext b; simp [x, b.2]
    rw [this]
    simp only [x, dite_true, one_smul, mulVec_neg, annMat, projMat, sub_mulVec, one_mulVec, v,
      mulVec_mulVec, Matrix.mul_assoc]
    rfl
  have hWx : (Yᵀ * Y) *ᵥ x = Pi.single a0 s := by
    rw [← mulVec_mulVec, hYx]
    funext b
    by_cases hb : b = a0
    · subst hb
      rw [Pi.single_eq_same]
      simp only [s, wshQuad, mulVec, dotProduct, transpose_apply, Y, wshMat, of_apply, y1,
        wshCol, PiLp.toLp_apply]
      rfl
    · rw [Pi.single_eq_of_ne hb]
      have h0 := congrFun (congrArg (fun M => M *ᵥ y1) (idem_transpose_mul_annMat Y2 h2))
        ⟨b, hb⟩
      simp only [zero_mulVec, Pi.zero_apply, ← mulVec_mulVec] at h0
      rw [← h0]
      simp only [mulVec, dotProduct, transpose_apply, Y, Y2, wshMat, of_apply, wshRest,
        PiLp.toLp_apply]
  rw [← wsh_stat_eq] at hWx
  have hW : IsUnit (wishartStat y).det := by
    rw [wsh_stat_eq]; exact isUnit_iff_ne_zero.mpr hY
  have hx : x = s • ((wishartStat y)⁻¹ *ᵥ Pi.single a0 1) := by
    rw [← mulVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one, ← hWx, mulVec_mulVec,
      nonsing_inv_mul _ hW, one_mulVec]
  have h1 := congrFun hx a0
  simp only [x, dite_true, Pi.smul_apply, smul_eq_mul] at h1
  have he : ((wishartStat y)⁻¹ *ᵥ Pi.single a0 1) a0 = (wishartStat y)⁻¹ a0 a0 := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [he] at h1
  rw [inv_eq_of_mul_eq_one_left h1.symm]

/-! ### The Householder reflection -/

/-- `‖v − e‖² = 2 − 2v_{a₀}` for a unit vector `v`. -/
theorem wsh_hh_norm (a0 : c) (v : c → ℝ) (hv : v ⬝ᵥ v = 1) :
    (v - Pi.single a0 1) ⬝ᵥ (v - Pi.single a0 1) = 2 - 2 * v a0 ∧
      (v - Pi.single a0 1) ⬝ᵥ v = 1 - v a0 := by
  refine ⟨?_, ?_⟩
  · simp only [sub_dotProduct, dotProduct_sub, hv, dotProduct_single, single_dotProduct,
      mul_one, one_mul, Pi.single_eq_same, Pi.sub_apply]
    ring
  · simp only [sub_dotProduct, hv, single_dotProduct, one_mul]

/-- A Householder reflection: for a unit vector `v` there is a symmetric orthogonal `H`
(`H' = H`, `HH = I`) with `Hv = e_{a₀}`. -/
theorem wsh_householder (a0 : c) (v : c → ℝ) (hv : v ⬝ᵥ v = 1) :
    ∃ H : Matrix c c ℝ, Hᵀ = H ∧ H * H = 1 ∧ H *ᵥ v = Pi.single a0 1 := by
  by_cases he : v = Pi.single a0 1
  · exact ⟨1, transpose_one, Matrix.one_mul 1, by rw [one_mulVec, he]⟩
  set w := v - Pi.single a0 1
  obtain ⟨hww, hwv⟩ := wsh_hh_norm a0 v hv
  have hw0 : w ≠ 0 := sub_ne_zero.mpr he
  have hpos : 0 < w ⬝ᵥ w := by
    rcases (dotProduct_self_star_nonneg w).lt_or_eq with h | h
    · simpa using h
    · exact absurd (dotProduct_self_eq_zero.mp (by simpa using h.symm)) hw0
  set t := 2 / (w ⬝ᵥ w)
  refine ⟨1 - t • vecMulVec w w, ?_, ?_, ?_⟩
  · rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  · have hMM : vecMulVec w w * vecMulVec w w = (w ⬝ᵥ w) • vecMulVec w w := by
      rw [vecMulVec_mul_vecMulVec]
      ext i j
      simp only [vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have : t * (t * (w ⬝ᵥ w)) = 2 * t := by
      simp only [t]; field_simp
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hMM, smul_smul, this]
    module
  · have hw2 : w ⬝ᵥ w = 2 - 2 * v a0 := hww
    have : t * (1 - v a0) = 1 := by
      have h2 : 2 - 2 * v a0 ≠ 0 := by rw [← hw2]; exact hpos.ne'
      have h3 : 1 - v a0 ≠ 0 := fun h => h2 (by linarith)
      simp only [t, hw2]
      rw [show (2 : ℝ) - 2 * v a0 = 2 * (1 - v a0) by ring]
      field_simp
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, show w ⬝ᵥ v = 1 - v a0 from hwv,
      op_smul_eq_smul, smul_smul, this, one_smul]
    simp only [w, sub_sub_cancel]

/-! ### A mixture principle and the column split -/

omit [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c] in
/-- The mixture (conditioning) principle: if for `μ`-almost every `x` the law of `g(x, Y)` under
`ν` is `κ`, then `(X, g(X, Y))` has law `μ ⊗ κ` under `μ ⊗ ν`. -/
theorem wsh_map_prod_section {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    [IsProbabilityMeasure ν] (κ : Measure Z) [IsProbabilityMeasure κ] {g : X → Y → Z}
    (hg : Measurable (Function.uncurry g)) (h : ∀ᵐ x ∂μ, ν.map (g x) = κ) :
    (μ.prod ν).map (fun p => (p.1, g p.1 p.2)) = μ.prod κ := by
  have hm : Measurable (fun p : X × Y => (p.1, g p.1 p.2)) := measurable_fst.prodMk hg
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hm (hs.prod ht), Measure.prod_apply (hm (hs.prod ht))]
  calc ∫⁻ x, ν (Prod.mk x ⁻¹' ((fun p : X × Y => (p.1, g p.1 p.2)) ⁻¹' s ×ˢ t)) ∂μ
      = ∫⁻ x, s.indicator (fun _ => κ t) x ∂μ := by
        refine lintegral_congr_ae (h.mono fun x hx => ?_)
        dsimp only
        have hgx : Measurable (g x) := hg.comp measurable_prodMk_left
        by_cases hxs : x ∈ s
        · have hset : Prod.mk x ⁻¹' ((fun p : X × Y => (p.1, g p.1 p.2)) ⁻¹' s ×ˢ t) =
              g x ⁻¹' t := by
            ext y; simp [hxs]
          rw [hset, Set.indicator_of_mem hxs, ← hx, Measure.map_apply hgx ht]
        · have hset : Prod.mk x ⁻¹' ((fun p : X × Y => (p.1, g p.1 p.2)) ⁻¹' s ×ˢ t) = ∅ := by
            ext y; simp [hxs]
          rw [hset, Set.indicator_of_notMem hxs, measure_empty]
    _ = μ s * κ t := by rw [lintegral_indicator_const hs, mul_comm]

omit [Fintype r] [DecidableEq r] [Fintype c] in
/-- Selecting coordinates along an injection `f` from a standard normal vector gives a standard
normal vector. -/
theorem wsh_select_law {κ ι : Type*} [Fintype κ] [Fintype ι]
    (f : κ → ι) (hf : Function.Injective f) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun y => toLp 2 fun q => y (f q)) =
      stdGaussian (EuclideanSpace ℝ κ) := by
  classical
  set B : Matrix κ ι ℝ := Matrix.of fun q p => if p = f q then 1 else 0
  have hB : B * (1 : Matrix ι ι ℝ) * Bᵀ = 1 := by
    ext q q'
    simp only [B, Matrix.mul_one, mul_apply, transpose_apply, of_apply, one_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hq : q = q'
    · subst hq; simp
    · simp [hq, hf.ne_iff.mpr (Ne.symm hq)]
  have h := gq_affine (0 : EuclideanSpace ℝ ι) PosSemidef.one 0 B
  simp only [zero_add, ofLp_zero, mulVec_zero, toLp_zero, hB,
    multivariateGaussian_zero_one] at h
  rw [← h]
  congr 1
  funext y
  ext q
  simp [B, mulVec, dotProduct]

omit [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c] in
/-- `Y₁` is measurable. -/
theorem wsh_measurable_col (a0 : c) : Measurable (wshCol (r := r) a0) := by
  unfold wshCol; fun_prop

omit [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c] in
/-- `Y₂` is measurable. -/
theorem wsh_measurable_rest (a0 : c) : Measurable (wshRest (r := r) a0) := by
  unfold wshRest; fun_prop

omit [DecidableEq r] in
/-- The columns `b ≠ a₀` and the column `a₀` of a standard normal matrix are independent and
standard normal: `(Y₂, Y₁) ~ N(0, I) ⊗ N(0, I)`. -/
theorem wsh_split (a0 : c) :
    (stdGaussian (EuclideanSpace ℝ (r × c))).map (fun y => (wshRest a0 y, wshCol a0 y)) =
      (stdGaussian (EuclideanSpace ℝ (r × {b // b ≠ a0}))).prod
        (stdGaussian (EuclideanSpace ℝ r)) := by
  classical
  set ν := stdGaussian (EuclideanSpace ℝ (r × c))
  have hc : ν.map (wshCol a0) = stdGaussian (EuclideanSpace ℝ r) :=
    wsh_select_law (fun i => (i, a0)) fun i j h => by simpa using h
  have hr : ν.map (wshRest a0) = stdGaussian (EuclideanSpace ℝ (r × {b // b ≠ a0})) :=
    wsh_select_law (fun q : r × {b // b ≠ a0} => (q.1, q.2.1)) fun q q' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Subtype.ext h.2)
  have hid : HasGaussianLaw (id : EuclideanSpace ℝ (r × c) → _) ν :=
    IsGaussian.hasGaussianLaw_id
  set ℓ : EuclideanSpace ℝ (r × c) →ₗ[ℝ] (r × {b // b ≠ a0} → ℝ) × (r → ℝ) :=
    { toFun := fun y => (fun q => y (q.1, q.2.1), fun i => y (i, a0))
      map_add' := fun y z => by ext <;> simp
      map_smul' := fun t y => by ext <;> simp }
  have hpair : HasGaussianLaw (fun y : EuclideanSpace ℝ (r × c) =>
      (fun q : r × {b // b ≠ a0} => y (q.1, q.2.1), fun i : r => y (i, a0))) ν :=
    hid.map (LinearMap.toContinuousLinearMap ℓ)
  have hind := HasGaussianLaw.indepFun_of_covariance_eval
    (X := fun (q : r × {b // b ≠ a0}) (y : EuclideanSpace ℝ (r × c)) => y (q.1, q.2.1))
    (Y := fun (i : r) (y : EuclideanSpace ℝ (r × c)) => y (i, a0)) hpair (fun q i => by
      rw [show ν = multivariateGaussian 0 1 from (multivariateGaussian_zero_one).symm,
        covariance_eval_multivariateGaussian PosSemidef.one, one_apply]
      simp [q.2.2])
  have hind' : IndepFun (wshRest a0) (wshCol a0) ν :=
    hind.comp (φ := fun v => toLp 2 v) (ψ := fun v => toLp 2 v) (by fun_prop) (by fun_prop)
  rw [← hc, ← hr]
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (wsh_measurable_rest a0).aemeasurable (wsh_measurable_col a0).aemeasurable).mp hind'

/-! ### `Y₁'M₂Y₁ ~ χ²` and full column rank -/

omit [Fintype c] [DecidableEq c] in
/-- The matrix inverse is measurable. -/
theorem wsh_measurable_inv {d : Type*} [Fintype d] [DecidableEq d] :
    Measurable (fun M : Matrix d d ℝ => M⁻¹) := by
  have : (fun M : Matrix d d ℝ => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate := by
    funext M; rw [inv_def, Ring.inverse_eq_inv']
  rw [this]
  exact ((continuous_id.matrix_det).measurable.inv).smul
    (continuous_id.matrix_adjugate).measurable

omit [Fintype c] [DecidableEq c] in
/-- `(y₂, y₁) ↦ y₁'M(y₂)y₁` is measurable. -/
theorem wsh_measurable_quad {d : Type*} [Fintype d] [DecidableEq d] :
    Measurable (fun p : EuclideanSpace ℝ (r × d) × EuclideanSpace ℝ r => wshQuad p.1 p.2) := by
  have hX : Continuous (fun p : EuclideanSpace ℝ (r × d) × EuclideanSpace ℝ r => wshMat p.1) :=
    continuous_matrix fun i a => (PiLp.continuous_apply 2 _ (i, a)).comp continuous_fst
  have hG : Measurable (fun p : EuclideanSpace ℝ (r × d) × EuclideanSpace ℝ r =>
      ((wshMat p.1)ᵀ * wshMat p.1)⁻¹) :=
    wsh_measurable_inv.comp (hX.matrix_transpose.matrix_mul hX).measurable
  have hy : Continuous (fun q : (EuclideanSpace ℝ (r × d) × EuclideanSpace ℝ r) ×
      Matrix d d ℝ => ofLp q.1.2) :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp continuous_fst)
  have hXq : Continuous (fun q : (EuclideanSpace ℝ (r × d) × EuclideanSpace ℝ r) ×
      Matrix d d ℝ => wshMat q.1.1) := hX.comp continuous_fst
  have hF : Continuous (fun q : (EuclideanSpace ℝ (r × d) × EuclideanSpace ℝ r) ×
      Matrix d d ℝ => ofLp q.1.2 ⬝ᵥ
        ((1 - wshMat q.1.1 * q.2 * (wshMat q.1.1)ᵀ) *ᵥ ofLp q.1.2)) :=
    hy.dotProduct ((continuous_const.sub ((hXq.matrix_mul continuous_snd).matrix_mul
      hXq.matrix_transpose)).matrix_mulVec hy)
  exact hF.measurable.comp (measurable_id.prodMk hG)

omit [Fintype c] [DecidableEq c] in
/-- **Hansen, proof of Theorem 11.11** (p. 329), the conditional step (via Theorem 5.7): for a
fixed `n × k` matrix `Y₂` of full column rank, `k < n`, and `Y₁ ~ N(0, Iₙ)`,
`Y₁'M₂Y₁ ~ χ²_{n−k}`. -/
theorem wsh_quad_fixed {d : Type*} [Fintype d] [DecidableEq d] (y2 : EuclideanSpace ℝ (r × d))
    (h2 : ((wshMat y2)ᵀ * wshMat y2).det ≠ 0) (hdr : Fintype.card d < Fintype.card r) :
    (stdGaussian (EuclideanSpace ℝ r)).map (wshQuad y2) =
      chiSq (Fintype.card r - Fintype.card d) := by
  set A := annMat (wshMat y2)
  have hrank : A.rank = Fintype.card r - Fintype.card d := by
    have h := idem_rank_annMat (wshMat y2) h2
    rw [← Nat.cast_sub hdr.le] at h
    exact_mod_cast h
  have h := gq_quadForm_idempotent (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ r)))
    (idem_annMat_isHermitian (wshMat y2)) (idem_annMat_idempotent (wshMat y2) h2)
    (by rw [hrank]; omega)
  rw [hrank] at h
  exact h.map_eq

omit [Fintype c] [DecidableEq c] in
/-- If `Y₂ ~ N(0, I)` (`n × k`, `k < n`) has full column rank almost surely and `Y₁ ~ N(0, Iₙ)`
is independent of it, then `(Y₂, Y₁'M₂Y₁) ~ N(0, I) ⊗ χ²_{n−k}`. -/
theorem wsh_quad_law {d : Type*} [Fintype d] [DecidableEq d]
    (hdr : Fintype.card d < Fintype.card r)
    (h2 : ∀ᵐ y2 ∂(stdGaussian (EuclideanSpace ℝ (r × d))),
      ((wshMat y2)ᵀ * wshMat y2).det ≠ 0) :
    ((stdGaussian (EuclideanSpace ℝ (r × d))).prod (stdGaussian (EuclideanSpace ℝ r))).map
        (fun p => (p.1, wshQuad p.1 p.2)) =
      (stdGaussian (EuclideanSpace ℝ (r × d))).prod
        (chiSq (Fintype.card r - Fintype.card d)) := by
  have := chisq_isProbabilityMeasure (k := Fintype.card r - Fintype.card d) (by omega)
  exact wsh_map_prod_section _ _ _ (wsh_measurable_quad (r := r) (d := d))
    (h2.mono fun y2 hy2 => wsh_quad_fixed y2 hy2 hdr)

/-- The split of a standard normal matrix composed with the quadratic form. -/
theorem wsh_quad_split (a0 : c) (hcr : Fintype.card c ≤ Fintype.card r)
    (h2 : ∀ᵐ y2 ∂(stdGaussian (EuclideanSpace ℝ (r × {b // b ≠ a0}))),
      ((wshMat y2)ᵀ * wshMat y2).det ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (r × c))).map
        (fun y => wshQuad (wshRest a0 y) (wshCol a0 y)) =
      chiSq (Fintype.card r - Fintype.card c + 1) := by
  classical
  have hd : Fintype.card {b // b ≠ a0} = Fintype.card c - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hc1 : 1 ≤ Fintype.card c := Fintype.card_pos_iff.mpr ⟨a0⟩
  have hdr : Fintype.card {b // b ≠ a0} < Fintype.card r := by omega
  have hk : Fintype.card r - Fintype.card {b // b ≠ a0} = Fintype.card r - Fintype.card c + 1 := by
    omega
  have hprob := chisq_isProbabilityMeasure (k := Fintype.card r - Fintype.card {b // b ≠ a0})
    (by omega)
  have hpm : Measurable (fun y : EuclideanSpace ℝ (r × c) => (wshRest a0 y, wshCol a0 y)) :=
    (wsh_measurable_rest a0).prodMk (wsh_measurable_col a0)
  have e : (fun y : EuclideanSpace ℝ (r × c) => wshQuad (wshRest a0 y) (wshCol a0 y)) =
      Prod.snd ∘ (fun p => (p.1, wshQuad p.1 p.2)) ∘ fun y => (wshRest a0 y, wshCol a0 y) := rfl
  rw [e, ← Measure.map_map measurable_snd ((measurable_fst.prodMk wsh_measurable_quad).comp hpm),
    ← Measure.map_map (measurable_fst.prodMk wsh_measurable_quad) hpm, wsh_split,
    wsh_quad_law hdr h2, Measure.map_snd_prod, measure_univ, one_smul, hk]

omit [DecidableEq r] in
/-- A standard normal `n × m` matrix with `m ≤ n` has full column rank almost surely
(`det(Y'Y) ≠ 0`), by induction on the number of columns. -/
theorem wsh_ae_det : ∀ (m : ℕ) {c : Type*} [Fintype c] [DecidableEq c],
    Fintype.card c = m → m ≤ Fintype.card r →
      ∀ᵐ y ∂(stdGaussian (EuclideanSpace ℝ (r × c))), ((wshMat y)ᵀ * wshMat y).det ≠ 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro c _ _ hc _
    have : IsEmpty c := Fintype.card_eq_zero_iff.mp hc
    exact ae_of_all _ fun y => by rw [det_isEmpty]; exact one_ne_zero
  | succ m ih =>
    intro c _ _ hc hmr
    obtain ⟨a0⟩ : Nonempty c := Fintype.card_pos_iff.mp (by omega)
    have hd : Fintype.card {b // b ≠ a0} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc]; rfl
    have h2 := ih hd (by omega)
    have hpm : Measurable (wshRest (r := r) a0) := wsh_measurable_rest a0
    have hr : (stdGaussian (EuclideanSpace ℝ (r × c))).map (wshRest a0) =
        stdGaussian (EuclideanSpace ℝ (r × {b // b ≠ a0})) := by
      have := congrArg (Measure.map Prod.fst) (wsh_split (r := r) a0)
      rwa [Measure.map_map measurable_fst (hpm.prodMk (wsh_measurable_col a0)),
        Measure.map_fst_prod, measure_univ, one_smul] at this
    have hA : ∀ᵐ y ∂(stdGaussian (EuclideanSpace ℝ (r × c))),
        ((wshMat (wshRest a0 y))ᵀ * wshMat (wshRest a0 y)).det ≠ 0 := by
      rw [← hr] at h2
      exact ae_of_ae_map hpm.aemeasurable h2
    have hlaw := wsh_quad_split (r := r) a0 (by omega) (by rw [← hr] at h2 ⊢; exact h2)
    have hQ : ∀ᵐ y ∂(stdGaussian (EuclideanSpace ℝ (r × c))),
        wshQuad (wshRest a0 y) (wshCol a0 y) ≠ 0 := by
      have hqm : Measurable fun y : EuclideanSpace ℝ (r × c) =>
          wshQuad (wshRest a0 y) (wshCol a0 y) :=
        wsh_measurable_quad.comp (hpm.prodMk (wsh_measurable_col a0))
      rw [ae_iff]
      have h0 := chisq_singleton (Fintype.card r - Fintype.card c + 1) 0
      rw [← hlaw, Measure.map_apply hqm (measurableSet_singleton 0)] at h0
      simpa [Set.preimage, not_not] using h0
    filter_upwards [hA, hQ] with y hy1 hy2
    exact wsh_det_of_quad a0 y hy1 hy2

/-- The core of **Hansen, Theorem 11.11** (p. 329) for `Σ = I` and `α = e_{a₀}`: if `n ≥ m` and
`W ~ W_m(n, I)` then `((W⁻¹)_{a₀a₀})⁻¹ ~ χ²_{n−m+1}`. -/
theorem wsh_core (a0 : c) (hcr : Fintype.card c ≤ Fintype.card r) :
    (wishart r (1 : Matrix c c ℝ)).map (fun W => (W⁻¹ a0 a0)⁻¹) =
      chiSq (Fintype.card r - Fintype.card c + 1) := by
  classical
  have hd : Fintype.card {b // b ≠ a0} = Fintype.card c - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hY := wsh_ae_det (r := r) (Fintype.card c) rfl hcr
  have h2 := wsh_ae_det (r := r) (c := {b // b ≠ a0}) (Fintype.card c - 1) hd (by omega)
  have hfm : Measurable (fun W : Matrix c c ℝ => (W⁻¹ a0 a0)⁻¹) :=
    ((measurable_pi_apply a0).comp ((measurable_pi_apply a0).comp wsh_measurable_inv)).inv
  rw [wishart, one_kronecker_one, multivariateGaussian_zero_one,
    Measure.map_map hfm wish_measurable_stat, ← wsh_quad_split a0 hcr h2]
  refine Measure.map_congr (hY.mono fun y hy => ?_)
  exact wsh_inv_entry a0 y hy

/-! ### Theorem 11.11 -/

omit [DecidableEq c] in
/-- Column transformations of the data matrix: `Y ↦ YB`. -/
theorem wsh_mat_kron (B : Matrix c c ℝ) (y : EuclideanSpace ℝ (r × c)) :
    wshMat (toLp 2 (((1 : Matrix r r ℝ) ⊗ₖ Bᵀ) *ᵥ ofLp y)) = wshMat y * B := by
  classical
  ext i a
  simp only [wshMat, of_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    kroneckerMap_apply, one_apply, transpose_apply, mul_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- If `W ~ W_m(n, Σ)` then `B'WB ~ W_m(n, B'ΣB)`. -/
theorem wsh_congr {S : Matrix c c ℝ} (hS : S.PosSemidef) (B : Matrix c c ℝ) :
    (wishart r S).map (fun W => Bᵀ * W * B) = wishart r (Bᵀ * S * B) := by
  set K : Matrix (r × c) (r × c) ℝ := (1 : Matrix r r ℝ) ⊗ₖ Bᵀ
  have hIS : ((1 : Matrix r r ℝ) ⊗ₖ S).PosSemidef := PosSemidef.one.kronecker hS
  have h := gq_affine (0 : EuclideanSpace ℝ (r × c)) hIS 0 K
  have hK : K * ((1 : Matrix r r ℝ) ⊗ₖ S) * Kᵀ = (1 : Matrix r r ℝ) ⊗ₖ (Bᵀ * S * B) := by
    simp only [K, ← kroneckerMap_transpose, transpose_one, transpose_transpose,
      ← mul_kronecker_mul, Matrix.mul_one]
  simp only [zero_add, ofLp_zero, mulVec_zero, toLp_zero, hK] at h
  have hc : Continuous fun W : Matrix c c ℝ => Bᵀ * W * B :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  rw [wishart, wishart, ← h, Measure.map_map hc.measurable wish_measurable_stat,
    Measure.map_map wish_measurable_stat (by fun_prop)]
  congr 1
  funext y
  simp only [Function.comp_apply, wsh_stat_eq, K, wsh_mat_kron, transpose_mul, Matrix.mul_assoc]

/-- **Hansen, Theorem 11.11** (p. 329): if `W ~ W_m(n, Σ)` with `Σ > 0` and `n ≥ m`, then for
every `m × 1` vector `α ≠ 0`, `(α'Σ⁻¹α)(α'W⁻¹α)⁻¹ ~ χ²_{n−m+1}`. The hypotheses `Σ > 0`, `α ≠ 0`
and `n ≥ m` (which make `W` invertible almost surely) are implicit in the book. -/
theorem theorem_11_11 (hcr : Fintype.card c ≤ Fintype.card r) {S : Matrix c c ℝ}
    (hS : S.PosDef) {α : c → ℝ} (hα : α ≠ 0) :
    (wishart r S).map (fun W => (α ⬝ᵥ S⁻¹ *ᵥ α) * (α ⬝ᵥ W⁻¹ *ᵥ α)⁻¹) =
      chiSq (Fintype.card r - Fintype.card c + 1) := by
  obtain ⟨a0⟩ : Nonempty c := by
    by_contra h
    exact hα (funext fun a => (h ⟨a⟩).elim)
  obtain ⟨hRt, hRpd, hSR⟩ := decomp_sqrt hS
  set R := psdSqrt hS.isHermitian
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.mpr hRpd.det_pos.ne'
  set u := R⁻¹ *ᵥ α
  have hu : u ≠ 0 := by
    intro h0
    apply hα
    have : R *ᵥ u = α := by
      simp only [u, mulVec_mulVec, mul_nonsing_inv _ hRu, one_mulVec]
    rw [← this, h0, mulVec_zero]
  have huu : 0 < u ⬝ᵥ u := by
    rcases (dotProduct_self_star_nonneg u).lt_or_eq with h | h
    · simpa using h
    · exact absurd (dotProduct_self_eq_zero.mp (by simpa using h.symm)) hu
  set t := √(u ⬝ᵥ u)
  have ht : 0 < t := Real.sqrt_pos.mpr huu
  have ht2 : t * t = u ⬝ᵥ u := Real.mul_self_sqrt huu.le
  set v := t⁻¹ • u
  have hv : v ⬝ᵥ v = 1 := by
    simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← ht2]
    field_simp
  obtain ⟨H, hHt, hHH, hHv⟩ := wsh_householder a0 v hv
  set C := R * H
  have hCC : Cᵀᵀ * 1 * Cᵀ = S := by
    rw [transpose_transpose, Matrix.mul_one, transpose_mul, hHt, hRt, Matrix.mul_assoc,
      ← Matrix.mul_assoc H, hHH, Matrix.one_mul, hSR, hRt]
  have hlaw := wsh_congr (r := r) PosSemidef.one Cᵀ
  rw [hCC] at hlaw
  have hfm : Measurable fun W : Matrix c c ℝ => (α ⬝ᵥ S⁻¹ *ᵥ α) * (α ⬝ᵥ W⁻¹ *ᵥ α)⁻¹ :=
    measurable_const.mul (((continuous_const.dotProduct
      (continuous_id.matrix_mulVec continuous_const)).measurable.comp wsh_measurable_inv).inv)
  have hgm : Measurable fun W : Matrix c c ℝ => Cᵀᵀ * W * Cᵀ :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  rw [← hlaw, Measure.map_map hfm hgm, ← wsh_core a0 hcr]
  congr 1
  funext V
  -- the pointwise identity
  have hHinv : H⁻¹ = H := inv_eq_left_inv hHH
  have hCinv : C⁻¹ *ᵥ α = t • Pi.single a0 1 := by
    rw [Matrix.mul_inv_rev, hHinv, ← mulVec_mulVec, ← hHv]
    simp only [v, mulVec_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, u]
  have hq1 : α ⬝ᵥ (Cᵀᵀ * V * Cᵀ)⁻¹ *ᵥ α = t * t * V⁻¹ a0 a0 := by
    rw [transpose_transpose, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mulVec_mulVec,
      ← mulVec_mulVec,
      dotProduct_mulVec, ← transpose_nonsing_inv, vecMul_transpose, hCinv]
    simp [mulVec_smul, dotProduct_smul, smul_dotProduct, mulVec_single]
    ring
  have hq2 : α ⬝ᵥ S⁻¹ *ᵥ α = t * t := by
    rw [hSR, Matrix.mul_inv_rev, ← mulVec_mulVec, dotProduct_mulVec, ← transpose_nonsing_inv,
      vecMul_transpose, ht2]
  simp only [Function.comp_apply, hq1, hq2]
  have : t * t ≠ 0 := by positivity
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul]

/-- **Hansen, Theorem 11.11** (p. 329) in the book's form: `(α'W⁻¹α)⁻¹ ~ χ²_{n−m+1}/(α'Σ⁻¹α)`. -/
theorem theorem_11_11_book (hcr : Fintype.card c ≤ Fintype.card r) {S : Matrix c c ℝ}
    (hS : S.PosDef) {α : c → ℝ} (hα : α ≠ 0) :
    (wishart r S).map (fun W => (α ⬝ᵥ W⁻¹ *ᵥ α)⁻¹) =
      (chiSq (Fintype.card r - Fintype.card c + 1)).map (fun x => x / (α ⬝ᵥ S⁻¹ *ᵥ α)) := by
  have hq : 0 < α ⬝ᵥ S⁻¹ *ᵥ α := by simpa using hS.inv.dotProduct_mulVec_pos hα
  have hfm : Measurable fun W : Matrix c c ℝ => (α ⬝ᵥ S⁻¹ *ᵥ α) * (α ⬝ᵥ W⁻¹ *ᵥ α)⁻¹ :=
    measurable_const.mul (((continuous_const.dotProduct
      (continuous_id.matrix_mulVec continuous_const)).measurable.comp wsh_measurable_inv).inv)
  rw [← theorem_11_11 hcr hS hα, Measure.map_map (by fun_prop) hfm]
  congr 1
  funext W
  simp only [Function.comp_apply]
  field_simp

/-! ### Theorem 11.12: Hotelling's `T²` -/

omit [DecidableEq r] in
/-- `((n − 1)⁻¹Σ)⁻¹ = (n − 1)Σ⁻¹`. -/
theorem wsh_inv_smul {S : Matrix c c ℝ} (hS : S.PosDef) {k : ℝ} (hk : k ≠ 0) :
    (k⁻¹ • S)⁻¹ = k • S⁻¹ := by
  refine inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hk, one_smul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]

/-- In the normal sample, `Z = √n(Ȳ − μ) ~ N(0, Σ)`. -/
theorem wsh_mean_law [Nonempty r] (μ : c → ℝ) {S : Matrix c c ℝ} (hS : S.PosSemidef) :
    HasLaw (fun y : EuclideanSpace ℝ (r × c) =>
        toLp 2 fun a => √(Fintype.card r : ℝ) * (wishMean y a - μ a))
      (multivariateGaussian 0 S)
      (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)) := by
  set n : ℝ := (Fintype.card r : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
  set B : Matrix c (r × c) ℝ := Matrix.of fun a p => if p.2 = a then √n / n else 0
  have hIS : ((1 : Matrix r r ℝ) ⊗ₖ S).PosSemidef := PosSemidef.one.kronecker hS
  have h := gq_affine (wishRowMean μ) hIS (toLp 2 fun a => -(√n * μ a)) B
  have hBv : ∀ y : EuclideanSpace ℝ (r × c), ∀ a, (B *ᵥ ofLp y) a = √n * wishMean y a := by
    intro y a
    simp only [B, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, wishMean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : √n / n = √n * n⁻¹ := div_eq_mul_inv _ _
    rw [this]; ring
  have hmean : (toLp 2 fun a => -(√n * μ a)) + toLp 2 (B *ᵥ ofLp (wishRowMean (r := r) μ)) =
      0 := by
    ext a
    simp only [PiLp.add_apply, PiLp.zero_apply]
    rw [hBv]
    simp only [wishMean, wishRowMean, PiLp.toLp_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
    ring
  have hcov : B * ((1 : Matrix r r ℝ) ⊗ₖ S) * Bᵀ = S := by
    ext a a'
    simp only [B, mul_apply, transpose_apply, of_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, one_apply]
    simp only [ite_mul, zero_mul, one_mul, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hin : ∀ x : r, (∑ x_1 : r, ∑ x_2 : c,
        if x_1 = x then (if x_2 = a then √n / n * S x_2 a' else 0) else 0) =
        √n / n * S a a' := by
      intro x
      rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
      simp
    simp only [hin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : √n * √n = n := Real.mul_self_sqrt hn.le
    rw [show n * (√n / n * S a a' * (√n / n)) = S a a' * (√n * √n) / n by
      field_simp, h2]
    field_simp
  rw [hmean, hcov] at h
  refine ⟨Measurable.aemeasurable (by unfold wishMean; fun_prop), ?_⟩
  rw [← h]
  congr 1
  funext y
  ext a
  simp only [PiLp.add_apply, hBv]
  ring

/-- **Hansen, Theorem 11.12** (p. 330), with the correct scaling, for every `m`: if
`Y₁, …, Yₙ` are independent `N(μ, Σ)` vectors in `ℝᵐ` with `Σ > 0` and `n > m`, Hotelling's
`T² = n(Ȳ − μ)'Σ̂⁻¹(Ȳ − μ) ~ m(n − 1)/(n − m) · F(m, n − m)`. (Hansen prints the factor
`m/((n − m)(n − 1))`; F3 `wish_hotelling_printed_false` refutes it at `m = 1`.) -/
theorem theorem_11_12 [Nonempty c] (hmn : Fintype.card c < Fintype.card r) (μ : c → ℝ)
    {S : Matrix c c ℝ} (hS : S.PosDef) :
    HasLaw (wishHotelling μ)
      ((fDist (Fintype.card c) (Fintype.card r - Fintype.card c)).map fun x =>
        (Fintype.card c : ℝ) * ((Fintype.card r : ℝ) - 1) /
          ((Fintype.card r : ℝ) - Fintype.card c) * x)
      (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)) := by
  have : Nonempty r := Fintype.card_pos_iff.mp (by omega)
  set ν := multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)
  set n : ℝ := (Fintype.card r : ℝ)
  set m : ℝ := (Fintype.card c : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
  have hm : 0 < m := by simp only [m]; exact_mod_cast Fintype.card_pos
  have hmn' : m < n := by simp only [m, n]; exact_mod_cast hmn
  have hn1pos : 0 < n - 1 := by
    have : (1 : ℝ) ≤ m := by simp only [m]; exact_mod_cast Fintype.card_pos
    linarith
  have hn1 : n - 1 ≠ 0 := hn1pos.ne'
  set k := Fintype.card r - Fintype.card c
  have hk : 0 < k := by omega
  have hcast : ((Fintype.card r - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hkm : (k : ℝ) = n - m := by simp only [k, n, m]; rw [Nat.cast_sub hmn.le]
  set S' := ((Fintype.card r : ℝ) - 1)⁻¹ • S
  have hS'inv : S'⁻¹ = (n - 1) • S⁻¹ := wsh_inv_smul hS hn1
  set Zv : EuclideanSpace ℝ (r × c) → EuclideanSpace ℝ c :=
    fun y => toLp 2 fun a => √n * (wishMean y a - μ a)
  have hZm : Measurable Zv := by simp only [Zv, wishMean]; fun_prop
  have hSm : Measurable (wishSampleCov : EuclideanSpace ℝ (r × c) → Matrix c c ℝ) := by
    unfold wishSampleCov wishMean; fun_prop
  have hZ := wsh_mean_law (r := r) μ hS.posSemidef
  have hW := wish_hasLaw_sampleCov μ hS.posSemidef (HasLaw.id (μ := ν))
  have hind : IndepFun Zv wishSampleCov ν :=
    (wish_mean_indep μ hS.posSemidef).comp (φ := fun v => toLp 2 fun a => √n * (v a - μ a))
      (ψ := id) (by fun_prop) measurable_id
  have hW1 : IsProbabilityMeasure (wishart (Fin (Fintype.card r - 1)) S') := by
    rw [← hW.map_eq]; infer_instance
  have hchi : IsProbabilityMeasure (chiSq k) := chisq_isProbabilityMeasure hk
  have hchim : IsProbabilityMeasure (chiSq (Fintype.card c)) :=
    chisq_isProbabilityMeasure Fintype.card_pos
  have hjoint : ν.map (fun y => (Zv y, wishSampleCov y)) =
      (multivariateGaussian 0 S).prod (wishart (Fin (Fintype.card r - 1)) S') := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hSm.aemeasurable).mp hind,
      hZ.map_eq, (HasLaw.comp ⟨hSm.aemeasurable, rfl⟩ HasLaw.id).map_eq.symm.trans hW.map_eq]
  -- the quadratic form `Q = Z'Σ⁻¹Z ~ χ²_m`
  set q : EuclideanSpace ℝ c → ℝ := fun z => ofLp z ⬝ᵥ S⁻¹ *ᵥ ofLp z
  have hqm : Measurable q := by simp only [q]; fun_prop
  have hQ : HasLaw q (chiSq (Fintype.card c)) (multivariateGaussian 0 S) := by
    have h := gq_mahalanobis hS (HasLaw.id (μ := multivariateGaussian (0 : EuclideanSpace ℝ c) S))
    simp only [sub_zero, id_eq] at h
    exact h
  have hq0 : ∀ᵐ z ∂(multivariateGaussian (0 : EuclideanSpace ℝ c) S), q z ≠ 0 := by
    rw [ae_iff]
    have h0 := chisq_singleton (Fintype.card c) 0
    rw [← hQ.map_eq, Measure.map_apply hqm (measurableSet_singleton 0)] at h0
    simpa [Set.preimage, not_not] using h0
  -- the conditional law of `V = (Z'Σ'⁻¹Z)(Z'Σ̂⁻¹Z)⁻¹` given `Z`
  set g : EuclideanSpace ℝ c → Matrix c c ℝ → ℝ :=
    fun z W => (ofLp z ⬝ᵥ S'⁻¹ *ᵥ ofLp z) * (ofLp z ⬝ᵥ W⁻¹ *ᵥ ofLp z)⁻¹
  have hgm : Measurable (Function.uncurry g) := by
    have hcont : Continuous fun p : EuclideanSpace ℝ c × Matrix c c ℝ =>
        (ofLp p.1 ⬝ᵥ S'⁻¹ *ᵥ ofLp p.1, ofLp p.1 ⬝ᵥ p.2 *ᵥ ofLp p.1) := by fun_prop
    have : Function.uncurry g = (fun x : ℝ × ℝ => x.1 * x.2⁻¹) ∘
        (fun p : EuclideanSpace ℝ c × Matrix c c ℝ =>
          (ofLp p.1 ⬝ᵥ S'⁻¹ *ᵥ ofLp p.1, ofLp p.1 ⬝ᵥ p.2 *ᵥ ofLp p.1)) ∘
        (fun p : EuclideanSpace ℝ c × Matrix c c ℝ => (p.1, p.2⁻¹)) := rfl
    rw [this]
    exact (measurable_fst.mul measurable_snd.inv).comp
      (hcont.measurable.comp (measurable_fst.prodMk (wsh_measurable_inv.comp measurable_snd)))
  have hsec := wsh_map_prod_section (multivariateGaussian (0 : EuclideanSpace ℝ c) S)
    (wishart (Fin (Fintype.card r - 1)) S') (chiSq k) hgm (hq0.mono fun z hz => by
      have hz' : ofLp z ≠ 0 := by
        intro h0; apply hz; simp only [q, h0, zero_dotProduct]
      have hS' : S'.PosDef := hS.smul (inv_pos.mpr hn1pos)
      have h := theorem_11_11 (r := Fin (Fintype.card r - 1)) (by simp; omega) hS' hz'
      rw [Fintype.card_fin, show Fintype.card r - 1 - Fintype.card c + 1 = k by omega] at h
      exact h)
  -- the joint law of `(Q, V)` is `χ²_m ⊗ χ²_{n−m}`
  have hQV : ν.map (fun y => (q (Zv y), g (Zv y) (wishSampleCov y))) =
      (chiSq (Fintype.card c)).prod (chiSq k) := by
    have e : (fun y => (q (Zv y), g (Zv y) (wishSampleCov y))) =
        Prod.map q id ∘ (fun p => (p.1, g p.1 p.2)) ∘ fun y => (Zv y, wishSampleCov y) := rfl
    have hpair : Measurable (fun p : EuclideanSpace ℝ c × Matrix c c ℝ => (p.1, g p.1 p.2)) :=
      measurable_fst.prodMk hgm
    have hZS : Measurable (fun y => (Zv y, wishSampleCov y)) := hZm.prodMk hSm
    rw [e, ← Measure.map_map (hqm.prodMap measurable_id) (hpair.comp hZS),
      ← Measure.map_map hpair hZS, hjoint, hsec,
      ← Measure.map_prod_map _ _ hqm measurable_id, hQ.map_eq, Measure.map_id]
  -- `T² = m(n − 1)/(n − m) · (Q/m)/(V/(n − m))` whenever `Q ≠ 0`
  have hTm : Measurable (wishHotelling μ : EuclideanSpace ℝ (r × c) → ℝ) := by
    have hD : Measurable fun y : EuclideanSpace ℝ (r × c) => fun a => wishMean y a - μ a := by
      unfold wishMean; fun_prop
    have hcont : Continuous fun p : (c → ℝ) × Matrix c c ℝ => p.1 ⬝ᵥ p.2 *ᵥ p.1 := by
      fun_prop
    unfold wishHotelling
    exact measurable_const.mul (hcont.measurable.comp (hD.prodMk (wsh_measurable_inv.comp hSm)))
  have hae : ∀ᵐ y ∂ν, q (Zv y) ≠ 0 := by
    have := hZ.map_eq
    rw [← this] at hq0
    exact ae_of_ae_map hZm.aemeasurable hq0
  set F : ℝ × ℝ → ℝ := fun p => m * (n - 1) / (n - m) * ((p.1 / m) / (p.2 / k))
  refine ⟨hTm.aemeasurable, ?_⟩
  have hcongr : ν.map (wishHotelling μ) =
      ν.map (F ∘ fun y => (q (Zv y), g (Zv y) (wishSampleCov y))) := by
    refine Measure.map_congr (hae.mono fun y hy => ?_)
    set D : c → ℝ := fun a => wishMean y a - μ a
    set x := D ⬝ᵥ (wishSampleCov y)⁻¹ *ᵥ D
    have hzD : ofLp (Zv y) = √n • D := by
      ext a; simp [Zv, D]
    have hsq : √n * √n = n := Real.mul_self_sqrt hn.le
    have hZW : ofLp (Zv y) ⬝ᵥ (wishSampleCov y)⁻¹ *ᵥ ofLp (Zv y) = n * x := by
      rw [hzD, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, hsq]
    have hZS : ofLp (Zv y) ⬝ᵥ S'⁻¹ *ᵥ ofLp (Zv y) = (n - 1) * q (Zv y) := by
      rw [hS'inv, smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [Function.comp_apply, F, g, hZW, hZS, hkm]
    rw [show wishHotelling μ y = n * x from rfl]
    rcases eq_or_ne x 0 with hx | hx
    · simp [hx]
    · have hnm : n - m ≠ 0 := by linarith
      field_simp
  have hQVm : Measurable (fun y => (q (Zv y), g (Zv y) (wishSampleCov y))) :=
    (hqm.comp hZm).prodMk (hgm.comp (hZm.prodMk hSm))
  have hFm : Measurable F := by simp only [F]; fun_prop
  rw [hcongr, ← Measure.map_map hFm hQVm, hQV, fDist, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-! ### Definition 11.2 and Theorem 11.10 (proved in F3) -/

/-- **Hansen, Definition 11.2** (p. 329): `W_m(n, Σ)` is the law of `Y'Y` for an `n × m` matrix
`Y ~ N(0, Iₙ ⊗ Σ)` (F3's `wishart`; the definition needs mean zero, F3
`wish_def_printed_false`). -/
theorem def_11_2 (S : Matrix c c ℝ) :
    wishart r S = (multivariateGaussian 0 ((1 : Matrix r r ℝ) ⊗ₖ S)).map wishartStat := rfl

/-- **Hansen, Theorem 11.10** (p. 329): `Σ̂ ~ W_m(n − 1, Σ/(n − 1))` for independent `N(μ, Σ)`
rows (proved in F3 as `wish_sampleCov`). -/
theorem theorem_11_10 [Nonempty r] (μ : c → ℝ) {S : Matrix c c ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)).map wishSampleCov =
      wishart (Fin (Fintype.card r - 1)) (((Fintype.card r : ℝ) - 1)⁻¹ • S) :=
  wish_sampleCov μ hS

/-- **Hansen, Theorem 11.12, printed scaling refuted** (p. 330): the printed law
`m/((n − m)(n − 1)) F(m, n − m)` fails already at `m = 1`, `n ≥ 3` (F3
`wish_hotelling_printed_false`; the correct law is `theorem_11_12`). -/
theorem theorem_11_12_printed_false (hn : 3 ≤ Fintype.card r) (μ0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ¬ HasLaw (wishHotelling fun _ : Fin 1 ↦ μ0)
      ((fDist 1 (Fintype.card r - 1)).map fun x ↦
        1 / (((Fintype.card r : ℝ) - 1) * ((Fintype.card r : ℝ) - 1)) * x)
      (multivariateGaussian (wishRowMean fun _ ↦ μ0)
        ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) :=
  wish_hotelling_printed_false hn μ0 hσ

end Hansen.MultivariateRegression
