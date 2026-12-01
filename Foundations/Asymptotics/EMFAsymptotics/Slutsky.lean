/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.StochasticOrder
import EMFAsymptotics.CLT

/-!
# Slutsky's theorem with random matrices (Hayashi Lemma 2.4, pp. 92–93; Hansen §§6.5, 7.3)

Random vectors live in `EuclideanSpace ℝ ι`; a random matrix `Aₙ` acts on them through
`mulVecE A x = Ax`; `Aₙ →p A` is element-by-element convergence (`PlimMat`). No measurability of
the random matrices is assumed, only of the products whose laws are taken.

* `lemma_2_4_a`, `eq_2_1_7`: `xₙ →d x`, `yₙ →p α` give `xₙ + yₙ →d x + α` (Mathlib's
  Slutsky theorem `add_of_tendstoInMeasure_const`; also Hansen's `Zₙ + aₙ →d Z + a`).
* `lemma_2_4_b`, `eq_2_1_8`: `xₙ →d x`, `yₙ →p 0` give `yₙ'xₙ →p 0`; replacing `yₙ` by its
  plim does not change the limit of `yₙ'xₙ`.
* `slutsky_isop_mulVecE`: `Dₙ →p 0` and `xₙ →d x` give `Dₙxₙ →p 0` (`o_p(1) O_p(1)` for matrices).
* `lemma_2_4_c` (proved from (a) and (b) as Hayashi's Review Question 2.1.3 asks):
  `Aₙ →p A`, `xₙ →d x` give `Aₙxₙ →d Ax`; with `x ~ N(0, Σ)` the limit is `N(0, AΣA')`
  (`lemma_2_4_c_gaussian`, via `slutsky_map_multivariateGaussian_mulVecE`, the general-index form of
  Miao's `gm_map_multivariateGaussian`).
* `slutsky_quadForm`: the Wald step `Zₙ'WₙZₙ →d Z'WZ` for `Wₙ →p W`; `lemma_2_4_d`:
  `xₙ'Aₙ⁻¹xₙ →d x'A⁻¹x` for `Aₙ →p A` nonsingular.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The action `x ↦ Ax` of a matrix on Euclidean vectors. -/
def mulVecE (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (A.mulVec x.ofLp)

omit [Fintype ι] in
/-- The coordinates of `Ax`. -/
theorem slutsky_mulVecE_apply (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (i : ι) :
    mulVecE A x i = ∑ j, A i j * x j := rfl

omit [Fintype ι] in
/-- `x ↦ Ax` is continuous. -/
theorem slutsky_continuous_mulVecE (A : Matrix ι κ ℝ) : Continuous (mulVecE A) :=
  (PiLp.continuous_toLp 2 _).comp
    (Continuous.matrix_mulVec continuous_const (PiLp.continuous_ofLp 2 _))

omit [Fintype ι] in
/-- `(A − B)x = Ax − Bx`. -/
theorem slutsky_mulVecE_sub (A B : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    mulVecE (A - B) x = mulVecE A x - mulVecE B x := by
  simp [mulVecE, Matrix.sub_mulVec]

/-- The Euclidean norm is at most the `ℓ¹` norm. -/
theorem slutsky_norm_le_sum_abs_euclidean (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt ((∑ i, ‖x i‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)
    _ = ∑ i, |x i| := by
        rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg _)]
        simp [Real.norm_eq_abs]

/-- `‖Ax‖ ≤ (∑ᵢⱼ |Aᵢⱼ|) ‖x‖`. -/
theorem slutsky_norm_mulVecE_le (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ‖mulVecE A x‖ ≤ (∑ i, ∑ j, |A i j|) * ‖x‖ := by
  refine (slutsky_norm_le_sum_abs_euclidean _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [slutsky_mulVecE_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := PiLp.norm_apply_le x j
  simpa [Real.norm_eq_abs] using this

/-- A finite sum of real `o_p(1)` terms is `o_p(1)`. -/
theorem slutsky_isop_finset_sum {α : Type*} (s : Finset α) {P : Measure Ω} {u : α → ℕ → Ω → ℝ}
    (hu : ∀ a ∈ s, TendstoInMeasure P (u a) atTop 0) :
    TendstoInMeasure P (fun n ω => ∑ a ∈ s, u a n ω) atTop 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact modes_tendstoInMeasure_of_tendsto_const (P := P) (a := fun _ => (0 : ℝ))
        tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact stochorder_isop_add (hu a (Finset.mem_insert_self a s))
      (ih fun b hb => hu b (Finset.mem_insert_of_mem hb))

/-- Element-by-element `Dₙ →p 0` and `xₙ →d x` give `Dₙxₙ →p 0` (`o_p(1) O_p(1) = o_p(1)` for a
random matrix times a random vector; no measurability of `Dₙ` needed). -/
theorem slutsky_isop_mulVecE {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → EuclideanSpace ℝ κ} {X' : Ω' → EuclideanSpace ℝ κ}
    (hX : TendstoInDistribution X atTop X' (fun _ => P) P') {D : ℕ → Ω → Matrix ι κ ℝ}
    (hD : PlimMat P D 0) :
    TendstoInMeasure P (fun n ω => mulVecE (D n ω) (X n ω)) atTop 0 := by
  have hu : TendstoInMeasure P (fun n ω => ∑ i, ∑ j, |D n ω i j|) atTop 0 :=
    slutsky_isop_finset_sum _ fun i _ => slutsky_isop_finset_sum _ fun j _ => by
      have h := tendstoInMeasure_iff_norm.1 (hD i j)
      rw [tendstoInMeasure_iff_norm]
      simpa [Real.norm_eq_abs] using h
  refine stochorder_isop_of_norm_le_mul (v := fun n ω => ‖X n ω‖) hu
    (fun ε hε => ((stochorder_isOpOne_of_tendstoInDistribution hX) ε hε).imp
      fun M hM => by simpa using hM)
    fun n ω => ?_
  rw [abs_norm, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg _)]
  exact slutsky_norm_mulVecE_le _ _

/-- Hayashi, **Lemma 2.4 (a)** (p. 92; Slutsky): `xₙ →d x`, `yₙ →p α` give
`xₙ + yₙ →d x + α`; also Hansen's `Zₙ + aₙ →d Z + a`. -/
theorem lemma_2_4_a {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : ℕ → Ω → E} {X' : Ω' → E} {α : E}
    (hX : TendstoInDistribution X atTop X' (fun _ => P) P')
    (hY : TendstoInMeasure P Y atTop (fun _ => α)) (hYm : ∀ n, AEMeasurable (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω + Y n ω) atTop (fun ω => X' ω + α) (fun _ => P) P' :=
  hX.add_of_tendstoInMeasure_const hY hYm

/-- Hayashi, (2.1.7), p. 93: `xₙ →d x`, `yₙ →p 0` give `xₙ + yₙ →d x` (asymptotic
equivalence). -/
theorem eq_2_1_7 {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : ℕ → Ω → E} {X' : Ω' → E}
    (hX : TendstoInDistribution X atTop X' (fun _ => P) P')
    (hY : TendstoInMeasure P Y atTop (fun _ => 0)) (hYm : ∀ n, AEMeasurable (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω + Y n ω) atTop X' (fun _ => P) P' := by
  have h := lemma_2_4_a hX hY hYm
  simpa using h

/-- Hayashi, **Lemma 2.4 (b)** (p. 92): `xₙ →d x` and `yₙ →p 0` give `yₙ'xₙ →p 0`. -/
theorem lemma_2_4_b {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : ℕ → Ω → EuclideanSpace ℝ ι} {X' : Ω' → EuclideanSpace ℝ ι}
    (hX : TendstoInDistribution X atTop X' (fun _ => P) P')
    (hY : TendstoInMeasure P Y atTop 0) :
    TendstoInMeasure P (fun n ω => inner ℝ (Y n ω) (X n ω)) atTop 0 := by
  have hu : TendstoInMeasure P (fun n ω => ‖Y n ω‖) atTop 0 := by
    have h := tendstoInMeasure_iff_norm.1 hY
    rw [tendstoInMeasure_iff_norm]
    simpa using h
  refine stochorder_isop_of_norm_le_mul (v := fun n ω => ‖X n ω‖) hu
    (fun ε hε => ((stochorder_isOpOne_of_tendstoInDistribution hX) ε hε).imp
      fun M hM => by simpa using hM)
    fun n ω => ?_
  rw [abs_norm, abs_norm]
  exact norm_inner_le_norm _ _

/-- Hayashi, (2.1.8), p. 93: `xₙ →d x` and `yₙ →p α` give `yₙ'xₙ − α'xₙ →p 0`, i.e.
`yₙ'xₙ ~a α'xₙ`. -/
theorem eq_2_1_8 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : ℕ → Ω → EuclideanSpace ℝ ι} {X' : Ω' → EuclideanSpace ℝ ι}
    {α : EuclideanSpace ℝ ι} (hX : TendstoInDistribution X atTop X' (fun _ => P) P')
    (hY : TendstoInMeasure P Y atTop (fun _ => α)) :
    TendstoInMeasure P (fun n ω => inner ℝ (Y n ω) (X n ω) - inner ℝ α (X n ω)) atTop 0 := by
  have h := lemma_2_4_b hX (modes_tendstoInMeasure_iff_sub.1 hY)
  simpa [inner_sub_left] using h

omit [Fintype ι] in
/-- Hayashi, **Lemma 2.4 (c)** (p. 92), proved from parts (a) and (b) as in **Review Question
2.1.3** (p. 97): `xₙ →d x` and `Aₙ →p A` give `Aₙxₙ →d Ax`
(`Aₙxₙ = (Aₙ − A)xₙ + Axₙ`). -/
theorem lemma_2_4_c [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → EuclideanSpace ℝ κ} {X' : Ω' → EuclideanSpace ℝ κ}
    (hX : TendstoInDistribution X atTop X' (fun _ => P) P') {A : ℕ → Ω → Matrix ι κ ℝ}
    {A₀ : Matrix ι κ ℝ} (hA : PlimMat P A A₀)
    (hm : ∀ n, AEMeasurable (fun ω => mulVecE (A n ω) (X n ω)) P) :
    TendstoInDistribution (fun n ω => mulVecE (A n ω) (X n ω)) atTop
      (fun ω => mulVecE A₀ (X' ω)) (fun _ => P) P' := by
  have := Fintype.ofFinite ι
  have h1 := hX.continuous_comp (slutsky_continuous_mulVecE A₀)
  have hD : PlimMat P (fun n ω => A n ω - A₀) 0 := fun i j => by
    have h := modes_tendstoInMeasure_iff_sub.1 (hA i j)
    exact h
  have h2 := slutsky_isop_mulVecE hX hD
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hm
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [slutsky_mulVecE_sub]

/-- `⟪Mz, t⟫ = ⟪z, M't⟫`. -/
theorem slutsky_inner_mulVecE (M : Matrix ι κ ℝ) (z : EuclideanSpace ℝ κ) (t : EuclideanSpace ℝ ι) :
    inner ℝ (mulVecE M z) t = inner ℝ z (mulVecE M.transpose t) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, mulVecE, star_trivial]
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Hansen, Theorem 6.8 (6.5) and Hayashi, Lemma 2.4(c) (p. 92): linear images of normal vectors,
`Z ~ N(0, S) ⇒ MZ ~ N(0, MSM')`, for any finite index types (the `Fin` case is Miao's
`gm_map_multivariateGaussian`). -/
theorem slutsky_map_multivariateGaussian_mulVecE [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℝ) {S : Matrix κ κ ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (mulVecE M) =
      multivariateGaussian 0 (M * S * M.transpose) := by
  have hS' : (M * S * M.transpose).PosSemidef := by
    have := hS.mul_mul_conjTranspose_same M
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hm : Measurable (mulVecE M) := (slutsky_continuous_mulVecE M).measurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [slutsky_inner_mulVecE]
  rw [← charFun_apply, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS']
  have key : (M.transpose.mulVec t.ofLp) ⬝ᵥ S.mulVec (M.transpose.mulVec t.ofLp) =
      t.ofLp ⬝ᵥ (M * S * M.transpose).mulVec t.ofLp := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec t.ofLp M,
      ← Matrix.mulVec_transpose]
  simp only [mulVecE, WithLp.ofLp_toLp, key, inner_zero_right]

/-- A limit in distribution may be replaced by the identity on its law. -/
theorem slutsky_tendstoInDistribution_id_of_hasLaw {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → E} {ν : Measure E}
    [IsProbabilityMeasure ν] (h : TendstoInDistribution X atTop Z (fun _ => P) P')
    (hZ : HasLaw Z ν P') : TendstoInDistribution X atTop id (fun _ => P) ν := by
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  have he : (⟨ν.map id, inferInstance⟩ : ProbabilityMeasure E) = ⟨P'.map Z, inferInstance⟩ :=
    Subtype.ext (show ν.map id = P'.map Z by rw [hZ.map_eq, Measure.map_id])
  rw [he]
  exact h.tendsto

/-- Hayashi, **Lemma 2.4 (c)** (p. 92), the normal case: if `xₙ →d x ~ N(0, Σ)` and `Aₙ →p A`
then `Aₙxₙ →d N(0, AΣA')` (Hayashi states `Σ = I`). -/
theorem lemma_2_4_c_gaussian [DecidableEq ι] [DecidableEq κ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ κ} {S : Matrix κ κ ℝ}
    (hS : S.PosSemidef)
    (hX : TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 S))
    {A : ℕ → Ω → Matrix ι κ ℝ} {A₀ : Matrix ι κ ℝ} (hA : PlimMat P A A₀)
    (hm : ∀ n, AEMeasurable (fun ω => mulVecE (A n ω) (X n ω)) P) :
    TendstoInDistribution (fun n ω => mulVecE (A n ω) (X n ω)) atTop id (fun _ => P)
      (multivariateGaussian 0 (A₀ * S * A₀.transpose)) := by
  have h := lemma_2_4_c hX hA hm
  exact slutsky_tendstoInDistribution_id_of_hasLaw h
    ⟨(slutsky_continuous_mulVecE A₀).aemeasurable, slutsky_map_multivariateGaussian_mulVecE A₀ hS⟩

/-- Hansen, §7.16 (the Wald statistic step) and Hayashi, Lemma 2.4(d): if `Zₙ →d Z` and
`Wₙ →p W` then `Zₙ'WₙZₙ →d Z'WZ`. -/
theorem slutsky_quadForm {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ℕ → Ω → EuclideanSpace ℝ ι} {Z' : Ω' → EuclideanSpace ℝ ι}
    (hZ : TendstoInDistribution Z atTop Z' (fun _ => P) P') {W : ℕ → Ω → Matrix ι ι ℝ}
    {W₀ : Matrix ι ι ℝ} (hW : PlimMat P W W₀)
    (hm : ∀ n, AEMeasurable (fun ω => inner ℝ (Z n ω) (mulVecE (W n ω) (Z n ω))) P) :
    TendstoInDistribution (fun n ω => inner ℝ (Z n ω) (mulVecE (W n ω) (Z n ω))) atTop
      (fun ω => inner ℝ (Z' ω) (mulVecE W₀ (Z' ω))) (fun _ => P) P' := by
  have h1 := hZ.continuous_comp (g := fun z => inner ℝ z (mulVecE W₀ z))
    (continuous_id.inner (slutsky_continuous_mulVecE W₀))
  have hD : PlimMat P (fun n ω => W n ω - W₀) 0 := fun i j => by
    have h := modes_tendstoInMeasure_iff_sub.1 (hW i j)
    exact h
  have h2 := slutsky_isop_mulVecE hZ hD
  have hu : TendstoInMeasure P (fun n ω => ‖mulVecE (W n ω - W₀) (Z n ω)‖) atTop 0 := by
    have h := tendstoInMeasure_iff_norm.1 h2
    rw [tendstoInMeasure_iff_norm]
    simpa using h
  have h3 := stochorder_isop_of_norm_le_mul (W := fun n ω => inner ℝ (Z n ω) (mulVecE (W n ω - W₀)
      (Z n ω)))
    (v := fun n ω => ‖Z n ω‖) hu
    (fun ε hε => ((stochorder_isOpOne_of_tendstoInDistribution hZ) ε hε).imp
      fun M hM => by simpa using hM)
    fun n ω => by
      rw [abs_norm, abs_norm, mul_comm]
      exact norm_inner_le_norm _ _
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hm
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [slutsky_mulVecE_sub, inner_sub_right]

/-- Hayashi, **Lemma 2.4 (d)** (p. 93): `xₙ →d x` and `Aₙ →p A` with `A` nonsingular give
`xₙ'Aₙ⁻¹xₙ →d x'A⁻¹x`. -/
theorem lemma_2_4_d [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → EuclideanSpace ℝ ι} {X' : Ω' → EuclideanSpace ℝ ι}
    (hX : TendstoInDistribution X atTop X' (fun _ => P) P') {A : ℕ → Ω → Matrix ι ι ℝ}
    {A₀ : Matrix ι ι ℝ} (hA : PlimMat P A A₀) (hA₀ : A₀.det ≠ 0)
    (hm : ∀ n, AEMeasurable (fun ω => inner ℝ (X n ω) (mulVecE (A n ω)⁻¹ (X n ω))) P) :
    TendstoInDistribution (fun n ω => inner ℝ (X n ω) (mulVecE (A n ω)⁻¹ (X n ω))) atTop
      (fun ω => inner ℝ (X' ω) (mulVecE A₀⁻¹ (X' ω))) (fun _ => P) P' :=
  slutsky_quadForm hX (cmt_plimMat_inv hA hA₀) hm

end Econometrics.Asymptotics
