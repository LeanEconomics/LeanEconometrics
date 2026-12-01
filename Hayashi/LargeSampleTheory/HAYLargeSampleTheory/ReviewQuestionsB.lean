/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.ModifiedQ
import HAYLargeSampleTheory.ExercisesB
import HAYLargeSampleTheory.TimeRegressions
import HAYLargeSampleTheory.Projection
import EMFSamplingDistributions.Noncentral

/-!
# Derivations and Review Questions of Chapter 2 (second part)

Hayashi, *Econometrics* (2000), §§2.3–2.12, pp. 111–164.

Proved here:
* (2.3.1)–(2.3.2), pp. 111–112: if `E(εᵢ | ℱ i) = 0` for an information set containing `xᵢ`, then
  `gᵢ = xᵢεᵢ` is an m.d.s. (`eq_2_3_2`); (2.3.3): with a constant regressor, `{gᵢ}` an m.d.s.
  makes `{εᵢ}` an m.d.s. with respect to its own past (`eq_2_3_3`);
* (2.4.6), p. 121: if `tₖ →d N(μ, 1)` along a Pitman drift, the power of the two-sided test
  converges to `Prob(|x| > c)`, `x ~ N(μ, 1)` (`eq_2_4_6`); the Wald statistic under local
  alternatives (`√n(Rb − r) →d N(δ, RAvar(b)R')`) converges to the noncentral `χ²(#r, λ)`,
  `λ = δ'(RAvar(b)R')⁻¹δ` (`eq_2_4_wald_local`), whose upper tail increases with `λ`
  (`F3.nc_power_mono`);
* Review Question 2.9.4 (a)–(b): in `yᵢ = xᵢ'β + zᵢ'δ + εᵢ` with `E(xᵢεᵢ) = 0`, `E(zᵢxᵢ') = 0`,
  the coefficient of `xᵢ` is `β` both in the projection on `(xᵢ, zᵢ)` (`review_2_9_4_a`) and in
  the projection on `xᵢ` alone (`review_2_9_4_b`);
* Review Question 2.6.5: with a constant among the regressors, under the hypotheses of
  Proposition 2.5 and the null that the `K − 1` slopes are zero, `nR² →d χ²(K − 1)`
  (`review_2_6_5`), via `nR² = W·n/(n − K + W)` with `W = (SSR_R − SSR_U)/s²` (Chapter 1's
  `rls_constant_only`, Analytical Exercise 5);
* Review Question 2.12.2 (second part): with `vₙ →d N(0, V)`, `V ≠ σ²Q`, and `s² →p σ²`, the
  `t`-values are asymptotically normal with variance `(Q⁻¹VQ⁻¹)ⱼⱼ/(σ²(Q⁻¹)ⱼⱼ)`, not unity
  (`review_2_12_2_t`), via the scalar Slutsky step `rqb_div_sqrt`.
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.SamplingDistributions
open Hayashi.FiniteSampleOLS
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {k : Type*} [Fintype k]
  [DecidableEq k]

/-! ### (2.3.1)–(2.3.3) -/

omit [DecidableEq k] in
/-- Hayashi, (2.3.1)–(2.3.2), pp. 111–112: if `E(εᵢ | ℱ i) = 0`, where the information `ℱ i`
contains `xᵢ` (and `εᵢ` is known at `i + 1`), then `gᵢ = xᵢεᵢ` is a martingale difference
sequence ("by the Law of Iterated Expectations"). -/
theorem eq_2_3_2 [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ε : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hx : ∀ i, StronglyMeasurable[ℱ i] (x i))
    (hε : ∀ i, StronglyMeasurable[ℱ (i + 1)] (ε i)) (hx2 : ∀ i, MemLp (x i) 2 P)
    (hε2 : ∀ i, MemLp (ε i) 2 P) (h0 : ∀ i, P[ε i | ℱ i] =ᵐ[P] 0) :
    IsMDSVec P ℱ (fun i ω => ε i ω • x i ω) := by
  intro a
  have hxa : ∀ i, StronglyMeasurable[ℱ i] (fun ω => x i ω a) := fun i =>
    ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable (hx i)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · change StronglyMeasurable[ℱ (i + 1)] fun ω => ε i ω * x i ω a
    exact (hε i).mul ((hxa i).mono (ℱ.mono (Nat.le_succ i)))
  · exact (hε2 i).integrable_mul ((hx2 i).eval_piLp a)
  · change P[fun ω => ε i ω * x i ω a | ℱ i] =ᵐ[P] 0
    have h1 := condExp_mul_of_stronglyMeasurable_left (hxa i)
      (((hx2 i).eval_piLp a).integrable_mul (hε2 i)) ((hε2 i).integrable one_le_two)
    have he : (fun ω => ε i ω * x i ω a) = (fun ω => x i ω a) * ε i := by
      funext ω
      simp [mul_comm]
    rw [he]
    filter_upwards [h1, h0 i] with ω h1ω h2ω
    rw [h1ω, Pi.mul_apply, h2ω]
    simp

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, (2.3.3), p. 112: if a regressor is the constant `1` and `{gᵢ}` is an m.d.s. (with
respect to some filtration, as in Assumption 2.5), then `{εᵢ}` is a scalar m.d.s. with respect to
its own past, `E(εᵢ | εᵢ₋₁, …, ε₁) = 0` (the Law of Iterated Expectations). -/
theorem eq_2_3_3 [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ε : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {a₀ : k} (hone : ∀ i ω, x i ω a₀ = 1)
    (hg : IsMDSVec P ℱ (fun i ω => ε i ω • x i ω)) (hεm : ∀ i, Measurable (ε i)) :
    IsMDS P (pastFiltration ε hεm) ε := by
  have he : (fun i ω => (ε i ω • x i ω) a₀) = ε := by
    funext i ω
    simp [hone]
  have h1 : IsMDS P ℱ ε := by
    have := hg a₀
    rwa [he] at this
  refine mds_of_le h1 (fun i => ?_) fun i =>
    (mds_measurable_pastFiltration hεm i).stronglyMeasurable
  refine iSup₂_le fun j hj => ?_
  have hjm : Measurable[ℱ i] (ε j) :=
    ((h1.1 j).mono (ℱ.mono (Nat.succ_le_of_lt (Set.mem_Iio.1 hj)))).measurable
  exact hjm.comap_le

/-! ### (2.4.6): asymptotic power, and the noncentral `χ²` -/

/-- Hayashi, (2.4.6), p. 121: if the `t`-ratio converges in distribution to `N(μ, 1)` (along a
Pitman drift, (2.4.4)–(2.4.5)), the power of the test that rejects when `|tₖ| > c` converges to
`Prob(|x| > c)`, `x ~ N(μ, 1)`. -/
theorem eq_2_4_6 {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {T : ℕ → Ω' → ℝ} {μ c : ℝ}
    (hT : TendstoInDistribution T atTop id (fun _ => Q) (gaussianReal μ 1)) :
    Tendsto (fun n => Q {ω | c < |T n ω|}) atTop (𝓝 (gaussianReal μ 1 {x | c < |x|})) := by
  have hns := nullSingletonClass_gaussianReal (μ := μ) (v := 1) one_ne_zero
  have hopen : IsOpen {x : ℝ | c < |x|} := isOpen_lt continuous_const continuous_abs
  have hfr : (gaussianReal μ 1) (frontier {x : ℝ | c < |x|}) = 0 := by
    refine measure_mono_null (t := {c, -c}) (fun x hx => ?_) ((Set.toFinite _).measure_zero _)
    have h1 : c = |x| := frontier_lt_subset_eq continuous_const continuous_abs hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases abs_choice x with h | h
    · left
      linarith
    · right
      linarith
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hT.tendsto
    (E := {x : ℝ | c < |x|}) (by simpa using hfr)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at h1
  refine h1.congr fun n => ?_
  rw [Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable n) hopen.measurableSet]
  rfl

/-- Hayashi, p. 121: "the Wald statistic converges to a distribution called noncentral
chi-squared". If `cₙ →d N(δ, Q)` (e.g. `cₙ = √n(Rb − r)` along local alternatives
`Rβ⁽ⁿ⁾ − r = δ/√n`), `Q` positive definite and `Qₙ →p Q`, then
`cₙ'Qₙ⁻¹cₙ →d χ²(#r, λ)` with `λ = δ'Q⁻¹δ`. -/
theorem eq_2_4_wald_local {q : Type*} [Fintype q] [DecidableEq q] [IsProbabilityMeasure P]
    {Q₀ : Matrix q q ℝ} (hQ : Q₀.PosDef) {δ : EuclideanSpace ℝ q}
    [IsProbabilityMeasure (ncChiSq (Fintype.card q) (δ.ofLp ⬝ᵥ (Q₀⁻¹ *ᵥ δ.ofLp)))]
    {c : ℕ → Ω → EuclideanSpace ℝ q}
    (hc : TendstoInDistribution c atTop id (fun _ => P) (multivariateGaussian δ Q₀))
    {Qn : ℕ → Ω → Matrix q q ℝ} (hQn : PlimMat P Qn Q₀)
    (hm : ∀ n, AEMeasurable (fun ω => inner ℝ (c n ω) (mulVecE (Qn n ω)⁻¹ (c n ω))) P) :
    TendstoInDistribution (fun n ω => inner ℝ (c n ω) (mulVecE (Qn n ω)⁻¹ (c n ω))) atTop id
      (fun _ => P) (ncChiSq (Fintype.card q) (δ.ofLp ⬝ᵥ (Q₀⁻¹ *ᵥ δ.ofLp))) := by
  have h1 := lemma_2_4_d hc hQn (Econometrics.MatrixAlgebra.theorem_A_4_2 hQ).1 hm
  refine slutsky_tendstoInDistribution_id_of_hasLaw h1 ?_
  have h2 := nc_quadForm_multivariateGaussian hQ (HasLaw.id (μ := multivariateGaussian δ Q₀))
  have he : (fun ω : EuclideanSpace ℝ q => WithLp.ofLp (id ω) ⬝ᵥ (Q₀⁻¹ *ᵥ WithLp.ofLp (id ω)))
      = fun z => inner ℝ (id z) (mulVecE Q₀⁻¹ (id z)) := by
    funext z
    simp only [id, EuclideanSpace.inner_eq_star_dotProduct, mulVecE, star_trivial]
    exact dotProduct_comm _ _
  rwa [he] at h2

/-! ### Review Question 2.9.4 -/

omit [DecidableEq k] in
/-- `∫ U·⟪v, w⟫ = Σₐ wₐ ∫ U vₐ` for square-integrable `U, v`. -/
theorem rqb_integral_inner [IsProbabilityMeasure P] {m : Type*} [Fintype m] {U : Ω → ℝ}
    {v : Ω → EuclideanSpace ℝ m} (hU : MemLp U 2 P) (hv : MemLp v 2 P)
    (w : EuclideanSpace ℝ m) :
    ∫ ω, U ω * inner ℝ (v ω) w ∂P = ∑ b, w b * ∫ ω, U ω * v ω b ∂P := by
  have he : (fun ω => U ω * inner ℝ (v ω) w) = fun ω => ∑ b, w b * (U ω * v ω b) := by
    funext ω
    rw [modq_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hi : ∀ b, Integrable (fun ω => w b * (U ω * v ω b)) P := fun b =>
    (hU.integrable_mul (hv.eval_piLp b)).const_mul (w b)
  rw [he, integral_finsetSum _ fun b _ => hi b]
  exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _

omit [DecidableEq k] in
/-- Hayashi, **Review Question 2.9.4 (a)** (p. 141): in `yᵢ = xᵢ'β + zᵢ'δ + εᵢ` with
`E(xᵢεᵢ) = 0`, `E(zᵢεᵢ) ≠ 0` allowed and `E(zᵢxᵢ') = 0`, the least squares projection of `yᵢ`
on `(xᵢ, zᵢ)` has `x`-coefficient `β`: the orthogonality conditions (2.9.5) hold for
`(β, δ + E(zz')⁻¹E(zε))` (the projection of `εᵢ` on `(xᵢ, zᵢ)` has zero `x`-coefficient). -/
theorem review_2_9_4_a [IsProbabilityMeasure P] {m : Type*} [Fintype m] [DecidableEq m]
    {y ε : Ω → ℝ} {x : Ω → EuclideanSpace ℝ k} {z : Ω → EuclideanSpace ℝ m}
    (hx : MemLp x 2 P) (hz : MemLp z 2 P) (hε : MemLp ε 2 P) {β : EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ m} (hy : ∀ ω, y ω = inner ℝ (x ω) β + inner ℝ (z ω) δ + ε ω)
    (hxε : ∀ a, ∫ ω, x ω a * ε ω ∂P = 0) (hzx : ∀ b a, ∫ ω, z ω b * x ω a ∂P = 0)
    (hzz : (Matrix.of fun b b' => ∫ ω, z ω b * z ω b' ∂P).det ≠ 0) :
    (∀ a, ∫ ω, x ω a * (y ω - inner ℝ (x ω) β - inner ℝ (z ω) (δ +
      mulVecE (Matrix.of fun b b' => ∫ ω, z ω b * z ω b' ∂P)⁻¹
        (WithLp.toLp 2 fun b => ∫ ω, z ω b * ε ω ∂P))) ∂P = 0) ∧
    (∀ b, ∫ ω, z ω b * (y ω - inner ℝ (x ω) β - inner ℝ (z ω) (δ +
      mulVecE (Matrix.of fun b b' => ∫ ω, z ω b * z ω b' ∂P)⁻¹
        (WithLp.toLp 2 fun b => ∫ ω, z ω b * ε ω ∂P))) ∂P = 0) := by
  set M : Matrix m m ℝ := Matrix.of fun b b' => ∫ ω, z ω b * z ω b' ∂P
  set c : EuclideanSpace ℝ m := mulVecE M⁻¹ (WithLp.toLp 2 fun b => ∫ ω, z ω b * ε ω ∂P)
  have hres : ∀ ω, y ω - inner ℝ (x ω) β - inner ℝ (z ω) (δ + c) =
      ε ω - inner ℝ (z ω) c := fun ω => by
    rw [hy, inner_add_right]
    ring
  have hzc : MemLp (fun ω => inner ℝ (z ω) c) 2 P := proj_memLp_inner hz c
  have hi : ∀ (U : Ω → ℝ) (V : Ω → ℝ), MemLp U 2 P → MemLp V 2 P →
      Integrable (fun ω => U ω * V ω) P := fun U V hU hV => hU.integrable_mul hV
  refine ⟨fun a => ?_, fun b => ?_⟩
  · simp only [hres, mul_sub]
    rw [integral_sub (hi _ _ (hx.eval_piLp a) hε) (hi _ _ (hx.eval_piLp a) hzc),
      hxε a, rqb_integral_inner (hx.eval_piLp a) hz c]
    simp only [show ∀ b, ∫ ω, x ω a * z ω b ∂P = 0 from fun b => by
      rw [← hzx b a]
      exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)]
    simp
  · simp only [hres, mul_sub]
    rw [integral_sub (hi _ _ (hz.eval_piLp b) hε) (hi _ _ (hz.eval_piLp b) hzc),
      rqb_integral_inner (hz.eval_piLp b) hz c]
    have hMc : M *ᵥ c.ofLp = fun b => ∫ ω, z ω b * ε ω ∂P := by
      simp only [c, mulVecE, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hzz), Matrix.one_mulVec]
    have h1 := congrFun hMc b
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at h1
    rw [← h1, sub_eq_zero]
    exact Finset.sum_congr rfl fun b' _ => mul_comm _ _

omit [DecidableEq k] in
/-- Hayashi, **Review Question 2.9.4 (b)** (p. 141): under the same conditions the projection of
`yᵢ` on `xᵢ` alone also has coefficient `β` (`zᵢ'δ + εᵢ` is orthogonal to `xᵢ`). -/
theorem review_2_9_4_b [IsProbabilityMeasure P] {m : Type*} [Fintype m]
    {y ε : Ω → ℝ} {x : Ω → EuclideanSpace ℝ k} {z : Ω → EuclideanSpace ℝ m}
    (hx : MemLp x 2 P) (hz : MemLp z 2 P) (hε : MemLp ε 2 P) {β : EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ m} (hy : ∀ ω, y ω = inner ℝ (x ω) β + inner ℝ (z ω) δ + ε ω)
    (hxε : ∀ a, ∫ ω, x ω a * ε ω ∂P = 0) (hzx : ∀ b a, ∫ ω, z ω b * x ω a ∂P = 0) (a : k) :
    ∫ ω, x ω a * (y ω - inner ℝ (x ω) β) ∂P = 0 := by
  have hres : ∀ ω, x ω a * (y ω - inner ℝ (x ω) β) =
      x ω a * inner ℝ (z ω) δ + x ω a * ε ω := fun ω => by
    rw [hy]
    ring
  have hi : ∀ (U : Ω → ℝ) (V : Ω → ℝ), MemLp U 2 P → MemLp V 2 P →
      Integrable (fun ω => U ω * V ω) P := fun U V hU hV => hU.integrable_mul hV
  simp only [hres]
  rw [integral_add (hi _ _ (hx.eval_piLp a) (proj_memLp_inner hz δ))
    (hi _ _ (hx.eval_piLp a) hε), hxε a, rqb_integral_inner (hx.eval_piLp a) hz δ]
  simp only [show ∀ b, ∫ ω, x ω a * z ω b ∂P = 0 from fun b => by
    rw [← hzx b a]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)]
  simp

/-! ### Review Question 2.12.2 -/

/-- Lemma 2.4(c) for a scalar ratio: if `Xₙ →d N(0, v)` (`v > 0`) and `Dₙ →p d > 0`, then
`Xₙ/√Dₙ →d N(0, v/d)`. -/
theorem rqb_div_sqrt {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X D : ℕ → Ω' → ℝ} {v d : ℝ} (hv : 0 < v) (hd : 0 < d)
    (hX : TendstoInDistribution X atTop id (fun _ => Q) (gaussianReal 0 v.toNNReal))
    (hD : TendstoInMeasure Q D atTop (fun _ => d)) (hDm : ∀ n, Measurable (D n)) :
    TendstoInDistribution (fun n ω => X n ω / √(D n ω)) atTop id (fun _ => Q)
      (gaussianReal 0 (v / d).toNNReal) := by
  have hc : ContinuousAt (fun z : ℝ => (√z)⁻¹) d :=
    (Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_ne_zero'.2 hd)
  have hU := theorem_6_6 hD hc
  have hUm : ∀ n, AEMeasurable (fun ω => (√(D n ω))⁻¹) Q := fun n =>
    (Real.continuous_sqrt.measurable.comp (hDm n)).inv.aemeasurable
  have h1 := hX.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd) hU hUm
  have hlaw : HasLaw (fun z : ℝ => id z * (√d)⁻¹) (gaussianReal 0 (v / d).toNNReal)
      (gaussianReal 0 v.toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun z : ℝ => id z * (√d)⁻¹) = (· * (√d)⁻¹) from rfl,
      gaussianReal_map_mul_const, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv.le,
      Real.coe_toNNReal _ (div_pos hv hd).le, inv_pow, Real.sq_sqrt hd.le]
    ring
  exact (slutsky_tendstoInDistribution_id_of_hasLaw h1 hlaw).congr
    (fun n => Eventually.of_forall fun ω => by simp [div_eq_mul_inv]) .rfl

/-- Hayashi, **Review Question 2.12.2** (p. 164), the `t`-values: if `vₙ →d N(0, V)` with
`V ≠ σ²Q` (a general stationary, serially uncorrelated error) and `s² →p σ² > 0`, the `t`-value
for each coefficient of the time regression is asymptotically normal with variance
`(Q⁻¹VQ⁻¹)ⱼⱼ/(σ²(Q⁻¹)ⱼⱼ)`, "but the variance will not be unity". -/
theorem review_2_12_2_t [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hεm : ∀ i, Measurable (ε i))
    {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.PosSemidef)
    (hv : TendstoInDistribution (fun (n : ℕ) ω => ∑ i : Fin n, ε i ω • trendWeight n i) atTop id
      (fun _ => P) (multivariateGaussian 0 V)) {σ2 : ℝ} (hσ : 0 < σ2) (α δ : ℝ)
    (hs2 : TendstoInMeasure P (fun n ω => olsS2 (timeX n) (timeY n α δ fun i => ε i ω)) atTop
      (fun _ => σ2)) (j : Fin 2)
    (hVj : 0 < (((!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * V *
      (!![1, 1 / 2; 1 / 2, 1 / 3])⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) j j)) :
    TendstoInDistribution
      (fun n ω => tRatio (timeX n) (timeY n α δ fun i => ε i ω) j (![α, δ] j)) atTop id
      (fun _ => P) (gaussianReal 0 ((((!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
        V * (!![1, 1 / 2; 1 / 2, 1 / 3])⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) j j) /
          (σ2 * (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ j j)).toNNReal) := by
  have hQi := (Econometrics.MatrixAlgebra.theorem_A_4_2 time_Q_posDef).2
  have hQt : (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.transpose =
      (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hS : ((!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * V *
      (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).PosSemidef := by
    have h1 := hV.mul_mul_conjTranspose_same
      (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hQt] at h1
  have hb := time_review_2_12_2 hεm hV hv α δ
  have h1 := hb.continuous_comp (g := fun z => inner ℝ z (EuclideanSpace.single j (1 : ℝ)))
    (continuous_id.inner continuous_const)
  have hl := test_inner_gaussian hS (EuclideanSpace.single j (1 : ℝ))
  rw [test_single_quad] at hl
  have hX := slutsky_tendstoInDistribution_id_of_hasLaw h1 hl
  have hD := cmt_plim_mul hs2 (time_plim_Qinv P j j)
  have h2 := rqb_div_sqrt hVj (mul_pos hσ hQi.diag_pos) hX hD fun n =>
    (time_measurable_t hεm α δ n j).1.mul measurable_const
  refine setup_tendstoInDistribution_congr h2 2 (fun n hn ω => ?_)
    fun n => (time_measurable_t hεm α δ n j).2.aemeasurable
  rw [time_t_eq hn]
  simp [timeScaled, timeB, EuclideanSpace.inner_single_right]

/-! ### Review Question 2.6.5 -/

omit mΩ in
/-- With a constant first regressor the data matrix is `[1 ⋮ X₂]`. -/
theorem rqb_dataX_fromCols {k₂ : Type*} {x : ℕ → Ω → EuclideanSpace ℝ (Fin 1 ⊕ k₂)}
    (hone : ∀ t ω, x t ω (Sum.inl 0) = 1) (n : ℕ) (ω : Ω) :
    dataX x n ω = Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b)) := by
  ext i (a | b)
  · rw [Fin.fin_one_eq_zero a]
    simp [dataX, oneCol, hone]
  · simp [dataX]

omit mΩ in
/-- Hayashi, Review Question 2.6.5 (p. 130), the algebra: if `SSR_U ≠ 0` and `n ≠ K`,
`nR² = W·n/(n − K + W)` with `W = (SSR_R − SSR_U)/s²`, `SSR_R = Σ (yᵢ − ȳ)²` (regression on the
constant only). -/
theorem rqb_nR2_eq {k₂ : Type*} [Fintype k₂] [DecidableEq k₂] {n : ℕ} [NeZero n]
    (X₂ : Matrix (Fin n) k₂ ℝ)
    (hX : ((Matrix.fromCols (oneCol (Fin n)) X₂).transpose *
      Matrix.fromCols (oneCol (Fin n)) X₂).det ≠ 0) (yv : Fin n → ℝ)
    (hA : ssr (Matrix.fromCols (oneCol (Fin n)) X₂) yv
      (olsCoef (Matrix.fromCols (oneCol (Fin n)) X₂) yv) ≠ 0)
    (hN : (n : ℝ) - Fintype.card (Fin 1 ⊕ k₂) ≠ 0) :
    (n : ℝ) * rsq (Matrix.fromCols (oneCol (Fin n)) X₂) yv =
      (ssr (Matrix.fromCols (oneCol (Fin n)) X₂) yv
          (rlsCoef (Matrix.fromCols (oneCol (Fin n)) X₂) yv (rlsSlopeR k₂) 0) -
        ssr (Matrix.fromCols (oneCol (Fin n)) X₂) yv
          (olsCoef (Matrix.fromCols (oneCol (Fin n)) X₂) yv)) /
          olsS2 (Matrix.fromCols (oneCol (Fin n)) X₂) yv *
        ((n : ℝ) / ((n : ℝ) - Fintype.card (Fin 1 ⊕ k₂) +
          (ssr (Matrix.fromCols (oneCol (Fin n)) X₂) yv
              (rlsCoef (Matrix.fromCols (oneCol (Fin n)) X₂) yv (rlsSlopeR k₂) 0) -
            ssr (Matrix.fromCols (oneCol (Fin n)) X₂) yv
              (olsCoef (Matrix.fromCols (oneCol (Fin n)) X₂) yv)) /
            olsS2 (Matrix.fromCols (oneCol (Fin n)) X₂) yv)) := by
  set X := Matrix.fromCols (oneCol (Fin n)) X₂
  have hc := rls_constant_only X₂ hX yv
  have hW := rls_W_det_ne_zero X hX (rlsSlopeR k₂) (rls_slopeR_inj (k₂ := k₂))
  have hd := rls_ssr_diff X hX (rlsSlopeR k₂) hW yv 0
  set A := ssr X yv (olsCoef X yv)
  set T := ssr X yv (rlsCoef X yv (rlsSlopeR k₂) 0)
  have hTA : 0 ≤ T - A := by
    rw [hd.1, hc.2.2]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA0 : 0 < A := lt_of_le_of_ne (by
    change 0 ≤ (yv - X *ᵥ olsCoef X yv) ⬝ᵥ (yv - X *ᵥ olsCoef X yv)
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm hA)
  have hT0 : T ≠ 0 := by linarith
  have hs2 : olsS2 X yv = A / ((n : ℝ) - Fintype.card (Fin 1 ⊕ k₂)) := by
    rw [olsS2, Fintype.card_fin]
    rfl
  have hrsq : rsq X yv = 1 - A / T := by
    rw [rsq, ← hc.2.1]
    rfl
  rw [hrsq, hs2]
  set N := (n : ℝ) - Fintype.card (Fin 1 ⊕ k₂)
  have hden : N + (T - A) / (A / N) ≠ 0 := by
    rw [div_div_eq_mul_div]
    have : N + (T - A) * N / A = N * T / A := by field_simp; ring
    rw [this]
    exact div_ne_zero (mul_ne_zero hN hT0) hA0.ne'
  field_simp
  ring

/-- `R²` is a measurable function of the data. -/
theorem rqb_measurable_rsq {k : Type*} [Fintype k] [DecidableEq k] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (n : ℕ) : Measurable fun ω => rsq (dataX x n ω) (dataY y n ω) := by
  have hA : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => (p.1.transpose * p.1)⁻¹ :=
    setup_measurable_inv.comp (continuous_fst.matrix_transpose.matrix_mul continuous_fst).measurable
  have hb : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => olsCoef p.1 p.2 :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp
      (hA.prodMk (continuous_fst.matrix_transpose.matrix_mulVec continuous_snd).measurable)
  have he : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => olsResid p.1 p.2 := by
    have hc : Continuous fun z : (Matrix (Fin n) k ℝ × (Fin n → ℝ)) × (k → ℝ) =>
        z.1.2 - z.1.1 *ᵥ z.2 :=
      (continuous_snd.comp continuous_fst).sub
        ((continuous_fst.comp continuous_fst).matrix_mulVec continuous_snd)
    exact hc.measurable.comp (measurable_id.prodMk hb)
  have ht : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => tss p.2 := by
    unfold tss Hayashi.FiniteSampleOLS.sampleMean
    fun_prop
  have hr : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => rsq p.1 p.2 :=
    measurable_const.sub ((((continuous_fst.dotProduct continuous_snd :
      Continuous fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1 ⬝ᵥ q.2).measurable.comp
        (he.prodMk he))).div ht)
  have hX : Measurable fun ω => dataX x n ω :=
    Measurable.of_eval_matrix (fun ω => dataX x n ω) fun i a =>
      (covstat_measurable_coord a).comp (hx i)
  have hY : Measurable fun ω => dataY y n ω := measurable_pi_iff.2 fun i => hy i
  have h2 := Measurable.comp (f := fun ω => (dataX x n ω, dataY y n ω)) hr (hX.prodMk hY)
  exact h2

/-- Hayashi, **Review Question 2.6.5** (p. 130): for a regression with a constant
(`xᵢ = (1, xᵢ₂')'`), under the hypotheses of Proposition 2.5 and the null that the `K − 1`
slope coefficients are zero, `nR² →d χ²(K − 1)`. -/
theorem review_2_6_5 {k₂ : Type*} [Fintype k₂] [DecidableEq k₂] [Nonempty k₂]
    [IsProbabilityMeasure (chiSq (Fintype.card k₂))] [IsProbabilityMeasure P] {σ2 : ℝ}
    {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin 1 ⊕ k₂)}
    {β : EuclideanSpace ℝ (Fin 1 ⊕ k₂)} (hone : ∀ t ω, x t ω (Sum.inl 0) = 1)
    (h : OLSAssumptions P y x β) (h5 : Assumption25 P y x β) (h27 : Assumption27 P y x β σ2)
    (hnull : ∀ b, β (Sum.inr b) = 0) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * rsq (dataX x n ω) (dataY y n ω)) atTop
      id (fun _ => P) (chiSq (Fintype.card k₂)) := by
  set R := rlsSlopeR k₂
  have hinj : Function.Injective R.transpose.mulVec := by
    intro a b hab
    have : (a - b) ᵥ* R = 0 := by
      rw [Matrix.sub_vecMul, ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, hab, sub_self]
    exact sub_eq_zero.1 (rls_slopeR_inj _ this)
  have hR : R.rank = Fintype.card k₂ := by
    rw [← Matrix.rank_transpose]
    exact (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective R.transpose).2 hinj
  have h0 : mulVecE R β = (0 : EuclideanSpace ℝ k₂) := by
    ext b
    simp [R, rlsSlopeR, mulVecE, hnull]
  have hW := exercise_2_5 h h5 h27 R hR 0 h0
  have hWm := exb_measurable_stat h.meas_y h.meas_x R (0 : EuclideanSpace ℝ k₂)
  set W : ℕ → Ω → ℝ := fun n ω =>
    (ssr (dataX x n ω) (dataY y n ω) (rlsCoef (dataX x n ω) (dataY y n ω) R
      (0 : EuclideanSpace ℝ k₂).ofLp) -
      ssr (dataX x n ω) (dataY y n ω) (olsCoef (dataX x n ω) (dataY y n ω))) /
        olsS2 (dataX x n ω) (dataY y n ω) with hWdef
  set K : ℝ := (Fintype.card (Fin 1 ⊕ k₂) : ℝ)
  have hk : ∀ a : ℝ, TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => a) atTop (fun _ => a) := fun a =>
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have hinvn : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (n : ℝ)⁻¹) atTop (fun _ => 0) :=
    modes_tendstoInMeasure_of_tendsto_const
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hWn : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * W n ω) atTop (fun _ => 0) :=
    stochorder_isop_mul_isOpOne hinvn (stochorder_isOpOne_of_tendstoInDistribution hW)
  have hKn : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => K * (n : ℝ)⁻¹) atTop (fun _ => 0) := by
    have := cmt_plim_mul (hk K) hinvn
    rwa [mul_zero] at this
  have hden := cmt_plim_add (cmt_plim_add (hk 1) (cmt_plim_mul (hk (-1)) hKn)) hWn
  simp only [mul_zero, add_zero] at hden
  have hc := theorem_6_6 hden (continuousAt_inv₀ one_ne_zero)
  simp only [inv_one] at hc
  have hY := hW.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd) hc fun n =>
      ((measurable_const.add (measurable_const.mul measurable_const)).add
        (measurable_const.mul (hWm n))).inv.aemeasurable
  have hY' : TendstoInDistribution (fun (n : ℕ) ω => W n ω *
      (1 + -1 * (K * (n : ℝ)⁻¹) + (n : ℝ)⁻¹ * W n ω)⁻¹) atTop id (fun _ => P)
      (chiSq (Fintype.card k₂)) :=
    hY.congr (fun n => Eventually.of_forall fun ω => rfl) (ae_of_all _ fun ω => by simp)
  -- the bad events
  obtain ⟨hint, hσ⟩ := homo_integral_sq (h.meas_x 0) h27
  have hs2 := prop_2_2 h hint
  rw [hσ] at hs2
  have hs0 : Tendsto (fun n => P {ω | olsS2L y x n ω = 0}) atTop (𝓝 0) := by
    rw [tendstoInMeasure_iff_dist] at hs2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs2 σ2 h27.1)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    change olsS2L y x n ω = 0 at hω
    change σ2 ≤ dist (olsS2L y x n ω) σ2
    rw [hω, Real.dist_eq, zero_sub, abs_neg, abs_of_pos h27.1]
  have hdet := setup_prob_det_eq_zero (setup_plim_sxx h) h.rank
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hY' ?_ fun n => ?_
  · refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using hdet.add hs0) (Eventually.of_forall fun _ => zero_le) ?_)
    filter_upwards [eventually_gt_atTop (Fintype.card (Fin 1 ⊕ k₂))] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hgood
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hgood
    apply hω
    have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
    have : NeZero n := ⟨hn0.ne'⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hN : (n : ℝ) - K ≠ 0 := by
      have : K < (n : ℝ) := by
        change ((Fintype.card (Fin 1 ⊕ k₂) : ℕ) : ℝ) < n
        exact_mod_cast hn
      linarith
    have hXd := rqb_dataX_fromCols hone n ω
    have hX : ((Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b))).transpose
        * Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b))).det ≠ 0 := by
      rw [← hXd, homo_XtX, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hn') hgood.1
    have hA : ssr (Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b)))
        (dataY y n ω) (olsCoef (Matrix.fromCols (oneCol (Fin n))
          (Matrix.of fun i b => x i ω (Sum.inr b))) (dataY y n ω)) ≠ 0 := by
      intro hz
      apply hgood.2
      rw [← homo_olsS2_eq y x hn0 ω, hXd, olsS2]
      change ssr _ _ _ / _ = 0
      rw [hz, zero_div]
    have key := rqb_nR2_eq _ hX (dataY y n ω) hA hN
    simp only [Pi.sub_apply, hWdef]
    rw [hXd, key, WithLp.ofLp_zero]
    rw [sub_eq_zero]
    congr 1
    rw [show (1 + -1 * (K * (n : ℝ)⁻¹) + (n : ℝ)⁻¹ * ((ssr (Matrix.fromCols (oneCol (Fin n))
        (Matrix.of fun i b => x i ω (Sum.inr b))) (dataY y n ω) (rlsCoef (Matrix.fromCols
        (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b))) (dataY y n ω) R 0) -
      ssr (Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b)))
        (dataY y n ω) (olsCoef (Matrix.fromCols (oneCol (Fin n))
          (Matrix.of fun i b => x i ω (Sum.inr b))) (dataY y n ω))) /
        olsS2 (Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b)))
          (dataY y n ω))) = ((n : ℝ) - K + (ssr (Matrix.fromCols (oneCol (Fin n))
        (Matrix.of fun i b => x i ω (Sum.inr b))) (dataY y n ω) (rlsCoef (Matrix.fromCols
        (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b))) (dataY y n ω) R 0) -
      ssr (Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b)))
        (dataY y n ω) (olsCoef (Matrix.fromCols (oneCol (Fin n))
          (Matrix.of fun i b => x i ω (Sum.inr b))) (dataY y n ω))) /
        olsS2 (Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b)))
          (dataY y n ω)) / n by field_simp; ring, inv_div]
  · exact (measurable_const.mul (rqb_measurable_rsq h.meas_y h.meas_x n)).aemeasurable

end Hayashi.LargeSampleTheory
