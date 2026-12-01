/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.GordinAR1

/-!
# Gordin's CLT for vector processes (Hayashi §6.5, pp. 404–405, and §6.6, pp. 406–407)

* `gv_condExp_comb`, `gv_sq_bound`, `gv_scalar`, `gv_coord`: Hayashi's vector Gordin condition
  (a) `E(y_t y_t')` finite, (b) `E(y_t | I_{t−j}) → 0` in mean square, (c)
  `Σ_j [E(r_{tj}' r_{tj})]^{1/2} < ∞` (p. 405) gives the scalar condition for every `λ'y_t` and
  every coordinate.
* **(6.5.8)** (`eq_6_5_8`): the multivariate Proposition 6.10, `E(y_t) = 0`, every entry of
  `Γ_j` absolutely summable (cross-covariance bound `rev_inner_le2`), and
  `√n ȳ →d N(0, Σ_j Γ_j)`, by Cramér–Wold (`tendstoInDistribution_iff_tendstoInDistribution_inner`)
  from the scalar Gordin CLT, with `S = Σ_j Γ_j` symmetric positive semidefinite.
* **(6.5.6)** (`eq_6_5_6`): `Σ_{j=−∞}^{∞} Γ_j = Γ_0 + Σ_{j≥1}(Γ_j + Γ_j')`.
* §6.6, **Assumption 3.5′** and **(6.6.1)**–**(6.6.2)** (`eq_6_6_1`, `eq_6_6_2`): under Gordin's
  condition for `g_t`, `√n ḡ →d N(0, S)` with `S = Avar(ḡ) = Γ_0 + Σ_{j≥1}(Γ_j + Γ_j')`, and
  `Γ_j = E(g_t g_{t−j}')`. The nonsingularity of `S` in Assumption 3.5′ is a GMM hypothesis and
  is not needed for the CLT.
* `gv_of_coords`, `gv_iid`: coordinatewise conditions give the vector condition (c), and a
  mean-zero i.i.d. sequence satisfies the vector Gordin condition, so the hypotheses of
  `eq_6_5_8` are satisfiable.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics Matrix

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ι : Type*} [Fintype ι]

omit [IsProbabilityMeasure P] in
/-- Conditional expectation is linear: `E(Σ_a λ_a u_a | m) = Σ_a λ_a E(u_a | m)`. -/
theorem gv_condExp_comb (m : MeasurableSpace Ω) {u : ι → Ω → ℝ}
    (hu : ∀ a, Integrable (u a) P) (l : ι → ℝ) :
    P[fun ω => ∑ a, l a * u a ω | m] =ᵐ[P] fun ω => ∑ a, l a * P[u a | m] ω := by
  have e : (fun ω => ∑ a, l a * u a ω) = ∑ a, (l a • u a) := by
    funext ω
    simp [Finset.sum_apply]
  rw [e]
  filter_upwards [condExp_finsetSum (fun a _ => (hu a).smul (l a)) m,
    ae_all_iff.2 fun a => condExp_smul (μ := P) (l a) (u a) m] with ω h1 h2
  rw [h1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h2 a]
  simp

omit [IsProbabilityMeasure P] in
/-- The Cauchy–Schwarz bound `E(Σ_a λ_a c_a)² ≤ (Σ_a λ_a²) Σ_a E c_a²`. -/
theorem gv_sq_bound {F : Ω → ℝ} {c : ι → Ω → ℝ} (l : ι → ℝ)
    (hF : F =ᵐ[P] fun ω => ∑ a, l a * c a ω) (hc : ∀ a, Integrable (fun ω => c a ω ^ 2) P) :
    ∫ ω, F ω ^ 2 ∂P ≤ (∑ a, l a ^ 2) * ∑ a, ∫ ω, c a ω ^ 2 ∂P := by
  rw [← integral_finsetSum _ fun a _ => hc a, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
    ((integrable_finsetSum _ fun a _ => hc a).const_mul _) ?_
  filter_upwards [hF] with ω h
  rw [h]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The scalar Gordin conditions for `λ'y_t` follow from the vector ones (Hayashi p. 405). -/
theorem gv_scalar {x : ℤ → Ω → EuclideanSpace ℝ ι} (hL : MemLp (x 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P)) (l : ι → ℝ) :
    Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => ∑ a, l a * x 0 ω a | gordinInfo x (-j)] ω) ^ 2 ∂P)
        atTop (𝓝 0) ∧
      Summable fun j : ℕ => √(∫ ω, (P[fun ω => ∑ a, l a * x 0 ω a | gordinInfo x (-j)] ω -
        P[fun ω => ∑ a, l a * x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P) := by
  have hLa : ∀ a, MemLp (fun ω => x 0 ω a) 2 P := fun a => lln_memLp_two_coord hL a
  have hia : ∀ a, Integrable (fun ω => x 0 ω a) P := fun a => (hLa a).integrable one_le_two
  have hsq : ∀ (m : MeasurableSpace Ω) a, Integrable (fun ω => (P[fun ω => x 0 ω a | m] ω) ^ 2)
      P := fun m a => ((hLa a).condExp (m := m) one_le_two).integrable_sq
  set L := ∑ a, l a ^ 2 with hLdef
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun a _ => sq_nonneg _
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun j : ℕ => L * ∑ a, ∫ ω,
        (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have h := (tendsto_finsetSum (Finset.univ : Finset ι) fun a _ => hb a).const_mul L
      simpa using h
    refine squeeze_zero (fun j => integral_nonneg fun ω => sq_nonneg _) (fun j => ?_) hlim
    exact gv_sq_bound l (gv_condExp_comb _ hia l) fun a => hsq _ a
  · refine Summable.of_nonneg_of_le (fun j => Real.sqrt_nonneg _) (fun j => ?_)
      (hc.mul_left √L)
    rw [← Real.sqrt_mul hL0]
    refine Real.sqrt_le_sqrt (gv_sq_bound (c := fun a ω =>
      P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
        P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) l ?_ fun a => ?_)
    · filter_upwards [gv_condExp_comb (gordinInfo x (-j)) hia l,
        gv_condExp_comb (gordinInfo x (-j - 1)) hia l] with ω h1 h2
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    · exact ((((hLa a).condExp (m := gordinInfo x (-j)) one_le_two).sub
        ((hLa a).condExp (m := gordinInfo x (-j - 1)) one_le_two))).integrable_sq

omit [IsProbabilityMeasure P] in
/-- The scalar Gordin condition (c) for one coordinate follows from the vector one. -/
theorem gv_coord {x : ℤ → Ω → EuclideanSpace ℝ ι}
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P)) (b : ι) :
    Summable fun j : ℕ => √(∫ ω, (P[fun ω => x 0 ω b | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω b | gordinInfo x (-j - 1)] ω) ^ 2 ∂P) := by
  refine Summable.of_nonneg_of_le (fun j => Real.sqrt_nonneg _) (fun j => ?_) hc
  refine Real.sqrt_le_sqrt ?_
  exact Finset.single_le_sum (f := fun a => ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P)
    (fun a _ => integral_nonneg fun ω => sq_nonneg _) (Finset.mem_univ b)

/-- Hayashi, **(6.5.8)** (p. 405), the multivariate version of Proposition 6.10 (Gordin's CLT
for vector processes): if `{y_t}` (`y_t ∈ ℝ^ι`) is strictly stationary and ergodic and satisfies
Gordin's condition (a) `E(y_t y_t')` finite, (b) `E(y_t | y_{t−j}, y_{t−j−1}, …) → 0` in mean
square, (c) `Σ_j [E(r_{tj}' r_{tj})]^{1/2} < ∞` (stated at `t = 0`), then `E(y_t) = 0`, each
entry of `Γ_j` is absolutely summable, and `√n ȳ →d N(0, Σ_{j=−∞}^{∞} Γ_j)`. Proof by
Cramér–Wold from the scalar theorem applied to every `λ'y_t`. -/
theorem eq_6_5_8 [DecidableEq ι] {x : ℤ → Ω → EuclideanSpace ℝ ι}
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P x) (herg : IsErgodicProc P x)
    (hL : MemLp (x 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P)) :
    (∀ t a, ∫ ω, x t ω a ∂P = 0) ∧ (∀ a b, Summable fun j : ℤ => |autocovMat P x j a b|) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • sampleMean (fun (k : ℕ) => x k) n ω)
        atTop id (fun _ => P)
        (multivariateGaussian 0 (Matrix.of fun a b => ∑' j : ℤ, autocovMat P x j a b)) := by
  have : ∀ s, (gordinSub P x s).HasOrthogonalProjection := gordin_sub_hasOrth hx
  have hK := gordin_sub_mono P x
  have hca : ∀ a, Measurable fun v : EuclideanSpace ℝ ι => v a := covstat_measurable_coord
  have hLa : ∀ a, MemLp (fun ω => x 0 ω a) 2 P := fun a => lln_memLp_two_coord hL a
  have hcovv := covstat_vec_of_stationary hx hst hL
  have h0 : ∀ t a, ∫ ω, x t ω a ∂P = 0 := fun t a =>
    gordin_integral_eq_zero (f := fun v : EuclideanSpace ℝ ι => v a) hx hst (hca a) (hLa a)
      (hb a) (gv_coord hc a) t
  -- absolute summability of the entries of `Γ_j`
  have hsum : ∀ a b, Summable fun j : ℤ => |autocovMat P x j a b| := by
    choose Y A hY hYm hA hab hb' using fun a => gordin_setup
      (f := fun v : EuclideanSpace ℝ ι => v a) hx hst (hca a) (hLa a) (hb a) (gv_coord hc a)
    have hcov : ∀ a b (j : ℤ), autocovMat P x j a b = inner ℝ (Y a j) (Y b 0) := by
      intro a b j
      simp only [autocovMat, crossCov, Matrix.of_apply]
      rw [covariance, h0 j a, h0 0 b, linproc_inner_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hY a j, hY b 0] with ω h1 h2
      rw [h1, h2]
      simp
    have hA0 : ∀ a k, 0 ≤ A a k := fun a k => (norm_nonneg _).trans (hab a 0 k)
    intro a b
    refine Summable.of_nat_of_neg ?_ ?_
    · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_)
        (rev_summable_bound2 (hA b) (hA a) (hA0 b) (hA0 a))
      rw [hcov, real_inner_comm]
      have := rev_inner_le2 hK (hA b) (hA a) (hab b) (hab a) (hYm b 0) (hb' b 0) m
      rwa [zero_add] at this
    · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_)
        (rev_summable_bound2 (hA a) (hA b) (hA0 a) (hA0 b))
      rw [hcov]
      have := rev_inner_le2 hK (hA a) (hA b) (hab a) (hab b) (hYm a (-m)) (hb' a (-m)) m
      rwa [neg_add_cancel] at this
  set S : Matrix ι ι ℝ := Matrix.of fun a b => ∑' j : ℤ, autocovMat P x j a b with hSdef
  -- the long-run variance of `λ'y_t` is `λ'Sλ`
  have hquad : ∀ l : ι → ℝ,
      ∑' j : ℤ, autocov P (fun t ω => ∑ a, l a * x t ω a) j = l ⬝ᵥ S *ᵥ l := by
    intro l
    have hγ : ∀ j : ℤ, autocov P (fun t ω => ∑ a, l a * x t ω a) j =
        ∑ a, ∑ b, l a * l b * autocovMat P x j a b := by
      intro j
      rw [autocov, covariance_fun_sum_fun_sum' (X := fun a ω => l a * x j ω a)
        (Y := fun b ω => l b * x 0 ω b)
        (fun a _ => (lln_memLp_two_coord (hcovv.1 j) a).const_mul _)
        (fun b _ => (hLa b).const_mul _)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [covariance_const_mul_left, covariance_comm, covariance_const_mul_left,
        covariance_comm]
      simp only [autocovMat, crossCov, Matrix.of_apply]
      ring
    simp_rw [hγ]
    rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ =>
      (hsum a b).of_abs.mul_left _]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Summable.tsum_finsetSum fun b _ => (hsum a b).of_abs.mul_left _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tsum_mul_left, hSdef, Matrix.of_apply]
    ring
  -- `S` is symmetric positive semidefinite
  have hSsymm : Sᵀ = S := by
    ext a b
    simp only [transpose_apply, hSdef, of_apply]
    have e : ∀ j : ℤ, autocovMat P x j b a = autocovMat P x (-j) a b := by
      intro j
      rw [eq_2_2_1 hcovv j]
      rfl
    simp_rw [e]
    exact (Equiv.neg ℤ).tsum_eq (fun j => autocovMat P x j a b)
  have hfl : ∀ l : ι → ℝ, Measurable fun v : EuclideanSpace ℝ ι => ∑ a, l a * v a := fun l =>
    Finset.measurable_sum _ fun a _ => measurable_const.mul (hca a)
  have hLl : ∀ l : ι → ℝ, MemLp (fun ω => ∑ a, l a * x 0 ω a) 2 P := fun l =>
    memLp_finsetSum _ fun a _ => (hLa a).const_mul _
  have hnonneg : ∀ l : ι → ℝ, 0 ≤ l ⬝ᵥ S *ᵥ l := by
    intro l
    rw [← hquad l]
    obtain ⟨hbl, hcl⟩ := gv_scalar hL hb hc l
    have hs := gordin_autocov_summable hx hst (hfl l) (hLl l) hbl hcl
    have hcovl : IsCovStationary P (fun t ω => ∑ a, l a * x t ω a) :=
      covstat_of_stationary (fun t => (hfl l).comp (hx t)) (stat_comp hx hst (hfl l)) (hLl l)
    exact ge_of_tendsto' (smean_tendsto_lrv hcovl hs.of_abs) fun n => variance_nonneg _ _
  have hS : S.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun v => ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hSsymm]
    · simpa using hnonneg v
  refine ⟨h0, hsum, ?_⟩
  -- Cramér–Wold
  have hmeas : ∀ n : ℕ, AEMeasurable
      (fun ω => √(n : ℝ) • sampleMean (fun (k : ℕ) => x k) n ω) P := by
    intro n
    simp only [sampleMean]
    exact ((measurable_const (a := √(n : ℝ))).smul ((measurable_const (a := (n : ℝ)⁻¹)).smul
      (Finset.measurable_sum (Finset.range n) fun k _ => hx k))).aemeasurable
  rw [tendstoInDistribution_iff_tendstoInDistribution_inner aemeasurable_id hmeas]
  intro t
  obtain ⟨hbl, hcl⟩ := gv_scalar hL hb hc (fun a => t a)
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ ι => inner ℝ z t)
      (gaussianReal 0 (∑' j : ℤ, autocov P (fun s ω => ∑ a, t a * x s ω a) j).toNNReal)
      (multivariateGaussian 0 S) := by
    rw [hquad (fun a => t a)]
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
      have hcb := covarianceBilin_self (μ := multivariateGaussian 0 S) IsGaussian.memLp_two_id t
      rw [covarianceBilin_multivariateGaussian hS] at hcb
      rw [hfun', ← hcb]
    rw [hm0, hv0, hfun] at hL'
    exact hL'
  have hclt := gordin_clt hx hst herg (hfl fun a => t a) (hLl fun a => t a) hbl hcl hlaw
  have heq : (fun (n : ℕ) ω => inner ℝ (√(n : ℝ) • sampleMean (fun (k : ℕ) => x k) n ω) t) =
      fun (n : ℕ) ω => √(n : ℝ) * sampleMean (fun (k : ℕ) ω => ∑ a, t a * x k ω a) n ω := by
    funext n ω
    simp only [sampleMean, inner_smul_left, sum_inner, smul_eq_mul, RCLike.conj_to_real,
      PiLp.inner_apply, RCLike.inner_apply]
  rw [heq]
  exact hclt

omit [IsProbabilityMeasure P] in
/-- Hayashi, **(6.5.6)** (p. 405): the long-run covariance matrix
`Σ_{j=−∞}^{∞} Γ_j = Γ_0 + Σ_{j≥1} (Γ_j + Γ_j')` (entry by entry, for summable entries; uses
`Γ_{−j} = Γ_j'`). -/
theorem eq_6_5_6 {x : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsCovStationaryVec P x)
    (hs : ∀ a b, Summable fun j : ℤ => autocovMat P x j a b) (a b : ι) :
    ∑' j : ℤ, autocovMat P x j a b = autocovMat P x 0 a b +
      ∑' l : ℕ, (autocovMat P x ((l : ℤ) + 1) a b + (autocovMat P x ((l : ℤ) + 1))ᵀ a b) := by
  have h1 : Summable fun n : ℕ => autocovMat P x n a b :=
    (hs a b).comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ => autocovMat P x (-((n : ℤ) + 1)) a b :=
    (hs a b).comp_injective fun m n hmn => by simpa using hmn
  have hneg : ∀ l : ℕ, autocovMat P x (-((l : ℤ) + 1)) a b =
      (autocovMat P x ((l : ℤ) + 1))ᵀ a b := fun l => by rw [eq_2_2_1 h]
  have h1' : Summable fun l : ℕ => autocovMat P x ((l : ℤ) + 1) a b :=
    (hs a b).comp_injective fun m n hmn => by simpa using hmn
  have e1 : ∑' n : ℕ, autocovMat P x (n : ℤ) a b =
      autocovMat P x 0 a b + ∑' l : ℕ, autocovMat P x ((l : ℤ) + 1) a b := by
    rw [h1.tsum_eq_zero_add]
    congr 1
  have e2 : ∑' n : ℕ, autocovMat P x (-((n : ℤ) + 1)) a b =
      ∑' l : ℕ, (autocovMat P x ((l : ℤ) + 1))ᵀ a b := tsum_congr hneg
  rw [tsum_of_nat_of_neg_add_one (f := fun j : ℤ => autocovMat P x j a b) h1 h2, e1, e2,
    add_assoc, ← h1'.tsum_add (h2.congr hneg)]

omit [IsProbabilityMeasure P] in
/-- Hayashi, **(6.6.2)** (p. 407): with `E(g_t) = 0` the `j`-th autocovariance matrix is
`Γ_j = E(g_t g_{t−j}')` for every date `t`. -/
theorem eq_6_6_2 {g : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsCovStationaryVec P g)
    (h0 : ∀ t a, ∫ ω, g t ω a ∂P = 0) (t j : ℤ) :
    autocovMat P g j = Matrix.of fun a b => ∫ ω, g t ω a * g (t - j) ω b ∂P := by
  have h1 := covstat_crossCov_eq h (t - j) j
  rw [sub_add_cancel] at h1
  rw [← h1]
  ext a b
  simp [crossCov, covariance, h0]

/-- Hayashi, **(6.6.1)** (p. 407), Assumption 3.5′ (Gordin's condition for `g_t`): `√n ḡ` is
asymptotically normal with variance the long-run covariance matrix
`S = Avar(ḡ) = Σ_{j=−∞}^{∞} Γ_j = Γ_0 + Σ_{j≥1}(Γ_j + Γ_j')`. (The nonsingularity of `S` in
Assumption 3.5′ is used by GMM, not by the CLT.) -/
theorem eq_6_6_1 [DecidableEq ι] {g : ℤ → Ω → EuclideanSpace ℝ ι}
    (hg : ∀ t, Measurable (g t)) (hst : IsStrictlyStationary P g) (herg : IsErgodicProc P g)
    (hL : MemLp (g 0) 2 P)
    (hb : ∀ a, Tendsto (fun j : ℕ => ∫ ω, (P[fun ω => g 0 ω a | gordinInfo g (-j)] ω) ^ 2 ∂P)
      atTop (𝓝 0))
    (hc : Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => g 0 ω a | gordinInfo g (-j)] ω -
      P[fun ω => g 0 ω a | gordinInfo g (-j - 1)] ω) ^ 2 ∂P)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • sampleMean (fun (k : ℕ) => g k) n ω)
        atTop id (fun _ => P)
        (multivariateGaussian 0 (Matrix.of fun a b => autocovMat P g 0 a b +
          ∑' l : ℕ, (autocovMat P g ((l : ℤ) + 1) a b +
            (autocovMat P g ((l : ℤ) + 1))ᵀ a b))) := by
  obtain ⟨-, hs, hclt⟩ := eq_6_5_8 hg hst herg hL hb hc
  have e : (Matrix.of fun a b => ∑' j : ℤ, autocovMat P g j a b) =
      Matrix.of fun a b => autocovMat P g 0 a b +
        ∑' l : ℕ, (autocovMat P g ((l : ℤ) + 1) a b + (autocovMat P g ((l : ℤ) + 1))ᵀ a b) := by
    ext a b
    exact eq_6_5_6 (covstat_vec_of_stationary hg hst hL) (fun a b => (hs a b).of_abs) a b
  rw [← e]
  exact hclt

omit [IsProbabilityMeasure P] in
/-- The vector Gordin condition (c) follows from the scalar condition (c) for every coordinate
(`[Σ_a E r_a²]^{1/2} ≤ Σ_a (E r_a²)^{1/2}`). -/
theorem gv_of_coords {x : ℤ → Ω → EuclideanSpace ℝ ι}
    (hc : ∀ a, Summable fun j : ℕ => √(∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P)) :
    Summable fun j : ℕ => √(∑ a, ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P) := by
  have hS : Summable fun j : ℕ => ∑ a, √(∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P) :=
    summable_sum fun a _ => hc a
  refine Summable.of_nonneg_of_le (fun j => Real.sqrt_nonneg _) (fun j => ?_) hS
  set s : ι → ℝ := fun a => ∫ ω, (P[fun ω => x 0 ω a | gordinInfo x (-j)] ω -
      P[fun ω => x 0 ω a | gordinInfo x (-j - 1)] ω) ^ 2 ∂P with hs
  have hs0 : ∀ a, 0 ≤ s a := fun a => integral_nonneg fun ω => sq_nonneg _
  change √(∑ a, s a) ≤ ∑ a, √(s a)
  have h1 : ∑ a, s a ≤ (∑ a, √(s a)) ^ 2 := by
    calc ∑ a, s a = ∑ a, √(s a) ^ 2 := Finset.sum_congr rfl fun a _ =>
          (Real.sq_sqrt (hs0 a)).symm
      _ ≤ (∑ a, √(s a)) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => Real.sqrt_nonneg _
  calc √(∑ a, s a) ≤ √((∑ a, √(s a)) ^ 2) := Real.sqrt_le_sqrt h1
    _ = ∑ a, √(s a) := Real.sqrt_sq (Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _)

/-- The vector Gordin CLT applies to a mean-zero i.i.d. sequence with finite second moments
(Hayashi p. 404: an m.d.s. satisfies Gordin's condition), so the hypotheses of `eq_6_5_8` are
satisfiable; the limit is `N(0, Σ_j Γ_j)`. -/
theorem gv_iid [DecidableEq ι] {x : ℤ → Ω → EuclideanSpace ℝ ι} (hx : ∀ t, Measurable (x t))
    (hind : iIndepFun x P) (hid : ∀ t, IdentDistrib (x t) (x 0) P P) (hL : MemLp (x 0) 2 P)
    (h0 : ∀ a, ∫ ω, x 0 ω a ∂P = 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • sampleMean (fun (k : ℕ) => x k) n ω)
      atTop id (fun _ => P)
      (multivariateGaussian 0 (Matrix.of fun a b => ∑' j : ℤ, autocovMat P x j a b)) := by
  obtain ⟨hst, herg⟩ := as_iid_int hx hind hid
  have hca : ∀ a, Measurable fun v : EuclideanSpace ℝ ι => v a := covstat_measurable_coord
  have hmds : ∀ a, P[fun ω => x 0 ω a | gordinInfo x (-1)] =ᵐ[P] 0 := by
    intro a
    have hle : MeasurableSpace.comap (fun ω => x 0 ω a) inferInstance ≤
        MeasurableSpace.comap (x 0) inferInstance :=
      ((hca a).comp (comap_measurable (x 0))).comap_le
    have hind' := indep_of_indep_of_le_left (gar_indep_past hx hind (by omega : (-1 : ℤ) < 0))
      hle
    have h := condExp_indep_eq (f := fun ω => x 0 ω a) (hle.trans (hx 0).comap_le)
      (gordin_info_le hx (-1)) (comap_measurable _).stronglyMeasurable hind'
    refine h.trans (Eventually.of_forall fun ω => ?_)
    simp [h0 a]
  have hcoord := fun a => gordin_of_mds (f := fun v : EuclideanSpace ℝ ι => v a) hx (hmds a)
  exact (eq_6_5_8 hx hst herg hL (fun a => (hcoord a).1) (gv_of_coords fun a =>
    (hcoord a).2)).2.2

end Econometrics.ErgodicStationary
