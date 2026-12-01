/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.ErgodicTheorem
import EMFErgodicStationary.MDS

/-!
# The CLT for ergodic stationary martingale differences (Hayashi §2.2, pp. 106–107; Hansen
§14.11, p. 457)

**Billingsley's CLT** (Hayashi's "Ergodic Stationary Martingale Differences CLT", p. 106) and
Hansen's **Theorem 14.11** (MDS CLT): if `g_t` is a strictly stationary and ergodic martingale
difference sequence with `E(g_t g_t') = Σ` finite, then `√n ḡ = n^{−1/2} Σ_{t<n} g_t →d N(0, Σ)`.

The proof follows the route of Hansen's sketch (p. 501) and Hayashi's reduction (p. 96):
* scalar case (`mdsclt_scalar`): Meyn–Tweedie's martingale CLT `martingale_clt`
  (DynamicProgramming `StochasticStability/LimitTheorems`, McLeish's method) needs
  `(1/n) Σ g_t² → σ²` almost surely, which the ergodic theorem supplies (`ergthm_comp` applied to
  `g²`, a function of the ergodic stationary process), and `Σ_{t<n} E g_t² ≤ C n`, which
  stationarity supplies (`E g_t² = E g_0²`);
* vector case (`theorem_14_11`): every projection `λ'g_t` is a scalar ergodic stationary m.d.s.
  (`mdsclt_comb`, `stat_comp`, `erg_comp`) with variance `λ'Σλ`, and the multivariate
  convergence in distribution theorem (Cramér–Wold) assembles the projections.
* `mdsclt_billingsley`: Hayashi's form `√n ḡ →d N(0, Σ)` with `Σ = E(g g')`
  (`mdsclt_covMat_eq`: the covariance matrix of an m.d.s. is its second-moment matrix), and with
  any limit variable of law `N(0, Σ)`.
* `mdsclt_review_2_2_9`: Hayashi's **Review Question 2.2.9** ("Billingsley is stronger than
  Lindeberg–Lévy"): for an i.i.d. sample, `z_i − μ` is an ergodic stationary m.d.s., so the
  multivariate Lindeberg–Lévy CLT follows from Billingsley's.

Hansen's sketch approximates moment generating functions, which need not exist; the proof here
uses characteristic functions (inside `martingale_clt`). The limit covariance `Σ` may be
singular.
-/

namespace Econometrics.ErgodicStationary

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {Ω' : Type*} [MeasurableSpace Ω']
variable {ι : Type*} [Fintype ι]

/-- A linear combination `λ'g_t = Σ_a λ_a g_{t,a}` of the coordinates of a vector m.d.s. is a
scalar m.d.s. -/
theorem mdsclt_comb {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → EuclideanSpace ℝ ι} (h : IsMDSVec P ℱ g) (t : ι → ℝ) :
    IsMDS P ℱ (fun k ω => ∑ a, t a * g k ω a) := by
  refine ⟨fun k => Finset.stronglyMeasurable_fun_sum _ fun a _ =>
      ((h a).1 k).const_mul (t a),
    fun k => integrable_finsetSum _ fun a _ => ((h a).2.1 k).const_mul (t a), fun k => ?_⟩
  have e : (fun ω => ∑ a, t a * g k ω a) = ∑ a, t a • (fun ω => g k ω a) := by
    funext ω
    simp [Finset.sum_apply]
  change P[(fun ω => ∑ a, t a * g k ω a) | ℱ k] =ᵐ[P] 0
  rw [e]
  refine (condExp_finsetSum (fun a _ => ((h a).2.1 k).smul (t a)) _).trans ?_
  have hz : ∀ a, P[t a • (fun ω => g k ω a) | ℱ k] =ᵐ[P] 0 := by
    intro a
    refine (condExp_smul (t a) _ _).trans ?_
    filter_upwards [(h a).2.2 k] with ω hω
    simp [hω]
  have hall : ∀ᵐ ω ∂P, ∀ a, P[t a • (fun ω => g k ω a) | ℱ k] ω = 0 :=
    ae_all_iff.2 fun a => hz a
  filter_upwards [hall] with ω hω
  simp [Finset.sum_apply, hω]

/-- Billingsley's CLT, scalar case (Hayashi p. 106; Hansen Theorem 14.11 for `m = 1`): if `g_t`
is a strictly stationary, ergodic m.d.s. with `E g_t² = σ² < ∞`, then
`n^{−1/2} Σ_{t<n} g_t →d N(0, σ²)`. -/
theorem mdsclt_scalar {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ g) (hst : IsStrictlyStationary P g)
    (herg : IsErgodicProc P g) (hL : MemLp (g 0) 2 P) {Q' : Measure Ω'}
    [IsProbabilityMeasure Q'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (∫ ω, g 0 ω ^ 2 ∂P).toNNReal) Q') :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, g k ω) atTop
      Z (fun _ => P) Q' := by
  have hgm : ∀ k, Measurable (g k) := fun k =>
    (hmds.1 k).measurable.mono (ℱ.le (k + 1)) le_rfl
  have hid : ∀ k, IdentDistrib (g k) (g 0) P P := stat_identDistrib hgm hst
  have hL' : ∀ k, MemLp (g k) 2 P := fun k => (hid k).memLp_iff.2 hL
  have hvar := (ergthm_comp hgm hst herg (f := fun x => x ^ 2) (measurable_id.pow_const 2)
    hL.integrable_sq).1
  refine MeynTweedie.LimitTheorems.martingale_clt hmds.1 hL' hmds.2.2
    (integral_nonneg fun ω => sq_nonneg _) ?_ (C := ∫ ω, g 0 ω ^ 2 ∂P) (fun n => ?_) hZ
  · filter_upwards [hvar] with ω hω
    refine hω.congr fun n => ?_
    simp [sampleMean, div_eq_inv_mul]
  · have hk : ∀ k, ∫ ω, g k ω ^ 2 ∂P = ∫ ω, g 0 ω ^ 2 ∂P := fun k =>
      ((hid k).comp (measurable_id.pow_const 2)).integral_eq
    simp only [hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_comm]

omit [Fintype ι] in
/-- The covariance matrix of a square-integrable vector m.d.s. is its second-moment matrix,
`Var(g_t) = E(g_t g_t')` (Hayashi p. 107: "for the same reason, `Σ` also equals
`Var(g_i)`"). -/
theorem mdsclt_covMat_eq {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {g : ℕ → Ω → EuclideanSpace ℝ ι} (hmds : IsMDSVec P ℱ g) (k : ℕ) :
    covMat P (g k) = Matrix.of fun a b => ∫ ω, g k ω a * g k ω b ∂P := by
  ext a b
  simp only [covMat, Matrix.of_apply, mds_integral_eq_zero (hmds a) k,
    mds_integral_eq_zero (hmds b) k, sub_zero]

/-- Hansen, **Theorem 14.11** (MDS CLT, p. 457), and Hayashi's **Ergodic Stationary Martingale
Differences CLT** (Billingsley, p. 106): if `u_t ∈ ℝ^m` is a strictly stationary and ergodic
martingale difference sequence with `E‖u_t‖² < ∞` and `Σ = E(u_t u_t')`, then
`S_n = n^{−1/2} Σ_{t<n} u_t →d N(0, Σ)` (`Σ` may be singular). -/
theorem theorem_14_11 [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {g : ℕ → Ω → EuclideanSpace ℝ ι} (hmds : IsMDSVec P ℱ g)
    (hgm : ∀ k, Measurable (g k)) (hst : IsStrictlyStationary P g)
    (herg : IsErgodicProc P g) (hL : MemLp (g 0) 2 P) :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, g k ω) atTop
      id (fun _ => P) (multivariateGaussian 0 (covMat P (g 0))) := by
  set S := covMat P (g 0) with hSdef
  have hS : S.PosSemidef := clt_covMat_posSemidef hL
  have hmeas : ∀ n : ℕ, AEMeasurable
      (fun ω => (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, g k ω) P := fun n =>
    (show Measurable (fun ω => (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, g k ω) from
      Measurable.const_smul (g := fun ω => ∑ k ∈ Finset.range n, g k ω)
        (Finset.measurable_fun_sum (Finset.range n) fun k _ => hgm k) (√(n : ℝ))⁻¹).aemeasurable
  rw [tendstoInDistribution_iff_tendstoInDistribution_inner aemeasurable_id hmeas]
  intro t
  set f : EuclideanSpace ℝ ι → ℝ := fun y => ∑ j, t j * y j with hfdef
  have hfm : Measurable f :=
    Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (covstat_measurable_coord j)
  set X : ℕ → Ω → ℝ := fun k ω => f (g k ω) with hXdef
  have hXmds : IsMDS P ℱ X := mdsclt_comb hmds (fun j => t j)
  have hmean0 : ∀ j, ∫ ω, g 0 ω j ∂P = 0 := fun j => mds_integral_eq_zero (hmds j) 0
  have hX0L2 : MemLp (X 0) 2 P := by
    have := memLp_finsetSum' (μ := P) (p := 2) Finset.univ
      (f := fun j ω => t j * g 0 ω j) fun j _ => (lln_memLp_two_coord hL j).const_mul _
    convert this using 1
    funext ω
    simp [hXdef, hfdef]
  have hX0mean : ∫ ω, X 0 ω ∂P = 0 := by
    simp only [hXdef, hfdef]
    rw [integral_finsetSum _ fun j _ =>
      ((lln_memLp_two_coord hL j).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, hmean0, mul_zero]
  have hvar : Var[X 0; P] = t.ofLp ⬝ᵥ S.mulVec t.ofLp := by
    rw [variance_of_integral_eq_zero (X := X 0) (hfm.comp (hgm 0)).aemeasurable
      hX0mean, hSdef, clt_covMat_quad hL]
    simp only [hXdef, hfdef, hmean0, sub_zero]
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ ι => inner ℝ z t)
      (gaussianReal 0 Var[X 0; P].toNNReal) (multivariateGaussian 0 S) := by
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
      have hc := covarianceBilin_self (μ := multivariateGaussian 0 S) IsGaussian.memLp_two_id t
      rw [covarianceBilin_multivariateGaussian hS] at hc
      rw [hfun', ← hc]
    rw [hm0, hv0, ← hvar, hfun] at hL'
    exact hL'
  have hsq : Var[X 0; P] = ∫ ω, X 0 ω ^ 2 ∂P :=
    variance_of_integral_eq_zero (hfm.comp (hgm 0)).aemeasurable hX0mean
  rw [hsq] at hlaw
  have hclt := mdsclt_scalar hXmds (stat_comp hgm hst hfm) (erg_comp herg hfm) hX0L2 hlaw
  have heq : (fun (n : ℕ) ω => inner ℝ ((√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, g k ω) t) =
      fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, X k ω := by
    funext n ω
    rw [inner_smul_left, sum_inner]
    simp only [RCLike.conj_to_real, hXdef, hfdef]
    congr 1
  rw [heq]
  exact hclt

/-- Hayashi's form of Billingsley's CLT (p. 106): `√n ḡ →d N(0, Σ)` with `ḡ = (1/n) Σ g_i` and
`Σ = E(g_i g_i')`, for any limit variable `ξ ~ N(0, Σ)`. -/
theorem mdsclt_billingsley [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {g : ℕ → Ω → EuclideanSpace ℝ ι} (hmds : IsMDSVec P ℱ g)
    (hgm : ∀ k, Measurable (g k)) (hst : IsStrictlyStationary P g)
    (herg : IsErgodicProc P g) (hL : MemLp (g 0) 2 P) {Q' : Measure Ω'}
    [IsProbabilityMeasure Q'] {ξ : Ω' → EuclideanSpace ℝ ι}
    (hξ : HasLaw ξ (multivariateGaussian 0 (covMat P (g 0))) Q') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • sampleMean g n ω) atTop ξ
      (fun _ => P) Q' := by
  have h := clt_tendstoInDistribution_congr_law (theorem_14_11 hmds hgm hst herg hL) hξ
  refine h.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [sampleMean, smul_smul, clt_sqrt_mul_inv]

/-! ### Review Question 2.2.9 -/

/-- Hayashi, **Review Question 2.2.9** (p. 108), "Billingsley is stronger than Lindeberg–Lévy":
for an i.i.d. sequence `z_i ∈ ℝ^ι` with `E‖z‖² < ∞`, `z_i − μ` is an ergodic stationary m.d.s.
(with respect to its own past), so Billingsley's CLT gives `√n (z̄_n − μ) →d N(0, Σ)` with
`Σ = Var(z_i)`, the claim of the Lindeberg–Lévy CLT (F4's `theorem_6_3`). -/
theorem mdsclt_review_2_2_9 [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} (hY : RandomSample P Y) (hL : MemLp (Y 0) 2 P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => √(n : ℝ) • (sampleMean Y n ω - ∫ ω', Y 0 ω' ∂P)) atTop id
      (fun _ => P) (multivariateGaussian 0 (covMat P (Y 0))) := by
  set μ := ∫ ω', Y 0 ω' ∂P with hμ
  have hint0 : Integrable (Y 0) P := hL.integrable one_le_two
  set g : ℕ → Ω → EuclideanSpace ℝ ι := fun k ω => Y k ω - μ with hg
  have hgS : RandomSample P g := hY.comp (f := fun y => y - μ) (measurable_id.sub_const μ)
  have hgL : MemLp (g 0) 2 P := hL.sub (memLp_const μ)
  obtain ⟨hst, herg⟩ := erg_randomSample hgS
  have hmean : ∀ k a, ∫ ω, g k ω a ∂P = 0 := by
    intro k a
    have hk : Integrable (g k) P :=
      (hgS.identDistrib k).integrable_iff.2 (hgL.integrable one_le_two)
    rw [← clt_integral_euclidean_apply hk a, (hgS.identDistrib k).integral_eq, hg]
    simp only
    rw [integral_sub hint0 (integrable_const μ), integral_const]
    simp [hμ]
  -- `g` is a vector m.d.s. with respect to its own past
  have hmds : IsMDSVec P (pastFiltration g hgS.measurable) g := by
    intro a
    have hca : Measurable fun y : EuclideanSpace ℝ ι => y a := covstat_measurable_coord a
    refine ⟨fun k => (hca.comp (mds_measurable_pastFiltration hgS.measurable k)).stronglyMeasurable,
      fun k => ((EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp
        ((hgS.identDistrib k).integrable_iff.2 (hgL.integrable one_le_two))), fun k => ?_⟩
    have hind : Indep (MeasurableSpace.comap (g k) inferInstance)
        (pastFiltration g hgS.measurable k) P := by
      have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (g i) inferInstance)
        (fun i => (hgS.measurable i).comap_le) ((iIndepFun_iff_iIndep _ g P).1 hgS.indep)
        (S := {k}) (T := Set.Iio k) (Set.disjoint_singleton_left.2 (by simp))
      rwa [iSup_singleton] at h
    have hind' : Indep (MeasurableSpace.comap (fun ω => g k ω a) inferInstance)
        (pastFiltration g hgS.measurable k) P := by
      refine indep_of_indep_of_le_left hind ?_
      have : (fun ω => g k ω a) = (fun y : EuclideanSpace ℝ ι => y a) ∘ g k := rfl
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hca.comap_le
    have h2 := condExp_indep_eq ((hca.comp (hgS.measurable k)).comap_le)
      ((pastFiltration g hgS.measurable).le k)
      (comap_measurable (fun ω => g k ω a)).stronglyMeasurable hind'
    rw [hmean k a] at h2
    exact h2
  have hcov : covMat P (g 0) = covMat P (Y 0) := by
    ext a b
    simp only [covMat, Matrix.of_apply]
    rw [hmean 0 a, hmean 0 b, ← clt_integral_euclidean_apply hint0 a,
      ← clt_integral_euclidean_apply hint0 b]
    simp only [sub_zero, hg, PiLp.sub_apply]
    rfl
  have h := theorem_14_11 hmds hgS.measurable hst herg hgL
  rw [hcov] at h
  refine h.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [hg]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hsm : sampleMean Y n ω - μ = (n : ℝ)⁻¹ • ∑ s ∈ Finset.range n, (Y s ω - μ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub, sampleMean,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  rw [hsm, smul_smul, clt_sqrt_mul_inv]

end Econometrics.ErgodicStationary
