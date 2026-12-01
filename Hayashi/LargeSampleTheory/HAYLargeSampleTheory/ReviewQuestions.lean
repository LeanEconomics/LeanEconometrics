/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.Homoskedasticity
import HAYLargeSampleTheory.EstimatingS
import HAYLargeSampleTheory.Projection

/-!
# Review Questions of Chapter 2

Hayashi, *Econometrics* (2000), Questions for Review, pp. 96–164. Review Questions proved in
other modules (or in F4/F5) are listed in the source map.

Proved here:
* 2.1.5: `√n(1/z̄ₙ − 1/μ) →d N(0, σ²/μ⁴)` (`review_2_1_5`);
* 2.2.4: with nonrandom `xᵢ` and i.i.d. mean-zero `εᵢ`, `{xᵢεᵢ}` is an m.d.s. but not stationary
  when `xᵢ²` varies (`review_2_2_4_mds`, `review_2_2_4_not_stationary`);
* 2.3.1: `E(y | x) = x'β` implies `E(xε) = 0` (`review_2_3_1`);
* 2.3.2(b): with a constant regressor, finite `S` implies finite `E(εᵢ²)` (`review_2_3_2_b`);
* 2.3.3: `S = E[f(xᵢ)xᵢxᵢ']` with `f(xᵢ) = E(εᵢ² | xᵢ)` (`review_2_3_3`);
* 2.6.2: under Assumption 2.7 (and 2.6) the robust `Avar(b)^` (2.3.5) is also consistent for
  `σ²Σ_xx⁻¹` (`review_2_6_2`);
* 2.8.1: `E(ηᵢ | xᵢ) = 0` and `zᵢ = f(xᵢ)` give `E(zᵢηᵢ) = 0` (`review_2_8_1`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics Econometrics.ErgodicStationary

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, **Review Question 2.1.5** (p. 97): for an i.i.d. sequence with mean `μ ≠ 0` and
variance `σ²`, `√n(1/z̄ₙ − 1/μ) →d N(0, σ²/μ⁴)` (the delta method with Lindeberg–Lévy). -/
theorem review_2_1_5 [IsProbabilityMeasure P] {z : ℕ → Ω → ℝ} (hz : RandomSample P z)
    (hL : MemLp (z 0) 2 P) {μ : ℝ} (hμ : ∫ ω, z 0 ω ∂P = μ) (hμ0 : μ ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * ((sampleMean z n ω)⁻¹ - μ⁻¹)) atTop id
      (fun _ => P) (gaussianReal 0 (Var[z 0; P] / μ ^ 4).toNNReal) := by
  set u : ℕ → Ω → ℝ := fun i ω => z i ω - μ
  have huS : RandomSample P u := hz.comp (measurable_id.sub_const μ)
  have hu0 : ∫ ω, u 0 ω ∂P = 0 := by
    simp only [u]
    rw [integral_sub (hL.integrable one_le_two) (integrable_const μ), hμ]
    simp
  have huL : MemLp (u 0) 2 P := hL.sub (memLp_const μ)
  have hmds := mds_of_iid huS (huL.integrable one_le_two) hu0
  obtain ⟨hst, herg⟩ := erg_randomSample huS
  have hvar : ∫ ω, u 0 ω ^ 2 ∂P = Var[z 0; P] := by
    rw [variance_eq_sub hL, hμ]
    have h1 : (fun ω => u 0 ω ^ 2) = fun ω => z 0 ω ^ 2 - 2 * μ * z 0 ω + μ ^ 2 := by
      funext ω
      simp only [u]
      ring
    have i1 : Integrable (fun ω => z 0 ω ^ 2) P := hL.integrable_sq
    have i2 : Integrable (fun ω => 2 * μ * z 0 ω) P := (hL.integrable one_le_two).const_mul _
    have i12 : Integrable (fun ω => z 0 ω ^ 2 - 2 * μ * z 0 ω) P := i1.sub i2
    change _ = ∫ ω, z 0 ω ^ 2 ∂P - μ ^ 2
    rw [h1, integral_add i12 (integrable_const _), integral_sub i1 i2, integral_const_mul, hμ]
    simp
    ring
  have hclt := mdsclt_scalar hmds hst herg huL (HasLaw.id (μ := gaussianReal 0
    (∫ ω, u 0 ω ^ 2 ∂P).toNNReal))
  have hX : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (sampleMean z n ω - μ)) atTop id
      (fun _ => P) (gaussianReal 0 (Var[z 0; P]).toNNReal) := by
    rw [← hvar]
    refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
    simp only [u, sampleMean, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
      have h1 : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := clt_sqrt_mul_inv n
      have h2 : (√(n : ℝ))⁻¹ * n = √(n : ℝ) := by
        rw [inv_mul_eq_div, div_eq_iff hs, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      set S := ∑ x ∈ Finset.range n, z x ω
      rw [show (√(n : ℝ))⁻¹ * (S - n * μ) = (√(n : ℝ))⁻¹ * S - ((√(n : ℝ))⁻¹ * n) * μ by ring,
        h2, show √(n : ℝ) * ((n : ℝ)⁻¹ * S - μ) = (√(n : ℝ) * (n : ℝ)⁻¹) * S - √(n : ℝ) * μ by
          ring, h1]
  have hm : ∀ n, AEMeasurable (fun ω => (sampleMean z n ω)⁻¹) P := fun n =>
    (randomSample_measurable_sampleMean hz.measurable n).inv.aemeasurable
  have h := delta_method_real hX (hasDerivAt_inv hμ0) hm
  convert h using 3
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal', inv_pow, neg_sq]
  rw [max_eq_left (div_nonneg (variance_nonneg _ _) (by positivity)),
    max_eq_left (variance_nonneg _ _)]
  ring

/-- Hayashi, **Review Question 2.3.1** (p. 116): if `E(y | x) = x'β`, then with `ε = y − x'β`,
`E(xε) = 0` (since `E(ε | x) = 0`). -/
theorem review_2_3_1 [IsProbabilityMeasure P] {k : Type*} [Fintype k] {x : Ω → EuclideanSpace ℝ k}
    (hxm : Measurable x) (hx : MemLp x 2 P) {y : Ω → ℝ} (hy : MemLp y 2 P)
    {β : EuclideanSpace ℝ k}
    (hlin : P[y | MeasurableSpace.comap x inferInstance] =ᵐ[P] fun ω => inner ℝ (x ω) β)
    (a : k) : ∫ ω, x ω a * (y ω - inner ℝ (x ω) β) ∂P = 0 := by
  have hφ : StronglyMeasurable[MeasurableSpace.comap x inferInstance] fun ω => x ω a :=
    ((covstat_measurable_coord a).comp (comap_measurable x)).stronglyMeasurable
  have h := review_2_9_1 hxm hy hφ (lln_memLp_two_coord hx a)
  have he : (fun ω => x ω a * (y ω - inner ℝ (x ω) β)) =ᵐ[P]
      fun ω => (y ω - P[y | MeasurableSpace.comap x inferInstance] ω) * x ω a := by
    filter_upwards [hlin] with ω hω
    rw [hω]
    ring
  rw [integral_congr_ae he, h]

/-- Hayashi, **Review Question 2.8.1** (p. 137): if `E(ηᵢ | xᵢ) = 0` and `zᵢ` is a
(square-integrable) function of `xᵢ`, then `E(zᵢηᵢ) = 0` (Law of Total Expectations). -/
theorem review_2_8_1 [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E] {x : Ω → E}
    (hxm : Measurable x) {η : Ω → ℝ} (hη : MemLp η 2 P)
    (h0 : P[η | MeasurableSpace.comap x inferInstance] =ᵐ[P] 0) {f : E → ℝ} (hf : Measurable f)
    (hz : MemLp (fun ω => f (x ω)) 2 P) : ∫ ω, f (x ω) * η ω ∂P = 0 := by
  have hφ : StronglyMeasurable[MeasurableSpace.comap x inferInstance] fun ω => f (x ω) :=
    (hf.comp (comap_measurable x)).stronglyMeasurable
  have h1 := condExp_mul_of_stronglyMeasurable_left hφ (hz.integrable_mul hη)
    (hη.integrable one_le_two)
  have he : (fun ω => f (x ω) * η ω) = (fun ω => f (x ω)) * η := rfl
  rw [he, ← integral_condExp hxm.comap_le]
  refine (integral_congr_ae h1).trans ?_
  rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P by simp]
  refine integral_congr_ae ?_
  filter_upwards [h0] with ω hω
  simp [hω]

variable {k : Type*} [Fintype k] [DecidableEq k]
  {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

omit [DecidableEq k] in
/-- Hayashi, **Review Question 2.3.2 (b)** (p. 116): if the first regressor is the constant `1`,
finite `S = E(gᵢgᵢ')` implies a finite `E(εᵢ²)` (the corresponding element of `S`). -/
theorem review_2_3_2_b {a : k} (hone : ∀ ω, x 0 ω a = 1) (hg2 : MemLp (olsG y x β 0) 2 P) :
    MemLp (olsErr y x β 0) 2 P := by
  have h := lln_memLp_two_coord hg2 a
  exact h.ae_eq (Eventually.of_forall fun ω => by simp [olsG, hone ω])

omit [DecidableEq k] in
/-- Hayashi, **Review Question 2.3.3** (p. 116): with `f(xᵢ) = E(εᵢ² | xᵢ)`,
`S = E(εᵢ²xᵢxᵢ') = E[f(xᵢ)xᵢxᵢ']` (Law of Total Expectations). -/
theorem review_2_3_3 [IsProbabilityMeasure P] (hx0 : Measurable (x 0))
    (hg2 : MemLp (olsG y x β 0) 2 P) (he : Integrable (fun ω => olsErr y x β 0 ω ^ 2) P) :
    smat P y x β = Matrix.of fun a b => ∫ ω,
      P[fun ω => olsErr y x β 0 ω ^ 2 | MeasurableSpace.comap (x 0) inferInstance] ω *
        (x 0 ω a * x 0 ω b) ∂P := by
  have hm : MeasurableSpace.comap (x 0) inferInstance ≤ mΩ := hx0.comap_le
  ext a b
  have hab : StronglyMeasurable[MeasurableSpace.comap (x 0) inferInstance]
      fun ω => x 0 ω a * x 0 ω b :=
    (((covstat_measurable_coord a).comp (comap_measurable (x 0))).mul
      ((covstat_measurable_coord b).comp (comap_measurable (x 0)))).stronglyMeasurable
  have hgg : (fun ω => olsG y x β 0 ω a * olsG y x β 0 ω b) =
      (fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y x β 0 ω ^ 2 := by
    funext ω
    simp only [olsG, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hprod : Integrable ((fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y x β 0 ω ^ 2) P := by
    rw [← hgg]
    exact (lln_memLp_two_coord hg2 a).integrable_mul (lln_memLp_two_coord hg2 b)
  have h1 := condExp_mul_of_stronglyMeasurable_left hab hprod he
  simp only [smat, Matrix.of_apply]
  rw [hgg, ← integral_condExp hm, integral_congr_ae h1]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)

/-- Hayashi, **Review Question 2.6.2** (p. 130): under Assumptions 2.1–2.7 the robust estimator
(2.3.5) with Proposition 2.4's `Ŝ` is also consistent for `Avar(b) = σ²Σ_xx⁻¹` (2.6.5); the
finite-sample formula (2.6.2) needs fewer estimated parameters. -/
theorem review_2_6_2 [IsProbabilityMeasure P] {σ2 : ℝ} (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (h26 : Assumption26 P x) (h27 : Assumption27 P y x β σ2) :
    PlimMat P (avarHat x (sHat y x (olsB y x))) (σ2 • (sigmaXX P x)⁻¹) := by
  rw [← eq_2_6_5 (h.meas_x 0) h5.g_sq h27]
  exact (eq_2_5_4 h h5 h26).2

/-- Hayashi, **Review Question 2.2.4** (p. 108), the m.d.s. part: for nonrandom `xᵢ` and i.i.d.
`εᵢ` with mean zero, `{xᵢεᵢ}` is a martingale difference sequence (with respect to the past of
`ε`). -/
theorem review_2_2_4_mds [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hε : RandomSample P ε)
    (hint : Integrable (ε 0) P) (h0 : ∫ ω, ε 0 ω ∂P = 0) (c : ℕ → ℝ) :
    IsMDS P (pastFiltration ε hε.measurable) (fun k ω => c k * ε k ω) := by
  have hmds := mds_of_iid hε hint h0
  exact mds_mul_predictable hmds (h := fun k _ => c k) (fun k => stronglyMeasurable_const)
    fun k => (hmds.2.1 k).const_mul _

/-- Hayashi, **Review Question 2.2.4** (p. 108), the stationarity part: if `x₀² ≠ x₁²` and
`Var(εᵢ) > 0`, `{xᵢεᵢ}` is not (strictly) stationary: `E[(xᵢεᵢ)²] = xᵢ²E(εᵢ²)` varies with
`i`. -/
theorem review_2_2_4_not_stationary [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hε : RandomSample P ε) (hpos : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) (c : ℕ → ℝ)
    (hc : c 1 ^ 2 ≠ c 0 ^ 2) : ¬IsStrictlyStationary P (fun k ω => c k * ε k ω) := by
  intro hst
  have hm : ∀ k, Measurable fun ω => c k * ε k ω := fun k => measurable_const.mul
    (hε.measurable k)
  have hid := ((stat_identDistrib hm hst 1).comp (measurable_id.pow_const 2)).integral_eq
  have he1 := ((hε.identDistrib 1).comp (measurable_id.pow_const 2)).integral_eq
  simp only [Function.comp_def, mul_pow, id] at hid he1
  rw [integral_const_mul, integral_const_mul, he1] at hid
  exact hc (mul_right_cancel₀ hpos.ne' hid)

end Hayashi.LargeSampleTheory
