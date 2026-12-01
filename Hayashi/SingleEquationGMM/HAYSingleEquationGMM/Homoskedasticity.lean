/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.LRTest
import HAYLargeSampleTheory.Homoskedasticity

/-!
# Implications of conditional homoskedasticity: 2SLS

Hayashi, *Econometrics* (2000), §3.8, pp. 225–228, with Review Questions 3.8.1, 3.8.2, 3.8.4
and 3.8.5 (p. 235).

Proved:
* (3.8.1): under Assumption 3.7, `S = σ²Σ_xx` (`eq_3_8_1`), so `σ² > 0` and `Σ_xx` is
  nonsingular (`homo3_sigmaXX_det`), and `Ŝ = σ̂²S_xx` (3.8.2) is consistent without fourth
  moments (`eq_3_8_2`);
* (3.8.3): the efficient GMM estimator with `Ŝ = σ̂²S_xx` does not depend on `σ̂² ≠ 0` and is
  `δ̂_2SLS = δ̂(S_xx⁻¹)` (`eq_3_8_3`, through `homo3_gmmCoef_smul`); (3.8.4)
  `Avar(δ̂_2SLS) = σ²(Σ_xz'Σ_xx⁻¹Σ_xz)⁻¹` (`eq_3_8_4`, `prop_3_9_a_efficient`); (3.8.9) the
  distance with
  `Ŵ = (σ̂²S_xx)⁻¹` (`eq_3_8_9`);
* **Proposition 3.9**: (a) 2SLS is consistent, asymptotically normal with the sandwich
  (3.5.1) at `W = Σ_xx⁻¹`, and efficient under Assumption 3.7 (`prop_3_9_a`); (b) (3.8.5)–(3.8.6)
  are consistent (`prop_3_9_b`); (c) the `t` and Wald statistics (3.8.7)–(3.8.8) are
  asymptotically `N(0, 1)` and `χ²(#r)` (`prop_3_9_c_t`, `prop_3_9_c_wald`); (d) Sargan's
  statistic (3.8.10) is asymptotically `χ²(K − L)` (`prop_3_9_d`);
* (3.8.11): the LR statistic for 2SLS is nonnegative and equals the Wald statistic for linear
  hypotheses (`eq_3_8_11`);
* **Review Questions 3.8.1** (`review_3_8_1`), **3.8.2** (`review_3_8_2`), **3.8.4**
  (`review_3_8_4_homo`, `review_3_8_4_just`) and **3.8.5** (`review_3_8_5`).

Proposition 3.9(a) asserts consistency of 2SLS "under Assumptions 3.1–3.4"; the proof also
needs `Σ_xx = E(xᵢxᵢ')` finite and nonsingular (implied by (3.8.1) under Assumptions 3.5 and 3.7,
but not by 3.1–3.4), which is added as a hypothesis (corrections).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open Econometrics.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l]
  [DecidableEq k] [DecidableEq l]

/-- Hayashi, (3.8.3), p. 226: the two-stage least squares estimator
`δ̂_2SLS = δ̂(S_xx⁻¹) = (S_xz'S_xx⁻¹S_xz)⁻¹S_xz'S_xx⁻¹s_xy`. -/
noncomputable def tsls (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ l :=
  gmmEst y z x (fun n ω => (sxx x n ω)⁻¹) n ω

/-- Hayashi, (3.8.6), p. 227: `σ̂² = (1/n) Σ (yᵢ − zᵢ'δ̂)²` for an estimator `δ̂`. -/
noncomputable def sig2 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (δhat : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (z t ω) (δhat n ω)) ^ 2

/-- Hayashi, (3.8.2), p. 226: `Ŝ = σ̂²S_xx`. -/
noncomputable def sHomG (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (δhat : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) :
    Matrix k k ℝ :=
  sig2 y z δhat n ω • sxx x n ω

/-- Hayashi, (3.8.10), p. 228: Sargan's statistic
`n(s_xy − S_xzδ̂_2SLS)'S_xx⁻¹(s_xy − S_xzδ̂_2SLS)/σ̂²`, `σ̂²` from the 2SLS residuals. -/
noncomputable def sargan (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * inner ℝ (sxy y x n ω - mulVecE (sxz x z n ω) (tsls y z x n ω))
    (mulVecE (sxx x n ω)⁻¹ (sxy y x n ω - mulVecE (sxz x z n ω) (tsls y z x n ω))) /
    sig2 y z (tsls y z x) n ω

/-! ### `S = σ²Σ_xx` -/

omit [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Under Assumption 3.7, `E(εᵢ²)` exists and equals `σ²` (integrability is forced since Lean's
conditional expectation of a non-integrable function is `0 ≠ σ²`). -/
theorem homo3_integral_sq {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (hx0 : Measurable (x 0)) (h37 : Assumption37 P y z x δ σ2) :
    Integrable (fun ω => olsErr y z δ 0 ω ^ 2) P ∧ ∫ ω, olsErr y z δ 0 ω ^ 2 ∂P = σ2 := by
  have hm : MeasurableSpace.comap (x 0) inferInstance ≤ mΩ := hx0.comap_le
  have hint : Integrable (fun ω => olsErr y z δ 0 ω ^ 2) P := by
    by_contra hn
    have h := h37.2 0
    rw [condExp_of_not_integrable hn] at h
    obtain ⟨ω, hω⟩ := h.exists
    exact h37.1.ne' (by simpa using hω.symm)
  refine ⟨hint, ?_⟩
  rw [← integral_condExp hm, integral_congr_ae (h37.2 0)]
  simp

omit [DecidableEq k] [DecidableEq l] in
/-- Hayashi, (3.8.1), p. 226: under conditional homoskedasticity `S = E(εᵢ²xᵢxᵢ') = σ²Σ_xx`. -/
theorem eq_3_8_1 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (hx0 : Measurable (x 0)) (hg2 : MemLp (gmmG y z x δ 0) 2 P)
    (h37 : Assumption37 P y z x δ σ2) :
    smatG P y z x δ = σ2 • sigmaXX P x := by
  obtain ⟨hint, -⟩ := homo3_integral_sq hx0 h37
  have hm : MeasurableSpace.comap (x 0) inferInstance ≤ mΩ := hx0.comap_le
  ext a b
  have hab : StronglyMeasurable[MeasurableSpace.comap (x 0) inferInstance]
      fun ω => x 0 ω a * x 0 ω b :=
    (((covstat_measurable_coord a).comp (comap_measurable (x 0))).mul
      ((covstat_measurable_coord b).comp (comap_measurable (x 0)))).stronglyMeasurable
  have he : (fun ω => gmmG y z x δ 0 ω a * gmmG y z x δ 0 ω b) =
      (fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y z δ 0 ω ^ 2 := by
    funext ω
    simp only [gmmG, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hprod : Integrable ((fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y z δ 0 ω ^ 2) P := by
    rw [← he]
    exact (lln_memLp_two_coord hg2 a).integrable_mul (lln_memLp_two_coord hg2 b)
  have h1 := condExp_mul_of_stronglyMeasurable_left hab hprod hint
  simp only [smatG, sigmaXX, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he, ← integral_condExp hm, integral_congr_ae h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h37.2 0] with ω hω
  simp only [Pi.mul_apply, hω]
  ring

omit [DecidableEq l] in
/-- Hayashi, p. 226: since `S` is nonsingular (Assumption 3.5), `S = σ²Σ_xx` forces `σ² ≠ 0` and
`Σ_xx` nonsingular. -/
theorem homo3_sigmaXX_det {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (hx0 : Measurable (x 0)) (h5 : Assumption35 P y z x δ)
    (h37 : Assumption37 P y z x δ σ2) : (sigmaXX P x).det ≠ 0 := by
  have h := h5.S_nonsing
  rw [eq_3_8_1 hx0 h5.g_sq h37, Matrix.det_smul] at h
  exact right_ne_zero_of_mul h

omit [DecidableEq k] in
/-- `δ̂(cW) = δ̂(W)` for `c ≠ 0`: the GMM estimator is invariant to rescaling the weight. -/
theorem homo3_gmmCoef_smul (A : Matrix k l ℝ) (W : Matrix k k ℝ) {c : ℝ} (hc : c ≠ 0)
    (b : EuclideanSpace ℝ k) : gmmCoef A (c • W) b = gmmCoef A W b := by
  have hQ : A.transpose * (c • W) * A = c • (A.transpose * W * A) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [gmmCoef, gmmCoef, hQ, homo_inv_smul hc]
  congr 1
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

omit mΩ in
/-- Hayashi, (3.8.3), p. 226: with `Ŝ = σ̂²S_xx`, `σ̂² ≠ 0`, the efficient GMM estimator is
`δ̂((σ̂²S_xx)⁻¹) = δ̂(S_xx⁻¹) = δ̂_2SLS`, which does not depend on `σ̂²`. -/
theorem eq_3_8_3 (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) {s2 : ℕ → Ω → ℝ} (n : ℕ) (ω : Ω) (hs : s2 n ω ≠ 0) :
    gmmEst y z x (fun n ω => (s2 n ω • sxx x n ω)⁻¹) n ω = tsls y z x n ω := by
  rw [tsls, gmmEst, gmmEst, homo_inv_smul hs, homo3_gmmCoef_smul _ _ (inv_ne_zero hs)]

/-- Hayashi, (3.8.4), p. 227: `Avar(δ̂_2SLS)` with `W = (σ²Σ_xx)⁻¹` (equivalently `Σ_xx⁻¹`) and
`S = σ²Σ_xx` is `σ²(Σ_xz'Σ_xx⁻¹Σ_xz)⁻¹`. -/
theorem eq_3_8_4 (A : Matrix k l ℝ) {Sxx : Matrix k k ℝ} (hxx : Sxx.det ≠ 0) {σ2 : ℝ}
    (hσ : σ2 ≠ 0) (hG : (A.transpose * Sxx⁻¹ * A).det ≠ 0) :
    sandwich A Sxx⁻¹ (σ2 • Sxx) = σ2 • (A.transpose * Sxx⁻¹ * A)⁻¹ ∧
      (A.transpose * (σ2 • Sxx)⁻¹ * A)⁻¹ = σ2 • (A.transpose * Sxx⁻¹ * A)⁻¹ := by
  have hSu : IsUnit Sxx.det := isUnit_iff_ne_zero.2 hxx
  refine ⟨?_, ?_⟩
  · have hmid : A.transpose * Sxx⁻¹ * (σ2 • Sxx) * Sxx⁻¹ * A =
        σ2 • (A.transpose * Sxx⁻¹ * A) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (A.transpose * Sxx⁻¹)
        Sxx, Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one]
    rw [sandwich, hmid, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG), Matrix.one_mul]
  · rw [homo_inv_smul hσ, Matrix.mul_smul, Matrix.smul_mul, homo_inv_smul (inv_ne_zero hσ),
      inv_inv]

omit [DecidableEq l] in
/-- Hayashi, (3.8.9), p. 227: `J(δ̃, (σ̂²S_xx)⁻¹) = n(s_xy − S_xzδ̃)'S_xx⁻¹(s_xy − S_xzδ̃)/σ̂²`. -/
theorem eq_3_8_9 (c : ℝ) (A : Matrix k l ℝ) (Sxx : Matrix k k ℝ) {s2 : ℝ} (hs : s2 ≠ 0)
    (b : EuclideanSpace ℝ k) (d : EuclideanSpace ℝ l) :
    jStat c A (s2 • Sxx)⁻¹ b d =
      c * inner ℝ (b - mulVecE A d) (mulVecE Sxx⁻¹ (b - mulVecE A d)) / s2 := by
  have hsm : ∀ (e : ℝ) (B : Matrix k k ℝ) (v : EuclideanSpace ℝ k),
      mulVecE (e • B) v = e • mulVecE B v := fun e B v => by
    ext i
    simp [mulVecE, Matrix.smul_mulVec]
  rw [jStat, homo_inv_smul hs, hsm, real_inner_smul_right]
  field_simp

/-! ### Proposition 3.9 -/

omit [Fintype l] [DecidableEq k] [DecidableEq l] in
/-- `Σ_xx = E(xᵢxᵢ')` is positive semidefinite when `E‖xᵢ‖² < ∞`: `t'Σ_xx t = E[(t'xᵢ)²]`. -/
theorem homo3_sigmaXX_posSemidef {P : Measure Ω} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hx2 : MemLp (x 0) 2 P) : (sigmaXX P x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · exact (loewner_isHermitian_iff _).2 (ols_sigmaXX_transpose P x)
  · have hint : ∀ a b, Integrable (fun ω => x 0 ω a * x 0 ω b) P := fun a b =>
      (lln_memLp_two_coord hx2 a).integrable_mul (lln_memLp_two_coord hx2 b)
    have e : star t ⬝ᵥ (sigmaXX P x).mulVec t = ∫ ω, (∑ a, t a * x 0 ω a) ^ 2 ∂P := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, sigmaXX, Matrix.of_apply]
      have hpt : ∀ ω, (∑ a, t a * x 0 ω a) ^ 2 =
          ∑ a, ∑ b, (t a * t b) * (x 0 ω a * x 0 ω b) := fun ω => by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun b _ => (hint a b).const_mul _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (hint a b).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul]
      ring
    rw [e]
    exact integral_nonneg fun ω => sq_nonneg _

omit [DecidableEq k] [DecidableEq l] in
/-- `S_xx →p Σ_xx` under Assumption 3.2 with `E‖xᵢ‖² < ∞`. -/
theorem homo3_plim_sxx {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) (hx2 : MemLp (x 0) 2 P) :
    PlimMat P (sxx x) (sigmaXX P x) := by
  obtain ⟨hst, herg⟩ := gset_erg_comp h.meas_y h.meas_z h.meas_x h.stationary h.ergodic
    (f := fun w : ℝ × EuclideanSpace ℝ l × EuclideanSpace ℝ k => (w.1, w.2.2))
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact setup_plim_sxx' h.meas_y h.meas_x hst herg hx2

/-- Hayashi, **Proposition 3.9 (a)** (p. 228): under Assumptions 3.1–3.4, with `Σ_xx = E(xᵢxᵢ')`
finite and nonsingular, 2SLS is consistent; under Assumption 3.5 too, it is asymptotically
normal with the sandwich (3.5.1) at `W = Σ_xx⁻¹` (equivalently `(σ²Σ_xx)⁻¹`). -/
theorem prop_3_9_a {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) (hx2 : MemLp (x 0) 2 P) (hxx : (sigmaXX P x).det ≠ 0) :
    TendstoInMeasure P (tsls y z x) atTop (fun _ => δ) ∧
    (Assumption35 P y z x δ → TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (tsls y z x n ω - δ)) atTop id (fun _ => P)
      (multivariateGaussian 0 (sandwich (sigmaXZ P x z) (sigmaXX P x)⁻¹ (smatG P y z x δ)))) := by
  have hpd : (sigmaXX P x).PosDef := (homo3_sigmaXX_posSemidef hx2).posDef_iff_det_ne_zero.2 hxx
  have hW := cmt_plimMat_inv (homo3_plim_sxx h hx2) hxx
  have hQ := (gasy_QW_posDef hpd.inv h.rank).det_pos.ne'
  have hWt : (sigmaXX P x)⁻¹.transpose = (sigmaXX P x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ols_sigmaXX_transpose]
  have hWm : ∀ n, Measurable fun ω => (sxx x n ω)⁻¹ := fun n =>
    setup_measurable_inv.comp (setup_measurable_sxx h.meas_x n)
  exact ⟨prop_3_1_a h hW hQ, fun h5 => prop_3_1_b h h5 hWm hW hWt hQ⟩

/-- Hayashi, **Proposition 3.9 (a)**, efficiency (p. 228): under Assumptions 3.1–3.5 and 3.7
(`E(xᵢxᵢ')` finite), 2SLS is the efficient GMM estimator:
`Avar(δ̂_2SLS) = (Σ_xz'S⁻¹Σ_xz)⁻¹ = σ²(Σ_xz'Σ_xx⁻¹Σ_xz)⁻¹` (3.8.4). -/
theorem prop_3_9_a_efficient {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P) :
    sandwich (sigmaXZ P x z) (sigmaXX P x)⁻¹ (smatG P y z x δ) =
        ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ * sigmaXZ P x z)⁻¹ ∧
      sandwich (sigmaXZ P x z) (sigmaXX P x)⁻¹ (smatG P y z x δ) =
        σ2 • ((sigmaXZ P x z).transpose * (sigmaXX P x)⁻¹ * sigmaXZ P x z)⁻¹ := by
  have hxx := homo3_sigmaXX_det (h.meas_x 0) h5 h37
  have hpd : (sigmaXX P x).PosDef := (homo3_sigmaXX_posSemidef hx2).posDef_iff_det_ne_zero.2 hxx
  have hG := (gasy_QW_posDef hpd.inv h.rank).det_pos.ne'
  obtain ⟨e1, e2⟩ := eq_3_8_4 (sigmaXZ P x z) hxx h37.1.ne' hG
  rw [eq_3_8_1 (h.meas_x 0) h5.g_sq h37, e1, e2]
  exact ⟨rfl, rfl⟩

/-- Hayashi, (3.8.5): `Avar(δ̂_2SLS)^ = σ̂²(S_xz'S_xx⁻¹S_xz)⁻¹` with `σ̂²` from the 2SLS
residuals. -/
noncomputable def avarTsls (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : Matrix l l ℝ :=
  sig2 y z (tsls y z x) n ω • ((sxz x z n ω).transpose * (sxx x n ω)⁻¹ * sxz x z n ω)⁻¹

/-- Hayashi, **Proposition 3.9 (b)** (p. 228) and (3.8.6): under Assumptions 3.1–3.5 and 3.7
with `E(zᵢzᵢ')` and `E(xᵢxᵢ')` finite, `σ̂² →p σ²` and `σ̂²(S_xz'S_xx⁻¹S_xz)⁻¹ →p Avar(δ̂_2SLS)`. -/
theorem prop_3_9_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P) (hz2 : MemLp (z 0) 2 P) :
    TendstoInMeasure P (sig2 y z (tsls y z x)) atTop (fun _ => σ2) ∧
      PlimMat P (avarTsls y z x)
        (σ2 • ((sigmaXZ P x z).transpose * (sigmaXX P x)⁻¹ * sigmaXZ P x z)⁻¹) := by
  have hxx := homo3_sigmaXX_det (h.meas_x 0) h5 h37
  have hpd : (sigmaXX P x).PosDef := (homo3_sigmaXX_posSemidef hx2).posDef_iff_det_ne_zero.2 hxx
  have hG := (gasy_QW_posDef hpd.inv h.rank).det_pos.ne'
  obtain ⟨hint, hσ⟩ := homo3_integral_sq (h.meas_x 0) h37
  have he : MemLp (olsErr y z δ 0) 2 P :=
    (memLp_two_iff_integrable_sq
      (setup_measurable_err h.meas_y h.meas_z δ 0).aestronglyMeasurable).2 hint
  have hs := prop_3_2 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hz2 he
    (prop_3_9_a h hx2 hxx).1
  rw [hσ] at hs
  refine ⟨hs, fun i j => ?_⟩
  have hM := cmt_plimMat_inv (gasy_plim_Q (gset_plim_sxz h)
    (cmt_plimMat_inv (homo3_plim_sxx h hx2) hxx)) hG
  exact cmt_plim_mul hs (hM i j)

/-- Measurability of 2SLS, `σ̂²` and (3.8.5). -/
theorem homo3_measurable {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hz : ∀ t, Measurable (z t))
    (hx : ∀ t, Measurable (x t)) (n : ℕ) :
    Measurable (tsls y z x n) ∧ Measurable (sig2 y z (tsls y z x) n) ∧
      Measurable (avarTsls y z x n) := by
  have ht : ∀ n, Measurable (tsls y z x n) := fun n =>
    gset_measurable_gmmEst hy hz hx (fun n => setup_measurable_inv.comp
      (setup_measurable_sxx hx n)) n
  have hs : Measurable (sig2 y z (tsls y z x) n) :=
    measurable_const.mul (Finset.measurable_sum _ fun t _ => ((hy t).sub
      ((continuous_fst.inner continuous_snd).measurable.comp ((hz t).prodMk (ht n)))).pow_const 2)
  refine ⟨ht n, hs, ?_⟩
  have hA := gset_measurable_sxz hx hz n
  have hAt : Measurable fun ω => (sxz x z n ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  exact hs.smul (setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAt
    (setup_measurable_inv.comp (setup_measurable_sxx hx n))) hA))

/-- Hayashi, **Proposition 3.9 (c)**, the `t`-ratio (3.8.7) (p. 228): under Assumptions 3.1–3.5
and 3.7 with `E(zᵢzᵢ')`, `E(xᵢxᵢ')` finite, `tₗ = (δ̂_2SLS,ₗ − δ̄ₗ)/SEₗ →d N(0, 1)` under
`H₀ : δₗ = δ̄ₗ`. -/
theorem prop_3_9_c_t {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P) (hz2 : MemLp (z 0) 2 P) (j : l) :
    TendstoInDistribution (tStat (tsls y z x) (avarTsls y z x) j (δ j)) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  have hxx := homo3_sigmaXX_det (h.meas_x 0) h5 h37
  have hb := (prop_3_9_a h hx2 hxx).2 h5
  rw [(prop_3_9_a_efficient h h5 h37 hx2).2] at hb
  have hV : (σ2 • ((sigmaXZ P x z).transpose * (sigmaXX P x)⁻¹ * sigmaXZ P x z)⁻¹).PosDef := by
    rw [← (prop_3_9_a_efficient h h5 h37 hx2).2, (prop_3_9_a_efficient h h5 h37 hx2).1]
    exact (gasy_QW_posDef (gset_smat_posDef h5).inv h.rank).inv
  exact gtest_t hV hb (prop_3_9_b h h5 h37 hx2 hz2).2
    (fun n => (homo3_measurable h.meas_y h.meas_z h.meas_x n).2.2) j

/-- Hayashi, **Proposition 3.9 (c)**, the Wald statistic (3.8.8) for linear hypotheses
(p. 228): `W →d χ²(#r)` under `H₀ : Rδ = r` (`R` of full row rank). -/
theorem prop_3_9_c_wald {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ2 : ℝ} (h : GMMAssumptions P y z x δ)
    (h5 : Assumption35 P y z x δ) (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P)
    (hz2 : MemLp (z 0) 2 P) (R : Matrix q l ℝ) (hR : R.rank = Fintype.card q)
    (r : EuclideanSpace ℝ q) (h0 : mulVecE R δ = r) :
    TendstoInDistribution (waldLin R r (tsls y z x) (avarTsls y z x)) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  have hxx := homo3_sigmaXX_det (h.meas_x 0) h5 h37
  have hb := (prop_3_9_a h hx2 hxx).2 h5
  rw [(prop_3_9_a_efficient h h5 h37 hx2).2] at hb
  have hV : (σ2 • ((sigmaXZ P x z).transpose * (sigmaXX P x)⁻¹ * sigmaXZ P x z)⁻¹).PosDef := by
    rw [← (prop_3_9_a_efficient h h5 h37 hx2).2, (prop_3_9_a_efficient h h5 h37 hx2).1]
    exact (gasy_QW_posDef (gset_smat_posDef h5).inv h.rank).inv
  exact gtest_wald (fun n => (homo3_measurable h.meas_y h.meas_z h.meas_x n).1) hV hb
    (prop_3_9_b h h5 h37 hx2 hz2).2
    (fun n => (homo3_measurable h.meas_y h.meas_z h.meas_x n).2.2) R hR r h0

omit mΩ [DecidableEq k] [DecidableEq l] in
/-- `J` of the data is the quadratic form `jStat` in the sample moments. -/
theorem homo3_gmmJ_eq (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (What : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω)
    (d : EuclideanSpace ℝ l) :
    gmmJ y z x What n ω d = jStat n (sxz x z n ω) (What n ω) (sxy y x n ω) d := by
  rw [gmmJ, jStat, eq_3_4_2]

omit mΩ in
/-- Sargan's statistic is Hansen's `J` with `Ŝ = σ̂²S_xx` (when `σ̂² ≠ 0`): (3.8.10) and
Proposition 3.6. -/
theorem homo3_sargan_eq (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (hs : sig2 y z (tsls y z x) n ω ≠ 0) :
    jHansen y z x (sHomG y z x (tsls y z x)) (sHomG y z x (tsls y z x)) n ω =
      sargan y z x n ω := by
  simp only [jHansen, sHomG]
  rw [eq_3_8_3 y z x n ω hs, homo3_gmmJ_eq, eq_3_8_9 _ _ _ hs, sargan]

/-- Hayashi, **Proposition 3.9 (d)** (p. 228): under Assumptions 3.1–3.5 and 3.7 with
`E(zᵢzᵢ')`, `E(xᵢxᵢ')` finite and `K > L`, Sargan's statistic (3.8.10) is asymptotically
`χ²(K − L)`. -/
theorem prop_3_9_d [IsProbabilityMeasure (chiSq (Fintype.card k - Fintype.card l))]
    (hKL : Fintype.card l < Fintype.card k) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ l} {σ2 : ℝ} (h : GMMAssumptions P y z x δ)
    (h5 : Assumption35 P y z x δ) (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P)
    (hz2 : MemLp (z 0) 2 P) :
    TendstoInDistribution (sargan y z x) atTop id (fun _ => P)
      (chiSq (Fintype.card k - Fintype.card l)) := by
  have hs := (prop_3_9_b h h5 h37 hx2 hz2).1
  have hS : PlimMat P (sHomG y z x (tsls y z x)) (smatG P y z x δ) := by
    rw [eq_3_8_1 (h.meas_x 0) h5.g_sq h37]
    intro i j
    exact cmt_plim_mul hs (homo3_plim_sxx h hx2 i j)
  have hSm : ∀ n, Measurable (sHomG y z x (tsls y z x) n) := fun n =>
    (homo3_measurable h.meas_y h.meas_z h.meas_x n).2.1.smul
      (setup_measurable_sxx h.meas_x n)
  have hJ := prop_3_6 hKL h h5 hS hSm
  have hsm : ∀ n, Measurable (sargan y z x n) := fun n => by
    obtain ⟨ht, hs2, -⟩ := homo3_measurable h.meas_y h.meas_z h.meas_x n
    have hg : Measurable fun ω => sxy y x n ω - mulVecE (sxz x z n ω) (tsls y z x n ω) :=
      (setup_measurable_sxy h.meas_y h.meas_x n).sub (setup_measurable_mulVecE.comp
        ((gset_measurable_sxz h.meas_x h.meas_z n).prodMk ht))
    exact (measurable_const.mul ((continuous_fst.inner continuous_snd).measurable.comp
      (hg.prodMk (setup_measurable_mulVecE.comp ((setup_measurable_inv.comp
        (setup_measurable_sxx h.meas_x n)).prodMk hg))))).div hs2
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hJ ?_ fun n => (hsm n).aemeasurable
  have hbad : Tendsto (fun n => P {ω | sig2 y z (tsls y z x) n ω = 0}) atTop (𝓝 0) := by
    rw [tendstoInMeasure_iff_dist] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hs |σ2| (abs_pos.2 h37.1.ne')) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    change sig2 y z (tsls y z x) n ω = 0 at hω
    change |σ2| ≤ dist (sig2 y z (tsls y z x) n ω) σ2
    rw [hω, Real.dist_eq, zero_sub, abs_neg]
  refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hbad (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_)
  change sig2 y z (tsls y z x) n ω = 0
  by_contra hne
  apply hω
  simp only [Pi.sub_apply]
  rw [homo3_sargan_eq y z x n ω hne, sub_self]

/-- Hayashi, (3.8.2), p. 226: under Assumptions 3.1–3.5 and 3.7 with `E(zᵢzᵢ')` and `E(xᵢxᵢ')`
finite, `Ŝ = σ̂²S_xx →p σ²Σ_xx = S` (no fourth-moment assumption needed). -/
theorem eq_3_8_2 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P) (hz2 : MemLp (z 0) 2 P) :
    PlimMat P (sHomG y z x (tsls y z x)) (smatG P y z x δ) := by
  rw [eq_3_8_1 (h.meas_x 0) h5.g_sq h37]
  intro i j
  exact cmt_plim_mul (prop_3_9_b h h5 h37 hx2 hz2).1 (homo3_plim_sxx h hx2 i j)

/-- Hayashi, (3.8.11), p. 228: with `Ŝ = σ̂²S_xx` (`σ̂² > 0`, `S_xx` positive definite) the `LR`
statistic is `n[(s_xy − S_xzδ̄)'S_xx⁻¹(s_xy − S_xzδ̄) − (s_xy − S_xzδ̂)'S_xx⁻¹(s_xy − S_xzδ̂)]/σ̂²`
with `δ̂ = δ̂_2SLS` and `δ̄` the restricted 2SLS estimator; it is nonnegative ("deflation by the
same `σ̂²`"), and for linear hypotheses it equals the Wald statistic
`n(Rδ̂ − r)'[R(S_xz'(σ̂²S_xx)⁻¹S_xz)⁻¹R']⁻¹(Rδ̂ − r)` when the matrices are nonsingular. -/
theorem eq_3_8_11 {q : Type*} [Fintype q] [DecidableEq q] {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix k l ℝ) {Sxx : Matrix k k ℝ} (hSxx : Sxx.PosDef) {s2 : ℝ} (hs : 0 < s2)
    (b : EuclideanSpace ℝ k) (R : Matrix q l ℝ) (r : EuclideanSpace ℝ q)
    (hQ : (A.transpose * (s2 • Sxx)⁻¹ * A).det ≠ 0)
    (hH : (R * (A.transpose * (s2 • Sxx)⁻¹ * A)⁻¹ * R.transpose).det ≠ 0) :
    gmmCoef A (s2 • Sxx)⁻¹ b = gmmCoef A Sxx⁻¹ b ∧
    lrStat c A (s2 • Sxx)⁻¹ b R r =
      (c * inner ℝ (b - mulVecE A (rCoef A (s2 • Sxx)⁻¹ b R r))
          (mulVecE Sxx⁻¹ (b - mulVecE A (rCoef A (s2 • Sxx)⁻¹ b R r))) -
        c * inner ℝ (b - mulVecE A (gmmCoef A Sxx⁻¹ b))
          (mulVecE Sxx⁻¹ (b - mulVecE A (gmmCoef A Sxx⁻¹ b)))) / s2 ∧
    0 ≤ lrStat c A (s2 • Sxx)⁻¹ b R r ∧
    lrStat c A (s2 • Sxx)⁻¹ b R r = c * inner ℝ (mulVecE R (gmmCoef A Sxx⁻¹ b) - r)
      (mulVecE (R * (A.transpose * (s2 • Sxx)⁻¹ * A)⁻¹ * R.transpose)⁻¹
        (mulVecE R (gmmCoef A Sxx⁻¹ b) - r)) := by
  have hs0 : s2 ≠ 0 := hs.ne'
  have he : gmmCoef A (s2 • Sxx)⁻¹ b = gmmCoef A Sxx⁻¹ b := by
    rw [homo_inv_smul hs0, homo3_gmmCoef_smul _ _ (inv_ne_zero hs0)]
  have hWpd : (s2 • Sxx)⁻¹.PosDef := (hSxx.smul hs).inv
  have hWt : (s2 • Sxx)⁻¹.transpose = (s2 • Sxx)⁻¹ :=
    (loewner_isHermitian_iff _).1 hWpd.isHermitian
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [lrStat, eq_3_8_9 _ _ _ hs0, eq_3_8_9 _ _ _ hs0, he, sub_div]
  · rw [lrStat, sub_nonneg]
    exact eq_3_4_8 hc A hWpd.posSemidef hQ b _
  · rw [exercise_3_8_c c A _ hWt b R r hQ hH, he]

/-- Hayashi, **Review Question 3.8.1** (p. 235): under conditional homoskedasticity the
two-step efficient GMM estimator (with `Ŝ` from (3.5.10), which converges to `σ²Σ_xx`) has
`Avar = (Σ_xz'S⁻¹Σ_xz)⁻¹ = σ²(Σ_xz'Σ_xx⁻¹Σ_xz)⁻¹`, the same as 2SLS (3.8.4). -/
theorem review_3_8_1 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h36 : Assumption36 P z x) (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P)
    {What : ℕ → Ω → Matrix k k ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix k k ℝ}
    (hW : PlimMat P What W) (hQ : ((sigmaXZ P x z).transpose * W * sigmaXZ P x z).det ≠ 0) :
    PlimMat P (sHatG y z x (gmmEst y z x What)) (σ2 • sigmaXX P x) ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(n : ℝ) • (gmmEst y z x (fun n ω => (sHatG y z x (gmmEst y z x What) n ω)⁻¹) n ω - δ))
      atTop id (fun _ => P)
      (multivariateGaussian 0 (σ2 • ((sigmaXZ P x z).transpose * (sigmaXX P x)⁻¹ *
        sigmaXZ P x z)⁻¹)) := by
  obtain ⟨hS, -, hb⟩ := gEff_two_step h h5 h36 hWm hW hQ
  have e := (prop_3_9_a_efficient h h5 h37 hx2)
  rw [← e.2, e.1]
  rw [eq_3_8_1 (h.meas_x 0) h5.g_sq h37] at hS
  refine ⟨hS, ?_⟩
  rwa [eq_3_8_1 (h.meas_x 0) h5.g_sq h37] at hb ⊢

/-- Hayashi, **Review Question 3.8.2** (p. 235): without conditional homoskedasticity 2SLS is
still consistent and asymptotically normal, with
`Avar = (Σ'Σ_xx⁻¹Σ)⁻¹Σ'Σ_xx⁻¹SΣ_xx⁻¹Σ(Σ'Σ_xx⁻¹Σ)⁻¹`;
`σ̂²S_xx →p E(εᵢ²)Σ_xx` (not `S` in general); and this `Avar` is no smaller than the efficient
`(Σ'S⁻¹Σ)⁻¹` (2SLS is a GMM estimator with a weight that need not be efficient). -/
theorem review_3_8_2 {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ) (hx2 : MemLp (x 0) 2 P)
    (hz2 : MemLp (z 0) 2 P) (he : MemLp (olsErr y z δ 0) 2 P) (hxx : (sigmaXX P x).det ≠ 0) :
    TendstoInMeasure P (tsls y z x) atTop (fun _ => δ) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (tsls y z x n ω - δ)) atTop id
      (fun _ => P)
      (multivariateGaussian 0 (sandwich (sigmaXZ P x z) (sigmaXX P x)⁻¹ (smatG P y z x δ))) ∧
    PlimMat P (sHomG y z x (tsls y z x)) ((∫ ω, olsErr y z δ 0 ω ^ 2 ∂P) • sigmaXX P x) ∧
    (sandwich (sigmaXZ P x z) (sigmaXX P x)⁻¹ (smatG P y z x δ) -
      ((sigmaXZ P x z).transpose * (smatG P y z x δ)⁻¹ * sigmaXZ P x z)⁻¹).PosSemidef := by
  have ha := prop_3_9_a h hx2 hxx
  have hs := prop_3_2 h.meas_y h.meas_z h.meas_x h.stationary h.ergodic hz2 he ha.1
  have hpd : (sigmaXX P x).PosDef := (homo3_sigmaXX_posSemidef hx2).posDef_iff_det_ne_zero.2 hxx
  have hSpd := gset_smat_posDef h5
  refine ⟨ha.1, ha.2 h5, fun i j => cmt_plim_mul hs (homo3_plim_sxx h hx2 i j), ?_⟩
  exact eq_3_5_11 _ ((loewner_isHermitian_iff _).1 hpd.inv.isHermitian)
    (gasy_QW_posDef hpd.inv h.rank).det_pos.ne' hSpd
    (gasy_QW_posDef hSpd.inv h.rank).det_pos.ne'

/-- Hayashi, **Review Question 3.8.4** (p. 235), first case (conditional homoskedasticity):
under Assumptions 3.1–3.5 and 3.7 with `E(xᵢxᵢ')` finite, for any consistent `Ŝ`,
`√n(δ̂_2SLS − δ̂(Ŝ⁻¹)) →p 0` (2SLS is `δ̂((σ²S_xx)⁻¹)` and `(σ²S_xx)⁻¹`, `Ŝ⁻¹` have the same
limit `S⁻¹`; Review Question 3.5.3). -/
theorem review_3_8_4_homo {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {z : ℕ → Ω → EuclideanSpace ℝ l} {x : ℕ → Ω → EuclideanSpace ℝ k} {δ : EuclideanSpace ℝ l}
    {σ2 : ℝ} (h : GMMAssumptions P y z x δ) (h5 : Assumption35 P y z x δ)
    (h37 : Assumption37 P y z x δ σ2) (hx2 : MemLp (x 0) 2 P)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smatG P y z x δ)) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • tsls y z x n ω -
      √(n : ℝ) • gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω) atTop 0 := by
  have hSeq := eq_3_8_1 (h.meas_x 0) h5.g_sq h37
  have hxx := homo3_sigmaXX_det (h.meas_x 0) h5 h37
  have hG := (gasy_QW_posDef (gset_smat_posDef h5).inv h.rank).det_pos.ne'
  have ht : tsls y z x = gmmEst y z x (fun n ω => ((fun _ _ => σ2) n ω • sxx x n ω)⁻¹) :=
    funext fun n => funext fun ω => (eq_3_8_3 y z x n ω h37.1.ne').symm
  have hW₁ : PlimMat P (fun n ω => (σ2 • sxx x n ω)⁻¹) (smatG P y z x δ)⁻¹ := by
    rw [hSeq]
    refine cmt_plimMat_inv (fun i j => ?_) (by rw [← hSeq]; exact h5.S_nonsing)
    exact cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)
      (homo3_plim_sxx h hx2 i j)
  rw [ht]
  exact review_3_5_3 h h5 hW₁ (cmt_plimMat_inv hS h5.S_nonsing) hG

omit mΩ in
/-- Hayashi, **Review Question 3.8.5** (p. 235): if the equation is just identified (`K = L`)
and `S_xz`, `S_xx` are nonsingular, 2SLS (3.8.3) reduces to IV (3.4.4). -/
theorem review_3_8_5 {y : ℕ → Ω → ℝ} {z x : ℕ → Ω → EuclideanSpace ℝ k} (n : ℕ) (ω : Ω)
    (hA : (sxz x z n ω).det ≠ 0) (hxx : (sxx x n ω).det ≠ 0) :
    tsls y z x n ω = mulVecE (sxz x z n ω)⁻¹ (sxy y x n ω) := by
  rw [tsls, gmmEst, eq_3_4_4 _ _ hA (Matrix.isUnit_nonsing_inv_det_iff.2
    (isUnit_iff_ne_zero.2 hxx)).ne_zero]

/-- Hayashi, **Review Question 3.8.4** (p. 235), second case (exact identification): if `K = L`
and `S_xz`, `S_xx`, `Ŝ` are nonsingular then `δ̂_2SLS = δ̂(Ŝ⁻¹) = δ̂_IV`; so if `Σ_xz`, `Σ_xx`,
`S` are nonsingular and `S_xz`, `S_xx`, `Ŝ` converge to them, `√n(δ̂_2SLS − δ̂(Ŝ⁻¹)) →p 0`
(the difference vanishes with probability approaching one). -/
theorem review_3_8_4_just {P : Measure Ω} {y : ℕ → Ω → ℝ} {z x : ℕ → Ω → EuclideanSpace ℝ k}
    {Shat : ℕ → Ω → Matrix k k ℝ} {Sxz Sxx S : Matrix k k ℝ} (hA : PlimMat P (sxz x z) Sxz)
    (hX : PlimMat P (sxx x) Sxx) (hS : PlimMat P Shat S) (hAd : Sxz.det ≠ 0)
    (hXd : Sxx.det ≠ 0) (hSd : S.det ≠ 0) :
    (∀ n ω, (sxz x z n ω).det ≠ 0 → (sxx x n ω).det ≠ 0 → (Shat n ω).det ≠ 0 →
      tsls y z x n ω = gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω) ∧
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • tsls y z x n ω -
      √(n : ℝ) • gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω) atTop 0 := by
  have heq : ∀ n ω, (sxz x z n ω).det ≠ 0 → (sxx x n ω).det ≠ 0 → (Shat n ω).det ≠ 0 →
      tsls y z x n ω = gmmEst y z x (fun n ω => (Shat n ω)⁻¹) n ω := fun n ω h1 h2 h3 => by
    rw [review_3_8_5 n ω h1 h2, gmmEst, eq_3_4_4 _ _ h1 (Matrix.isUnit_nonsing_inv_det_iff.2
      (isUnit_iff_ne_zero.2 h3)).ne_zero]
  refine ⟨heq, ?_⟩
  have h1 := setup_prob_det_eq_zero hA hAd
  have h2 := setup_prob_det_eq_zero hX hXd
  have h3 := setup_prob_det_eq_zero hS hSd
  have hb : Tendsto (fun n => P {ω | (sxz x z n ω).det = 0} + (P {ω | (sxx x n ω).det = 0} +
      P {ω | (Shat n ω).det = 0})) atTop (𝓝 0) := by simpa using h1.add (h2.add h3)
  refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hb (fun _ => zero_le) fun n => ?_)
  refine (measure_mono (t := {ω | (sxz x z n ω).det = 0} ∪ ({ω | (sxx x n ω).det = 0} ∪
    {ω | (Shat n ω).det = 0})) fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_union_le _ _)))
  by_contra hne
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hne
  apply hω
  rw [heq n ω hne.1 hne.2.1 hne.2.2, sub_self]

end Hayashi.SingleEquationGMM
