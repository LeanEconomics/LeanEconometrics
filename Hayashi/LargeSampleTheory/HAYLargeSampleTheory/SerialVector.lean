/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.SerialCorrelation
import EMFSamplingDistributions.GaussianQuadratic

/-!
# Proposition 2.9 for `p` autocorrelations: Box–Pierce and Ljung–Box

Hayashi, *Econometrics* (2000), §2.10, pp. 142–144: Proposition 2.9 and (2.10.3)–(2.10.5) for an
arbitrary number `p ≥ 1` of autocorrelations, under the hypotheses of Analytical Exercise 9
(`SerialHyp`: `{εₜ}` a strictly stationary, ergodic martingale difference sequence with own
conditional homoskedasticity `E(εₜ² | ℱ t) = σ² > 0`). The population mean `0` is used in the
sample autocovariances (allowed by the book, p. 142); the version with the sample mean `z̄ₙ` is
`prop_2_9_rho_mean` in `ModifiedQ`, a special case of Proposition 2.10.

Proved:
* the vector `hₛ = (εₜεₜ₋₁, …, εₜεₜ₋ₚ)'` (`t = s + p`) is a stationary ergodic m.d.s. with
  `E(hₛhₛ') = σ⁴Iₚ` (`servec_mds`, `servec_erg`, `servec_cov`), the off-diagonal elements
  vanishing by the law of total expectations and the diagonal ones equal to `σ⁴` without any
  fourth-moment assumption (`serial_sq_mul_sq`);
* **Proposition 2.9**: `√n γ̂ →d N(0, σ⁴Iₚ)` (`prop_2_9_gamma`) and `√n ρ̂ →d N(0, Iₚ)`
  (`prop_2_9_rho`), `γ̂ = (γ̂₁, …, γ̂ₚ)'`, `ρ̂ = (ρ̂₁, …, ρ̂ₚ)'`;
* (2.10.4): the Box–Pierce `Q = n Σⱼ ρ̂ⱼ² →d χ²(p)` (`eq_2_10_4_p`);
* (2.10.5): the Ljung–Box `Q = n(n + 2) Σⱼ ρ̂ⱼ²/(n − j) →d χ²(p)` (`eq_2_10_5_p`).

The non-ergodic version of Proposition 2.9 (Hall and Heyde, 1980, Theorem 6.7) is not formalised;
the book leaves the ergodic case, proved here, as Analytical Exercise 9.
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.SamplingDistributions
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {ε : ℕ → Ω → ℝ} {σ2 : ℝ}

/-- The filtration shifted by `p` dates, `k ↦ ℱ (k + p)`. -/
def servecFiltration (ℱ : Filtration ℕ mΩ) (p : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (k + p)
  mono' := fun _ _ h => ℱ.mono (by omega)
  le' := fun k => ℱ.le (k + p)

/-- The vector `hₛ = (εₜεₜ₋₁, …, εₜεₜ₋ₚ)'` at date `t = s + p` (coordinate `j` is lag `j + 1`). -/
noncomputable def servecG (ε : ℕ → Ω → ℝ) (p s : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => ε (s + p) ω * ε (s + (p - (j + 1))) ω

/-- Hayashi, p. 143: `γ̂ = (γ̂₁, …, γ̂ₚ)'` (known mean `0`, (2.10.1)). -/
noncomputable def gammaVec (ε : ℕ → Ω → ℝ) (p n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => gammaHat ε (j + 1) n ω

/-- Hayashi, p. 143: `ρ̂ = (ρ̂₁, …, ρ̂ₚ)'` ((2.10.2)). -/
noncomputable def rhoVec (ε : ℕ → Ω → ℝ) (p n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => rhoHat ε (j + 1) n ω

/-- `hₛ` is a martingale difference sequence with respect to `ℱ (· + p)`. -/
theorem servec_mds [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (p : ℕ) :
    IsMDSVec P (servecFiltration ℱ p) (servecG ε p) := by
  intro j
  have hj := j.isLt
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
  · change StronglyMeasurable[ℱ (s + 1 + p)]
      (fun ω => ε (s + p) ω * ε (s + (p - (j + 1))) ω)
    exact ((h.mds.1 (s + p)).mono (ℱ.mono (by omega))).mul
      ((h.mds.1 _).mono (ℱ.mono (by omega)))
  · exact (serial_memLp h _).integrable_mul (serial_memLp h _)
  · change P[fun ω => ε (s + p) ω * ε (s + (p - (j + 1))) ω | ℱ (s + p)] =ᵐ[P] 0
    have hm : StronglyMeasurable[ℱ (s + p)] (ε (s + (p - (j + 1)))) :=
      (h.mds.1 _).mono (ℱ.mono (by omega))
    have h1 := condExp_mul_of_stronglyMeasurable_left hm
      ((serial_memLp h _).integrable_mul (serial_memLp h (s + p))) (h.mds.2.1 (s + p))
    have he : (fun ω => ε (s + p) ω * ε (s + (p - (j + 1))) ω) =
        ε (s + (p - (j + 1))) * ε (s + p) := by
      funext ω
      simp [mul_comm]
    rw [he]
    filter_upwards [h1, h.mds.2.2 (s + p)] with ω h1ω h2ω
    rw [h1ω, Pi.mul_apply, h2ω]
    simp

/-- `hₛ` is measurable. -/
theorem servec_measurable (h : SerialHyp P ℱ ε σ2) (p s : ℕ) : Measurable (servecG ε p s) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.2 fun _ => (serial_measurable h _).mul (serial_measurable h _))

/-- `hₛ` is strictly stationary and ergodic (a function of the future path of `ε`). -/
theorem servec_erg [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (p : ℕ) :
    IsStrictlyStationary P (servecG ε p) ∧ IsErgodicProc P (servecG ε p) := by
  have hφ : Measurable fun x : ℕ → ℝ =>
      (WithLp.toLp 2 fun j : Fin p => x p * x (p - (j + 1)) : EuclideanSpace ℝ (Fin p)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).mul (measurable_pi_apply _))
  exact ⟨stat_comp_future (serial_measurable h) h.stationary hφ, erg_comp_future h.ergodic hφ⟩

/-- `E‖hₛ‖² < ∞`. -/
theorem servec_memLp [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (p s : ℕ) :
    MemLp (servecG ε p s) 2 P := by
  refine MemLp.of_eval_piLp fun j => ?_
  have hj := j.isLt
  exact serial_memLp_mul h (by omega)

/-- `E(εₐεᵦεₜ²) = σ²E(εₐεᵦ)` for `a, b < t`. -/
theorem servec_cross [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) {a b t : ℕ}
    (ha : a < t) (hb : b < t) :
    ∫ ω, ε a ω * ε b ω * ε t ω ^ 2 ∂P = σ2 * ∫ ω, ε a ω * ε b ω ∂P := by
  have hdom : Integrable (fun ω => ε a ω * ε b ω * ε t ω ^ 2) P := by
    refine ((serial_sq_mul_sq h ha).1.add (serial_sq_mul_sq h hb).1).mono'
      (((serial_measurable h a).mul (serial_measurable h b)).mul
        ((serial_measurable h t).pow_const 2)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    change _ ≤ ε a ω ^ 2 * ε t ω ^ 2 + ε b ω ^ 2 * ε t ω ^ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (ε t ω))]
    have h1 : |ε a ω * ε b ω| ≤ ε a ω ^ 2 + ε b ω ^ 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (ε a ω), abs_nonneg (ε b ω), sq_abs (ε a ω), sq_abs (ε b ω),
        sq_nonneg (|ε a ω| - |ε b ω|)]
    nlinarith [sq_nonneg (ε t ω)]
  have hm : StronglyMeasurable[ℱ t] (fun ω => ε a ω * ε b ω) :=
    ((h.mds.1 a).mono (ℱ.mono (by omega))).mul ((h.mds.1 b).mono (ℱ.mono (by omega)))
  have h1 := condExp_mul_of_stronglyMeasurable_left hm hdom (serial_memLp h t).integrable_sq
  have he : (fun ω => ε a ω * ε b ω * ε t ω ^ 2) =
      (fun ω => ε a ω * ε b ω) * fun ω => ε t ω ^ 2 := rfl
  rw [he, ← integral_condExp (ℱ.le t), integral_congr_ae h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h.homosk t] with ω hω
  simp only [Pi.mul_apply, hω]
  ring

/-- Hayashi, p. 143: `E(hₛhₛ') = σ⁴Iₚ`. -/
theorem servec_cov [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (p : ℕ) :
    covMat P (servecG ε p 0) = (σ2 ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [mdsclt_covMat_eq (servec_mds h p) 0]
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  simp only [servecG, Matrix.of_apply, zero_add, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, PiLp.toLp_apply]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, mul_one]
    rw [← (serial_sq_mul_sq h (s := p - (a + 1)) (t := p) (by omega)).2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  · simp only [hab, ite_false, mul_zero]
    have hne : p - (a + 1) ≠ p - (b + 1) := by
      intro he
      exact hab (Fin.ext (by omega))
    have h1 := servec_cross h (a := p - (a + 1)) (b := p - (b + 1)) (t := p) (by omega)
      (by omega)
    have h2 : ∫ ω, ε (p - (a + 1)) ω * ε (p - (b + 1)) ω ∂P = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact theorem_14_10 h.mds (serial_memLp h) hlt
      · rw [← theorem_14_10 h.mds (serial_memLp h) hgt]
        exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
    rw [h2, mul_zero] at h1
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)

/-- The martingale difference CLT for `hₛ`: `n^{−1/2} Σ_{s<n} hₛ →d N(0, σ⁴Iₚ)`. -/
theorem servec_clt [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (p : ℕ) :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ s ∈ Finset.range n, servecG ε p s ω)
      atTop id (fun _ => P)
      (multivariateGaussian 0 ((σ2 ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))) := by
  obtain ⟨hst, herg⟩ := servec_erg h p
  have := theorem_14_11 (servec_mds h p) (servec_measurable h p) hst herg (servec_memLp h p 0)
  rwa [servec_cov h p] at this

omit mΩ in
/-- For `n ≥ p` and lag `j + 1 ≤ p`, `n γ̂ⱼ₊₁` splits into the first `p − j − 1` products and
`Σ_{s<n−p}` of the `j`-th coordinate of `hₛ`. -/
theorem servec_sum_split (ε : ℕ → Ω → ℝ) {p n : ℕ} (hn : p ≤ n) (j : Fin p) (ω : Ω) :
    ∑ s ∈ Finset.range (n - (j + 1)), ε (s + (j + 1)) ω * ε s ω =
      ∑ u ∈ Finset.range (p - (j + 1)), ε (u + (j + 1)) ω * ε u ω +
        ∑ s ∈ Finset.range (n - p), servecG ε p s ω j := by
  have hj := j.isLt
  have hsplit : n - (j + 1) = (p - (j + 1)) + (n - p) := by omega
  rw [hsplit, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [servecG, PiLp.toLp_apply]
  rw [show p - (j + 1) + s + (j + 1) = s + p by omega,
    show p - (j + 1) + s = s + (p - (j + 1)) by omega]

/-- `√n γ̂` is measurable. -/
theorem servec_measurable_gammaVec (h : SerialHyp P ℱ ε σ2) (p n : ℕ) :
    Measurable fun ω => √(n : ℝ) • gammaVec ε p n ω := by
  have hg : Measurable fun ω => gammaVec ε p n ω :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j : Fin p =>
      serial_measurable_gamma h ((j : ℕ) + 1) n)
  exact hg.const_smul (√(n : ℝ))

/-- Hayashi, **Proposition 2.9** (p. 142) under the ergodicity condition of Analytical Exercise 9,
for any `p`: `√n γ̂ →d N(0, σ⁴Iₚ)`, `γ̂ = (γ̂₁, …, γ̂ₚ)'`. -/
theorem prop_2_9_gamma [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (p : ℕ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gammaVec ε p n ω) atTop id (fun _ => P)
      (multivariateGaussian 0 ((σ2 ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))) := by
  have hG := servec_measurable h p
  obtain ⟨hst, -⟩ := servec_erg h p
  have hid := stat_identDistrib hG hst
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (servec_clt h p) ?_ fun n =>
    (servec_measurable_gammaVec h p n).aemeasurable
  rw [modes_tendstoInMeasure_euclidean_iff]
  intro j
  have hj := j.isLt
  -- the difference is `n^{−1/2}(B − Σ_{i<p} h_{n−p+i})` for `n ≥ p`
  set B : Ω → ℝ := fun ω => ∑ u ∈ Finset.range (p - (j + 1)), ε (u + (j + 1)) ω * ε u ω
  have hB : TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * B ω) atTop (fun _ => 0) :=
    serial_negligible (u := fun _ => B) (fun _ => Finset.measurable_sum _ fun u _ =>
      (serial_measurable h _).mul (serial_measurable h _)) fun _ => IdentDistrib.refl
        (Finset.measurable_sum _ fun u _ =>
          (serial_measurable h _).mul (serial_measurable h _)).aemeasurable
  have hT : ∀ i ∈ Finset.range p, TendstoInMeasure P
      (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * servecG ε p (n - p + i) ω j) atTop (fun _ => 0) := by
    intro i _
    have hcj : Measurable fun z : EuclideanSpace ℝ (Fin p) => z j :=
      (continuous_apply j).comp (PiLp.continuous_ofLp 2 _) |>.measurable
    exact serial_negligible (u := fun n ω => servecG ε p (n - p + i) ω j)
      (fun n => hcj.comp (hG _)) fun n => by
        change IdentDistrib _ (fun ω => servecG ε p (0 - p + i) ω j) P P
        rw [show 0 - p + i = i by omega]
        exact ((hid (n - p + i)).trans (hid i).symm).comp hcj
  have hS := setup_plim_sum (Finset.range p) hT
  simp only [Finset.sum_const_zero] at hS
  have hfin := cmt_plim_add hB (cmt_plim_mul (Y := fun _ _ => (-1 : ℝ)) hS
    (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds))
  simp only [zero_mul, add_zero] at hfin
  refine hfin.congr' ?_ (ae_of_all _ fun ω => by simp)
  filter_upwards [eventually_ge_atTop p] with n hn
  refine Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gammaVec,
    gammaHat, WithLp.ofLp_sum, Finset.sum_apply]
  rw [servec_sum_split ε hn j ω]
  have hn' : n = (n - p) + p := by omega
  have hsum : ∑ s ∈ Finset.range n, servecG ε p s ω j =
      ∑ s ∈ Finset.range (n - p), servecG ε p s ω j +
        ∑ i ∈ Finset.range p, servecG ε p (n - p + i) ω j := by
    conv_lhs => rw [hn']
    rw [Finset.sum_range_add]
  rw [hsum, ← mul_assoc, clt_sqrt_mul_inv]
  simp only [B, Finset.mul_sum]
  ring_nf
  simp only [Finset.mul_sum, mul_assoc]

omit mΩ in
/-- `ρ̂ = γ̂₀⁻¹ γ̂` as a matrix–vector product. -/
theorem servec_rho_eq (ε : ℕ → Ω → ℝ) (p n : ℕ) (ω : Ω) :
    √(n : ℝ) • rhoVec ε p n ω =
      mulVecE ((gammaHat ε 0 n ω)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))
        (√(n : ℝ) • gammaVec ε p n ω) := by
  ext j
  simp only [rhoVec, gammaVec, rhoHat, mulVecE, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, WithLp.ofLp_smul]
  ring

/-- Hayashi, **Proposition 2.9** (p. 142) under the ergodicity condition of Analytical Exercise 9,
for any `p`: `√n ρ̂ →d N(0, Iₚ)`, `ρ̂ = (ρ̂₁, …, ρ̂ₚ)'`. -/
theorem prop_2_9_rho [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (p : ℕ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • rhoVec ε p n ω) atTop id (fun _ => P)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  have hpos := h.pos
  have hinv : TendstoInMeasure P (fun n ω => (gammaHat ε 0 n ω)⁻¹) atTop (fun _ => σ2⁻¹) :=
    theorem_6_6 (serial_plim_gamma0 h) (continuousAt_inv₀ hpos.ne')
  have hA : PlimMat P (fun n ω => (gammaHat ε 0 n ω)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))
      (σ2⁻¹ • 1) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have e1 : (σ2⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) a a = σ2⁻¹ := by simp
      rw [e1]
      refine hinv.congr_left fun n => Eventually.of_forall fun ω => ?_
      simp
    · have h0 : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) atTop (fun _ => 0) :=
        modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
      have e1 : (σ2⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) a b = 0 := by simp [hab]
      rw [e1]
      refine h0.congr_left fun n => Eventually.of_forall fun ω => ?_
      simp [hab]
  have hS : ((σ2 ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ2)
  have hAm : ∀ n, Measurable fun ω => (gammaHat ε 0 n ω)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) :=
    fun n => (serial_measurable_gamma h 0 n).inv.smul_const _
  have hgm := servec_measurable_gammaVec h p
  have hm : ∀ n, AEMeasurable (fun ω => mulVecE
      ((gammaHat ε 0 n ω)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))
      (√(n : ℝ) • gammaVec ε p n ω)) P := fun n =>
    (setup_measurable_mulVecE.comp ((hAm n).prodMk (hgm n))).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS (prop_2_9_gamma h p) hA hm
  have hV : σ2⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) * ((σ2 ^ 2) • 1) *
      (σ2⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).transpose = 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul, Matrix.one_mul,
      smul_mul_smul, Matrix.one_mul]
    rw [show σ2⁻¹ * σ2 ^ 2 * σ2⁻¹ = 1 by field_simp, one_smul]
  simp only [hV, multivariateGaussian_zero_one] at h1
  exact h1.congr (fun n => Eventually.of_forall fun ω => (servec_rho_eq ε p n ω).symm) .rfl

/-- Hayashi, (2.10.4), p. 143: the Box–Pierce statistic `Q = n Σⱼ ρ̂ⱼ² →d χ²(p)` (`p ≥ 1`). -/
theorem eq_2_10_4_p [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    [IsProbabilityMeasure (chiSq p)] (h : SerialHyp P ℱ ε σ2) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * ∑ j : Fin p, rhoHat ε (j + 1) n ω ^ 2)
      atTop id (fun _ => P) (chiSq p) := by
  have h1 := (prop_2_9_rho h p).continuous_comp
    (g := fun z : EuclideanSpace ℝ (Fin p) => ‖z‖ ^ 2) (continuous_norm.pow 2)
  have hlaw := gq_normSq (ι := Fin p) (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin p))))
  rw [Fintype.card_fin] at hlaw
  refine (slutsky_tendstoInDistribution_id_of_hasLaw h1 hlaw).congr
    (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq, PiLp.smul_apply, smul_eq_mul,
    rhoVec, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.mul_sum]

/-- Hayashi, (2.10.5), p. 143: the Ljung–Box statistic `Q = n(n + 2) Σⱼ ρ̂ⱼ²/(n − j) →d χ²(p)`
(`p ≥ 1`), via Review Question 2.10.2 and Lemma 2.4(a). -/
theorem eq_2_10_5_p [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    [IsProbabilityMeasure (chiSq p)] (h : SerialHyp P ℱ ε σ2) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * ((n : ℝ) + 2) *
      ∑ j : Fin p, rhoHat ε (j + 1) n ω ^ 2 / ((n : ℝ) - ((j : ℝ) + 1))) atTop id (fun _ => P)
      (chiSq p) := by
  have hd := review_2_10_2 (P := P) (Q := stdGaussian (EuclideanSpace ℝ (Fin p)))
    (prop_2_9_rho h p)
  have h2 := (eq_2_10_4_p (p := p) h).add_of_tendstoInMeasure_const hd fun n =>
    (Finset.measurable_sum _ fun j _ => ((measurable_const.mul
      ((serial_measurable_gamma h _ n).div (serial_measurable_gamma h 0 n))).pow_const 2).const_mul
      _).aemeasurable
  refine h2.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_of_all _ fun ω => by simp)
  simp only [Pi.add_apply, PiLp.smul_apply, smul_eq_mul, rhoVec, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hnj : (n : ℝ) - ((j : ℝ) + 1) = 0
  · rw [hnj, div_zero, div_zero]
    have : (n : ℝ) = (j : ℝ) + 1 := by linarith
    rw [this]
    ring
  · field_simp
    ring

end Hayashi.LargeSampleTheory
