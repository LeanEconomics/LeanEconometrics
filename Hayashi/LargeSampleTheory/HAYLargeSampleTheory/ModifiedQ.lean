/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.SerialVector
import HAYLargeSampleTheory.Homoskedasticity

/-!
# Testing for serial correlation with predetermined regressors: Proposition 2.10

Hayashi, *Econometrics* (2000), §2.10, pp. 144–147, and Appendix 2.B, pp. 165–168.

Setting: Assumptions 2.1, 2.2 and 2.4 (`OLSAssumptions`; the orthogonality of Assumption 2.3 is
implied) and the two conditions (2.10.15)–(2.10.16), formalised with a filtration `ℱ` to which the
regressors are adapted (`xₜ` is `ℱ t`-measurable) and the errors are adapted one date later
(`εₜ` is `ℱ (t+1)`-measurable), so that `ℱ t` contains `(εₜ₋₁, εₜ₋₂, …, xₜ, xₜ₋₁, …)`:
`E(εₜ | ℱ t) = 0` and `E(εₜ² | ℱ t) = σ² > 0` (`ModQHyp`).

Proved:
* the consequences used in the text: `{εₜ}` satisfies the hypotheses of Proposition 2.9, `gₜ` is an
  m.d.s. with `S = σ²Σ_xx` (Assumption 2.5 holds) — `modq_serialHyp`, `modq_assumption25`;
* Appendix 2.B: the stacked vector `(εₜεₜ₋₁, …, εₜεₜ₋ₚ, xₜ'εₜ)'` is an ergodic stationary m.d.s.
  whose variance (2.B.2) is `[[σ⁴Iₚ, σ²μ'], [σ²μ, σ²Σ_xx]]` (`modq_mds`, `modq_cov`), where the
  `j`-th column of `μ` is `μⱼ = E(xₜεₜ₋ⱼ)` (`modqMu`), no fourth moment being assumed;
* the residual algebra (2.10.10)–(2.10.12) (`modq_resid_prod`);
* **Proposition 2.10**: `√n γ̂ →d N(0, σ⁴(Iₚ − Φ))` and `√n ρ̂ →d N(0, Iₚ − Φ)`,
  (2.10.17)–(2.10.18), with `Φ = μ'Σ_xx⁻¹μ/σ²` (`prop_2_10_gamma`, `prop_2_10_rho`);
* (2.10.19): `Φ̂ →p Φ` (`eq_2_10_19`), and (2.10.20): the modified Box–Pierce
  `Q = n ρ̂'(Iₚ − Φ̂)⁻¹ρ̂ →d χ²(p)` when `Iₚ − Φ` is nonsingular (`eq_2_10_20`);
* **Proposition 2.9** with the sample mean `z̄ₙ` in (2.10.1) — the case `xₜ = 1`, where `Φ = 0`
  (`prop_2_9_rho_mean`, `eq_2_10_4_mean`).

Departure (corrections): (2.10.20) needs `Iₚ − Φ` nonsingular, which the book does not state; it
fails, for instance, when a lagged error `εₜ₋ⱼ` (`j ≤ p`) is one of the regressors
(`modq_phi_singular`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.SamplingDistributions
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {k : Type*} [Fintype k]
  [DecidableEq k] {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}
  {ℱ : Filtration ℕ mΩ} {σ2 : ℝ}

variable (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (y : ℕ → Ω → ℝ)
  (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k) (σ2 : ℝ) in
/-- Hayashi, (2.10.15)–(2.10.16), p. 146: with `ℱ t ⊇ σ(εₜ₋₁, εₜ₋₂, …, xₜ, xₜ₋₁, …)` (the
regressors adapted to `ℱ`, the errors to `ℱ (· + 1)`), the stronger form of predeterminedness
`E(εₜ | ℱ t) = 0` and the stronger form of conditional homoskedasticity `E(εₜ² | ℱ t) = σ² > 0`. -/
structure ModQHyp : Prop where
  /-- `xₜ` is known at date `t`. -/
  x_adapted : ∀ t, StronglyMeasurable[ℱ t] (x t)
  /-- `εₜ` is known at date `t + 1`. -/
  err_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (olsErr y x β t)
  /-- (2.10.15). -/
  mds : ∀ t, P[olsErr y x β t | ℱ t] =ᵐ[P] 0
  /-- (2.10.16). -/
  homosk : ∀ t, P[fun ω => olsErr y x β t ω ^ 2 | ℱ t] =ᵐ[P] fun _ => σ2
  /-- `σ² > 0`. -/
  pos : 0 < σ2

/-- The moment computation behind (2.B.2): if `U, V` are `m`-measurable and square integrable
and `Z ≥ 0` is integrable with `E(Z | m) = c`, then `UVZ` is integrable and
`E(UVZ) = c·E(UV)` (no moment beyond the second is assumed). -/
theorem modq_mul_condExp [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {U V Z : Ω → ℝ} {c : ℝ} (hU : StronglyMeasurable[m] U) (hV : StronglyMeasurable[m] V)
    (hU2 : MemLp U 2 P) (hV2 : MemLp V 2 P) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z P)
    (hZ : P[Z | m] =ᵐ[P] fun _ => c) :
    Integrable (fun ω => U ω * V ω * Z ω) P ∧
      ∫ ω, U ω * V ω * Z ω ∂P = c * ∫ ω, U ω * V ω ∂P := by
  have hUU := serial_integral_mul_condExp (mΩ := mΩ) (P := P) hm (Y := fun ω => U ω ^ 2)
    (fun ω => sq_nonneg _)
    ((continuous_pow 2).comp_stronglyMeasurable hU) hU2.integrable_sq hZ0 hZi hZ
  have hVV := serial_integral_mul_condExp (mΩ := mΩ) (P := P) hm (Y := fun ω => V ω ^ 2)
    (fun ω => sq_nonneg _)
    ((continuous_pow 2).comp_stronglyMeasurable hV) hV2.integrable_sq hZ0 hZi hZ
  have hdom : Integrable (fun ω => U ω * V ω * Z ω) P := by
    refine (hUU.1.add hVV.1).mono' (((hU.mono hm).mul (hV.mono hm)).aestronglyMeasurable.mul
      hZi.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    change _ ≤ U ω ^ 2 * Z ω + V ω ^ 2 * Z ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hZ0 ω)]
    have h1 : |U ω * V ω| ≤ U ω ^ 2 + V ω ^ 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (U ω), abs_nonneg (V ω), sq_abs (U ω), sq_abs (V ω),
        sq_nonneg (|U ω| - |V ω|)]
    nlinarith [hZ0 ω]
  refine ⟨hdom, ?_⟩
  have h1 := condExp_mul_of_stronglyMeasurable_left (hU.mul hV) hdom hZi
  have he : (fun ω => U ω * V ω * Z ω) = U * V * Z := rfl
  rw [he, ← integral_condExp hm, integral_congr_ae h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hZ] with ω hω
  simp only [Pi.mul_apply, hω]
  ring

omit [DecidableEq k] in
/-- Under (2.10.16) the errors are square integrable. -/
theorem modq_err_memLp [IsProbabilityMeasure P] (hq : ModQHyp P ℱ y x β σ2) (t : ℕ) :
    MemLp (olsErr y x β t) 2 P := by
  have hm : Measurable (olsErr y x β t) := (hq.err_adapted t).measurable.mono (ℱ.le _) le_rfl
  have hi : Integrable (fun ω => olsErr y x β t ω ^ 2) P := by
    by_contra hni
    have h0 := hq.homosk t
    rw [condExp_of_not_integrable hni] at h0
    have : (fun _ : Ω => (0 : ℝ)) =ᵐ[P] fun _ => σ2 := h0
    obtain ⟨ω, hω⟩ := this.exists
    exact hq.pos.ne hω
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi

/-- Hayashi, p. 146: under (2.10.15)–(2.10.16) and Assumption 2.2 the error satisfies the
hypotheses of Proposition 2.9 (`SerialHyp`). -/
theorem modq_serialHyp [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) : SerialHyp P ℱ (olsErr y x β) σ2 := by
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.1 - inner ℝ w.2 β :=
    (measurable_fst.sub ((continuous_id.inner continuous_const).measurable.comp measurable_snd))
  obtain ⟨hst, herg⟩ := setup_erg_comp h hf
  exact ⟨⟨hq.err_adapted, fun t => (modq_err_memLp hq t).integrable one_le_two, hq.mds⟩,
    hst, herg, hq.homosk, hq.pos⟩

/-- Under Assumptions 2.2 and 2.4 every `xₜ` is square integrable. -/
theorem modq_x_memLp [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (t : ℕ) :
    MemLp (x t) 2 P := by
  obtain ⟨hst, -⟩ := setup_erg_comp h (f := Prod.snd) measurable_snd
  exact (stat_identDistrib h.meas_x hst t).memLp_iff.2 h.x_sq

/-- The joint process `wₜ = (yₜ, xₜ)`. -/
def modqW (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) : ℕ → Ω → ℝ × EuclideanSpace ℝ k :=
  fun t ω => (y t ω, x t ω)

/-- Expectations of functions of the shifted path do not depend on the shift (Assumption 2.2). -/
theorem modq_integral_shift [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    {φ : (ℕ → ℝ × EuclideanSpace ℝ k) → ℝ} (hφ : Measurable φ) (s : ℕ) :
    ∫ ω, φ (tshift s (procPath (modqW y x) ω)) ∂P = ∫ ω, φ (procPath (modqW y x) ω) ∂P := by
  have hw : ∀ t, Measurable (modqW y x t) := fun t => (h.meas_y t).prodMk (h.meas_x t)
  have hst := stat_comp_future hw h.stationary hφ
  have hm : ∀ t, Measurable fun ω => φ (tshift t (procPath (modqW y x) ω)) := fun t =>
    hφ.comp ((measurable_tshift t).comp (measurable_procPath hw))
  have h1 := (stat_identDistrib hm hst s).integral_eq
  rw [h1]
  have h0 : ∀ z : ℕ → ℝ × EuclideanSpace ℝ k, tshift 0 z = z := fun z =>
    funext fun r => by simp [tshift_apply]
  simp only [h0]

/-- Hayashi, (2.10.18), p. 147: `μ = [μ₁, …, μₚ]`, `μⱼ = E(xₜεₜ₋ⱼ)` (the `K × p` matrix `H` of
Analytical Exercise 11), evaluated at `t = j`. -/
noncomputable def modqMu (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (p : ℕ) : Matrix k (Fin p) ℝ :=
  Matrix.of fun a j => ∫ ω, x (j + 1) ω a * olsErr y x β 0 ω ∂P

/-- Hayashi, (2.10.18), p. 147: `Φ = μ'Σ_xx⁻¹μ/σ²`. -/
noncomputable def modqPhi (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (σ2 : ℝ) (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  σ2⁻¹ • ((modqMu P y x β p).transpose * (sigmaXX P x)⁻¹ * modqMu P y x β p)

/-- `E(xₛ₊ⱼεₛ) = μⱼ` for every `s` (stationarity). -/
theorem modq_mu_shift [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) {p : ℕ}
    (j : Fin p) (a : k) (s : ℕ) :
    ∫ ω, x (s + (j + 1)) ω a * olsErr y x β s ω ∂P = modqMu P y x β p a j := by
  have hφ : Measurable fun z : ℕ → ℝ × EuclideanSpace ℝ k =>
      (z (j + 1)).2 a * ((z 0).1 - inner ℝ (z 0).2 β) :=
    ((covstat_measurable_coord a).comp (measurable_snd.comp (measurable_pi_apply _))).mul
      ((measurable_fst.comp (measurable_pi_apply 0)).sub
        ((continuous_id.inner continuous_const).measurable.comp
          (measurable_snd.comp (measurable_pi_apply 0))))
  have h1 := modq_integral_shift h hφ s
  simp only [tshift_apply, procPath_apply, modqW, add_zero] at h1
  rw [modqMu, Matrix.of_apply]
  exact h1

/-- `E(xₛₐxₛᵦ) = (Σ_xx)ₐᵦ` for every `s`. -/
theorem modq_sigma_shift [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (a b : k)
    (s : ℕ) : ∫ ω, x s ω a * x s ω b ∂P = sigmaXX P x a b := by
  have hφ : Measurable fun z : ℕ → ℝ × EuclideanSpace ℝ k => (z 0).2 a * (z 0).2 b :=
    ((covstat_measurable_coord a).comp (measurable_snd.comp (measurable_pi_apply 0))).mul
      ((covstat_measurable_coord b).comp (measurable_snd.comp (measurable_pi_apply 0)))
  have h1 := modq_integral_shift h hφ s
  simp only [tshift_apply, procPath_apply, modqW, add_zero] at h1
  exact h1

/-- Hayashi, p. 146: under (2.10.15)–(2.10.16), `gₜ = xₜεₜ` is an m.d.s. with
`S = E(εₜ²xₜxₜ') = σ²Σ_xx` nonsingular: Assumption 2.5 holds. -/
theorem modq_assumption25 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) :
    Assumption25 P y x β ∧ smat P y x β = σ2 • sigmaXX P x := by
  have hS := modq_serialHyp h hq
  have hx2 := modq_x_memLp h
  have hcoord : ∀ t a, MemLp (fun ω => x t ω a) 2 P := fun t a => (hx2 t).eval_piLp a
  have hxa : ∀ t a, StronglyMeasurable[ℱ t] (fun ω => x t ω a) := fun t a =>
    ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
      (hq.x_adapted t)
  have hmom : ∀ a b, Integrable (fun ω => x 0 ω a * x 0 ω b * olsErr y x β 0 ω ^ 2) P ∧
      ∫ ω, x 0 ω a * x 0 ω b * olsErr y x β 0 ω ^ 2 ∂P = σ2 * sigmaXX P x a b := by
    intro a b
    have h1 := modq_mul_condExp (P := P) (ℱ.le 0) (hxa 0 a) (hxa 0 b) (hcoord 0 a) (hcoord 0 b)
      (fun ω => sq_nonneg _) (modq_err_memLp hq 0).integrable_sq (hq.homosk 0)
    rw [modq_sigma_shift h a b 0] at h1
    exact h1
  have hsm : smat P y x β = σ2 • sigmaXX P x := by
    ext a b
    simp only [smat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, olsG, PiLp.smul_apply]
    rw [← (hmom a b).2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  refine ⟨⟨⟨ℱ, fun a => ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩⟩, ?_, ?_⟩, hsm⟩
  · change StronglyMeasurable[ℱ (t + 1)] fun ω => olsErr y x β t ω * x t ω a
    exact (hq.err_adapted t).mul ((hxa t a).mono (ℱ.mono (Nat.le_succ t)))
  · exact (modq_err_memLp hq t).integrable_mul (hcoord t a)
  · change P[fun ω => olsErr y x β t ω * x t ω a | ℱ t] =ᵐ[P] 0
    have h1 := condExp_mul_of_stronglyMeasurable_left (hxa t a)
      ((hcoord t a).integrable_mul (modq_err_memLp hq t))
      ((modq_err_memLp hq t).integrable one_le_two)
    have he : (fun ω => olsErr y x β t ω * x t ω a) =
        (fun ω => x t ω a) * olsErr y x β t := by
      funext ω
      simp [mul_comm]
    rw [he]
    filter_upwards [h1, hq.mds t] with ω h1ω h2ω
    rw [h1ω, Pi.mul_apply, h2ω]
    simp
  · refine MemLp.of_eval_piLp fun a => ?_
    refine (memLp_two_iff_integrable_sq ((((continuous_apply a).comp
      (PiLp.continuous_ofLp 2 _)).measurable.comp
        (setup_measurable_g h.meas_y h.meas_x β 0)).aestronglyMeasurable)).2 ?_
    refine (hmom a a).1.congr (ae_of_all _ fun ω => ?_)
    simp only [Function.comp_apply, olsG, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [hsm, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hq.pos.ne') h.rank

/-! ### The stacked martingale difference sequence of Appendix 2.B -/

/-- Hayashi, (2.B.1), p. 166: the stacked vector `(εₜεₜ₋₁, …, εₜεₜ₋ₚ, xₜ'εₜ)'` at date
`t = s + p` (coordinates `Sum.inl j`, lag `j + 1`, and `Sum.inr a`). -/
noncomputable def modqG (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (p s : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p ⊕ k) :=
  WithLp.toLp 2 (Sum.elim
    (fun j => olsErr y x β (s + p) ω * olsErr y x β (s + (p - (j + 1))) ω)
    (fun a => olsErr y x β (s + p) ω * x (s + p) ω a))

/-- Hayashi, (2.B.2), p. 167: `E(gₜgₜ') = [[σ⁴Iₚ, σ²μ'], [σ²μ, σ²Σ_xx]]`. -/
noncomputable def modqV (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (σ2 : ℝ) (p : ℕ) : Matrix (Fin p ⊕ k) (Fin p ⊕ k) ℝ :=
  Matrix.fromBlocks ((σ2 ^ 2) • 1) (σ2 • (modqMu P y x β p).transpose)
    (σ2 • modqMu P y x β p) (σ2 • sigmaXX P x)

/-- Hayashi, p. 167: the stacked vector is a martingale difference sequence ("this easily
follows from the Law of Total Expectations … and (2.10.15)"). -/
theorem modq_mds [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    IsMDSVec P (servecFiltration ℱ p) (modqG y x β p) := by
  have hS := modq_serialHyp h hq
  intro i
  rcases i with j | a
  · exact servec_mds hS p j
  · have hxa : StronglyMeasurable[ℱ (p + 0)] (fun ω => x p ω a) :=
      ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
        (hq.x_adapted p)
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
    · change StronglyMeasurable[ℱ (s + 1 + p)]
        fun ω => olsErr y x β (s + p) ω * x (s + p) ω a
      exact ((hq.err_adapted (s + p)).mono (ℱ.mono (by omega))).mul
        ((((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
          (hq.x_adapted (s + p))).mono (ℱ.mono (by omega)))
    · exact (modq_err_memLp hq _).integrable_mul ((modq_x_memLp h _).eval_piLp a)
    · change P[fun ω => olsErr y x β (s + p) ω * x (s + p) ω a | ℱ (s + p)] =ᵐ[P] 0
      have hm : StronglyMeasurable[ℱ (s + p)] (fun ω => x (s + p) ω a) :=
        ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
          (hq.x_adapted (s + p))
      have h1 := condExp_mul_of_stronglyMeasurable_left hm
        (((modq_x_memLp h _).eval_piLp a).integrable_mul (modq_err_memLp hq (s + p)))
        ((modq_err_memLp hq (s + p)).integrable one_le_two)
      have he : (fun ω => olsErr y x β (s + p) ω * x (s + p) ω a) =
          (fun ω => x (s + p) ω a) * olsErr y x β (s + p) := by
        funext ω
        simp [mul_comm]
      rw [he]
      filter_upwards [h1, hq.mds (s + p)] with ω h1ω h2ω
      rw [h1ω, Pi.mul_apply, h2ω]
      simp

/-- The stacked vector is measurable. -/
theorem modq_measurable (h : OLSAssumptions P y x β) (p s : ℕ) :
    Measurable (modqG y x β p s) := by
  have hε := setup_measurable_err h.meas_y h.meas_x β
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  rcases i with j | a
  · exact (hε _).mul (hε _)
  · exact (hε _).mul ((covstat_measurable_coord a).comp (h.meas_x _))

/-- Hayashi, p. 167: "clearly, `gₜ` is ergodic stationary" (a function of the path of
`(yₜ, xₜ)`). -/
theorem modq_erg [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (p : ℕ) :
    IsStrictlyStationary P (modqG y x β p) ∧ IsErgodicProc P (modqG y x β p) := by
  have he : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.1 - inner ℝ w.2 β :=
    measurable_fst.sub ((continuous_id.inner continuous_const).measurable.comp measurable_snd)
  have hφ : Measurable fun z : ℕ → ℝ × EuclideanSpace ℝ k =>
      (WithLp.toLp 2 (Sum.elim
        (fun j : Fin p => ((z p).1 - inner ℝ (z p).2 β) *
          ((z (p - (j + 1))).1 - inner ℝ (z (p - (j + 1))).2 β))
        (fun a => ((z p).1 - inner ℝ (z p).2 β) * (z p).2 a)) :
        EuclideanSpace ℝ (Fin p ⊕ k)) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
    rcases i with j | a
    · exact (he.comp (measurable_pi_apply _)).mul (he.comp (measurable_pi_apply _))
    · exact (he.comp (measurable_pi_apply _)).mul
        ((covstat_measurable_coord a).comp (measurable_snd.comp (measurable_pi_apply _)))
  have hw : ∀ t, Measurable (modqW y x t) := fun t => (h.meas_y t).prodMk (h.meas_x t)
  exact ⟨stat_comp_future hw h.stationary hφ, erg_comp_future h.ergodic hφ⟩

/-- The stacked vector has finite second moments (by (2.10.16), without fourth moments). -/
theorem modq_memLp [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p s : ℕ) : MemLp (modqG y x β p s) 2 P := by
  have hS := modq_serialHyp h hq
  refine MemLp.of_eval_piLp fun i => ?_
  rcases i with j | a
  · have hj := j.isLt
    exact serial_memLp_mul hS (by omega)
  · have hxa : StronglyMeasurable[ℱ (s + p)] (fun ω => x (s + p) ω a) :=
      ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
        (hq.x_adapted (s + p))
    have h1 := modq_mul_condExp (P := P) (ℱ.le (s + p)) hxa hxa
      ((modq_x_memLp h _).eval_piLp a) ((modq_x_memLp h _).eval_piLp a)
      (fun ω => sq_nonneg _) (modq_err_memLp hq (s + p)).integrable_sq (hq.homosk (s + p))
    refine (memLp_two_iff_integrable_sq ((((continuous_apply (Sum.inr a)).comp
      (PiLp.continuous_ofLp 2 _)).measurable.comp
        (modq_measurable h p s)).aestronglyMeasurable)).2 ?_
    refine h1.1.congr (ae_of_all _ fun ω => ?_)
    simp only [Function.comp_apply, modqG, Sum.elim_inr]
    ring

/-- Hayashi, (2.B.2), p. 167: `E(gₜgₜ') = [[σ⁴Iₚ, σ²μ'], [σ²μ, σ²Σ_xx]]`. -/
theorem modq_cov [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    covMat P (modqG y x β p 0) = modqV P y x β σ2 p := by
  have hS := modq_serialHyp h hq
  have hsc := servec_cov hS p
  rw [mdsclt_covMat_eq (servec_mds hS p) 0] at hsc
  rw [mdsclt_covMat_eq (modq_mds h hq p) 0]
  have hxa : ∀ a, StronglyMeasurable[ℱ p] (fun ω => x p ω a) := fun a =>
    ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
      (hq.x_adapted p)
  have hxL : ∀ a, MemLp (fun ω => x p ω a) 2 P := fun a => (modq_x_memLp h p).eval_piLp a
  have hεj : ∀ j : Fin p, StronglyMeasurable[ℱ p] (olsErr y x β (p - (j + 1))) := fun j =>
    (hq.err_adapted _).mono (ℱ.mono (by have := j.isLt; omega))
  have hmix : ∀ (j : Fin p) (a : k),
      ∫ ω, olsErr y x β p ω * olsErr y x β (p - (j + 1)) ω *
        (olsErr y x β p ω * x p ω a) ∂P = σ2 * modqMu P y x β p a j := by
    intro j a
    have h1 := modq_mul_condExp (P := P) (ℱ.le p) (hεj j) (hxa a) (modq_err_memLp hq _) (hxL a)
      (fun ω => sq_nonneg _) (modq_err_memLp hq p).integrable_sq (hq.homosk p)
    have hmu := modq_mu_shift h j a (p - (j + 1))
    rw [show p - (j + 1) + (j + 1) = p by have := j.isLt; omega] at hmu
    rw [← hmu, show (∫ ω, x p ω a * olsErr y x β (p - (j + 1)) ω ∂P) =
      ∫ ω, olsErr y x β (p - (j + 1)) ω * x p ω a ∂P from
        integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _), ← h1.2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  ext i i'
  rcases i with j | a <;> rcases i' with l | b
  · have := congrFun (congrFun hsc j) l
    simpa [modqG, servecG, modqV] using this
  · simp only [Matrix.of_apply, modqG, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, zero_add,
      modqV, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    exact hmix j b
  · simp only [Matrix.of_apply, modqG, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, zero_add,
      modqV, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul]
    rw [← hmix l a]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  · simp only [Matrix.of_apply, modqG, PiLp.toLp_apply, Sum.elim_inr, zero_add,
      modqV, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
    have h1 := modq_mul_condExp (P := P) (ℱ.le p) (hxa a) (hxa b) (hxL a) (hxL b)
      (fun ω => sq_nonneg _) (modq_err_memLp hq p).integrable_sq (hq.homosk p)
    rw [← modq_sigma_shift h a b p, ← h1.2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)

/-- Hayashi, p. 167: by the ergodic stationary martingale differences CLT,
`n^{−1/2} Σ_{s<n} gₛ →d N(0, E(gₜgₜ'))`. -/
theorem modq_clt [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ s ∈ Finset.range n, modqG y x β p s ω) atTop id
      (fun _ => P) (multivariateGaussian 0 (modqV P y x β σ2 p)) := by
  obtain ⟨hst, herg⟩ := modq_erg h p
  have := theorem_14_11 (modq_mds h hq p) (modq_measurable h p) hst herg (modq_memLp h hq p 0)
  rwa [modq_cov h hq p] at this

/-- Dropping the last `p` terms of a normalised sum of a stationary sequence does not change its
limit in distribution. -/
theorem modq_clt_trunc [IsProbabilityMeasure P] {ι : Type*} [Finite ι]
    {G : ℕ → Ω → EuclideanSpace ℝ ι} (hG : ∀ s, Measurable (G s))
    (hst : IsStrictlyStationary P G) (p : ℕ) {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν]
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ s ∈ Finset.range n, G s ω)
      atTop id (fun _ => P) ν) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ s ∈ Finset.range (n - p), G s ω) atTop id
      (fun _ => P) ν := by
  let := Fintype.ofFinite ι
  have hid := stat_identDistrib hG hst
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hclt ?_ fun n => by
    have hs : Measurable fun ω => ∑ s ∈ Finset.range (n - p), G s ω :=
      Finset.measurable_sum _ fun s _ => hG s
    exact (hs.const_smul (√(n : ℝ))⁻¹).aemeasurable
  rw [modes_tendstoInMeasure_euclidean_iff]
  intro j
  have hcj : Measurable fun z : EuclideanSpace ℝ ι => z j :=
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 _) |>.measurable
  have hT : ∀ i ∈ Finset.range p, TendstoInMeasure P
      (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * G (n - p + i) ω j) atTop (fun _ => 0) := by
    intro i _
    exact serial_negligible (u := fun n ω => G (n - p + i) ω j)
      (fun n => hcj.comp (hG _)) fun n => by
        change IdentDistrib _ (fun ω => G (0 - p + i) ω j) P P
        rw [show 0 - p + i = i by omega]
        exact ((hid (n - p + i)).trans (hid i).symm).comp hcj
  have hS := setup_plim_sum (Finset.range p) hT
  simp only [Finset.sum_const_zero] at hS
  have hfin := cmt_plim_mul (Y := fun _ _ => (-1 : ℝ)) hS
    (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)
  simp only [zero_mul] at hfin
  refine hfin.congr' ?_ (ae_of_all _ fun ω => by simp)
  filter_upwards [eventually_ge_atTop p] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hn' : n = (n - p) + p := by omega
  have hsum : ∑ s ∈ Finset.range n, G s ω =
      ∑ s ∈ Finset.range (n - p), G s ω + ∑ i ∈ Finset.range p, G (n - p + i) ω := by
    conv_lhs => rw [hn']
    rw [Finset.sum_range_add]
  have key : (√(n : ℝ))⁻¹ • ∑ s ∈ Finset.range (n - p), G s ω -
      (√(n : ℝ))⁻¹ • ∑ s ∈ Finset.range n, G s ω =
        -((√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range p, G (n - p + i) ω) := by
    rw [hsum, smul_add]
    abel
  simp only [Pi.sub_apply, key, PiLp.neg_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  ring

/-- Lagged ergodic averages: `(1/n) Σ_{s<n−L} φ(wₛ, wₛ₊₁, …) →p E φ(w₀, w₁, …)`. -/
theorem modq_plim_lag [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    {φ : (ℕ → ℝ × EuclideanSpace ℝ k) → ℝ} (hφ : Measurable φ)
    (hint : Integrable (fun ω => φ (procPath (modqW y x) ω)) P) (L : ℕ) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ s ∈ Finset.range (n - L), φ (tshift s (procPath (modqW y x) ω))) atTop
      (fun _ => ∫ ω, φ (procPath (modqW y x) ω) ∂P) := by
  have hw : ∀ t, Measurable (modqW y x t) := fun t => (h.meas_y t).prodMk (h.meas_x t)
  have hae := ergthm_path hw h.stationary h.ergodic hφ hint
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
  · exact (measurable_const.mul (Finset.measurable_sum _ fun s _ =>
      hφ.comp ((measurable_tshift s).comp (measurable_procPath hw)))).aestronglyMeasurable
  · filter_upwards [hae] with ω hω
    exact ergthm_tendsto_trunc hω L

/-! ### Residual-based autocovariances: (2.10.8)–(2.10.12) -/

/-- The OLS residual `eₜ = yₜ − xₜ'b` of the regression on the first `n` observations. -/
noncomputable def modqRes (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n t : ℕ) (ω : Ω) :
    ℝ :=
  y t ω - inner ℝ (x t ω) (olsB y x n ω)

/-- Hayashi, (2.10.9), p. 144: `γ̂ = (γ̂₁, …, γ̂ₚ)'` from the OLS residuals. -/
noncomputable def gammaResVec (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (p n : ℕ)
    (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => gammaHat (modqRes y x n) (j + 1) n ω

/-- Hayashi, (2.10.8), p. 144: `ρ̂ = (ρ̂₁, …, ρ̂ₚ)'` from the OLS residuals. -/
noncomputable def rhoResVec (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (p n : ℕ)
    (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => rhoHat (modqRes y x n) (j + 1) n ω

/-- Hayashi, (2.10.10), p. 145: `(1/n) Σ_{t=L}^{n−1} (xₜ₋ₗεₜ + xₜεₜ₋ₗ)`. -/
noncomputable def modqC (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (L n : ℕ) (ω : Ω) : EuclideanSpace ℝ k :=
  (n : ℝ)⁻¹ • ∑ s ∈ Finset.range (n - L),
    (olsErr y x β (s + L) ω • x s ω + olsErr y x β s ω • x (s + L) ω)

/-- Hayashi, (2.10.10), p. 145: `(1/n) Σ_{t=L}^{n−1} xₜxₜ₋ₗ'`. -/
noncomputable def modqD (x : ℕ → Ω → EuclideanSpace ℝ k) (L n : ℕ) (ω : Ω) : Matrix k k ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - L), x (s + L) ω a * x s ω b

omit [Fintype k] [DecidableEq k] mΩ in
/-- The coordinates of `modqC`. -/
theorem modq_C_apply [Fintype k] (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (L n : ℕ) (ω : Ω) (a : k) :
    modqC y x β L n ω a = (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - L),
      (olsErr y x β (s + L) ω * x s ω a + olsErr y x β s ω * x (s + L) ω a) := by
  simp [modqC, Finset.sum_apply]

omit [DecidableEq k] in
/-- `⟪u, v⟫ = Σₐ uₐvₐ`. -/
theorem modq_inner (u v : EuclideanSpace ℝ k) : inner ℝ u v = ∑ a, u a * v a := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

omit mΩ in
/-- `eₜ = εₜ − xₜ'(b − β)` (2.3.9). -/
theorem modq_res_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k)
    (n t : ℕ) (ω : Ω) :
    modqRes y x n t ω = olsErr y x β t ω - ∑ a, x t ω a * (olsB y x n ω - β) a := by
  rw [← modq_inner, inner_sub_right, modqRes, olsErr]
  ring

omit mΩ in
/-- Hayashi, (2.10.10), p. 145: with `d = b − β`,
`γ̂ₗ = γ̃ₗ − cₗ'd + d'Dₗd`, `cₗ = (1/n) Σ (xₜ₋ₗεₜ + xₜεₜ₋ₗ)`, `Dₗ = (1/n) Σ xₜxₜ₋ₗ'`. -/
theorem modq_resid_prod (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (L n : ℕ) (ω : Ω) :
    gammaHat (modqRes y x n) L n ω = gammaHat (olsErr y x β) L n ω -
      ∑ a, modqC y x β L n ω a * (olsB y x n ω - β) a +
        ∑ a, ∑ b, (olsB y x n ω - β) a * (olsB y x n ω - β) b * modqD x L n ω a b := by
  set d := olsB y x n ω - β
  set ε := olsErr y x β
  simp only [gammaHat, modq_res_eq y x β n, modq_C_apply, modqD, Matrix.of_apply]
  -- move the sums over coordinates inside the sum over dates
  have h1 : ∑ a, ((n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - L),
      (ε (s + L) ω * x s ω a + ε s ω * x (s + L) ω a)) * d a =
      (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - L), (ε (s + L) ω * ∑ a, x s ω a * d a +
        ε s ω * ∑ a, x (s + L) ω a * d a) := by
    calc _ = ∑ a, ∑ s ∈ Finset.range (n - L), (n : ℝ)⁻¹ *
          ((ε (s + L) ω * x s ω a + ε s ω * x (s + L) ω a) * d a) :=
          Finset.sum_congr rfl fun a _ => by rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ s ∈ Finset.range (n - L), ∑ a, (n : ℝ)⁻¹ *
          ((ε (s + L) ω * x s ω a + ε s ω * x (s + L) ω a) * d a) := Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum, Finset.mul_sum (s := Finset.univ) (a := ε (s + L) ω),
            Finset.mul_sum (s := Finset.univ) (a := ε s ω), ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
  have h2 : ∑ a, ∑ b, d a * d b * ((n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - L),
      x (s + L) ω a * x s ω b) =
      (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - L),
        (∑ a, x (s + L) ω a * d a) * ∑ b, x s ω b * d b := by
    calc _ = ∑ a, ∑ b, ∑ s ∈ Finset.range (n - L),
          (n : ℝ)⁻¹ * (x (s + L) ω a * d a * (x s ω b * d b)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ a, ∑ s ∈ Finset.range (n - L), ∑ b,
          (n : ℝ)⁻¹ * (x (s + L) ω a * d a * (x s ω b * d b)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ s ∈ Finset.range (n - L), ∑ a, ∑ b,
          (n : ℝ)⁻¹ * (x (s + L) ω a * d a * (x s ω b * d b)) := Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
  rw [h1, h2, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-! ### Probability limits of the sample moments in (2.10.12) -/

omit [DecidableEq k] in
/-- (2.10.15) gives `E(Uεₜ) = 0` for every square integrable `ℱ t`-measurable `U`. -/
theorem modq_orth [IsProbabilityMeasure P] (hq : ModQHyp P ℱ y x β σ2) (t : ℕ) {U : Ω → ℝ}
    (hU : StronglyMeasurable[ℱ t] U) (hU2 : MemLp U 2 P) :
    ∫ ω, U ω * olsErr y x β t ω ∂P = 0 := by
  have h1 := condExp_mul_of_stronglyMeasurable_left hU (hU2.integrable_mul (modq_err_memLp hq t))
    ((modq_err_memLp hq t).integrable one_le_two)
  have he : (fun ω => U ω * olsErr y x β t ω) = U * olsErr y x β t := rfl
  rw [he, ← integral_condExp (ℱ.le t), integral_congr_ae h1]
  have h2 : (U * P[olsErr y x β t | ℱ t]) =ᵐ[P] fun _ => (0 : ℝ) := by
    filter_upwards [hq.mds t] with ω hω
    simp [hω]
  rw [integral_congr_ae h2]
  simp

/-- Hayashi, (2.10.13), p. 146, with (2.10.15):
`(1/n) Σ (xₜ₋ⱼεₜ + xₜεₜ₋ⱼ) →p E(xₜ₋ⱼεₜ) + E(xₜεₜ₋ⱼ) = 0 + μⱼ`. -/
theorem modq_plim_C [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) {p : ℕ} (j : Fin p) (a : k) :
    TendstoInMeasure P (fun n ω => modqC y x β (j + 1) n ω a) atTop
      (fun _ => modqMu P y x β p a j) := by
  have he : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.1 - inner ℝ w.2 β :=
    measurable_fst.sub ((continuous_id.inner continuous_const).measurable.comp measurable_snd)
  have hc : ∀ t, Measurable fun z : ℕ → ℝ × EuclideanSpace ℝ k => (z t).2 a := fun t =>
    (covstat_measurable_coord a).comp (measurable_snd.comp (measurable_pi_apply t))
  have hxa : ∀ t, MemLp (fun ω => x t ω a) 2 P := fun t => (modq_x_memLp h t).eval_piLp a
  have hA := modq_plim_lag h (φ := fun z => ((z (j + 1)).1 - inner ℝ (z (j + 1)).2 β) * (z 0).2 a)
    ((he.comp (measurable_pi_apply _)).mul (hc 0))
    ((modq_err_memLp hq (j + 1)).integrable_mul (hxa 0)) (j + 1)
  have hB := modq_plim_lag h (φ := fun z => ((z 0).1 - inner ℝ (z 0).2 β) * (z (j + 1)).2 a)
    ((he.comp (measurable_pi_apply _)).mul (hc _))
    ((modq_err_memLp hq 0).integrable_mul (hxa _)) (j + 1)
  have hA0 : ∫ ω, ((procPath (modqW y x) ω (j + 1)).1 -
      inner ℝ (procPath (modqW y x) ω (j + 1)).2 β) * (procPath (modqW y x) ω 0).2 a ∂P = 0 := by
    have hU : StronglyMeasurable[ℱ (j + 1)] (fun ω => x 0 ω a) :=
      (((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
        (hq.x_adapted 0)).mono (ℱ.mono (Nat.zero_le _))
    rw [← modq_orth hq (j + 1) hU (hxa 0)]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  have hB0 : ∫ ω, ((procPath (modqW y x) ω 0).1 - inner ℝ (procPath (modqW y x) ω 0).2 β) *
      (procPath (modqW y x) ω (j + 1)).2 a ∂P = modqMu P y x β p a j := by
    rw [modqMu, Matrix.of_apply]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  rw [hA0] at hA
  rw [hB0] at hB
  have hsum := cmt_plim_add hA hB
  rw [zero_add] at hsum
  refine hsum.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [modq_C_apply, Finset.sum_add_distrib, mul_add]
  rfl

/-- `(1/n) Σ xₜxₜ₋ₗ' →p E(xₗx₀')` (the Ergodic Theorem). -/
theorem modq_plim_D [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (L : ℕ) (a b : k) :
    TendstoInMeasure P (fun n ω => modqD x L n ω a b) atTop
      (fun _ => ∫ ω, x L ω a * x 0 ω b ∂P) := by
  have hc : ∀ t (c : k), Measurable fun z : ℕ → ℝ × EuclideanSpace ℝ k => (z t).2 c :=
    fun t c => (covstat_measurable_coord c).comp (measurable_snd.comp (measurable_pi_apply t))
  have h1 := modq_plim_lag h (φ := fun z => (z L).2 a * (z 0).2 b) ((hc L a).mul (hc 0 b))
    (((modq_x_memLp h L).eval_piLp a).integrable_mul ((modq_x_memLp h 0).eval_piLp b)) L
  exact h1

/-! ### Proposition 2.10 -/

/-- Hayashi, p. 167: `C'` of Appendix 2.B in the form `A = [Iₚ, −μ'Σ_xx⁻¹]`, so that
`√n γ̂ ≈ A √n ḡ` with `ḡ` the mean of the stacked vector. -/
noncomputable def modqA (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (p : ℕ) : Matrix (Fin p) (Fin p ⊕ k) ℝ :=
  Matrix.fromCols 1 (-((modqMu P y x β p).transpose * (sigmaXX P x)⁻¹))

/-- Hayashi, p. 168: `C'E(gₜgₜ')C = σ⁴Iₚ − σ²μ'Σ_xx⁻¹μ = σ⁴(Iₚ − Φ)`. -/
theorem modq_AVA {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {β : EuclideanSpace ℝ k} (hdet : (sigmaXX P x).det ≠ 0) {σ2 : ℝ} (hσ : σ2 ≠ 0) (p : ℕ) :
    modqA P y x β p * modqV P y x β σ2 p * (modqA P y x β p).transpose =
      σ2 ^ 2 • (1 - modqPhi P y x β σ2 p) := by
  rw [modqA, modqV, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromRows, modqPhi]
  set M := modqMu P y x β p
  set S := sigmaXX P x
  have hSS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.2 hdet)
  have hX2 : (1 : Matrix (Fin p) (Fin p) ℝ) * (σ2 • M.transpose) +
      -(M.transpose * S⁻¹) * (σ2 • S) = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_smul, hSS, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, add_neg_cancel]
  rw [hX2, Matrix.zero_mul, add_zero, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
    Matrix.neg_mul, Matrix.mul_smul, smul_sub, smul_smul,
    show σ2 ^ 2 * σ2⁻¹ = σ2 by field_simp]
  abel

omit [DecidableEq k] in
/-- `fromCols 1 (−C'S)` applied to `w`: coordinate `j` is `w_{inl j} − Σᵦ Cᵦⱼ Σₐ Sᵦₐ w_{inr a}`. -/
theorem modq_B_apply {p : ℕ} (C : Matrix k (Fin p) ℝ) (S : Matrix k k ℝ)
    (w : EuclideanSpace ℝ (Fin p ⊕ k)) (j : Fin p) :
    mulVecE (Matrix.fromCols 1 (-(C.transpose * S))) w j =
      w (Sum.inl j) - ∑ b, C b j * ∑ a, S b a * w (Sum.inr a) := by
  rw [slutsky_mulVecE_apply, Fintype.sum_sum_type]
  simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply,
    Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.mul_sum, sub_eq_add_neg]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

omit mΩ [DecidableEq k] in
/-- `√n γ̃ₗ` with known mean splits into the first `p − l` products and the normalised sum of
the first block of the stacked vector (`n ≥ p`). -/
theorem modq_gamma_tilde (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) {p n : ℕ} (hn : p ≤ n) (j : Fin p) (ω : Ω) :
    √(n : ℝ) * gammaHat (olsErr y x β) (j + 1) n ω =
      (√(n : ℝ))⁻¹ * ∑ u ∈ Finset.range (p - (j + 1)),
        olsErr y x β (u + (j + 1)) ω * olsErr y x β u ω +
      (√(n : ℝ))⁻¹ * ∑ s ∈ Finset.range (n - p), modqG y x β p s ω (Sum.inl j) := by
  rw [gammaHat, ← mul_assoc, clt_sqrt_mul_inv, servec_sum_split _ hn j ω, mul_add]
  rfl

omit mΩ in
/-- Hayashi, (2.3.8) with the first `p` dates split off: for `n ≥ p`,
`√n(b − β) = S_xx⁻¹ n^{−1/2}(Σ_{t<p} gₜ + Σ_{s<n−p} g_{s+p}) + √n(S_xx⁻¹S_xx − I)β`. -/
theorem modq_sqrt_d (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) {p n : ℕ} (hn : p ≤ n) (ω : Ω) (b : k) :
    √(n : ℝ) * (olsB y x n ω - β) b =
      ∑ a, (sxx x n ω)⁻¹ b a * ((√(n : ℝ))⁻¹ * ((∑ t ∈ Finset.range p, olsG y x β t ω) a +
        ∑ s ∈ Finset.range (n - p), olsG y x β (s + p) ω a)) +
      √(n : ℝ) * mulVecE ((sxx x n ω)⁻¹ * sxx x n ω - 1) β b := by
  rw [setup_b_sub_beta y x β n ω]
  simp only [PiLp.add_apply, mul_add, slutsky_mulVecE_apply]
  congr 1
  have hg : gbar y x β n ω = (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, olsG y x β t ω := rfl
  have hsplit : ∑ t ∈ Finset.range n, olsG y x β t ω =
      ∑ t ∈ Finset.range p, olsG y x β t ω + ∑ s ∈ Finset.range (n - p), olsG y x β (s + p) ω := by
    rw [show n = p + (n - p) by omega, Finset.sum_range_add]
    congr 1
    · rw [show p + (n - p) - p = n - p by omega]
      exact Finset.sum_congr rfl fun s _ => by rw [add_comm]
  rw [hg, hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
  rw [show √(n : ℝ) * ((sxx x n ω)⁻¹ b a * ((n : ℝ)⁻¹ * ((∑ t ∈ Finset.range p,
      olsG y x β t ω) a + (∑ s ∈ Finset.range (n - p), olsG y x β (s + p) ω) a))) =
      (sxx x n ω)⁻¹ b a * ((√(n : ℝ) * (n : ℝ)⁻¹) * ((∑ t ∈ Finset.range p,
      olsG y x β t ω) a + (∑ s ∈ Finset.range (n - p), olsG y x β (s + p) ω) a)) by ring,
    clt_sqrt_mul_inv]
  simp [WithLp.ofLp_sum, Finset.sum_apply, mul_add]

/-- The coordinates of `cₗ` are measurable. -/
theorem modq_measurable_C (h : OLSAssumptions P y x β) (L n : ℕ) (a : k) :
    Measurable fun ω => modqC y x β L n ω a := by
  have hε := setup_measurable_err h.meas_y h.meas_x β
  have hxc : ∀ t, Measurable fun ω => x t ω a := fun t =>
    (covstat_measurable_coord a).comp (h.meas_x t)
  simp only [modq_C_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun s _ =>
    ((hε _).mul (hxc _)).add ((hε _).mul (hxc _)))

/-- The residual autocovariances are measurable. -/
theorem modq_measurable_gammaRes (h : OLSAssumptions P y x β) (p n : ℕ) :
    Measurable fun ω => √(n : ℝ) • gammaResVec y x p n ω := by
  have hR : ∀ t, Measurable (modqRes y x n t) := fun t =>
    (h.meas_y t).sub (continuous_inner.measurable.comp
      ((h.meas_x t).prodMk (setup_measurable_olsB h.meas_y h.meas_x n)))
  have hg : Measurable fun ω => gammaResVec y x p n ω :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j : Fin p =>
      measurable_const.mul (Finset.measurable_sum _ fun s _ => (hR _).mul (hR _)))
  exact hg.const_smul (√(n : ℝ))

/-- `n^{−1/2} Σ_{s<n−p} gₛ` for the stacked vector. -/
noncomputable def modqWn (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (p n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p ⊕ k) :=
  (√(n : ℝ))⁻¹ • ∑ s ∈ Finset.range (n - p), modqG y x β p s ω

/-- The `K × p` matrix with columns `c₁, …, cₚ`. -/
noncomputable def modqCm (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (p n : ℕ) (ω : Ω) : Matrix k (Fin p) ℝ :=
  Matrix.of fun a j => modqC y x β (j + 1) n ω a

/-- The sample counterpart `[Iₚ, −c'S_xx⁻¹]` of `A`. -/
noncomputable def modqBn (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (p n : ℕ) (ω : Ω) : Matrix (Fin p) (Fin p ⊕ k) ℝ :=
  Matrix.fromCols 1 (-((modqCm y x β p n ω).transpose * (sxx x n ω)⁻¹))

/-- `S_xx⁻¹ n^{−1/2} Σ_{t<p} gₜ + √n(S_xx⁻¹S_xx − I)β`, the discrepancy between `√n(b − β)` and
`S_xx⁻¹` times the second block of `modqWn`. -/
noncomputable def modqE (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (p n : ℕ) (ω : Ω) (b : k) : ℝ :=
  ∑ a, (sxx x n ω)⁻¹ b a * ((√(n : ℝ))⁻¹ * (∑ t ∈ Finset.range p, olsG y x β t ω) a) +
    √(n : ℝ) * mulVecE ((sxx x n ω)⁻¹ * sxx x n ω - 1) β b

/-- `[Iₚ, −c'S_xx⁻¹] →p A`. -/
theorem modq_plim_Bn [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    PlimMat P (modqBn y x β p) (modqA P y x β p) := by
  have hSi := cmt_plimMat_inv (setup_plim_sxx h) h.rank
  have hCt : PlimMat P (fun n ω => (modqCm y x β p n ω).transpose)
      (modqMu P y x β p).transpose := fun j a => modq_plim_C h hq j a
  have hprod := cmt_plimMat_mul hCt hSi
  intro i c
  rcases c with l | a
  · simp only [modqBn, modqA, Matrix.fromCols_apply_inl]
    exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  · simp only [modqBn, modqA, Matrix.fromCols_apply_inr, Matrix.neg_apply]
    exact theorem_6_6 (hprod i a) continuous_neg.continuousAt

/-- `[Iₚ, −c'S_xx⁻¹]` is measurable. -/
theorem modq_measurable_Bn (h : OLSAssumptions P y x β) (p n : ℕ) :
    Measurable (modqBn y x β p n) := by
  have hSm : Measurable fun ω => (sxx x n ω)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_sxx h.meas_x n)
  refine Measurable.of_eval_matrix _ fun i c => ?_
  rcases c with l | a
  · simp only [modqBn, Matrix.fromCols_apply_inl]
    exact measurable_const
  · simp only [modqBn, Matrix.fromCols_apply_inr, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, modqCm, Matrix.of_apply]
    exact (Finset.measurable_sum _ fun b _ =>
      (modq_measurable_C h _ n b).mul hSm.eval_matrix).neg

/-- Hayashi, p. 167: `[Iₚ, −c'S_xx⁻¹] n^{−1/2} Σ gₛ →d N(0, σ⁴(Iₚ − Φ))` (Lemma 2.4(c)). -/
theorem modq_clt_B [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    TendstoInDistribution (fun n ω => mulVecE (modqBn y x β p n ω) (modqWn y x β p n ω)) atTop
      id (fun _ => P) (multivariateGaussian 0 (σ2 ^ 2 • (1 - modqPhi P y x β σ2 p))) := by
  have hW := modq_clt_trunc (modq_measurable h p) (modq_erg h p).1 p (modq_clt h hq p)
  have hV : (modqV P y x β σ2 p).PosSemidef := by
    rw [← modq_cov h hq p]
    exact clt_covMat_posSemidef (modq_memLp h hq p 0)
  have hWm : ∀ n, Measurable (modqWn y x β p n) := fun n => by
    have hs : Measurable fun ω => ∑ s ∈ Finset.range (n - p), modqG y x β p s ω :=
      Finset.measurable_sum _ fun s _ => modq_measurable h p s
    exact hs.const_smul (√(n : ℝ))⁻¹
  have hY := lemma_2_4_c_gaussian hV hW (modq_plim_Bn h hq p) fun n =>
    (setup_measurable_mulVecE.comp ((modq_measurable_Bn h p n).prodMk (hWm n))).aemeasurable
  simp only [modq_AVA h.rank hq.pos.ne' p] at hY
  exact hY

/-- `modqE →p 0`. -/
theorem modq_plim_E [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (p : ℕ) (b : k) :
    TendstoInMeasure P (fun n ω => modqE y x β p n ω b) atTop (fun _ => 0) := by
  have hSi := cmt_plimMat_inv (setup_plim_sxx h) h.rank
  have hFa : ∀ a, TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      (∑ t ∈ Finset.range p, olsG y x β t ω) a) atTop (fun _ => 0) := fun a => by
    have hm : Measurable fun ω => (∑ t ∈ Finset.range p, olsG y x β t ω) a :=
      ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
        (Finset.measurable_sum _ fun t _ => setup_measurable_g h.meas_y h.meas_x β t)
    exact serial_negligible (u := fun _ => _) (fun _ => hm) fun _ =>
      IdentDistrib.refl hm.aemeasurable
  have hR0 := modes_tendstoInMeasure_euclidean_iff.1
    (setup_plim_inv_mul_sub (setup_plim_sxx h) h.rank (fun n => √(n : ℝ)) β) b
  have hR : TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) * mulVecE ((sxx x n ω)⁻¹ * sxx x n ω - 1) β b) atTop (fun _ => 0) :=
    hR0.congr' (Eventually.of_forall fun n => Eventually.of_forall fun ω => rfl)
      (ae_of_all _ fun ω => by simp)
  have h1 := setup_plim_sum Finset.univ fun a _ => cmt_plim_mul (hSi b a) (hFa a)
  simp only [mul_zero, Finset.sum_const_zero] at h1
  have h2 := cmt_plim_add h1 hR
  simp only [add_zero] at h2
  exact h2

/-- `Σᵦ cᵦ Eᵦ →p 0`. -/
theorem modq_plim_T2 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) {p : ℕ} (j : Fin p) :
    TendstoInMeasure P (fun n ω => ∑ b, modqC y x β (j + 1) n ω b * modqE y x β p n ω b) atTop
      (fun _ => 0) := by
  have h1 := setup_plim_sum Finset.univ fun b _ =>
    cmt_plim_mul (modq_plim_C h hq j b) (modq_plim_E h p b)
  simp only [mul_zero, Finset.sum_const_zero] at h1
  exact h1

/-- `bⱼ − βⱼ →p 0` (Proposition 2.1(a)). -/
theorem modq_plim_d [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (b : k) :
    TendstoInMeasure P (fun n ω => (olsB y x n ω - β) b) atTop (fun _ => 0) := by
  have h0 : TendstoInMeasure P (fun n ω => olsB y x n ω - β) atTop 0 :=
    modes_tendstoInMeasure_iff_sub.1 (prop_2_1_a h)
  have h1 := modes_tendstoInMeasure_euclidean_iff.1 h0 b
  exact h1

/-- `√n(bⱼ − βⱼ) = O_p(1)` (Proposition 2.1(b)). -/
theorem modq_isOpOne_d [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h25 : Assumption25 P y x β) (a : k) :
    IsOpOne P (fun (n : ℕ) ω => √(n : ℝ) * (olsB y x n ω - β) a) := by
  have h1 := (prop_2_1_b h h25).continuous_comp (g := fun z : EuclideanSpace ℝ k => z a)
    ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _))
  exact stochorder_isOpOne_of_tendstoInDistribution h1

/-- The last term of (2.10.12), `√n(b − β)'Dₗ(b − β) →p 0` (Lemma 2.4(b)). -/
theorem modq_plim_T3 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (L : ℕ) :
    TendstoInMeasure P (fun (n : ℕ) ω => ∑ a, ∑ b,
      √(n : ℝ) * (olsB y x n ω - β) a * (olsB y x n ω - β) b * modqD x L n ω a b) atTop
      (fun _ => 0) := by
  have h25 := (modq_assumption25 h hq).1
  have hd := modq_plim_d (k := k) h
  have hOp := modq_isOpOne_d h h25
  have hu : ∀ a b, TendstoInMeasure P (fun n ω => (olsB y x n ω - β) b * modqD x L n ω a b)
      atTop 0 := fun a b => by
    have h0 := cmt_plim_mul (hd b) (modq_plim_D h L a b)
    rw [zero_mul] at h0
    exact h0
  have hv : ∀ a b, TendstoInMeasure P (fun (n : ℕ) ω => (olsB y x n ω - β) b *
      modqD x L n ω a b * (√(n : ℝ) * (olsB y x n ω - β) a)) atTop (fun _ => 0) :=
    fun a b => stochorder_isop_mul_isOpOne (hu a b) (hOp a)
  have hw : ∀ a, TendstoInMeasure P (fun (n : ℕ) ω => ∑ b, (olsB y x n ω - β) b *
      modqD x L n ω a b * (√(n : ℝ) * (olsB y x n ω - β) a)) atTop (fun _ => 0) := fun a => by
    have h2 := setup_plim_sum (c := fun _ => (0 : ℝ)) Finset.univ fun b _ => hv a b
    simp only [Finset.sum_const_zero] at h2
    exact h2
  have h1 := setup_plim_sum (c := fun _ => (0 : ℝ)) Finset.univ fun a _ => hw a
  simp only [Finset.sum_const_zero] at h1
  refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit mΩ in
/-- The algebra of Appendix 2.B: for `n ≥ p`,
`√n γ̂ⱼ − (Bₙ Wₙ)ⱼ = n^{−1/2}Σ_{u<p−j}εᵤ₊ⱼεᵤ − Σᵦ cⱼᵦEᵦ + √n(b − β)'Dⱼ(b − β)`. -/
theorem modq_decomp (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k)
    {p n : ℕ} (hn : p ≤ n) (ω : Ω) (j : Fin p) :
    √(n : ℝ) * gammaHat (modqRes y x n) (j + 1) n ω -
      mulVecE (modqBn y x β p n ω) (modqWn y x β p n ω) j =
      (√(n : ℝ))⁻¹ * ∑ u ∈ Finset.range (p - (j + 1)),
        olsErr y x β (u + (j + 1)) ω * olsErr y x β u ω -
      ∑ b, modqC y x β (j + 1) n ω b * modqE y x β p n ω b +
      ∑ a, ∑ b, √(n : ℝ) * (olsB y x n ω - β) a * (olsB y x n ω - β) b *
        modqD x (j + 1) n ω a b := by
  have hkey : ∀ b, √(n : ℝ) * (olsB y x n ω - β) b -
      ∑ a, (sxx x n ω)⁻¹ b a * modqWn y x β p n ω (Sum.inr a) = modqE y x β p n ω b :=
    fun b => by
      rw [modq_sqrt_d y x β hn ω b, modqE, add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have hG : ∀ s, modqG y x β p s ω (Sum.inr a) = olsG y x β (s + p) ω a := fun s => by
        simp [modqG, olsG]
      simp only [modqWn, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, hG]
      ring
  have hsum : ∑ b, modqCm y x β p n ω b j * (√(n : ℝ) * (olsB y x n ω - β) b) -
      ∑ b, modqCm y x β p n ω b j * ∑ a, (sxx x n ω)⁻¹ b a * modqWn y x β p n ω (Sum.inr a) =
      ∑ b, modqC y x β (j + 1) n ω b * modqE y x β p n ω b := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_sub, hkey b]
    rfl
  have hW : modqWn y x β p n ω (Sum.inl j) = (√(n : ℝ))⁻¹ *
      ∑ s ∈ Finset.range (n - p), modqG y x β p s ω (Sum.inl j) := by
    simp [modqWn, WithLp.ofLp_sum, Finset.sum_apply]
  rw [modq_resid_prod y x β (j + 1) n ω, modqBn, modq_B_apply, hW]
  have hγ := modq_gamma_tilde y x β hn j ω
  calc _ = (√(n : ℝ) * gammaHat (olsErr y x β) (j + 1) n ω -
        (√(n : ℝ))⁻¹ * ∑ s ∈ Finset.range (n - p), modqG y x β p s ω (Sum.inl j)) -
        (∑ b, modqCm y x β p n ω b j * (√(n : ℝ) * (olsB y x n ω - β) b) -
          ∑ b, modqCm y x β p n ω b j * ∑ a, (sxx x n ω)⁻¹ b a *
            modqWn y x β p n ω (Sum.inr a)) +
        ∑ a, ∑ b, √(n : ℝ) * (olsB y x n ω - β) a * (olsB y x n ω - β) b *
          modqD x (j + 1) n ω a b := by
        simp only [modqCm, Matrix.of_apply, mul_sub, mul_add, Finset.mul_sum]
        ring_nf
    _ = _ := by
        rw [hsum, hγ]
        ring

/-- Hayashi, **Proposition 2.10** (pp. 146–147), (2.10.17) for `γ̂`, proved as in Appendix 2.B:
under Assumptions 2.1, 2.2, 2.4, (2.10.15) and (2.10.16), the autocovariances of the OLS residuals
satisfy `√n γ̂ →d N(0, σ⁴(Iₚ − Φ))`, `Φ = μ'Σ_xx⁻¹μ/σ²` (2.10.18). -/
theorem prop_2_10_gamma [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gammaResVec y x p n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 (σ2 ^ 2 • (1 - modqPhi P y x β σ2 p))) := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (modq_clt_B h hq p) ?_ fun n =>
    (modq_measurable_gammaRes h p n).aemeasurable
  rw [modes_tendstoInMeasure_euclidean_iff]
  intro j
  have hε := setup_measurable_err h.meas_y h.meas_x β
  have hm : Measurable fun ω => ∑ u ∈ Finset.range (p - (j + 1)),
      olsErr y x β (u + (j + 1)) ω * olsErr y x β u ω :=
    Finset.measurable_sum _ fun u _ => (hε _).mul (hε _)
  have hT1 : TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      ∑ u ∈ Finset.range (p - (j + 1)), olsErr y x β (u + (j + 1)) ω * olsErr y x β u ω) atTop
      (fun _ => 0) :=
    serial_negligible (u := fun _ => _) (fun _ => hm) fun _ => IdentDistrib.refl hm.aemeasurable
  have hfin := cmt_plim_add (cmt_plim_add hT1 (cmt_plim_mul (Y := fun _ _ => (-1 : ℝ))
    (modq_plim_T2 h hq j) (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)))
    (modq_plim_T3 h hq (j + 1))
  simp only [zero_mul, add_zero] at hfin
  refine hfin.congr' ?_ (ae_of_all _ fun ω => by simp)
  filter_upwards [eventually_ge_atTop p] with n hn
  refine Eventually.of_forall fun ω => ?_
  have := modq_decomp y x β hn ω j
  change _ = √(n : ℝ) * gammaHat (modqRes y x n) (j + 1) n ω -
    (mulVecE (modqBn y x β p n ω) (modqWn y x β p n ω)) j
  linarith [this]

/-- Hayashi, p. 145: `γ̂₀ = (1/n) Σ eₜ² →p σ²` (Review Question 2.3.5 with `b` consistent). -/
theorem modq_plim_gamma0 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) :
    TendstoInMeasure P (fun n ω => gammaHat (modqRes y x n) 0 n ω) atTop (fun _ => σ2) := by
  have h1 := ols_review_2_3_5 h.meas_y h.meas_x h.stationary h.ergodic h.x_sq h.g_int
    (modq_err_memLp hq 0).integrable_sq (prop_2_1_a h)
  rw [serial_integral_sq (modq_serialHyp h hq) 0] at h1
  refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [gammaHat, modqRes, sq]

/-- `σ⁴(Iₚ − Φ) = A E(gₜgₜ') A'` is positive semidefinite. -/
theorem modq_psd [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    (σ2 ^ 2 • (1 - modqPhi P y x β σ2 p)).PosSemidef := by
  have hV : (modqV P y x β σ2 p).PosSemidef := by
    rw [← modq_cov h hq p]
    exact clt_covMat_posSemidef (modq_memLp h hq p 0)
  have h1 := hV.mul_mul_conjTranspose_same (modqA P y x β p)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, modq_AVA h.rank hq.pos.ne' p] at h1
  exact h1

/-- `Iₚ − Φ` is positive semidefinite. -/
theorem modq_psd_one [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) : (1 - modqPhi P y x β σ2 p).PosSemidef := by
  have h1 := (modq_psd h hq p).smul (inv_nonneg.2 (sq_nonneg σ2))
  rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hq.pos.ne'), one_smul] at h1

/-- Hayashi, **Proposition 2.10** (pp. 146–147), (2.10.17) for `ρ̂`: `√n ρ̂ →d N(0, Iₚ − Φ)`
(Appendix 2.B, p. 168: `√n ρ̂ ~ₐ √n γ̂/σ²`). -/
theorem prop_2_10_rho [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • rhoResVec y x p n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 (1 - modqPhi P y x β σ2 p)) := by
  have hpos := hq.pos
  have hinv : TendstoInMeasure P (fun n ω => (gammaHat (modqRes y x n) 0 n ω)⁻¹) atTop
      (fun _ => σ2⁻¹) := theorem_6_6 (modq_plim_gamma0 h hq) (continuousAt_inv₀ hpos.ne')
  have hA : PlimMat P (fun n ω => (gammaHat (modqRes y x n) 0 n ω)⁻¹ •
      (1 : Matrix (Fin p) (Fin p) ℝ)) (σ2⁻¹ • 1) := by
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
  have hR : ∀ t n, Measurable (modqRes y x n t) := fun t n =>
    (h.meas_y t).sub (continuous_inner.measurable.comp
      ((h.meas_x t).prodMk (setup_measurable_olsB h.meas_y h.meas_x n)))
  have hAm : ∀ n, Measurable fun ω => (gammaHat (modqRes y x n) 0 n ω)⁻¹ •
      (1 : Matrix (Fin p) (Fin p) ℝ) := fun n =>
    (measurable_const.mul (Finset.measurable_sum _ fun s _ =>
      (hR _ n).mul (hR _ n))).inv.smul_const _
  have hm : ∀ n, AEMeasurable (fun ω => mulVecE
      ((gammaHat (modqRes y x n) 0 n ω)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))
      (√(n : ℝ) • gammaResVec y x p n ω)) P := fun n =>
    (setup_measurable_mulVecE.comp ((hAm n).prodMk (modq_measurable_gammaRes h p n))).aemeasurable
  have h1 := lemma_2_4_c_gaussian (modq_psd h hq p) (prop_2_10_gamma h hq p) hA hm
  have hV : σ2⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) * (σ2 ^ 2 • (1 - modqPhi P y x β σ2 p)) *
      (σ2⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).transpose = 1 - modqPhi P y x β σ2 p := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul, Matrix.one_mul,
      smul_mul_smul, Matrix.mul_one]
    rw [show σ2⁻¹ * σ2 ^ 2 * σ2⁻¹ = 1 by field_simp, one_smul]
  simp only [hV] at h1
  exact h1.congr (fun n => Eventually.of_forall fun ω =>
    (servec_rho_eq (modqRes y x n) p n ω).symm) .rfl

/-- Hayashi, (2.10.19), p. 147: `μ̂ⱼ = (1/n) Σ_{t=j}^{n−1} xₜeₜ₋ⱼ`, the columns of the `K × p`
matrix `μ̂`. -/
noncomputable def modqMuHat (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (p n : ℕ)
    (ω : Ω) : Matrix k (Fin p) ℝ :=
  Matrix.of fun a j => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - (j + 1)),
    x (s + (j + 1)) ω a * modqRes y x n s ω

/-- Hayashi, (2.10.19), p. 147: `Φ̂ = μ̂'S_xx⁻¹μ̂/s²`. -/
noncomputable def modqPhiHat (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (p n : ℕ)
    (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  (olsS2L y x n ω)⁻¹ • ((modqMuHat y x p n ω).transpose * (sxx x n ω)⁻¹ * modqMuHat y x p n ω)

omit mΩ in
/-- `μ̂ⱼ = (1/n) Σ xₜεₜ₋ⱼ − [(1/n) Σ xₜxₜ₋ⱼ'](b − β)` ((2.3.9)). -/
theorem modq_muHat_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) {p : ℕ} (n : ℕ) (ω : Ω) (a : k) (j : Fin p) :
    modqMuHat y x p n ω a j = (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - (j + 1)),
      x (s + (j + 1)) ω a * olsErr y x β s ω -
      ∑ b, modqD x (j + 1) n ω a b * (olsB y x n ω - β) b := by
  simp only [modqMuHat, Matrix.of_apply, modq_res_eq y x β n, mul_sub, Finset.sum_sub_distrib,
    modqD]
  congr 1
  calc _ = ∑ s ∈ Finset.range (n - (j + 1)), ∑ b, (n : ℝ)⁻¹ * (x (s + (j + 1)) ω a * x s ω b) *
        (olsB y x n ω - β) b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]

/-- `μ̂ⱼ →p μⱼ`: `μ̂ⱼ = (1/n) Σ xₜεₜ₋ⱼ − [(1/n) Σ xₜxₜ₋ⱼ'](b − β)`. -/
theorem modq_plim_muHat [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    PlimMat P (modqMuHat y x p) (modqMu P y x β p) := by
  intro a j
  have he : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.1 - inner ℝ w.2 β :=
    measurable_fst.sub ((continuous_id.inner continuous_const).measurable.comp measurable_snd)
  have h1 := modq_plim_lag h (φ := fun z => (z (j + 1)).2 a * ((z 0).1 - inner ℝ (z 0).2 β))
    (((covstat_measurable_coord a).comp (measurable_snd.comp (measurable_pi_apply _))).mul
      (he.comp (measurable_pi_apply 0)))
    (((modq_x_memLp h _).eval_piLp a).integrable_mul (modq_err_memLp hq 0)) (j + 1)
  have hd := modq_plim_d (k := k) h
  have h2 : TendstoInMeasure P (fun n ω => ∑ b, modqD x (j + 1) n ω a b *
      (olsB y x n ω - β) b) atTop (fun _ => 0) := by
    have h3 := setup_plim_sum Finset.univ fun b _ => cmt_plim_mul (modq_plim_D h (j + 1) a b)
      (hd b)
    simp only [mul_zero, Finset.sum_const_zero] at h3
    exact h3
  have h4 := cmt_plim_add h1 (cmt_plim_mul (Y := fun _ _ => (-1 : ℝ)) h2
    (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds))
  simp only [zero_mul, add_zero] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  change _ = modqMuHat y x p n ω a j
  rw [modq_muHat_eq y x β n ω a j]
  simp only [tshift_apply, procPath_apply, modqW, add_zero, olsErr]
  ring

/-- Hayashi, (2.10.19), p. 147: "by the Ergodic Theorem, `Φ` is consistently estimated by its
sample counterpart", `Φ̂ →p Φ` (with `s² →p σ²`, Proposition 2.2). -/
theorem eq_2_10_19 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    PlimMat P (modqPhiHat y x p) (modqPhi P y x β σ2 p) := by
  have hs2 := prop_2_2 h (modq_err_memLp hq 0).integrable_sq
  rw [serial_integral_sq (modq_serialHyp h hq) 0] at hs2
  have hinv := theorem_6_6 hs2 (continuousAt_inv₀ hq.pos.ne')
  have hM := modq_plim_muHat h hq p
  have hMt : PlimMat P (fun n ω => (modqMuHat y x p n ω).transpose)
      (modqMu P y x β p).transpose := fun i j => hM j i
  have hprod := cmt_plimMat_mul (cmt_plimMat_mul hMt (cmt_plimMat_inv (setup_plim_sxx h) h.rank))
    hM
  intro i j
  exact cmt_plim_mul hinv (hprod i j)

/-- `Φ̂` is measurable. -/
theorem modq_measurable_phiHat (h : OLSAssumptions P y x β) (p n : ℕ) :
    Measurable (modqPhiHat y x p n) := by
  have hR : ∀ t, Measurable (modqRes y x n t) := fun t =>
    (h.meas_y t).sub (continuous_inner.measurable.comp
      ((h.meas_x t).prodMk (setup_measurable_olsB h.meas_y h.meas_x n)))
  have hM : Measurable (modqMuHat y x p n) := Measurable.of_eval_matrix _ fun a j =>
    measurable_const.mul (Finset.measurable_sum _ fun s _ =>
      ((covstat_measurable_coord a).comp (h.meas_x _)).mul (hR s))
  have hMt : Measurable fun ω => (modqMuHat y x p n ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hM.eval_matrix
  have hS : Measurable fun ω => (sxx x n ω)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_sxx h.meas_x n)
  exact (homo_measurable_s2 h.meas_y h.meas_x n).inv.smul
    (setup_measurable_matMul (setup_measurable_matMul hMt hS) hM)

/-- `ρ̂` is measurable. -/
theorem modq_measurable_rhoRes (h : OLSAssumptions P y x β) (p n : ℕ) :
    Measurable fun ω => √(n : ℝ) • rhoResVec y x p n ω := by
  have hR : ∀ t, Measurable (modqRes y x n t) := fun t =>
    (h.meas_y t).sub (continuous_inner.measurable.comp
      ((h.meas_x t).prodMk (setup_measurable_olsB h.meas_y h.meas_x n)))
  have hg : ∀ L, Measurable (gammaHat (modqRes y x n) L n) := fun L =>
    measurable_const.mul (Finset.measurable_sum _ fun s _ => (hR _).mul (hR _))
  have hr : Measurable fun ω => rhoResVec y x p n ω :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j : Fin p =>
      (hg _).div (hg 0))
  exact hr.const_smul (√(n : ℝ))

/-- Hayashi, (2.10.20), p. 147: the modified Box–Pierce statistic
`Q = n ρ̂'(Iₚ − Φ̂)⁻¹ρ̂ →d χ²(p)`, provided `Iₚ − Φ` is nonsingular (an assumption the book leaves
implicit; see `modq_phi_singular`). -/
theorem eq_2_10_20 [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    [IsProbabilityMeasure (chiSq p)] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (hdet : (1 - modqPhi P y x β σ2 p).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * inner ℝ (rhoResVec y x p n ω)
      (mulVecE (1 - modqPhiHat y x p n ω)⁻¹ (rhoResVec y x p n ω))) atTop id (fun _ => P)
      (chiSq p) := by
  have hPD : (1 - modqPhi P y x β σ2 p).PosDef :=
    (modq_psd_one h hq p).posDef_iff_det_ne_zero.2 hdet
  have hQn : PlimMat P (fun n ω => 1 - modqPhiHat y x p n ω) (1 - modqPhi P y x β σ2 p) := by
    intro i j
    have h1 := cmt_plim_add (modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_const_nhds (x := (1 : Matrix (Fin p) (Fin p) ℝ) i j)))
      (cmt_plim_mul (Y := fun _ _ => (-1 : ℝ)) (eq_2_10_19 h hq p i j)
        (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds))
    refine (h1.congr_left fun n => Eventually.of_forall fun ω => ?_).congr_right ?_
    · simp only [Matrix.sub_apply]
      ring
    · exact ae_of_all _ fun ω => by simp only [Matrix.sub_apply]; ring
  have hQm : ∀ n, Measurable fun ω => (1 - modqPhiHat y x p n ω)⁻¹ := fun n =>
    setup_measurable_inv.comp (Measurable.of_eval_matrix _ fun i j =>
      measurable_const.sub (modq_measurable_phiHat h p n).eval_matrix)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • rhoResVec y x p n ω)
      (mulVecE (1 - modqPhiHat y x p n ω)⁻¹ (√(n : ℝ) • rhoResVec y x p n ω))) P := fun n =>
    (continuous_inner.measurable.comp ((modq_measurable_rhoRes h p n).prodMk
      (setup_measurable_mulVecE.comp ((hQm n).prodMk
        (modq_measurable_rhoRes h p n))))).aemeasurable
  have hcp : IsProbabilityMeasure (chiSq (Fintype.card (Fin p))) := by
    rw [Fintype.card_fin]
    infer_instance
  have h1 := test_wald_core (q := Fin p) hPD (prop_2_10_rho h hq p) hQn hm
  simp only [Fintype.card_fin] at h1
  refine h1.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  have hmv : ∀ (A : Matrix (Fin p) (Fin p) ℝ) (c : ℝ) (v : EuclideanSpace ℝ (Fin p)),
      mulVecE A (c • v) = c • mulVecE A v := fun A c v => by
    ext i
    simp [mulVecE, Matrix.mulVec_smul]
  simp only [hmv, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-! ### A lagged error among the regressors: `Iₚ − Φ` singular -/

/-- Hayashi, (2.10.20), p. 147 — the modified `Q` needs `Iₚ − Φ` nonsingular, which can fail
under the hypotheses of Proposition 2.10: if a regressor is the lagged error `εₜ₋ⱼ`
(`xₜ₊ⱼ,ₐ = εₜ`), the `j`-th row of `Φ` is the `j`-th unit vector and `det(Iₚ − Φ) = 0` (then
`√n ρ̂ⱼ →p 0`: the residuals are orthogonal to the regressor `eₜ₋ⱼ ≈ εₜ₋ⱼ`). -/
theorem modq_phi_singular [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) {p : ℕ} (j : Fin p) (a : k)
    (hreg : ∀ t ω, x (t + (j + 1)) ω a = olsErr y x β t ω) :
    (1 - modqPhi P y x β σ2 p).det = 0 := by
  have hS := modq_serialHyp h hq
  have hcol : ∀ b, modqMu P y x β p b j = sigmaXX P x b a := fun b => by
    rw [← modq_sigma_shift h b a (j + 1), ← modq_mu_shift h j b 0]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [zero_add]
    rw [← hreg 0 ω, zero_add]
  have hrow : ∀ l : Fin p, modqMu P y x β p a l = if l = j then σ2 else 0 := fun l => by
    rw [← modq_mu_shift h l a (j + 1)]
    have he : ∀ ω, x (j + 1 + (l + 1)) ω a * olsErr y x β (j + 1) ω =
        olsErr y x β (l + 1) ω * olsErr y x β (j + 1) ω := fun ω => by
      rw [← hreg (l + 1) ω, add_comm ((j : ℕ) + 1)]
    simp only [he]
    by_cases hlj : l = j
    · subst hlj
      simp only [ite_true]
      rw [← serial_integral_sq hS (l + 1)]
      exact integral_congr_ae (ae_of_all _ fun ω => by ring)
    · simp only [hlj, ite_false]
      have hne : (l : ℕ) + 1 ≠ j + 1 := fun he => hlj (Fin.ext (by omega))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact theorem_14_10 hS.mds (serial_memLp hS) hlt
      · rw [← theorem_14_10 hS.mds (serial_memLp hS) hgt]
        exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  have hSS : sigmaXX P x * (sigmaXX P x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h.rank)
  have hsy : ∀ a b, sigmaXX P x b a = sigmaXX P x a b := fun a b => by
    conv_rhs => rw [← ols_sigmaXX_transpose P x]
    rfl
  have hMS : ∀ c, ((modqMu P y x β p).transpose * (sigmaXX P x)⁻¹) j c =
      (1 : Matrix k k ℝ) a c := fun c => by
    rw [← hSS, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.transpose_apply, hcol b, hsy]
  refine Matrix.det_eq_zero_of_row_eq_zero j fun l => ?_
  rw [Matrix.sub_apply, modqPhi, Matrix.smul_apply, Matrix.mul_apply]
  simp only [hMS, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, hrow, smul_eq_mul]
  by_cases hlj : j = l
  · subst hlj
    simp only [ite_true]
    field_simp [hq.pos.ne']
    ring
  · simp [hlj, Ne.symm hlj]

/-! ### Proposition 2.9 with the sample mean: the case `xₜ = 1` -/

variable {ε : ℕ → Ω → ℝ}

/-- Hayashi, p. 142: the series `zₜ = μ + εₜ` of Proposition 2.9. -/
def meanZ (μ : ℝ) (ε : ℕ → Ω → ℝ) : ℕ → Ω → ℝ := fun t ω => μ + ε t ω

/-- The constant regressor `xₜ = 1`. -/
noncomputable def meanX : ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ => EuclideanSpace.single 0 1

/-- Hayashi, (2.10.1), p. 142: `γ̂ⱼ = (1/n) Σ_{t=j}^{n−1} (zₜ − z̄ₙ)(zₜ₋ⱼ − z̄ₙ)` with the sample
mean `z̄ₙ`. -/
noncomputable def gammaMean (z : ℕ → Ω → ℝ) (j n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j), (z (s + j) ω - (n : ℝ)⁻¹ *
    ∑ t ∈ Finset.range n, z t ω) * (z s ω - (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, z t ω)

/-- Hayashi, (2.10.2), p. 142: `ρ̂ = (ρ̂₁, …, ρ̂ₚ)'`, `ρ̂ⱼ = γ̂ⱼ/γ̂₀`, with the sample mean. -/
noncomputable def rhoMeanVec (z : ℕ → Ω → ℝ) (p n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => gammaMean z (j + 1) n ω / gammaMean z 0 n ω

omit mΩ in
/-- `εₜ = zₜ − xₜ'β` with `xₜ = 1`, `β = μ`. -/
theorem modq_mean_err (μ : ℝ) (ε : ℕ → Ω → ℝ) :
    olsErr (meanZ μ ε) meanX (EuclideanSpace.single 0 μ) = ε := by
  funext t ω
  simp [olsErr, meanZ, meanX, EuclideanSpace.inner_single_left]

omit mΩ in
/-- With a constant regressor the OLS residual is `zₜ − z̄ₙ` (`n ≥ 1`). -/
theorem modq_mean_res (z : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (t : ℕ) (ω : Ω) :
    modqRes z meanX n t ω = z t ω - (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, z s ω := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsxx : sxx (meanX (Ω := Ω)) n ω = 1 := by
    ext a b
    rw [setup_sxx_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simp [meanX, hn']
  simp only [modqRes, olsB, hsxx, inv_one, EuclideanSpace.inner_single_left, meanX]
  simp [mulVecE, sxy, sampleMean, meanX, Finset.sum_apply, Matrix.one_mulVec]

/-- Under the hypotheses of Proposition 2.9 the regression of `zₜ = μ + εₜ` on a constant satisfies
Assumptions 2.1–2.4 and (2.10.15)–(2.10.16). -/
theorem modq_mean_hyp [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (μ : ℝ) :
    OLSAssumptions P (meanZ μ ε) meanX (EuclideanSpace.single 0 μ) ∧
      ModQHyp P ℱ (meanZ μ ε) meanX (EuclideanSpace.single 0 μ) σ2 := by
  have herr := modq_mean_err (Ω := Ω) μ ε
  have hf : Measurable fun e : ℝ =>
      (μ + e, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) :=
    (measurable_const.add measurable_id).prodMk measurable_const
  have hsxx : sigmaXX P (meanX (Ω := Ω)) = 1 := by
    ext a b
    simp [sigmaXX, meanX, Matrix.one_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  refine ⟨⟨fun t => measurable_const.add (serial_measurable h t), fun t => measurable_const,
    stat_comp (serial_measurable h) h.stationary hf, erg_comp h.ergodic hf, memLp_const _,
    ?_, fun t a => ?_, by simp [hsxx]⟩, ⟨fun t => stronglyMeasurable_const, ?_, ?_, ?_, h.pos⟩⟩
  · have : olsG (meanZ μ ε) meanX (EuclideanSpace.single 0 μ) 0 =
        fun ω => ε 0 ω • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
      funext ω
      simp [olsG, herr, meanX]
    rw [this]
    exact ((serial_memLp h 0).integrable one_le_two).smul_const _
  · rw [herr, Fin.fin_one_eq_zero a]
    simp only [meanX, PiLp.single_apply, ite_true, one_mul]
    exact mds_integral_eq_zero h.mds t
  · rw [herr]
    exact h.mds.1
  · rw [herr]
    exact h.mds.2.2
  · rw [herr]
    exact h.homosk

/-- With a constant regressor `μⱼ = E(εₜ₋ⱼ) = 0`, so `Φ = 0`. -/
theorem modq_mean_phi [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (μ : ℝ) (p : ℕ) :
    modqPhi P (meanZ μ ε) meanX (EuclideanSpace.single 0 μ) σ2 p = 0 := by
  have hM : modqMu P (meanZ μ ε) meanX (EuclideanSpace.single 0 μ) p = 0 := by
    ext a j
    rw [modqMu, Matrix.of_apply, modq_mean_err, Fin.fin_one_eq_zero a]
    simp only [meanX, PiLp.single_apply, ite_true, one_mul, Matrix.zero_apply]
    exact mds_integral_eq_zero h.mds 0
  simp [modqPhi, hM]

/-- Hayashi, **Proposition 2.9** (p. 142) as printed, with the sample mean `z̄ₙ` in (2.10.1), under
the ergodicity condition of Analytical Exercise 9: if `zₜ = μ + εₜ` with `{εₜ}` a stationary
ergodic m.d.s. with own conditional homoskedasticity, then `√n ρ̂ →d N(0, Iₚ)`. The case
`xₜ = 1` of Proposition 2.10, where `Φ = 0`. -/
theorem prop_2_9_rho_mean [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (μ : ℝ) (p : ℕ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • rhoMeanVec (meanZ μ ε) p n ω) atTop id
      (fun _ => P) (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  obtain ⟨h1, h2⟩ := modq_mean_hyp h μ
  have hr := prop_2_10_rho h1 h2 p
  rw [modq_mean_phi h μ p, sub_zero] at hr
  simp only [multivariateGaussian_zero_one] at hr
  refine hr.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · ext j
    simp only [PiLp.smul_apply, smul_eq_mul, rhoResVec, rhoMeanVec, rhoHat, gammaHat,
      gammaMean, modq_mean_res _ hn]

/-- Hayashi, (2.10.4), p. 143, with the sample mean: the Box–Pierce statistic
`Q = n Σⱼ ρ̂ⱼ² →d χ²(p)`. -/
theorem eq_2_10_4_mean [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    [IsProbabilityMeasure (chiSq p)] (h : SerialHyp P ℱ ε σ2) (μ : ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * ∑ j : Fin p,
      (gammaMean (meanZ μ ε) (j + 1) n ω / gammaMean (meanZ μ ε) 0 n ω) ^ 2)
      atTop id (fun _ => P) (chiSq p) := by
  have h1 := (prop_2_9_rho_mean h μ p).continuous_comp
    (g := fun z : EuclideanSpace ℝ (Fin p) => ‖z‖ ^ 2) (continuous_norm.pow 2)
  have hlaw := gq_normSq (ι := Fin p) (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin p))))
  rw [Fintype.card_fin] at hlaw
  refine (slutsky_tendstoInDistribution_id_of_hasLaw h1 hlaw).congr
    (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq, PiLp.smul_apply, smul_eq_mul,
    rhoMeanVec, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.mul_sum]

/-! ### Non-vacuity -/

/-- The hypotheses of Proposition 2.10 are satisfiable: i.i.d. `N(0, 1)` observations regressed on
a constant satisfy Assumptions 2.1–2.4 and (2.10.15)–(2.10.16) with `σ² = 1` (own past). -/
theorem modq_instance :
    OLSAssumptions instP (meanZ 0 instY) meanX (EuclideanSpace.single 0 0) ∧
      ModQHyp instP (pastFiltration instY inst_randomSample.1.measurable) (meanZ 0 instY) meanX
        (EuclideanSpace.single 0 0) 1 := by
  have := inst_isProbabilityMeasure
  exact modq_mean_hyp serial_instance 0

/-- The dependent variable of the counterexample to (2.10.20) without its implicit hypothesis:
`yₜ = εₜ`, `εₜ = ωₜ₊₁` with i.i.d. `N(0, 1)` coordinates. -/
def lagY : ℕ → (ℕ → ℝ) → ℝ := fun t ω => ω (t + 1)

/-- The regressor of the counterexample: the lagged error `xₜ = εₜ₋₁ = ωₜ`. -/
noncomputable def lagX : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun t ω => ω t • EuclideanSpace.single 0 1

/-- The information `σ(ω₀, …, ωₜ)` at date `t`. -/
noncomputable def lagF : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  mdsNextFiltration (pastFiltration instY inst_randomSample.1.measurable)

/-- The counterexample is not vacuous: regressing `yₜ = εₜ` on the lagged error `xₜ = εₜ₋₁` with
i.i.d. `N(0, 1)` errors satisfies Assumptions 2.1–2.4 and (2.10.15)–(2.10.16), and
`det(Iₚ − Φ) = 0` for `p = 1` (so the modified `Q` of (2.10.20) is undefined: `Φ = 1`). -/
theorem modq_phi_singular_instance :
    OLSAssumptions instP lagY lagX 0 ∧ ModQHyp instP lagF lagY lagX 0 1 ∧
      (1 - modqPhi instP lagY lagX 0 1 1).det = 0 := by
  have hP := inst_isProbabilityMeasure
  obtain ⟨hS, -⟩ := inst_randomSample
  have hmeas := hS.measurable
  have hhom := mds_homoskedastic_of_iid hS (inst_memLp_coord 0 2) (inst_integral_coord 0)
  have hE : ∫ ω, instY 0 ω ^ 2 ∂instP = 1 := inst_integral_sq 0
  rw [hE] at hhom
  obtain ⟨hst, herg⟩ := erg_randomSample hS
  have herr : olsErr lagY lagX 0 = lagY := by
    funext t ω
    simp [olsErr]
  have hx0 : ∀ t ω, lagX t ω 0 = ω t := fun t ω => by simp [lagX]
  have hxa : ∀ t ω (a : Fin 1), lagX t ω a = ω t := fun t ω a => by
    rw [Fin.fin_one_eq_zero a, hx0]
  have hxm : ∀ t, Measurable (lagX t) := fun t => (measurable_pi_apply t).smul_const _
  have hφ : Measurable fun z : ℕ → ℝ =>
      (z 1, (z 0 • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) :=
    (measurable_pi_apply 1).prodMk ((measurable_pi_apply 0).smul_const _)
  have hq : ModQHyp instP lagF lagY lagX 0 1 := by
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, one_pos⟩
    · exact ((mds_measurable_pastFiltration hmeas t).smul_const _).stronglyMeasurable
    · rw [herr]
      exact (mds_measurable_pastFiltration hmeas (t + 1)).stronglyMeasurable
    · rw [herr]
      exact hhom.1.2.2 (t + 1)
    · rw [herr]
      exact hhom.2 (t + 1)
  have hx2 : MemLp (lagX 0) 2 instP := by
    refine MemLp.of_eval_piLp fun a => ?_
    simp only [hxa]
    exact inst_memLp_coord 0 2
  have hsxx : sigmaXX instP lagX = 1 := by
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simp only [sigmaXX, Matrix.of_apply, hx0, Matrix.one_apply_eq, ← sq]
    exact inst_integral_sq 0
  have h : OLSAssumptions instP lagY lagX 0 := by
    refine ⟨fun t => measurable_pi_apply _, hxm, stat_comp_future hmeas hst hφ,
      erg_comp_future herg hφ, hx2, ?_, fun t a => ?_, by simp [hsxx]⟩
    · refine Integrable.of_eval_piLp fun a => ?_
      simp only [olsG, herr, PiLp.smul_apply, smul_eq_mul, hxa, lagY]
      have h1 : MemLp (fun ω : ℕ → ℝ => ω 1) 2 instP := by exact_mod_cast inst_memLp_coord 1 2
      have h0 : MemLp (fun ω : ℕ → ℝ => ω 0) 2 instP := by exact_mod_cast inst_memLp_coord 0 2
      exact h1.integrable_mul h0
    · have hU : StronglyMeasurable[lagF t] (fun ω => lagX t ω a) := by
        simp only [hxa]
        exact (mds_measurable_pastFiltration hmeas t).stronglyMeasurable
      have hU2 : MemLp (fun ω => lagX t ω a) 2 instP := by
        simp only [hxa]
        exact inst_memLp_coord t 2
      exact modq_orth hq t hU hU2
  refine ⟨h, hq, modq_phi_singular h hq (p := 1) 0 0 fun t ω => ?_⟩
  rw [herr, hx0]
  rfl

end Hayashi.LargeSampleTheory
