/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.Testing
import HAYLargeSampleTheory.Instance
import EMFSamplingDistributions.ChiSquared

/-!
# Testing for serial correlation

Hayashi, *Econometrics* (2000), §2.10, pp. 141–149, with Analytical Exercise 9 and Review
Questions 2.10.2–2.10.3.

The process `{εₜ}` is a strictly stationary, ergodic martingale difference sequence (with
respect to a filtration `ℱ`, `εₜ` being `ℱ (t+1)`-measurable) with own conditional
homoskedasticity `E(εₜ² | ℱ t) = σ² > 0`, as in Proposition 2.9 under the additional ergodicity
condition of Analytical Exercise 9. The population mean `0` is used in the sample
autocovariances (the book allows a known mean to replace the sample mean, p. 142):
`γ̂ⱼ = (1/n) Σ_{t=j}^{n−1} εₜεₜ₋ⱼ` and `ρ̂ⱼ = γ̂ⱼ/γ̂₀` ((2.10.1)–(2.10.2), observations
`ε₀, …, εₙ₋₁`).

Proved (all for `p = 1`, the case of Analytical Exercise 9):
* (a) `gₜ = εₜεₜ₋₁` is a martingale difference sequence (`exercise_2_9_a`);
* (b) `E(gₜ²) = σ⁴` (`exercise_2_9_b`);
* (c) `√n γ̂₁ →d N(0, σ⁴)` (`exercise_2_9_c`);
* (d) `√n ρ̂₁ →d N(0, 1)` (`exercise_2_9_d`), i.e. Proposition 2.9 and (2.10.3) for `p = 1`;
* the Box–Pierce `Q = nρ̂₁² →d χ²(1)` ((2.10.4), `eq_2_10_4`) and Ljung–Box
  `Q = n(n + 2)ρ̂₁²/(n − 1) →d χ²(1)` ((2.10.5), `eq_2_10_5`);
* Review Question 2.10.2: for any `p`, if `√n ρ̂ →d` some limit, the difference between the
  Ljung–Box and Box–Pierce statistics converges to `0` in probability (`review_2_10_2`);
* Review Question 2.10.3: if `γ̃₀, γ̂₀ →p σ² > 0`, `√n γ̃ⱼ` converges in distribution and
  `√n γ̃ⱼ − √n γ̂ⱼ →p 0`, then `√n ρ̃ⱼ − √n ρ̂ⱼ →p 0` (`review_2_10_3`).

No fourth moment is assumed: as in the book, `E(gₜ²) = σ⁴ < ∞` is derived from conditional
homoskedasticity alone, by truncation (`serial_integral_mul_condExp`, `serial_sq_mul_sq`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.SamplingDistributions
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, (2.10.1), p. 142, with the known mean `0`: `γ̂ⱼ = (1/n) Σ_{t=j}^{n−1} εₜεₜ₋ⱼ`. -/
noncomputable def gammaHat (ε : ℕ → Ω → ℝ) (j n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j), ε (s + j) ω * ε s ω

/-- Hayashi, (2.10.2), p. 142: `ρ̂ⱼ = γ̂ⱼ/γ̂₀`. -/
noncomputable def rhoHat (ε : ℕ → Ω → ℝ) (j n : ℕ) (ω : Ω) : ℝ :=
  gammaHat ε j n ω / gammaHat ε 0 n ω

/-- The hypotheses of Proposition 2.9 with ergodicity (Analytical Exercise 9): `ε` is a
stationary ergodic m.d.s. with `E(εₜ² | ℱ t) = σ² > 0`. No fourth moment is assumed: the finite
second moments of the products `εₜεₛ` follow from conditional homoskedasticity
(`serial_memLp_mul`). -/
structure SerialHyp (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (ε : ℕ → Ω → ℝ) (σ2 : ℝ) : Prop where
  /-- `ε` is a martingale difference sequence. -/
  mds : IsMDS P ℱ ε
  /-- Strict stationarity. -/
  stationary : IsStrictlyStationary P ε
  /-- Ergodicity. -/
  ergodic : IsErgodicProc P ε
  /-- Own conditional homoskedasticity. -/
  homosk : ∀ t, P[fun ω => ε t ω ^ 2 | ℱ t] =ᵐ[P] fun _ => σ2
  /-- `σ² > 0`. -/
  pos : 0 < σ2

variable {ℱ : Filtration ℕ mΩ} {ε : ℕ → Ω → ℝ} {σ2 : ℝ}

/-- The truncation argument behind Hayashi's moment computations under conditional
homoskedasticity (Analytical Exercise 9 (b), (2.B.2)): if `Y ≥ 0` is `m`-measurable and integrable
and `Z ≥ 0` is integrable with `E(Z | m) = c`, then `YZ` is integrable and `E(YZ) = c·E(Y)`. No
moment of the product is assumed: truncate `Y` at `N` (`E(min(Y, N)·Z) = c·E(min(Y, N))`) and let
`N → ∞` (monotone convergence). -/
theorem serial_integral_mul_condExp [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Y Z : Ω → ℝ} {c : ℝ} (hY0 : ∀ ω, 0 ≤ Y ω) (hYm : StronglyMeasurable[m] Y)
    (hYi : Integrable Y P) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z P)
    (hZ : P[Z | m] =ᵐ[P] fun _ => c) :
    Integrable (fun ω => Y ω * Z ω) P ∧ ∫ ω, Y ω * Z ω ∂P = c * ∫ ω, Y ω ∂P := by
  set Yn : ℕ → Ω → ℝ := fun N ω => min (Y ω) N with hYn
  have hYnm : ∀ N, StronglyMeasurable[m] (Yn N) := fun N =>
    hYm.inf stronglyMeasurable_const
  have hYn0 : ∀ N ω, 0 ≤ Yn N ω := fun N ω => le_min (hY0 ω) (Nat.cast_nonneg N)
  have hYnb : ∀ N ω, ‖Yn N ω‖ ≤ N := fun N ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hYn0 N ω)]
    exact min_le_right _ _
  have hint : ∀ N, Integrable (fun ω => Yn N ω * Z ω) P := fun N =>
    hZi.bdd_mul ((hYnm N).mono hm).aestronglyMeasurable (ae_of_all _ (hYnb N))
  have hYni : ∀ N, Integrable (Yn N) P := fun N =>
    (integrable_const (N : ℝ)).mono' ((hYnm N).mono hm).aestronglyMeasurable
      (ae_of_all _ (hYnb N))
  have heq : ∀ N, ∫ ω, Yn N ω * Z ω ∂P = c * ∫ ω, Yn N ω ∂P := fun N => by
    have h1 := condExp_mul_of_stronglyMeasurable_left (hYnm N) (hint N) hZi
    have h2 : ∫ ω, Yn N ω * Z ω ∂P = ∫ ω, (P[Yn N * Z | m]) ω ∂P :=
      (integral_condExp hm).symm
    rw [h2, integral_congr_ae h1, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hZ] with ω hω
    simp only [Pi.mul_apply, hω]
    ring
  have hmono : ∀ ω, Monotone fun N => Yn N ω := fun ω N M hNM =>
    min_le_min le_rfl (Nat.cast_le.2 hNM)
  have htend : ∀ ω, Tendsto (fun N => Yn N ω) atTop (𝓝 (Y ω)) := fun ω => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈Y ω⌉₊] with N hN
    exact (min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hN))).symm
  -- integrability of the product by monotone convergence of the Lebesgue integrals
  have hYZm := (hYm.mono hm).aestronglyMeasurable.mul hZi.aestronglyMeasurable
  have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := P)
    (f := fun N ω => ENNReal.ofReal (Yn N ω * Z ω)) (F := fun ω => ENNReal.ofReal (Y ω * Z ω))
    (fun N => (hint N).aemeasurable.ennreal_ofReal)
    (ae_of_all _ fun ω N M hNM => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hmono ω hNM) (hZ0 ω)))
    (ae_of_all _ fun ω => (ENNReal.continuous_ofReal.tendsto _).comp
      ((htend ω).mul_const (Z ω)))
  have hbound : ∀ N, ∫⁻ ω, ENNReal.ofReal (Yn N ω * Z ω) ∂P ≤
      ENNReal.ofReal (|c| * ∫ ω, Y ω ∂P) := fun N => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint N)
      (ae_of_all _ fun ω => mul_nonneg (hYn0 N ω) (hZ0 ω)), heq N]
    refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    rw [abs_of_nonneg (integral_nonneg (hYn0 N))]
    exact integral_mono (hYni N) hYi fun ω => min_le_left _ _
  have hfin : ∫⁻ ω, ENNReal.ofReal (Y ω * Z ω) ∂P < ∞ :=
    (le_of_tendsto' hlim hbound).trans_lt ENNReal.ofReal_lt_top
  have hYZi : Integrable (fun ω => Y ω * Z ω) P :=
    ⟨hYZm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => mul_nonneg (hY0 ω) (hZ0 ω))).2
      hfin⟩
  refine ⟨hYZi, ?_⟩
  have t1 := integral_tendsto_of_tendsto_of_monotone hint hYZi
    (ae_of_all _ fun ω N M hNM => mul_le_mul_of_nonneg_right (hmono ω hNM) (hZ0 ω))
    (ae_of_all _ fun ω => (htend ω).mul_const (Z ω))
  have t2 := (integral_tendsto_of_tendsto_of_monotone hYni hYi (ae_of_all _ hmono)
    (ae_of_all _ htend)).const_mul c
  simp_rw [heq] at t1
  exact tendsto_nhds_unique t1 t2

/-- The errors are measurable. -/
theorem serial_measurable (h : SerialHyp P ℱ ε σ2) (t : ℕ) : Measurable (ε t) :=
  (h.mds.1 t).measurable.mono (ℱ.le (t + 1)) le_rfl

/-- Conditional homoskedasticity with `σ² > 0` forces `E(εₜ²) < ∞` (the conditional expectation
of a non-integrable function is `0`), so the errors are square integrable. -/
theorem serial_memLp [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (t : ℕ) :
    MemLp (ε t) 2 P := by
  have hi : Integrable (fun ω => ε t ω ^ 2) P := by
    by_contra hni
    have h0 := h.homosk t
    rw [condExp_of_not_integrable hni] at h0
    have : (fun _ : Ω => (0 : ℝ)) =ᵐ[P] fun _ => σ2 := h0
    obtain ⟨ω, hω⟩ := this.exists
    exact h.pos.ne hω
  exact (memLp_two_iff_integrable_sq (serial_measurable h t).aestronglyMeasurable).2 hi

/-- `E(εₜ²) = σ²` (Law of Total Expectations). -/
theorem serial_integral_sq [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (t : ℕ) :
    ∫ ω, ε t ω ^ 2 ∂P = σ2 := by
  rw [← integral_condExp (ℱ.le t), integral_congr_ae (h.homosk t)]
  simp

/-- For `s < t`, `E(εₛ²εₜ²) = σ⁴`, finite (conditional homoskedasticity and
`serial_integral_mul_condExp`). -/
theorem serial_sq_mul_sq [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) {s t : ℕ}
    (hst : s < t) :
    Integrable (fun ω => ε s ω ^ 2 * ε t ω ^ 2) P ∧
      ∫ ω, ε s ω ^ 2 * ε t ω ^ 2 ∂P = σ2 ^ 2 := by
  have hr := serial_integral_mul_condExp (P := P) (ℱ.le t) (Y := fun ω => ε s ω ^ 2)
    (Z := fun ω => ε t ω ^ 2) (c := σ2) (fun ω => sq_nonneg _)
    (((h.mds.1 s).mono (ℱ.mono (by omega))).pow 2) (serial_memLp h s).integrable_sq
    (fun ω => sq_nonneg _) (serial_memLp h t).integrable_sq (h.homosk t)
  refine ⟨hr.1, ?_⟩
  rw [hr.2, serial_integral_sq h s]
  ring

/-- For `s < t`, `εₜεₛ` has a finite second moment. -/
theorem serial_memLp_mul [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) {s t : ℕ}
    (hst : s < t) : MemLp (fun ω => ε t ω * ε s ω) 2 P := by
  refine (memLp_two_iff_integrable_sq ((serial_measurable h t).mul
    (serial_measurable h s)).aestronglyMeasurable).2 ?_
  refine (serial_sq_mul_sq h hst).1.congr (ae_of_all _ fun ω => ?_)
  simp only [Pi.mul_apply]
  ring

/-- Hayashi, **Analytical Exercise 9 (a)** (p. 172): `gₜ = εₜεₜ₋₁` is a martingale difference
sequence (here `g s = ε (s+1) ε s` with respect to the shifted filtration `ℱ (s+1)`). -/
theorem exercise_2_9_a [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) :
    IsMDS P (mdsNextFiltration ℱ) (fun s ω => ε (s + 1) ω * ε s ω) := by
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
  · exact (h.mds.1 (s + 1)).mul ((h.mds.1 s).mono (ℱ.mono (by omega)))
  · exact (serial_memLp h (s + 1)).integrable_mul (serial_memLp h s)
  · have h1 := condExp_mul_of_stronglyMeasurable_left (m := ℱ (s + 1)) (h.mds.1 s)
      ((serial_memLp h s).integrable_mul (serial_memLp h (s + 1)))
      (h.mds.2.1 (s + 1))
    have he : (fun ω => ε (s + 1) ω * ε s ω) = ε s * ε (s + 1) := by
      funext ω
      simp [mul_comm]
    change P[fun ω => ε (s + 1) ω * ε s ω | ℱ (s + 1)] =ᵐ[P] 0
    rw [he]
    filter_upwards [h1, h.mds.2.2 (s + 1)] with ω h1ω h2ω
    rw [h1ω, Pi.mul_apply, h2ω]
    simp

/-- Hayashi, **Analytical Exercise 9 (b)** (p. 172): `E(gₜ²) = σ⁴`. -/
theorem exercise_2_9_b [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (s : ℕ) :
    ∫ ω, (ε (s + 1) ω * ε s ω) ^ 2 ∂P = σ2 ^ 2 := by
  rw [← (serial_sq_mul_sq h (Nat.lt_succ_self s)).2]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

/-- `gₜ = εₜεₜ₋₁` is ergodic stationary (a function of the future path). -/
theorem serial_erg_g [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) :
    IsStrictlyStationary P (fun s ω => ε (s + 1) ω * ε s ω) ∧
      IsErgodicProc P (fun s ω => ε (s + 1) ω * ε s ω) := by
  have hφ : Measurable fun x : ℕ → ℝ => x 1 * x 0 :=
    (measurable_pi_apply 1).mul (measurable_pi_apply 0)
  have h1 := stat_comp_future (serial_measurable h) h.stationary hφ
  have h2 := erg_comp_future h.ergodic hφ
  exact ⟨h1, h2⟩

/-- A sequence with a fixed law is negligible after division by `√n`: if every `uₙ` has the law
of `u₀`, then `uₙ/√n →p 0`. -/
theorem serial_negligible [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ} (hu : ∀ n, Measurable (u n))
    (hid : ∀ n, IdentDistrib (u n) (u 0) P P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * u n ω) atTop 0 := by
  have hd : TendstoInDistribution u atTop (u 0) (fun _ => P) P := by
    refine ⟨fun n => (hu n).aemeasurable, (hu 0).aemeasurable, ?_⟩
    refine tendsto_const_nhds.congr fun n => ?_
    apply Subtype.ext
    exact ((hid n).map_eq).symm
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (√(n : ℝ))⁻¹) atTop 0 :=
    modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  exact stochorder_isop_mul_isOpOne hc (stochorder_isOpOne_of_tendstoInDistribution hd)

/-- Hayashi, **Analytical Exercise 9 (c)** (p. 172): `√n γ̂₁ →d N(0, σ⁴)`. -/
theorem exercise_2_9_c [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * gammaHat ε 1 n ω) atTop id (fun _ => P)
      (gaussianReal 0 (σ2 ^ 2).toNNReal) := by
  set g : ℕ → Ω → ℝ := fun s ω => ε (s + 1) ω * ε s ω with hg
  obtain ⟨hst, herg⟩ := serial_erg_g h
  have hgm : ∀ s, Measurable (g s) := fun s =>
    (serial_measurable h (s + 1)).mul (serial_measurable h s)
  have hg2 : MemLp (g 0) 2 P := serial_memLp_mul h (Nat.zero_lt_one)
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (∫ ω, g 0 ω ^ 2 ∂P).toNNReal)
      (gaussianReal 0 (σ2 ^ 2).toNNReal) := by
    rw [show ∫ ω, g 0 ω ^ 2 ∂P = σ2 ^ 2 from exercise_2_9_b h 0]
    exact HasLaw.id
  have h1 := mdsclt_scalar (exercise_2_9_a h) hst herg hg2 hlaw
  have hneg : TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * g (n - 1) ω) atTop
      (fun _ => 0) := serial_negligible (u := fun n ω => g (n - 1) ω) (fun n => hgm (n - 1))
    fun n => stat_identDistrib hgm hst (n - 1)
  have hm1 : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (-1 : ℝ)) atTop (fun _ => -1) :=
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ fun n =>
    (measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun s _ =>
      (serial_measurable h (s + 1)).mul (serial_measurable h s)))).aemeasurable
  have hneg' := cmt_plim_mul hm1 hneg
  rw [mul_zero] at hneg'
  refine hneg'.congr' ?_ (ae_of_all _ fun ω => rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine Eventually.of_forall fun ω => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs : √((m + 1 : ℕ) : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  simp only [Pi.sub_apply, gammaHat, Nat.add_sub_cancel, Finset.sum_range_succ, hg]
  rw [show √((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.range m, ε (s + 1) ω * ε s ω) =
      (√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ s ∈ Finset.range m, ε (s + 1) ω * ε s ω by
    rw [← mul_assoc, clt_sqrt_mul_inv]]
  ring

/-- `γ̂ⱼ` is measurable. -/
theorem serial_measurable_gamma (h : SerialHyp P ℱ ε σ2) (j n : ℕ) :
    Measurable (gammaHat ε j n) :=
  measurable_const.mul (Finset.measurable_sum _ fun s _ =>
    (serial_measurable h (s + j)).mul (serial_measurable h s))

/-- `γ̂₀ →p σ²` (the ergodic theorem, (2.10.1)). -/
theorem serial_plim_gamma0 [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) :
    TendstoInMeasure P (gammaHat ε 0 ·) atTop (fun _ => σ2) := by
  have hf : Measurable fun z : ℝ => z ^ 2 := measurable_id.pow_const 2
  have h1 := ergthm_tendstoInMeasure (X := fun t ω => ε t ω ^ 2)
    (fun t => (serial_measurable h t).pow_const 2)
    (stat_comp (serial_measurable h) h.stationary hf) (erg_comp h.ergodic hf)
    (serial_memLp h 0).integrable_sq
  rw [serial_integral_sq h 0] at h1
  refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [gammaHat, sampleMean, sq]

/-- Hayashi, **Analytical Exercise 9 (d)** (p. 172) and **Proposition 2.9** with `p = 1`
((2.10.3), p. 143): `√n ρ̂₁ →d N(0, 1)`. -/
theorem exercise_2_9_d [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * rhoHat ε 1 n ω) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  have hD : TendstoInMeasure P (fun n ω => gammaHat ε 0 n ω * gammaHat ε 0 n ω) atTop
      (fun _ => σ2 * σ2) := cmt_plim_mul (serial_plim_gamma0 h) (serial_plim_gamma0 h)
  have hDm : ∀ n, Measurable (fun ω => gammaHat ε 0 n ω * gammaHat ε 0 n ω) := fun n =>
    (serial_measurable_gamma h 0 n).mul (serial_measurable_gamma h 0 n)
  have hX : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * gammaHat ε 1 n ω) atTop id
      (fun _ => P) (gaussianReal 0 (σ2 * σ2).toNNReal) := by
    rw [← sq]
    exact exercise_2_9_c h
  have h2 := test_div_sqrt (mul_pos h.pos h.pos) hX hD hDm
  refine h2.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  have hnn : 0 ≤ gammaHat ε 0 n ω :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun s _ => by
      simpa using mul_self_nonneg (ε s ω))
  change √(n : ℝ) * gammaHat ε 1 n ω / √(gammaHat ε 0 n ω * gammaHat ε 0 n ω) =
    √(n : ℝ) * rhoHat ε 1 n ω
  rw [Real.sqrt_mul_self hnn, rhoHat, mul_div_assoc]

/-- Hayashi, (2.10.4), p. 143, for `p = 1`: the Box–Pierce statistic `Q = nρ̂₁² →d χ²(1)`. -/
theorem eq_2_10_4 [IsProbabilityMeasure P] [IsProbabilityMeasure (chiSq 1)]
    (h : SerialHyp P ℱ ε σ2) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * rhoHat ε 1 n ω ^ 2) atTop id
      (fun _ => P) (chiSq 1) := by
  have h1 := (exercise_2_9_d h).continuous_comp (g := fun z : ℝ => z ^ 2) (continuous_pow 2)
  refine (slutsky_tendstoInDistribution_id_of_hasLaw h1 chisq_sq_gaussian).congr
    (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [Function.comp_apply, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- `(n + a)/(n − b) → 1`. -/
theorem serial_tendsto_ratio (a b : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + a) / ((n : ℝ) - b)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 + a * (n : ℝ)⁻¹) / (1 - b * (n : ℝ)⁻¹)) atTop
      (𝓝 ((1 + a * 0) / (1 - b * 0))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))) (by simp)
  simp only [mul_zero, add_zero, sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Hayashi, (2.10.5), p. 143, for `p = 1`: the Ljung–Box statistic
`Q = n(n + 2)ρ̂₁²/(n − 1) →d χ²(1)`. -/
theorem eq_2_10_5 [IsProbabilityMeasure P] [IsProbabilityMeasure (chiSq 1)]
    (h : SerialHyp P ℱ ε σ2) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (n : ℝ) * ((n : ℝ) + 2) * rhoHat ε 1 n ω ^ 2 / ((n : ℝ) - 1)) atTop id
      (fun _ => P) (chiSq 1) := by
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => ((n : ℝ) + 2) / ((n : ℝ) - 1)) atTop
      (fun _ => 1) := modes_tendstoInMeasure_of_tendsto_const (serial_tendsto_ratio 2 1)
  have h1 := (eq_2_10_4 h).continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd) hc
    fun n => aemeasurable_const
  refine h1.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_of_all _ fun ω => by simp)
  simp only
  ring

/-- Hayashi, **Review Question 2.10.2** (p. 149): if `√n(ρ̂₁, …, ρ̂ₚ)' converges in distribution
(to any limit), the difference between the Ljung–Box and the Box–Pierce statistics,
`Σⱼ ((n + 2)/(n − j) − 1)(√n ρ̂ⱼ)²`, converges to `0` in probability. -/
theorem review_2_10_2 {p : ℕ} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {r : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} (hr : TendstoInDistribution r atTop Z (fun _ => P) Q) :
    TendstoInMeasure P (fun (n : ℕ) ω => ∑ j : Fin p,
      (((n : ℝ) + 2) / ((n : ℝ) - ((j : ℝ) + 1)) - 1) * r n ω j ^ 2) atTop (fun _ => 0) := by
  have h := setup_plim_sum Finset.univ (X := fun (j : Fin p) (n : ℕ) ω =>
    (((n : ℝ) + 2) / ((n : ℝ) - ((j : ℝ) + 1)) - 1) * r n ω j ^ 2) (c := fun _ => 0)
    fun j _ => by
      have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) =>
          ((n : ℝ) + 2) / ((n : ℝ) - ((j : ℝ) + 1)) - 1) atTop 0 := by
        have := (serial_tendsto_ratio 2 ((j : ℝ) + 1)).sub_const 1
        rw [sub_self] at this
        exact modes_tendstoInMeasure_of_tendsto_const this
      have hd := hr.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin p) => z j ^ 2)
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _) |>.pow 2)
      exact stochorder_isop_mul_isOpOne hc (stochorder_isOpOne_of_tendstoInDistribution hd)
  simpa using h

/-- Hayashi, **Review Question 2.10.3** (p. 149): if `γ̃₀ →p σ²`, `γ̂₀ →p σ²` (`σ² ≠ 0`),
`√n γ̃ⱼ` converges in distribution and `√n γ̃ⱼ − √n γ̂ⱼ →p 0`, then
`√n ρ̃ⱼ − √n ρ̂ⱼ = √n γ̃ⱼ/γ̃₀ − √n γ̂ⱼ/γ̂₀ →p 0`. -/
theorem review_2_10_3 [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {A B c d : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {s : ℝ}
    (hs : s ≠ 0) (hA : TendstoInDistribution A atTop Z (fun _ => P) Q)
    (hAB : TendstoInMeasure P (fun n ω => A n ω - B n ω) atTop (fun _ => 0))
    (hc : TendstoInMeasure P c atTop (fun _ => s)) (hd : TendstoInMeasure P d atTop (fun _ => s)) :
    TendstoInMeasure P (fun n ω => A n ω / c n ω - B n ω / d n ω) atTop (fun _ => 0) := by
  have hinv : ContinuousAt (fun z : ℝ => z⁻¹) s := continuousAt_inv₀ hs
  have h1 : TendstoInMeasure P (fun n ω => (c n ω)⁻¹ - (d n ω)⁻¹) atTop 0 := by
    have := theorem_6_6_pair hc hd (g := fun p : ℝ × ℝ => p.1⁻¹ - p.2⁻¹)
      ((hinv.comp continuousAt_fst).sub (hinv.comp continuousAt_snd))
    simp only [sub_self] at this
    exact this
  have h2 := stochorder_isop_mul_isOpOne h1 (stochorder_isOpOne_of_tendstoInDistribution hA)
  have h3 := cmt_plim_mul hAB (theorem_6_6 hd hinv)
  have h4 := cmt_plim_add h2 h3
  simp only [zero_mul, add_zero] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [div_eq_mul_inv]
  ring

/-! ### Non-vacuity -/

/-- The hypotheses of Analytical Exercise 9 are satisfiable: an i.i.d. `N(0, 1)` sequence is a
stationary ergodic m.d.s. with respect to its own past, with `E(εₜ² | past) = 1`. -/
theorem serial_instance :
    SerialHyp instP (pastFiltration instY inst_randomSample.1.measurable) instY 1 := by
  have hP := inst_isProbabilityMeasure
  obtain ⟨hS, hlaw⟩ := inst_randomSample
  have h0 : ∫ ω, instY 0 ω ∂instP = 0 := inst_integral_coord 0
  have hhom := mds_homoskedastic_of_iid hS ((inst_memLp_coord 0 2)) h0
  have hE : ∫ ω, instY 0 ω ^ 2 ∂instP = 1 := inst_integral_sq 0
  rw [hE] at hhom
  obtain ⟨hst, herg⟩ := erg_randomSample hS
  exact ⟨hhom.1, hst, herg, hhom.2, one_pos⟩

end Hayashi.LargeSampleTheory
