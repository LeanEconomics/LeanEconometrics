/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANRegressionDiscontinuity.Estimation
import HANInstrumentalVariables.Estimators
import EMFAsymptotics.Slutsky
import EMFAsymptotics.StochasticOrder
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance

/-!
# Estimation of the fuzzy RD design

Hansen, *Econometrics* (2022), §21.11, pp. 757–758. The FRD estimator (21.7) is
`θ̂ = (m̂(c+) − m̂(c−))/(p̂(c+) − p̂(c−))`, the ratio of the sharp RD estimates (§21.4) with the
outcome `Y` and with the treatment indicator `D` as dependent variables (`frdEst`; numerator
and denominator bandwidths `h` and `b`).

Proved:
* the RD estimator is linear in the outcome (`rd_est_linear`); with a sharp design
  (`Dᵢ = 1{Xᵢ ≥ c}`) the denominator is exactly one, so (21.7) generalises the sharp estimator
  (`frd_sharp`);
* with a common bandwidth, `θ̂ − θ = θ̂_RD(Y − θD)/(p̂(c+) − p̂(c−))`: the numerator is the sharp RD
  estimator for the outcome `Y − θD` (`frd_linearize`);
* the "locally weighted IV" reading of p. 758, corrected (it is `Y` on `D` instrumented by
  `1{X ≥ c}`, not `Y` on `X` instrumented by `D`): with the rectangular window and local
  constant fits, the FRD ratio is the IV (Wald) estimator of the slope of `Y` on `D` with
  instrument `1{X ≥ c}` on the window (`frd_wald_eq_iv`, a corollary of Hansen Ch 12's
  `eq_12_28`);
* asymptotics by Slutsky: if `rₙ(m̂ₙ(c+) − m̂ₙ(c−) − θ(p̂ₙ(c+) − p̂ₙ(c−))) →d ξ` and
  `p̂ₙ(c+) − p̂ₙ(c−) →p Δp ≠ 0`, then `rₙ(θ̂ₙ − θ) →d ξ/Δp` (`frd_tendstoInDistribution`), normal
  when `ξ` is (`frd_limit_gaussian`);
* standard errors: the asymptotic variance is
  `(V_mm − 2θV_mp + θ²V_pp)/Δp²` (`frd_avar_eq`); the printed standard error
  `s(m̂(c+) − m̂(c−))/|p̂(c+) − p̂(c−)|` (p. 758) matches it exactly when
  `θ(θV_pp − 2V_mp) = 0`, e.g. at `θ = 0` (`frd_se_printed_iff`), and not in general
  (`frd_se_printed_false`).
-/

namespace Hansen.RegressionDiscontinuity

open Matrix Finset Filter Topology MeasureTheory ProbabilityTheory

open Hansen.NonparametricRegression

variable {n : ℕ}

/-- Hansen, (21.7), p. 757: the FRD estimator
`θ̂ = (m̂(c+) − m̂(c−))/(p̂(c+) − p̂(c−))`, with bandwidth `h` for the outcome and `b` for the
treatment. -/
noncomputable def frdEst (K : ℝ → ℝ) (X Y D : Fin n → ℝ) (c h b : ℝ) : ℝ :=
  rdEst K X Y c h / rdEst K X D c b

/-- The RD estimator is linear in the outcome. -/
theorem rd_est_linear (K : ℝ → ℝ) (X Y D : Fin n → ℝ) (c h α β : ℝ) :
    rdEst K X (fun i => α * Y i + β * D i) c h = α * rdEst K X Y c h + β * rdEst K X D c h := by
  simp only [rd_est_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Hansen, p. 757: "this generalizes the sharp RDD estimator, for in that case
`p(c+) − p(c−) = 1`": with `Dᵢ = 1{Xᵢ ≥ c}` the estimated jump in the treatment probability is
exactly one, so `θ̂_FRD = θ̂_RD` (invertible one-sided designs at `c`). -/
theorem frd_sharp (K : ℝ → ℝ) (X Y : Fin n → ℝ) (c h b : ℝ)
    (hdet₀ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW0 K X c c b) * lpDesign 1 X c).det)
    (hdet₁ : IsUnit ((lpDesign 1 X c)ᵀ * diagonal (rdW1 K X c c b) * lpDesign 1 X c).det) :
    rdEst K X (fun i => if c ≤ X i then 1 else 0) c b = 1 ∧
      frdEst K X Y (fun i => if c ≤ X i then 1 else 0) c h b = rdEst K X Y c h := by
  have h1 : rdEst K X (fun i => if c ≤ X i then 1 else 0) c b = 1 := by
    rw [rd_est_line K X _ c b 0 0 1 0 (fun i hi => by simp [not_le.2 hi])
      (fun i hi => by simp [hi]) hdet₀ hdet₁]
    norm_num
  exact ⟨h1, by rw [frdEst, h1, div_one]⟩

/-- Hansen, p. 758: with a common bandwidth and `p̂(c+) ≠ p̂(c−)`,
`θ̂ − θ = θ̂_RD(Y − θD)/(p̂(c+) − p̂(c−))`, the sharp RD estimate for the outcome `Y − θD` divided
by the estimated jump in the treatment probability. -/
theorem frd_linearize (K : ℝ → ℝ) (X Y D : Fin n → ℝ) (c h θ : ℝ)
    (hD : rdEst K X D c h ≠ 0) :
    frdEst K X Y D c h h - θ = rdEst K X (fun i => Y i - θ * D i) c h / rdEst K X D c h := by
  have e : rdEst K X (fun i => Y i - θ * D i) c h = rdEst K X Y c h - θ * rdEst K X D c h := by
    have := rd_est_linear K X Y D c h 1 (-θ)
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at this
    rw [this]
  rw [e, frdEst]
  field_simp

/-- Hansen, pp. 757–758, the IV reading corrected: on a window sample `m` with treatment `D`,
outcome `Y` and the binary instrument `T = 1{X ≥ c}`, the local constant FRD ratio
`(Ȳ_{T=1} − Ȳ_{T=0})/(D̄_{T=1} − D̄_{T=0})` is the IV estimator of the slope of `Y` on `D` with
instrument `T` (Hansen Ch 12's Wald estimator `eq_12_28`), when both sides of the cut-off are
represented. -/
theorem frd_wald_eq_iv {m : Type*} [Fintype m] [Nonempty m] (T D Y : m → ℝ)
    (h1 : ∑ i, T i ≠ 0) (h0 : ∑ i, (1 - T i) ≠ 0) :
    ((∑ i, T i * Y i) / ∑ i, T i - (∑ i, (1 - T i) * Y i) / ∑ i, (1 - T i)) /
        ((∑ i, T i * D i) / ∑ i, T i - (∑ i, (1 - T i) * D i) / ∑ i, (1 - T i)) =
      (∑ i, (T i - (Fintype.card m : ℝ)⁻¹ * ∑ i', T i') *
          (Y i - (Fintype.card m : ℝ)⁻¹ * ∑ i', Y i')) /
        (∑ i, (T i - (Fintype.card m : ℝ)⁻¹ * ∑ i', T i') *
          (D i - (Fintype.card m : ℝ)⁻¹ * ∑ i', D i')) :=
  (Hansen.InstrumentalVariables.eq_12_28 T D Y h1 h0).symm

/-! ### Asymptotic distribution by Slutsky's theorem -/

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- Hansen, p. 758: if the linearised numerator `rₙ(Aₙ − θBₙ)` (the RD estimator of the outcome
`Y − θD` scaled by `rₙ = √(nh)`, `frd_linearize`) converges in distribution to `ξ` and the
estimated jump `Bₙ = p̂ₙ(c+) − p̂ₙ(c−)` converges in probability to `Δp ≠ 0`, then the FRD
estimator `Aₙ/Bₙ` satisfies `rₙ(Aₙ/Bₙ − θ) →d ξ/Δp`. -/
theorem frd_tendstoInDistribution {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {A B : ℕ → Ω → ℝ} (hA : ∀ k, Measurable (A k))
    (hB : ∀ k, Measurable (B k)) {r : ℕ → ℝ} {θ Δ : ℝ} (hΔ : Δ ≠ 0) {ξ : Ω' → ℝ}
    (hT : TendstoInDistribution (fun k ω => r k * (A k ω - θ * B k ω)) atTop ξ (fun _ => P) P')
    (hBp : TendstoInMeasure P B atTop (fun _ => Δ)) :
    TendstoInDistribution (fun k ω => r k * (A k ω / B k ω - θ)) atTop (fun ω => ξ ω / Δ)
      (fun _ => P) P' := by
  set T : ℕ → Ω → ℝ := fun k ω => r k * (A k ω - θ * B k ω) with hTdef
  have hTm : ∀ k, Measurable (T k) := fun k =>
    measurable_const.mul ((hA k).sub (measurable_const.mul (hB k)))
  -- step 1: `T/Δ →d ξ/Δ`
  have h1 : TendstoInDistribution (fun k ω => T k ω / Δ) atTop (fun ω => ξ ω / Δ)
      (fun _ => P) P' := hT.continuous_comp (g := fun x => x / Δ) (continuous_id.div_const Δ)
  -- step 2: `T(1/B − 1/Δ) →p 0`
  have hinv : TendstoInMeasure P (fun k ω => (B k ω)⁻¹ - Δ⁻¹) atTop (fun _ => 0) := by
    have := Econometrics.Asymptotics.theorem_6_6 hBp (g := fun y => y⁻¹ - Δ⁻¹)
      ((continuousAt_inv₀ hΔ).sub continuousAt_const)
    simpa using this
  have hOp := Econometrics.Asymptotics.stochorder_isOpOne_of_tendstoInDistribution hT
  have h2 : TendstoInMeasure P (fun k ω => ((B k ω)⁻¹ - Δ⁻¹) * T k ω) atTop 0 :=
    Econometrics.Asymptotics.stochorder_isop_mul_isOpOne hinv hOp
  -- step 3: the remainder vanishes off `{B = 0}`, whose probability tends to zero
  set R : ℕ → Ω → ℝ := fun k ω => r k * (A k ω / B k ω - θ) - T k ω / B k ω with hRdef
  have hR0 : ∀ k ω, B k ω ≠ 0 → R k ω = 0 := fun k ω hb => by
    simp only [hRdef, hTdef]; field_simp; ring
  have hR : TendstoInMeasure P R atTop 0 := by
    intro ε hε
    have hB' := hBp (ENNReal.ofReal |Δ|) (by simpa using hΔ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB'
      (fun k => bot_le) fun k => measure_mono fun ω hω => ?_
    by_contra hc
    have hb : B k ω ≠ 0 := fun h0 => hc (by
      change ENNReal.ofReal |Δ| ≤ edist (B k ω) Δ
      rw [h0, edist_dist, dist_zero_left, Real.norm_eq_abs])
    have h' : ε ≤ edist (R k ω) 0 := hω
    rw [hR0 k ω hb, edist_self] at h'
    exact hε.ne' (nonpos_iff_eq_zero.1 h')
  -- combine
  have hm2 : ∀ k, AEMeasurable (fun ω => ((B k ω)⁻¹ - Δ⁻¹) * T k ω) P := fun k =>
    (((hB k).inv.sub measurable_const).mul (hTm k)).aemeasurable
  have hmR : ∀ k, AEMeasurable (R k) P := fun k =>
    ((measurable_const.mul (((hA k).div (hB k)).sub measurable_const)).sub
      ((hTm k).div (hB k))).aemeasurable
  have h3 := Econometrics.Asymptotics.eq_2_1_7
    (Econometrics.Asymptotics.eq_2_1_7 h1 h2 hm2) hR hmR
  have e : (fun k ω => r k * (A k ω / B k ω - θ)) =
      fun k ω => T k ω / Δ + ((B k ω)⁻¹ - Δ⁻¹) * T k ω + R k ω := by
    funext k ω; simp only [hRdef]; ring
  rw [e]
  exact h3

/-- Hansen, p. 758: if the limit `ξ` of the linearised numerator is `N(0, v)`, the limit `ξ/Δp`
of `rₙ(θ̂ₙ − θ)` is `N(0, v/Δp²)`. -/
theorem frd_limit_gaussian {P' : Measure Ω'} {ξ : Ω' → ℝ} (hξ : AEMeasurable ξ P') {v : NNReal}
    (hlaw : P'.map ξ = gaussianReal 0 v) (Δ : ℝ) :
    P'.map (fun ω => ξ ω / Δ) = gaussianReal 0 (v / ⟨Δ ^ 2, sq_nonneg _⟩) := by
  have e : (fun ω => ξ ω / Δ) = (· / Δ) ∘ ξ := rfl
  rw [e, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hξ, hlaw,
    gaussianReal_map_div_const, zero_div]
  rfl

/-- Hansen, p. 758: the asymptotic variance of the FRD estimator, the variance of
`(ξ_m − θξ_p)/Δp` for the joint limit `(ξ_m, ξ_p)` of the two discontinuity estimators. -/
noncomputable def frdAvar (Vmm Vmp Vpp θ Δ : ℝ) : ℝ := (Vmm - 2 * θ * Vmp + θ ^ 2 * Vpp) / Δ ^ 2

/-- Hansen, p. 758 (delta method): `var[(ξ_m − θξ_p)/Δp] = (V_mm − 2θV_mp + θ²V_pp)/Δp²`. -/
theorem frd_avar_eq {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξm ξp : Ω' → ℝ}
    (hm : MemLp ξm 2 P') (hp : MemLp ξp 2 P') (θ Δ : ℝ) :
    Var[fun ω => (ξm ω - θ * ξp ω) / Δ; P'] =
      frdAvar Var[ξm; P'] cov[ξm, ξp; P'] Var[ξp; P'] θ Δ := by
  have e : (fun ω => (ξm ω - θ * ξp ω) / Δ) = fun ω => Δ⁻¹ * (ξm ω - θ * ξp ω) := by
    funext ω; rw [div_eq_inv_mul]
  rw [e, variance_const_mul, variance_fun_sub hm (hp.const_mul θ), variance_const_mul,
    covariance_const_mul_right, frdAvar]
  field_simp

/-- Hansen, p. 758: the printed standard error `s(m̂(c+) − m̂(c−))/|p̂(c+) − p̂(c−)|`, i.e. the
asymptotic variance `V_mm/Δp²`, equals the delta-method variance exactly when
`θ(θV_pp − 2V_mp) = 0`; in particular it is valid at `θ = 0` (for the test of no effect). -/
theorem frd_se_printed_iff (Vmm Vmp Vpp θ : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    Vmm / Δ ^ 2 = frdAvar Vmm Vmp Vpp θ Δ ↔ θ * (θ * Vpp - 2 * Vmp) = 0 := by
  rw [frdAvar, div_left_inj' (pow_ne_zero 2 hΔ)]
  constructor <;> intro h <;> linear_combination -h

/-- Hansen, p. 758: the printed standard error ignores the sampling variability of
`p̂(c+) − p̂(c−)`: with `θ = 1`, `V_mp = 0`, `V_pp = 1` it understates the asymptotic variance. -/
theorem frd_se_printed_false (Vmm : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    Vmm / Δ ^ 2 < frdAvar Vmm 0 1 1 Δ := by
  rw [frdAvar, div_lt_div_iff_of_pos_right (by positivity)]
  linarith

end Hansen.RegressionDiscontinuity
