/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANTimeSeries.MixingErgodic
import EMFErgodicStationary.Gordin

/-!
# The CLT for mixing processes (Hansen §14.13, pp. 459–460, 504–505)

Bruce E. Hansen, *Econometrics* (2022), §14.13.

* p. 460: `Σ_ℓ |γ(ℓ)| ≤ 8 (E|u|^r)^{2/r} Σ_ℓ α(ℓ)^{1−2/r}`, so the long-run variance (14.17)
  converges when `E|u|^r < ∞` and `Σ α(ℓ)^{1−2/r} < ∞` (`eq_14_17_bound`, `eq_14_17`), with
  Davydov's inequality (Theorem 14.13.2) for `X = u_0`, `Z = u_ℓ`.
* **Theorem 14.15** (`theorem_14_15`), proved through Gordin's CLT (F5 `gordin_clt`): the
  mean-square form of Theorem 14.13.3 (`mix_condExp_L2`) gives
  `‖E(u_0 | u_{−j}, u_{−j−1}, …)‖₂ ≤ 8‖u‖_r α(j)^{1/2−1/r}`, hence Gordin's conditions, and a
  strictly stationary strong mixing process is ergodic (`mix_ergodic`).

**Departure (corrections).** Theorem 14.15 is proved for scalar `u_t` under
`Σ_ℓ α(ℓ)^{1/2−1/r} < ∞` instead of Hansen's `Σ_ℓ α(ℓ)^{1−2/r} < ∞` (Ibragimov's condition).
Since `α(ℓ)^{1/2−1/r} = (α(ℓ)^{1−2/r})^{1/2} ≥ α(ℓ)^{1−2/r}`, the condition used is stronger.
Hansen's own proof (pp. 504–505) does not close the gap: the step "`var[e_t] < ∞`" compares
`E|n^{−1/2}Σ e_t|` with the truncated `E|n^{−1/2}Σ e_{Bt}|`, and no inequality between the two is
given. The convergence of (14.17) itself is proved under Hansen's condition (`eq_14_17`).
-/

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
  Econometrics.Asymptotics
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For a strictly stationary process, `‖u_t‖_r = ‖u_0‖_r`. -/
theorem mix_norm_stationary {u : ℤ → Ω → ℝ} (hu : ∀ t, Measurable (u t))
    (hst : IsStrictlyStationary P u) (r : ℝ) (t : ℤ) : mixNorm P (u t) r = mixNorm P (u 0) r := by
  unfold mixNorm
  congr 1
  have h := (stat_identDistrib hu hst t).comp
    (show Measurable fun x : ℝ => |x| ^ r from
      (continuous_abs.measurable).pow_const r)
  exact h.integral_eq

/-- Hansen, p. 460: for a strictly stationary process with `E|u|^r < ∞`, `r > 2`,
`|γ(ℓ)| ≤ 8 (E|u|^r)^{2/r} α(ℓ)^{1−2/r}` (Theorem 14.13.2 with `X = u_0`, `Z = u_ℓ`). -/
theorem eq_14_17_bound {u : ℤ → Ω → ℝ} (hu : ∀ t, Measurable (u t))
    (hst : IsStrictlyStationary P u) {r : ℝ} (hr : 2 < r)
    (hur : MemLp (u 0) (ENNReal.ofReal r) P) (ℓ : ℕ) :
    |autocov P u ℓ| ≤ 8 * mixNorm P (u 0) r ^ 2 * alphaMix P u ℓ ^ (1 - 2 / r) := by
  have hurℓ : MemLp (u ℓ) (ENNReal.ofReal r) P :=
    (stat_identDistrib hu hst (ℓ : ℤ)).memLp_iff.2 hur
  have h2 : ∀ t : ℤ, MemLp (u t) 2 P := fun t => by
    have := ((stat_identDistrib hu hst t).memLp_iff.2 hur).mono_exponent
      (ENNReal.ofReal_le_ofReal hr.le)
    simpa using this
  have hrq : 1 / r + 1 / r < 1 := by
    have : 1 / r < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hD := mix_cov_Lr_Lq (mix_pastSigma_le hu _) (mix_futSigma_le hu (ℓ : ℤ))
    (mix_alphaMix_nonneg u ℓ) (mix_isAlphaBound_alphaMix ℓ (ℓ : ℤ))
    (mix_measurable_past (X := u) (le_of_eq (by ring : (0 : ℤ) = ℓ - ℓ)))
    (mix_measurable_fut (X := u) (le_refl (ℓ : ℤ))) (by linarith) (by linarith) hrq
    (by simpa using hur) hurℓ
  have e : autocov P u ℓ = mixCov P (u 0) (u ℓ) := by
    rw [autocov, covariance_comm, covariance_eq_sub (h2 0) (h2 ℓ)]
    rfl
  rw [e, mix_norm_stationary hu hst r ℓ,
    show 1 - 1 / r - 1 / r = 1 - 2 / r by ring] at *
  calc |mixCov P (u 0) (u ℓ)| ≤ _ := hD
    _ = 8 * mixNorm P (u 0) r ^ 2 * alphaMix P u ℓ ^ (1 - 2 / r) := by ring

/-- Hansen, (14.17), p. 460: under `E|u|^r < ∞` (`r > 2`) and `Σ_ℓ α(ℓ)^{1−2/r} < ∞` the
autocovariances are absolutely summable, so the long-run variance `Ω = Σ_ℓ γ(ℓ)` converges. -/
theorem eq_14_17 {u : ℤ → Ω → ℝ} (hu : ∀ t, Measurable (u t))
    (hst : IsStrictlyStationary P u) {r : ℝ} (hr : 2 < r)
    (hur : MemLp (u 0) (ENNReal.ofReal r) P)
    (hsum : Summable fun ℓ : ℕ => alphaMix P u ℓ ^ (1 - 2 / r)) :
    Summable fun j : ℤ => |autocov P u j| := by
  have hL : MemLp (u 0) 2 P := by
    have := hur.mono_exponent (ENNReal.ofReal_le_ofReal hr.le)
    simpa using this
  have hcov := covstat_of_stationary hu hst hL
  have hnat : Summable fun ℓ : ℕ => |autocov P u ℓ| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (eq_14_17_bound hu hst hr hur)
      (hsum.mul_left _)
  refine Summable.of_nat_of_neg hnat ?_
  refine hnat.congr fun ℓ => ?_
  rw [eq_2_2_2 hcov]

omit mΩ in
/-- The past information set of Gordin's CLT is inside Hansen's `ℱ_{−∞}^t`. -/
theorem mix_gordinInfo_le {u : ℤ → Ω → ℝ} (t : ℤ) : gordinInfo u t ≤ pastSigma u t := by
  let _ : MeasurableSpace Ω := pastSigma u t
  have hm : Measurable fun ω => pastPath (procPath u ω) t :=
    measurable_pi_iff.2 fun j => mix_measurable_past (by omega)
  exact hm.comap_le

/-- Summable `α(ℓ)^e` with `e > 0` gives strong mixing. -/
theorem mix_strongMixing_of_summable {E : Type*} [MeasurableSpace E] {X : ℤ → Ω → E} {e : ℝ}
    (he : 0 < e) (hsum : Summable fun ℓ : ℕ => alphaMix P X ℓ ^ e) : IsStrongMixing P X := by
  have h0 := hsum.tendsto_atTop_zero
  have h1 : Tendsto (fun ℓ : ℕ => (alphaMix P X ℓ ^ e) ^ e⁻¹) atTop (𝓝 ((0 : ℝ) ^ e⁻¹)) :=
    ((Real.continuousAt_rpow_const 0 e⁻¹ (Or.inr (inv_nonneg.2 he.le))).tendsto).comp h0
  rw [Real.zero_rpow (inv_ne_zero he.ne')] at h1
  refine h1.congr fun ℓ => ?_
  exact Real.rpow_rpow_inv (mix_alphaMix_nonneg X ℓ) he.ne'

/-- The mean-square mixing bound on Gordin's projections:
`(E[E(u_0 | u_{−j}, …)²])^{1/2} ≤ 8‖u_0‖_r α(j)^{1/2−1/r}`. -/
theorem mix_gordin_bound {u : ℤ → Ω → ℝ} (hu : ∀ t, Measurable (u t))
    (hmean : ∫ ω, u 0 ω ∂P = 0) {r : ℝ} (hr : 2 < r) (hur : MemLp (u 0) (ENNReal.ofReal r) P)
    (j : ℕ) :
    √(∫ ω, (P[u 0 | gordinInfo u (-j)]) ω ^ 2 ∂P) ≤
      8 * mixNorm P (u 0) r * alphaMix P u j ^ (1 / 2 - 1 / r) := by
  have hα : IsAlphaBound P (gordinInfo u (-j)) (futSigma u 0) (alphaMix P u j) := by
    have h := mix_isAlphaBound_alphaMix (P := P) (X := u) j 0
    rw [zero_sub] at h
    exact mix_isAlphaBound_mono h (mix_gordinInfo_le _) le_rfl le_rfl
  exact mix_condExp_L2 (gordin_info_le hu _) (mix_futSigma_le hu 0) (mix_alphaMix_nonneg u j)
    hα (mix_measurable_fut le_rfl) hmean hr hur

omit [IsProbabilityMeasure P] in
/-- `√(E(f − g)²) ≤ 2√(E f²) + 2√(E g²)` for square-integrable `f`, `g`. -/
theorem mix_sqrt_sub_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    √(∫ ω, (f ω - g ω) ^ 2 ∂P) ≤ 2 * √(∫ ω, f ω ^ 2 ∂P) + 2 * √(∫ ω, g ω ^ 2 ∂P) := by
  have hf2 := hf.integrable_sq
  have hg2 := hg.integrable_sq
  have hA : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ ω, g ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have h1 : ∫ ω, (f ω - g ω) ^ 2 ∂P ≤ 2 * ∫ ω, f ω ^ 2 ∂P + 2 * ∫ ω, g ω ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hf2.const_mul 2)
      (hg2.const_mul 2)]
    refine integral_mono ((hf.sub hg).integrable_sq) ((hf2.const_mul 2).add (hg2.const_mul 2))
      fun ω => ?_
    nlinarith [sq_nonneg (f ω + g ω)]
  rw [Real.sqrt_le_left (by positivity)]
  have ha := Real.sq_sqrt hA
  have hb := Real.sq_sqrt hB
  nlinarith [Real.sqrt_nonneg (∫ ω, f ω ^ 2 ∂P), Real.sqrt_nonneg (∫ ω, g ω ^ 2 ∂P),
    mul_nonneg (Real.sqrt_nonneg (∫ ω, f ω ^ 2 ∂P)) (Real.sqrt_nonneg (∫ ω, g ω ^ 2 ∂P))]

/-- Hansen, **Theorem 14.15** (p. 460), scalar case, with the summability condition
`Σ_ℓ α(ℓ)^{1/2−1/r} < ∞` (see the module docstring): if `u_t` is strictly stationary,
`E u_t = 0`, `E|u_t|^r < ∞` for some `r > 2`, then `Ω = Σ_ℓ γ(ℓ)` is absolutely convergent and
`S_n = n^{−1/2} Σ_{t<n} u_t →d N(0, Ω)`. -/
theorem theorem_14_15 {u : ℤ → Ω → ℝ} (hu : ∀ t, Measurable (u t))
    (hst : IsStrictlyStationary P u) (hmean : ∫ ω, u 0 ω ∂P = 0) {r : ℝ} (hr : 2 < r)
    (hur : MemLp (u 0) (ENNReal.ofReal r) P)
    (hsum : Summable fun ℓ : ℕ => alphaMix P u ℓ ^ (1 / 2 - 1 / r))
    {Ω' : Type*} [MeasurableSpace Ω'] {Q' : Measure Ω'} [IsProbabilityMeasure Q'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (∑' j : ℤ, autocov P u j).toNNReal) Q') :
    Summable (fun j : ℤ => |autocov P u j|) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * sampleMean (fun (k : ℕ) => u k) n ω)
        atTop Z (fun _ => P) Q' := by
  have he : 0 < 1 / 2 - 1 / r := by
    have : 1 / r < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have herg : IsErgodicProc P u := mix_ergodic hu hst (mix_strongMixing_of_summable he hsum)
  have hL : MemLp (u 0) 2 P := by
    have := hur.mono_exponent (ENNReal.ofReal_le_ofReal hr.le)
    simpa using this
  set K := mixNorm P (u 0) r with hK
  have hK0 : 0 ≤ K := mix_norm_nonneg P (u 0) r
  have hbd := mix_gordin_bound hu hmean hr hur
  -- Gordin's condition (b)
  have hb : Tendsto (fun j : ℕ => ∫ ω, (P[u 0 | gordinInfo u (-j)]) ω ^ 2 ∂P) atTop (𝓝 0) := by
    have hα0 : Tendsto (fun j : ℕ => (8 * K * alphaMix P u j ^ (1 / 2 - 1 / r)) ^ 2) atTop
        (𝓝 ((8 * K * 0) ^ 2)) :=
      ((hsum.tendsto_atTop_zero.const_mul (8 * K)).pow 2)
    rw [mul_zero, zero_pow two_ne_zero] at hα0
    refine squeeze_zero (fun j => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) hα0
    have h1 := hbd j
    have h0 : 0 ≤ ∫ ω, (P[u 0 | gordinInfo u (-j)]) ω ^ 2 ∂P :=
      integral_nonneg fun _ => sq_nonneg _
    calc ∫ ω, (P[u 0 | gordinInfo u (-j)]) ω ^ 2 ∂P =
        √(∫ ω, (P[u 0 | gordinInfo u (-j)]) ω ^ 2 ∂P) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  -- Gordin's condition (c)
  have hc : Summable fun j : ℕ => √(∫ ω, (P[u 0 | gordinInfo u (-j)] ω -
      P[u 0 | gordinInfo u (-j - 1)] ω) ^ 2 ∂P) := by
    have hmaj : Summable fun j : ℕ => 2 * (8 * K * alphaMix P u j ^ (1 / 2 - 1 / r)) +
        2 * (8 * K * alphaMix P u (j + 1) ^ (1 / 2 - 1 / r)) :=
      ((hsum.mul_left (8 * K)).mul_left 2).add
        ((((summable_nat_add_iff 1).2 hsum).mul_left (8 * K)).mul_left 2)
    refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun j => ?_) hmaj
    have e : (-(j : ℤ) - 1) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    refine (mix_sqrt_sub_le (MemLp.condExp (by norm_num) hL)
      (MemLp.condExp (by norm_num) hL)).trans ?_
    gcongr
    · exact hbd j
    · exact hbd (j + 1)
  have h := prop_6_10 hu hst herg hL hb hc hZ
  exact ⟨h.2.1, h.2.2⟩

end Hansen.TimeSeries
