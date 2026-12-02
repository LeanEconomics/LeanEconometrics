/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.BeveridgeNelson
import HAYUnitRoots.DickeyFuller
import EMFErgodicStationary.ErgodicTheorem
import EMFErgodicStationary.LinearProcess

/-!
# Proposition 9.2 for linear I(1) processes

Hayashi, *Econometrics*, §9.2, pp. 564–572: Proposition 9.2 in the book's generality, a driftless
I(1) process `ξ_t = ξ_0 + u_1 + ⋯ + u_t` whose increments are a linear I(0) process
`u_t = ψ(L) ε_t` (Definition 9.2) with one-summable `ψ` and independent white noise `ε`.

The proof is the book's: by the Beveridge–Nelson decomposition (Proposition 9.1)
`ξ_t = ξ_0 + ψ(1)(ε_1 + ⋯ + ε_t) + (η_t − η_0)`. The stochastic trend obeys Donsker's FCLT
(`fclt_iid`); the stationary component is negligible because a stationary `L²` sequence has
`max_{t ≤ T} |η_t| = o_p(√T)` (F4's `theorem_6_15`, applied to the identically distributed
`η_t`); so `ξ/√T ⇒ λW` with `λ = ψ(1)σ` (`fclt_linearI1`), the square root of the long-run
variance `λ² = σ² ψ(1)²` of (9.2.4). The ergodic theorem (F5's `ergthm_comp`) gives
`T⁻¹ Σ (Δξ_t)² → γ₀ = Var(u_t)`. `prop_9_2_of_fclt` then gives the joint convergence
(`prop_9_2`), and the Dickey–Fuller corollaries give Review Question 9.3.2 (`review_9_3_2`).

Non-vacuity: `li1_instance`, i.i.d. standard Gaussian `ε` and the AR(1) coefficients
`ψ_j = φ^j`, `|φ| < 1`, which are one-summable with `ψ(1) = 1/(1 − φ) ≠ 0`.
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The pointwise MA(∞) series is measurable. -/
theorem li1_measurable_asFilt {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t)) (a : ℕ → ℝ)
    (t : ℤ) : Measurable (asFilt a ε t) := by
  have e : asFilt a ε t = (fun z : ℕ → ℝ => ∑' j, a j * z j) ∘
      (fun ω => fun j : ℕ => ε (t - j) ω) := rfl
  rw [e]
  exact (as_measurable_coeff a).comp (measurable_pi_iff.2 fun j => hε _)

/-- The pointwise MA(∞) series of i.i.d. white noise with absolutely summable coefficients is
square integrable (it is a.s. the mean-square limit, F5's `prop_6_1_d`). -/
theorem li1_memLp_asFilt [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {a : ℕ → ℝ} (ha : Summable fun j => |a j|) (t : ℤ) : MemLp (asFilt a ε t) 2 P := by
  have h := (prop_6_1_d hε hind hid hwn ha 0).2.2 t
  have hm := (prop_6_1_a hwn ha 0).1.1 t
  refine hm.ae_eq (h.symm.trans (ae_of_all _ fun ω => ?_))
  simp only [zero_add]

omit [MeasurableSpace Ω] in
/-- `maxNorm` is bounded by any bound of the terms. -/
theorem li1_maxNorm_le {E : Type*} [NormedAddCommGroup E] (Y : ℕ → Ω → E) (n : ℕ) (ω : Ω)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i < n, ‖Y i ω‖ ≤ c) : maxNorm Y n ω ≤ c := by
  unfold maxNorm
  have : (range n).sup (fun i => ‖Y i ω‖₊) ≤ ⟨c, hc⟩ :=
    Finset.sup_le fun i hi => by
      have := h i (mem_range.1 hi)
      exact_mod_cast this
  exact_mod_cast this

/-- If `(1/n) Σ_{k<n} v_k → L` then `(1/n) Σ_{k<n} v_{k+1} → L`. -/
theorem li1_cesaro_shift {v : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ range n, v k) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ range n, v (k + 1)) atTop (𝓝 L) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ∑ k ∈ range (n + 1), v k) atTop (𝓝 L) := by
    have := h.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have h3 : Tendsto (fun n : ℕ => v 0 * (1 / (n : ℝ))) atTop (𝓝 (v 0 * 0)) :=
    tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat
  have h4 := (h2.mul h1).sub h3
  rw [one_mul, mul_zero, sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [sum_range_succ']
  field_simp
  ring

/-- **The FCLT for linear I(1) processes** (Hayashi, (9.2.8)–(9.2.9) and p. 572): for
`ξ_t = ξ_0 + u_1 + ⋯ + u_t`, `u = ψ(L)ε` with one-summable `ψ` and i.i.d. white noise `ε`,
`σ² = E ε² > 0`, the partial-sum process `polygonal T (ξ/√T)` converges to `λ W`,
`λ = ψ(1) σ`. -/
theorem fclt_linearI1 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {ξ : ℕ → Ω → ℝ}
    (hξ0 : Measurable (ξ 0))
    (hξ : ∀ t ω, ξ t ω = ξ 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => (psiOne ψ * √(∫ ω, ε 0 ω ^ 2 ∂P)) • f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  have hint : Integrable (ε 0) P := (hwn.1.1 0).integrable one_le_two
  -- the i.i.d. innovations `e_i = ε_{i+1}`
  set e : ℕ → Ω → ℝ := fun i => ε ((i : ℤ) + 1) with he_def
  have he : RandomSample P e := ⟨fun i => hε _,
    hind.precomp (g := fun i : ℕ => (i : ℤ) + 1) fun a b h => by
      have : (a : ℤ) = b := by linarith
      exact_mod_cast this,
    fun i => (hid _).trans (hid 1).symm⟩
  have hL : MemLp (e 0) 2 P := hwn.1.1 _
  have h0 : ∫ ω, e 0 ω ∂P = 0 := hwn.2.1 _
  have hσe : ∫ ω, e 0 ω ^ 2 ∂P = ∫ ω, ε 0 ω ^ 2 ∂P :=
    ((hid _).comp (measurable_id.pow_const 2)).integral_eq
  -- the stationary component
  set η : ℤ → Ω → ℝ := asFilt (bnAlpha ψ) ε with hη
  have hηm : ∀ t, Measurable (η t) := li1_measurable_asFilt hε _
  have hηst := (prop_9_1_eta hε hst herg hint hψ).1
  set R : ℕ → Ω → ℝ := fun k ω => η k ω - η 0 ω with hR_def
  set ξ' : ℕ → Ω → ℝ := fun k ω => ξ 0 ω + psiOne ψ * ∑ i ∈ range k, e i ω + R k ω with hξ'
  have hBN : ∀ᵐ ω ∂P, ∀ k, ξ k ω = ξ' k ω := by
    filter_upwards [prop_9_1 hε hst hint hψ] with ω hω k
    rw [hξ, hω k]
    simp only [hξ', hR_def, he_def, hη]
    ring
  -- negligibility of the stationary component
  have hR : TendstoInMeasure P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * maxNorm R (T + 1) ω)
      atTop 0 := by
    set η' : ℕ → Ω → ℝ := fun n => η n with hη'
    have hidη : ∀ i, IdentDistrib (fun ω => ‖η' i ω‖) (fun ω => ‖η' 0 ω‖) P P := fun i =>
      (stat_identDistrib hηm hηst (i : ℤ)).comp measurable_norm
    have hL2 : MemLp (η 0) 2 P :=
      li1_memLp_asFilt hε hind hid hwn (exercise_9_7 hψ).1 0
    have hint2 : Integrable (fun ω => ‖η' 0 ω‖ ^ (2 : ℝ)) P := by
      have := hL2.integrable_norm_rpow (by norm_num) (by norm_num)
      simpa [hη'] using this
    have h615 := theorem_6_15 (fun i => (hηm i).norm) (r := 2) (by norm_num)
      (maxbound_asympUI_of_identDistrib hidη hint2)
    have hc := h615.comp (tendsto_add_atTop_nat 1)
    have hY0 : TendstoInMeasure P (fun (T : ℕ) ω => (√(T : ℝ))⁻¹ * |η 0 ω|) atTop 0 := by
      refine tendstoInMeasure_of_tendsto_ae (fun T => (measurable_const.mul
        (continuous_abs.measurable.comp (hηm 0))).aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)
      have h1 : Tendsto (fun T : ℕ => (√(T : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using h1.mul_const |η 0 ω|
    have hc2 : TendstoInMeasure P (fun (T : ℕ) ω => √2 * (((T + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)⁻¹) *
        maxNorm η' (T + 1) ω)) atTop 0 := by
      have h := theorem_6_6 (c := (0 : ℝ)) hc (g := fun x => √2 * x) (by fun_prop)
      simp only [mul_zero] at h
      exact h
    have hsum := stochorder_isop_add hc2 hY0
    rw [tendstoInMeasure_iff_norm] at hsum ⊢
    intro δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsum δ hδ)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    refine hω.trans ?_
    have hTp : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hsT : 0 < √(T : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hM0 : 0 ≤ maxNorm η' (T + 1) ω := by unfold maxNorm; positivity
    have hMR : maxNorm R (T + 1) ω ≤ maxNorm η' (T + 1) ω + |η 0 ω| :=
      li1_maxNorm_le R (T + 1) ω (by positivity) fun i hi => by
        simp only [hR_def, Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        exact maxbound_norm_le_maxNorm η' hi ω
    have hpow : ((T + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)⁻¹) = (√((T : ℝ) + 1))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
      push_cast
      norm_num
    have hineq : (√(T : ℝ))⁻¹ ≤ √2 * (√((T : ℝ) + 1))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (by linarith)), inv_mul_eq_div,
        div_le_iff₀ hsT, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by unfold maxNorm; positivity))]
    refine le_trans ?_ (le_abs_self _)
    rw [hpow]
    calc (√(T : ℝ))⁻¹ * maxNorm R (T + 1) ω
        ≤ (√(T : ℝ))⁻¹ * (maxNorm η' (T + 1) ω + |η 0 ω|) :=
          mul_le_mul_of_nonneg_left hMR (by positivity)
      _ = (√(T : ℝ))⁻¹ * maxNorm η' (T + 1) ω + (√(T : ℝ))⁻¹ * |η 0 ω| := by ring
      _ ≤ √2 * ((√((T : ℝ) + 1))⁻¹ * maxNorm η' (T + 1) ω) + (√(T : ℝ))⁻¹ * |η 0 ω| := by
          have := mul_le_mul_of_nonneg_right hineq hM0
          linarith
  have hRm : ∀ k, Measurable (R k) := fun k => (hηm _).sub (hηm _)
  have hF' := fclt_I1 he hL h0 (by rw [hσe]; exact hσ) (psiOne ψ) hξ0 hRm
    (ξ := ξ') (fun k ω => rfl) hR
  rw [hσe] at hF'
  refine hF'.congr (fun T => ?_) (ae_of_all _ fun _ => rfl)
  filter_upwards [hBN] with ω hω
  simp only [hω]

/-- `T⁻¹ Σ (Δξ_t)² → γ₀ = E u_0²` for a linear I(1) process (the ergodic theorem). -/
theorem li1_incrSq [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ t ω, ξ t ω = ξ 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => ∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P) := by
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  have hint : Integrable (ε 0) P := (hwn.1.1 0).integrable one_le_two
  have hψa := bn_abs_summable hψ
  obtain ⟨hust, huerg⟩ := (theorem_14_6 hε hst herg hint hψa).2
  set u : ℕ → Ω → ℝ := fun n => asFilt ψ ε n with hu
  have hum : ∀ n, Measurable (u n) := fun n => li1_measurable_asFilt hε ψ _
  have hL := li1_memLp_asFilt hε hind hid hwn hψa 0
  have herg' := ergthm_comp hum (stat_restrict (fun t => li1_measurable_asFilt hε ψ t) hust)
    (erg_restrict huerg) (f := fun x : ℝ => x ^ 2) (measurable_id.pow_const 2)
    (by simpa [hu] using hL.integrable_sq)
  have hEq : ∀ (T : ℕ) ω, incrSq T (fun k => ξ k ω) =
      (1 / (T : ℝ)) * ∑ k ∈ range T, u (k + 1) ω ^ 2 := by
    intro T ω
    simp only [incrSq]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [hξ (k + 1), hξ k, sum_range_succ]
    simp only [hu]
    push_cast
    ring
  have hae : ∀ᵐ ω ∂P, Tendsto (fun (T : ℕ) => incrSq T (fun k => ξ k ω)) atTop
      (𝓝 (∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P)) := by
    filter_upwards [herg'.1] with ω hω
    have h := li1_cesaro_shift (v := fun k => u k ω ^ 2) (L := ∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P)
      (by simpa [sampleMean, hu] using hω)
    exact h.congr fun T => (hEq T ω).symm
  refine tendstoInMeasure_of_tendsto_ae (fun T => ?_) hae
  have hm : Measurable fun ω => (1 / (T : ℝ)) * ∑ k ∈ range T, u (k + 1) ω ^ 2 :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ => (hum _).pow_const 2)
  have e : (fun ω => incrSq T (fun k => ξ k ω)) =
      fun ω => (1 / (T : ℝ)) * ∑ k ∈ range T, u (k + 1) ω ^ 2 := funext (hEq T)
  rw [e]
  exact hm.aestronglyMeasurable


/-- **Proposition 9.2** (Hayashi, p. 570), in the book's generality: let `ξ` be driftless I(1),
`ξ_t = ξ_0 + u_1 + ⋯ + u_t` with `u = ψ(L)ε` a zero-mean linear I(0) process (Definition 9.2:
one-summable `ψ`, i.i.d. white noise `ε` with `σ² > 0`; `ψ(1) ≠ 0` is not needed for the
convergence) and any measurable initial value. Then the statistics (a)–(f) converge jointly in
distribution to the functionals of Proposition 9.2 with `λ = ψ(1) σ` (so `λ² = σ²ψ(1)²`, the
long-run variance (9.2.4)) and `γ₀ = E u_t² = Var(Δξ_t)`. -/
theorem prop_9_2 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) {ξ : ℕ → Ω → ℝ}
    (hξ0 : Measurable (ξ 0))
    (hξ : ∀ t ω, ξ t ω = ξ 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => prop92Stats T (fun k => ξ k ω)) atTop
      (prop92Limit (psiOne ψ * √(∫ ω, ε 0 ω ^ 2 ∂P)) (∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P))
      (fun _ => P) wienerMeasure := by
  have hξm : ∀ k, Measurable (ξ k) := fun k => by
    have e : ξ k = fun ω => ξ 0 ω + ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω := funext (hξ k)
    rw [e]
    exact hξ0.add (Finset.measurable_sum _ fun s _ => li1_measurable_asFilt hε ψ _)
  exact prop_9_2_of_fclt hξm _ _ (fclt_linearI1 hε hind hid hwn hσ hψ hξ0 hξ)
    (li1_incrSq hε hind hid hwn hψ hξ)

/-- Hayashi, **Review Question 9.3.2** (p. 583): in the AR(1) regression without intercept,
for a general driftless I(1) process with linear I(0) increments (`ψ(1) ≠ 0`),
`T(ρ̂ − 1) ⇒ ½(W(1)² − γ₀/λ²)/∫₀¹ W²`, `λ² = σ²ψ(1)²`, `γ₀ = Var(Δy_t)`. -/
theorem review_9_3_2 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ψ : ℕ → ℝ} (hψ : IsOneSummable ψ) (hψ1 : psiOne ψ ≠ 0)
    {y : ℕ → Ω → ℝ} (hy0 : Measurable (y 0))
    (hy : ∀ t ω, y t ω = y 0 ω + ∑ s ∈ range t, asFilt ψ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) * (dfRho T (fun k => y k ω) - 1)) atTop
      (fun f => (1 / 2 * (f 1 ^ 2 - (∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P) /
        (psiOne ψ * √(∫ ω, ε 0 ω ^ 2 ∂P)) ^ 2)) / wSqInt f) (fun _ => P) wienerMeasure := by
  have hym : ∀ k, Measurable (y k) := fun k => by
    have e : y k = fun ω => y 0 ω + ∑ s ∈ range k, asFilt ψ ε ((s : ℤ) + 1) ω := funext (hy k)
    rw [e]
    exact hy0.add (Finset.measurable_sum _ fun s _ => li1_measurable_asFilt hε ψ _)
  exact df_rho_of_fclt hym (mul_ne_zero hψ1 (Real.sqrt_pos.2 hσ).ne') _
    (fclt_linearI1 hε hind hid hwn hσ hψ hy0 hy) (li1_incrSq hε hind hid hwn hψ hy)

/-- **Non-vacuity of Definition 9.2 and Proposition 9.2**: i.i.d. standard Gaussian `ε_t`,
`t ∈ ℤ` (coordinates under `⊗ N(0,1)`), and the AR(1) coefficients `ψ_j = φ^j`, `|φ| < 1`,
satisfy every hypothesis: white noise with `σ² = 1`, one-summable `ψ`, `ψ(1) = 1/(1 − φ) ≠ 0`
(the I(0) process `u_t = φ u_{t−1} + ε_t`). -/
theorem li1_instance {φ : ℝ} (hφ : |φ| < 1) :
    (∀ t, Measurable fun ω : ℤ → ℝ => ω t) ∧
      iIndepFun (fun (t : ℤ) (ω : ℤ → ℝ) => ω t)
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1) ∧
      (∀ t, IdentDistrib (fun ω : ℤ → ℝ => ω t) (fun ω : ℤ → ℝ => ω 0)
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)) ∧
      IsWhiteNoise (Measure.infinitePi fun _ : ℤ => gaussianReal 0 1)
        (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) ∧
      ∫ ω, (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) 0 ω ^ 2
        ∂(Measure.infinitePi fun _ : ℤ => gaussianReal 0 1) = 1 ∧
      IsOneSummable (fun j => φ ^ j) ∧ psiOne (fun j => φ ^ j) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := as_gaussian_iid
  refine ⟨h1, h2, h3, as_gaussian_whiteNoise.1, ?_, ?_, ?_⟩
  · have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℤ => gaussianReal 0 1) 0
    have e : ∫ ω, (fun (t : ℤ) (ω : ℤ → ℝ) => ω t) 0 ω ^ 2
        ∂(Measure.infinitePi fun _ : ℤ => gaussianReal 0 1) =
        ∫ x, x ^ 2 ∂(gaussianReal 0 1) := by
      conv_rhs => rw [← hmap]
      rw [integral_map (measurable_pi_apply 0).aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) _)]
    rw [e]
    have hv := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id)
      aemeasurable_id (by simp [integral_id_gaussianReal])
    rw [variance_id_gaussianReal] at hv
    simpa using hv.symm
  · unfold IsOneSummable
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := |φ|) (by simpa using hφ)
    refine h.congr fun j => ?_
    rw [pow_one, abs_pow]
  · rw [(review_9_2_1_ar1 hφ).1]
    have : 1 - φ ≠ 0 := by linarith [le_abs_self φ]
    exact one_div_ne_zero this

end Hayashi.UnitRoots
