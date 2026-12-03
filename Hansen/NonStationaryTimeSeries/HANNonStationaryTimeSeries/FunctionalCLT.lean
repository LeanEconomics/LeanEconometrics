/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.PartialSums
import HANNonStationaryTimeSeries.BeveridgeNelson
import HAYUnitRoots.LinearI1
import EMFErgodicStationary.VectorGordin

/-!
# The functional CLT for unit-root processes

Hansen, *Econometrics*, §16.4, pp. 553–554: Theorem 16.3 (FCLT for a unit-root process whose
differences are a linear process in a martingale difference sequence), Theorem 16.4 (mixing) and
the decomposition `Ω = Σ + Λ + Λ'` of the long-run variance.

The proof is Hansen's: by Theorem 16.2, `Y_t = Θ(1)S_t + U_t + V_0`; the random walk part obeys
Theorem 16.1 (`theorem_16_1`), and `n^{−1/2} max_{t ≤ n} |U_t + V_0| = o_p(1)` because `U_t` is
strictly stationary with a finite variance (Hansen's use of Theorem 6.15, F4's `theorem_6_15`;
`fclt_remainder`). The finite variance of `U_t = Θ*(L)e_t` is Hansen's bound on p. 553,
`‖U_t‖₂ ≤ ‖e_0‖₂ Σ_j |Θ*_j|` (`fclt_eLpNorm_asFilt_le`, Minkowski and Fatou).

* `theorem_16_3` (scalar; MDS innovations, Hansen's (16.1)); `theorem_16_3_iid` (i.i.d.
  innovations, Hayashi's `fclt_linearI1`).
* `eq_16_5`: `Ω = Σ + Λ + Λ'` (F5's (6.5.6), `eq_6_5_6`).
* Theorem 16.4 (FCLT under mixing, cited by Hansen to Davidson 1994) is not formalised.
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### Moments of the transitory component -/

/-- Hansen, p. 553: for a strictly stationary `e` with `E e_0² < ∞` and `Σ|a_j| < ∞`, the linear
process `U_t = Σ_j a_j e_{t−j}` has `‖U_t‖₂ ≤ (Σ_j |a_j|) ‖e_0‖₂` (Minkowski for the partial sums
and Fatou's lemma along the almost sure limit). -/
theorem fclt_eLpNorm_asFilt_le [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ}
    (hε : ∀ t, Measurable (ε t)) (hst : IsStrictlyStationary P ε) (hL : MemLp (ε 0) 2 P)
    {a : ℕ → ℝ} (ha : Summable fun j => |a j|) (t : ℤ) :
    eLpNorm (asFilt a ε t) 2 P ≤ ENNReal.ofReal (∑' j, |a j|) * eLpNorm (ε 0) 2 P := by
  have hint : Integrable (ε 0) P := hL.integrable one_le_two
  have hs := (theorem_14_3 hε hst hint ha).1 t
  have hid : ∀ s, IdentDistrib (ε s) (ε 0) P P := stat_identDistrib hε hst
  set f : ℕ → Ω → ℝ := fun n ω => ∑ j ∈ range n, a j * ε (t - j) ω with hf
  have hfm : ∀ n, AEStronglyMeasurable (f n) P := fun n =>
    (Finset.measurable_sum _ fun j _ => (hε _).const_mul _).aestronglyMeasurable
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (asFilt a ε t ω)) := by
    filter_upwards [hs] with ω hω
    exact hω.of_abs.hasSum.tendsto_sum_nat
  have hbound : ∀ n, eLpNorm (f n) 2 P ≤ ENNReal.ofReal (∑' j, |a j|) * eLpNorm (ε 0) 2 P := by
    intro n
    have h1 : eLpNorm (f n) 2 P ≤ ∑ j ∈ range n, eLpNorm (fun ω => a j * ε (t - j) ω) 2 P := by
      have := eLpNorm_sum_le (f := fun j ω => a j * ε (t - j) ω) (s := range n) (μ := P)
        (p := 2) (by norm_num)
      convert this using 2
      funext ω
      simp [hf, Finset.sum_apply]
    have h2 : ∀ j, eLpNorm (fun ω => a j * ε (t - j) ω) 2 P =
        ENNReal.ofReal |a j| * eLpNorm (ε 0) 2 P := by
      intro j
      rw [show (fun ω => a j * ε (t - j) ω) = a j • ε (t - j) from rfl, eLpNorm_const_smul,
        (hid _).eLpNorm_eq, Real.enorm_eq_ofReal_abs]
    refine h1.trans ?_
    simp only [h2, ← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
    exact ENNReal.ofReal_le_ofReal (ha.sum_le_tsum _ fun j _ => abs_nonneg _)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hfm _
    (li1_measurable_asFilt hε a t).aestronglyMeasurable hlim).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall hbound)

/-- The transitory component `U_t = Σ_j a_j e_{t−j}` of a strictly stationary square-integrable
`e` with absolutely summable `a` is square integrable (Hansen, p. 553). -/
theorem fclt_memLp_asFilt [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ}
    (hε : ∀ t, Measurable (ε t)) (hst : IsStrictlyStationary P ε) (hL : MemLp (ε 0) 2 P)
    {a : ℕ → ℝ} (ha : Summable fun j => |a j|) (t : ℤ) : MemLp (asFilt a ε t) 2 P := by
  exact lt_of_le_of_lt (fclt_eLpNorm_asFilt_le hε hst hL ha t)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL)

omit mΩ in
/-- `(1/√n) ≤ √2 (1/√(n+1))` for `n ≥ 1`. -/
theorem fclt_inv_sqrt_le {n : ℕ} (hn : 1 ≤ n) :
    (√(n : ℝ))⁻¹ ≤ √2 * (√((n : ℝ) + 1))⁻¹ := by
  have hnp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsT : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (by linarith)), inv_mul_eq_div,
    div_le_iff₀ hsT, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The remainder of Theorem 16.3: for a strictly stationary `U` with `E U_0² < ∞` and any
measurable `Y_0`, `n^{−1/2} max_{k ≤ n} |U_k + Y_0 − U_0| →p 0`. -/
theorem fclt_remainder [IsProbabilityMeasure P] {U : ℤ → Ω → ℝ} (hU : ∀ t, Measurable (U t))
    (hst : IsStrictlyStationary P U) (hL : MemLp (U 0) 2 P) {Y0 : Ω → ℝ} (hY0 : Measurable Y0) :
    TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      maxNorm (fun (k : ℕ) ω => U k ω + (Y0 ω - U 0 ω)) (n + 1) ω) atTop 0 := by
  set U' : ℕ → Ω → ℝ := fun k => U k with hU'
  have hid : ∀ k, IdentDistrib (U' k) (U' 0) P P := fun k => stat_identDistrib hU hst (k : ℤ)
  have hmax := psp_max_jump (fun k => hU k) hid hL
  have hmax1 := hmax.comp (tendsto_add_atTop_nat 1)
  have hc : TendstoInMeasure P (fun (n : ℕ) ω => √2 * ((√(((n + 1 : ℕ) : ℝ)))⁻¹ *
      maxNorm U' (n + 1) ω)) atTop 0 := by
    have h := theorem_6_6 (c := (0 : ℝ)) hmax1 (g := fun x => √2 * x) (by fun_prop)
    simp only [mul_zero] at h
    exact h
  have hY : TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * |Y0 ω - U 0 ω|) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (measurable_const.mul
      (continuous_abs.measurable.comp (hY0.sub (hU 0)))).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h1.mul_const |Y0 ω - U 0 ω|
  have hsum := stochorder_isop_add hc hY
  rw [tendstoInMeasure_iff_norm] at hsum ⊢
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsum δ hδ)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
  refine hω.trans ?_
  have hM0 : 0 ≤ maxNorm U' (n + 1) ω := by unfold maxNorm; positivity
  have hMR : maxNorm (fun (k : ℕ) ω => U k ω + (Y0 ω - U 0 ω)) (n + 1) ω ≤
      maxNorm U' (n + 1) ω + |Y0 ω - U 0 ω| :=
    li1_maxNorm_le _ (n + 1) ω (by positivity) fun i hi => by
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [← Real.norm_eq_abs]
      exact maxbound_norm_le_maxNorm U' hi ω
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by unfold maxNorm; positivity))]
  refine le_trans ?_ (le_abs_self _)
  have hineq := fclt_inv_sqrt_le hn
  push_cast
  calc (√(n : ℝ))⁻¹ * maxNorm (fun (k : ℕ) ω => U k ω + (Y0 ω - U 0 ω)) (n + 1) ω
      ≤ (√(n : ℝ))⁻¹ * (maxNorm U' (n + 1) ω + |Y0 ω - U 0 ω|) :=
        mul_le_mul_of_nonneg_left hMR (by positivity)
    _ = (√(n : ℝ))⁻¹ * maxNorm U' (n + 1) ω + (√(n : ℝ))⁻¹ * |Y0 ω - U 0 ω| := by ring
    _ ≤ √2 * ((√((n : ℝ) + 1))⁻¹ * maxNorm U' (n + 1) ω) + (√(n : ℝ))⁻¹ * |Y0 ω - U 0 ω| := by
        have := mul_le_mul_of_nonneg_right hineq hM0
        linarith

/-! ### Theorem 16.3 -/

/-- The innovations `e_i = ε_{i+1}`, `i ∈ ℕ`, of a strictly stationary ergodic `ℤ`-indexed
process are strictly stationary and ergodic. -/
theorem fclt_shift_stat_erg [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) :
    IsStrictlyStationary P (fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω) ∧
      IsErgodicProc P (fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω) := by
  have hst' := stat_restrict hε hst
  have herg' := erg_restrict herg
  have hφ : Measurable fun x : ℕ → ℝ => x 1 := measurable_pi_apply 1
  have e : (fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω) =
      fun t ω => (fun x : ℕ → ℝ => x 1) (tshift t (procPath (fun (n : ℕ) => ε n) ω)) := by
    funext i ω
    simp
  rw [e]
  exact ⟨stat_comp_future (fun n => hε n) hst' hφ, erg_comp_future herg' hφ⟩

/-- Hansen, **Theorem 16.3** (p. 554), scalar case: let `ΔY_t = Θ(L)e_t` with Hansen's (16.1)
(`IsBNSummable`), where `e_t` is strictly stationary and ergodic with `σ² = E e_t² ∈ (0, ∞)` and
`(e_t, ℱ_t)` is a martingale difference sequence. Then, as a function over `r ∈ [0,1]`,
`Z_n(r) = n^{−1/2} Y_{⌊nr⌋}` (its polygonal version) converges in distribution to `B = ωW`, a
Brownian motion with the long-run variance `ω² = Θ(1)²σ²`. The initial value `Y_0` is
arbitrary. -/
theorem theorem_16_3 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hL : MemLp (ε 0) 2 P)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {ℱ : Filtration ℕ mΩ}
    (hmds : IsMDS P ℱ (fun (i : ℕ) ω => ε ((i : ℤ) + 1) ω)) {θ : ℕ → ℝ} (hθ : IsBNSummable θ)
    {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ t ω, Y t ω = Y 0 ω + ∑ s ∈ range t, asFilt θ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => (psiOne θ * √(∫ ω, ε 0 ω ^ 2 ∂P)) • f) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set e : ℕ → Ω → ℝ := fun i ω => ε ((i : ℤ) + 1) ω with he
  obtain ⟨hste, herge⟩ := fclt_shift_stat_erg hε hst herg
  have hide : IdentDistrib (e 0) (ε 0) P P := stat_identDistrib hε hst _
  have hLe : MemLp (e 0) 2 P := hide.memLp_iff.2 hL
  have hσe : ∫ ω, e 0 ω ^ 2 ∂P = ∫ ω, ε 0 ω ^ 2 ∂P :=
    (hide.comp (measurable_id.pow_const 2)).integral_eq
  have hF := (theorem_16_1 hmds hste herge hLe (by rw [hσe]; exact hσ)).continuous_comp
    (g := fun f : C(unitInterval, ℝ) => psiOne θ • f) (continuous_const_smul _)
  rw [hσe] at hF
  -- the stationary component
  set U : ℤ → Ω → ℝ := asFilt (bnAlpha θ) ε with hU
  have hUm : ∀ t, Measurable (U t) := li1_measurable_asFilt hε _
  have hint : Integrable (ε 0) P := hL.integrable one_le_two
  obtain ⟨-, hBN, hUst⟩ := theorem_16_2 hε hst hint hθ hY
  have hUL : MemLp (U 0) 2 P := fclt_memLp_asFilt hε hst hL hθ.2 0
  have hR := fclt_remainder hUm hUst hUL hY0
  have hs : ∀ k, Measurable fun ω => psiOne θ * ∑ i ∈ range k, e i ω := fun k =>
    measurable_const.mul (Finset.measurable_sum _ fun i _ => hε _)
  have hF' : TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => (psiOne θ * ∑ i ∈ range k, e i ω) / √(n : ℝ))) atTop
      (fun f => (psiOne θ * √(∫ ω, ε 0 ω ^ 2 ∂P)) • f) (fun _ => P) wienerMeasure := by
    refine hF.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_of_all _ fun f => ?_)
    · simp only [Function.comp_apply]
      rw [← polygonal_smul]
      congr 1
      funext k
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Function.comp_apply, smul_smul]
  have hG := psp_fclt_add hs (fun k => (hUm k).add (hY0.sub (hUm 0))) hF' hR
  refine hG.congr (fun n => ?_) (ae_of_all _ fun _ => rfl)
  filter_upwards [hBN] with ω hω
  congr 1
  funext k
  rw [hω k]
  simp only [he, hU, Pi.add_apply, Pi.sub_apply]
  ring

/-- Hansen, **Theorem 16.3** (p. 554) with i.i.d. innovations and Hayashi's one-summability:
Hayashi's FCLT for linear I(1) processes (`fclt_linearI1`). -/
theorem theorem_16_3_iid [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) {θ : ℕ → ℝ} (hθ : IsOneSummable θ) {Y : ℕ → Ω → ℝ}
    (hY0 : Measurable (Y 0))
    (hY : ∀ t ω, Y t ω = Y 0 ω + ∑ s ∈ range t, asFilt θ ε ((s : ℤ) + 1) ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => (psiOne θ * √(∫ ω, ε 0 ω ^ 2 ∂P)) • f) (fun _ => P) wienerMeasure :=
  fclt_linearI1 hε hind hid hwn hσ hθ hY0 hY

/-! ### The long-run variance -/

/-- Hansen, (16.5) and p. 554: the long-run covariance matrix decomposes as
`Ω = Σ + Λ + Λ'` with `Σ = Γ(0) = var[ΔY_t]` and `Λ = Σ_{ℓ ≥ 1} E[ΔY_t ΔY_{t−ℓ}'] = Σ_{ℓ≥1} Γ(ℓ)`
(F5's (6.5.6), `eq_6_5_6`), entrywise. -/
theorem eq_16_5 {ι : Type*} [Fintype ι] {x : ℤ → Ω → EuclideanSpace ℝ ι}
    (h : IsCovStationaryVec P x) (hs : ∀ a b, Summable fun j : ℤ => autocovMat P x j a b)
    (a b : ι) :
    ∑' j : ℤ, autocovMat P x j a b = autocovMat P x 0 a b +
      ∑' l : ℕ, autocovMat P x ((l : ℤ) + 1) a b + ∑' l : ℕ, autocovMat P x ((l : ℤ) + 1) b a := by
  have h1 : ∀ a b, Summable fun l : ℕ => autocovMat P x ((l : ℤ) + 1) a b := fun a b =>
    (hs a b).comp_injective fun m n hmn => by simpa using hmn
  rw [eq_6_5_6 h hs a b, add_assoc, ← Summable.tsum_add (h1 a b) (h1 b a)]
  simp only [Matrix.transpose_apply]

end Hansen.NonStationaryTimeSeries
