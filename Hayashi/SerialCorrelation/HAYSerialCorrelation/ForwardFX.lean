/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.Gordin
import EMFErgodicStationary.ErgodicTheorem
import HAYLargeSampleTheory.Testing

/-!
# Forward exchange rates as optimal predictors: the forecast-error algebra

Hayashi, *Econometrics* (2000), §6.8, pp. 418–428 (data, tables and figures are not
formalised). The forecast error `ε_t = s30_t − f_t` of a contract whose maturity exceeds the
sampling interval is observed only after date `t + 4`; in general, `ε_t` is known at `t + h`
(`h = 5` here; `h = 3` in Empirical Exercise 2(b)). With a filtration `I_t` (`t ∈ ℤ`), the
market efficiency hypothesis (6.8.3) is `E(ε_t | I_t) = 0`. Then:

* (6.8.4): `E(ε_t) = 0` (`eq_6_8_4`);
* (6.8.5): `E(ε_t | ε_{t−h}, ε_{t−h−1}, …) = 0` (Law of Iterated Expectations; `eq_6_8_5`),
  so `Cov(ε_t, ε_{t−j}) = 0` for `j ≥ h` (`ffx_cov_zero`);
* Gordin's conditions (b) and (c) hold (the revisions vanish beyond lag `h`; `ffx_gordin`), so
  Proposition 6.10 gives (6.8.6): `√n ε̄ →d N(0, γ₀ + 2Σ_{j=1}^{h−1}γ_j)` (`eq_6_8_6`, with the
  long-run variance computed in `ffx_lrv`);
* (6.8.7): the ratio `ε̄/√((γ̂₀ + 2Σ_{j=1}^{h−1}γ̂_j)/n)` is asymptotically `N(0, 1)` (`eq_6_8_7`;
  the sample autocovariances are consistent by the ergodic theorem);
* (6.8.10) / Review Question 6.8.3: for `g_t = x_tε_t` with `x_t` known at `t`,
  `E(g_t | g_{t−h}, g_{t−h−1}, …) = 0` (`eq_6_8_10`).

Departure: (6.8.7) needs the long-run variance to be positive, which the book takes for
granted; it is a hypothesis here.
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
open Econometrics.Asymptotics Hayashi.LargeSampleTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **(6.8.4)**, p. 420: under the efficiency hypothesis (6.8.3) the forecast error
has mean zero. -/
theorem eq_6_8_4 {ℱ : ℤ → MeasurableSpace Ω} (hle : ∀ t, ℱ t ≤ mΩ) {ε : ℤ → Ω → ℝ}
    (heff : ∀ t, P[ε t | ℱ t] =ᵐ[P] 0) (t : ℤ) :
    ∫ ω, ε t ω ∂P = 0 := by
  rw [← integral_condExp (hle t), integral_congr_ae (heff t)]
  simp

omit mΩ in
/-- The past `ε_{t−h}, ε_{t−h−1}, …` of the forecast errors is in the information set `I_t`. -/
theorem ffx_info_le {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ) {ε : ℤ → Ω → ℝ} {h : ℕ}
    (hmeas : ∀ t, Measurable[ℱ (t + h)] (ε t)) {t : ℤ} {j : ℕ} (hj : h ≤ j) :
    gordinInfo ε (t - j) ≤ ℱ t := by
  have hm : Measurable[ℱ t] fun ω => pastPath (procPath ε ω) (t - j) := by
    refine @Measurable.of_eval _ _ _ (ℱ t) _ _ fun k => ?_
    exact (hmeas (t - j - k)).mono (hmono (by omega)) le_rfl
  exact hm.comap_le

/-- Hayashi, **(6.8.5)**, p. 420: since `I_t ⊇ {ε_{t−h}, ε_{t−h−1}, …}`,
`E(ε_t | ε_{t−j}, ε_{t−j−1}, …) = 0` for every `j ≥ h` (Law of Iterated Expectations). -/
theorem eq_6_8_5 {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ) (hle : ∀ t, ℱ t ≤ mΩ)
    {ε : ℤ → Ω → ℝ} {h : ℕ} (hmeas : ∀ t, Measurable[ℱ (t + h)] (ε t))
    (heff : ∀ t, P[ε t | ℱ t] =ᵐ[P] 0) (t : ℤ) {j : ℕ} (hj : h ≤ j) :
    P[ε t | gordinInfo ε (t - j)] =ᵐ[P] 0 := by
  have hsub := ffx_info_le hmono hmeas (t := t) hj
  refine (condExp_condExp_of_le hsub (hle t)).symm.trans ?_
  refine (condExp_congr_ae (heff t)).trans ?_
  rw [condExp_zero]

/-- Hayashi, p. 420: `Cov(ε_t, ε_{t−j}) = E(ε_tε_{t−j}) = 0` for `j ≥ h`. -/
theorem ffx_cov_zero {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ) (hle : ∀ t, ℱ t ≤ mΩ)
    {ε : ℤ → Ω → ℝ} {h : ℕ} (hmeas : ∀ t, Measurable[ℱ (t + h)] (ε t))
    (hL : ∀ t, MemLp (ε t) 2 P) (heff : ∀ t, P[ε t | ℱ t] =ᵐ[P] 0) (t : ℤ) {j : ℕ}
    (hj : h ≤ j) : ∫ ω, ε t ω * ε (t - j) ω ∂P = 0 ∧ cov[ε t, ε (t - j); P] = 0 := by
  have hmj : StronglyMeasurable[ℱ t] (ε (t - j)) :=
    ((hmeas (t - j)).mono (hmono (by omega)) le_rfl).stronglyMeasurable
  have hprod : Integrable (ε (t - j) * ε t) P := (hL (t - j)).integrable_mul (hL t)
  have h1 := condExp_mul_of_stronglyMeasurable_left hmj hprod
    ((hL t).integrable one_le_two)
  have hE : ∫ ω, ε t ω * ε (t - j) ω ∂P = 0 := by
    have e : (fun ω => ε t ω * ε (t - j) ω) = ε (t - j) * ε t := by
      funext ω
      simp [mul_comm]
    rw [e, ← integral_condExp (hle t), integral_congr_ae h1]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [heff t] with ω hω
    simp [hω]
  refine ⟨hE, ?_⟩
  rw [covariance, eq_6_8_4 hle heff, eq_6_8_4 hle heff]
  simpa using hE

/-- Hayashi, p. 421: the forecast errors satisfy Gordin's conditions (b) and (c) (at `t = 0`,
in F5's form): `E(ε_0 | ε_{−j}, ε_{−j−1}, …) = 0` for `j ≥ h`, so the projections tend to zero
and the revisions `r_{0j}` vanish for `j ≥ h`. -/
theorem ffx_gordin {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ) (hle : ∀ t, ℱ t ≤ mΩ)
    {ε : ℤ → Ω → ℝ} {h : ℕ} (hmeas : ∀ t, Measurable[ℱ (t + h)] (ε t))
    (heff : ∀ t, P[ε t | ℱ t] =ᵐ[P] 0) :
    Tendsto (fun j : ℕ => ∫ ω, (P[ε 0 | gordinInfo ε (-j)] ω) ^ 2 ∂P) atTop (𝓝 0) ∧
      Summable fun j : ℕ => √(∫ ω, (P[ε 0 | gordinInfo ε (-j)] ω -
        P[ε 0 | gordinInfo ε (-j - 1)] ω) ^ 2 ∂P) := by
  have hz : ∀ j : ℕ, h ≤ j → P[ε 0 | gordinInfo ε (-j)] =ᵐ[P] 0 := fun j hj => by
    have := eq_6_8_5 hmono hle hmeas heff 0 hj
    simpa using this
  have hz1 : ∀ j : ℕ, h ≤ j → P[ε 0 | gordinInfo ε (-j - 1)] =ᵐ[P] 0 := fun j hj => by
    have := hz (j + 1) (by omega)
    have e : (-((j + 1 : ℕ) : ℤ)) = -j - 1 := by push_cast; ring
    rwa [e] at this
  have hzero : ∀ j : ℕ, h ≤ j → ∫ ω, (P[ε 0 | gordinInfo ε (-j)] ω) ^ 2 ∂P = 0 := fun j hj => by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz j hj] with ω hω
    simp [hω]
  refine ⟨tendsto_const_nhds.congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop h] with j hj
    exact (hzero j hj).symm
  · refine summable_of_ne_finset_zero (s := Finset.range h) fun j hj => ?_
    have hjh : h ≤ j := by simpa using hj
    have e : ∫ ω, (P[ε 0 | gordinInfo ε (-j)] ω - P[ε 0 | gordinInfo ε (-j - 1)] ω) ^ 2 ∂P =
        0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz j hjh, hz1 j hjh] with ω h1 h2
      simp [h1, h2]
    simp [e]

omit [IsProbabilityMeasure P] in
/-- Hayashi, p. 421 and (6.8.6): when the autocovariances vanish beyond lag `h − 1`, the
long-run variance is `Σ_{j∈ℤ}γ_j = γ₀ + 2Σ_{j=1}^{h−1}γ_j`. -/
theorem ffx_lrv {y : ℤ → Ω → ℝ} (hcs : IsCovStationary P y) {h : ℕ}
    (hz : ∀ j : ℕ, h ≤ j → autocov P y j = 0) :
    ∑' j : ℤ, autocov P y j = autocov P y 0 + 2 * ∑ j ∈ Finset.Ico 1 h, autocov P y j := by
  have hsupp : ∀ j ∉ Finset.Ioo (-(h : ℤ)) h, autocov P y j = 0 := by
    intro j hj
    simp only [Finset.mem_Ioo, not_and_or, not_lt] at hj
    rcases hj with hj | hj
    · rw [← eq_2_2_2 hcs]
      have := hz (-j).toNat (by omega)
      rwa [Int.toNat_of_nonneg (by omega)] at this
    · have := hz j.toNat (by omega)
      rwa [Int.toNat_of_nonneg (by omega)] at this
  have hf1 : ∀ n : ℕ, n ∉ Finset.range h → autocov P y n = 0 := fun n hn =>
    hz n (by simpa using hn)
  have hf2 : ∀ n : ℕ, n ∉ Finset.range h → autocov P y (-((n : ℤ) + 1)) = 0 := fun n hn => by
    rw [eq_2_2_2 hcs]
    have := hz (n + 1) (by simp at hn; omega)
    simpa using this
  rw [tsum_of_nat_of_neg_add_one (summable_of_ne_finset_zero hf1)
    (summable_of_ne_finset_zero hf2), tsum_eq_sum hf1, tsum_eq_sum hf2]
  simp only [eq_2_2_2 hcs]
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · have := hz 0 le_rfl
    simp only [Nat.cast_zero] at this
    simp [this]
  · have hA : ∑ k ∈ Finset.range h, autocov P y (k : ℤ) =
        autocov P y 0 + ∑ k ∈ Finset.Ico 1 h, autocov P y (k : ℤ) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hpos]
      simp
    have hB : ∑ k ∈ Finset.range h, autocov P y ((k : ℤ) + 1) =
        ∑ k ∈ Finset.Ico 1 h, autocov P y (k : ℤ) := by
      obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
      rw [Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      have hl := hz (m + 1) le_rfl
      push_cast at hl ⊢
      rw [hl, add_zero]
      exact Finset.sum_congr rfl fun k _ => by ring_nf
    rw [hA, hB]
    ring

/-- Hayashi, **(6.8.6)**, p. 422: under market efficiency, if the forecast error is strictly
stationary and ergodic with finite variance, Proposition 6.10 applies:
`√n ε̄ →d N(0, γ₀ + 2Σ_{j=1}^{h−1}γ_j)` (`h = 5`: lags 1 to 4). -/
theorem eq_6_8_6 {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ) (hle : ∀ t, ℱ t ≤ mΩ)
    {ε : ℤ → Ω → ℝ} {h : ℕ} (hmeas : ∀ t, Measurable[ℱ (t + h)] (ε t))
    (heff : ∀ t, P[ε t | ℱ t] =ᵐ[P] 0) (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hL : MemLp (ε 0) 2 P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * sampleMean (fun (k : ℕ) => ε k) n ω)
      atTop id (fun _ => P) (gaussianReal 0
        (autocov P ε 0 + 2 * ∑ j ∈ Finset.Ico 1 h, autocov P ε j).toNNReal) := by
  obtain ⟨hb, hc⟩ := ffx_gordin hmono hle hmeas heff
  have hcs := covstat_of_stationary hε hst hL
  have hz : ∀ j : ℕ, h ≤ j → autocov P ε j = 0 := fun j hj => by
    have h1 := (ffx_cov_zero hmono hle hmeas hcs.1 heff (j : ℤ) hj).2
    simp only [sub_self] at h1
    exact h1
  have hv := ffx_lrv hcs hz
  have := (prop_6_10 hε hst herg hL hb hc (Z := id) (Q' := gaussianReal 0
    (∑' j : ℤ, autocov P ε j).toNNReal) HasLaw.id).2.2
  rwa [hv] at this

/-- Hayashi, (6.8.7), p. 422: the `t`-ratio identity
`ε̄/√((γ̂₀ + 2Σγ̂_j)/n) = √n ε̄/√(γ̂₀ + 2Σγ̂_j)` (`n > 0`, any nonnegative denominator). -/
theorem ffx_tratio_eq {n : ℕ} (hn : 0 < n) (e v : ℝ) (hv : 0 ≤ v) :
    e / √(v / n) = √(n : ℝ) * e / √v := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_div hv, div_div_eq_mul_div, mul_comm]

/-- Hayashi, **(6.8.7)**, p. 422: under market efficiency and ergodic stationarity, with a
positive long-run variance, the standardised sample mean
`√n ε̄/√(γ̂₀ + 2Σ_{j=1}^{h−1}γ̂_j)`, with the sample autocovariances
`γ̂_j = (1/n)Σ_t (ε_{t+j} − ε̄)(ε_t − ε̄)`, is asymptotically `N(0, 1)`. -/
theorem eq_6_8_7 {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ) (hle : ∀ t, ℱ t ≤ mΩ)
    {ε : ℤ → Ω → ℝ} {h : ℕ} (hmeas : ∀ t, Measurable[ℱ (t + h)] (ε t))
    (heff : ∀ t, P[ε t | ℱ t] =ᵐ[P] 0) (hε : ∀ t, Measurable (ε t))
    (hst : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hL : MemLp (ε 0) 2 P)
    (hpos : 0 < autocov P ε 0 + 2 * ∑ j ∈ Finset.Ico 1 h, autocov P ε j) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * sampleMean (fun (k : ℕ) => ε k) n ω /
      √((n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, (ε s ω - sampleMean (fun (k : ℕ) => ε k) n ω) *
          (ε s ω - sampleMean (fun (k : ℕ) => ε k) n ω) +
        2 * ∑ j ∈ Finset.Ico 1 h, (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
          (ε (s + j : ℕ) ω - sampleMean (fun (k : ℕ) => ε k) n ω) *
            (ε s ω - sampleMean (fun (k : ℕ) => ε k) n ω)))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  set X : ℕ → Ω → ℝ := fun k => ε k
  have hX : ∀ t, Measurable (X t) := fun t => hε t
  have hstX := stat_restrict hε hst
  have hergX := erg_restrict herg
  have hacov : ∀ j : ℕ, autocov P X j = autocov P ε j := fun j => by
    simp [autocov, X]
  have hg : ∀ j : ℕ, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
      (X (s + j) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω)) atTop
      (𝓝 (autocov P ε j)) := fun j => by
    rw [← hacov]
    exact ergthm_autocov hX hstX hergX hL j
  have hD : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n,
      (X s ω - sampleMean X n ω) * (X s ω - sampleMean X n ω) +
      2 * ∑ j ∈ Finset.Ico 1 h, (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
        (X (s + j) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω)) atTop
      (𝓝 (autocov P ε 0 + 2 * ∑ j ∈ Finset.Ico 1 h, autocov P ε j)) := by
    have h0 := hg 0
    have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        ∑ s ∈ Finset.range (n - j), (X (s + j) ω - sampleMean X n ω) *
          (X s ω - sampleMean X n ω)) atTop (𝓝 (autocov P ε j)) := ae_all_iff.2 hg
    filter_upwards [hall] with ω hω
    have h0' := hω 0
    simp only [Nat.sub_zero, add_zero, Nat.cast_zero] at h0'
    exact h0'.add (tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => hω j))
  have hDm : ∀ n : ℕ, Measurable fun ω => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n,
      (X s ω - sampleMean X n ω) * (X s ω - sampleMean X n ω) +
      2 * ∑ j ∈ Finset.Ico 1 h, (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j),
        (X (s + j) ω - sampleMean X n ω) * (X s ω - sampleMean X n ω) := fun n => by
    have hm : Measurable fun ω => sampleMean X n ω := by
      simp only [sampleMean]
      exact (Finset.measurable_sum _ fun k _ => hX k).const_smul ((n : ℝ)⁻¹)
    fun_prop
  have hDp := tendstoInMeasure_of_tendsto_ae (fun n => (hDm n).aestronglyMeasurable) hD
  have hN := eq_6_8_6 hmono hle hmeas heff hε hst herg hL
  have := test_div_sqrt hpos (by simpa using hN) hDp hDm
  exact this

/-- Hayashi, **(6.8.10)** and **Review Question 6.8.3** (pp. 426, 428): if `x_t` is known at `t`
(`x_t` is `I_t`-measurable) and `g_t = x_tε_t` is integrable, then `{g_t}` inherits (6.8.5):
`E(g_t | g_{t−j}, g_{t−j−1}, …) = 0` for `j ≥ h` (coordinatewise). -/
theorem eq_6_8_10 {k : Type*} [Finite k] {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ)
    (hle : ∀ t, ℱ t ≤ mΩ) {ε : ℤ → Ω → ℝ} {h : ℕ} (hmeas : ∀ t, Measurable[ℱ (t + h)] (ε t))
    (heff : ∀ t, P[ε t | ℱ t] =ᵐ[P] 0) (hint : ∀ t, Integrable (ε t) P)
    {x : ℤ → Ω → EuclideanSpace ℝ k} (hx : ∀ t, Measurable[ℱ t] (x t))
    (hg : ∀ t a, Integrable (fun ω => x t ω a * ε t ω) P) (t : ℤ) {j : ℕ} (hj : h ≤ j)
    (a : k) :
    P[fun ω => x t ω a * ε t ω | gordinInfo (fun s ω => ε s ω • x s ω) (t - j)] =ᵐ[P] 0 := by
  have : Fintype k := Fintype.ofFinite k
  have hsub : gordinInfo (fun s ω => ε s ω • x s ω) (t - j) ≤ ℱ t := by
    have hm : Measurable[ℱ t] fun ω =>
        pastPath (procPath (fun s ω => ε s ω • x s ω) ω) (t - j) := by
      refine @Measurable.of_eval _ _ _ (ℱ t) _ _ fun r => ?_
      have h1 : Measurable[ℱ t] (ε (t - j - r)) := (hmeas _).mono (hmono (by omega)) le_rfl
      have h2 : Measurable[ℱ t] (x (t - j - r)) := (hx _).mono (hmono (by omega)) le_rfl
      exact h1.smul h2
    exact hm.comap_le
  have hxa : StronglyMeasurable[ℱ t] fun ω => x t ω a :=
    ((covstat_measurable_coord a).comp (hx t)).stronglyMeasurable
  have h1 := condExp_mul_of_stronglyMeasurable_left hxa (hg t a) (hint t)
  refine (condExp_condExp_of_le hsub (hle t)).symm.trans ?_
  have h2 : P[fun ω => x t ω a * ε t ω | ℱ t] =ᵐ[P] 0 := by
    filter_upwards [h1, heff t] with ω e1 e2
    rw [show (fun ω => x t ω a * ε t ω) = (fun ω => x t ω a) * ε t from rfl, e1, Pi.mul_apply,
      e2]
    simp
  refine (condExp_congr_ae h2).trans ?_
  rw [condExp_zero]

end Hayashi.SerialCorrelation
