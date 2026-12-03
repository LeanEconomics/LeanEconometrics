/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonStationaryTimeSeries.FunctionalCLT
import HAYUnitRoots.Proposition92
import LimitTheorems.TightnessC01
import Mathlib.MeasureTheory.Measure.Portmanteau
import EMFErgodicStationary.ARMA
import EMFErgodicStationary.LinearCLT
import EMFErgodicStationary.SampleMean
import EMFErgodicStationary.VARHAC

/-!
# Means, trends, demeaning and detrending of unit-root processes

Hansen, *Econometrics* (2022), §§16.5–16.7, pp. 554–558.

Setting (as in `PartialSums`): the sample is `Y_0, …, Y_{n−1}` (with `Y_n` for the endpoint of
the partial-sum path), `Z_n = polygonal n (Y/√n)` is the polygonal version of Hansen's
`Z_n(r) = n^{−1/2} Y_{⌊nr⌋}` in `C([0,1], ℝ)`, and the hypothesis is the FCLT
`Z_n ⇒ B = λW` (Theorem 16.3, `theorem_16_3`; Theorem 16.1 and `psp_initial` for a random walk).
The initial value `Y_0` is arbitrary throughout (Hansen assumes `Y_0 = 0`).

**The Riemann-sum step.** For a polygonal path `F = polygonal n s` the sample moments
`n⁻¹Σ s_k`, `n⁻¹Σ (k/n)s_k`, `n⁻¹Σ s_k²`, `n⁻¹Σ_{k<n/2} s_k` differ from `∫₀¹F`, `∫₀¹rF`,
`∫₀¹F²`, `∫₀^{1/2}F` by at most `(2‖F‖ + 1)D + ‖F‖/n` with
`D = n⁻¹Σ|s_{k+1} − s_k| ≤ w(F, 1/n)`, the modulus of continuity of `F` at `1/n`
(`trd_moments_sub_le`, `trd_absIncr_le_modulus`). If `F_n ⇒ L` in `C([0,1], ℝ)` then
`w(F_n, δ_n) →p 0` for every `δ_n → 0` (`trd_modulus_tendstoInMeasure`: the portmanteau theorem
for the closed set `{w(·, δ) ≥ ε}` plus `w(f, δ) → 0` for each continuous path), and
`(F_n, moments) ⇒ (L, path moments of L)` (`trd_joint_of_tendsto`). Every result below is a
continuous function of this pair. No law of large numbers for the increments is needed.

* §16.5: Definition 16.2 (`trdIsI0`, `trdIsI`, with `trdLRV` the long-run variance
  `Σ_{j∈ℤ}γ_j`) and Definition 16.3 (`trdIsFullRankI0`); white noise with `σ² > 0` is I(0)
  and a random walk is I(1) (`trd_whiteNoise_I0`, `trd_randomWalk_I1`); `ω² = b(1)²σ²` for
  `b(L)e_t` (`trd_ma_lrv`, with `trd_ma_summable`); over-differencing, `b(z) = (1 − z)a(z)`
  gives `ω² = 0` (`trd_overdiff`); ARMA, `ω² = σ²b(1)²/a(1)²` (`trd_arma_lrv`) and I(1) when
  `b(1) ≠ 0` (`trd_arma_I1`); VAR, `Ω = A(1)⁻¹ΣA(1)⁻¹'` (`trd_var_lrv`, F5's `varhac_lrv`).
* §16.6: `n^{−1/2}Ȳ_n →d ∫B` (`trd_sampleMean`); the sub-sample means
  `n^{−1/2}(Ȳ_{1n}, Ȳ_{2n}) →d (2∫₀^{1/2}B, 2∫_{1/2}^1 B)` jointly (`trd_subsampleMeans`); the
  trend-regression design `D_n⁻¹(n⁻¹ΣX_tX_t')D_n⁻¹ → ∫XX'` (`trd_design_limit`) with
  `(∫XX')⁻¹ = [[4, −6], [−6, 12]]` (`trd_design_inv`), and
  `(n^{−1/2}β̂₀, √n β̂₁) →d (∫(4 − 6r)B, ∫(−6 + 12r)B) = (∫XX')⁻¹∫XB` (`trd_trend_regression`).
* Theorem 16.5: `theorem_16_5_1` (demeaned, limit `B* = B − ∫B`, Hayashi's `demeanPath`),
  `theorem_16_5_2` (detrended, limit `B** = detrendPath B`), `theorem_16_5_3` (first-difference
  detrended, limit the Brownian bridge `V = B − rB(1)`, `trdBridge`); the random-walk case
  `theorem_16_5_rw`. Properties: `∫B* = 0` (Hayashi's `wInt_demeanPath`), `V(0) = V(1) = 0`
  (`trd_bridge_zero`, `trd_bridge_one`).

Departures. Paths are polygonal (in `C[0,1]`) instead of Hansen's step functions; the statistics
use `t = 0, …, n − 1` (Hansen mixes `t = 1, …, n` and `t = 0, …, n − 1`); the trend regressor is
`X_t = (1, t)` for `t = 0, …, n − 1` (Hayashi's `detrendSeq`, same span as Hansen's). Printed
error, p. 557: `Z_n*(r) = Z_n(r) − Z_n(1)` should read `Z_n(r) − ∫₀¹Z_n` (the limit printed
there, `B(r) − ∫B`, is the correct one).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.UnitRoots
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### §16.5: orders of integration (Definitions 16.2 and 16.3) -/

/-- The long-run variance `ω² = Σ_{j∈ℤ} γ_j` of a scalar process (Hansen, §14.13). -/
noncomputable def trdLRV (P : Measure Ω) (X : ℤ → Ω → ℝ) : ℝ := ∑' j : ℤ, autocov P X j

/-- Hansen, **Definition 16.2.1** (p. 554): `X_t` is integrated of order zero, I(0), if it is
weakly stationary with (summable autocovariances and) positive long-run variance. -/
def trdIsI0 (P : Measure Ω) (X : ℤ → Ω → ℝ) : Prop :=
  IsCovStationary P X ∧ Summable (fun j : ℤ => autocov P X j) ∧ 0 < trdLRV P X

/-- The first difference `ΔY_t = Y_t − Y_{t−1}`. -/
def trdDiff (Y : ℤ → Ω → ℝ) : ℤ → Ω → ℝ := fun t ω => Y t ω - Y (t - 1) ω

/-- Hansen, **Definition 16.2.2** (p. 554): `Y_t` is integrated of order `d`, I(d), if
`Δ^d Y_t` is I(0). -/
def trdIsI (P : Measure Ω) (d : ℕ) (Y : ℤ → Ω → ℝ) : Prop := trdIsI0 P (trdDiff^[d] Y)

/-- Hansen, **Definition 16.3** (p. 555): a vector process is full rank I(0) if it is weakly
stationary with summable autocovariance matrices and positive definite long-run covariance
matrix `Ω = Σ_{j∈ℤ} Γ(j)`. -/
def trdIsFullRankI0 {ι : Type*} [Fintype ι] (P : Measure Ω)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) : Prop :=
  IsCovStationaryVec P X ∧ (∀ a b, Summable fun j : ℤ => autocovMat P X j a b) ∧
    (Matrix.of fun a b => ∑' j : ℤ, autocovMat P X j a b).PosDef

/-- Hansen, p. 554: white noise with variance `σ² > 0` is I(0), with `ω² = σ²`. -/
theorem trd_whiteNoise_I0 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hσ : 0 < autocov P ε 0) :
    trdIsI0 P ε ∧ trdLRV P ε = autocov P ε 0 := by
  have hz : ∀ j, j ≠ 0 → autocov P ε j = 0 := hwn.2.2
  have hs : Summable fun j : ℤ => autocov P ε j :=
    summable_of_ne_finset_zero (s := {0}) fun j hj => hz j (by simpa using hj)
  have ht : trdLRV P ε = autocov P ε 0 := tsum_eq_single 0 hz
  exact ⟨⟨hwn.1, hs, by rw [ht]; exact hσ⟩, ht⟩

/-- Hansen, p. 555: a random walk, `ΔY_t = ε_t` white noise with `σ² > 0`, is I(1). -/
theorem trd_randomWalk_I1 {ε Y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) (hY : ∀ t ω, Y t ω - Y (t - 1) ω = ε t ω) : trdIsI P 1 Y := by
  have h : trdDiff^[1] Y = ε := by
    funext t ω
    exact hY t ω
  unfold trdIsI
  rw [h]
  exact (trd_whiteNoise_I0 hwn hσ).1

/-- The autocovariances of an MA(∞) with absolutely summable coefficients are summable over
`ℤ` (`|γ_j| ≤ σ² Σ_k |ψ_{j+k}||ψ_k|`). -/
theorem trd_ma_summable [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : Summable fun k => |ψ k|) (μ : ℝ) :
    Summable fun j : ℤ => autocov P (maInf P μ ψ ε hwn.1.1) j := by
  have hcore := linproc_ma_core hwn μ (linproc_summable_centLift hwn.1 hψ)
  have hcs := hcore.1
  have hγ := hcore.2.2.2
  have hP : Summable fun p : ℕ × ℕ => |ψ p.1| * |ψ p.2| :=
    hψ.mul_of_nonneg hψ (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  have hinj : Function.Injective fun p : ℕ × ℕ => (p.1 + p.2, p.2) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) hpq.2
  have hG : Summable fun p : ℕ × ℕ => |ψ (p.1 + p.2)| * |ψ p.2| :=
    (hP.comp_injective hinj).congr fun p => rfl
  have hN : Summable fun j : ℕ => autocov P (maInf P μ ψ ε hwn.1.1) j := by
    refine Summable.of_norm_bounded (hG.prod.mul_left |autocov P ε 0|) fun j => ?_
    rw [hγ j, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hk : Summable fun k => |ψ (j + k)| * |ψ k| := hG.prod_factor j
    have hk' : Summable fun k => ‖ψ (j + k) * ψ k‖ := by
      simpa [Real.norm_eq_abs, abs_mul] using hk
    have h := norm_tsum_le_tsum_norm hk'
    simp only [Real.norm_eq_abs, abs_mul] at h
    exact h
  refine Summable.of_nat_of_neg_add_one hN ?_
  have h1 : Summable fun n : ℕ => autocov P (maInf P μ ψ ε hwn.1.1) ((n + 1 : ℕ) : ℤ) :=
    (summable_nat_add_iff 1).2 hN
  have e : ∀ n : ℕ, (-((n : ℤ) + 1)) = -(((n + 1 : ℕ) : ℤ)) := fun n => by push_cast; ring
  refine h1.congr fun n => ?_
  rw [e n, eq_2_2_2 hcs]

/-- Hansen, p. 555: if `ΔY_t = b(L)e_t` with `e_t` white noise of variance `σ²` and absolutely
summable `b`, the long-run variance is `ω² = b(1)²σ²` (F5's `review_6_5_2`, Hayashi's Review
Question 6.5.2, with `ω² = γ₀ + 2Σ_{j≥1}γ_j`, F5's `smean_lrv_int`). -/
theorem trd_ma_lrv [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : Summable fun k => |ψ k|) (μ : ℝ) :
    trdLRV P (maInf P μ ψ ε hwn.1.1) = autocov P ε 0 * (∑' k, ψ k) ^ 2 := by
  obtain ⟨hcs, -⟩ := linproc_ma_core hwn μ (linproc_summable_centLift hwn.1 hψ)
  rw [trdLRV, smean_lrv_int hcs (trd_ma_summable hwn hψ μ), review_6_5_2 hwn hψ μ]

/-- The coefficients of the differencing filter `1 − L`. -/
def trdDiffLag (j : ℕ) : ℝ := if j = 0 then 1 else if j = 1 then -1 else 0

/-- Hansen, p. 554 (over-differencing): if `Y_t = a(L)e_t` with absolutely summable `a`, then
`ΔY_t = b(L)e_t` with `b(z) = (1 − z)a(z)`, so `b(1) = 0` and `ω² = b(1)²σ² = 0`: `ΔY_t` is
not I(0). -/
theorem trd_overdiff [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    {a : ℕ → ℝ} (ha : Summable fun k => |a k|) (μ : ℝ) :
    trdLRV P (maInf P μ (filtConv trdDiffLag a) ε hwn.1.1) = 0 ∧
      ¬ trdIsI0 P (maInf P μ (filtConv trdDiffLag a) ε hwn.1.1) := by
  have hz : ∀ k, 2 ≤ k → trdDiffLag k = 0 := fun k hk => by
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    simp [trdDiffLag, h0, h1]
  have hd : Summable fun k => |trdDiffLag k| := arma_summable_of_finite (N := 2) hz
  have hd1 : ∑' j, trdDiffLag j = 0 := by
    rw [tsum_eq_sum (s := range 2) fun k hk => hz k (by simp at hk; omega)]
    simp [trdDiffLag, sum_range_succ]
  have hb := filt_summable_conv hd ha
  have hL : trdLRV P (maInf P μ (filtConv trdDiffLag a) ε hwn.1.1) = 0 := by
    rw [trd_ma_lrv hwn hb μ, filt_tsum_conv hd ha, hd1]
    ring
  exact ⟨hL, fun h => by linarith [h.2.2]⟩

/-- `a(1) = Σ_j a_j = 1 − φ₁ − ⋯ − φ_p` for the AR lag polynomial. -/
theorem trd_tsum_arLag (p : ℕ) (φ : ℕ → ℝ) :
    ∑' j, arLag p φ j = 1 - ∑ i ∈ range p, φ (i + 1) := by
  rw [tsum_eq_sum (s := range (p + 1)) fun k hk => by
    simp only [Finset.mem_range, not_lt] at hk
    exact arma_arLag_zero hk, sum_range_succ']
  have e : ∀ i ∈ range p, arLag p φ (i + 1) = -φ (i + 1) := fun i hi => by
    have : i + 1 ≤ p := Finset.mem_range.1 hi
    simp [arLag, this]
  have h0 : arLag p φ 0 = 1 := by simp [arLag]
  rw [sum_congr rfl e, sum_neg_distrib, h0]
  ring

/-- Hansen, p. 555: for an ARMA process `a(L)ΔY_t = b(L)e_t` with stable `a` (the stationary
solution `ΔY_t = a(L)⁻¹b(L)e_t`, F5's `armaCoeff`), the long-run variance is
`ω² = σ² b(1)²/a(1)²`. -/
theorem trd_arma_lrv [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    {p q : ℕ} {φ θ : ℕ → ℝ} (hst : IsStableAR p φ) (μ : ℝ) :
    trdLRV P (maInf P μ (armaCoeff p q φ θ) ε hwn.1.1) =
      autocov P ε 0 * (∑' j, maLag q θ j) ^ 2 / (∑' j, arLag p φ j) ^ 2 := by
  have hψ := arma_summable_coeff (q := q) (θ := θ) hst
  have hA : Summable fun k => |arLag p φ k| :=
    arma_summable_of_finite (N := p + 1) fun k hk => arma_arLag_zero hk
  have h1 : ∑' j, maLag q θ j = (∑' j, arLag p φ j) * ∑' j, armaCoeff p q φ θ j := by
    rw [← filt_tsum_conv hA hψ, arma_conv_arLag_coeff]
  have ha1 : ∑' j, arLag p φ j ≠ 0 := by
    rw [trd_tsum_arLag]
    exact arma_phi_one_ne_zero hst
  rw [trd_ma_lrv hwn hψ μ, h1]
  field_simp

/-- Hansen, p. 555: if `ΔY_t` is the stationary ARMA process `a(L)ΔY_t = b(L)e_t` with stable
`a`, `b(1) ≠ 0` and `σ² > 0`, then `Y_t` is I(1). -/
theorem trd_arma_I1 [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) {p q : ℕ} {φ θ : ℕ → ℝ} (hst : IsStableAR p φ)
    (hb : ∑' j, maLag q θ j ≠ 0) (μ : ℝ) {Y : ℤ → Ω → ℝ}
    (hY : ∀ t ω, Y t ω - Y (t - 1) ω = maInf P μ (armaCoeff p q φ θ) ε hwn.1.1 t ω) :
    trdIsI P 1 Y := by
  have hψ := arma_summable_coeff (q := q) (θ := θ) hst
  have h : trdDiff^[1] Y = maInf P μ (armaCoeff p q φ θ) ε hwn.1.1 := by
    funext t ω
    exact hY t ω
  have ha1 : ∑' j, arLag p φ j ≠ 0 := by
    rw [trd_tsum_arLag]
    exact arma_phi_one_ne_zero hst
  unfold trdIsI
  rw [h]
  refine ⟨(linproc_ma_core hwn μ (linproc_summable_centLift hwn.1 hψ)).1,
    trd_ma_summable hwn hψ μ, ?_⟩
  rw [trd_arma_lrv hwn hst μ]
  positivity

/-- Hansen, p. 555: the long-run covariance matrix of a stable VAR `A(L)ΔY_t = e_t`,
`Ω = A(1)⁻¹ Σ A(1)⁻¹'` with `A(1) = I − Σ_i Φ_i`, entrywise in the form
`Γ₀ + Σ_{j≥1}(Γ_j + Γ_j')` (F5's `varhac_lrv`, Hayashi (6.3.16)). -/
theorem trd_var_lrv [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    {Φ : ℕ → Matrix ι ι ℝ} (hst : LS.TimeSeries.lss_IsStable (varCompanion q Φ))
    {ε : ℤ → Ω → EuclideanSpace ℝ ι} (h : IsVecWhiteNoise P ε) (μ : ι → ℝ) (a c : ι) :
    autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) ((0 : ℕ) : ℤ) a c +
      ∑' j : ℕ, (autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) ((j + 1 : ℕ) : ℤ) a c +
        autocovMat P (vmaInf P μ (varPsi q Φ) ε h.1.1) ((j + 1 : ℕ) : ℤ) c a) =
      ((1 - ∑ i ∈ Finset.range (q + 1), Φ (i + 1))⁻¹ * autocovMat P ε 0 *
        (1 - ∑ i ∈ Finset.range (q + 1), (Φ (i + 1)).transpose)⁻¹) a c :=
  varhac_lrv hst h μ a c

/-! ### Polygonal paths of constants and of the grid -/

/-- The polygonal path of a constant sequence is the constant path. -/
theorem trd_polygonal_const (n : ℕ) (c : ℝ) :
    polygonal n (fun _ => c) = ContinuousMap.const unitInterval c := by
  ext t
  rw [polygonal_apply_floor]
  simp

/-- The polygonal path through `(k/n, k/n)` is the identity path `r ↦ r`. -/
theorem trd_polygonal_grid_id {n : ℕ} (hn : 0 < n) :
    polygonal n (fun k => (k : ℝ) / n) = idPath := by
  ext t
  rw [polygonal_apply_floor]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  change _ = (t : ℝ)
  push_cast
  field_simp
  ring

/-- The mean absolute increment of a polygonal path is bounded by its modulus of continuity at
the mesh: `n⁻¹ Σ_{k<n} |s_{k+1} − s_k| ≤ w(polygonal n s, 1/n)`. -/
theorem trd_absIncr_le_modulus {n : ℕ} (hn : 0 < n) (s : ℕ → ℝ) :
    (1 / (n : ℝ)) * ∑ k ∈ range n, |s (k + 1) - s k| ≤ modulus (polygonal n s) (1 / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h : ∀ k ∈ range n, |s (k + 1) - s k| ≤ modulus (polygonal n s) (1 / n) := by
    intro k hk
    have hk' : k + 1 ≤ n := Finset.mem_range.1 hk
    rw [← polygonal_grid s hk', ← polygonal_grid s (Nat.le_of_succ_le hk')]
    refine abs_sub_le_modulus' _ ?_
    push_cast
    rw [show ((k : ℝ) + 1) / n - k / n = 1 / n by ring, abs_of_pos (by positivity)]
  calc (1 / (n : ℝ)) * ∑ k ∈ range n, |s (k + 1) - s k|
      ≤ (1 / (n : ℝ)) * ∑ _k ∈ range n, modulus (polygonal n s) (1 / n) :=
        mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)
    _ = modulus (polygonal n s) (1 / n) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field_simp

/-! ### The modulus of continuity of a weakly convergent sequence -/

/-- If `X_n ⇒ L` in `C([0,1], ℝ)`, then for `ε, η > 0` some `δ > 0` has
`P(w(X_n, δ) ≥ ε) ≤ η` for all large `n` (portmanteau for the closed set `{w(·, δ) ≥ ε}`
and `w(f, δ) → 0` for each path; Hansen's step (16.27), p. 594). -/
theorem trd_eventually_modulus_le [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {X : ℕ → Ω → C(unitInterval, ℝ)}
    {L : Ω' → C(unitInterval, ℝ)} (hX : TendstoInDistribution X atTop L (fun _ => P) Q)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, P {ω | ε ≤ modulus (X n ω) δ} ≤ η := by
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact ⟨1, one_pos, Eventually.of_forall fun _ => le_top⟩
  obtain ⟨δ, hδ, hle⟩ := exists_delta_measure_modulus_le (Q.map L) hε
    (ENNReal.half_pos hη.ne')
  set A : Set C(unitInterval, ℝ) := {f | ε ≤ modulus f δ} with hA
  have hAc : IsClosed A := isClosed_le continuous_const (continuous_modulus δ)
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto hAc
  have hlt : limsup (fun n => (P.map (X n)) A) atTop < η :=
    lt_of_le_of_lt (hlim.trans hle) (ENNReal.half_lt_self hη.ne' hηt)
  refine ⟨δ, hδ, (eventually_lt_of_limsup_lt hlt).mono fun n hn => ?_⟩
  rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n) hAc.measurableSet] at hn
  exact hn.le

/-- If `X_n ⇒ L` in `C([0,1], ℝ)` and `δ_n → 0`, then `w(X_n, δ_n) →p 0`. -/
theorem trd_modulus_tendstoInMeasure [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {X : ℕ → Ω → C(unitInterval, ℝ)}
    {L : Ω' → C(unitInterval, ℝ)} (hX : TendstoInDistribution X atTop L (fun _ => P) Q)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => modulus (X n ω) (δ n)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨δ₀, hδ₀, hev⟩ := trd_eventually_modulus_le hX hε hη
  filter_upwards [hev, hδ.eventually (ge_mem_nhds hδ₀)] with n hn hn'
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
  rw [abs_of_nonneg (modulus_nonneg _ _)] at hω
  exact hω.trans (modulus_mono _ hn')

/-- Domination: `‖W_n‖ ≤ |E_n|` eventually (for every `ω`) and `E_n →p 0` give `W_n →p 0`. -/
theorem trd_tendstoInMeasure_of_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {W : ℕ → Ω → E} {B : ℕ → Ω → ℝ} (hB : TendstoInMeasure P B atTop 0)
    (hle : ∀ᶠ n in atTop, ∀ ω, ‖W n ω‖ ≤ |B n ω|) : TendstoInMeasure P W atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hB ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hB ε hε)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hle] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
  exact hω.trans (hn ω)

/-! ### Sample moments of polygonal paths -/

/-- `∫₀^{1/2} f(r) dr`. -/
noncomputable def trdHalfInt (f : C(unitInterval, ℝ)) : ℝ := ∫ r in (0 : ℝ)..1 / 2, pathExt f r

/-- `f ↦ ∫₀^{1/2} f` is continuous on the path space. -/
theorem trd_continuous_halfInt : Continuous trdHalfInt :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun f r => pathExt f r) continuous_pathExt_uncurry 0 (1 / 2)

/-- The sample moments `(n⁻¹Σ_{k<n} s_k, n⁻¹Σ_{k<n} (k/n)s_k, n⁻¹Σ_{k<n} s_k²,
n⁻¹Σ_{k<⌊n/2⌋} s_k)`. -/
noncomputable def trdMoments (n : ℕ) (s : ℕ → ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ((1 / (n : ℝ)) * ∑ k ∈ range n, s k, (1 / (n : ℝ)) * ∑ k ∈ range n, ((k : ℝ) / n) * s k,
    (1 / (n : ℝ)) * ∑ k ∈ range n, s k ^ 2, (1 / (n : ℝ)) * ∑ k ∈ range (n / 2), s k)

/-- The path moments `(∫₀¹ f, ∫₀¹ r f(r) dr, ∫₀¹ f², ∫₀^{1/2} f)`. -/
noncomputable def trdPathMoments (f : C(unitInterval, ℝ)) : ℝ × ℝ × ℝ × ℝ :=
  (wInt f, wLinInt f, wSqInt f, trdHalfInt f)

/-- The path moments are continuous. -/
theorem trd_continuous_pathMoments : Continuous trdPathMoments :=
  continuous_wInt.prodMk (continuous_wLinInt.prodMk (continuous_wSqInt.prodMk
    trd_continuous_halfInt))

/-- The sample moments are continuous in the sequence. -/
theorem trd_continuous_moments (n : ℕ) : Continuous (trdMoments n) := by
  unfold trdMoments
  fun_prop

/-- A Riemann-sum bound on `[0, m/T]`: if `|φ(r) − c_k| ≤ B_k` on `[k/T, (k+1)/T]` for each
`k < m`, then `|∫₀^{m/T} φ − (1/T) Σ_{k<m} c_k| ≤ (1/T) Σ_{k<m} B_k` (Hayashi's
`psum_riemann_bound` is the case `m = T`). -/
theorem trd_riemann_bound {φ : ℝ → ℝ} (hφ : Continuous φ) {T : ℕ} (hT : 0 < T) (m : ℕ)
    (c B : ℕ → ℝ)
    (h : ∀ k < m, ∀ r ∈ Set.Icc ((k : ℝ) / T) (((k : ℝ) + 1) / T), |φ r - c k| ≤ B k) :
    |(∫ r in (0 : ℝ)..(m : ℝ) / T, φ r) - (1 / (T : ℝ)) * ∑ k ∈ range m, c k| ≤
      (1 / (T : ℝ)) * ∑ k ∈ range m, B k := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  set a : ℕ → ℝ := fun k => (k : ℝ) / T with ha
  have hsum : ∑ k ∈ range m, ∫ r in a k..a (k + 1), φ r = ∫ r in a 0..a m, φ r :=
    intervalIntegral.sum_integral_adjacent_intervals fun k _ => hφ.intervalIntegrable _ _
  have ha0 : a 0 = 0 := by simp [ha]
  rw [ha0] at hsum
  change |(∫ r in (0 : ℝ)..a m, φ r) - _| ≤ _
  rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' := Finset.mem_range.1 hk
  have hlen : a (k + 1) - a k = 1 / T := by
    simp only [ha]; push_cast; field_simp; ring
  have hle : a k ≤ a (k + 1) := by linarith [show (0 : ℝ) < 1 / T by positivity]
  have e : (1 / (T : ℝ)) * c k = ∫ _ in a k..a (k + 1), c k := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
  rw [e, ← intervalIntegral.integral_sub (hφ.intervalIntegrable _ _) intervalIntegrable_const]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
    (f := fun r => φ r - c k) (C := B k) fun r hr => by
      rw [Set.uIoc_of_le hle] at hr
      rw [Real.norm_eq_abs]
      refine h k hk' r ⟨hr.1.le, ?_⟩
      have := hr.2
      simp only [ha] at this
      push_cast at this
      exact this
  rw [Real.norm_eq_abs, hlen, abs_of_pos (one_div_pos.2 hTpos)] at hb
  calc _ ≤ B k * (1 / T) := hb
    _ = 1 / T * B k := by ring

/-- `|∫₀^{1/2} f − n⁻¹Σ_{k<⌊n/2⌋} s_k| ≤ n⁻¹Σ_{k<n}|s_{k+1} − s_k| + ‖f‖/n` for
`f = polygonal n s`. -/
theorem trd_halfInt_sub {n : ℕ} (hn : 0 < n) (s : ℕ → ℝ) :
    |trdHalfInt (polygonal n s) - (1 / (n : ℝ)) * ∑ k ∈ range (n / 2), s k| ≤
      (1 / (n : ℝ)) * ∑ k ∈ range n, |s (k + 1) - s k| + ‖polygonal n s‖ / n := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set F := polygonal n s
  have hR := trd_riemann_bound (continuous_pathExt F) hn (n / 2) s (fun k => |s (k + 1) - s k|)
    fun k hk r hr => psum_polygonal_near (lt_of_lt_of_le hk (Nat.div_le_self n 2)) s hr
  have hsub : (1 / (n : ℝ)) * ∑ k ∈ range (n / 2), |s (k + 1) - s k| ≤
      (1 / (n : ℝ)) * ∑ k ∈ range n, |s (k + 1) - s k| :=
    mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.div_le_self n 2)) fun _ _ _ => abs_nonneg _) (by positivity)
  have hm2 : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ n := by
    have := Nat.mul_div_le n 2
    exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  have hm2' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
  have hsplit : trdHalfInt F = (∫ r in (0 : ℝ)..((n / 2 : ℕ) : ℝ) / n, pathExt F r) +
      ∫ r in ((n / 2 : ℕ) : ℝ) / n..1 / 2, pathExt F r :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_pathExt F).intervalIntegrable _ _)
      ((continuous_pathExt F).intervalIntegrable _ _)).symm
  have htail : |∫ r in ((n / 2 : ℕ) : ℝ) / n..1 / 2, pathExt F r| ≤ ‖F‖ / n := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := ((n / 2 : ℕ) : ℝ) / n) (b := 1 / 2) (f := pathExt F) (C := ‖F‖)
      fun r _ => by rw [Real.norm_eq_abs]; exact abs_pathExt_le F r
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    have hd : |1 / 2 - ((n / 2 : ℕ) : ℝ) / n| ≤ 1 / n := by
      have hup : ((n / 2 : ℕ) : ℝ) / n ≤ 1 / 2 := by
        rw [div_le_iff₀ hnpos]; linarith
      have hlo : (1 : ℝ) / 2 - 1 / n ≤ ((n / 2 : ℕ) : ℝ) / n := by
        rw [show (1 : ℝ) / 2 - 1 / n = ((n : ℝ) / 2 - 1) / n by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hnpos.le
      rw [abs_le]
      constructor <;> linarith [one_div_pos.2 hnpos]
    calc ‖F‖ * |1 / 2 - ((n / 2 : ℕ) : ℝ) / n| ≤ ‖F‖ * (1 / n) :=
          mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = ‖F‖ / n := by ring
  rw [hsplit]
  calc |(∫ r in (0 : ℝ)..((n / 2 : ℕ) : ℝ) / n, pathExt F r) +
        (∫ r in ((n / 2 : ℕ) : ℝ) / n..1 / 2, pathExt F r) -
        (1 / (n : ℝ)) * ∑ k ∈ range (n / 2), s k|
      ≤ |(∫ r in (0 : ℝ)..((n / 2 : ℕ) : ℝ) / n, pathExt F r) -
          (1 / (n : ℝ)) * ∑ k ∈ range (n / 2), s k| +
        |∫ r in ((n / 2 : ℕ) : ℝ) / n..1 / 2, pathExt F r| := by
        rw [add_sub_right_comm]; exact abs_add_le _ _
    _ ≤ _ := add_le_add (hR.trans hsub) htail

/-- The sample moments of `s` are within `(2‖F‖ + 1) D + ‖F‖/n` of the path moments of
`F = polygonal n s`, `D = n⁻¹Σ_{k<n}|s_{k+1} − s_k|`. -/
theorem trd_moments_sub_le {n : ℕ} (hn : 0 < n) (s : ℕ → ℝ) :
    ‖trdMoments n s - trdPathMoments (polygonal n s)‖ ≤
      (2 * ‖polygonal n s‖ + 1) * ((1 / (n : ℝ)) * ∑ k ∈ range n, |s (k + 1) - s k|)
        + ‖polygonal n s‖ / n := by
  set F := polygonal n s
  set D := (1 / (n : ℝ)) * ∑ k ∈ range n, |s (k + 1) - s k| with hD
  have hD0 : 0 ≤ D := mul_nonneg (by positivity) (sum_nonneg fun k _ => abs_nonneg _)
  have hF0 : 0 ≤ ‖F‖ := norm_nonneg _
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hFn : 0 ≤ ‖F‖ / n := by positivity
  have h0 := psum_wInt_sub hn s
  have h1 := psum_wLinInt_sub hn s
  have h2 := psum_wSqInt_sub hn s
  have h3 := trd_halfInt_sub hn s
  simp only [trdMoments, trdPathMoments, Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · rw [abs_sub_comm]; nlinarith
  · rw [abs_sub_comm]; nlinarith
  · rw [abs_sub_comm]; nlinarith
  · rw [abs_sub_comm]; nlinarith

/-- **Joint convergence of a polygonal path and its sample moments.** If
`F_n = polygonal n (s_n) ⇒ L` in `C([0,1], ℝ)`, then
`(F_n, trdMoments n s_n) ⇒ (L, trdPathMoments L)`. -/
theorem trd_joint_of_tendsto [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {L : Ω' → C(unitInterval, ℝ)}
    {s : ℕ → Ω → ℕ → ℝ} (hs : ∀ n k, Measurable fun ω => s n ω k)
    (hF : TendstoInDistribution (fun n ω => polygonal n (s n ω)) atTop L (fun _ => P) Q) :
    TendstoInDistribution (fun n ω => (polygonal n (s n ω), trdMoments n (s n ω))) atTop
      (fun x => (L x, trdPathMoments (L x))) (fun _ => P) Q := by
  have hΦ := hF.continuous_comp (g := fun f => (f, trdPathMoments f))
    (continuous_id.prodMk trd_continuous_pathMoments)
  have hw := trd_modulus_tendstoInMeasure hF (δ := fun n => 1 / (n : ℝ))
    tendsto_one_div_atTop_nhds_zero_nat
  have hOp : IsOpOne P (fun n ω => 2 * ‖polygonal n (s n ω)‖ + 1) :=
    stochorder_isOpOne_of_tendstoInDistribution
      (hF.continuous_comp (g := fun f : C(unitInterval, ℝ) => 2 * ‖f‖ + 1) (by fun_prop))
  have hOp' : IsOpOne P (fun n ω => ‖polygonal n (s n ω)‖) :=
    stochorder_isOpOne_of_tendstoInDistribution
      (hF.continuous_comp (g := fun f : C(unitInterval, ℝ) => ‖f‖) continuous_norm)
  have hE1 := stochorder_isop_mul_isOpOne hw hOp
  have hE2 := stochorder_isop_mul_isOpOne (p92_tendstoInMeasure_const (P := P)
    (c := (0 : ℝ)) tendsto_one_div_atTop_nhds_zero_nat) hOp'
  have hE := stochorder_isop_add hE1 hE2
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hΦ
    (trd_tendstoInMeasure_of_norm_le hE ?_) fun n => ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn ω
    simp only [Pi.sub_apply, Function.comp_apply, Prod.mk_sub_mk, sub_self, Prod.norm_def,
      norm_zero]
    refine max_le (abs_nonneg _) ?_
    have hb := trd_moments_sub_le hn (s n ω)
    simp only [Prod.norm_def] at hb
    refine hb.trans (le_trans ?_ (le_abs_self _))
    have hD := trd_absIncr_le_modulus hn (s n ω)
    have hF0 : 0 ≤ 2 * ‖polygonal n (s n ω)‖ + 1 := by positivity
    calc (2 * ‖polygonal n (s n ω)‖ + 1) *
          ((1 / (n : ℝ)) * ∑ k ∈ range n, |s n ω (k + 1) - s n ω k|) +
          ‖polygonal n (s n ω)‖ / n
        ≤ (2 * ‖polygonal n (s n ω)‖ + 1) * modulus (polygonal n (s n ω)) (1 / n) +
          ‖polygonal n (s n ω)‖ / n := by gcongr
      _ = modulus (polygonal n (s n ω)) (1 / n) * (2 * ‖polygonal n (s n ω)‖ + 1) +
          1 / (n : ℝ) * ‖polygonal n (s n ω)‖ := by ring
  · exact ((measurable_polygonal_comp (hs n) n).prodMk
      ((trd_continuous_moments n).measurable.comp (measurable_pi_iff.2 (hs n)))).aemeasurable

/-! ### §16.6: the sample mean and the sub-sample means -/

/-- Hansen, §16.6, p. 555: `n^{−1/2} Ȳ_n = ∫₀¹ Z_n →d ∫₀¹ B` with `B = λW`, for the sample mean
`Ȳ_n = n⁻¹ Σ_{t<n} Y_t`, given the FCLT `Z_n ⇒ λW` (any initial value). -/
theorem trd_sampleMean [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (lam : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * lagMean n (fun k => Y k ω)) atTop
      (fun f => wInt (lam • f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hJ := trd_joint_of_tendsto (s := fun n ω k => Y k ω / √(n : ℝ))
    (fun n k => (hY k).div_const _) hF
  have hM := hJ.continuous_comp (g := fun p : C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ => p.2.1)
    (by fun_prop)
  refine hM.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_of_all _ fun f => rfl)
  simp only [Function.comp_apply, trdMoments, lagMean]
  rw [← Finset.sum_div]
  ring

/-- Hansen, §16.6, p. 556: the sub-sample means `Ȳ_{1n} = (n/2)⁻¹ Σ_{t=0}^{n/2−1} Y_t` and
`Ȳ_{2n} = (n/2)⁻¹ Σ_{t=n/2}^{n−1} Y_t` (`n/2` rounded down in the summation limits) satisfy,
jointly, `n^{−1/2}(Ȳ_{1n}, Ȳ_{2n}) →d (2∫₀^{1/2} B, 2∫_{1/2}^1 B)`. -/
theorem trd_subsampleMeans [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, Measurable (Y k)) (lam : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      ((√(n : ℝ))⁻¹ * (((n : ℝ) / 2)⁻¹ * ∑ t ∈ range (n / 2), Y t ω),
        (√(n : ℝ))⁻¹ * (((n : ℝ) / 2)⁻¹ * ∑ t ∈ Ico (n / 2) n, Y t ω))) atTop
      (fun f => (2 * ∫ r in (0 : ℝ)..1 / 2, pathExt (lam • f) r,
        2 * ∫ r in (1 / 2 : ℝ)..1, pathExt (lam • f) r)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hJ := trd_joint_of_tendsto (s := fun n ω k => Y k ω / √(n : ℝ))
    (fun n k => (hY k).div_const _) hF
  have hM := hJ.continuous_comp (g := fun p : C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ =>
    (2 * p.2.2.2.2, 2 * (p.2.1 - p.2.2.2.2))) (by fun_prop)
  refine hM.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_of_all _ fun f => ?_)
  · simp only [Function.comp_apply, trdMoments]
    rw [Finset.sum_Ico_eq_sub _ (Nat.div_le_self n 2), ← Finset.sum_div, ← Finset.sum_div]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    have hn' : (n : ℝ) ≠ 0 := by positivity
    ext <;> simp only <;> field_simp
  · simp only [Function.comp_apply, trdPathMoments, trdHalfInt, wInt]
    have h := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (μ := MeasureTheory.volume)
      ((continuous_pathExt (lam • f)).intervalIntegrable _ _)
      ((continuous_pathExt (lam • f)).intervalIntegrable _ _)
    rw [← h]
    ring_nf

/-! ### The trend regression -/

/-- The trend-regression coefficients as a function of the sample moments `m` and the
deterministic quantities `K = ((n − 1)/(2n), 12n²/(n² − 1), 1/n)`:
`d = K₂(m₁ − K₁m₀)`, `α = m₀ − d K₁`. -/
noncomputable def trdTrendCoef (m : ℝ × ℝ × ℝ × ℝ) (K : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (m.1 - K.2.1 * (m.2.1 - K.1 * m.1) * K.1, K.2.1 * (m.2.1 - K.1 * m.1))

/-- `trdTrendCoef` is continuous. -/
theorem trd_continuous_trendCoef : Continuous fun p : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
    trdTrendCoef p.1 p.2 := by
  unfold trdTrendCoef
  fun_prop

/-- The trend-regression coefficients of `ξ_t` on `(1, t)`, `t = 0, …, n − 1`, scaled as in
Hansen (p. 557), `(n^{−1/2} α̂, n^{1/2} δ̂)`, are `trdTrendCoef` of the sample moments of
`ξ/√n`. -/
theorem trd_trend_coef_eq {n : ℕ} (hn : 2 ≤ n) (ξ : ℕ → ℝ) :
    (trendIntercept n ξ / √(n : ℝ), √(n : ℝ) * trendSlope n ξ) =
      trdTrendCoef (trdMoments n (fun k => ξ k / √(n : ℝ)))
        (((n : ℝ) - 1) / (2 * n), 12 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1), 1 / (n : ℝ)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hrr : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have e1 : ∑ k ∈ range n, ξ k / √(n : ℝ) = (∑ k ∈ range n, ξ k) / √(n : ℝ) :=
    (Finset.sum_div _ _ _).symm
  have e2 : ∑ k ∈ range n, ((k : ℝ) / n) * (ξ k / √(n : ℝ)) =
      (∑ k ∈ range n, (k : ℝ) * ξ k) / ((n : ℝ) * √(n : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  simp only [trdTrendCoef, trdMoments, trendIntercept, trendSlope, lagMean, e1, e2]
  generalize ∑ k ∈ range n, ξ k = A
  generalize ∑ k ∈ range n, (k : ℝ) * ξ k = B
  generalize √(n : ℝ) = r at hr hrr
  rw [hrr]
  have h1 : r ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : (r ^ 2) ^ 2 - 1 ≠ 0 := by nlinarith
  ext <;> simp only <;> field_simp

/-- Hansen, §16.6, p. 557: the trend-regression design matrix, `X_t = (1, t)`, `t = 0, …, n − 1`,
`D_n = diag(1, n)`: `D_n⁻¹(n⁻¹ Σ X_t X_t')D_n⁻¹ → ∫₀¹ X X' = [[1, 1/2], [1/2, 1/3]]`
entrywise (`n⁻²Σ t → 1/2`, `n⁻³Σ t² → 1/3`; Hansen's Theorem 14.36). -/
theorem trd_design_limit :
    Tendsto (fun n : ℕ => ((1 / (n : ℝ) ^ 2) * ∑ t ∈ range n, (t : ℝ),
      (1 / (n : ℝ) ^ 3) * ∑ t ∈ range n, (t : ℝ) ^ 2)) atTop (𝓝 (1 / 2, 1 / 3)) := by
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => 1 / 2 - (1 / 2) * (1 / (n : ℝ))) atTop
      (𝓝 (1 / 2 - 1 / 2 * 0)) := tendsto_const_nhds.sub (hinv.const_mul _)
  have h2 : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) * (2 - 1 / (n : ℝ)) / 6) atTop
      (𝓝 ((1 - 0) * (2 - 0) / 6)) :=
    ((tendsto_const_nhds.sub hinv).mul (tendsto_const_nhds.sub hinv)).div_const 6
  rw [mul_zero, sub_zero] at h1
  rw [show ((1 : ℝ) - 0) * (2 - 0) / 6 = 1 / 3 by norm_num] at h2
  refine Tendsto.prodMk_nhds (h1.congr' ?_) (h2.congr' ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    rw [smom_sum_id]
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    rw [smom_sum_sq]
    field_simp

/-- Hansen, §16.6, p. 557: `(∫₀¹ X X')⁻¹ = [[4, −6], [−6, 12]]` for `X(r) = (1, r)`, so
`(∫XX')⁻¹ ∫XB = (∫(4 − 6r)B, ∫(−6 + 12r)B) = (detrendA B, detrendD B)` (Hayashi's (9.2.17)). -/
theorem trd_design_inv :
    !![(1 : ℝ), 1 / 2; 1 / 2, 1 / 3] * !![(4 : ℝ), -6; -6, 12] = 1 ∧
      ∀ f : C(unitInterval, ℝ), Matrix.mulVec !![(4 : ℝ), -6; -6, 12] ![wInt f, wLinInt f] =
        ![detrendA f, detrendD f] := by
  refine ⟨?_, fun f => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, detrendA, detrendD]
    ring

/-- Hansen, §16.6, p. 557: in the regression of `Y_t` on `X_t = (1, t)`, `t = 0, …, n − 1`,
`n^{−1/2} D_n β̂ = (n^{−1/2} β̂₀, n^{1/2} β̂₁) →d (∫XX')⁻¹∫XB = (∫(4 − 6r)B, ∫(−6 + 12r)B)`
(`trd_design_inv`), given the FCLT `Z_n ⇒ B = λW`. -/
theorem trd_trend_regression [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, Measurable (Y k)) (lam : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω => (trendIntercept n (fun k => Y k ω) / √(n : ℝ),
      √(n : ℝ) * trendSlope n (fun k => Y k ω))) atTop
      (fun f => (detrendA (lam • f), detrendD (lam • f))) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hJ := trd_joint_of_tendsto (s := fun n ω k => Y k ω / √(n : ℝ))
    (fun n k => (hY k).div_const _) hF
  have hm := hJ.continuous_comp (g := fun p : C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ => p.2)
    continuous_snd
  have hcst : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) =>
      (((n : ℝ) - 1) / (2 * n), 12 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1), 1 / (n : ℝ))) atTop
      (fun _ => ((1 : ℝ) / 2, (12 : ℝ), (0 : ℝ))) :=
    p92_tendstoInMeasure_const p92_tendsto_nuis
  have hK := hm.prodMk_of_tendstoInMeasure_const _ _ _ hcst fun _ => aemeasurable_const
  have hM := hK.continuous_comp trd_continuous_trendCoef
  have hM' := hM.congr (T := fun f => (detrendA (lam • f), detrendD (lam • f)))
    (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => by
    simp only [Function.comp_apply, trdTrendCoef, trdPathMoments, detrendA, detrendD]
    ext <;> simp only <;> ring)
  refine p92_congr_eventually hM' (fun n => ?_) ?_
  · have hc : Continuous fun ξ : ℕ → ℝ => (trendIntercept n ξ / √(n : ℝ),
        √(n : ℝ) * trendSlope n ξ) := by
      unfold trendIntercept trendSlope lagMean
      fun_prop
    exact (hc.measurable.comp (measurable_pi_iff.2 hY)).aemeasurable
  · filter_upwards [eventually_ge_atTop 2] with n hn
    funext ω
    exact (trd_trend_coef_eq hn (fun k => Y k ω)).symm

/-! ### Theorem 16.5: demeaning and detrending -/

/-- `idPath` is the identity: `idPath r = r`. -/
theorem trd_idPath_apply (t : unitInterval) : idPath t = (t : ℝ) := rfl

/-- The Brownian bridge path `V(r) = f(r) − r f(1)` (Hansen, p. 558, `V = B − rB(1)`). -/
noncomputable def trdBridge (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) := f - f 1 • idPath

/-- The bridge map is continuous on the path space. -/
theorem trd_continuous_bridge : Continuous trdBridge :=
  continuous_id.sub (Continuous.smul (f := fun f : C(unitInterval, ℝ) => f 1)
    (g := fun _ => idPath) (continuous_eval_const 1) continuous_const)

/-- Hansen, p. 558: `V(0) = B(0)` (so `V(0) = 0` for a Brownian motion, `trd_bridge_zero_ae`). -/
theorem trd_bridge_zero (f : C(unitInterval, ℝ)) : trdBridge f 0 = f 0 := by
  simp [trdBridge, trd_idPath_apply]

/-- Hansen, p. 558: `V(1) = 0`. -/
theorem trd_bridge_one (f : C(unitInterval, ℝ)) : trdBridge f 1 = 0 := by
  simp [trdBridge, trd_idPath_apply]

/-- Hansen, p. 558: `V(0) = 0` almost surely for `B = λW`. -/
theorem trd_bridge_zero_ae [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    (lam : ℝ) : ∀ᵐ f ∂(wienerMeasure : Measure C(unitInterval, ℝ)), trdBridge (lam • f) 0 = 0 := by
  filter_upwards [def_9_3_zero] with f hf
  simp [trd_bridge_zero, hf]

/-- The bridge map is homogeneous: `V` of `λW` is `λ` times the standard Brownian bridge. -/
theorem trd_bridge_smul (c : ℝ) (f : C(unitInterval, ℝ)) :
    trdBridge (c • f) = c • trdBridge f := by
  ext t
  simp only [trdBridge, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
  ring

/-- Hansen, p. 558: the demeaned Brownian motion has `∫₀¹ B* = 0` (Hayashi's
`wInt_demeanPath`). -/
theorem trd_wInt_demeanPath (f : C(unitInterval, ℝ)) : wInt (demeanPath f) = 0 :=
  wInt_demeanPath f

/-- Hansen, **Theorem 16.5.1** (p. 558): the demeaned process
`Z_n*(r) = n^{−1/2}(Y_{⌊nr⌋} − Ȳ_n)` (polygonal version) converges in distribution to the
demeaned Brownian motion `B*(r) = B(r) − ∫₀¹ B`, given the FCLT `Z_n ⇒ B = λW`. -/
theorem theorem_16_5_1 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (lam : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => (Y k ω - lagMean n (fun j => Y j ω)) / √(n : ℝ)))
      atTop (fun f => demeanPath (lam • f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hJ := trd_joint_of_tendsto (s := fun n ω k => Y k ω / √(n : ℝ))
    (fun n k => (hY k).div_const _) hF
  have hM := hJ.continuous_comp (g := fun p : C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ =>
    p.1 - ContinuousMap.const unitInterval p.2.1)
    (continuous_fst.sub (ContinuousMap.continuous_const'.comp
      (continuous_fst.comp continuous_snd)))
  refine hM.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_of_all _ fun f => rfl)
  simp only [Function.comp_apply, trdMoments]
  rw [← trd_polygonal_const n, ← polygonal_sub]
  congr 1
  funext k
  simp only [Pi.sub_apply, lagMean]
  rw [← Finset.sum_div]
  ring

/-- The detrended residual, scaled: `ξ_k^τ/√n = ξ_k/√n − n^{−1/2}α̂ − (n^{1/2}δ̂)(k/n)`. -/
theorem trd_detrendSeq_div {n : ℕ} (hn : 0 < n) (ξ : ℕ → ℝ) (k : ℕ) :
    detrendSeq n ξ k / √(n : ℝ) = ξ k / √(n : ℝ) - trendIntercept n ξ / √(n : ℝ) -
      √(n : ℝ) * trendSlope n ξ * ((k : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hrr : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt hn'.le).symm
  simp only [detrendSeq]
  generalize trendIntercept n ξ = I
  generalize trendSlope n ξ = S
  generalize √(n : ℝ) = r at hr hrr
  rw [hrr]
  field_simp

/-- Hansen, **Theorem 16.5.2** (p. 558): the detrended process
`Z_n**(r) = n^{−1/2}(Y_{⌊nr⌋} − X_{⌊nr⌋}'β̂)`, `X_t = (1, t)` (polygonal version, Hayashi's
`detrendSeq`), converges in distribution to the detrended Brownian motion
`B**(r) = B(r) − X(r)'(∫XX')⁻¹∫XB` (Hayashi's `detrendPath`, `trd_design_inv`), given the FCLT
`Z_n ⇒ B = λW`. -/
theorem theorem_16_5_2 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (lam : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => detrendSeq n (fun j => Y j ω) k / √(n : ℝ)))
      atTop (fun f => detrendPath (lam • f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hJ := trd_joint_of_tendsto (s := fun n ω k => Y k ω / √(n : ℝ))
    (fun n k => (hY k).div_const _) hF
  have hcst : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) =>
      (((n : ℝ) - 1) / (2 * n), 12 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1), 1 / (n : ℝ))) atTop
      (fun _ => ((1 : ℝ) / 2, (12 : ℝ), (0 : ℝ))) :=
    p92_tendstoInMeasure_const p92_tendsto_nuis
  have hK := hJ.prodMk_of_tendstoInMeasure_const _ _ _ hcst fun _ => aemeasurable_const
  have hTC : Continuous fun q : (C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      trdTrendCoef q.1.2 q.2 :=
    trd_continuous_trendCoef.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hM := hK.continuous_comp (g := fun q : (C(unitInterval, ℝ) × ℝ × ℝ × ℝ × ℝ) ×
      (ℝ × ℝ × ℝ) => q.1.1 - ContinuousMap.const unitInterval (trdTrendCoef q.1.2 q.2).1 -
        (trdTrendCoef q.1.2 q.2).2 • idPath)
    (((continuous_fst.comp continuous_fst).sub (ContinuousMap.continuous_const'.comp
      (continuous_fst.comp hTC))).sub ((continuous_snd.comp hTC).smul continuous_const))
  have hlim : ∀ g : C(unitInterval, ℝ), trdTrendCoef (trdPathMoments g) (1 / 2, 12, 0) =
      (detrendA g, detrendD g) := fun g => by
    simp only [trdTrendCoef, trdPathMoments, detrendA, detrendD]
    ext <;> simp only <;> ring
  have hM' := hM.congr (T := fun f => detrendPath (lam • f))
    (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => by
      simp only [Function.comp_apply, hlim]
      rfl)
  refine p92_congr_eventually hM' (fun n => ?_) ?_
  · have hc : ∀ k, Continuous fun ξ : ℕ → ℝ => detrendSeq n ξ k / √(n : ℝ) := fun k => by
      unfold detrendSeq trendIntercept trendSlope lagMean
      fun_prop
    exact (measurable_polygonal_comp (fun k => (hc k).measurable.comp
      (measurable_pi_iff.2 hY)) n).aemeasurable
  · filter_upwards [eventually_ge_atTop 2] with n hn
    funext ω
    simp only [Function.comp_apply]
    rw [← trd_trend_coef_eq hn, ← trd_polygonal_const n,
      ← trd_polygonal_grid_id (by omega : 0 < n), ← polygonal_smul, ← polygonal_sub,
      ← polygonal_sub]
    congr 1
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [trd_detrendSeq_div (by omega : 0 < n)]

/-- The first-difference detrending map `f ↦ f − f(0) − r(f(1) − f(0))` on paths. -/
noncomputable def trdFirstDiffDetrend (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  f - ContinuousMap.const unitInterval (f 0) - (f 1 - f 0) • idPath

/-- First-difference detrending is continuous on the path space. -/
theorem trd_continuous_firstDiffDetrend : Continuous trdFirstDiffDetrend :=
  (continuous_id.sub (ContinuousMap.continuous_const'.comp (continuous_eval_const 0))).sub
    (Continuous.smul (f := fun f : C(unitInterval, ℝ) => f 1 - f 0) (g := fun _ => idPath)
      ((continuous_eval_const 1).sub (continuous_eval_const 0)) continuous_const)

/-- Hansen, **Theorem 16.5.3** (p. 558): the first-difference detrended process
`Z̃_n(r) = n^{−1/2}(Y_{⌊nr⌋} − Y_0 − (⌊nr⌋/n)(Y_n − Y_0))` (polygonal version) converges in
distribution to the Brownian bridge `V(r) = B(r) − rB(1)`, given the FCLT `Z_n ⇒ B = λW`. The
polygonal path of `Z̃_n` is exactly `trdFirstDiffDetrend Z_n`, so this is continuous mapping. -/
theorem theorem_16_5_3 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (lam : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (n : ℕ) ω => polygonal n (fun k => Y k ω / √(n : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => (Y k ω - Y 0 ω - (k / n) * (Y n ω - Y 0 ω)) / √(n : ℝ)))
      atTop (fun f => trdBridge (lam • f)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hM := hF.continuous_comp trd_continuous_firstDiffDetrend
  have hM' := hM.congr (T := fun f => trdBridge (lam • f))
    (fun _ => ae_of_all _ fun _ => rfl) (by
      filter_upwards [def_9_3_zero] with f hf
      ext t
      simp [trdFirstDiffDetrend, trdBridge, hf])
  refine p92_congr_eventually hM' (fun n => ?_) ?_
  · exact (measurable_polygonal_comp (fun k => ((((hY k).sub (hY 0)).sub
      (measurable_const.mul ((hY n).sub (hY 0)))).div_const _)) n).aemeasurable
  · filter_upwards [eventually_gt_atTop 0] with n hn
    funext ω
    simp only [Function.comp_apply, trdFirstDiffDetrend, polygonal_zero_point,
      polygonal_one_point]
    rw [← trd_polygonal_const n, ← trd_polygonal_grid_id hn, ← polygonal_smul, ← polygonal_sub,
      ← polygonal_sub]
    congr 1
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Hansen, **Theorem 16.5** (p. 558) for a random walk `Y_t = Y_0 + e_1 + ⋯ + e_t` with
strictly stationary ergodic martingale-difference increments (Theorem 16.1, `psp_initial`):
all three conclusions hold with `B = σW`, `σ² = E e_t²`. -/
theorem theorem_16_5_rw [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → ℝ} (hmds : IsMDS P ℱ e)
    (hst : IsStrictlyStationary P e) (herg : IsErgodicProc P e) (hL : MemLp (e 0) 2 P)
    (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {Y : ℕ → Ω → ℝ} (hY0 : Measurable (Y 0))
    (hY : ∀ k ω, Y k ω = Y 0 ω + ∑ i ∈ Finset.range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => (Y k ω - lagMean n (fun j => Y j ω)) / √(n : ℝ))) atTop
      (fun f => demeanPath (√(∫ ω, e 0 ω ^ 2 ∂P) • f)) (fun _ => P) wienerMeasure ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => detrendSeq n (fun j => Y j ω) k / √(n : ℝ))) atTop
      (fun f => detrendPath (√(∫ ω, e 0 ω ^ 2 ∂P) • f)) (fun _ => P) wienerMeasure ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      polygonal n (fun k => (Y k ω - Y 0 ω - (k / n) * (Y n ω - Y 0 ω)) / √(n : ℝ))) atTop
      (fun f => trdBridge (√(∫ ω, e 0 ω ^ 2 ∂P) • f)) (fun _ => P) wienerMeasure := by
  have hgm : ∀ k, Measurable (e k) := fun k =>
    (hmds.1 k).measurable.mono (ℱ.le (k + 1)) le_rfl
  have hYm : ∀ k, Measurable (Y k) := fun k => by
    rw [show Y k = fun ω => Y 0 ω + ∑ i ∈ Finset.range k, e i ω from funext (hY k)]
    exact hY0.add (Finset.measurable_sum _ fun i _ => hgm i)
  have hF := psp_initial hmds hst herg hL hσ hY0 hY
  exact ⟨theorem_16_5_1 hYm _ hF, theorem_16_5_2 hYm _ hF, theorem_16_5_3 hYm _ hF⟩

end Hansen.NonStationaryTimeSeries
