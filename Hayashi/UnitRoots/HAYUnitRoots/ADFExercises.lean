/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.ADFIntercept
import HAYUnitRoots.Exercises
import EMFErgodicStationary.Gordin

/-!
# Augmented Dickey–Fuller tests: review questions, Example 9.2, the trend regression's `(3, 3)`
element

Hayashi, *Econometrics*, §9.3–9.4, pp. 582, 589, 596, 600.

* **Review Question 9.4.4** (`review_9_4_4`): `{Δy_{t−1−j} ε_t}` is a strictly stationary,
  ergodic martingale difference sequence (with respect to the innovations' past), with mean zero;
  for the book's `j = 0` this is the hypothesis of the CLT (9.4.19).
* **Example 9.2** (`example_9_2_rho`): the ADF `ρ^μ` statistic on the printed inputs.
* **Analytical Exercise 6(b)**, the `Z_t` part (`exercise_9_6_b_t`): Phillips' `Z_t ⇒ DF_t`
  for a driftless I(1) process satisfying the FCLT, given consistent `λ̂ →p λ > 0`, `γ̂₀ →p γ₀`.
* The `(3, 3)` element of `(X'X)⁻¹` for the regression on `(1, t, y_{t−1})` is
  `1/Σ (y^τ_{t−1})²` (`adfx_trend_inv33`), the standard error used in the `t^τ` statistic
  (9.3.17)–(9.3.20) (Frisch–Waugh with deterministic regressors `(1, t)`).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology Finset MeynTweedie.LimitTheorems
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.FiniteSampleOLS
open Econometrics.MatrixAlgebra
open scoped Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, **Review Question 9.4.4** (p. 600): for a linear process `Δy = ψ(L)ε` of i.i.d.
white noise, `g_t = Δy_{t−1−j} ε_t` is strictly stationary and ergodic and a martingale difference
sequence with respect to `ℱ_t = σ(ε_s, s ≤ t − 1)`, hence `E g_t = 0` (for `j = 0` the book's
`Δy_{t−1} ε_t`). -/
theorem review_9_4_4 [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (j : ℕ) :
    IsStrictlyStationary P (fun (n : ℕ) ω => asFilt ψ ε ((n : ℤ) - 1 - j) ω * ε n ω) ∧
      IsErgodicProc P (fun (n : ℕ) ω => asFilt ψ ε ((n : ℤ) - 1 - j) ω * ε n ω) ∧
      IsMDS P (gordinFiltration ε hε) (fun (n : ℕ) ω => asFilt ψ ε ((n : ℤ) - 1 - j) ω * ε n ω) ∧
      ∀ n : ℕ, ∫ ω, asFilt ψ ε ((n : ℤ) - 1 - j) ω * ε n ω ∂P = 0 := by
  obtain ⟨hst, herg⟩ := as_iid_int hε hind hid
  set φ : (ℕ → ℝ) → ℝ := fun z => (∑' i, ψ i * z (i + (j + 1))) * z 0 with hφ_def
  have hφ : Measurable φ := (adfc_measurable_coeffShift ψ (j + 1)).mul (measurable_pi_apply 0)
  obtain ⟨hst', herg'⟩ := theorem_14_5 hε hst herg hφ
  have hWm : ∀ t : ℤ, Measurable fun ω => φ (pastPath (procPath ε ω) t) := fun t =>
    hφ.comp (measurable_pi_iff.2 fun i => hε _)
  have e : (fun (n : ℕ) ω => φ (pastPath (procPath ε ω) n)) =
      fun (n : ℕ) ω => asFilt ψ ε ((n : ℤ) - 1 - j) ω * ε n ω := by
    funext n ω
    simp only [hφ_def]
    rw [← adfc_asFilt_past]
    simp only [pastPath, procPath_apply, Nat.cast_zero, sub_zero]
    congr 2
    push_cast
    ring
  have hL := li1_memLp_asFilt hε hind hid hwn hψ
  have hmds : IsMDS P (gordinFiltration ε hε)
      (fun (n : ℕ) ω => asFilt ψ ε ((n : ℤ) - 1 - j) ω * ε n ω) := by
    refine mds_of_indep_mul (h := fun (n : ℕ) => asFilt ψ ε ((n : ℤ) - 1 - j))
      (ε := fun (n : ℕ) => ε n) (fun k => ?_) (fun k => ?_)
      (fun k => (hwn.1.1 _).integrable one_le_two) (fun k => (hL _).integrable_mul (hwn.1.1 _))
      (fun k => gar_indep_past hε hind (by omega)) (fun k => hwn.2.1 _)
    · have hm := (gar_measurable_info ψ ε ((k : ℤ) - 1 - j)).mono
        (gordin_info_mono ε (show (k : ℤ) - 1 - j ≤ (k : ℤ) - 1 by omega)) le_rfl
      exact hm.stronglyMeasurable
    · have hm : Measurable[gordinInfo ε (k : ℤ)] fun ω => pastPath (procPath ε ω) k 0 :=
        (measurable_pi_apply 0).comp (comap_measurable (fun ω => pastPath (procPath ε ω) (k : ℤ)))
      have e0 : (fun ω => pastPath (procPath ε ω) (k : ℤ) 0) = ε k := by
        funext ω; simp [pastPath]
      rw [e0] at hm
      have : gordinInfo ε (k : ℤ) = gordinFiltration ε hε (k + 1) := by
        change gordinInfo ε (k : ℤ) = gordinInfo ε (((k + 1 : ℕ) : ℤ) - 1)
        congr 1
        push_cast
        ring
      rw [this] at hm
      exact hm.stronglyMeasurable
  refine ⟨?_, ?_, hmds, fun n => mds_integral_eq_zero hmds n⟩
  · rw [← e]; exact stat_restrict hWm hst'
  · rw [← e]; exact erg_restrict herg'

/-- Hayashi, **Example 9.2** (p. 596): on the printed inputs the ADF `ρ^μ` statistic is
`221 × (0.97705 − 1)/(1 + 0.20) = −4.226625` (printed `−4.22`; corrections 18). -/
theorem example_9_2_rho : (221 : ℝ) * (0.97705 - 1) / (1 + 0.20) = -4.226625 := by norm_num

/-- Hayashi, **Example 9.2** (p. 596): the `t^μ` statistic `(0.97705 − 1)/0.0162 ≈ −1.42`
(`−1.4166…` on the printed inputs). -/
theorem example_9_2_t : -1.42 < ((0.97705 : ℝ) - 1) / 0.0162 ∧
    ((0.97705 : ℝ) - 1) / 0.0162 < -1.41 := by
  constructor <;> norm_num

/-- The deterministic regressors `(1, t)`, `t = 0, …, T − 1`. -/
noncomputable def adfxTrendD (T : ℕ) : Matrix (Fin T) (Fin 2) ℝ :=
  Matrix.of fun t i => if i = 0 then 1 else (t : ℝ)

/-- `(1, t)` has full column rank for `T ≥ 2`. -/
theorem adfx_trendD_det {T : ℕ} (hT : 2 ≤ T) :
    ((adfxTrendD T)ᵀ * adfxTrendD T).det ≠ 0 := by
  rw [alg_gram_det_ne_zero_iff]
  intro d hd
  have h0 := congrFun hd ⟨0, by omega⟩
  have h1 := congrFun hd ⟨1, by omega⟩
  simp [adfxTrendD, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  funext i
  fin_cases i
  · simpa using h0
  · simp only [Fin.mk_one, Pi.zero_apply]; linarith

/-- Detrending is the annihilator of `(1, t)`: `M_{(1,t)} y = y^τ`. -/
theorem adfx_ann_trend {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) :
    annMat (adfxTrendD T) *ᵥ (fun t : Fin T => y t) = fun t : Fin T => detrendSeq T y t := by
  set c : Fin 2 → ℝ := ![trendIntercept T y, trendSlope T y] with hc
  have hDc : ∀ t : Fin T, (adfxTrendD T *ᵥ c) t = trendIntercept T y + trendSlope T y * t := by
    intro t
    simp [adfxTrendD, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc]
    ring
  have hres : (fun t : Fin T => y t) - adfxTrendD T *ᵥ c = fun t : Fin T => detrendSeq T y t := by
    funext t
    simp only [Pi.sub_apply, hDc, detrendSeq]
    ring
  have hne : (adfxTrendD T)ᵀ *ᵥ ((fun t : Fin T => y t) - adfxTrendD T *ᵥ c) = 0 := by
    rw [hres]
    funext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, adfxTrendD, Matrix.of_apply]
      simp only [Fin.zero_eta, ↓reduceIte, one_mul, Pi.zero_apply]
      rw [Fin.sum_univ_eq_sum_range (fun k => detrendSeq T y k) T]
      exact detrend_normal_one hT y
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, adfxTrendD, Matrix.of_apply]
      simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Pi.zero_apply]
      rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) * detrendSeq T y k) T]
      exact detrend_normal_t hT y
  have hcoef := alg_normal_eq_unique' _ (adfx_trendD_det hT) _ hne
  rw [← (alg_resid_eq_ann _ _).1, olsResid, ← hcoef, hres]

/-- The `(3, 3)` element of `(X'X)⁻¹` for the regression of `y_t` on `(1, t − 1, y_{t−1})`
(Hayashi, (9.3.17)–(9.3.20), p. 582, and Analytical Exercise 3): it is `1/Σ (y^τ_{t−1})²`, so the
`t^τ`-value is `(ρ̂^τ − 1)/(s/√Σ (y^τ_{t−1})²)` (`dfTTau`). -/
theorem adfx_trend_inv33 {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) :
    (((adfDesignD (adfxTrendD T) (0 : Matrix (Fin T) (Fin 0) ℝ) (fun t => y t))ᵀ *
      adfDesignD (adfxTrendD T) (0 : Matrix (Fin T) (Fin 0) ℝ) (fun t => y t))⁻¹)
        (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0)) =
      1 / ∑ k ∈ range T, detrendSeq T y k ^ 2 := by
  have hD := adfx_trendD_det hT
  rw [(adfd_coef_eq (adfxTrendD T) (0 : Matrix (Fin T) (Fin 0) ℝ) (fun t => y t) 0 hD).2,
    adfx_ann_trend hT, Matrix.mul_zero]
  set v : Fin T → ℝ := fun t : Fin T => detrendSeq T y t with hv
  have hsum : v ⬝ᵥ v = ∑ k ∈ range T, detrendSeq T y k ^ 2 := by
    simp only [hv, dotProduct, ← sq]
    exact Fin.sum_univ_eq_sum_range (fun k => detrendSeq T y k ^ 2) T
  have hT0 : 0 < Fintype.card (Fin T) := by simp; omega
  have hG : (adfG (0 : Matrix (Fin T) (Fin 0) ℝ)).det ≠ 0 := by simp
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTr : (T : ℝ) ≠ 0 := by positivity
  by_cases h0 : ∑ k ∈ range T, detrendSeq T y k ^ 2 = 0
  · rw [h0, div_zero]
    have hX : ((adfDesign (0 : Matrix (Fin T) (Fin 0) ℝ) v)ᵀ *
        adfDesign (0 : Matrix (Fin T) (Fin 0) ℝ) v).det = 0 := by
      have hv0 : v = 0 := by
        have : v ⬝ᵥ v = 0 := by rw [hsum, h0]
        exact dotProduct_self_eq_zero.1 this
      rw [hv0]
      simp [adfDesign]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hX]; exact not_isUnit_zero)]
    rfl
  · have hDen : adfDen (0 : Matrix (Fin T) (Fin 0) ℝ) v ≠ 0 := by
      simp only [adfDen, adfA, Fintype.card_fin]
      have : (adfM (0 : Matrix (Fin T) (Fin 0) ℝ) v ⬝ᵥ
          ((adfG (0 : Matrix (Fin T) (Fin 0) ℝ))⁻¹ *ᵥ adfM 0 v)) = 0 := by
        simp [dotProduct]
      rw [this, mul_zero, sub_zero, hsum]
      exact mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hTr)) h0
    have h4 := (adf_ols_null (0 : Matrix (Fin T) (Fin 0) ℝ) v 0 0 hT0 hG hDen).2.2.2.1
    rw [h4]
    simp only [adfDen, adfA, Fintype.card_fin]
    have : (adfM (0 : Matrix (Fin T) (Fin 0) ℝ) v ⬝ᵥ
        ((adfG (0 : Matrix (Fin T) (Fin 0) ℝ))⁻¹ *ᵥ adfM 0 v)) = 0 := by
      simp [dotProduct]
    rw [this, mul_zero, sub_zero, hsum]
    field_simp

/-- Hayashi, **(9.4.19)**, p. 589, for any lag `j` (the book's `j = 0`): the second element of
`c_T`, `T^{−1/2} Σ_t Δy_{t−1−j} ε_t`, converges in distribution to `N(0, γ₀ σ²)`,
`γ₀ = E(Δy_t)²`, `σ² = E ε_t²` (the ergodic stationary martingale-difference CLT, F5's
`mdsclt_scalar`, applied to Review Question 9.4.4). -/
theorem eq_9_4_19 [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hind : iIndepFun ε P) (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (hwn : IsWhiteNoise P ε)
    {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (j : ℕ) {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {Zl : Ω' → ℝ}
    (hZ : HasLaw Zl (gaussianReal 0 ((∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P) *
      ∫ ω, ε 0 ω ^ 2 ∂P).toNNReal) Q) :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      ∑ k ∈ range n, asFilt ψ ε ((k : ℤ) - 1 - j) ω * ε k ω) atTop Zl (fun _ => P) Q := by
  obtain ⟨hst, herg, hmds, -⟩ := review_9_4_4 hε hind hid hwn hψ j
  have hL := li1_memLp_asFilt hε hind hid hwn hψ
  obtain ⟨hst0, herg0⟩ := as_iid_int hε hind hid
  have hint : Integrable (ε 0) P := (hwn.1.1 0).integrable one_le_two
  obtain ⟨hust, -⟩ := (theorem_14_6 hε hst0 herg0 hint hψ).2
  have hum : ∀ t, Measurable (asFilt ψ ε t) := li1_measurable_asFilt hε ψ
  set s : ℤ := ((0 : ℕ) : ℤ) - 1 - j with hs
  -- `E g_0² = E u_s² E ε_0² = γ₀ σ²`
  have hI := gar_indep_past hε hind (r := 0) (s := -1) (by norm_num)
  have hle : MeasurableSpace.comap (asFilt ψ ε s) inferInstance ≤ gordinInfo ε (-1) :=
    ((gar_measurable_info ψ ε s).mono (gordin_info_mono ε (by omega)) le_rfl).comap_le
  have hind' : IndepFun (ε 0) (asFilt ψ ε s) P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right hI hle)
  have hsqm : Measurable fun x : ℝ => x ^ 2 := measurable_id.pow_const 2
  have hsq := (hind'.comp hsqm hsqm).symm
  have hvar : ∫ ω, (asFilt ψ ε s ω * ε 0 ω) ^ 2 ∂P =
      (∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P) * ∫ ω, ε 0 ω ^ 2 ∂P := by
    have e1 : (fun ω => (asFilt ψ ε s ω * ε 0 ω) ^ 2) =
        ((fun x : ℝ => x ^ 2) ∘ asFilt ψ ε s) * ((fun x : ℝ => x ^ 2) ∘ ε 0) := by
      funext ω; simp [mul_pow]
    rw [e1, hsq.integral_mul_eq_mul_integral
      (hsqm.comp (hum s)).aestronglyMeasurable (hsqm.comp (hε 0)).aestronglyMeasurable]
    have e2 : ∫ ω, ((fun x : ℝ => x ^ 2) ∘ asFilt ψ ε s) ω ∂P = ∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P :=
      ((stat_identDistrib hum hust s).comp hsqm).integral_eq
    simp only [Function.comp_apply] at e2 ⊢
    rw [e2]
  have hg0 : MemLp (fun ω => asFilt ψ ε s ω * ε 0 ω) 2 P := by
    refine (memLp_two_iff_integrable_sq ((hum s).mul (hε 0)).aestronglyMeasurable).2 ?_
    have hi := hsq.integrable_mul ((hL s).integrable_sq) ((hwn.1.1 0).integrable_sq)
    refine hi.congr (ae_of_all _ fun ω => ?_)
    simp [mul_pow]
  have hZ' : HasLaw Zl (gaussianReal 0 (∫ ω, (fun ω => asFilt ψ ε ((0 : ℕ) - 1 - j) ω *
      ε ((0 : ℕ) : ℤ) ω) ω ^ 2 ∂P).toNNReal) Q := by
    have e : ∫ ω, (fun ω => asFilt ψ ε ((0 : ℕ) - 1 - j) ω * ε ((0 : ℕ) : ℤ) ω) ω ^ 2 ∂P =
        (∫ ω, asFilt ψ ε 0 ω ^ 2 ∂P) * ∫ ω, ε 0 ω ^ 2 ∂P := by
      rw [← hvar]; rfl
    rw [e]; exact hZ
  exact mdsclt_scalar hmds hst herg hg0 hZ'

set_option maxHeartbeats 1000000 in
-- elaborating the `df_limit` instance through the moment map needs more heartbeats
/-- Hayashi, **Analytical Exercise 6(b)** (p. 611), `Z_t ⇒ DF_t`: for a driftless I(1) process
satisfying the FCLT (`λ > 0`, `γ₀ > 0`) and consistent estimators `λ̂ →p λ`, `γ̂₀ →p γ₀`,
Phillips' `Z_t = (s/λ̂) t − ½(T σ̂_ρ̂/(s λ̂))(λ̂² − γ̂₀)` converges to `DF_t`. -/
theorem exercise_9_6_b_t [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : 0 < lam) {γ0 : ℝ} (hγ : 0 < γ0)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) {l g0 : ℕ → Ω → ℝ} (hlm : ∀ T, Measurable (l T))
    (hg0m : ∀ T, Measurable (g0 T)) (hl : TendstoInMeasure P l atTop (fun _ => lam))
    (hg0 : TendstoInMeasure P g0 atTop (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => phZt T (fun k => ξ k ω) (l T ω) (g0 T ω))
      atTop dfTLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2' : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
  have hY := prop92_base_of_fclt hξm lam γ0 hF hq
  have hJ := hY.prodMk_of_tendstoInMeasure_const _ (fun T ω => (l T ω, g0 T ω)) _
    (theorem_6_6_pair (g := id) hl hg0 continuousAt_id)
    (fun T => ((hlm T).prodMk (hg0m T)).aemeasurable)
  have ha : Continuous fun w : DFSpace × (ℝ × ℝ) => (prop92Map w.1).1 :=
    continuous_fst.comp (continuous_prop92Map.comp continuous_fst)
  have hn : Continuous fun w : DFSpace × (ℝ × ℝ) =>
      (prop92Map w.1).2.1 - 1 / 2 * (w.2.1 ^ 2 - w.2.2) :=
    (continuous_fst.comp (continuous_snd.comp (continuous_prop92Map.comp continuous_fst))).sub
      (continuous_const.mul (((continuous_fst.comp continuous_snd).pow 2).sub
        (continuous_snd.comp continuous_snd)))
  have hd : Continuous fun w : DFSpace × (ℝ × ℝ) => w.2.1 * √((prop92Map w.1).1) :=
    (continuous_fst.comp continuous_snd).mul (Real.continuous_sqrt.comp ha)
  have hm : ∀ T, Measurable fun ω => phZt T (fun k => ξ k ω) (l T ω) (g0 T ω) := fun T => by
    have h1 : Continuous fun y : ℕ → ℝ => ∑ k ∈ range T, y (k + 1) * y k :=
      continuous_finsetSum _ fun k _ => (continuous_apply _).mul (continuous_apply _)
    have h2 : Continuous fun y : ℕ → ℝ => ∑ k ∈ range T, y k ^ 2 :=
      continuous_finsetSum _ fun k _ => (continuous_apply _).pow 2
    have hρm : Measurable fun y : ℕ → ℝ => dfRho T y := h1.measurable.div h2.measurable
    have hs : Measurable fun y : ℕ → ℝ => dfS2 T y :=
      measurable_const.mul (Finset.measurable_sum _ fun k _ =>
        ((measurable_pi_apply _).sub (hρm.mul (measurable_pi_apply _))).pow_const 2)
    have hse : Measurable fun y : ℕ → ℝ => phSE T y :=
      (Real.continuous_sqrt.measurable.comp hs).div
        (Real.continuous_sqrt.measurable.comp h2.measurable)
    have hy := measurable_pi_iff.2 hξm
    unfold phZt
    exact (((Real.continuous_sqrt.measurable.comp (hs.comp hy)).div (hlm T)).mul
      ((df_measurable_t_stat T).comp hy)).sub
      ((measurable_const.mul ((measurable_const.mul (hse.comp hy)).div
        ((Real.continuous_sqrt.measurable.comp (hs.comp hy)).mul (hlm T)))).mul
        (((hlm T).pow_const 2).sub (hg0m T)))
  have hD := ex6_denominators hξm hlam.ne' hγ hF hq
  have hL := df_limit hJ (H := fun w => ((prop92Map w.1).2.1 - 1 / 2 * (w.2.1 ^ 2 - w.2.2)) /
      (w.2.1 * √((prop92Map w.1).1))) (hn.measurable.div hd.measurable) ?_ hD
    (fun T => (hm T).aemeasurable)
    (R := fun (T : ℕ) ω => phZt T (fun k => ξ k ω) (l T ω) (g0 T ω)) ?_
  · refine hL.congr (fun _ => ae_of_all _ fun _ => rfl) ?_
    filter_upwards [def_9_3_zero] with f hf0
    simp only [prop92Map_limit, hf0, dfTLimit, id]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]
    rcases eq_or_ne (√(wSqInt f)) 0 with hw | hw
    · simp [hw]
    · field_simp
      ring
  · refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_eq_zero
    by_contra hne
    apply hf
    refine hn.continuousAt.div hd.continuousAt ?_
    simp only [prop92Map_limit, id]
    refine mul_ne_zero hlam.ne' ?_
    have hw0 : 0 ≤ wSqInt f := intervalIntegral.integral_nonneg zero_le_one fun r _ => sq_nonneg _
    exact (Real.sqrt_pos.2 (mul_pos (by positivity) (lt_of_le_of_ne hw0 (Ne.symm hne)))).ne'
  · filter_upwards [eventually_ge_atTop 2] with T hT ω hω
    have h1 : urSq T (fun k => ξ k ω) ≠ 0 := left_ne_zero_of_mul hω
    have h2 : dfS2 T (fun k => ξ k ω) ≠ 0 := right_ne_zero_of_mul hω
    have hs0 : √(dfS2 T (fun k => ξ k ω)) ≠ 0 := by
      intro h0
      apply h2
      rcases Real.sqrt_eq_zero'.1 h0 |>.lt_or_eq with hlt | heq
      · exfalso
        have : 0 ≤ dfS2 T (fun k => ξ k ω) := by
          unfold dfS2
          have hT1 : (0 : ℝ) ≤ (T : ℝ) - 1 := by
            have : (2 : ℝ) ≤ T := by exact_mod_cast hT
            linarith
          exact mul_nonneg (one_div_nonneg.2 hT1) (sum_nonneg fun k _ => sq_nonneg _)
        linarith
      · exact heq
    rw [exercise_9_6_a_t (by omega) _ h1 h2, eq_9_3_7 (by omega) _ h1]
    change _ = ((prop92Map (baseStats T (fun k => ξ k ω / √(T : ℝ)),
      nuisStat T (incrSq T (fun k => ξ k ω)))).2.1 - 1 / 2 * (l T ω ^ 2 - g0 T ω)) /
      (l T ω * √((prop92Map (baseStats T (fun k => ξ k ω / √(T : ℝ)),
        nuisStat T (incrSq T (fun k => ξ k ω)))).1))
    rw [← prop92Stats_eq_map hT]
    simp only [prop92Stats]
    set c := urCross T (fun k => ξ k ω) (fun k => ξ k ω)
    set a := √(urSq T (fun k => ξ k ω))
    set r := √(dfS2 T (fun k => ξ k ω))
    have hr1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hs0
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination (c * (l T ω)⁻¹ * a⁻¹) * hr1

/-- Hayashi, **Review Question 9.3.5(b)** (p. 584), consistency of the DF `t` test against
zero-mean I(0) alternatives: for a strictly stationary ergodic `y` with `E y_0² > 0` and
`|E(y_1 y_0)| < E y_0²`, almost surely `s² → γ₀ − γ₁²/γ₀ > 0` (the hint's positive limit of `s`)
and `t → −∞`. -/
theorem review_9_3_5_b [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ} (hym : ∀ t, Measurable (y t))
    (hst : IsStrictlyStationary P y) (herg : IsErgodicProc P y) (hL : MemLp (y 0) 2 P)
    (hpos : 0 < ∫ ω, y 0 ω ^ 2 ∂P) (hlt : ∫ ω, y 1 ω * y 0 ω ∂P < ∫ ω, y 0 ω ^ 2 ∂P)
    (hgt : -∫ ω, y 0 ω ^ 2 ∂P < ∫ ω, y 1 ω * y 0 ω ∂P) :
    0 < (∫ ω, y 0 ω ^ 2 ∂P) - (∫ ω, y 1 ω * y 0 ω ∂P) ^ 2 / ∫ ω, y 0 ω ^ 2 ∂P ∧
    ∀ᵐ ω ∂P, Tendsto (fun T => dfS2 T (fun k => y k ω)) atTop
        (𝓝 ((∫ ω, y 0 ω ^ 2 ∂P) - (∫ ω, y 1 ω * y 0 ω ∂P) ^ 2 / ∫ ω, y 0 ω ^ 2 ∂P)) ∧
      Tendsto (fun T => dfT T (fun k => y k ω)) atTop atBot := by
  set γ1 := ∫ ω, y 1 ω * y 0 ω ∂P with hγ1
  set γ0 := ∫ ω, y 0 ω ^ 2 ∂P with hγ0
  have hv : 0 < γ0 - γ1 ^ 2 / γ0 := by
    rw [sub_pos, div_lt_iff₀ hpos]
    nlinarith
  refine ⟨hv, ?_⟩
  have hL1 : MemLp (y 1) 2 P := (stat_identDistrib hym hst 1).memLp_iff.2 hL
  have hφ1 : Measurable fun x : ℕ → ℝ => x 1 * x 0 :=
    (measurable_pi_apply 1).mul (measurable_pi_apply 0)
  have hφ2 : Measurable fun x : ℕ → ℝ => x 0 ^ 2 := (measurable_pi_apply 0).pow_const 2
  have h1 := ergthm_path hym hst herg hφ1 (hL1.integrable_mul hL)
  have h2 := ergthm_path hym hst herg hφ2 hL.integrable_sq
  filter_upwards [h1, h2, review_9_3_5_a hym hst herg hL hpos hlt] with ω hω1 hω2 hρ
  have hA : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ range n, y (t + 1) ω * y t ω) atTop
      (𝓝 γ1) := by
    simpa only [procPath, tshift, add_zero, add_comm 1] using hω1
  have hB : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ range n, y t ω ^ 2) atTop (𝓝 γ0) := by
    simpa only [procPath, tshift, add_zero] using hω2
  have hB' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ range n, y (t + 1) ω ^ 2) atTop
      (𝓝 γ0) := by
    have := adfb_cesaro_shift (v := fun t => y t ω ^ 2) hB 1
    exact this
  have hTT : Tendsto (fun T : ℕ => (T : ℝ) / ((T : ℝ) - 1)) atTop (𝓝 1) := by
    have h1' : Tendsto (fun T : ℕ => (T : ℝ) - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2' : Tendsto (fun T : ℕ => 1 + 1 / ((T : ℝ) - 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h1')
    rw [add_zero] at h2'
    refine h2'.congr' ?_
    filter_upwards [h1'.eventually_gt_atTop 0] with T hT
    field_simp
    ring
  set r := γ1 / γ0 with hr
  have hs2 : Tendsto (fun T => dfS2 T (fun k => y k ω)) atTop (𝓝 (γ0 - γ1 ^ 2 / γ0)) := by
    have hlim := hTT.mul ((hB'.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul (hρ.1.mul hA))).add
      ((hρ.1.pow 2).mul hB))
    have e : 1 * (γ0 - 2 * (r * γ1) + r ^ 2 * γ0) = γ0 - γ1 ^ 2 / γ0 := by
      rw [hr]; field_simp; ring
    rw [e] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with T hT
    have hT0 : (T : ℝ) ≠ 0 := by positivity
    have hT1 : (T : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < T := by exact_mod_cast hT
      linarith
    unfold dfS2
    set ρ := dfRho T (fun k => y k ω)
    have hexp : ∑ k ∈ range T, (y (k + 1) ω - ρ * y k ω) ^ 2 = ∑ k ∈ range T, y (k + 1) ω ^ 2 -
        2 * (ρ * ∑ k ∈ range T, y (k + 1) ω * y k ω) + ρ ^ 2 * ∑ k ∈ range T, y k ω ^ 2 := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [hexp]
    field_simp
  refine ⟨hs2, ?_⟩
  -- `t = √T · (ρ̂ − 1) √(T⁻¹Σy²)/s`
  have hx : Tendsto (fun T => (dfRho T (fun k => y k ω) - 1) *
      √((T : ℝ)⁻¹ * ∑ t ∈ range T, y t ω ^ 2) / √(dfS2 T (fun k => y k ω))) atTop
      (𝓝 ((r - 1) * √γ0 / √(γ0 - γ1 ^ 2 / γ0))) :=
    ((hρ.1.sub_const 1).mul ((Real.continuous_sqrt.tendsto _).comp hB)).div
      ((Real.continuous_sqrt.tendsto _).comp hs2) (Real.sqrt_pos.2 hv).ne'
  have hneg : (r - 1) * √γ0 / √(γ0 - γ1 ^ 2 / γ0) < 0 := by
    have hr1 : r - 1 < 0 := by
      rw [hr, div_sub_one hpos.ne']; exact div_neg_of_neg_of_pos (by linarith) hpos
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hr1 (Real.sqrt_pos.2 hpos))
      (Real.sqrt_pos.2 hv)
  refine (rq_sqrt_mul_atBot hneg hx).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  unfold dfT
  have e : √(∑ k ∈ range T, y k ω ^ 2) = √(T : ℝ) * √((T : ℝ)⁻¹ * ∑ t ∈ range T, y t ω ^ 2) := by
    rw [← Real.sqrt_mul hTp.le]
    congr 1
    field_simp
  rw [e]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

end Hayashi.UnitRoots
