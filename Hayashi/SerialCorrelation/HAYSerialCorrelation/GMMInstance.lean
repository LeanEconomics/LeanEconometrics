/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSerialCorrelation.EstimatingAR
import HAYSerialCorrelation.ForwardFX
import HAYSerialCorrelation.GMMSerialTests

/-!
# A GMM model with serially correlated moments (non-vacuity of Assumption 3.5′)

Hayashi, *Econometrics* (2000), §6.6, p. 406: Assumptions 3.1–3.4 together with Assumption 3.5′
are jointly satisfiable with genuinely serially correlated `g_t`. The model: `y_t = δ + u_t`
with `δ = 0`, a constant regressor and instrument `z_t = x_t = 1`, and an MA(1) error
`u_t = e_t + e_{t−1}/2` with `e_t` i.i.d. `N(0, 1)` (the coordinates of `ℝ^ℤ`). Then
`g_t = u_t` has `Γ₀ = 5/4`, `Γ₁ = 1/2 ≠ 0` (`gmminst_autocov`), and Gordin's condition holds
because `E(u_t | e_{t−2}, e_{t−3}, …) = 0` (the forecast-error argument of §6.8 with horizon
`2`, `eq_6_8_5`). The long-run variance is `S = 9/4`, nonsingular. Hence all hypotheses of
`prop_6_6_normal`, `prop_6_6_J`, `prop_6_6_t`, `prop_6_6_wald` and `prop_6_6_C` (apart from the
order condition `K > L` of the `J` and `C` tests) hold (`gmminst_assumptions`).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM

/-- The sample space `ℝ^ℤ` with i.i.d. `N(0, 1)` coordinates. -/
noncomputable abbrev gmminstP : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ => gaussianReal 0 1

/-- The innovations `e_t`, the coordinates. -/
abbrev gmminstE : ℤ → (ℤ → ℝ) → ℝ := fun t ω => ω t

/-- The MA(1) weights `(1, 1/2)`. -/
noncomputable def gmminstTh (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then 1 / 2 else 0

/-- The MA(1) error `u_t = e_t + e_{t−1}/2`. -/
noncomputable def gmminstU : ℤ → (ℤ → ℝ) → ℝ :=
  fun t ω => 0 + ∑ k ∈ Finset.range (1 + 1), gmminstTh k * gmminstE (t - k) ω

/-- The constant regressor and instrument `1`. -/
noncomputable def gmminstX : ℕ → (ℤ → ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ => EuclideanSpace.single 0 1

/-- The dependent variable `y_t = u_t` (`δ = 0`). -/
noncomputable def gmminstY : ℕ → (ℤ → ℝ) → ℝ := fun t => gmminstU t

/-- `g_t = x_tu_t` as a process on `ℤ`. -/
noncomputable def gmminstG : ℤ → (ℤ → ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun t ω => gmminstU t ω • EuclideanSpace.single 0 1

/-- The information `I_t = σ(e_s : s ≤ t − 2)`. -/
noncomputable abbrev gmminstF (t : ℤ) : MeasurableSpace (ℤ → ℝ) := arInfo gmminstE (t - 1)

theorem gmminst_u_eq (t : ℤ) (ω : ℤ → ℝ) : gmminstU t ω = ω t + 1 / 2 * ω (t - 1) := by
  simp [gmminstU, gmminstE, gmminstTh, Finset.sum_range_succ]

theorem gmminst_meas_u (t : ℤ) : Measurable (gmminstU t) := by
  have : gmminstU t = fun ω : ℤ → ℝ => ω t + 1 / 2 * ω (t - 1) := funext (gmminst_u_eq t)
  rw [this]
  fun_prop

/-- `u_t` is strictly stationary and ergodic (a window function of i.i.d. innovations). -/
theorem gmminst_stat_erg : IsStrictlyStationary gmminstP gmminstU ∧
    IsErgodicProc gmminstP gmminstU := by
  obtain ⟨hm, hind, hid⟩ := as_gaussian_iid
  obtain ⟨hs, he⟩ := as_iid_int hm hind hid
  have hφ : Measurable fun z : ℕ → ℝ => 0 + ∑ k ∈ Finset.range (1 + 1), gmminstTh k * z k := by
    fun_prop
  exact theorem_14_5 (Y := gmminstE) hm hs he hφ

/-- The autocovariances of `u_t`: `γ₀ = 5/4`, `γ₁ = 1/2`, `γ_j = 0` for `j ≥ 2`. -/
theorem gmminst_autocov : IsCovStationary gmminstP gmminstU ∧
    autocov gmminstP gmminstU 0 = 5 / 4 ∧ autocov gmminstP gmminstU 1 = 1 / 2 ∧
    ∀ j : ℕ, 2 ≤ j → autocov gmminstP gmminstU j = 0 := by
  obtain ⟨hwn, h1⟩ := as_gaussian_whiteNoise
  have hθ : ∀ j : ℕ, autocov gmminstP gmminstU j = if j ≤ 1 then
      autocov gmminstP gmminstE 0 * ∑ k ∈ Finset.range (1 - j + 1),
        gmminstTh (j + k) * gmminstTh k else 0 := fun j => by
    have := eq_6_1_2 hwn 0 gmminstTh 1 0 j
    rw [show (0 : ℤ) + (j : ℤ) = j from zero_add _] at this
    exact this
  have hL : MemLp (gmminstU 0) 2 gmminstP := by
    obtain ⟨hwn', -⟩ := as_gaussian_whiteNoise
    have e : gmminstU 0 = fun ω => gmminstE 0 ω + 1 / 2 * gmminstE (0 - 1) ω :=
      funext (gmminst_u_eq 0)
    rw [e]
    exact (hwn'.1.1 0).add ((hwn'.1.1 _).const_mul _)
  refine ⟨covstat_of_stationary gmminst_meas_u gmminst_stat_erg.1 hL, ?_, ?_, fun j hj => ?_⟩
  · have := hθ 0
    simp [Finset.sum_range_succ, gmminstTh, h1] at this
    linarith
  · have := hθ 1
    simp [gmminstTh, h1] at this
    linarith
  · rw [hθ j]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)

/-- `E(u_t | I_t) = 0` with `I_t = σ(e_s : s ≤ t − 2)`, and `u_t` is known at `t + 2`. -/
theorem gmminst_forecast :
    Monotone gmminstF ∧ (∀ t, gmminstF t ≤ MeasurableSpace.pi) ∧
      (∀ t, Measurable[gmminstF (t + (2 : ℕ))] (gmminstU t)) ∧
      ∀ t, gmminstP[gmminstU t | gmminstF t] =ᵐ[gmminstP] 0 := by
  obtain ⟨hm, hind, -⟩ := as_gaussian_iid
  obtain ⟨hwn, -⟩ := as_gaussian_whiteNoise
  refine ⟨fun a b h => arest_info_mono gmminstE (by omega), fun t => arest_info_le hm _,
    fun t => ?_, fun t => ?_⟩
  · have e : gmminstU t = fun ω => gmminstE t ω + 1 / 2 * gmminstE (t - 1) ω :=
      funext (gmminst_u_eq t)
    rw [e]
    exact (arest_meas_eps gmminstE (by push_cast; omega)).add
      (measurable_const.mul (arest_meas_eps gmminstE (by push_cast; omega)))
  · have hle := arest_info_le hm (t - 1)
    have hind0 : Indep (MeasurableSpace.comap (gmminstE t) inferInstance) (gmminstF t)
        gmminstP := indep_of_indep_of_le_right (arest_indep hm hind t)
          (arest_info_mono gmminstE (by omega))
    have hind1 : Indep (MeasurableSpace.comap (gmminstE (t - 1)) inferInstance) (gmminstF t)
        gmminstP := arest_indep hm hind (t - 1)
    have c0 := condExp_indep_eq (hm t).comap_le hle (comap_measurable _).stronglyMeasurable hind0
    have c1 := condExp_indep_eq (hm (t - 1)).comap_le hle (comap_measurable _).stronglyMeasurable
      hind1
    have hi : ∀ s, Integrable (gmminstE s) gmminstP := fun s => (hwn.1.1 s).integrable one_le_two
    have e : gmminstU t = gmminstE t + (1 / 2 : ℝ) • gmminstE (t - 1) := by
      funext ω
      simp [gmminst_u_eq, gmminstE]
    rw [e]
    refine (condExp_add (hi t) ((hi _).smul _) _).trans ?_
    filter_upwards [c0, c1, condExp_smul (1 / 2 : ℝ) (gmminstE (t - 1)) (gmminstF t)]
      with ω h0 h1 h2
    simp only [Pi.add_apply, h0, h2, Pi.smul_apply, h1, hwn.2.1, smul_eq_mul, mul_zero,
      add_zero, Pi.zero_apply]

/-- The vector process `g_t` has the information of `u_t`: `σ(g_s : s ≤ t) ≤ σ(u_s : s ≤ t)`. -/
theorem gmminst_info_le (t : ℤ) : gordinInfo gmminstG t ≤ gordinInfo gmminstU t := by
  have hf : Measurable fun v : ℕ → ℝ => fun j => v j • (EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 1)) := by fun_prop
  have : (fun ω => pastPath (procPath gmminstG ω) t) =
      (fun v : ℕ → ℝ => fun j => v j • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) ∘
        fun ω => pastPath (procPath gmminstU ω) t := rfl
  rw [gordinInfo, gordinInfo, this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hf.comap_le

/-- Hayashi, Assumption 3.5′ (p. 406), non-vacuity: the MA(1)-error model satisfies Assumptions
3.1–3.4 (`GMMAssumptions`), Gordin's condition for `g_t` (as `prop_6_6_normal` states it), with
`Γ₁ = 1/2 ≠ 0` (serial correlation) and long-run variance `S = 9/4` (nonsingular). -/
theorem gmminst_assumptions :
    GMMAssumptions gmminstP gmminstY gmminstX gmminstX 0 ∧
      (∀ t : ℕ, gmminstG t = gmmG gmminstY gmminstX gmminstX 0 t) ∧
      (∀ t, Measurable (gmminstG t)) ∧ IsStrictlyStationary gmminstP gmminstG ∧
      IsErgodicProc gmminstP gmminstG ∧ MemLp (gmminstG 0) 2 gmminstP ∧
      (∀ a, Tendsto (fun j : ℕ => ∫ ω, (gmminstP[fun ω => gmminstG 0 ω a |
        gordinInfo gmminstG (-j)] ω) ^ 2 ∂gmminstP) atTop (𝓝 0)) ∧
      (Summable fun j : ℕ => √(∑ a, ∫ ω, (gmminstP[fun ω => gmminstG 0 ω a |
        gordinInfo gmminstG (-j)] ω - gmminstP[fun ω => gmminstG 0 ω a |
          gordinInfo gmminstG (-j - 1)] ω) ^ 2 ∂gmminstP)) ∧
      autocovMat gmminstP gmminstG 1 0 0 = 1 / 2 ∧
      (Matrix.of fun a b => ∑' j : ℤ, autocovMat gmminstP gmminstG j a b) =
        (9 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  obtain ⟨hcs, h0, h1, h2⟩ := gmminst_autocov
  obtain ⟨hst, herg⟩ := gmminst_stat_erg
  obtain ⟨hmono, hle, hmeas, heff⟩ := gmminst_forecast
  have hs1 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by simp
  have hf : Measurable fun v : ℝ => v • (EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 1)) := by fun_prop
  have hGm : ∀ t, Measurable (gmminstG t) := fun t => hf.comp (gmminst_meas_u t)
  have hGa : ∀ t ω (a : Fin 1), gmminstG t ω a = gmminstU t ω := fun t ω a => by
    rw [Fin.fin_one_eq_zero a]
    simp [gmminstG]
  have hcovG : ∀ j : ℤ, autocovMat gmminstP gmminstG j 0 0 = autocov gmminstP gmminstU j :=
    fun j => by simp [autocovMat, crossCov, hGa, autocov]
  -- Gordin (b), (c) for the scalar `u_t`
  have hz : ∀ j : ℕ, 2 ≤ j → gmminstP[fun ω => gmminstG 0 ω 0 | gordinInfo gmminstG (-j)]
      =ᵐ[gmminstP] 0 := fun j hj => by
    have hu := eq_6_8_5 hmono hle hmeas heff 0 hj
    simp only [zero_sub] at hu
    have hsub := gmminst_info_le (-j)
    have hGu : (fun ω => gmminstG 0 ω 0) = gmminstU 0 := funext fun ω => hGa 0 ω 0
    rw [hGu]
    have hle' : gordinInfo gmminstU (-j) ≤ MeasurableSpace.pi :=
      (gordin_measurable_past gmminst_meas_u (-j)).comap_le
    refine (condExp_condExp_of_le hsub hle').symm.trans ?_
    refine (condExp_congr_ae hu).trans ?_
    rw [condExp_zero]
  have hz1 : ∀ j : ℕ, 2 ≤ j → gmminstP[fun ω => gmminstG 0 ω 0 |
      gordinInfo gmminstG (-j - 1)] =ᵐ[gmminstP] 0 := fun j hj => by
    have := hz (j + 1) (by omega)
    have e : (-((j + 1 : ℕ) : ℤ)) = -j - 1 := by push_cast; ring
    rwa [e] at this
  have hzero : ∀ j : ℕ, 2 ≤ j → ∫ ω, (gmminstP[fun ω => gmminstG 0 ω 0 |
      gordinInfo gmminstG (-j)] ω) ^ 2 ∂gmminstP = 0 := fun j hj => by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz j hj] with ω hω
    simp [hω]
  refine ⟨⟨fun t => gmminst_meas_u t, fun t => measurable_const, fun t => measurable_const,
    ?_, ?_, fun a b => by simp only [gmminstX]; exact integrable_const _, ?_, fun t a => ?_,
    ?_⟩, fun t => ?_, hGm, ?_, ?_,
    ?_, fun a => ?_, ?_, ?_, ?_⟩
  · have := stat_comp (f := fun v : ℝ => (v, (EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 1)), (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))))
      (fun n : ℕ => gmminst_meas_u n) (stat_restrict gmminst_meas_u hst) (by fun_prop)
    exact this
  · have := erg_comp (f := fun v : ℝ => (v, (EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 1)), (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))))
      (erg_restrict herg) (by fun_prop)
    exact this
  · have : gmmG gmminstY gmminstX gmminstX 0 0 = gmminstG 0 := by
      funext ω
      simp [gmmG, olsErr, gmminstY, gmminstX, gmminstG]
    rw [this]
    exact ((hcs.1 0).integrable one_le_two).smul_const _
  · rw [Fin.fin_one_eq_zero a]
    simp only [gmminstX, hs1, one_mul, olsErr, inner_zero_right, sub_zero, gmminstY]
    have := heff t
    rw [← integral_condExp (hle t), integral_congr_ae this]
    simp
  · have : sigmaXZ gmminstP gmminstX gmminstX = 1 := by
      ext a b
      rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
      simp [sigmaXZ, gmminstX]
    rw [this, Matrix.rank_one]
  · funext ω
    simp [gmmG, olsErr, gmminstY, gmminstX, gmminstG]
  · exact stat_comp (fun t => gmminst_meas_u t) hst hf
  · exact erg_comp herg hf
  · refine MemLp.of_eval_piLp fun a => ?_
    simpa only [hGa] using hcs.1 0
  · rw [Fin.fin_one_eq_zero a]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with j hj
    exact (hzero j hj).symm
  · refine summable_of_ne_finset_zero (s := Finset.range 2) fun j hj => ?_
    have hjh : 2 ≤ j := by simp at hj; omega
    have e : ∫ ω, (gmminstP[fun ω => gmminstG 0 ω 0 | gordinInfo gmminstG (-j)] ω -
        gmminstP[fun ω => gmminstG 0 ω 0 | gordinInfo gmminstG (-j - 1)] ω) ^ 2 ∂gmminstP =
        0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz j hjh, hz1 j hjh] with ω e1 e2
      simp [e1, e2]
    simp [e]
  · rw [hcovG]
    exact_mod_cast h1
  · have hlrv := ffx_lrv hcs (h := 2) h2
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simp only [Matrix.of_apply, hcovG, hlrv, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.cast_one, h0, h1]
    norm_num

end Hayashi.SerialCorrelation
