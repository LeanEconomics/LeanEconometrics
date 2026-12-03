/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYPanelData.Nickell
import EMFAsymptotics.LLN
import EMFAsymptotics.ContinuousMapping
import HAYSingleEquationGMM.Instance

/-!
# Dynamic panels: Nickell bias, Anderson–Hsiao, Arellano–Bond, Blundell–Bond

Hansen, *Econometrics* (2022), §§17.36–17.42, pp. 639–647.

The AR(1) panel `Yᵢₜ = αYᵢ,ₜ₋₁ + uᵢ + εᵢₜ` (17.82) is Hayashi's dynamic model of Analytical
Exercise 5.4 (`nickY`): Hansen's `α, uᵢ, Yᵢ₁, εᵢₜ` are Hayashi's `ρ, αᵢ, yᵢ₀, ηᵢ,ₜ₋₁`, so Hansen's
`Yₜ` is `nickY (t − 1)`, and `T` periods give Hayashi's `M = T − 1` regression equations. The
stationary initial condition is `Y₁ = u/(1 − α) + w` with `E[w²] = σ²/(1 − α²)`.

Proved:
* (17.83): the path is `u/(1 − α) + αᵐw + Σⱼ<ₘ αʲεₘ₋ⱼ` (`eq_17_83`); under stationarity the
  deviations have variance `σ²/(1 − α²)` and autocovariances `αᵏσ²/(1 − α²)` (`dyn_var`,
  `dyn_autocov`, `dyn_cov`);
* (17.84)–(17.85), T = 3: `ΔY₃ = αΔY₂ + Δε₃` (`eq_17_84`), `E[ΔY₂Δε₃] = −σ²` (`dyn_t3_cross`),
  `E[(ΔY₂)²] = 2σ²/(1 + α)` (`dyn_t3_var`), and in an i.i.d. sample the fixed-effects estimator
  converges to `α − (1 + α)/2` (`eq_17_85`, via Hayashi's `nickell_plim_bias`; the general
  "plim = α + E(F'Qη)/E(F'QF)" is `dyn_fe_plim`);
* (17.86) **is misprinted**: the corrected statement for any `T ≥ 3` is `eq_17_86_corrected`:
  `E(F'Qη) = −(σ²/M)[(M − 1) − Mα + α^M]/(1 − α)²` (Hayashi's `exercise_5_4_c_bias`),
  `E(F'QF) = (σ²/(1 − α²))(M − S/M)` with `S = Σₘ,ₕ<M α^{|m−h|}`
  `= M(1 + α)/(1 − α) − 2α(1 − α^M)/(1 − α)²` (`dyn_feA_stat`, `dyn_S_closed`), and the plim is
  Nickell's (1981) formula `dynNickell` (`dyn_nickell_eq`), equal to `−(1 + α)/2` at `M = 2`
  (`dyn_nickell_two`). The printed formula gives `−9/4` at `T = 3`, `α = 1/2`, where the true
  value is `−3/4` (`eq_17_86_printed_false`);
* §17.38: `E[ΔYₜ₋₁Δεₜ] = −σ²` (`dyn_dY_dε`), `E[ΔYₜ₋ₛΔεₜ] = 0` for `s > 1` (`dyn_dY_lag_dε`),
  (17.88) (`eq_17_88`), and consistency of the Anderson–Hsiao estimator (`dyn_ah_consistent`,
  WLLN `theorem_6_2` and the continuous mapping theorem `cmt_plim_div`);
* §17.39: the Arellano–Bond moments `E[Yₜ₋ⱼΔεₜ] = 0`, `j ≥ 2` (`eq_17_90_moments`);
* §17.40, (17.97): `E[Yₜ₋₂u] = σᵤ²/(1 − α)`, `E[Yₜ₋₂²] = σᵤ²/(1 − α)² + σ²/(1 − α²)`
  (`eq_17_97_Yu`, `eq_17_97_Ysq`), the reduced-form decomposition (`dyn_gamma_num`) and
  `γ = (α − 1)k/(k + σᵤ²/σ²)` (`eq_17_97`); `γ = 0` at `α = 1` and `γ → 0` as `σᵤ²/σ² → ∞`
  (`eq_17_97_unit_root`, `eq_17_97_large_effect`);
* Definition 17.2, (17.98): `E[ΔXₜΔεₜ] = −E[Xₜεₜ₋₁]` and `E[Xₜ₋ₛΔεₜ] = 0`, `s ≥ 1`
  (`def_17_2_dX_dε`, `def_17_2_lag`); under strict exogeneity `E[ΔXₜΔεₜ] = 0`
  (`def_17_2_strict`), but not under (17.98) alone (`def_17_2_example`);
* §17.42: `ΔYₜ₋₁ = αᵗ⁻³ΔY₂ + Σⱼ αʲΔεₜ₋₁₋ⱼ` (`eq_17_100_path`), `ΔY₂ = (α − 1)(Y₁ − u/(1 − α)) +
  ε₂` (`dyn_dY2`), `E[ΔYₜ₋₁u] = αᵗ⁻³(α − 1)E[(Y₁ − u/(1 − α))u]` (`dyn_dYu`), hence
  (17.101) ⇒ (17.100) (`eq_17_100`); stationarity ⇒ (17.101) (`eq_17_101_of_stationary`);
  (17.102) (`eq_17_102`).

Non-vacuity (`dyn_instance`): on Hayashi's Gaussian space `ginstP` with `u = ξζ`,
`w = ε/√(1 − α²)`, `ε₂ = ξ`, `ε₃ = ζ`, the hypotheses of `eq_17_85` and `dyn_ah_consistent` hold
jointly for every `|α| < 1`. The general-`T` theorems use Hayashi's hypotheses for all `t`, which
need infinitely many uncorrelated errors per individual; `ginstP` supplies only three coordinates
per observation, so no general-`T` instance is given here.
-/

namespace Hansen.PanelData

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics Hayashi.PanelData Hayashi.SingleEquationGMM
open scoped Matrix

/-! ### (17.83): the stationary AR(1) with an individual effect -/

/-- Hansen, (17.83), p. 640: started from `Y₁ = u/(1 − α) + w`, the AR(1) path with individual
effect `u` is `u/(1 − α)` plus the path started from `w` without effect. -/
theorem dyn_path_shift (u w a : ℝ) (ε : ℕ → ℝ) (ha : a ≠ 1) (m : ℕ) :
    nickY (u / (1 - a) + w) u a ε m = u / (1 - a) + nickY w 0 a ε m := by
  have h1 : (1 : ℝ) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [nickY, ih]
    field_simp
    ring

/-- Hansen, **(17.83)**, p. 640: with the initial condition `Y₁ = u/(1 − α) + w`,
`Yₘ = u/(1 − α) + αᵐw + Σⱼ<ₘ αʲεₘ₋ⱼ` (Hayashi's indexing: `nickY` at `m` is Hansen's `Y_{m+1}`;
Hansen's infinite sum is the case `w = Σⱼ αʲε₋ⱼ`). -/
theorem eq_17_83 (u w a : ℝ) (ε : ℕ → ℝ) (ha : a ≠ 1) (m : ℕ) :
    nickY (u / (1 - a) + w) u a ε m =
      u / (1 - a) + a ^ m * w + ∑ j ∈ Finset.range m, a ^ j * ε (m - j) := by
  rw [dyn_path_shift u w a ε ha, exercise_5_4_hint]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A product of square-integrable functions is integrable (in pointwise form). -/
theorem dyn_int_mul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω * g ω) P :=
  hf.integrable_mul hg

/-- Linearity of the integral, two terms. -/
theorem dyn_int2 {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (c : ℝ) :
    ∫ ω, (c * f ω + g ω) ∂P = c * ∫ ω, f ω ∂P + ∫ ω, g ω ∂P := by
  rw [integral_add (hf.const_mul c) hg, integral_const_mul]

/-- Linearity of the integral, three terms. -/
theorem dyn_int3 {f g k : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hk : Integrable k P) (c d : ℝ) :
    ∫ ω, (c * f ω + d * g ω + k ω) ∂P = c * ∫ ω, f ω ∂P + d * ∫ ω, g ω ∂P + ∫ ω, k ω ∂P := by
  have h1 : Integrable (fun ω => c * f ω + d * g ω) P := (hf.const_mul c).add (hg.const_mul d)
  rw [integral_add h1 hk, integral_add (hf.const_mul c) (hg.const_mul d), integral_const_mul,
    integral_const_mul]

/-- Linearity of the integral, two terms with coefficients. -/
theorem dyn_int2c {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (c d : ℝ) :
    ∫ ω, (c * f ω + d * g ω) ∂P = c * ∫ ω, f ω ∂P + d * ∫ ω, g ω ∂P := by
  rw [integral_add (hf.const_mul c) (hg.const_mul d), integral_const_mul, integral_const_mul]

/-- `E[f(g₁ − g₂)] = E[fg₁] − E[fg₂]`. -/
theorem dyn_int_mul_sub {f g1 g2 : Ω → ℝ} (hf : MemLp f 2 P) (hg1 : MemLp g1 2 P)
    (hg2 : MemLp g2 2 P) :
    ∫ ω, f ω * (g1 ω - g2 ω) ∂P = ∫ ω, f ω * g1 ω ∂P - ∫ ω, f ω * g2 ω ∂P := by
  simp_rw [mul_sub]
  exact integral_sub (dyn_int_mul hf hg1) (dyn_int_mul hf hg2)

/-- `1 − α² ≠ 0` for `|α| < 1`. -/
theorem dyn_one_sub_sq_ne {a : ℝ} (ha : |a| < 1) : (1 : ℝ) - a ^ 2 ≠ 0 := by
  have : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).2 ha
  linarith

/-- Hansen, (17.83), p. 640: the deviation `Dₘ = Yₘ − u/(1 − α)` from the conditional mean has the
stationary variance: if `E[w²] = σ²/(1 − α²)`, `E[wεₕ] = 0` and `E[εₘεₕ] = σ²δₘₕ` then
`E[Dₘ²] = σ²/(1 − α²)` for every `m`. -/
theorem dyn_var {w : Ω → ℝ} {ε : ℕ → Ω → ℝ} {σ2 a : ℝ} (hw : MemLp w 2 P)
    (hε : ∀ j, MemLp (ε j) 2 P) (hwε : ∀ h, 1 ≤ h → ∫ ω, w ω * ε h ω ∂P = 0)
    (hεε : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, ε m ω * ε h ω ∂P = if m = h then σ2 else 0)
    (hww : ∫ ω, w ω * w ω ∂P = σ2 / (1 - a ^ 2)) (ha : |a| < 1) (m : ℕ) :
    ∫ ω, nickY (w ω) 0 a (fun j => ε j ω) m * nickY (w ω) 0 a (fun j => ε j ω) m ∂P =
      σ2 / (1 - a ^ 2) := by
  have ha2 := dyn_one_sub_sq_ne ha
  have hD : ∀ n, MemLp (fun ω => nickY (w ω) 0 a (fun j => ε j ω) n) 2 P :=
    nickell_memLp (α := fun _ => 0) hw MemLp.zero' hε a
  induction m with
  | zero => simpa [nickY] using hww
  | succ m ih =>
    have hb : ∫ ω, nickY (w ω) 0 a (fun j => ε j ω) m * ε (m + 1) ω ∂P = 0 :=
      exercise_5_4_b (α := fun _ => 0) hw MemLp.zero' hε (fun _ _ => by simp) hwε hεε
        (Nat.lt_succ_self m)
    have hee : ∫ ω, ε (m + 1) ω * ε (m + 1) ω ∂P = σ2 := by
      rw [hεε _ _ (by omega) (by omega)]
      simp
    have e : ∀ ω, nickY (w ω) 0 a (fun j => ε j ω) (m + 1) *
        nickY (w ω) 0 a (fun j => ε j ω) (m + 1) =
        a ^ 2 * (nickY (w ω) 0 a (fun j => ε j ω) m * nickY (w ω) 0 a (fun j => ε j ω) m) +
          2 * a * (nickY (w ω) 0 a (fun j => ε j ω) m * ε (m + 1) ω) +
            ε (m + 1) ω * ε (m + 1) ω := fun ω => by
      simp only [nickY]
      ring
    simp_rw [e]
    rw [dyn_int3 (dyn_int_mul (hD m) (hD m)) (dyn_int_mul (hD m) (hε _))
      (dyn_int_mul (hε _) (hε _)), ih, hb, hee]
    field_simp
    ring

/-- Hansen, (17.83), p. 640: "the `k`th autocorrelation is `αᵏ`": under the hypotheses of
`dyn_var`, `E[DₘDₘ₊ₖ] = αᵏσ²/(1 − α²)`. -/
theorem dyn_autocov {w : Ω → ℝ} {ε : ℕ → Ω → ℝ} {σ2 a : ℝ} (hw : MemLp w 2 P)
    (hε : ∀ j, MemLp (ε j) 2 P) (hwε : ∀ h, 1 ≤ h → ∫ ω, w ω * ε h ω ∂P = 0)
    (hεε : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, ε m ω * ε h ω ∂P = if m = h then σ2 else 0)
    (hww : ∫ ω, w ω * w ω ∂P = σ2 / (1 - a ^ 2)) (ha : |a| < 1) (m k : ℕ) :
    ∫ ω, nickY (w ω) 0 a (fun j => ε j ω) m * nickY (w ω) 0 a (fun j => ε j ω) (m + k) ∂P =
      a ^ k * (σ2 / (1 - a ^ 2)) := by
  have hD : ∀ n, MemLp (fun ω => nickY (w ω) 0 a (fun j => ε j ω) n) 2 P :=
    nickell_memLp (α := fun _ => 0) hw MemLp.zero' hε a
  induction k with
  | zero => simpa using dyn_var hw hε hwε hεε hww ha m
  | succ k ih =>
    have hb : ∫ ω, nickY (w ω) 0 a (fun j => ε j ω) m * ε (m + k + 1) ω ∂P = 0 :=
      exercise_5_4_b (α := fun _ => 0) hw MemLp.zero' hε (fun _ _ => by simp) hwε hεε
        (by omega)
    have e : ∀ ω, nickY (w ω) 0 a (fun j => ε j ω) m *
        nickY (w ω) 0 a (fun j => ε j ω) (m + (k + 1)) =
        a * (nickY (w ω) 0 a (fun j => ε j ω) m * nickY (w ω) 0 a (fun j => ε j ω) (m + k)) +
          nickY (w ω) 0 a (fun j => ε j ω) m * ε (m + k + 1) ω := fun ω => by
      rw [← add_assoc, nickY]
      ring
    simp_rw [e]
    rw [dyn_int2 (dyn_int_mul (hD m) (hD (m + k))) (dyn_int_mul (hD m) (hε _)), ih, hb]
    ring

/-- Hansen, (17.83), p. 640: the autocovariance in symmetric form,
`E[DₘDₕ] = α^{|m−h|}σ²/(1 − α²)` (with `|m − h| = (m − h) + (h − m)` in truncated subtraction). -/
theorem dyn_cov {w : Ω → ℝ} {ε : ℕ → Ω → ℝ} {σ2 a : ℝ} (hw : MemLp w 2 P)
    (hε : ∀ j, MemLp (ε j) 2 P) (hwε : ∀ h, 1 ≤ h → ∫ ω, w ω * ε h ω ∂P = 0)
    (hεε : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, ε m ω * ε h ω ∂P = if m = h then σ2 else 0)
    (hww : ∫ ω, w ω * w ω ∂P = σ2 / (1 - a ^ 2)) (ha : |a| < 1) (m h : ℕ) :
    ∫ ω, nickY (w ω) 0 a (fun j => ε j ω) m * nickY (w ω) 0 a (fun j => ε j ω) h ∂P =
      a ^ (m - h + (h - m)) * (σ2 / (1 - a ^ 2)) := by
  rcases le_total m h with hmh | hmh
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmh
    rw [dyn_autocov hw hε hwε hεε hww ha m k]
    congr 2
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmh
    simp_rw [mul_comm (nickY (w _) 0 a (fun j => ε j _) (h + k))]
    rw [dyn_autocov hw hε hwε hεε hww ha h k]
    congr 2
    omega

/-! ### (17.84)–(17.85): the bias of fixed effects when `T = 3` -/

/-- Hansen, (17.87) with `p = 1`, no regressors: differencing the AR(1) (17.82) eliminates the
individual effect, `ΔYₜ = αΔYₜ₋₁ + Δεₜ` (Hayashi's indexing, `Yₜ = nickY (t − 1)`). -/
theorem dyn_diff_rec (y0 u a : ℝ) (η : ℕ → ℝ) (m : ℕ) :
    nickY y0 u a η (m + 2) - nickY y0 u a η (m + 1) =
      a * (nickY y0 u a η (m + 1) - nickY y0 u a η m) + (η (m + 2) - η (m + 1)) := by
  simp only [nickY]
  ring

/-- Hansen, **(17.84)**, p. 640: for `T = 3`, `ΔY₃ = αΔY₂ + Δε₃`. -/
theorem eq_17_84 (y0 u a : ℝ) (η : ℕ → ℝ) :
    nickY y0 u a η 2 - nickY y0 u a η 1 =
      a * (nickY y0 u a η 1 - nickY y0 u a η 0) + (η 2 - η 1) :=
  dyn_diff_rec y0 u a η 0

/-- Hansen, p. 646: `ΔY₂ = (α − 1)Y₁ + u + ε₂ = (α − 1)(Y₁ − u/(1 − α)) + ε₂`. -/
theorem dyn_dY2 (y0 u a : ℝ) (η : ℕ → ℝ) (ha : a ≠ 1) :
    nickY y0 u a η 1 - nickY y0 u a η 0 = (a - 1) * (y0 - u / (1 - a)) + η 1 := by
  have h1 : (1 : ℝ) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  simp only [nickY]
  field_simp
  ring

/-- Under the stationary initial condition `Y₁ = u/(1 − α) + w`, `ΔY₂ = (α − 1)w + ε₂`. -/
theorem dyn_dY2_stat (u w a : ℝ) (η : ℕ → ℝ) (ha : a ≠ 1) :
    nickY (u / (1 - a) + w) u a η 1 - nickY (u / (1 - a) + w) u a η 0 = (a - 1) * w + η 1 := by
  rw [dyn_dY2 _ u a η ha]
  ring

/-- Hansen, p. 641 (T = 3): `E[ΔY₂Δε₃] = E[Y₂ε₃] − E[Y₁ε₃] − E[Y₂ε₂] + E[Y₁ε₂] = −σ²`, under
`E[Y₁εₜ] = E[uεₜ] = 0`, `E[ε₂²] = σ²`, `E[ε₂ε₃] = 0` (Hansen's `Y₁, ε₂, ε₃` are Hayashi's
`y₀, η₁, η₂`). No stationarity is needed. -/
theorem dyn_t3_cross {Y0 u : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 a : ℝ} (hY0 : MemLp Y0 2 P)
    (hu : MemLp u 2 P) (hη1 : MemLp (η 1) 2 P) (hη2 : MemLp (η 2) 2 P)
    (hY0η1 : ∫ ω, Y0 ω * η 1 ω ∂P = 0) (hY0η2 : ∫ ω, Y0 ω * η 2 ω ∂P = 0)
    (huη1 : ∫ ω, u ω * η 1 ω ∂P = 0) (huη2 : ∫ ω, u ω * η 2 ω ∂P = 0)
    (hη11 : ∫ ω, η 1 ω * η 1 ω ∂P = σ2) (hη12 : ∫ ω, η 1 ω * η 2 ω ∂P = 0) :
    ∫ ω, (nickY (Y0 ω) (u ω) a (fun j => η j ω) 1 - nickY (Y0 ω) (u ω) a (fun j => η j ω) 0) *
      (η 2 ω - η 1 ω) ∂P = -σ2 := by
  have e : ∀ ω, nickY (Y0 ω) (u ω) a (fun j => η j ω) 1 -
      nickY (Y0 ω) (u ω) a (fun j => η j ω) 0 = 1 * u ω + (a - 1) * Y0 ω + η 1 ω := fun ω => by
    simp only [nickY]
    ring
  simp_rw [e]
  have hf : MemLp (fun ω => 1 * u ω + (a - 1) * Y0 ω + η 1 ω) 2 P :=
    ((hu.const_mul 1).add (hY0.const_mul (a - 1))).add hη1
  rw [dyn_int_mul_sub hf hη2 hη1]
  have k : ∀ g : Ω → ℝ, MemLp g 2 P → ∫ ω, (1 * u ω + (a - 1) * Y0 ω + η 1 ω) * g ω ∂P =
      1 * ∫ ω, u ω * g ω ∂P + (a - 1) * ∫ ω, Y0 ω * g ω ∂P + ∫ ω, η 1 ω * g ω ∂P :=
    fun g hg => by
      simp_rw [add_mul, mul_assoc]
      exact dyn_int3 (dyn_int_mul hu hg) (dyn_int_mul hY0 hg) (dyn_int_mul hη1 hg) _ _
  rw [k _ hη2, k _ hη1, hY0η1, hY0η2, huη1, huη2, hη11, hη12]
  ring

/-- `|α| < 1` gives `0 < 1 − α` and `0 < 1 + α`. -/
theorem dyn_abs_lt {a : ℝ} (ha : |a| < 1) : 0 < 1 - a ∧ 0 < 1 + a := by
  have := abs_lt.1 ha
  constructor <;> linarith [this.1, this.2]

/-- Hansen, p. 641 (T = 3): under stationarity (`Y₁ = u/(1 − α) + w`, `E[w²] = σ²/(1 − α²)`,
`E[wε₂] = 0`, `E[ε₂²] = σ²`), `E[(ΔY₂)²] = 2σ²/(1 + α)`. -/
theorem dyn_t3_var {u w : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 a : ℝ} (hw : MemLp w 2 P)
    (hη1 : MemLp (η 1) 2 P) (hwη1 : ∫ ω, w ω * η 1 ω ∂P = 0)
    (hη11 : ∫ ω, η 1 ω * η 1 ω ∂P = σ2) (hww : ∫ ω, w ω * w ω ∂P = σ2 / (1 - a ^ 2))
    (ha : |a| < 1) :
    ∫ ω, (nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) 1 -
      nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) 0) *
      (nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) 1 -
      nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) 0) ∂P = 2 * σ2 / (1 + a) := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  simp_rw [dyn_dY2_stat _ _ a _ ha1]
  have e : ∀ ω, ((a - 1) * w ω + η 1 ω) * ((a - 1) * w ω + η 1 ω) =
      (a - 1) ^ 2 * (w ω * w ω) + 2 * (a - 1) * (w ω * η 1 ω) + η 1 ω * η 1 ω := fun ω => by
    ring
  simp_rw [e]
  rw [dyn_int3 (dyn_int_mul hw hw) (dyn_int_mul hw hη1) (dyn_int_mul hη1 hη1), hww, hwη1, hη11,
    show (1 : ℝ) - a ^ 2 = (1 - a) * (1 + a) by ring]
  field_simp
  ring

/-- `(1/n)Σ(Q·Fᵢ)'(Q·Fᵢ)` and `(1/n)ΣFᵢ'Qηᵢ` for `M = 2`: `F'QF = (F₂ − F₁)²/2` and
`F'Qv = (F₂ − F₁)(v₂ − v₁)/2` (so the within estimator is the first-difference estimator). -/
theorem dyn_Q2 (F : Matrix (Fin 2) Unit ℝ) (v : Fin 2 → ℝ) :
    ((withinQ (Fin 2) * F)ᵀ * (withinQ (Fin 2) * F)) () () = (F 1 () - F 0 ()) ^ 2 / 2 ∧
      feFv (withinQ (Fin 2) * F) (withinQ (Fin 2) *ᵥ v) () =
        (F 1 () - F 0 ()) * (v 1 - v 0) / 2 := by
  constructor
  · simp [Matrix.mul_apply, Fin.sum_univ_two, within_Q_apply]
    ring
  · simp [feFv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, within_Q_apply]
    ring

/-- Hansen, §17.37, pp. 640–641 (first equality of (17.85), any `T`): in an i.i.d. sample of the
AR(1) panel (17.82), the fixed-effects (within) estimator of `α` converges in probability to
`α + E(F'Qη)/E(F'QF)`, with `Fᵢ = (Yᵢ₁, …, Yᵢ,T₋₁)'`, `ηᵢ = (εᵢ₂, …, εᵢT)'` and `Q` the within
operator, provided `E(F'QF) ≠ 0` (Hayashi's `nickell_plim_bias` with one regressor). -/
theorem dyn_fe_plim {O : Type*} [MeasurableSpace O] [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} (hX : RandomSample P X) {Y0O uO : O → ℝ} {ηO : O → ℕ → ℝ} {a : ℝ} {M : ℕ}
    (hY0m : Measurable Y0O) (hum : Measurable uO) (hηm : ∀ j, Measurable fun o => ηO o j)
    (hY0 : MemLp (fun ω => Y0O (X 0 ω)) 2 P) (hu : MemLp (fun ω => uO (X 0 ω)) 2 P)
    (hη : ∀ j, MemLp (fun ω => ηO (X 0 ω) j) 2 P) (hM : 1 ≤ M)
    (hA : feA P (fun o => withinQ (Fin M) * nickF M Y0O uO ηO a o) X () () ≠ 0) :
    TendstoInMeasure P (feEstT (fun i ω => withinQ (Fin M) * nickF M Y0O uO ηO a (X i ω))
      (fun i ω => withinQ (Fin M) *ᵥ fun m : Fin M =>
        nickY (Y0O (X i ω)) (uO (X i ω)) a (ηO (X i ω)) ((m : ℕ) + 1))) atTop
      (fun _ => (WithLp.toLp 2 fun _ => a +
        (∫ ω, feFv (withinQ (Fin M) * nickF M Y0O uO ηO a (X 0 ω))
          (withinQ (Fin M) *ᵥ fun h : Fin M => ηO (X 0 ω) ((h : ℕ) + 1)) () ∂P) /
        feA P (fun o => withinQ (Fin M) * nickF M Y0O uO ηO a o) X () () :
          EuclideanSpace ℝ Unit)) := by
  have hne : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  set FO : O → Matrix (Fin M) Unit ℝ := fun o => withinQ (Fin M) * nickF M Y0O uO ηO a o
  set eO : O → Fin M → ℝ := fun o => withinQ (Fin M) *ᵥ fun h : Fin M => ηO o ((h : ℕ) + 1)
  have hym : ∀ m, Measurable fun o => nickY (Y0O o) (uO o) a (ηO o) m :=
    nickell_measurable hY0m hum hηm a
  have hF : Measurable FO := by
    refine Measurable.of_eval_matrix _ fun m b => ?_
    simp only [FO, nickF, Matrix.mul_apply, Matrix.of_apply]
    exact Finset.measurable_sum _ fun h _ => measurable_const.mul (hym h)
  have he : Measurable eO := by
    refine measurable_pi_iff.2 fun m => ?_
    simp only [eO, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun h _ => measurable_const.mul (hηm _)
  have hyL : ∀ m, MemLp (fun ω => nickY (Y0O (X 0 ω)) (uO (X 0 ω)) a (ηO (X 0 ω)) m) 2 P :=
    nickell_memLp (η := fun j ω => ηO (X 0 ω) j) hY0 hu hη a
  have hFL : ∀ m b, MemLp (fun ω => FO (X 0 ω) m b) 2 P := fun m b => by
    simp only [FO, nickF, Matrix.mul_apply, Matrix.of_apply]
    exact memLp_finsetSum _ fun h _ => (hyL h).const_mul _
  have heL : ∀ m, MemLp (fun ω => eO (X 0 ω) m) 2 P := fun m => by
    simp only [eO, Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun h _ => (hη _).const_mul _
  have hFF : ∀ m b c, Integrable (fun ω => FO (X 0 ω) m b * FO (X 0 ω) m c) P :=
    fun m b c => (hFL m b).integrable_mul (hFL m c)
  have hFe : ∀ m b, Integrable (fun ω => FO (X 0 ω) m b * eO (X 0 ω) m) P :=
    fun m b => (hFL m b).integrable_mul (heL m)
  have hdet : (feA P FO X).det ≠ 0 := by
    rw [Matrix.det_unique]
    exact hA
  have hβ : (fun i ω => withinQ (Fin M) *ᵥ fun m : Fin M =>
      nickY (Y0O (X i ω)) (uO (X i ω)) a (ηO (X i ω)) ((m : ℕ) + 1)) =
      fun i ω => FO (X i ω) *ᵥ (WithLp.toLp 2 fun _ => a : EuclideanSpace ℝ Unit).ofLp +
        eO (X i ω) := by
    funext i ω
    rw [exercise_5_4_a]
    exact eq_5_2_1 _ _ _ _
  rw [hβ]
  have hint := Integrable.of_eval_piLp (μ := P) fun b => feasy_integrable_Fv hFe b
  refine TendstoInMeasure.congr' (Eventually.of_forall fun _ => EventuallyEq.rfl)
    (ae_of_all _ fun _ => ?_) (nickell_plim_bias hX hF he hFF hFe hdet _)
  ext i
  rw [← clt_integral_euclidean_apply hint ()]
  simp [mulVecE, Matrix.mulVec, dotProduct, Matrix.inv_subsingleton, div_eq_inv_mul]

/-- Hansen, **(17.85)**, p. 641: with `T = 3` (Hayashi's `M = 2`) and a stationary initial
condition `Y₁ = u/(1 − α) + w` (`E[w²] = σ²/(1 − α²)`, `E[wεₜ] = 0`, `E[ε₂²] = σ² > 0`,
`E[ε₂ε₃] = 0`, `|α| < 1`), in an i.i.d. sample the fixed-effects estimator satisfies
`plim(α̂_fe − α) = E[ΔY₂Δε₃]/E[(ΔY₂)²] = −σ²/(2σ²/(1 + α)) = −(1 + α)/2`. The estimator is
Hayashi's within estimator (5.2.4) of `Yₜ = αYₜ₋₁ + u + εₜ`, `t = 2, 3`. -/
theorem eq_17_85 {O : Type*} [MeasurableSpace O] [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} (hX : RandomSample P X) {uO wO : O → ℝ} {ηO : O → ℕ → ℝ} {σ2 a : ℝ}
    (hum : Measurable uO) (hwm : Measurable wO) (hηm : ∀ j, Measurable fun o => ηO o j)
    (hu : MemLp (fun ω => uO (X 0 ω)) 2 P) (hw : MemLp (fun ω => wO (X 0 ω)) 2 P)
    (hη : ∀ j, MemLp (fun ω => ηO (X 0 ω) j) 2 P)
    (hwη1 : ∫ ω, wO (X 0 ω) * ηO (X 0 ω) 1 ∂P = 0)
    (hwη2 : ∫ ω, wO (X 0 ω) * ηO (X 0 ω) 2 ∂P = 0)
    (hη11 : ∫ ω, ηO (X 0 ω) 1 * ηO (X 0 ω) 1 ∂P = σ2)
    (hη12 : ∫ ω, ηO (X 0 ω) 1 * ηO (X 0 ω) 2 ∂P = 0)
    (hww : ∫ ω, wO (X 0 ω) * wO (X 0 ω) ∂P = σ2 / (1 - a ^ 2)) (ha : |a| < 1) (hσ : 0 < σ2) :
    TendstoInMeasure P (feEstT (fun i ω => withinQ (Fin 2) *
        nickF 2 (fun o => uO o / (1 - a) + wO o) uO ηO a (X i ω))
      (fun i ω => withinQ (Fin 2) *ᵥ fun m : Fin 2 =>
        nickY (uO (X i ω) / (1 - a) + wO (X i ω)) (uO (X i ω)) a (ηO (X i ω)) ((m : ℕ) + 1)))
      atTop (fun _ => (WithLp.toLp 2 fun _ => a + -((1 + a) / 2) : EuclideanSpace ℝ Unit)) := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  have hY0m : Measurable fun o => uO o / (1 - a) + wO o := (hum.div_const _).add hwm
  have hY0 : MemLp (fun ω => uO (X 0 ω) / (1 - a) + wO (X 0 ω)) 2 P :=
    by
      have h := (hu.mul_const (1 - a)⁻¹).add hw
      simp only [div_eq_mul_inv]
      exact h
  have hAval : feA P (fun o => withinQ (Fin 2) *
      nickF 2 (fun o => uO o / (1 - a) + wO o) uO ηO a o) X () () = σ2 / (1 + a) := by
    simp only [feA, Matrix.of_apply]
    have e : ∀ ω, ((withinQ (Fin 2) * nickF 2 (fun o => uO o / (1 - a) + wO o) uO ηO a (X 0 ω))ᵀ *
        (withinQ (Fin 2) * nickF 2 (fun o => uO o / (1 - a) + wO o) uO ηO a (X 0 ω))) () () =
        1 / 2 * ((nickY (uO (X 0 ω) / (1 - a) + wO (X 0 ω)) (uO (X 0 ω)) a
          (fun j => ηO (X 0 ω) j) 1 - nickY (uO (X 0 ω) / (1 - a) + wO (X 0 ω)) (uO (X 0 ω)) a
          (fun j => ηO (X 0 ω) j) 0) * (nickY (uO (X 0 ω) / (1 - a) + wO (X 0 ω)) (uO (X 0 ω)) a
          (fun j => ηO (X 0 ω) j) 1 - nickY (uO (X 0 ω) / (1 - a) + wO (X 0 ω)) (uO (X 0 ω)) a
          (fun j => ηO (X 0 ω) j) 0)) := fun ω => by
      rw [(dyn_Q2 _ (fun _ => 0)).1]
      simp [nickF]
      ring
    simp_rw [e]
    rw [integral_const_mul, dyn_t3_var (u := fun ω => uO (X 0 ω)) (η := fun j ω => ηO (X 0 ω) j)
      hw (hη 1) hwη1 hη11 hww ha]
    field_simp
  have hgval : ∫ ω, feFv (withinQ (Fin 2) * nickF 2 (fun o => uO o / (1 - a) + wO o) uO ηO a
      (X 0 ω)) (withinQ (Fin 2) *ᵥ fun h : Fin 2 => ηO (X 0 ω) ((h : ℕ) + 1)) () ∂P =
      -σ2 / 2 := by
    have e : ∀ ω, feFv (withinQ (Fin 2) * nickF 2 (fun o => uO o / (1 - a) + wO o) uO ηO a
        (X 0 ω)) (withinQ (Fin 2) *ᵥ fun h : Fin 2 => ηO (X 0 ω) ((h : ℕ) + 1)) () =
        1 / 2 * (((a - 1) * wO (X 0 ω) + 1 * ηO (X 0 ω) 1) *
          (ηO (X 0 ω) 2 - ηO (X 0 ω) 1)) := fun ω => by
      rw [(dyn_Q2 _ _).2]
      simp only [nickF, Matrix.of_apply, Fin.val_one, Fin.val_zero, Fin.isValue]
      rw [dyn_dY2_stat _ _ a _ ha1]
      norm_num
      ring
    simp_rw [e]
    have hf : MemLp (fun ω => (a - 1) * wO (X 0 ω) + 1 * ηO (X 0 ω) 1) 2 P :=
      (hw.const_mul _).add ((hη 1).const_mul _)
    rw [integral_const_mul, dyn_int_mul_sub hf (hη 2) (hη 1)]
    simp_rw [add_mul, mul_assoc]
    rw [dyn_int2c (dyn_int_mul hw (hη 2)) (dyn_int_mul (hη 1) (hη 2)),
      dyn_int2c (dyn_int_mul hw (hη 1)) (dyn_int_mul (hη 1) (hη 1)), hwη1, hwη2, hη11, hη12]
    ring
  have hA : feA P (fun o => withinQ (Fin 2) *
      nickF 2 (fun o => uO o / (1 - a) + wO o) uO ηO a o) X () () ≠ 0 := by
    rw [hAval]
    positivity
  refine (dyn_fe_plim hX hY0m hum hηm hY0 hu hη (by norm_num) hA).congr_right
    (ae_of_all _ fun _ => ?_)
  rw [hgval, hAval]
  congr 2
  funext
  field_simp

/-! ### (17.86): the bias of fixed effects for general `T` -/

/-- Hansen, (17.86), p. 641 (corrected): `S = Σₘ,ₕ<M α^{|m−h|}`, the sum of the entries of the
`M × M` autocorrelation matrix of a stationary AR(1). -/
def dynS (a : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.range M, ∑ h ∈ Finset.range M, a ^ (m - h + (h - m))

/-- `Σₘ<M α^{M−m} = αΣⱼ<M αʲ`. -/
theorem dyn_sum_pow_reflect (a : ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range M, a ^ (M - m) = a * ∑ j ∈ Finset.range M, a ^ j := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun m => a ^ (M - m)) M]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← pow_succ']
  congr 1
  omega

/-- `S = M + 2αΣₘ<M Σⱼ<ₘ αʲ`. -/
theorem dyn_S_eq (a : ℝ) (M : ℕ) :
    dynS a M = M + 2 * a * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, a ^ j := by
  induction M with
  | zero => simp [dynS]
  | succ M ih =>
    have h1 : ∑ m ∈ Finset.range M, a ^ (m - M + (M - m)) = a * ∑ j ∈ Finset.range M, a ^ j := by
      rw [← dyn_sum_pow_reflect]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      congr 1
      omega
    have h2 : ∑ h ∈ Finset.range M, a ^ (M - h + (h - M)) = a * ∑ j ∈ Finset.range M, a ^ j := by
      rw [← dyn_sum_pow_reflect]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      congr 1
      omega
    simp only [dynS] at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.sum_range_succ (fun h => a ^ (_ - h + (h - _)))]
    rw [Finset.sum_add_distrib, ih, h1, h2, Finset.sum_range_succ]
    simp
    ring

/-- Hansen, (17.86), p. 641 (corrected): the closed form
`S = M(1 + α)/(1 − α) − 2α(1 − α^M)/(1 − α)²` for `α ≠ 1`. -/
theorem dyn_S_closed {a : ℝ} (ha : a ≠ 1) (M : ℕ) :
    dynS a M = M * (1 + a) / (1 - a) - 2 * a * (1 - a ^ M) / (1 - a) ^ 2 := by
  have h1 : (1 : ℝ) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  rw [dyn_S_eq, nickell_double_sum a ha M]
  field_simp
  ring

/-- `Σₘ<M m = M(M − 1)/2`, in the form `2Σₘ<M m = M(M − 1)`. -/
theorem dyn_sum_id (M : ℕ) : 2 * ∑ m ∈ Finset.range M, (m : ℝ) = M * (M - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `2αΣₘ<M Σⱼ<ₘ αʲ < M(M − 1)` for `|α| < 1`, `M ≥ 2`: the denominator `M − S/M` of the
corrected (17.86) is positive. -/
theorem dyn_bound {a : ℝ} (ha : |a| < 1) {M : ℕ} (hM : 2 ≤ M) :
    2 * a * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, a ^ j < M * (M - 1) := by
  have hb : |a * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, a ^ j| ≤
      |a| * ∑ m ∈ Finset.range M, (m : ℝ) := by
    rw [Finset.mul_sum]
    calc |∑ m ∈ Finset.range M, a * ∑ j ∈ Finset.range m, a ^ j|
        ≤ ∑ m ∈ Finset.range M, |a * ∑ j ∈ Finset.range m, a ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, |a| := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_pow]
          exact mul_le_of_le_one_right (abs_nonneg a) (pow_le_one₀ (abs_nonneg a) ha.le)
      _ = |a| * ∑ m ∈ Finset.range M, (m : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp [mul_comm]
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hpos : (0 : ℝ) < M * (M - 1) := by nlinarith
  have hs := dyn_sum_id M
  have h1 := le_abs_self (a * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, a ^ j)
  have h2 : |a| * (M * (M - 1)) < M * (M - 1) := by
    have := mul_lt_mul_of_pos_right ha hpos
    linarith
  nlinarith [abs_nonneg a]

/-- `F'QF = Σₘ Dₘ² − (1/M)Σₘ,ₕ DₘDₕ` when `Fₘ = c + Dₘ`: the within operator removes the
common level `c = u/(1 − α)`. -/
theorem dyn_Q_quad {M : ℕ} (hM : M ≠ 0) (G : Matrix (Fin M) Unit ℝ) (c : ℝ) (D : Fin M → ℝ)
    (hG : ∀ m, G m () = c + D m) :
    ((withinQ (Fin M) * G)ᵀ * (withinQ (Fin M) * G)) () () =
      ∑ m, D m * D m - (M : ℝ)⁻¹ * ∑ m, ∑ h, D m * D h := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have hQG : ∀ m, (withinQ (Fin M) * G) m () = D m - (M : ℝ)⁻¹ * ∑ h, D h := fun m => by
    simp only [Matrix.mul_apply, within_Q_apply, hG, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  simp only [Matrix.mul_apply (M := (withinQ (Fin M) * G)ᵀ), Matrix.transpose_apply, hQG]
  rw [← Finset.sum_mul_sum]
  have e : ∀ m, (D m - (M : ℝ)⁻¹ * ∑ h, D h) * (D m - (M : ℝ)⁻¹ * ∑ h, D h) =
      D m * D m - 2 * ((M : ℝ)⁻¹ * ∑ h, D h) * D m +
        ((M : ℝ)⁻¹ * ∑ h, D h) * ((M : ℝ)⁻¹ * ∑ h, D h) := fun m => by ring
  rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Hansen, (17.86), p. 641 (corrected): the denominator `E(F'QF)` under stationarity. With
`Y₁ = u/(1 − α) + w`, `E[w²] = σ²/(1 − α²)`, `E[wεₕ] = 0` and `E[εₘεₕ] = σ²δₘₕ`, the regressor
`Fᵢ = (Yᵢ₁, …, Yᵢ,T₋₁)'` (`M = T − 1`) satisfies `E(F'QF) = (σ²/(1 − α²))(M − S/M)`. The effect
`u` drops out (no moment condition on `u` is needed). -/
theorem dyn_feA_stat {O : Type*} [MeasurableSpace O] {X : ℕ → Ω → O} {uO wO : O → ℝ}
    {ηO : O → ℕ → ℝ} {σ2 a : ℝ} {M : ℕ} (hw : MemLp (fun ω => wO (X 0 ω)) 2 P)
    (hη : ∀ j, MemLp (fun ω => ηO (X 0 ω) j) 2 P)
    (hwη : ∀ h, 1 ≤ h → ∫ ω, wO (X 0 ω) * ηO (X 0 ω) h ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h →
      ∫ ω, ηO (X 0 ω) m * ηO (X 0 ω) h ∂P = if m = h then σ2 else 0)
    (hww : ∫ ω, wO (X 0 ω) * wO (X 0 ω) ∂P = σ2 / (1 - a ^ 2)) (ha : |a| < 1) (hM : M ≠ 0) :
    feA P (fun o => withinQ (Fin M) * nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a o) X
      () () = σ2 / (1 - a ^ 2) * (M - dynS a M / M) := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  have hD : ∀ n, MemLp (fun ω => nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) n) 2 P :=
    nickell_memLp (η := fun j ω => ηO (X 0 ω) j) (α := fun _ => 0) hw MemLp.zero' hη a
  have hcov := dyn_cov (w := fun ω => wO (X 0 ω)) (ε := fun j ω => ηO (X 0 ω) j) hw hη hwη hηη
    hww ha
  simp only [feA, Matrix.of_apply]
  have e : ∀ ω, ((withinQ (Fin M) * nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a (X 0 ω))ᵀ *
      (withinQ (Fin M) * nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a (X 0 ω))) () () =
      ∑ m : Fin M, nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m *
        nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m -
      (M : ℝ)⁻¹ * ∑ m : Fin M, ∑ h : Fin M, nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m *
        nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) h := fun ω =>
    dyn_Q_quad hM _ (uO (X 0 ω) / (1 - a))
      (fun m : Fin M => nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m) fun m => by
        simp only [nickF, Matrix.of_apply]
        exact dyn_path_shift _ _ a _ ha1 m
  simp_rw [e]
  have i1 : Integrable (fun ω => ∑ m : Fin M, nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m *
      nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m) P :=
    integrable_finsetSum _ fun m _ => dyn_int_mul (hD m) (hD m)
  have i2 : ∀ m : Fin M, Integrable (fun ω => ∑ h : Fin M,
      nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m *
        nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) h) P :=
    fun m => integrable_finsetSum _ fun h _ => dyn_int_mul (hD m) (hD h)
  rw [integral_sub i1 ((integrable_finsetSum _ fun m _ => i2 m).const_mul _),
    integral_const_mul, integral_finsetSum _ fun (m : Fin M) _ => dyn_int_mul (hD m) (hD m),
    integral_finsetSum _ fun m _ => i2 m]
  have hS : ∑ m : Fin M, ∫ ω, ∑ h : Fin M, nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m *
      nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) h ∂P = dynS a M * (σ2 / (1 - a ^ 2)) := by
    rw [dynS, Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun m => ∫ ω, ∑ h : Fin M,
      nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m *
        nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) h ∂P)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ fun (h : Fin M) _ => dyn_int_mul (hD m) (hD h), Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun h => ∫ ω, nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m *
        nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) h ∂P)]
    exact Finset.sum_congr rfl fun h _ => hcov m h
  rw [hS]
  simp only [hcov, Nat.sub_self, add_zero, pow_zero, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  field_simp

/-- Hansen, (17.86), p. 641 (corrected), with `A = 1 − (1 − α^M)/(M(1 − α))`. -/
noncomputable def dynA (a : ℝ) (M : ℕ) : ℝ := 1 - (1 - a ^ M) / (M * (1 - a))

/-- Hansen, (17.86), p. 641 (corrected): Nickell's (1981) closed form of the probability limit of
`α̂_fe − α` with `M = T − 1` regression periods,
`−((1 + α)/(M − 1))·A/(1 − 2αA/((1 − α)(M − 1)))`, `A = 1 − (1 − α^M)/(M(1 − α))`. -/
noncomputable def dynNickell (a : ℝ) (M : ℕ) : ℝ :=
  -((1 + a) / (M - 1)) * dynA a M / (1 - 2 * a * dynA a M / ((1 - a) * (M - 1)))

/-- Hansen, (17.86), p. 641 (corrected): the ratio of the exact numerator
`E(F'Qη) = −(σ²/M)[(M − 1) − Mα + α^M]/(1 − α)²` (Hayashi's `exercise_5_4_c_bias`) to the
denominator `E(F'QF) = (σ²/(1 − α²))(M − S/M)` (`dyn_feA_stat`) is Nickell's closed form. -/
theorem dyn_nickell_eq {a σ2 : ℝ} (ha : |a| < 1) (hσ : σ2 ≠ 0) {M : ℕ} (hM : 2 ≤ M) :
    -(σ2 / M) * ((((M : ℝ) - 1) - M * a + a ^ M) / (1 - a) ^ 2) /
      (σ2 / (1 - a ^ 2) * (M - dynS a M / M)) = dynNickell a M := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  have h1' : (1 : ℝ) - a ≠ 0 := h1.ne'
  have h2' : (1 : ℝ) + a ≠ 0 := h2.ne'
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hM1 : (M : ℝ) - 1 ≠ 0 := by linarith
  set G := ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, a ^ j with hGdef
  have hG : (((M : ℝ) - 1) - M * a + a ^ M) / (1 - a) ^ 2 = G := (nickell_double_sum a ha1 M).symm
  have hK : (M : ℝ) * (M - 1) - 2 * a * G ≠ 0 := by
    have := dyn_bound ha hM
    linarith
  rw [hG, dyn_S_eq]
  have hden : (M : ℝ) - (M + 2 * a * G) / M = (M * (M - 1) - 2 * a * G) / M := by
    field_simp
    ring
  have hA : dynA a M = G * (1 - a) / M := by
    rw [dynA, ← hG]
    field_simp
    ring
  have hden2 : 1 - 2 * a * (G * (1 - a) / M) / ((1 - a) * (M - 1)) =
      (M * (M - 1) - 2 * a * G) / (M * (M - 1)) := by
    field_simp
  rw [hden, dynNickell, hA, hden2, show (1 : ℝ) - a ^ 2 = (1 - a) * (1 + a) by ring]
  field_simp

/-- Hansen, (17.86), p. 641 (corrected): Nickell's formula with `M = 2` (`T = 3`) is (17.85),
`−(1 + α)/2`. -/
theorem dyn_nickell_two {a : ℝ} (ha : a ≠ 1) : dynNickell a 2 = -((1 + a) / 2) := by
  have h1 : (1 : ℝ) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have hA : dynA a 2 = (1 - a) / 2 := by
    rw [dynA]
    field_simp
    ring
  rw [dynNickell, hA]
  norm_num
  field_simp
  ring

/-- Hansen, **(17.86)**, p. 641, corrected: for `T ≥ 3` (`M = T − 1 ≥ 2` regression periods),
`|α| < 1` and a stationary initial condition `Y₁ = u/(1 − α) + w` (`E[w²] = σ²/(1 − α²)`,
`E[wεₜ] = E[uεₜ] = 0`, `E[εₛεₜ] = σ²δₛₜ`, `σ² > 0`), in an i.i.d. sample
`E(F'Qη) = −(σ²/M)[(M − 1) − Mα + α^M]/(1 − α)²`, `E(F'QF) = (σ²/(1 − α²))(M − S/M)`, and the
fixed-effects estimator converges in probability to `α + E(F'Qη)/E(F'QF) = α + dynNickell α M`,
Nickell's (1981) formula. The formula printed as (17.86) is false (`eq_17_86_printed_false`). -/
theorem eq_17_86_corrected {O : Type*} [MeasurableSpace O] [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} (hX : RandomSample P X) {uO wO : O → ℝ} {ηO : O → ℕ → ℝ} {σ2 a : ℝ}
    {M : ℕ} (hum : Measurable uO) (hwm : Measurable wO) (hηm : ∀ j, Measurable fun o => ηO o j)
    (hu : MemLp (fun ω => uO (X 0 ω)) 2 P) (hw : MemLp (fun ω => wO (X 0 ω)) 2 P)
    (hη : ∀ j, MemLp (fun ω => ηO (X 0 ω) j) 2 P)
    (hwη : ∀ h, 1 ≤ h → ∫ ω, wO (X 0 ω) * ηO (X 0 ω) h ∂P = 0)
    (huη : ∀ h, 1 ≤ h → ∫ ω, uO (X 0 ω) * ηO (X 0 ω) h ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h →
      ∫ ω, ηO (X 0 ω) m * ηO (X 0 ω) h ∂P = if m = h then σ2 else 0)
    (hww : ∫ ω, wO (X 0 ω) * wO (X 0 ω) ∂P = σ2 / (1 - a ^ 2)) (ha : |a| < 1) (hσ : 0 < σ2)
    (hM : 2 ≤ M) :
    ∫ ω, feFv (withinQ (Fin M) * nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a (X 0 ω))
        (withinQ (Fin M) *ᵥ fun h : Fin M => ηO (X 0 ω) ((h : ℕ) + 1)) () ∂P =
      -(σ2 / M) * ((((M : ℝ) - 1) - M * a + a ^ M) / (1 - a) ^ 2) ∧
    feA P (fun o => withinQ (Fin M) * nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a o) X
      () () = σ2 / (1 - a ^ 2) * (M - dynS a M / M) ∧
    TendstoInMeasure P (feEstT (fun i ω => withinQ (Fin M) *
        nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a (X i ω))
      (fun i ω => withinQ (Fin M) *ᵥ fun m : Fin M =>
        nickY (uO (X i ω) / (1 - a) + wO (X i ω)) (uO (X i ω)) a (ηO (X i ω)) ((m : ℕ) + 1)))
      atTop (fun _ => (WithLp.toLp 2 fun _ => a + dynNickell a M : EuclideanSpace ℝ Unit)) := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have hY0m : Measurable fun o => uO o / (1 - a) + wO o := (hum.div_const _).add hwm
  have hY0 : MemLp (fun ω => uO (X 0 ω) / (1 - a) + wO (X 0 ω)) 2 P := by
    have h := (hu.mul_const (1 - a)⁻¹).add hw
    simp only [div_eq_mul_inv]
    exact h
  have hden := dyn_feA_stat (uO := uO) (M := M) hw hη hwη hηη hww ha (by omega)
  have hpos : 0 < feA P (fun o => withinQ (Fin M) *
      nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a o) X () () := by
    rw [hden, dyn_S_eq]
    have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hb := dyn_bound ha hM
    have hsq : 0 < (1 : ℝ) - a ^ 2 := by nlinarith
    refine mul_pos (div_pos hσ hsq) ?_
    rw [show (M : ℝ) - (M + 2 * a * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, a ^ j) / M =
      (M * (M - 1) - 2 * a * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, a ^ j) / M by
        field_simp
        ring]
    exact div_pos (by linarith) (by linarith)
  have hdet : (feA P (fun o => withinQ (Fin M) *
      nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a o) X).det ≠ 0 := by
    rw [Matrix.det_unique]
    exact hpos.ne'
  have hY0η : ∀ h, 1 ≤ h →
      ∫ ω, (uO (X 0 ω) / (1 - a) + wO (X 0 ω)) * ηO (X 0 ω) h ∂P = 0 := fun h hh => by
    have e : ∀ ω, (uO (X 0 ω) / (1 - a) + wO (X 0 ω)) * ηO (X 0 ω) h =
        (1 - a)⁻¹ * (uO (X 0 ω) * ηO (X 0 ω) h) + 1 * (wO (X 0 ω) * ηO (X 0 ω) h) := fun ω => by
      ring
    simp_rw [e]
    rw [dyn_int2c (dyn_int_mul hu (hη h)) (dyn_int_mul hw (hη h)), huη h hh, hwη h hh]
    ring
  have hnum := (exercise_5_4_d hX hY0m hum hηm hY0 hu hη huη hY0η hηη hM ha hσ.ne' hdet).1
  refine ⟨hnum, hden, ?_⟩
  refine (dyn_fe_plim hX hY0m hum hηm hY0 hu hη (by omega) hpos.ne').congr_right
    (ae_of_all _ fun _ => ?_)
  rw [hnum, hden, dyn_nickell_eq ha hσ.ne' hM]

/-- The right-hand side of (17.86) as printed (Hansen, p. 641):
`(1 + α)/(2α/(1 − α) − (T − 1)/(1 − α^{T−1}))`. -/
noncomputable def dynPrinted (a : ℝ) (T : ℕ) : ℝ :=
  (1 + a) / (2 * a / (1 - a) - (T - 1) / (1 - a ^ (T - 1)))

/-- Hansen, (17.86), p. 641, is false as printed: at `T = 3`, `α = 1/2` the printed formula gives
`−9/4`, while the probability limit of `α̂_fe − α` is `−(1 + α)/2 = −3/4` ((17.85), and the
corrected formula `eq_17_86_corrected` with `M = 2`). -/
theorem eq_17_86_printed_false :
    dynPrinted (1 / 2) 3 = -9 / 4 ∧ dynNickell (1 / 2) 2 = -3 / 4 ∧
      dynPrinted (1 / 2) 3 ≠ dynNickell (1 / 2) 2 := by
  have h1 : dynPrinted (1 / 2) 3 = -9 / 4 := by norm_num [dynPrinted]
  have h2 : dynNickell (1 / 2) 2 = -3 / 4 := by
    rw [dyn_nickell_two (by norm_num)]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-! ### §§17.38–17.39: Anderson–Hsiao and Arellano–Bond moments -/

/-- `E[(f₁ − f₂)(g₁ − g₂)] = (E[f₁g₁] − E[f₁g₂]) − (E[f₂g₁] − E[f₂g₂])`. -/
theorem dyn_int_sub_mul_sub {f1 f2 g1 g2 : Ω → ℝ} (hf1 : MemLp f1 2 P) (hf2 : MemLp f2 2 P)
    (hg1 : MemLp g1 2 P) (hg2 : MemLp g2 2 P) :
    ∫ ω, (f1 ω - f2 ω) * (g1 ω - g2 ω) ∂P =
      (∫ ω, f1 ω * g1 ω ∂P - ∫ ω, f1 ω * g2 ω ∂P) -
        (∫ ω, f2 ω * g1 ω ∂P - ∫ ω, f2 ω * g2 ω ∂P) := by
  simp_rw [sub_mul]
  rw [integral_sub ((dyn_int_mul hf1 (hg1.sub hg2)).congr (ae_of_all _ fun ω => by simp))
      ((dyn_int_mul hf2 (hg1.sub hg2)).congr (ae_of_all _ fun ω => by simp)),
    ← dyn_int_mul_sub hf1 hg1 hg2, ← dyn_int_mul_sub hf2 hg1 hg2]

/-- Hansen, §17.38, p. 641: first differencing induces correlation between the lagged
differenced regressor and the differenced error, `E[ΔYₜ₋₁Δεₜ] = −σ²`, for every `t ≥ 3`
(Hayashi's assumptions of Analytical Exercise 4: `E[Y₁εₜ] = E[uεₜ] = 0`, `E[εₛεₜ] = σ²δₛₜ`). -/
theorem dyn_dY_dε {Y0 u : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 a : ℝ} (hY0 : MemLp Y0 2 P)
    (hu : MemLp u 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0)
    (hY0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0) (m : ℕ) :
    ∫ ω, (nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1) -
      nickY (Y0 ω) (u ω) a (fun j => η j ω) m) * (η (m + 2) ω - η (m + 1) ω) ∂P = -σ2 := by
  have hy := nickell_memLp hY0 hu hη a
  rw [dyn_int_sub_mul_sub (hy _) (hy _) (hη _) (hη _)]
  have bc := fun m h hh => exercise_5_4_bc (ρ := a) hY0 hu hη huη hY0η hηη m h hh
  rw [bc _ _ (by omega), bc _ _ (by omega), bc _ _ (by omega), bc _ _ (by omega)]
  simp

/-- Hansen, §17.38, p. 641: `E[ΔYₜ₋ₛΔεₜ] = 0` for `s > 1`. -/
theorem dyn_dY_lag_dε {Y0 u : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 a : ℝ} (hY0 : MemLp Y0 2 P)
    (hu : MemLp u 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0)
    (hY0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    {m h : ℕ} (hmh : m + 1 < h) :
    ∫ ω, (nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1) -
      nickY (Y0 ω) (u ω) a (fun j => η j ω) m) * (η (h + 1) ω - η h ω) ∂P = 0 := by
  have hy := nickell_memLp hY0 hu hη a
  rw [dyn_int_sub_mul_sub (hy _) (hy _) (hη _) (hη _)]
  have b := fun m h (hmh : m < h) => exercise_5_4_b (ρ := a) hY0 hu hη huη hY0η hηη hmh
  rw [b _ _ (by omega), b _ _ (by omega), b _ _ (by omega), b _ _ (by omega)]
  simp

/-- Hansen, §17.39, **(17.90)** (the Arellano–Bond moments, AR(1), no regressors), p. 642: every
lag `Yₜ₋ⱼ`, `j ≥ 2`, is a valid instrument, `E[Yₜ₋ⱼΔεₜ] = 0` (Hayashi's indexing: `Yₜ₋ⱼ` is
`nickY m` and `Δεₜ = ηₕ₊₁ − ηₕ` with `m < h`). This is Hayashi's `exercise_5_4_b`. -/
theorem eq_17_90_moments {Y0 u : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 a : ℝ} (hY0 : MemLp Y0 2 P)
    (hu : MemLp u 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0)
    (hY0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    {m h : ℕ} (hmh : m < h) :
    ∫ ω, nickY (Y0 ω) (u ω) a (fun j => η j ω) m * (η (h + 1) ω - η h ω) ∂P = 0 := by
  rw [dyn_int_mul_sub (nickell_memLp hY0 hu hη a m) (hη _) (hη _),
    exercise_5_4_b hY0 hu hη huη hY0η hηη (show m < h + 1 by omega),
    exercise_5_4_b hY0 hu hη huη hY0η hηη hmh, sub_zero]

/-- Hansen, **(17.88)**, p. 641: `E[Yₜ₋₂Δεₜ] = E[Yₜ₋₂εₜ] − E[Yₜ₋₂εₜ₋₁] = 0`, the Anderson–Hsiao
instrument is valid. -/
theorem eq_17_88 {Y0 u : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 a : ℝ} (hY0 : MemLp Y0 2 P)
    (hu : MemLp u 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0)
    (hY0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0) (m : ℕ) :
    ∫ ω, nickY (Y0 ω) (u ω) a (fun j => η j ω) m * (η (m + 2) ω - η (m + 1) ω) ∂P = 0 :=
  eq_17_90_moments hY0 hu hη huη hY0η hηη (Nat.lt_succ_self m)

/-- Hansen, §17.38, p. 642: the Anderson–Hsiao IV estimator for `T = 3`, `p = 1`, no regressors,
`α̂_iv = (Σᵢ Yᵢ₁ΔYᵢ₂)⁻¹(Σᵢ Yᵢ₁ΔYᵢ₃)`. -/
noncomputable def dynAH (Y1 Y2 Y3 : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, Y1 i ω * (Y3 i ω - Y2 i ω)) /
    ∑ i ∈ Finset.range n, Y1 i ω * (Y2 i ω - Y1 i ω)

/-- Hansen, §17.38, p. 642: the Anderson–Hsiao estimator is consistent. In an i.i.d. sample of the
AR(1) panel with `T = 3`, `E[Y₁ε₂] = E[Y₁ε₃] = 0` (so `E[Y₁Δε₃] = 0` by (17.88)) and
`E[Y₁ΔY₂] ≠ 0`, `α̂_iv →p α − E[Y₁Δε₃]/E[Y₁ΔY₂] = α`. Neither stationarity nor any condition on the
effect `u` is needed. -/
theorem dyn_ah_consistent {O : Type*} [MeasurableSpace O] [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} (hX : RandomSample P X) {Y0O uO : O → ℝ} {ηO : O → ℕ → ℝ} {a : ℝ}
    (hY0m : Measurable Y0O) (hum : Measurable uO) (hηm : ∀ j, Measurable fun o => ηO o j)
    (hY0 : MemLp (fun ω => Y0O (X 0 ω)) 2 P) (hu : MemLp (fun ω => uO (X 0 ω)) 2 P)
    (hη : ∀ j, MemLp (fun ω => ηO (X 0 ω) j) 2 P)
    (hY0η1 : ∫ ω, Y0O (X 0 ω) * ηO (X 0 ω) 1 ∂P = 0)
    (hY0η2 : ∫ ω, Y0O (X 0 ω) * ηO (X 0 ω) 2 ∂P = 0)
    (hrel : ∫ ω, Y0O (X 0 ω) *
      (nickY (Y0O (X 0 ω)) (uO (X 0 ω)) a (ηO (X 0 ω)) 1 - Y0O (X 0 ω)) ∂P ≠ 0) :
    TendstoInMeasure P (dynAH (fun i ω => Y0O (X i ω))
      (fun i ω => nickY (Y0O (X i ω)) (uO (X i ω)) a (ηO (X i ω)) 1)
      (fun i ω => nickY (Y0O (X i ω)) (uO (X i ω)) a (ηO (X i ω)) 2)) atTop (fun _ => a) := by
  set g1 : O → ℝ := fun o => Y0O o * (nickY (Y0O o) (uO o) a (ηO o) 2 -
    nickY (Y0O o) (uO o) a (ηO o) 1) with hg1
  set g2 : O → ℝ := fun o => Y0O o * (nickY (Y0O o) (uO o) a (ηO o) 1 - Y0O o) with hg2
  have hym := nickell_measurable hY0m hum hηm a
  have hg1m : Measurable g1 := hY0m.mul ((hym 2).sub (hym 1))
  have hg2m : Measurable g2 := hY0m.mul ((hym 1).sub hY0m)
  have hyL : ∀ m, MemLp (fun ω => nickY (Y0O (X 0 ω)) (uO (X 0 ω)) a (ηO (X 0 ω)) m) 2 P :=
    nickell_memLp (η := fun j ω => ηO (X 0 ω) j) hY0 hu hη a
  have hi1 : Integrable (fun ω => g1 (X 0 ω)) P := dyn_int_mul hY0 ((hyL 2).sub (hyL 1))
  have hi2 : Integrable (fun ω => g2 (X 0 ω)) P := dyn_int_mul hY0 ((hyL 1).sub hY0)
  have h1 := (theorem_6_2 hX hg1m hi1).1
  have h2 := (theorem_6_2 hX hg2m hi2).1
  have hE : ∫ ω, g1 (X 0 ω) ∂P = a * ∫ ω, g2 (X 0 ω) ∂P := by
    have e : ∀ ω, g1 (X 0 ω) = a * g2 (X 0 ω) +
        Y0O (X 0 ω) * (ηO (X 0 ω) 2 - ηO (X 0 ω) 1) := fun ω => by
      simp only [hg1, hg2, eq_17_84]
      simp only [nickY]
      ring
    simp_rw [e]
    have hd : MemLp (fun ω => ηO (X 0 ω) 2 - ηO (X 0 ω) 1) 2 P := (hη 2).sub (hη 1)
    rw [dyn_int2 hi2 (dyn_int_mul hY0 hd),
      dyn_int_mul_sub hY0 (hη 2) (hη 1), hY0η1, hY0η2]
    ring
  have hlim := cmt_plim_div h1 h2 hrel
  rw [hE, mul_div_assoc, div_self hrel, mul_one] at hlim
  refine TendstoInMeasure.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    EventuallyEq.rfl hlim
  simp only [sampleMean, smul_eq_mul, dynAH]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · rw [mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.2 hn.ne'))]

/-! ### §17.40: weak instruments, (17.97) -/

/-- Hansen, p. 644: under stationarity the deviation `Dₘ = Yₘ − u/(1 − α)` is uncorrelated with
the effect: `E[Dₘu] = 0` if `E[wu] = 0` and `E[uεₜ] = 0`. -/
theorem dyn_Du {u w : Ω → ℝ} {η : ℕ → Ω → ℝ} {a : ℝ} (hu : MemLp u 2 P) (hw : MemLp w 2 P)
    (hη : ∀ j, MemLp (η j) 2 P) (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0)
    (hwu : ∫ ω, w ω * u ω ∂P = 0) (m : ℕ) :
    ∫ ω, nickY (w ω) 0 a (fun j => η j ω) m * u ω ∂P = 0 := by
  have hD : ∀ n, MemLp (fun ω => nickY (w ω) 0 a (fun j => η j ω) n) 2 P :=
    nickell_memLp (α := fun _ => 0) hw MemLp.zero' hη a
  induction m with
  | zero => simpa [nickY] using hwu
  | succ m ih =>
    have e : ∀ ω, nickY (w ω) 0 a (fun j => η j ω) (m + 1) * u ω =
        a * (nickY (w ω) 0 a (fun j => η j ω) m * u ω) + u ω * η (m + 1) ω := fun ω => by
      simp only [nickY]
      ring
    simp_rw [e]
    rw [dyn_int2 (dyn_int_mul (hD m) hu) (dyn_int_mul hu (hη _)), ih, huη _ (by omega)]
    ring

/-- Hansen, p. 644: under stationarity, `E[Yₜ₋₂u] = σᵤ²/(1 − α)`. -/
theorem eq_17_97_Yu {u w : Ω → ℝ} {η : ℕ → Ω → ℝ} {σu2 a : ℝ} (hu : MemLp u 2 P)
    (hw : MemLp w 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0) (hwu : ∫ ω, w ω * u ω ∂P = 0)
    (huu : ∫ ω, u ω * u ω ∂P = σu2) (ha : a ≠ 1) (m : ℕ) :
    ∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m * u ω ∂P = σu2 / (1 - a) := by
  have hD : ∀ n, MemLp (fun ω => nickY (w ω) 0 a (fun j => η j ω) n) 2 P :=
    nickell_memLp (α := fun _ => 0) hw MemLp.zero' hη a
  have e : ∀ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m * u ω =
      (1 - a)⁻¹ * (u ω * u ω) + 1 * (nickY (w ω) 0 a (fun j => η j ω) m * u ω) := fun ω => by
    rw [dyn_path_shift _ _ a _ ha]
    ring
  simp_rw [e]
  rw [dyn_int2c (dyn_int_mul hu hu) (dyn_int_mul (hD m) hu), huu,
    dyn_Du hu hw hη huη hwu m]
  ring

/-- Hansen, p. 644: under stationarity, `E[Yₜ₋₂²] = σᵤ²/(1 − α)² + σ²/(1 − α²)`. -/
theorem eq_17_97_Ysq {u w : Ω → ℝ} {η : ℕ → Ω → ℝ} {σu2 σ2 a : ℝ} (hu : MemLp u 2 P)
    (hw : MemLp w 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0) (hwu : ∫ ω, w ω * u ω ∂P = 0)
    (hwη : ∀ h, 1 ≤ h → ∫ ω, w ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    (hww : ∫ ω, w ω * w ω ∂P = σ2 / (1 - a ^ 2)) (huu : ∫ ω, u ω * u ω ∂P = σu2)
    (ha : |a| < 1) (m : ℕ) :
    ∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
      nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m ∂P =
        σu2 / (1 - a) ^ 2 + σ2 / (1 - a ^ 2) := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  have hD : ∀ n, MemLp (fun ω => nickY (w ω) 0 a (fun j => η j ω) n) 2 P :=
    nickell_memLp (α := fun _ => 0) hw MemLp.zero' hη a
  have e : ∀ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
      nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m =
      ((1 - a) ^ 2)⁻¹ * (u ω * u ω) + 2 * (1 - a)⁻¹ * (nickY (w ω) 0 a (fun j => η j ω) m * u ω) +
        nickY (w ω) 0 a (fun j => η j ω) m * nickY (w ω) 0 a (fun j => η j ω) m := fun ω => by
    rw [dyn_path_shift _ _ a _ ha1]
    field_simp
    ring
  simp_rw [e]
  rw [dyn_int3 (dyn_int_mul hu hu) (dyn_int_mul (hD m) hu) (dyn_int_mul (hD m) (hD m)), huu,
    dyn_Du hu hw hη huη hwu m, dyn_var hw hη hwη hηη hww ha m]
  ring

/-- Hansen, p. 644: the reduced form of `ΔYₜ₋₁ = (α − 1)Yₜ₋₂ + u + εₜ₋₁` on `Yₜ₋₂`, using
`E[Yₜ₋₂εₜ₋₁] = 0`: `E[Yₜ₋₂ΔYₜ₋₁] = (α − 1)E[Yₜ₋₂²] + E[Yₜ₋₂u]`. -/
theorem dyn_gamma_num {u w : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 a : ℝ} (hu : MemLp u 2 P)
    (hw : MemLp w 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0)
    (hwη : ∀ h, 1 ≤ h → ∫ ω, w ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    (m : ℕ) :
    ∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
      (nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) (m + 1) -
        nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m) ∂P =
      (a - 1) * ∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
        nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m ∂P +
      ∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m * u ω ∂P := by
  have hY0 : MemLp (fun ω => u ω / (1 - a) + w ω) 2 P := by
    have h := (hu.mul_const (1 - a)⁻¹).add hw
    simp only [div_eq_mul_inv]
    exact h
  have hY0η : ∀ h, 1 ≤ h → ∫ ω, (u ω / (1 - a) + w ω) * η h ω ∂P = 0 := fun h hh => by
    have e : ∀ ω, (u ω / (1 - a) + w ω) * η h ω =
        (1 - a)⁻¹ * (u ω * η h ω) + 1 * (w ω * η h ω) := fun ω => by ring
    simp_rw [e]
    rw [dyn_int2c (dyn_int_mul hu (hη h)) (dyn_int_mul hw (hη h)), huη h hh, hwη h hh]
    ring
  have hy := nickell_memLp hY0 hu hη a
  have hb : ∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m * η (m + 1) ω ∂P = 0 :=
    exercise_5_4_b hY0 hu hη huη hY0η hηη (Nat.lt_succ_self m)
  have e : ∀ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
      (nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) (m + 1) -
        nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m) =
      (a - 1) * (nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
        nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m) +
      1 * (nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m * u ω) +
      nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m * η (m + 1) ω := fun ω => by
    rw [nickY]
    ring
  simp_rw [e]
  rw [dyn_int3 (dyn_int_mul (hy m) (hy m)) (dyn_int_mul (hy m) hu) (dyn_int_mul (hy m) (hη _)),
    hb]
  ring

/-- Hansen, **(17.97)**, p. 644 (Blundell and Bond 1998): under stationarity
(`Yₜ = u/(1 − α) + Dₜ`, `E[wu] = E[uεₜ] = E[wεₜ] = 0`, `E[w²] = σ²/(1 − α²)`, `E[u²] = σᵤ²`,
`σ² > 0`, `|α| < 1`), the reduced-form coefficient of the Anderson–Hsiao first stage is
`γ = E[Yₜ₋₂ΔYₜ₋₁]/E[Yₜ₋₂²] = (α − 1)k/(k + σᵤ²/σ²)`, `k = (1 − α)/(1 + α)`. -/
theorem eq_17_97 {u w : Ω → ℝ} {η : ℕ → Ω → ℝ} {σu2 σ2 a : ℝ} (hu : MemLp u 2 P)
    (hw : MemLp w 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0) (hwu : ∫ ω, w ω * u ω ∂P = 0)
    (hwη : ∀ h, 1 ≤ h → ∫ ω, w ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    (hww : ∫ ω, w ω * w ω ∂P = σ2 / (1 - a ^ 2)) (huu : ∫ ω, u ω * u ω ∂P = σu2)
    (ha : |a| < 1) (hσ : 0 < σ2) (hσu : 0 ≤ σu2) (m : ℕ) :
    (∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
      (nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) (m + 1) -
        nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m) ∂P) /
      ∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
        nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m ∂P =
      (a - 1) * ((1 - a) / (1 + a) / ((1 - a) / (1 + a) + σu2 / σ2)) := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  rw [dyn_gamma_num hu hw hη huη hwη hηη m, eq_17_97_Ysq hu hw hη huη hwu hwη hηη hww huu ha m,
    eq_17_97_Yu hu hw hη huη hwu huu ha1 m, show (1 : ℝ) - a ^ 2 = (1 - a) * (1 + a) by ring]
  have hD : 0 < σu2 * (1 + a) + σ2 * (1 - a) := by positivity
  have hY : σu2 / (1 - a) ^ 2 + σ2 / ((1 - a) * (1 + a)) =
      (σu2 * (1 + a) + σ2 * (1 - a)) / ((1 - a) ^ 2 * (1 + a)) := by
    field_simp
  have hk : (1 - a) / (1 + a) + σu2 / σ2 = (σu2 * (1 + a) + σ2 * (1 - a)) / ((1 + a) * σ2) := by
    field_simp
    ring
  rw [hY, hk]
  field_simp
  ring

/-- Hansen, p. 645: by (17.97), `γ = 0` at a unit root `α = 1`. -/
theorem eq_17_97_unit_root (r : ℝ) : ((1 : ℝ) - 1) * ((1 - 1) / (1 + 1) / ((1 - 1) / (1 + 1) + r)) =
    0 := by
  simp

/-- Hansen, p. 645: by (17.97), `γ → 0` as `σᵤ²/σ² → ∞` (the individual effect dominates). -/
theorem eq_17_97_large_effect (a : ℝ) :
    Tendsto (fun r : ℝ => (a - 1) * ((1 - a) / (1 + a) / ((1 - a) / (1 + a) + r))) atTop
      (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => (1 - a) / (1 + a) / ((1 - a) / (1 + a) + r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  simpa using h.const_mul (a - 1)

/-! ### §17.41: predetermined regressors, Definition 17.2 -/

/-- Hansen, **Definition 17.2** and p. 645: if `Xₜ` is predetermined, `E[Xₜ₋ₛεₜ] = 0` for all
`s ≥ 0` (17.98), then the differenced regressor and error are correlated,
`E[ΔXₜΔεₜ] = −E[Xₜεₜ₋₁]` (scalar regressor; apply coordinatewise for vectors). -/
theorem def_17_2_dX_dε {X ε : ℕ → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    (hε : ∀ t, MemLp (ε t) 2 P) (hpre : ∀ r t, r ≤ t → ∫ ω, X r ω * ε t ω ∂P = 0) (t : ℕ) :
    ∫ ω, (X (t + 1) ω - X t ω) * (ε (t + 1) ω - ε t ω) ∂P = -∫ ω, X (t + 1) ω * ε t ω ∂P := by
  rw [dyn_int_sub_mul_sub (hX _) (hX _) (hε _) (hε _), hpre _ _ le_rfl, hpre _ _ le_rfl,
    hpre _ _ (Nat.le_succ t)]
  ring

/-- Hansen, **Definition 17.2**, p. 645: under (17.98), `Xₜ₋ₛ` is a valid instrument for the
differenced equation, `E[Xₜ₋ₛΔεₜ] = E[Xₜ₋ₛεₜ] − E[Xₜ₋ₛεₜ₋₁] = 0` for every `s ≥ 1`. -/
theorem def_17_2_lag {X ε : ℕ → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    (hε : ∀ t, MemLp (ε t) 2 P) (hpre : ∀ r t, r ≤ t → ∫ ω, X r ω * ε t ω ∂P = 0) {r t : ℕ}
    (hrt : r ≤ t) : ∫ ω, X r ω * (ε (t + 1) ω - ε t ω) ∂P = 0 := by
  rw [dyn_int_mul_sub (hX r) (hε _) (hε _), hpre _ _ (by omega), hpre _ _ hrt, sub_zero]

/-- Hansen, (17.17) vs Definition 17.2, p. 645: under strict exogeneity (`E[Xᵣεₜ] = 0` for all
`r, t`) the differenced regressor is exogenous, `E[ΔXₜΔεₜ] = 0`. -/
theorem def_17_2_strict {X ε : ℕ → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    (hε : ∀ t, MemLp (ε t) 2 P) (hstr : ∀ r t, ∫ ω, X r ω * ε t ω ∂P = 0) (t : ℕ) :
    ∫ ω, (X (t + 1) ω - X t ω) * (ε (t + 1) ω - ε t ω) ∂P = 0 := by
  rw [def_17_2_dX_dε hX hε (fun r t _ => hstr r t) t, hstr, neg_zero]

/-! ### §17.42: the Blundell–Bond conditions (17.100)–(17.102) -/

/-- Hansen, p. 646: by recursion on (17.87),
`ΔYₜ₋₁ = αᵗ⁻³ΔY₂ + Σⱼ≤ₜ₋₄ αʲΔεₜ₋₁₋ⱼ` (Hayashi's indexing, `m = t − 3`). -/
theorem eq_17_100_path (y0 u a : ℝ) (η : ℕ → ℝ) (m : ℕ) :
    nickY y0 u a η (m + 1) - nickY y0 u a η m =
      a ^ m * (nickY y0 u a η 1 - nickY y0 u a η 0) +
        ∑ j ∈ Finset.range m, a ^ j * (η (m + 1 - j) - η (m - j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [dyn_diff_rec y0 u a η m, ih, Finset.sum_range_succ']
    have e : ∀ j ∈ Finset.range m, a ^ (j + 1) * (η (m + 1 + 1 - (j + 1)) - η (m + 1 - (j + 1))) =
        a * (a ^ j * (η (m + 1 - j) - η (m - j))) := fun j _ => by
      rw [show m + 1 + 1 - (j + 1) = m + 1 - j by omega, show m + 1 - (j + 1) = m - j by omega,
        pow_succ]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ]
    ring

/-- Hansen, p. 646: `E[ΔYₜ₋₁u] = αᵗ⁻³(α − 1)E[(Y₁ − u/(1 − α))u]` when `E[uεₜ] = 0`
(no condition on the initial observation `Y₁` beyond square integrability). -/
theorem dyn_dYu {Y0 u : Ω → ℝ} {η : ℕ → Ω → ℝ} {a : ℝ} (hY0 : MemLp Y0 2 P)
    (hu : MemLp u 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0) (ha : a ≠ 1) (m : ℕ) :
    ∫ ω, (nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1) -
      nickY (Y0 ω) (u ω) a (fun j => η j ω) m) * u ω ∂P =
        a ^ m * (a - 1) * ∫ ω, (Y0 ω - u ω / (1 - a)) * u ω ∂P := by
  have hy := nickell_memLp hY0 hu hη a
  have hc : MemLp (fun ω => Y0 ω - u ω / (1 - a)) 2 P := by
    have h := hY0.sub (hu.mul_const (1 - a)⁻¹)
    simp only [div_eq_mul_inv]
    exact h
  induction m with
  | zero =>
    have e : ∀ ω, (nickY (Y0 ω) (u ω) a (fun j => η j ω) (0 + 1) -
        nickY (Y0 ω) (u ω) a (fun j => η j ω) 0) * u ω =
        (a - 1) * ((Y0 ω - u ω / (1 - a)) * u ω) + u ω * η 1 ω := fun ω => by
      rw [zero_add, dyn_dY2 _ _ a _ ha]
      ring
    simp_rw [e]
    rw [dyn_int2 (dyn_int_mul hc hu) (dyn_int_mul hu (hη 1)), huη 1 le_rfl]
    ring
  | succ m ih =>
    have hd : MemLp (fun ω => nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1) -
        nickY (Y0 ω) (u ω) a (fun j => η j ω) m) 2 P := (hy _).sub (hy _)
    have e : ∀ ω, (nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1 + 1) -
        nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1)) * u ω =
        a * ((nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1) -
          nickY (Y0 ω) (u ω) a (fun j => η j ω) m) * u ω) +
        u ω * (η (m + 2) ω - η (m + 1) ω) := fun ω => by
      rw [dyn_diff_rec]
      ring
    simp_rw [e]
    have hd2 : MemLp (fun ω => η (m + 2) ω - η (m + 1) ω) 2 P := (hη _).sub (hη _)
    rw [dyn_int2 (dyn_int_mul hd hu) (dyn_int_mul hu hd2), ih,
      dyn_int_mul_sub hu (hη _) (hη _), huη _ (by omega), huη _ (by omega)]
    ring

/-- Hansen, **(17.100)**–(17.101), pp. 646–647: if the initial deviation from the conditional mean
is uncorrelated with the effect, `E[(Y₁ − u/(1 − α))u] = 0` (17.101), then the Blundell–Bond
instrument is valid, `E[ΔYₜ₋₁u] = 0` (17.100), for every `t`. -/
theorem eq_17_100 {Y0 u : Ω → ℝ} {η : ℕ → Ω → ℝ} {a : ℝ} (hY0 : MemLp Y0 2 P)
    (hu : MemLp u 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0) (ha : a ≠ 1)
    (h101 : ∫ ω, (Y0 ω - u ω / (1 - a)) * u ω ∂P = 0) (m : ℕ) :
    ∫ ω, (nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1) -
      nickY (Y0 ω) (u ω) a (fun j => η j ω) m) * u ω ∂P = 0 := by
  rw [dyn_dYu hY0 hu hη huη ha m, h101, mul_zero]

/-- Hansen, p. 647: (17.101) is implied by stationarity: with `Y₁ = u/(1 − α) + w` and
`E[wu] = 0`, `E[(Y₁ − u/(1 − α))u] = 0`. -/
theorem eq_17_101_of_stationary {u w : Ω → ℝ} {a : ℝ} (hwu : ∫ ω, w ω * u ω ∂P = 0) :
    ∫ ω, (u ω / (1 - a) + w ω - u ω / (1 - a)) * u ω ∂P = 0 := by
  simp_rw [add_sub_cancel_left]
  exact hwu

/-- Hansen, **(17.102)**, p. 647: constant correlation with the effect, `E[Xₜu] = E[Xₛu]` for all
`s, t`, implies `E[ΔXₜu] = 0`. -/
theorem eq_17_102 {X : ℕ → Ω → ℝ} {u : Ω → ℝ} (hX : ∀ t, Integrable (fun ω => X t ω * u ω) P)
    (hc : ∀ s t, ∫ ω, X t ω * u ω ∂P = ∫ ω, X s ω * u ω ∂P) (t : ℕ) :
    ∫ ω, (X (t + 1) ω - X t ω) * u ω ∂P = 0 := by
  simp_rw [sub_mul]
  rw [integral_sub (hX _) (hX _), hc t (t + 1), sub_self]

/-! ### A Gaussian instance (`T = 3`) -/

/-- Linearity of the integral, four terms with coefficients. -/
theorem dyn_int4c {f g k l : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hk : Integrable k P) (hl : Integrable l P) (c d e r : ℝ) :
    ∫ ω, (c * f ω + d * g ω + e * k ω + r * l ω) ∂P =
      c * ∫ ω, f ω ∂P + d * ∫ ω, g ω ∂P + e * ∫ ω, k ω ∂P + r * ∫ ω, l ω ∂P := by
  have h1 : Integrable (fun ω => c * f ω + d * g ω) P := (hf.const_mul c).add (hg.const_mul d)
  have h2 : Integrable (fun ω => c * f ω + d * g ω + e * k ω) P := h1.add (hk.const_mul e)
  rw [integral_add h2 (hl.const_mul r), integral_add h1 (hk.const_mul e), dyn_int2c hf hg,
    integral_const_mul, integral_const_mul]

/-- The instance's initial deviation `w = ε/√(1 − α²)` (so `E[w²] = 1/(1 − α²)`), from the first
coordinate of Hayashi's Gaussian observation `(ε, ξ, ζ)`. -/
noncomputable def dynInstW (a : ℝ) (o : ℝ × ℝ × ℝ) : ℝ := o.1 / Real.sqrt (1 - a ^ 2)

/-- The instance's individual effect `u = ξζ` (`E[u²] = 1`, uncorrelated with `ε, ξ, ζ`). -/
def dynInstU (o : ℝ × ℝ × ℝ) : ℝ := o.2.1 * o.2.2

/-- The instance's errors: Hansen's `ε₂ = ξ` (Hayashi's `η₁`) and `ε₃ = ζ` (`η₂`). -/
def dynInstEta (o : ℝ × ℝ × ℝ) (j : ℕ) : ℝ := if j = 1 then o.2.1 else o.2.2

/-- `E[c·εᵃξᵇζᶜ]` for the first observation. -/
theorem dyn_inst_E (i j k : ℕ) (c : ℝ) :
    ∫ ω, c * ginstMono i j k 0 ω ∂ginstP = c * ((∫ x, x ^ i ∂gaussianReal 0 1) *
      ((∫ x, x ^ j ∂gaussianReal 0 1) * (∫ x, x ^ k ∂gaussianReal 0 1))) := by
  rw [integral_const_mul, ginst_integral_mono]

/-- A moment of the first observation equal to `c·εᵃξᵇζᶜ` pointwise. -/
theorem dyn_inst_mom {f : (ℕ → ℝ × ℝ × ℝ) → ℝ} {i j k : ℕ} {c : ℝ}
    (hf : ∀ ω, f ω = c * ginstMono i j k 0 ω) :
    ∫ ω, f ω ∂ginstP = c * ((∫ x, x ^ i ∂gaussianReal 0 1) *
      ((∫ x, x ^ j ∂gaussianReal 0 1) * (∫ x, x ^ k ∂gaussianReal 0 1))) := by
  simp_rw [hf]
  exact dyn_inst_E i j k c

/-- `w = ε/√(1 − α²)`. -/
theorem dyn_inst_W (a : ℝ) (o : ℝ × ℝ × ℝ) : dynInstW a o = (Real.sqrt (1 - a ^ 2))⁻¹ * o.1 := by
  rw [dynInstW, div_eq_inv_mul]

/-- `E[w²] = 1/(1 − α²)`. -/
theorem dyn_inst_ww {a : ℝ} (ha : |a| < 1) :
    ∫ ω, dynInstW a (ω 0) * dynInstW a (ω 0) ∂ginstP = 1 / (1 - a ^ 2) := by
  have hsq : 0 < 1 - a ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one a).2 ha
    linarith
  rw [dyn_inst_mom (i := 2) (j := 0) (k := 0) (c := (Real.sqrt (1 - a ^ 2))⁻¹ ^ 2) fun ω => by
    simp only [dyn_inst_W, ginstMono]
    ring]
  simp only [ginst_m0, ginst_m2]
  rw [inv_pow, Real.sq_sqrt hsq.le]
  ring

/-- `E[wεₜ] = 0` for both errors. -/
theorem dyn_inst_wη (a : ℝ) (h : ℕ) :
    ∫ ω, dynInstW a (ω 0) * dynInstEta (ω 0) h ∂ginstP = 0 := by
  by_cases hh : h = 1
  · rw [dyn_inst_mom (i := 1) (j := 1) (k := 0) (c := (Real.sqrt (1 - a ^ 2))⁻¹) fun ω => by
      simp only [dyn_inst_W, dynInstEta, hh, ginstMono, ↓reduceIte]
      ring]
    simp only [ginst_m0, ginst_m1]
    ring
  · rw [dyn_inst_mom (i := 1) (j := 0) (k := 1) (c := (Real.sqrt (1 - a ^ 2))⁻¹) fun ω => by
      simp only [dyn_inst_W, dynInstEta, hh, ginstMono, ↓reduceIte]
      ring]
    simp only [ginst_m0, ginst_m1]
    ring

/-- `E[ε₂²] = 1`, `E[ε₂ε₃] = 0`, `E[u²] = 1`. -/
theorem dyn_inst_ηη_uu : ∫ ω, dynInstEta (ω 0) 1 * dynInstEta (ω 0) 1 ∂ginstP = 1 ∧
    ∫ ω, dynInstEta (ω 0) 1 * dynInstEta (ω 0) 2 ∂ginstP = 0 ∧
    ∫ ω, dynInstU (ω 0) * dynInstU (ω 0) ∂ginstP = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dyn_inst_mom (i := 0) (j := 2) (k := 0) (c := 1) fun ω => by
      simp only [dynInstEta, ginstMono, ↓reduceIte]
      ring]
    simp only [ginst_m0, ginst_m2]
    ring
  · rw [dyn_inst_mom (i := 0) (j := 1) (k := 1) (c := 1) fun ω => by
      simp only [dynInstEta, ginstMono, ↓reduceIte, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      ring]
    simp only [ginst_m0, ginst_m1]
    ring
  · rw [dyn_inst_mom (i := 0) (j := 2) (k := 2) (c := 1) fun ω => by
      simp only [dynInstU, ginstMono]
      ring]
    simp only [ginst_m0, ginst_m2]
    ring

/-- The instance's variables are measurable and square integrable. -/
theorem dyn_inst_meas (a : ℝ) : Measurable dynInstU ∧ Measurable (dynInstW a) ∧
    (∀ j, Measurable fun o => dynInstEta o j) ∧
    MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstU (ω 0)) 2 ginstP ∧
    MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstW a (ω 0)) 2 ginstP ∧
    ∀ j, MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstEta (ω 0) j) 2 ginstP := by
  refine ⟨by unfold dynInstU; fun_prop, by unfold dynInstW; fun_prop,
    fun j => by unfold dynInstEta; split_ifs <;> fun_prop, ?_, ?_, fun j => ?_⟩
  · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstU (ω 0)) = ginstMono 0 1 1 0 := by
      funext ω
      simp [dynInstU, ginstMono]
    rw [e]
    exact ginst_memLp_mono 0 1 1 0
  · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstW a (ω 0)) =
        fun ω => (Real.sqrt (1 - a ^ 2))⁻¹ * ginstMono 1 0 0 0 ω := by
      funext ω
      simp [dyn_inst_W, ginstMono]
    rw [e]
    exact (ginst_memLp_mono 1 0 0 0).const_mul _
  · by_cases hj : j = 1
    · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstEta (ω 0) j) = ginstMono 0 1 0 0 := by
        funext ω
        simp [dynInstEta, hj, ginstMono]
      rw [e]
      exact ginst_memLp_mono 0 1 0 0
    · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstEta (ω 0) j) = ginstMono 0 0 1 0 := by
        funext ω
        simp [dynInstEta, hj, ginstMono]
      rw [e]
      exact ginst_memLp_mono 0 0 1 0

/-- `E[Y₁εₜ] = 0` for both errors. -/
theorem dyn_inst_Y0η (a : ℝ) (h : ℕ) :
    ∫ ω, (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) * dynInstEta (ω 0) h ∂ginstP = 0 := by
  by_cases hh : h = 1
  · have e : ∀ ω : ℕ → ℝ × ℝ × ℝ, (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) *
        dynInstEta (ω 0) h = (1 - a)⁻¹ * ginstMono 0 2 1 0 ω +
          (Real.sqrt (1 - a ^ 2))⁻¹ * ginstMono 1 1 0 0 ω := fun ω => by
      simp only [dynInstU, dyn_inst_W, dynInstEta, hh, ↓reduceIte, ginstMono]
      ring
    simp_rw [e]
    rw [dyn_int2c (ginst_int_mono 0 2 1 0) (ginst_int_mono 1 1 0 0), ginst_integral_mono,
      ginst_integral_mono]
    simp only [ginst_m0, ginst_m1, ginst_m2]
    ring
  · have e : ∀ ω : ℕ → ℝ × ℝ × ℝ, (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) *
        dynInstEta (ω 0) h = (1 - a)⁻¹ * ginstMono 0 1 2 0 ω +
          (Real.sqrt (1 - a ^ 2))⁻¹ * ginstMono 1 0 1 0 ω := fun ω => by
      simp only [dynInstU, dyn_inst_W, dynInstEta, hh, ↓reduceIte, ginstMono]
      ring
    simp_rw [e]
    rw [dyn_int2c (ginst_int_mono 0 1 2 0) (ginst_int_mono 1 0 1 0), ginst_integral_mono,
      ginst_integral_mono]
    simp only [ginst_m0, ginst_m1, ginst_m2]
    ring

/-- The Anderson–Hsiao relevance condition holds: `E[Y₁ΔY₂] = (α − 1)/(1 − α²) = −1/(1 + α)`. -/
theorem dyn_inst_rel {a : ℝ} (ha : |a| < 1) :
    ∫ ω, (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) *
      (nickY (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) (dynInstU (ω 0)) a
        (dynInstEta (ω 0)) 1 - (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0))) ∂ginstP =
      (a - 1) * (1 / (1 - a ^ 2)) := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  have hsq : 0 < 1 - a ^ 2 := by nlinarith
  set s : ℝ := (Real.sqrt (1 - a ^ 2))⁻¹ with hs
  have hs2 : s ^ 2 = 1 / (1 - a ^ 2) := by
    rw [hs, inv_pow, Real.sq_sqrt hsq.le, one_div]
  have e : ∀ ω : ℕ → ℝ × ℝ × ℝ, (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) *
      (nickY (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) (dynInstU (ω 0)) a
        (dynInstEta (ω 0)) 1 - (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0))) =
      ((1 - a)⁻¹ * (a - 1) * s) * ginstMono 1 1 1 0 ω + (1 - a)⁻¹ * ginstMono 0 2 1 0 ω +
        ((a - 1) * s ^ 2) * ginstMono 2 0 0 0 ω + s * ginstMono 1 1 0 0 ω := fun ω => by
    have h := dyn_dY2_stat (dynInstU (ω 0)) (dynInstW a (ω 0)) a (dynInstEta (ω 0)) ha1
    simp only [nickY] at h ⊢
    rw [h]
    simp only [dynInstU, dyn_inst_W, dynInstEta, ↓reduceIte, ginstMono, ← hs]
    ring
  simp_rw [e]
  rw [dyn_int4c (ginst_int_mono 1 1 1 0) (ginst_int_mono 0 2 1 0) (ginst_int_mono 2 0 0 0)
    (ginst_int_mono 1 1 0 0), ginst_integral_mono, ginst_integral_mono, ginst_integral_mono,
    ginst_integral_mono]
  simp only [ginst_m0, ginst_m1, ginst_m2]
  rw [hs2]
  ring

/-- Non-vacuity of (17.85) and of the Anderson–Hsiao consistency theorem: on Hayashi's Gaussian
sample space (`ginstP`, observation `i` is `(εᵢ, ξᵢ, ζᵢ)`, three independent `N(0, 1)`), take any
`|α| < 1`, `u = ξζ` (so `E[u²] = 1`, a genuine individual effect), `Y₁ = u/(1 − α) + ε/√(1 − α²)`,
`ε₂ = ξ`, `ε₃ = ζ` (`σ² = 1`). All hypotheses of `eq_17_85` and `dyn_ah_consistent` hold
(`E[Y₁ΔY₂] = −1/(1 + α) ≠ 0`), so the fixed-effects estimator converges to `α − (1 + α)/2` and the
Anderson–Hsiao estimator to `α`. -/
theorem dyn_instance {a : ℝ} (ha : |a| < 1) :
    TendstoInMeasure ginstP (feEstT (fun i ω => withinQ (Fin 2) *
        nickF 2 (fun o => dynInstU o / (1 - a) + dynInstW a o) dynInstU dynInstEta a (ω i))
      (fun i ω => withinQ (Fin 2) *ᵥ fun m : Fin 2 =>
        nickY (dynInstU (ω i) / (1 - a) + dynInstW a (ω i)) (dynInstU (ω i)) a
          (dynInstEta (ω i)) ((m : ℕ) + 1)))
      atTop (fun _ => (WithLp.toLp 2 fun _ => a + -((1 + a) / 2) : EuclideanSpace ℝ Unit)) ∧
    TendstoInMeasure ginstP (dynAH (fun i ω => dynInstU (ω i) / (1 - a) + dynInstW a (ω i))
      (fun i ω => nickY (dynInstU (ω i) / (1 - a) + dynInstW a (ω i)) (dynInstU (ω i)) a
        (dynInstEta (ω i)) 1)
      (fun i ω => nickY (dynInstU (ω i) / (1 - a) + dynInstW a (ω i)) (dynInstU (ω i)) a
        (dynInstEta (ω i)) 2)) atTop (fun _ => a) ∧
    ∫ ω, dynInstU (ω 0) * dynInstU (ω 0) ∂ginstP = 1 := by
  have := ginst_isProb
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  have hsq : 0 < 1 - a ^ 2 := by nlinarith
  obtain ⟨hum, hwm, hηm, hu, hw, hη⟩ := dyn_inst_meas a
  obtain ⟨hη11, hη12, huu⟩ := dyn_inst_ηη_uu
  have hY0m : Measurable fun o => dynInstU o / (1 - a) + dynInstW a o := (hum.div_const _).add hwm
  have hY0 : MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) 2
      ginstP := by
    have h := (hu.mul_const (1 - a)⁻¹).add hw
    simp only [div_eq_mul_inv]
    exact h
  have hrel := dyn_inst_rel ha
  have hne : (a - 1) * (1 / (1 - a ^ 2)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 ha1) (one_div_ne_zero hsq.ne')
  rw [← hrel] at hne
  have hS := ginst_sample.1
  have A := eq_17_85 hS hum hwm hηm hu hw hη (dyn_inst_wη a 1) (dyn_inst_wη a 2) hη11
    hη12 (dyn_inst_ww ha) ha one_pos
  have B := dyn_ah_consistent hS hY0m hum hηm hY0 hu hη (dyn_inst_Y0η a 1) (dyn_inst_Y0η a 2) hne
  exact ⟨A, B, huu⟩

/-- An example process for Definition 17.2: `X₁ = Z`, all other `Xₜ` zero. -/
def dynExX (t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) : ℝ := if t = 1 then (ω 0).1 else 0

/-- An example process for Definition 17.2: `ε₀ = Z`, all other `εₜ` zero. -/
def dynExE (t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) : ℝ := if t = 0 then (ω 0).1 else 0

/-- Hansen, p. 645: predetermined (17.98) does not imply exogeneity of `ΔXₜ`. On Hayashi's
Gaussian space take `ε₀ = Z`, `X₁ = Z` (`Z ~ N(0, 1)`) and all other `Xₜ, εₜ` zero: (17.98)
holds, the errors have mean zero, yet `E[ΔX₁Δε₁] = −E[X₁ε₀] = −1`. -/
theorem def_17_2_example : (∀ t, MemLp (dynExX t) 2 ginstP) ∧ (∀ t, MemLp (dynExE t) 2 ginstP) ∧
    (∀ r t, r ≤ t → ∫ ω, dynExX r ω * dynExE t ω ∂ginstP = 0) ∧
    (∀ t, ∫ ω, dynExE t ω ∂ginstP = 0) ∧
    ∫ ω, (dynExX 1 ω - dynExX 0 ω) * (dynExE 1 ω - dynExE 0 ω) ∂ginstP = -1 := by
  have hZ : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).1) = ginstMono 1 0 0 0 := by
    funext ω
    simp [ginstMono]
  refine ⟨fun t => ?_, fun t => ?_, fun r t hrt => ?_, fun t => ?_, ?_⟩
  · by_cases ht : t = 1
    · have e : dynExX t = ginstMono 1 0 0 0 := by
        rw [← hZ]
        funext ω
        simp [dynExX, ht]
      rw [e]
      exact ginst_memLp_mono 1 0 0 0
    · have e : dynExX t = fun _ => 0 := by
        funext ω
        simp [dynExX, ht]
      rw [e]
      exact MemLp.zero'
  · by_cases ht : t = 0
    · have e : dynExE t = ginstMono 1 0 0 0 := by
        rw [← hZ]
        funext ω
        simp [dynExE, ht]
      rw [e]
      exact ginst_memLp_mono 1 0 0 0
    · have e : dynExE t = fun _ => 0 := by
        funext ω
        simp [dynExE, ht]
      rw [e]
      exact MemLp.zero'
  · have e : ∀ ω, dynExX r ω * dynExE t ω = 0 := fun ω => by
      unfold dynExX dynExE
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp
    simp_rw [e, integral_zero]
  · by_cases ht : t = 0
    · rw [dyn_inst_mom (i := 1) (j := 0) (k := 0) (c := 1) fun ω => by
        simp [dynExE, ht, ginstMono]]
      simp only [ginst_m0, ginst_m1]
      ring
    · simp [dynExE, ht]
  · rw [dyn_inst_mom (i := 2) (j := 0) (k := 0) (c := -1) fun ω => by
      simp [dynExX, dynExE, ginstMono]
      ring]
    simp only [ginst_m0, ginst_m2]
    ring

end Hansen.PanelData
