/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.ContinuousMapping

/-!
# Stochastic order symbols (Hansen §6.7, p. 160; Hayashi §2.1, pp. 93, 97)

For random elements `Zₙ` of a real normed space and constants `aₙ`:

* `IsOpOne` (`Zₙ = O_p(1)`, bounded in probability, i.e. tight): for every `ε > 0` there is `M`
  with `P[‖Zₙ‖ > M] ≤ ε` eventually; `stochorder_isOpOne_iff_limsup` is Hansen's form
  `limsup P[‖Zₙ‖ > M_ε] ≤ ε`. `IsOp Z a` (`O_p(aₙ)`) and `Isop Z a` (`o_p(aₙ)`) rescale by
  `aₙ⁻¹`; `stochorder_isop_one_iff` (`o_p(1)` is `Zₙ →p 0`).
* The algebra (Hansen p. 160): `stochorder_isop_add`, `stochorder_isOpOne_add`,
  `stochorder_isOpOne_add_isop`, `stochorder_isop_mul`,
  `stochorder_isop_mul_isOpOne` (`o_p(1)O_p(1) = o_p(1)`), `stochorder_isOpOne_mul`, and
  `stochorder_isOpOne_of_isop`
  (`o_p(1) ⇒ O_p(1)`); also scalar–vector products (`stochorder_isop_smul_isOpOne`) and the
  domination
  principle `stochorder_isop_of_norm_le_mul` behind them.
* `stochorder_isop_of_isOp`: `Zₙ = O_p(aₙ)` and `aₙ/bₙ → 0` give `Zₙ = o_p(bₙ)` (Hansen p. 160).
* `stochorder_isOpOne_of_tendstoInDistribution`: convergence in distribution implies `O_p(1)`
  (tightness, from the portmanteau theorem via Miao's `gm_tight_of_tendstoInDistribution`).
* `theorem_6_11`, `theorem_6_11_o`: Hansen Theorem 6.11 (moment bounds, Markov's inequality).
* `stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution`: Hayashi Review Question 2.1.4,
  `√n(θ̂ₙ − θ) →d` anything implies `θ̂ₙ →p θ`.
-/

namespace Econometrics.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {E : Type*} [NormedAddCommGroup E]

/-- Hansen, §6.7, p. 160: `Zₙ = O_p(1)` ("big oh-P-one", bounded in probability): for every
`ε > 0` there is a constant `M` with `P[‖Zₙ‖ > M] ≤ ε` for all large `n`. -/
def IsOpOne (P : Measure Ω) (Z : ℕ → Ω → E) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ᶠ n in atTop, P {ω | M < ‖Z n ω‖} ≤ ε

/-- Hansen, §6.7, p. 160: `Zₙ = O_p(aₙ)` if `aₙ⁻¹ Zₙ = O_p(1)`. -/
def IsOp [NormedSpace ℝ E] (P : Measure Ω) (Z : ℕ → Ω → E) (a : ℕ → ℝ) : Prop :=
  IsOpOne P fun n ω => (a n)⁻¹ • Z n ω

/-- Hansen, §6.7, p. 160: `Zₙ = o_p(aₙ)` if `aₙ⁻¹ Zₙ →p 0`. -/
def Isop [NormedSpace ℝ E] (P : Measure Ω) (Z : ℕ → Ω → E) (a : ℕ → ℝ) : Prop :=
  TendstoInMeasure P (fun n ω => (a n)⁻¹ • Z n ω) atTop 0

/-- Hansen, §6.7, p. 160: `Zₙ = o_p(1)` means `Zₙ →p 0`. -/
theorem stochorder_isop_one_iff [NormedSpace ℝ E] {P : Measure Ω} {Z : ℕ → Ω → E} :
    Isop P Z (fun _ => 1) ↔ TendstoInMeasure P Z atTop 0 := by
  simp [Isop]

/-- Hansen, §6.7, p. 160: `Zₙ = O_p(1)` in the book's form: for every `ε > 0` there is
`M_ε < ∞` with `limsup_n P[‖Zₙ‖ > M_ε] ≤ ε`. -/
theorem stochorder_isOpOne_iff_limsup {P : Measure Ω} {Z : ℕ → Ω → E} :
    IsOpOne P Z ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ,
      limsup (fun n => P {ω | M < ‖Z n ω‖}) atTop ≤ ε := by
  refine ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · obtain ⟨M, hM⟩ := h ε hε
    exact ⟨M, limsup_le_of_le (by isBoundedDefault) hM⟩
  · rcases eq_or_ne ε ∞ with rfl | hεt
    · exact ⟨0, Eventually.of_forall fun _ => le_top⟩
    obtain ⟨M, hM⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨M, (eventually_lt_of_limsup_lt (hM.trans_lt (ENNReal.half_lt_self hε.ne' hεt))).mono
      fun n hn => hn.le⟩

/-- Enlarging the bound: `O_p(1)` with a nonnegative (in fact arbitrarily large) bound. -/
theorem IsOpOne.exists_pos {P : Measure Ω} {Z : ℕ → Ω → E} (h : IsOpOne P Z) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P {ω | M < ‖Z n ω‖} ≤ ε := by
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), hM.mono fun n hn => ?_⟩
  exact (measure_mono fun ω (hω : max M 1 < ‖Z n ω‖) =>
    (lt_of_le_of_lt (le_max_left M 1) hω : M < ‖Z n ω‖)).trans hn

/-- Hansen, §6.7, p. 160: `Zₙ = o_p(1)` implies `Zₙ = O_p(1)`. -/
theorem stochorder_isOpOne_of_isop {P : Measure Ω} {Z : ℕ → Ω → E}
    (h : TendstoInMeasure P Z atTop 0) : IsOpOne P Z := by
  intro ε hε
  rw [tendstoInMeasure_iff_norm] at h
  refine ⟨1, ?_⟩
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (h 1 one_pos)) ε hε] with n hn
  refine le_trans (measure_mono fun ω (hω : 1 < ‖Z n ω‖) => ?_) hn
  simpa using hω.le

/-- Hansen, §6.7, p. 160: `o_p(1) + o_p(1) = o_p(1)`. -/
theorem stochorder_isop_add {P : Measure Ω} {X Y : ℕ → Ω → E} (hX : TendstoInMeasure P X atTop 0)
    (hY : TendstoInMeasure P Y atTop 0) :
    TendstoInMeasure P (fun n ω => X n ω + Y n ω) atTop 0 := by
  have h := cmt_plim_add (β := (0 : E)) (γ := 0) hX hY
  rw [add_zero] at h
  exact h

/-- Hansen, §6.7, p. 160: `O_p(1) + O_p(1) = O_p(1)`. -/
theorem stochorder_isOpOne_add {P : Measure Ω} {X Y : ℕ → Ω → E} (hX : IsOpOne P X) (hY : IsOpOne P
    Y) :
    IsOpOne P (fun n ω => X n ω + Y n ω) := by
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hX (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨M₂, hM₂⟩ := hY (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨M₁ + M₂, ?_⟩
  filter_upwards [hM₁, hM₂] with n h₁ h₂
  calc P {ω | M₁ + M₂ < ‖X n ω + Y n ω‖}
      ≤ P ({ω | M₁ < ‖X n ω‖} ∪ {ω | M₂ < ‖Y n ω‖}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
        exact absurd (show M₁ + M₂ < ‖X n ω + Y n ω‖ from hω)
          (not_lt.2 ((norm_add_le _ _).trans (add_le_add hn.1 hn.2)))
    _ ≤ P {ω | M₁ < ‖X n ω‖} + P {ω | M₂ < ‖Y n ω‖} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h₁ h₂
    _ = ε := ENNReal.add_halves ε

/-- Hansen, §6.7, p. 160: `o_p(1) + O_p(1) = O_p(1)`. -/
theorem stochorder_isOpOne_add_isop {P : Measure Ω} {X Y : ℕ → Ω → E}
    (hX : TendstoInMeasure P X atTop 0) (hY : IsOpOne P Y) :
    IsOpOne P (fun n ω => X n ω + Y n ω) :=
  stochorder_isOpOne_add (stochorder_isOpOne_of_isop hX) hY

/-- The domination principle behind the product rules: if `‖Wₙ‖ ≤ |uₙ| · vₙ` with
`uₙ = o_p(1)` and `vₙ = O_p(1)` (real), then `Wₙ = o_p(1)`. -/
theorem stochorder_isop_of_norm_le_mul {F : Type*} [SeminormedAddCommGroup F] {P : Measure Ω}
    {W : ℕ → Ω → F} {u v : ℕ → Ω → ℝ} (hu : TendstoInMeasure P u atTop 0) (hv : IsOpOne P v)
    (hle : ∀ n ω, ‖W n ω‖ ≤ |u n ω| * |v n ω|) : TendstoInMeasure P W atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hu ⊢
  simp only [Pi.zero_apply, sub_zero] at hu ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨M, hM, hev⟩ := hv.exists_pos (ENNReal.half_pos hη.ne')
  have hu' := (ENNReal.tendsto_nhds_zero.1 (hu (ε / M) (by positivity))) (η / 2)
    (ENNReal.half_pos hη.ne')
  filter_upwards [hev, hu'] with n h₁ h₂
  calc P {ω | ε ≤ ‖W n ω‖}
      ≤ P ({ω | M < ‖v n ω‖} ∪ {ω | ε / M ≤ ‖u n ω‖}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le,
          Real.norm_eq_abs] at hn hω
        have hlt : |u n ω| * |v n ω| < ε := by
          rcases eq_or_lt_of_le (abs_nonneg (v n ω)) with h0 | h0
          · rw [← h0, mul_zero]
            exact hε
          · calc |u n ω| * |v n ω| < ε / M * |v n ω| := mul_lt_mul_of_pos_right hn.2 h0
              _ ≤ ε / M * M := mul_le_mul_of_nonneg_left hn.1 (by positivity)
              _ = ε := div_mul_cancel₀ _ hM.ne'
        exact absurd ((hle n ω).trans_lt hlt) (not_lt.2 hω)
    _ ≤ P {ω | M < ‖v n ω‖} + P {ω | ε / M ≤ ‖u n ω‖} := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add h₁ h₂
    _ = η := ENNReal.add_halves η

/-- Hansen, §6.7, p. 160: `o_p(1) O_p(1) = o_p(1)`, for a real `o_p(1)` factor times a vector
`O_p(1)` factor. -/
theorem stochorder_isop_smul_isOpOne [NormedSpace ℝ E] {P : Measure Ω} {u : ℕ → Ω → ℝ} {Y : ℕ → Ω →
    E}
    (hu : TendstoInMeasure P u atTop 0) (hY : IsOpOne P Y) :
    TendstoInMeasure P (fun n ω => u n ω • Y n ω) atTop 0 :=
  stochorder_isop_of_norm_le_mul (v := fun n ω => ‖Y n ω‖) hu
    (fun ε hε => (hY ε hε).imp fun M hM => by simpa using hM)
    fun n ω => by rw [norm_smul, Real.norm_eq_abs, abs_norm]

/-- Hansen, §6.7, p. 160: `o_p(1) O_p(1) = o_p(1)` (real factors). -/
theorem stochorder_isop_mul_isOpOne {P : Measure Ω} {u v : ℕ → Ω → ℝ} (hu : TendstoInMeasure P u
    atTop 0)
    (hv : IsOpOne P v) : TendstoInMeasure P (fun n ω => u n ω * v n ω) atTop 0 :=
  stochorder_isop_of_norm_le_mul hu hv fun n ω => by rw [Real.norm_eq_abs, abs_mul]

/-- Hansen, §6.7, p. 160: `o_p(1) o_p(1) = o_p(1)`. -/
theorem stochorder_isop_mul {P : Measure Ω} {u v : ℕ → Ω → ℝ} (hu : TendstoInMeasure P u atTop 0)
    (hv : TendstoInMeasure P v atTop 0) :
    TendstoInMeasure P (fun n ω => u n ω * v n ω) atTop 0 :=
  stochorder_isop_mul_isOpOne hu (stochorder_isOpOne_of_isop hv)

/-- Hansen, §6.7, p. 160: `O_p(1) O_p(1) = O_p(1)` (a real factor times a vector factor). -/
theorem stochorder_isOpOne_smul [NormedSpace ℝ E] {P : Measure Ω} {u : ℕ → Ω → ℝ} {Y : ℕ → Ω → E}
    (hu : IsOpOne P u)
    (hY : IsOpOne P Y) : IsOpOne P (fun n ω => u n ω • Y n ω) := by
  intro ε hε
  obtain ⟨M₁, hM₁, h₁⟩ := hu.exists_pos (ENNReal.half_pos hε.ne')
  obtain ⟨M₂, hM₂, h₂⟩ := hY.exists_pos (ENNReal.half_pos hε.ne')
  refine ⟨M₁ * M₂, ?_⟩
  filter_upwards [h₁, h₂] with n h₁ h₂
  calc P {ω | M₁ * M₂ < ‖u n ω • Y n ω‖}
      ≤ P ({ω | M₁ < ‖u n ω‖} ∪ {ω | M₂ < ‖Y n ω‖}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
        rw [Set.mem_ofPred_eq, norm_smul] at hω
        exact absurd hω (not_lt.2 (mul_le_mul hn.1 hn.2 (norm_nonneg _) hM₁.le))
    _ ≤ P {ω | M₁ < ‖u n ω‖} + P {ω | M₂ < ‖Y n ω‖} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h₁ h₂
    _ = ε := ENNReal.add_halves ε

/-- Hansen, §6.7, p. 160: `O_p(1) O_p(1) = O_p(1)` (real factors). -/
theorem stochorder_isOpOne_mul {P : Measure Ω} {u v : ℕ → Ω → ℝ} (hu : IsOpOne P u) (hv : IsOpOne P
    v) :
    IsOpOne P (fun n ω => u n ω * v n ω) :=
  stochorder_isOpOne_smul hu hv

/-- Hansen, §6.7, p. 160: if `Zₙ = O_p(aₙ)` (with `aₙ ≠ 0`) and `aₙ/bₙ → 0`, then
`Zₙ = o_p(bₙ)`. -/
theorem stochorder_isop_of_isOp [NormedSpace ℝ E] {P : Measure Ω} {Z : ℕ → Ω → E} {a b : ℕ → ℝ}
    (ha : ∀ n, a n ≠ 0)
    (hZ : IsOp P Z a) (hab : Tendsto (fun n => a n / b n) atTop (𝓝 0)) : Isop P Z b := by
  have hc : TendstoInMeasure P (fun n (_ : Ω) => a n / b n) atTop 0 := by
    exact modes_tendstoInMeasure_of_tendsto_const (P := P) hab
  have h := stochorder_isop_smul_isOpOne hc hZ
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  change (a n / b n) • (a n)⁻¹ • Z n ω = (b n)⁻¹ • Z n ω
  rw [smul_smul, div_eq_mul_inv, mul_comm (a n), mul_assoc, mul_inv_cancel₀ (ha n), mul_one]

/-- Hansen, §6.7, p. 160, and Hayashi, p. 97: a sequence converging in distribution is bounded
in probability, `Zₙ →d Z ⇒ Zₙ = O_p(1)` (tightness, Miao's
`gm_tight_of_tendstoInDistribution`). -/
theorem stochorder_isOpOne_of_tendstoInDistribution [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → E} {Z' : Ω' → E} (h : TendstoInDistribution Z atTop Z' (fun _ => P) P') :
    IsOpOne P Z := by
  intro ε hε
  have hn := h.continuous_comp (g := fun x : E => ‖x‖) continuous_norm
  obtain ⟨R, -, hR⟩ := Miao.StructuralEstimation.gm_tight_of_tendstoInDistribution hn hε
  refine ⟨R, hR.mono fun n hn => le_trans (measure_mono fun ω (hω : R < ‖Z n ω‖) => ?_) hn.le⟩
  change R ≤ |‖Z n ω‖|
  rw [abs_norm]
  exact hω.le

/-- Hayashi, **Review Question 2.1.4** (p. 97): if `√n (θ̂ₙ − θ) →d z` (any limit, e.g.
`N(0, σ²)`) then `θ̂ₙ →p θ`, since `θ̂ₙ − θ = n^{-1/2} · √n(θ̂ₙ − θ) = o(1) O_p(1)`. -/
theorem stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution [NormedSpace ℝ E]
    [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {θhat : ℕ → Ω → E} {θ : E} {Z' : Ω' → E}
    (h : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ)) atTop Z'
      (fun _ => P) P') :
    TendstoInMeasure P θhat atTop (fun _ => θ) := by
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (Real.sqrt n)⁻¹) atTop 0 := by
    have h1 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop))
    exact modes_tendstoInMeasure_of_tendsto_const (P := P) h1
  have h2 := stochorder_isop_smul_isOpOne hc (stochorder_isOpOne_of_tendstoInDistribution h)
  rw [modes_tendstoInMeasure_iff_sub]
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hs : Real.sqrt (n : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast Nat.lt_of_lt_of_le zero_lt_one hn)).ne'
  simp only [smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- The event in Theorem 6.11: `M ≤ ‖aₙ^{-1/δ} Zₙ‖` implies `M^δ aₙ ≤ ‖Zₙ‖^δ`. -/
theorem stochorder_rpow_le [NormedSpace ℝ E] {M a δ : ℝ} (hM : 0 ≤ M) (ha : 0 < a)
    (hδ : 0 < δ) {z : E} (h : M ≤ ‖(a ^ (1 / δ))⁻¹ • z‖) : M ^ δ * a ≤ ‖z‖ ^ δ := by
  have hap : 0 < a ^ (1 / δ) := Real.rpow_pos_of_pos ha _
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hap.le, inv_mul_eq_div, le_div_iff₀ hap] at h
  have h2 := Real.rpow_le_rpow (mul_nonneg hM hap.le) h hδ.le
  rwa [Real.mul_rpow hM hap.le, ← Real.rpow_mul ha.le, one_div_mul_cancel hδ.ne',
    Real.rpow_one] at h2

/-- Markov's inequality in the form used for Theorem 6.11. -/
theorem stochorder_markov [NormedSpace ℝ E] {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → E}
    {M a δ : ℝ} (hM : 0 < M) (ha : 0 < a) (hδ : 0 < δ)
    (hint : Integrable (fun ω => ‖Z ω‖ ^ δ) P) :
    P.real {ω | M ≤ ‖(a ^ (1 / δ))⁻¹ • Z ω‖} ≤ (∫ ω, ‖Z ω‖ ^ δ ∂P) / (M ^ δ * a) := by
  have hc : 0 < M ^ δ * a := mul_pos (Real.rpow_pos_of_pos hM _) ha
  rw [le_div_iff₀ hc, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω =>
    stochorder_rpow_le hM.le ha hδ hω) hc.le) ?_
  exact mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => Real.rpow_nonneg (norm_nonneg _) _) hint _

/-- **Theorem 6.11** (Hansen, p. 160), first part: if `E‖Zₙ‖^δ = O(aₙ)` for some `δ > 0`
(`aₙ > 0`) then `Zₙ = O_p(aₙ^{1/δ})`. -/
theorem theorem_6_11 [NormedSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → E} {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (ha : ∀ n, 0 < a n)
    (hint : ∀ n, Integrable (fun ω => ‖Z n ω‖ ^ δ) P)
    (hO : ∃ C, ∀ᶠ n in atTop, ∫ ω, ‖Z n ω‖ ^ δ ∂P ≤ C * a n) :
    IsOp P Z (fun n => a n ^ (1 / δ)) := by
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hεt
  · exact ⟨0, Eventually.of_forall fun _ => le_top⟩
  obtain ⟨C, hC⟩ := hO
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  set C' := max C 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set M := (C' / ε.toReal) ^ (1 / δ) with hMdef
  have hMpos : 0 < M := Real.rpow_pos_of_pos (div_pos hC'pos hεr) _
  have hMδ : M ^ δ = C' / ε.toReal := by
    rw [hMdef, ← Real.rpow_mul (div_pos hC'pos hεr).le, one_div_mul_cancel hδ.ne',
      Real.rpow_one]
  refine ⟨M, hC.mono fun n hn => ?_⟩
  have h1 := stochorder_markov (Z := Z n) hMpos (ha n) hδ (hint n)
  have h2 : (∫ ω, ‖Z n ω‖ ^ δ ∂P) / (M ^ δ * a n) ≤ ε.toReal := by
    rw [div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hMpos _) (ha n)), hMδ]
    calc ∫ ω, ‖Z n ω‖ ^ δ ∂P ≤ C * a n := hn
      _ ≤ C' * a n := mul_le_mul_of_nonneg_right (le_max_left _ _) (ha n).le
      _ = ε.toReal * (C' / ε.toReal * a n) := by field_simp
  have h3 : P.real {ω | M < ‖(a n ^ (1 / δ))⁻¹ • Z n ω‖} ≤ ε.toReal :=
    (measureReal_mono fun ω (hω : M < _) => (le_of_lt hω : M ≤ _)).trans (h1.trans h2)
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact (ENNReal.ofReal_le_iff_le_toReal hεt).2 h3

/-- **Theorem 6.11** (Hansen, p. 160), second part: if `E‖Zₙ‖^δ = o(aₙ)` for some `δ > 0`
(`aₙ > 0`) then `Zₙ = o_p(aₙ^{1/δ})`. -/
theorem theorem_6_11_o [NormedSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → E} {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (ha : ∀ n, 0 < a n)
    (hint : ∀ n, Integrable (fun ω => ‖Z n ω‖ ^ δ) P)
    (ho : Tendsto (fun n => (∫ ω, ‖Z n ω‖ ^ δ ∂P) / a n) atTop (𝓝 0)) :
    Isop P Z (fun n => a n ^ (1 / δ)) := by
  rw [Isop, tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simp only [Pi.zero_apply, sub_zero]
  have hεδ : 0 < ε ^ δ := Real.rpow_pos_of_pos hε _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => (∫ ω, ‖Z n ω‖ ^ δ ∂P) / a n / ε ^ δ) (by simpa using ho.div_const (ε ^ δ))
    (fun _ => measureReal_nonneg) fun n => ?_
  refine (stochorder_markov (Z := Z n) hε (ha n) hδ (hint n)).trans (le_of_eq ?_)
  change _ = (∫ ω, ‖Z n ω‖ ^ δ ∂P) / a n / ε ^ δ
  rw [div_div, mul_comm]

end Econometrics.Asymptotics
