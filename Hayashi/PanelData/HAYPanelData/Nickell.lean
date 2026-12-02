/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYPanelData.Asymptotics
import HAYPanelData.FixedEffects

/-!
# The Nickell bias of fixed effects in a dynamic panel

Hayashi, *Econometrics* (2000), Analytical Exercise 4, p. 356, and §5.4, p. 345.

The dynamic model `yᵢₘ = αᵢ + ρyᵢ,ₘ₋₁ + ηᵢₘ` (`m = 1, …, M`) with `E(αᵢηᵢₘ) = 0`,
`E(yᵢ₀ηᵢₘ) = 0`, `E(ηᵢₘηᵢₕ) = 0` (`m ≠ h`) and `E(ηᵢₘ²) = σ²`. Periods are indexed by `ℕ`
(`y 0` is the initial condition); the model's `M` equations by `Fin M` (equation `m` has
dependent variable `y (m + 1)`, regressor `y m` and error `η (m + 1)`).

Proved:
* (a) the system in the form (5.1.1″): `Fᵢ = (yᵢ₀, …, yᵢ,M₋₁)'`, no `bᵢ` (`exercise_5_4_a`);
* the hint of (b): `yᵢₘ = Σⱼ<ₘ ρʲηᵢ,ₘ₋ⱼ + (Σⱼ<ₘ ρʲ)αᵢ + ρᵐyᵢ₀` (`exercise_5_4_hint`);
* (b) `E(yᵢₘηᵢₕ) = 0` for `m < h` and (c) `E(yᵢₘηᵢₕ) = ρ^{m−h}σ²` for `m ≥ h`
  (`exercise_5_4_b`, `exercise_5_4_c`);
* (c) `E(Fᵢ'Qηᵢ) = −(σ²/M)[(M − 1) − Mρ + ρ^M]/(1 − ρ)²` exactly (`exercise_5_4_c_bias`; the
  survey's numerical check agrees; Hansen's (17.86) is the business of the Hansen project);
  `(M − 1) − Mρ + ρ^M > 0` for `ρ < 1`, `M ≥ 2` (`nickell_pos`);
* (d) in an i.i.d. sample, the fixed-effects estimator converges in probability to
  `ρ + E(F̃'F̃)⁻¹E(F̃'η̃) ≠ ρ`, so it is inconsistent (`exercise_5_4_d`): the cross orthogonalities
  of (5.2.6) fail (`E(ηᵢₕyᵢₘ) ≠ 0` for `m ≥ h`);
* p. 345: `E(yᵢ₁ηᵢ₁) = Var(ηᵢ₁) ≠ 0` (`nickell_p345`).
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open Econometrics.Asymptotics Hayashi.LargeSampleTheory

/-- Hayashi, Analytical Exercise 4, p. 356: the path of the dynamic model,
`y 0 = yᵢ₀`, `y (m + 1) = α + ρ·y m + η (m + 1)`. -/
def nickY (y0 α ρ : ℝ) (η : ℕ → ℝ) : ℕ → ℝ
  | 0 => y0
  | m + 1 => α + ρ * nickY y0 α ρ η m + η (m + 1)

/-- Hayashi, Analytical Exercise 4(b), hint: `yₘ = ηₘ + ρηₘ₋₁ + ⋯ + ρ^{m−1}η₁ +
((1 − ρᵐ)/(1 − ρ))α + ρᵐy₀`, with `(1 − ρᵐ)/(1 − ρ)` written as `Σⱼ<ₘ ρʲ`. -/
theorem exercise_5_4_hint (y0 α ρ : ℝ) (η : ℕ → ℝ) (m : ℕ) :
    nickY y0 α ρ η m = ∑ j ∈ range m, ρ ^ j * η (m - j) + (∑ j ∈ range m, ρ ^ j) * α +
      ρ ^ m * y0 := by
  induction m with
  | zero => simp [nickY]
  | succ m ih =>
    rw [nickY, ih, sum_range_succ', sum_range_succ']
    have e : ∀ j ∈ range m, ρ ^ (j + 1) * η (m + 1 - (j + 1)) = ρ * (ρ ^ j * η (m - j)) :=
      fun j _ => by rw [Nat.add_sub_add_right, pow_succ]; ring
    rw [sum_congr rfl e, ← mul_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ]
    rw [show ∑ j ∈ range m, ρ ^ j * ρ = ρ * ∑ j ∈ range m, ρ ^ j by
      rw [mul_sum]; exact sum_congr rfl fun j _ => mul_comm _ _]
    ring

/-- `(1 − ρᵐ)/(1 − ρ) = Σⱼ<ₘ ρʲ` for `ρ ≠ 1`. -/
theorem nickell_geom (ρ : ℝ) (hρ : ρ ≠ 1) (m : ℕ) :
    ∑ j ∈ range m, ρ ^ j = (1 - ρ ^ m) / (1 - ρ) := by
  have h1 : (1 : ℝ) - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  rw [geom_sum_eq hρ, div_eq_div_iff (sub_ne_zero.2 hρ) h1]
  ring

/-- `Σₘ<M Σⱼ<ₘ ρʲ = [(M − 1) − Mρ + ρ^M]/(1 − ρ)²` for `ρ ≠ 1`. -/
theorem nickell_double_sum (ρ : ℝ) (hρ : ρ ≠ 1) (M : ℕ) :
    ∑ m ∈ range M, ∑ j ∈ range m, ρ ^ j =
      (((M : ℝ) - 1) - M * ρ + ρ ^ M) / (1 - ρ) ^ 2 := by
  have h1 : (1 : ℝ) - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, nickell_geom ρ hρ]
    field_simp
    push_cast
    ring

/-- `(M − 1) − Mρ + ρ^M = (1 − ρ)²Σₘ<M Σⱼ<ₘ ρʲ > 0` for `ρ < 1` and `M ≥ 2` (each inner sum
with `m ≥ 1` is positive since `Σⱼ<ₘ ρʲ = (1 − ρᵐ)/(1 − ρ)` and for `ρ ≤ −1` the partial sums
are still positive at even and odd lengths); here proved for `|ρ| < 1`. -/
theorem nickell_pos {ρ : ℝ} (hρ : |ρ| < 1) {M : ℕ} (hM : 2 ≤ M) :
    0 < ((M : ℝ) - 1) - M * ρ + ρ ^ M := by
  have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hρ; norm_num at hρ
  have hpos : (0 : ℝ) < (1 - ρ) ^ 2 := by
    have : ρ < 1 := (abs_lt.1 hρ).2
    positivity
  have hs := nickell_double_sum ρ hρ1 M
  have hsum : 0 < ∑ m ∈ range M, ∑ j ∈ range m, ρ ^ j := by
    have hterm : ∀ m ∈ range M, 0 ≤ ∑ j ∈ range m, ρ ^ j := fun m _ => by
      rw [nickell_geom ρ hρ1]
      have h1 : 0 < 1 - ρ := by linarith [(abs_lt.1 hρ).2]
      have h2 : |ρ ^ m| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ρ) hρ.le
      exact div_nonneg (by linarith [(abs_le.1 h2).2]) h1.le
    have h2 : (1 : ℕ) ∈ range M := mem_range.2 (by omega)
    have hpos2 : 0 < ∑ j ∈ range 1, ρ ^ j := by simp
    exact lt_of_lt_of_le hpos2 (single_le_sum hterm h2)
  rw [hs] at hsum
  exact (div_pos_iff_of_pos_right hpos).1 hsum

/-! ### Moments -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The path is square integrable when `y₀`, `α` and the `ηⱼ` are. -/
theorem nickell_memLp {P : Measure Ω} {Y0 α : Ω → ℝ} {η : ℕ → Ω → ℝ} (hY0 : MemLp Y0 2 P)
    (hα : MemLp α 2 P) (hη : ∀ j, MemLp (η j) 2 P) (ρ : ℝ) (m : ℕ) :
    MemLp (fun ω => nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m) 2 P := by
  induction m with
  | zero => simpa [nickY] using hY0
  | succ m ih => exact (hα.add (ih.const_mul ρ)).add (hη (m + 1))

/-- Hayashi, **Analytical Exercise 4(b)–(c)**, p. 356: with `E(αηₕ) = 0`, `E(y₀ηₕ) = 0` and
`E(ηₘηₕ) = σ²·[m = h]` (`m, h ≥ 1`), `E(yₘηₕ) = ρ^{m−h}σ²` if `h ≤ m` and `0` if `m < h`. -/
theorem exercise_5_4_bc {P : Measure Ω} {Y0 α : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 ρ : ℝ}
    (hY0 : MemLp Y0 2 P) (hα : MemLp α 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (hαη : ∀ h, 1 ≤ h → ∫ ω, α ω * η h ω ∂P = 0)
    (hy0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    (m h : ℕ) (hh : 1 ≤ h) :
    ∫ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m * η h ω ∂P =
      if h ≤ m then ρ ^ (m - h) * σ2 else 0 := by
  have e : ∀ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m * η h ω =
      ∑ j ∈ range m, ρ ^ j * (η (m - j) ω * η h ω) +
        (∑ j ∈ range m, ρ ^ j) * (α ω * η h ω) + ρ ^ m * (Y0 ω * η h ω) := fun ω => by
    rw [exercise_5_4_hint, add_mul, add_mul, sum_mul]
    simp only [mul_assoc]
  have hi : ∀ j, Integrable (fun ω => ρ ^ j * (η (m - j) ω * η h ω)) P := fun j =>
    ((hη _).integrable_mul (hη h)).const_mul _
  simp_rw [e]
  have hs : Integrable (fun ω => ∑ j ∈ range m, ρ ^ j * (η (m - j) ω * η h ω)) P :=
    integrable_finsetSum _ fun j _ => hi j
  have ha : Integrable (fun ω => (∑ j ∈ range m, ρ ^ j) * (α ω * η h ω)) P :=
    (hα.integrable_mul (hη h)).const_mul _
  have hy : Integrable (fun ω => ρ ^ m * (Y0 ω * η h ω)) P :=
    (hY0.integrable_mul (hη h)).const_mul _
  have hsa : Integrable (fun ω => ∑ j ∈ range m, ρ ^ j * (η (m - j) ω * η h ω) +
      (∑ j ∈ range m, ρ ^ j) * (α ω * η h ω)) P := hs.add ha
  rw [integral_add hsa hy, integral_add hs ha, integral_const_mul, integral_const_mul,
    hαη h hh, hy0η h hh, mul_zero, mul_zero, add_zero, add_zero,
    integral_finsetSum _ fun j _ => hi j]
  have hterm : ∀ j ∈ range m, ∫ ω, ρ ^ j * (η (m - j) ω * η h ω) ∂P =
      if j = m - h then (if h ≤ m then ρ ^ (m - h) * σ2 else 0) else 0 := fun j hj => by
    rw [mem_range] at hj
    rw [integral_const_mul, hηη (m - j) h (by omega) hh]
    by_cases hjm : j = m - h
    · subst hjm
      by_cases hle : h ≤ m
      · have hmh : m - (m - h) = h := by omega
        simp [hmh, hle, mul_comm]
      · have hmh : m - (m - h) ≠ h := by omega
        simp [hmh, hle]
    · have hne : m - j ≠ h := by omega
      simp [hne, hjm]
  rw [sum_congr rfl hterm, sum_ite_eq']
  by_cases hle : h ≤ m
  · have hmem : m - h ∈ range m := mem_range.2 (by omega)
    simp [hmem, hle]
  · simp [hle]

/-- Hayashi, **Analytical Exercise 4(b)**, p. 356: `E(yᵢₘηᵢₕ) = 0` if `m < h`. -/
theorem exercise_5_4_b {P : Measure Ω} {Y0 α : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 ρ : ℝ}
    (hY0 : MemLp Y0 2 P) (hα : MemLp α 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (hαη : ∀ h, 1 ≤ h → ∫ ω, α ω * η h ω ∂P = 0)
    (hy0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    {m h : ℕ} (hmh : m < h) :
    ∫ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m * η h ω ∂P = 0 := by
  rw [exercise_5_4_bc hY0 hα hη hαη hy0η hηη m h (by omega)]
  simp only [show ¬ h ≤ m by omega, ↓reduceIte]

/-- Hayashi, **Analytical Exercise 4(c)**, p. 356: `E(yᵢₘηᵢₕ) = ρ^{m−h}σ²` if `1 ≤ h ≤ m`. -/
theorem exercise_5_4_c {P : Measure Ω} {Y0 α : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 ρ : ℝ}
    (hY0 : MemLp Y0 2 P) (hα : MemLp α 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (hαη : ∀ h, 1 ≤ h → ∫ ω, α ω * η h ω ∂P = 0)
    (hy0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    {m h : ℕ} (hh : 1 ≤ h) (hmh : h ≤ m) :
    ∫ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m * η h ω ∂P = ρ ^ (m - h) * σ2 := by
  rw [exercise_5_4_bc hY0 hα hη hαη hy0η hηη m h hh]
  simp only [hmh, ↓reduceIte]

/-- Hayashi, p. 345: in the first equation `E(yᵢ₁ηᵢ₁) = Var(ηᵢ₁)`, so `yᵢ₁` (a regressor of the
second equation) is correlated with `ηᵢ₁` and the cross orthogonalities fail. -/
theorem nickell_p345 {P : Measure Ω} {Y0 α : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 ρ : ℝ}
    (hY0 : MemLp Y0 2 P) (hα : MemLp α 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (hαη : ∀ h, 1 ≤ h → ∫ ω, α ω * η h ω ∂P = 0)
    (hy0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0) :
    ∫ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) 1 * η 1 ω ∂P = σ2 := by
  rw [exercise_5_4_c hY0 hα hη hαη hy0η hηη le_rfl le_rfl]
  simp

/-- Hayashi, **Analytical Exercise 4(c)** (optional part), p. 356: with `Fᵢ = (yᵢ₀, …, yᵢ,M₋₁)'`
and `ηᵢ = (ηᵢ₁, …, ηᵢM)'`, `E(Fᵢ'Qηᵢ) = ΣₘΣₕ qₘₕE(yᵢₘηᵢ,ₕ₊₁) =
−(σ²/M)[(M − 1) − Mρ + ρ^M]/(1 − ρ)²` exactly (`ρ ≠ 1`). -/
theorem exercise_5_4_c_bias {P : Measure Ω} {Y0 α : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 ρ : ℝ}
    (hY0 : MemLp Y0 2 P) (hα : MemLp α 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (hαη : ∀ h, 1 ≤ h → ∫ ω, α ω * η h ω ∂P = 0)
    (hy0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    {M : ℕ} (hρ : ρ ≠ 1) :
    ∑ m : Fin M, ∑ h : Fin M, withinQ (Fin M) m h *
        ∫ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m * η (h + 1) ω ∂P =
      -(σ2 / M) * ((((M : ℝ) - 1) - M * ρ + ρ ^ M) / (1 - ρ) ^ 2) := by
  have hc : ∀ m h : ℕ, ∫ ω, nickY (Y0 ω) (α ω) ρ (fun j => η j ω) m * η (h + 1) ω ∂P =
      if h + 1 ≤ m then ρ ^ (m - (h + 1)) * σ2 else 0 := fun m h =>
    exercise_5_4_bc hY0 hα hη hαη hy0η hηη m (h + 1) (by omega)
  simp only [hc, within_Q_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  have hdiag : ∀ m : Fin M, (if (m : ℕ) + 1 ≤ m then ρ ^ ((m : ℕ) - ((m : ℕ) + 1)) * σ2 else 0)
      = 0 := fun m => by simp
  simp only [hdiag, Finset.sum_const_zero, zero_sub]
  have hinner : ∀ m : ℕ, m ≤ M → ∑ h : Fin M,
      (if (h : ℕ) + 1 ≤ m then ρ ^ (m - ((h : ℕ) + 1)) * σ2 else 0) =
        σ2 * ∑ j ∈ range m, ρ ^ j := fun m hm => by
    rw [Fin.sum_univ_eq_sum_range (fun h => if h + 1 ≤ m then ρ ^ (m - (h + 1)) * σ2 else 0),
      ← Finset.sum_filter]
    have hf : (range M).filter (fun h => h + 1 ≤ m) = range m := by
      ext h; simp only [mem_filter, mem_range]; omega
    rw [hf, ← Finset.sum_mul, mul_comm]
    congr 1
    rw [← Finset.sum_range_reflect]
    exact Finset.sum_congr rfl fun j hj => by
      rw [mem_range] at hj; congr 1; omega
  rw [Fin.sum_univ_eq_sum_range (fun m => ∑ h : Fin M,
      (if (h : ℕ) + 1 ≤ m then ρ ^ (m - ((h : ℕ) + 1)) * σ2 else 0)),
    Finset.sum_congr rfl fun m hm => hinner m (mem_range.1 hm).le, ← Finset.mul_sum,
    nickell_double_sum ρ hρ M, Fintype.card_fin]
  ring

/-- Hayashi, **Analytical Exercise 4(a)**, p. 356 (answer p. 364): the dynamic model in the form
(5.1.1″): `yᵢ = Fᵢρ + 1_M·αᵢ + ηᵢ` with `yᵢ = (yᵢ₁, …, yᵢM)'`, `Fᵢ = (yᵢ₀, …, yᵢ,M₋₁)'` and no
`bᵢ`. -/
theorem exercise_5_4_a (y0 α ρ : ℝ) (η : ℕ → ℝ) (M : ℕ) :
    (fun m : Fin M => nickY y0 α ρ η (m + 1)) =
      (Matrix.of fun (m : Fin M) (_ : Unit) => nickY y0 α ρ η m) *ᵥ (fun _ => ρ) +
        (fun _ : Fin M => α) + fun m : Fin M => η ((m : ℕ) + 1) := by
  funext m
  simp only [nickY, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.univ_unique, Finset.sum_singleton]
  ring

/-- The fixed-effects estimator converges to `β + E(F̃'F̃)⁻¹E(F̃'η̃)` (whatever the mean of
`F̃ᵢ'η̃ᵢ`): the probability limit behind Analytical Exercise 4(d). -/
theorem nickell_plim_bias {ι p O : Type*} [Fintype ι] [Fintype p] [DecidableEq p]
    [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → O}
    (hX : RandomSample P X) {FO : O → Matrix ι p ℝ} (hF : Measurable FO) {eO : O → ι → ℝ}
    (he : Measurable eO)
    (hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P)
    (hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P)
    (hA : (feA P FO X).det ≠ 0) (β : EuclideanSpace ℝ p) :
    TendstoInMeasure P (feEstT (fun i ω => FO (X i ω))
      (fun i ω => FO (X i ω) *ᵥ β.ofLp + eO (X i ω))) atTop
      (fun _ => β + mulVecE (feA P FO X)⁻¹ (∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) ∂P)) := by
  have hAn := feasy_plim_SFF hX hF hFF
  have hg := feasy_plim_gbar hX hF he hFe
  have h1 := setup_plim_mulVecE (cmt_plimMat_inv hAn hA) hg
  have h2 := setup_plim_inv_mul_sub hAn hA (fun _ => 1) β
  have h3 := cmt_plim_add (modes_tendstoInMeasure_of_tendsto_const (P := P)
    (tendsto_const_nhds (x := β))) (cmt_plim_add h1 h2)
  refine h3.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · rw [one_smul, ← feasy_decomp]
    abel
  · ext a
    simp [mulVecE]

/-- A sequence converging in probability to `β + c` with `c ≠ 0` does not converge to `β`. -/
theorem nickell_not_tendsto {E : Type*} [NormedAddCommGroup E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → E} {β c : E} (hc : c ≠ 0)
    (h : TendstoInMeasure P Z atTop (fun _ => β + c)) :
    ¬ TendstoInMeasure P Z atTop (fun _ => β) := by
  intro h'
  have hae := tendstoInMeasure_ae_unique h h'
  obtain ⟨ω, hω⟩ := hae.exists
  exact hc (by simpa using hω)

/-- The path is a measurable function of `(y₀, α, η)`. -/
theorem nickell_measurable {O : Type*} [MeasurableSpace O] {Y0O αO : O → ℝ} {ηO : O → ℕ → ℝ}
    (hY0 : Measurable Y0O) (hα : Measurable αO) (hη : ∀ j, Measurable fun o => ηO o j) (ρ : ℝ)
    (m : ℕ) : Measurable fun o => nickY (Y0O o) (αO o) ρ (ηO o) m := by
  induction m with
  | zero => simpa [nickY] using hY0
  | succ m ih => exact (hα.add (ih.const_mul ρ)).add (hη (m + 1))

/-- The regressor matrix `Fᵢ = (yᵢ₀, …, yᵢ,M₋₁)'` of the dynamic model. -/
def nickF {O : Type*} (M : ℕ) (Y0O αO : O → ℝ) (ηO : O → ℕ → ℝ) (ρ : ℝ) (o : O) :
    Matrix (Fin M) Unit ℝ :=
  Matrix.of fun m _ => nickY (Y0O o) (αO o) ρ (ηO o) m

/-- Hayashi, **Analytical Exercise 4(d)**, p. 356 (answer p. 364): in an i.i.d. sample of the
dynamic model with `|ρ| < 1`, `M ≥ 2`, `σ² ≠ 0` and `E(F̃ᵢ'F̃ᵢ)` nonsingular,
`E(Fᵢ'Qηᵢ) = −(σ²/M)[(M − 1) − Mρ + ρ^M]/(1 − ρ)² ≠ 0`, so the fixed-effects estimator of `ρ`
converges in probability to `ρ + E(F̃'F̃)⁻¹E(F'Qη) ≠ ρ`: it is inconsistent. The assumption of
Proposition 5.1 that fails is (5.2.6): `E(ηᵢₕyᵢₘ) ≠ 0` for `m ≥ h` (`exercise_5_4_c`). -/
theorem exercise_5_4_d {O : Type*} [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} (hX : RandomSample P X) {Y0O αO : O → ℝ} {ηO : O → ℕ → ℝ} {σ2 ρ : ℝ}
    {M : ℕ} (hY0m : Measurable Y0O) (hαm : Measurable αO) (hηm : ∀ j, Measurable fun o => ηO o j)
    (hY0 : MemLp (fun ω => Y0O (X 0 ω)) 2 P) (hα : MemLp (fun ω => αO (X 0 ω)) 2 P)
    (hη : ∀ j, MemLp (fun ω => ηO (X 0 ω) j) 2 P)
    (hαη : ∀ h, 1 ≤ h → ∫ ω, αO (X 0 ω) * ηO (X 0 ω) h ∂P = 0)
    (hy0η : ∀ h, 1 ≤ h → ∫ ω, Y0O (X 0 ω) * ηO (X 0 ω) h ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h →
      ∫ ω, ηO (X 0 ω) m * ηO (X 0 ω) h ∂P = if m = h then σ2 else 0)
    (hM : 2 ≤ M) (hρ : |ρ| < 1) (hσ : σ2 ≠ 0)
    (hA : (feA P (fun o => withinQ (Fin M) * nickF M Y0O αO ηO ρ o) X).det ≠ 0) :
    ∫ ω, feFv (withinQ (Fin M) * nickF M Y0O αO ηO ρ (X 0 ω))
        (withinQ (Fin M) *ᵥ fun h : Fin M => ηO (X 0 ω) ((h : ℕ) + 1)) () ∂P =
      -(σ2 / M) * ((((M : ℝ) - 1) - M * ρ + ρ ^ M) / (1 - ρ) ^ 2) ∧
    ¬ TendstoInMeasure P (feEstT (fun i ω => withinQ (Fin M) * nickF M Y0O αO ηO ρ (X i ω))
      (fun i ω => withinQ (Fin M) *ᵥ fun m : Fin M =>
        nickY (Y0O (X i ω)) (αO (X i ω)) ρ (ηO (X i ω)) ((m : ℕ) + 1))) atTop
      (fun _ => (WithLp.toLp 2 fun _ => ρ : EuclideanSpace ℝ Unit)) := by
  have hne : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hρ; norm_num at hρ
  set FO : O → Matrix (Fin M) Unit ℝ := fun o => withinQ (Fin M) * nickF M Y0O αO ηO ρ o
  set eO : O → Fin M → ℝ := fun o => withinQ (Fin M) *ᵥ fun h : Fin M => ηO o ((h : ℕ) + 1)
  have hym : ∀ m, Measurable fun o => nickY (Y0O o) (αO o) ρ (ηO o) m :=
    nickell_measurable hY0m hαm hηm ρ
  have hF : Measurable FO := by
    refine Measurable.of_eval_matrix _ fun m a => ?_
    simp only [FO, nickF, Matrix.mul_apply, Matrix.of_apply]
    exact Finset.measurable_sum _ fun h _ => measurable_const.mul (hym h)
  have he : Measurable eO := by
    refine measurable_pi_iff.2 fun m => ?_
    simp only [eO, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun h _ => measurable_const.mul (hηm _)
  have hyL : ∀ m, MemLp (fun ω => nickY (Y0O (X 0 ω)) (αO (X 0 ω)) ρ (ηO (X 0 ω)) m) 2 P :=
    nickell_memLp (η := fun j ω => ηO (X 0 ω) j) hY0 hα hη ρ
  have hFL : ∀ m a, MemLp (fun ω => FO (X 0 ω) m a) 2 P := fun m a => by
    simp only [FO, nickF, Matrix.mul_apply, Matrix.of_apply]
    exact memLp_finsetSum _ fun h _ => (hyL h).const_mul _
  have heL : ∀ m, MemLp (fun ω => eO (X 0 ω) m) 2 P := fun m => by
    simp only [eO, Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun h _ => (hη _).const_mul _
  have hFF : ∀ m a b, Integrable (fun ω => FO (X 0 ω) m a * FO (X 0 ω) m b) P :=
    fun m a b => (hFL m a).integrable_mul (hFL m b)
  have hFe : ∀ m a, Integrable (fun ω => FO (X 0 ω) m a * eO (X 0 ω) m) P :=
    fun m a => (hFL m a).integrable_mul (heL m)
  -- the mean of `F̃'η̃`
  have hmean : ∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) () ∂P =
      -(σ2 / M) * ((((M : ℝ) - 1) - M * ρ + ρ ^ M) / (1 - ρ) ^ 2) := by
    rw [← exercise_5_4_c_bias (η := fun j ω => ηO (X 0 ω) j) hY0 hα hη hαη hy0η hηη hρ1]
    have e : ∀ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) () = ∑ m : Fin M, ∑ h : Fin M,
        withinQ (Fin M) m h * (nickY (Y0O (X 0 ω)) (αO (X 0 ω)) ρ (ηO (X 0 ω)) m *
          ηO (X 0 ω) ((h : ℕ) + 1)) := fun ω => by
      simp only [FO, eO, feFv, (fe_Q_gram (nickF M Y0O αO ηO ρ (X 0 ω))
        (fun h : Fin M => ηO (X 0 ω) ((h : ℕ) + 1))).2]
      simp only [nickF, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => by ring
    simp_rw [e]
    have hi : ∀ m h : Fin M, Integrable (fun ω => withinQ (Fin M) m h *
        (nickY (Y0O (X 0 ω)) (αO (X 0 ω)) ρ (ηO (X 0 ω)) m * ηO (X 0 ω) ((h : ℕ) + 1))) P :=
      fun m h => ((hyL m).integrable_mul (hη _)).const_mul _
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun h _ => hi m h]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ fun h _ => hi m h]
    exact Finset.sum_congr rfl fun h _ => integral_const_mul _ _
  refine ⟨hmean, ?_⟩
  have hβ : (fun i ω => withinQ (Fin M) *ᵥ fun m : Fin M =>
      nickY (Y0O (X i ω)) (αO (X i ω)) ρ (ηO (X i ω)) ((m : ℕ) + 1)) =
      fun i ω => FO (X i ω) *ᵥ (WithLp.toLp 2 fun _ => ρ : EuclideanSpace ℝ Unit).ofLp +
        eO (X i ω) := by
    funext i ω
    rw [exercise_5_4_a]
    exact eq_5_2_1 _ _ _ _
  rw [hβ]
  have hval : (-(σ2 / M) * ((((M : ℝ) - 1) - M * ρ + ρ ^ M) / (1 - ρ) ^ 2)) ≠ 0 := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have h1 := nickell_pos hρ hM
    have h2 : (0 : ℝ) < (1 - ρ) ^ 2 := by
      have : ρ < 1 := (abs_lt.1 hρ).2
      positivity
    exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero hσ hMpos.ne')) (div_pos h1 h2).ne'
  have hm0 : (∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) ∂P) ≠ 0 := by
    intro h0
    apply hval
    rw [← hmean]
    have hint := Integrable.of_eval_piLp (μ := P) fun a => feasy_integrable_Fv hFe a
    rw [← clt_integral_euclidean_apply hint (), h0]
    rfl
  have hc : mulVecE (feA P FO X)⁻¹ (∫ ω, feFv (FO (X 0 ω)) (eO (X 0 ω)) ∂P) ≠ 0 := by
    intro h0
    apply hm0
    have hinj := (Matrix.mulVec_injective_iff_isUnit).2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (show (feA P FO X)⁻¹.det ≠ 0 by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hA)))
    ext a
    have := congrArg WithLp.ofLp h0
    simp only [mulVecE, WithLp.ofLp_toLp] at this
    have h2 := hinj (this.trans (Matrix.mulVec_zero _).symm)
    simpa using congrFun h2 a
  exact nickell_not_tendsto hc (nickell_plim_bias hX hF he hFF hFe hA _)

end Hayashi.PanelData
