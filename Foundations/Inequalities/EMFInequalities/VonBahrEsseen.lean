/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFInequalities.Rosenthal

/-!
# The von Bahr–Esseen inequality

Hansen (2022), (B.42), p. 983, with the proof of §B.5, pp. 990–991.

For independent, mean-zero `Xᵢ` and `0 < r ≤ 2`, `E|∑ Xᵢ|^r ≤ 2 ∑ E|Xᵢ|^r` (`eq_B_42`).

* `0 < r ≤ 1`: the `c_r` inequality (B.5), as in the book.
* `1 ≤ r ≤ 2` (the book's case `1 < r < 2` and the case `r = 2`): the book follows von Bahr and
  Esseen (1965) through the characteristic-function representation (B.59)–(B.60) of `E|X|^r`.
  Here a direct argument is used instead: the elementary inequality
  `|a + b|^r ≤ |a|^r + r ψ(a) b + 2|b|^r` with `ψ(a) = sign(a)|a|^{r-1}` (`vbe_pointwise`,
  reduced by homogeneity to `|1 + β|^r ≤ 1 + rβ + 2|β|^r`, `vbe_core`) gives
  `E|U + Y|^r ≤ E|U|^r + 2E|Y|^r` for `Y` independent of `U` with `E Y = 0` (`vbe_step`), and
  induction on the number of summands gives (B.42) (`vbe_sum`).
* The book's elementary steps (B.61) `1 - R² ≤ 2(1 - R)` for `|R| ≤ 1` and (B.64)
  `1 - ∏ aᵢ ≤ ∑ (1 - aᵢ)` for `|aᵢ| ≤ 1` are proved (`eq_B_61`, `eq_B_64`); the Fourier
  representation (B.59)–(B.60), (B.62)–(B.63) and (B.65) are not needed (docs/source-map.md).
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Hansen, (B.61), p. 990, the real-variable step: if `R² ≤ |C|²` then
`1 - |C|² ≤ 1 - R² = (1 - R)(1 + R) ≤ 2(1 - R)` (the last step holds for every real `R`). -/
theorem eq_B_61 {R C2 : ℝ} (hC : R ^ 2 ≤ C2) :
    1 - C2 ≤ 1 - R ^ 2 ∧ 1 - R ^ 2 = (1 - R) * (1 + R) ∧ (1 - R) * (1 + R) ≤ 2 * (1 - R) :=
  ⟨by linarith, by ring, by nlinarith [sq_nonneg (1 - R)]⟩

/-- Hansen, (B.64), p. 991: if `|aᵢ| ≤ 1` then `1 - ∏ aᵢ ≤ ∑ (1 - aᵢ)` (the book's two-term case
and induction). -/
theorem eq_B_64 {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, |a i| ≤ 1) :
    1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) ∧ |∏ i ∈ s, a i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => ha i (mem_insert_of_mem hi)
    have hj1 := ha j (mem_insert_self j s)
    rw [prod_insert hj, sum_insert hj, abs_mul]
    refine ⟨?_, (mul_le_mul hj1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
    have hP := (abs_le.mp h2).2
    have hA := (abs_le.mp hj1).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hP)]

/-- `ψ(a) = sign(a)|a|^{r-1}` (with `ψ(0) = |0|^{r-1}`). -/
noncomputable def vbePsi (r a : ℝ) : ℝ := if 0 ≤ a then |a| ^ (r - 1) else -|a| ^ (r - 1)

/-- The core inequality: for `1 ≤ r ≤ 2` and real `β`, `|1 + β|^r ≤ 1 + rβ + 2|β|^r`. -/
theorem vbe_core {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (β : ℝ) :
    |1 + β| ^ r ≤ 1 + r * β + 2 * |β| ^ r := by
  -- the case `|β| ≤ 1`, with constant `1`
  have hsmall : ∀ γ : ℝ, |γ| ≤ 1 → |1 + γ| ^ r ≤ 1 + r * γ + |γ| ^ r := by
    intro γ hγ
    have hs : -1 ≤ 2 * γ + γ ^ 2 := by nlinarith [sq_nonneg (1 + γ)]
    have hB := rpow_one_add_le_one_add_mul_self hs (p := r / 2) (by linarith) (by linarith)
    rw [rad_abs_rpow_eq, show (1 + γ) ^ 2 = 1 + (2 * γ + γ ^ 2) by ring]
    refine hB.trans ?_
    have h2 : γ ^ 2 ≤ |γ| ^ r := by
      rw [← sq_abs, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hγ (by linarith)
        (by norm_num; linarith)
    nlinarith [sq_nonneg γ]
  rcases le_or_gt |β| 1 with hβ | hβ
  · have := hsmall β hβ
    linarith [Real.rpow_nonneg (abs_nonneg β) r]
  rcases lt_or_gt_of_ne (show β ≠ 0 by intro h; rw [h, abs_zero] at hβ; linarith) with hneg | hpos
  · -- `β < -1`
    have hb : β < -1 := by
      rw [abs_of_neg hneg] at hβ; linarith
    have habs : |1 + β| ≤ |β| := by
      rw [abs_of_neg (by linarith : 1 + β < 0), abs_of_neg hneg]; linarith
    have h1 : |1 + β| ^ r ≤ |β| ^ r := Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)
    have hBern := one_add_mul_self_le_rpow_one_add (s := |β| - 1) (by linarith [abs_nonneg β]) hr1
    rw [show 1 + (|β| - 1) = |β| by ring] at hBern
    rw [abs_of_neg hneg] at hBern h1 ⊢
    nlinarith
  · -- `β > 1`: apply the small case to `1/β`
    have hb1 : 1 < β := by rw [abs_of_pos hpos] at hβ; exact hβ
    set γ := 1 / β
    have hγ0 : 0 < γ := by positivity
    have hγ1 : |γ| ≤ 1 := by
      rw [abs_of_pos hγ0, div_le_one hpos]; linarith
    have hs := hsmall γ hγ1
    have hβr : 0 < β ^ r := by positivity
    have e1 : |1 + β| ^ r = β ^ r * |1 + γ| ^ r := by
      rw [abs_of_pos (by linarith), abs_of_pos (by positivity), ← Real.mul_rpow hpos.le
        (by positivity)]
      congr 1; simp only [γ]; field_simp; ring
    have e2 : β ^ r * (1 + r * γ + |γ| ^ r) = β ^ r + r * β ^ (r - 1) + 1 := by
      rw [abs_of_pos hγ0]
      simp only [γ]
      rw [Real.div_rpow zero_le_one hpos.le, Real.one_rpow, Real.rpow_sub_one hpos.ne']
      field_simp
    have h3 : β ^ (r - 1) ≤ β := by
      conv_rhs => rw [← Real.rpow_one β]
      exact Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)
    rw [e1, abs_of_pos hpos]
    calc β ^ r * |1 + γ| ^ r ≤ β ^ r * (1 + r * γ + |γ| ^ r) :=
          mul_le_mul_of_nonneg_left hs hβr.le
      _ = β ^ r + r * β ^ (r - 1) + 1 := e2
      _ ≤ 1 + r * β + 2 * β ^ r := by nlinarith

/-- The pointwise inequality `|a + b|^r ≤ |a|^r + r ψ(a) b + 2|b|^r` for `1 ≤ r ≤ 2`. -/
theorem vbe_pointwise {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (a b : ℝ) :
    |a + b| ^ r ≤ |a| ^ r + r * vbePsi r a * b + 2 * |b| ^ r := by
  rcases eq_or_ne a 0 with ha | ha
  · subst ha
    simp only [zero_add, abs_zero, Real.zero_rpow (by linarith : r ≠ 0), vbePsi, le_refl,
      ite_true]
    rcases eq_or_lt_of_le hr1 with h | h
    · subst h
      simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul, mul_one]
      linarith [neg_abs_le b]
    · rw [Real.zero_rpow (by linarith)]
      nlinarith [Real.rpow_nonneg (abs_nonneg b) r]
  · have hpos : 0 < |a| := abs_pos.mpr ha
    have hcore := vbe_core hr1 hr2 (b / a)
    have har : 0 < |a| ^ r := by positivity
    have e1 : |a + b| ^ r = |a| ^ r * |1 + b / a| ^ r := by
      rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul]
      congr 2; field_simp
    have e2 : |b| ^ r = |a| ^ r * |b / a| ^ r := by
      rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul]
      congr 2; field_simp
    have e3 : r * vbePsi r a * b = |a| ^ r * (r * (b / a)) := by
      have hpsi : vbePsi r a = |a| ^ r / a := by
        unfold vbePsi
        rw [Real.rpow_sub_one hpos.ne']
        split_ifs with h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg (not_le.mp h0)]; field_simp
      rw [hpsi]; field_simp
    rw [e1, e2, e3]
    nlinarith

/-- Hansen, the induction step behind (B.42): for `1 ≤ r ≤ 2`, `Y` independent of `U` with
`E Y = 0`, `E|U + Y|^r ≤ E|U|^r + 2E|Y|^r`. -/
theorem vbe_step [IsProbabilityMeasure μ] {U Y : Ω → ℝ} (hUm : Measurable U) (hYm : Measurable Y)
    (hUY : IndepFun U Y μ) (hY0 : ∫ ω, Y ω ∂μ = 0) {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hUr : Integrable (fun ω => |U ω| ^ r) μ) (hYr : Integrable (fun ω => |Y ω| ^ r) μ) :
    ∫ ω, |U ω + Y ω| ^ r ∂μ ≤ ∫ ω, |U ω| ^ r ∂μ + 2 * ∫ ω, |Y ω| ^ r ∂μ := by
  have hψm : Measurable (vbePsi r) := by
    unfold vbePsi
    exact Measurable.ite measurableSet_Ici ((continuous_abs.measurable).pow_const _)
      ((continuous_abs.measurable).pow_const _).neg
  have hle : ∀ x : ℝ, |vbePsi r x| ≤ 1 + |x| ^ r := fun x => by
    have hr0 : 0 ≤ r - 1 := by linarith
    have hrr : r - 1 ≤ r := by linarith
    have hn := Real.rpow_nonneg (abs_nonneg x) r
    have h' : |x| ^ (r - 1) ≤ 1 + |x| ^ r := by
      rcases le_total |x| 1 with hx | hx
      · have := Real.rpow_le_one (abs_nonneg x) hx hr0
        linarith
      · have := Real.rpow_le_rpow_of_exponent_le hx hrr
        linarith
    unfold vbePsi
    split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), h']
  have hψU : Integrable (fun ω => vbePsi r (U ω)) μ :=
    Integrable.mono' ((integrable_const 1).add hUr) (hψm.comp hUm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hle _)
  have hYi : Integrable Y μ :=
    Integrable.mono' ((integrable_const 1).add hYr) hYm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        simp only [Pi.add_apply]
        rcases le_total |Y ω| 1 with h | h
        · linarith [Real.rpow_nonneg (abs_nonneg (Y ω)) r]
        · linarith [Real.self_le_rpow_of_one_le h hr1])
  have hind : IndepFun (fun ω => vbePsi r (U ω)) Y μ := hUY.comp hψm measurable_id
  have hprod : Integrable (fun ω => vbePsi r (U ω) * Y ω) μ := hind.integrable_mul hψU hYi
  have hcross : ∫ ω, vbePsi r (U ω) * Y ω ∂μ = 0 := by
    have := hind.integral_mul_eq_mul_integral (hψm.comp hUm).aestronglyMeasurable
      hYm.aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, hY0, mul_zero]
  have hrhs : Integrable (fun ω => |U ω| ^ r + r * vbePsi r (U ω) * Y ω + 2 * |Y ω| ^ r) μ :=
    (hUr.add (by simpa [mul_assoc] using hprod.const_mul r)).add (hYr.const_mul 2)
  have hlhs : Integrable (fun ω => |U ω + Y ω| ^ r) μ := by
    refine Integrable.mono' ((hUr.add hYr).const_mul (2 ^ (r - 1)))
      ((continuous_abs.measurable.comp (hUm.add hYm)).pow_const r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h := eq_B_7 (U ω) (Y ω) (by linarith : 0 < r)
    rwa [max_eq_right (Real.one_le_rpow (by norm_num) (by linarith))] at h
  calc ∫ ω, |U ω + Y ω| ^ r ∂μ
      ≤ ∫ ω, (|U ω| ^ r + r * vbePsi r (U ω) * Y ω + 2 * |Y ω| ^ r) ∂μ :=
        integral_mono hlhs hrhs fun ω => vbe_pointwise hr1 hr2 _ _
    _ = ∫ ω, |U ω| ^ r ∂μ + r * ∫ ω, vbePsi r (U ω) * Y ω ∂μ + 2 * ∫ ω, |Y ω| ^ r ∂μ := by
        have hm : Integrable (fun ω => r * vbePsi r (U ω) * Y ω) μ := by
          simpa [mul_assoc] using hprod.const_mul r
        have e : ∫ ω, r * vbePsi r (U ω) * Y ω ∂μ = r * ∫ ω, vbePsi r (U ω) * Y ω ∂μ := by
          rw [← integral_const_mul]; simp only [mul_assoc]
        rw [integral_add (f := fun ω => |U ω| ^ r + r * vbePsi r (U ω) * Y ω)
          (g := fun ω => 2 * |Y ω| ^ r) (hUr.add hm) (hYr.const_mul 2),
          integral_add (f := fun ω => |U ω| ^ r) (g := fun ω => r * vbePsi r (U ω) * Y ω)
            hUr hm, e, integral_const_mul]
    _ = ∫ ω, |U ω| ^ r ∂μ + 2 * ∫ ω, |Y ω| ^ r ∂μ := by rw [hcross]; ring

variable {ι : Type*}

/-- (B.42) for `1 ≤ r ≤ 2` over any finite set of indices, by induction with `vbe_step`. -/
theorem vbe_sum [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {r : ℝ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2) (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) (s : Finset ι) :
    ∫ ω, |∑ i ∈ s, X i ω| ^ r ∂μ ≤ 2 * ∑ i ∈ s, ∫ ω, |X i ω| ^ r ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : r ≠ 0)]
  | insert a s ha ih =>
    have hUm : Measurable fun ω => ∑ i ∈ s, X i ω := Finset.measurable_sum _ fun i _ => hXm i
    have hUY : IndepFun (fun ω => ∑ i ∈ s, X i ω) (X a) μ := by
      have h := hX.indepFun_finsetSum_of_notMem hXm ha
      convert h using 1
      funext ω; simp [Finset.sum_apply]
    have hUr : Integrable (fun ω => |∑ i ∈ s, X i ω| ^ r) μ := by
      refine Integrable.mono' ((integrable_finsetSum s fun i _ => hXr i).const_mul
        ((s.card : ℝ) ^ (r - 1))) ((continuous_abs.measurable.comp hUm).pow_const
          r).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact eq_B_6 s (fun i => X i ω) hr1
    have h := vbe_step hUm (hXm a) hUY (hX0 a) hr1 hr2 hUr (hXr a)
    calc ∫ ω, |∑ i ∈ insert a s, X i ω| ^ r ∂μ = ∫ ω, |∑ i ∈ s, X i ω + X a ω| ^ r ∂μ := by
          simp_rw [sum_insert ha, add_comm (X a _)]
      _ ≤ ∫ ω, |∑ i ∈ s, X i ω| ^ r ∂μ + 2 * ∫ ω, |X a ω| ^ r ∂μ := h
      _ ≤ 2 * ∑ i ∈ s, ∫ ω, |X i ω| ^ r ∂μ + 2 * ∫ ω, |X a ω| ^ r ∂μ := by linarith
      _ = 2 * ∑ i ∈ insert a s, ∫ ω, |X i ω| ^ r ∂μ := by rw [sum_insert ha]; ring

/-- Hansen, (B.42), p. 983, **von Bahr–Esseen inequality**: for independent `Xᵢ` with
`E Xᵢ = 0` and `0 < r ≤ 2` (with `E|Xᵢ|^r < ∞`), `E|∑ Xᵢ|^r ≤ 2 ∑ E|Xᵢ|^r`. -/
theorem eq_B_42 [Fintype ι] {X : ι → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2)
    (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) :
    ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤ 2 * ∑ i, ∫ ω, |X i ω| ^ r ∂μ := by
  have := hX.isProbabilityMeasure
  rcases le_total r 1 with h1 | h1
  · -- the `c_r` inequality (B.5)
    have hsum : 0 ≤ ∑ i, ∫ ω, |X i ω| ^ r ∂μ :=
      sum_nonneg fun i _ => integral_nonneg fun ω => by positivity
    calc ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤ ∫ ω, ∑ i, |X i ω| ^ r ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
            (integrable_finsetSum _ fun i _ => hXr i)
            (Filter.Eventually.of_forall fun ω => eq_B_5 univ (fun i => X i ω) hr h1)
      _ = ∑ i, ∫ ω, |X i ω| ^ r ∂μ := integral_finsetSum _ fun i _ => hXr i
      _ ≤ 2 * ∑ i, ∫ ω, |X i ω| ^ r ∂μ := by linarith
  · exact vbe_sum hX hXm hX0 h1 hr2 hXr univ

end Econometrics.Inequalities
