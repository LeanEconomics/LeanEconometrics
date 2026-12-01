/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.StudentF
import EMFSamplingDistributions.Quantile

/-!
# Critical values of the chi-squared, t and F laws

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §5.2 (tables of
distribution and quantile functions, p. 140), Theorems 5.9–5.13 and 9.11, and Hayashi,
*Econometrics* (2000), §1.4, pp. 37–42 (`t_{α/2}(n − K)`, `F_α(#r, n − K)`).

Proved: the distribution functions of `χ²ₖ`, `t_m` and `F(m₁, m₂)` are continuous
(`cv_chiSq_continuous`, `cv_studentT_continuous`, `cv_fDist_continuous`) and strictly increasing
on the support, `[0, ∞)` or `ℝ` (`cv_chiSq_cdf_lt`, `cv_studentT_cdf_lt`, `cv_fDist_cdf_lt`, via
positivity on intervals `cv_chiSq_pos`, `cv_studentT_pos`, `cv_fDist_pos`); hence every quantile
`q_τ`, `0 < τ < 1`, exists and is the unique solution of `F(c) = τ` (`cv_chiSq_quantile`,
`cv_studentT_quantile`, `cv_fDist_quantile`); and critical values have the stated sizes:
`P(χ²ₖ > c) = α`, `P(F > c) = α` and the two-sided `P(|t_m| > c) = α`,
`P(−c < t_m < c) = 1 − α` (`cv_chiSq_critical`, `cv_fDist_critical`, `cv_studentT_critical`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory

/-- The distribution function increases strictly across an interval of positive probability:
`F y < F x` when `P(y < X ≤ x) > 0`. -/
theorem cv_cdf_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] {x y : ℝ} (hyx : y < x)
    (hpos : 0 < μ (Set.Ioc y x)) : cdf μ y < cdf μ x := by
  have hdiff : Set.Iic x \ Set.Iic y = Set.Ioc y x := by
    ext z; simp only [Set.mem_sdiff, Set.mem_Iic, not_le, Set.mem_Ioc]; tauto
  have h : cdf μ x - cdf μ y = μ.real (Set.Ioc y x) := by
    rw [cdf_eq_real, cdf_eq_real, ← hdiff, measureReal_sdiff (Set.Iic_subset_Iic.mpr hyx.le)
      measurableSet_Iic]
  have : 0 < μ.real (Set.Ioc y x) := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  linarith

/-- `χ²ₖ` charges every interval `(a, b]` with `0 ≤ a < b` (its density is positive on
`(0, ∞)`). -/
theorem cv_chiSq_pos {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < chiSq k (Set.Ioc a b) := by
  have hmeas : Measurable (gammaPDF ((k : ℝ) / 2) (1 / 2)) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [chiSq, gammaMeasure, withDensity_apply _ measurableSet_Ioc, setLIntegral_pos_iff hmeas]
  have hsub : Set.Ioc a b ⊆ Function.support (gammaPDF ((k : ℝ) / 2) (1 / 2)) ∩ Set.Ioc a b :=
    fun x hx ↦ ⟨by
      rw [Function.mem_support, gammaPDF, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact gammaPDFReal_pos (by positivity) (by norm_num) (ha.trans_lt hx.1), hx⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (by linarith)

/-- `χ²ₖ` gives full mass to `(0, ∞)`. -/
theorem cv_chiSq_Ioi {k : ℕ} (hk : 0 < k) : chiSq k (Set.Ioi 0) = 1 := by
  have := chisq_isProbabilityMeasure hk
  have h : Set.Ioi (0 : ℝ) =ᵐ[chiSq k] Set.univ := by
    rw [ae_eq_univ]
    have := chisq_ae_pos k
    rw [ae_iff] at this
    simpa [Set.compl_def] using this
  rw [measure_congr h, measure_univ]

/-- `t_m` charges every nonempty interval `(a, b]`. -/
theorem cv_studentT_pos {m : ℕ} (hm : 0 < m) {a b : ℝ} (hab : a < b) :
    0 < studentT m (Set.Ioc a b) := by
  have := chisq_sFinite m
  have hg : Measurable fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (p.2 / m) := by fun_prop
  have hs := hg (measurableSet_Ioc (a := a) (b := b))
  rw [studentT, Measure.map_apply hg measurableSet_Ioc, Measure.prod_apply_symm hs,
    lintegral_pos_iff_support (measurable_measure_prodMk_right hs)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioi 0) fun y (hy : 0 < y) ↦ ?_)
  · rw [cv_chiSq_Ioi hm]; exact one_pos
  · set r := Real.sqrt (y / m)
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hsub : Set.Ioc (a * r) (b * r) ⊆
        (fun z ↦ (z, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (p.2 / m)) ⁻¹' Set.Ioc a b) :=
      fun z hz ↦ ⟨(lt_div_iff₀ hr).mpr hz.1, (div_le_iff₀ hr).mpr hz.2⟩
    rw [Function.mem_support, ← pos_iff_ne_zero]
    refine lt_of_lt_of_le (pos_iff_ne_zero.mpr fun h ↦ ?_) (measure_mono hsub)
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    nlinarith

/-- `F(m₁, m₂)` charges every interval `(a, b]` with `0 ≤ a < b`. -/
theorem cv_fDist_pos {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) : 0 < fDist m₁ m₂ (Set.Ioc a b) := by
  have := chisq_sFinite m₁
  have := chisq_sFinite m₂
  have hg : Measurable fun p : ℝ × ℝ ↦ (p.1 / m₁) / (p.2 / m₂) := by fun_prop
  have hs := hg (measurableSet_Ioc (a := a) (b := b))
  rw [fDist, Measure.map_apply hg measurableSet_Ioc, Measure.prod_apply_symm hs,
    lintegral_pos_iff_support (measurable_measure_prodMk_right hs)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioi 0) fun y (hy : 0 < y) ↦ ?_)
  · rw [cv_chiSq_Ioi h₂]; exact one_pos
  · have hm₁ : (0 : ℝ) < m₁ := by exact_mod_cast h₁
    have hm₂ : (0 : ℝ) < m₂ := by exact_mod_cast h₂
    set r := y / m₂ * m₁
    have hr : 0 < r := by positivity
    have hsub : Set.Ioc (a * r) (b * r) ⊆
        (fun z ↦ (z, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1 / m₁) / (p.2 / m₂)) ⁻¹' Set.Ioc a b) := by
      intro z hz
      have e : z / m₁ / (y / m₂) = z / r := by
        simp only [r]; field_simp
      simp only [Set.mem_preimage, Set.mem_Ioc, e]
      exact ⟨(lt_div_iff₀ hr).mpr hz.1, (div_le_iff₀ hr).mpr hz.2⟩
    rw [Function.mem_support, ← pos_iff_ne_zero]
    exact lt_of_lt_of_le (cv_chiSq_pos h₁ (by positivity) (by nlinarith)) (measure_mono hsub)

/-- The distribution function of `χ²ₖ` is continuous (Hansen, §5.2 tables, p. 140). -/
theorem cv_chiSq_continuous {k : ℕ} (hk : 0 < k) : Continuous (cdf (chiSq k)) := by
  have := chisq_isProbabilityMeasure hk
  exact quantile_cdf_continuous _ (chisq_singleton k)

/-- The distribution function of `t_m` is continuous. -/
theorem cv_studentT_continuous {m : ℕ} (hm : 0 < m) : Continuous (cdf (studentT m)) := by
  have := tf_studentT_isProbabilityMeasure hm
  exact quantile_cdf_continuous _ (tf_studentT_singleton hm)

/-- The distribution function of `F(m₁, m₂)` is continuous. -/
theorem cv_fDist_continuous {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    Continuous (cdf (fDist m₁ m₂)) := by
  have := tf_fDist_isProbabilityMeasure h₁ h₂
  exact quantile_cdf_continuous _ (tf_fDist_singleton h₁ h₂)

/-- The distribution function of `χ²ₖ` is strictly increasing on `[0, ∞)`: `F y < F x` for
`y < x` with `x > 0`. -/
theorem cv_chiSq_cdf_lt {k : ℕ} (hk : 0 < k) {x y : ℝ} (hx : 0 < x) (hyx : y < x) :
    cdf (chiSq k) y < cdf (chiSq k) x := by
  have := chisq_isProbabilityMeasure hk
  refine cv_cdf_lt _ hyx (lt_of_lt_of_le (cv_chiSq_pos hk (le_max_right y 0)
    (max_lt hyx hx)) (measure_mono fun z hz ↦ ⟨(le_max_left y 0).trans_lt hz.1, hz.2⟩))

/-- The distribution function of `t_m` is strictly increasing on `ℝ`. -/
theorem cv_studentT_cdf_lt {m : ℕ} (hm : 0 < m) {x y : ℝ} (hyx : y < x) :
    cdf (studentT m) y < cdf (studentT m) x := by
  have := tf_studentT_isProbabilityMeasure hm
  exact cv_cdf_lt _ hyx (cv_studentT_pos hm hyx)

/-- The distribution function of `F(m₁, m₂)` is strictly increasing on `[0, ∞)`. -/
theorem cv_fDist_cdf_lt {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {x y : ℝ} (hx : 0 < x)
    (hyx : y < x) : cdf (fDist m₁ m₂) y < cdf (fDist m₁ m₂) x := by
  have := tf_fDist_isProbabilityMeasure h₁ h₂
  refine cv_cdf_lt _ hyx (lt_of_lt_of_le (cv_fDist_pos h₁ h₂ (le_max_right y 0)
    (max_lt hyx hx)) (measure_mono fun z hz ↦ ⟨(le_max_left y 0).trans_lt hz.1, hz.2⟩))

/-- A law carried by `(0, ∞)` has `F(x) = 0` for `x ≤ 0`. -/
theorem cv_cdf_nonpos (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 < x) {x : ℝ}
    (hx : x ≤ 0) : cdf μ x = 0 := by
  rw [cdf_eq_real, measureReal_def, ENNReal.toReal_eq_zero_iff]
  left
  rw [ae_iff] at hμ
  exact measure_mono_null (fun z (hz : z ≤ x) ↦ (not_lt.mpr (hz.trans hx) :)) hμ

/-- **Quantiles of `χ²ₖ` exist and are unique**: for `0 < τ < 1`, `c = q_τ` solves
`P(χ²ₖ ≤ c) = τ` and is its only solution. -/
theorem cv_chiSq_quantile {k : ℕ} (hk : 0 < k) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    cdf (chiSq k) (quantile (cdf (chiSq k)) τ) = τ ∧
      ∀ c, cdf (chiSq k) c = τ → c = quantile (cdf (chiSq k)) τ := by
  have := chisq_isProbabilityMeasure hk
  have h0 := tendsto_cdf_atBot (chiSq k)
  have h1 := tendsto_cdf_atTop (chiSq k)
  refine ⟨cdf_quantile_eq h0 h1 (cv_chiSq_continuous hk) hτ0 hτ1, fun c hc ↦ ?_⟩
  have hcpos : 0 < c := by
    by_contra h
    rw [cv_cdf_nonpos _ (chisq_ae_pos k) (not_lt.mp h)] at hc
    linarith
  exact (quantile_eq_of_cdf_eq h0 h1 hτ0 hτ1 hc fun y hy ↦ cv_chiSq_cdf_lt hk hcpos hy).symm

/-- **Quantiles of `t_m` exist and are unique**: for `0 < τ < 1`, `c = q_τ` solves
`P(t_m ≤ c) = τ` and is its only solution. -/
theorem cv_studentT_quantile {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    cdf (studentT m) (quantile (cdf (studentT m)) τ) = τ ∧
      ∀ c, cdf (studentT m) c = τ → c = quantile (cdf (studentT m)) τ := by
  have := tf_studentT_isProbabilityMeasure hm
  have h0 := tendsto_cdf_atBot (studentT m)
  have h1 := tendsto_cdf_atTop (studentT m)
  exact ⟨cdf_quantile_eq h0 h1 (cv_studentT_continuous hm) hτ0 hτ1, fun c hc ↦
    (quantile_eq_of_cdf_eq h0 h1 hτ0 hτ1 hc fun y hy ↦ cv_studentT_cdf_lt hm hy).symm⟩

/-- The law `F(m₁, m₂)` is carried by `(0, ∞)`. -/
theorem cv_fDist_ae_pos {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    ∀ᵐ x ∂(fDist m₁ m₂), 0 < x := by
  have := chisq_sFinite m₁
  have := chisq_sFinite m₂
  have hm₁ : (0 : ℝ) < m₁ := by exact_mod_cast h₁
  have hm₂ : (0 : ℝ) < m₂ := by exact_mod_cast h₂
  rw [fDist, ae_map_iff (by fun_prop) measurableSet_Ioi]
  have h1 : ∀ᵐ p ∂((chiSq m₁).prod (chiSq m₂)), 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (chisq_ae_pos m₁)
  have h2 : ∀ᵐ p ∂((chiSq m₁).prod (chiSq m₂)), 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (chisq_ae_pos m₂)
  filter_upwards [h1, h2] with p hp1 hp2
  positivity

/-- **Quantiles of `F(m₁, m₂)` exist and are unique**: for `0 < τ < 1`, `c = q_τ` solves
`P(F ≤ c) = τ` and is its only solution. -/
theorem cv_fDist_quantile {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) :
    cdf (fDist m₁ m₂) (quantile (cdf (fDist m₁ m₂)) τ) = τ ∧
      ∀ c, cdf (fDist m₁ m₂) c = τ → c = quantile (cdf (fDist m₁ m₂)) τ := by
  have := tf_fDist_isProbabilityMeasure h₁ h₂
  have h0 := tendsto_cdf_atBot (fDist m₁ m₂)
  have h1 := tendsto_cdf_atTop (fDist m₁ m₂)
  refine ⟨cdf_quantile_eq h0 h1 (cv_fDist_continuous h₁ h₂) hτ0 hτ1, fun c hc ↦ ?_⟩
  have hcpos : 0 < c := by
    by_contra h
    rw [cv_cdf_nonpos _ (cv_fDist_ae_pos h₁ h₂) (not_lt.mp h)] at hc
    linarith
  exact (quantile_eq_of_cdf_eq h0 h1 hτ0 hτ1 hc fun y hy ↦
    cv_fDist_cdf_lt h₁ h₂ hcpos hy).symm

/-- **Chi-squared critical values** (Hansen, Theorem 9.11, p. 250, `P(χ²_q > c) = α`): if
`X ~ χ²ₖ` and `0 < α < 1`, then `c = q_{1−α}(χ²ₖ)` gives `P(X > c) = α`. -/
theorem cv_chiSq_critical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ} (hk : 0 < k)
    {X : Ω → ℝ} (hX : HasLaw X (chiSq k) P) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | quantile (cdf (chiSq k)) (1 - α) < X ω} = α := by
  have := chisq_isProbabilityMeasure hk
  rw [hX.measureReal_eq (p := fun x ↦ quantile (cdf (chiSq k)) (1 - α) < x) measurableSet_Ioi]
  exact quantile_upper_tail _ (chisq_singleton k) hα0 hα1

/-- **F critical values** (Hayashi, p. 42 Step 2, `F_α(#r, n − K)`): if `X ~ F(m₁, m₂)` and
`0 < α < 1`, then `c = q_{1−α}(F(m₁, m₂))` gives `P(X > c) = α`. -/
theorem cv_fDist_critical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m₁ m₂ : ℕ}
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) {X : Ω → ℝ} (hX : HasLaw X (fDist m₁ m₂) P) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | quantile (cdf (fDist m₁ m₂)) (1 - α) < X ω} = α := by
  have := tf_fDist_isProbabilityMeasure h₁ h₂
  rw [hX.measureReal_eq (p := fun x ↦ quantile (cdf (fDist m₁ m₂)) (1 - α) < x)
    measurableSet_Ioi]
  exact quantile_upper_tail _ (tf_fDist_singleton h₁ h₂) hα0 hα1

/-- **Two-sided t critical values** (Hayashi, p. 37 Step 2–3, the size of the t-test is `α`;
Hansen, Theorem 5.9, p. 148): if `T ~ t_m` and `0 < α < 1`, then `c = t_{α/2}(m) = q_{1−α/2}`
is positive, `P(|T| > c) = α` and `P(−c < T < c) = 1 − α`. -/
theorem cv_studentT_critical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (hm : 0 < m) {T : Ω → ℝ} (hT : HasLaw T (studentT m) P) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    0 < quantile (cdf (studentT m)) (1 - α / 2) ∧
      P.real {ω | quantile (cdf (studentT m)) (1 - α / 2) < |T ω|} = α ∧
      P.real {ω | -quantile (cdf (studentT m)) (1 - α / 2) < T ω ∧
        T ω < quantile (cdf (studentT m)) (1 - α / 2)} = 1 - α := by
  have := tf_studentT_isProbabilityMeasure hm
  obtain ⟨hc, h2, h3⟩ := quantile_two_sided _ (tf_studentT_singleton hm)
    (tf_studentT_map_neg m) hα0 hα1
  set c := quantile (cdf (studentT m)) (1 - α / 2)
  refine ⟨hc, ?_, ?_⟩
  · rw [hT.measureReal_eq (p := fun x ↦ c < |x|) (measurableSet_lt measurable_const
      (by fun_prop))]
    exact h2
  · rw [hT.measureReal_eq (p := fun x ↦ -c < x ∧ x < c) measurableSet_Ioo]
    exact h3

end Econometrics.SamplingDistributions
