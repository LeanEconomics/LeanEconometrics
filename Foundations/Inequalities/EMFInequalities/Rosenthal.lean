/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFInequalities.Symmetrization
import EMFInequalities.MatrixCauchySchwarz

/-!
# Rosenthal's inequality

Hansen (2022), (B.50), p. 984, with the proof of §B.5, pp. 996–998.

For independent, mean-zero `Xᵢ` with `E Xᵢ² < ∞` and `E|Xᵢ|^r < ∞`, `r > 0`,
`E|∑ Xᵢ|^r ≤ R_r ((∑ E Xᵢ²)^{r/2} + ∑ E|Xᵢ|^r)` with `R_r = 2^{r(r-2)/8} M_r` (`eq_B_50`), as the
book's proof establishes; `M_r = 2^r K_r` is the Marcinkiewicz–Zygmund constant with the
explicit Khintchine constant of this library (`mzConst`).

Write `μ_s = ∑ E|Xᵢ|^s` and `T = ∑ Xᵢ²`. The proof follows the book.

* `0 < r ≤ 2`: Lyapunov (`ros_le_two`).
* `r > 2`: Marcinkiewicz–Zygmund (B.79) reduces to `E T^{r/2}`, and
  `E T^p ≤ c_{p-1}(μ_{2p} + μ₂ E T^{p-1})` (B.80) (`ros_step`), from `T^p = ∑ Xᵢ² T^{p-1}`,
  `c_r` for `T = Xᵢ² + ∑_{j≠i} Xⱼ²` and the independence of `Xᵢ²` and `∑_{j≠i} Xⱼ²`; the base case
  `2 ≤ s ≤ 4` (B.81) by Jensen (`ros_base`); the interpolation `μ₂ μ_{s-2} ≤ μ₂^{s/2} + μ_s`
  (`ros_interp`) by Hölder and the geometric mean inequality; and the recursion (B.82)
  `E T^{s/2} ≤ 2^{s(s-2)/8}(μ_s + μ₂^{s/2})` (`ros_recursion`).

The printed proof writes the `c_r` step as `|Sₙ|^{r/2-1} ≤ c(|Xᵢ|^{r/2} + |∑_{j≠i} Xⱼ|^{r/2-1})`
and `E[Sₙ|Sₙ|^{r/2-1}] = ∑ E[Xᵢ²|Sₙ|^{r-2}]`; with `Sₙ = ∑ Xᵢ²` the terms are `Xᵢ²`, `Xⱼ²`,
`|Xᵢ|^{r-2}` and the exponent is `r/2 - 1` (docs/corrections.md).
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ι : Type*} [Fintype ι]

/-- `|x|^s ≤ 1 + x² + |x|^r` for `0 ≤ s ≤ r`. -/
theorem ros_rpow_le (x : ℝ) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    |x| ^ s ≤ 1 + x ^ 2 + |x| ^ r := by
  rcases le_total |x| 1 with h | h
  · have := Real.rpow_le_one (abs_nonneg x) h hs
    nlinarith [sq_nonneg x, Real.rpow_nonneg (abs_nonneg x) r]
  · have := Real.rpow_le_rpow_of_exponent_le h hsr
    nlinarith [sq_nonneg x]

omit [Fintype ι] in
/-- Every `|Xᵢ|^s` with `0 ≤ s ≤ r` is integrable when `Xᵢ²` and `|Xᵢ|^r` are. -/
theorem ros_integrable_rpow [IsFiniteMeasure μ] {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX2 : ∀ i, MemLp (X i) 2 μ) {r : ℝ} (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ)
    {s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (i : ι) : Integrable (fun ω => |X i ω| ^ s) μ := by
  have hsq : Integrable (fun ω => X i ω ^ 2) μ := by
    simpa [sq] using mcs_integrable_mul (hX2 i) (hX2 i)
  refine Integrable.mono' (((integrable_const 1).add hsq).add (hXr i))
    ((continuous_abs.measurable.comp (hXm i)).pow_const s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact ros_rpow_le _ hs hsr

/-- `μ_s = ∑ E|Xᵢ|^s`. -/
noncomputable def rosMoment (X : ι → Ω → ℝ) (μ : Measure Ω) (s : ℝ) : ℝ :=
  ∑ i, ∫ ω, |X i ω| ^ s ∂μ

/-- `μ₂ = ∑ E Xᵢ²`. -/
theorem ros_moment_two (X : ι → Ω → ℝ) : rosMoment X μ 2 = ∑ i, ∫ ω, X i ω ^ 2 ∂μ := by
  refine sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp [sq_abs]

/-- `μ_s ≥ 0`. -/
theorem ros_moment_nonneg (X : ι → Ω → ℝ) (s : ℝ) : 0 ≤ rosMoment X μ s :=
  sum_nonneg fun i _ => integral_nonneg fun ω => by positivity

/-- `E(∑ Xᵢ)² = ∑ E Xᵢ²` for independent, mean-zero, square-integrable `Xᵢ`. -/
theorem ros_sq_sum {X : ι → Ω → ℝ} (hX : iIndepFun X μ) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX2 : ∀ i, MemLp (X i) 2 μ) : ∫ ω, (∑ i, X i ω) ^ 2 ∂μ = ∑ i, ∫ ω, X i ω ^ 2 ∂μ := by
  have := hX.isProbabilityMeasure
  have hv := IndepFun.variance_sum (μ := μ) (X := X) (s := univ) (fun i _ => hX2 i)
    (fun i _ j _ hij => hX.indepFun hij)
  have hS0 : ∫ ω, (∑ i, X i) ω ∂μ = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hX2 i).integrable one_le_two]
    exact sum_eq_zero fun i _ => hX0 i
  rw [variance_of_integral_eq_zero (memLp_finsetSum' _ fun i _ => hX2 i).aemeasurable hS0] at hv
  simp only [Finset.sum_apply] at hv
  rw [hv]
  refine sum_congr rfl fun i _ => ?_
  rw [variance_of_integral_eq_zero (hX2 i).aemeasurable (hX0 i)]

/-- `T^q = (∑ Xᵢ²)^q` is integrable for `0 ≤ q ≤ r/2`. -/
theorem ros_integrable_T [IsFiniteMeasure μ] {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX2 : ∀ i, MemLp (X i) 2 μ) {r : ℝ} (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ)
    {q : ℝ} (hq : 0 ≤ q) (hqr : 2 * q ≤ r) : Integrable (fun ω => (∑ i, X i ω ^ 2) ^ q) μ := by
  rcases hq.eq_or_lt with h0 | hpos
  · simp [← h0]
  · have := symm_integrable_sumsq_rpow hXm (r := 2 * q) (by positivity)
      (ros_integrable_rpow hXm hX2 hXr (by positivity) hqr)
    simpa [mul_div_cancel_left₀ q two_ne_zero] using this

/-- Hansen, (B.80), p. 997, corrected: for `p > 1` with `2p ≤ r`,
`E T^p ≤ c_{p-1}(μ_{2p} + μ₂ E T^{p-1})` with `c_{p-1} = max(1, 2^{p-2})`. -/
theorem ros_step {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) {r : ℝ}
    (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) {p : ℝ} (hp : 1 < p) (hpr : 2 * p ≤ r) :
    ∫ ω, (∑ i, X i ω ^ 2) ^ p ∂μ ≤ max 1 ((2 : ℝ) ^ (p - 1 - 1)) *
      (rosMoment X μ (2 * p) + rosMoment X μ 2 * ∫ ω, (∑ i, X i ω ^ 2) ^ (p - 1) ∂μ) := by
  classical
  have := hX.isProbabilityMeasure
  set T : Ω → ℝ := fun ω => ∑ i, X i ω ^ 2 with hT
  set c := max 1 ((2 : ℝ) ^ (p - 1 - 1))
  have hc0 : 0 ≤ c := le_trans zero_le_one (le_max_left _ _)
  have hT0 : ∀ ω, 0 ≤ T ω := fun ω => sum_nonneg fun i _ => sq_nonneg _
  set Tm : ι → Ω → ℝ := fun i ω => ∑ j ∈ univ.erase i, X j ω ^ 2
  have hTm0 : ∀ i ω, 0 ≤ Tm i ω := fun i ω => sum_nonneg fun j _ => sq_nonneg _
  have hTsplit : ∀ i ω, T ω = X i ω ^ 2 + Tm i ω := fun i ω => by
    exact (add_sum_erase univ (fun j => X j ω ^ 2) (mem_univ i)).symm
  have hsq : ∀ i, Integrable (fun ω => X i ω ^ 2) μ := fun i => by
    simpa [sq] using mcs_integrable_mul (hX2 i) (hX2 i)
  have hTp : Integrable (fun ω => T ω ^ p) μ :=
    ros_integrable_T hXm hX2 hXr (by linarith) hpr
  have hTp1 : Integrable (fun ω => T ω ^ (p - 1)) μ :=
    ros_integrable_T hXm hX2 hXr (by linarith) (by linarith)
  have h2p : ∀ i, Integrable (fun ω => |X i ω| ^ (2 * p)) μ := fun i =>
    ros_integrable_rpow hXm hX2 hXr (by linarith) hpr i
  -- `T^p = ∑ᵢ Xᵢ² T^{p-1}`
  have hTp_eq : ∀ ω, T ω ^ p = ∑ i, X i ω ^ 2 * T ω ^ (p - 1) := fun ω => by
    rw [← sum_mul]
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add' (hT0 ω) (by linarith), Real.rpow_one]
  -- the pointwise `c_r` bound
  have hpt : ∀ i ω, X i ω ^ 2 * T ω ^ (p - 1) ≤
      c * (|X i ω| ^ (2 * p) + X i ω ^ 2 * Tm i ω ^ (p - 1)) := fun i ω => by
    have h := eq_B_7 (X i ω ^ 2) (Tm i ω) (by linarith : 0 < p - 1)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (hTm0 i ω), ← hTsplit] at h
    have hx : X i ω ^ 2 * (X i ω ^ 2) ^ (p - 1) = |X i ω| ^ (2 * p) := by
      rw [rad_abs_rpow_eq, mul_div_cancel_left₀ p two_ne_zero]
      conv_rhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add' (sq_nonneg _) (by linarith), Real.rpow_one]
    calc X i ω ^ 2 * T ω ^ (p - 1)
        ≤ X i ω ^ 2 * (c * ((X i ω ^ 2) ^ (p - 1) + Tm i ω ^ (p - 1))) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = c * (|X i ω| ^ (2 * p) + X i ω ^ 2 * Tm i ω ^ (p - 1)) := by rw [← hx]; ring
  -- independence of `Xᵢ²` and `T₋ᵢ^{p-1}`
  have hY : iIndepFun (fun i ω => X i ω ^ 2) μ :=
    hX.comp (fun _ x => x ^ 2) (fun _ => measurable_id.pow_const 2)
  have hind : ∀ i, IndepFun (fun ω => X i ω ^ 2) (fun ω => Tm i ω ^ (p - 1)) μ := fun i => by
    have h := hY.indepFun_finsetSum_of_notMem (fun j => (hXm j).pow_const 2)
      (notMem_erase i univ)
    have h' := h.symm.comp measurable_id (measurable_id.pow_const (p - 1))
    convert h' using 1
    · rfl
    · funext ω; simp [Tm, Finset.sum_apply]
  have hTm : ∀ i, Integrable (fun ω => Tm i ω ^ (p - 1)) μ := fun i => by
    refine Integrable.mono' hTp1 ((Finset.measurable_sum _ fun j _ =>
      (hXm j).pow_const 2).pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hTm0 i ω])]
    refine Real.rpow_le_rpow (hTm0 i ω) ?_ (by linarith)
    rw [hTsplit i ω]; linarith [sq_nonneg (X i ω)]
  have hcross : ∀ i, ∫ ω, X i ω ^ 2 * Tm i ω ^ (p - 1) ∂μ ≤
      (∫ ω, X i ω ^ 2 ∂μ) * ∫ ω, T ω ^ (p - 1) ∂μ := fun i => by
    have := (hind i).integral_mul_eq_mul_integral (hsq i).aestronglyMeasurable
      (hTm i).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this]
    refine mul_le_mul_of_nonneg_left (integral_mono (hTm i) hTp1 fun ω => ?_)
      (integral_nonneg fun ω => sq_nonneg _)
    refine Real.rpow_le_rpow (hTm0 i ω) ?_ (by linarith)
    rw [hTsplit i ω]; linarith [sq_nonneg (X i ω)]
  have hprod : ∀ i, Integrable (fun ω => X i ω ^ 2 * Tm i ω ^ (p - 1)) μ := fun i =>
    (hind i).integrable_mul (hsq i) (hTm i)
  have hterm : ∀ i, Integrable (fun ω => X i ω ^ 2 * T ω ^ (p - 1)) μ := fun i => by
    refine Integrable.mono' hTp (((hXm i).pow_const 2).mul ((Finset.measurable_sum _
      fun j _ => (hXm j).pow_const 2).pow_const _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hT0 ω]), hTp_eq ω]
    exact single_le_sum (f := fun i => X i ω ^ 2 * T ω ^ (p - 1))
      (fun j _ => by positivity [hT0 ω]) (mem_univ i)
  calc ∫ ω, T ω ^ p ∂μ = ∑ i, ∫ ω, X i ω ^ 2 * T ω ^ (p - 1) ∂μ := by
        simp_rw [hTp_eq]; rw [integral_finsetSum _ fun i _ => hterm i]
    _ ≤ ∑ i, c * (∫ ω, |X i ω| ^ (2 * p) ∂μ + ∫ ω, X i ω ^ 2 * Tm i ω ^ (p - 1) ∂μ) := by
        refine sum_le_sum fun i _ => ?_
        rw [← integral_add (h2p i) (hprod i), ← integral_const_mul]
        exact integral_mono (hterm i) (((h2p i).add (hprod i)).const_mul _) (hpt i)
    _ ≤ ∑ i, c * (∫ ω, |X i ω| ^ (2 * p) ∂μ +
          (∫ ω, X i ω ^ 2 ∂μ) * ∫ ω, T ω ^ (p - 1) ∂μ) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (add_le_add le_rfl (hcross i)) hc0
    _ = c * (rosMoment X μ (2 * p) + rosMoment X μ 2 * ∫ ω, T ω ^ (p - 1) ∂μ) := by
        rw [← mul_sum, sum_add_distrib, ← sum_mul, ros_moment_two, rosMoment]

/-- `E T = μ₂`. -/
theorem ros_integral_T [IsFiniteMeasure μ] {X : ι → Ω → ℝ} (hX2 : ∀ i, MemLp (X i) 2 μ) :
    ∫ ω, ∑ i, X i ω ^ 2 ∂μ = rosMoment X μ 2 := by
  rw [integral_finsetSum _ fun i _ => by simpa [sq] using mcs_integrable_mul (hX2 i) (hX2 i),
    ros_moment_two]

/-- Hansen, (B.81), p. 997: for `1 ≤ p ≤ 2` with `2p ≤ r`, `E T^p ≤ μ_{2p} + μ₂^p`
(`c_{p-1} = 1` and Jensen `E T^{p-1} ≤ (E T)^{p-1}`). -/
theorem ros_base {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) {r : ℝ}
    (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hpr : 2 * p ≤ r) :
    ∫ ω, (∑ i, X i ω ^ 2) ^ p ∂μ ≤ rosMoment X μ (2 * p) + rosMoment X μ 2 ^ p := by
  classical
  have := hX.isProbabilityMeasure
  have hμ2 := ros_moment_nonneg (μ := μ) X 2
  rcases hp1.eq_or_lt with h1 | h1
  · subst h1
    simp only [Real.rpow_one, mul_one]
    rw [ros_integral_T hX2]
    linarith [ros_moment_nonneg (μ := μ) X 2]
  · have hstep := ros_step hX hXm hX2 hXr h1 hpr
    have hc : max 1 ((2 : ℝ) ^ (p - 1 - 1)) = 1 :=
      max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
    rw [hc, one_mul] at hstep
    have hT0 : ∀ ω, 0 ≤ ∑ i, X i ω ^ 2 := fun ω => sum_nonneg fun i _ => sq_nonneg _
    have hTi : Integrable (fun ω => ∑ i, X i ω ^ 2) μ :=
      integrable_finsetSum univ fun i _ => by simpa [sq] using mcs_integrable_mul (hX2 i) (hX2 i)
    have hJ : ∫ ω, (∑ i, X i ω ^ 2) ^ (p - 1) ∂μ ≤ rosMoment X μ 2 ^ (p - 1) := by
      have hconc := Real.concaveOn_rpow (p := p - 1) (by linarith) (by linarith)
      have := ConcaveOn.le_map_integral hconc
        (Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall fun ω => Set.mem_Ici.mpr (hT0 ω)) hTi
        (ros_integrable_T hXm hX2 hXr (by linarith) (by linarith))
      rwa [ros_integral_T hX2] at this
    calc ∫ ω, (∑ i, X i ω ^ 2) ^ p ∂μ
        ≤ rosMoment X μ (2 * p) + rosMoment X μ 2 * ∫ ω, (∑ i, X i ω ^ 2) ^ (p - 1) ∂μ := hstep
      _ ≤ rosMoment X μ (2 * p) + rosMoment X μ 2 * rosMoment X μ 2 ^ (p - 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ hμ2)
      _ = rosMoment X μ (2 * p) + rosMoment X μ 2 ^ p := by
          congr 1
          conv_rhs => rw [show p = 1 + (p - 1) by ring]
          rw [Real.rpow_add' hμ2 (by linarith), Real.rpow_one]

/-- Hansen, p. 997, the interpolation step: for `4 < s ≤ r`, `μ₂ μ_{s-2} ≤ μ₂^{s/2} + μ_s`, by
Hölder's inequality (B.31) for each `i`, Hölder's inequality (B.11) over `i`, and the geometric
mean inequality (B.4). -/
theorem ros_interp [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX2 : ∀ i, MemLp (X i) 2 μ) {r : ℝ} (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ)
    {s : ℝ} (hs : 4 < s) (hsr : s ≤ r) :
    rosMoment X μ 2 * rosMoment X μ (s - 2) ≤ rosMoment X μ 2 ^ (s / 2) + rosMoment X μ s := by
  set θ := 2 / (s - 2) with hθ
  have hs2 : 0 < s - 2 := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one hs2]; linarith
  set a : ι → ℝ := fun i => ∫ ω, |X i ω| ^ (2 : ℝ) ∂μ
  set b : ι → ℝ := fun i => ∫ ω, |X i ω| ^ s ∂μ
  have ha0 : ∀ i, 0 ≤ a i := fun i => integral_nonneg fun ω => by positivity
  have hb0 : ∀ i, 0 ≤ b i := fun i => integral_nonneg fun ω => by positivity
  -- Hölder for each `i`: `E|Xᵢ|^{s-2} ≤ aᵢ^θ bᵢ^{1-θ}`
  have hpq : (1 / θ).HolderConjugate (1 / (1 - θ)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_div]; exact (one_lt_inv₀ hθ0).mpr hθ1, ?_⟩
    field_simp; ring
  have hmem : ∀ i (u e : ℝ), 0 < e → 0 ≤ u * e → u * e ≤ r →
      MemLp (fun ω => |X i ω| ^ u) (ENNReal.ofReal e) μ := by
    intro i u e he ht htr
    have hm : AEStronglyMeasurable (fun ω => |X i ω| ^ u) μ :=
      ((continuous_abs.measurable.comp (hXm i)).pow_const _).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hm (by simpa using he) ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal he.le]
    refine (ros_integrable_rpow hXm hX2 hXr ht htr i).congr
      (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _)]
  have h1θ : 1 - θ ≠ 0 := by linarith
  have hθe : 2 * θ + s * (1 - θ) = s - 2 := by rw [hθ]; field_simp; ring
  have hi : ∀ i, ∫ ω, |X i ω| ^ (s - 2) ∂μ ≤ a i ^ θ * b i ^ (1 - θ) := by
    intro i
    have h := probability_holder (μ := μ) hpq
      (f := fun ω => |X i ω| ^ (2 * θ)) (g := fun ω => |X i ω| ^ (s * (1 - θ)))
      (h := fun ω => |X i ω| ^ (s - 2))
      (Filter.Eventually.of_forall fun ω => by positivity)
      (Filter.Eventually.of_forall fun ω => by positivity)
      (hmem i (2 * θ) (1 / θ) (by positivity)
        (by rw [mul_assoc, mul_one_div_cancel hθ0.ne', mul_one]; norm_num)
        (by rw [mul_assoc, mul_one_div_cancel hθ0.ne', mul_one]; linarith))
      (hmem i (s * (1 - θ)) (1 / (1 - θ)) (by rw [one_div_pos]; linarith)
        (by rw [mul_assoc, mul_one_div_cancel h1θ, mul_one]; linarith)
        (by rw [mul_assoc, mul_one_div_cancel h1θ, mul_one]; linarith))
      (Filter.Eventually.of_forall fun ω => by positivity)
      (Filter.Eventually.of_forall fun ω => by
        rw [← Real.rpow_add' (abs_nonneg _) (by rw [hθe]; linarith), hθe])
    refine h.trans (le_of_eq ?_)
    have e1 : ∀ ω, (|X i ω| ^ (2 * θ)) ^ (1 / θ) = |X i ω| ^ (2 : ℝ) := fun ω => by
      rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; field_simp
    have e2 : ∀ ω, (|X i ω| ^ (s * (1 - θ))) ^ (1 / (1 - θ)) = |X i ω| ^ s := fun ω => by
      rw [← Real.rpow_mul (abs_nonneg _)]; congr 1
      have : (1 - θ) ≠ 0 := by linarith
      field_simp
    simp_rw [e1, e2]
    simp only [one_div_one_div]
    rfl
  -- Hölder over `i`
  have hsum : rosMoment X μ (s - 2) ≤ rosMoment X μ 2 ^ θ * rosMoment X μ s ^ (1 - θ) := by
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq (f := fun i => a i ^ θ)
      (g := fun i => b i ^ (1 - θ)) (fun i _ => by positivity [ha0 i])
      (fun i _ => by positivity [hb0 i])
    simp only [← Real.rpow_mul (ha0 _), ← Real.rpow_mul (hb0 _),
      mul_one_div_cancel hθ0.ne', mul_one_div_cancel (by linarith : (1 - θ) ≠ 0),
      Real.rpow_one, one_div_one_div] at h
    exact (sum_le_sum fun i _ => hi i).trans h
  have hμ2 := ros_moment_nonneg (μ := μ) X 2
  have hμs := ros_moment_nonneg (μ := μ) X s
  -- the geometric mean inequality
  have hgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le (by linarith : 0 ≤ 1 - θ)
    (Real.rpow_nonneg hμ2 (s / 2)) hμs (by ring)
  have hpow : rosMoment X μ 2 * rosMoment X μ 2 ^ θ = (rosMoment X μ 2 ^ (s / 2)) ^ θ := by
    have hexp : s / 2 * θ = 1 + θ := by rw [hθ]; field_simp; ring
    rw [← Real.rpow_mul hμ2, hexp, Real.rpow_one_add' hμ2 (by linarith)]
  calc rosMoment X μ 2 * rosMoment X μ (s - 2)
      ≤ rosMoment X μ 2 * (rosMoment X μ 2 ^ θ * rosMoment X μ s ^ (1 - θ)) :=
        mul_le_mul_of_nonneg_left hsum hμ2
    _ = (rosMoment X μ 2 ^ (s / 2)) ^ θ * rosMoment X μ s ^ (1 - θ) := by rw [← hpow]; ring
    _ ≤ θ * rosMoment X μ 2 ^ (s / 2) + (1 - θ) * rosMoment X μ s := hgm
    _ ≤ rosMoment X μ 2 ^ (s / 2) + rosMoment X μ s := by
        nlinarith [Real.rpow_nonneg hμ2 (s / 2)]

/-- Hansen, (B.82), p. 997: for `2 ≤ s ≤ r`, `E T^{s/2} ≤ 2^{s(s-2)/8}(μ_s + μ₂^{s/2})`, by
induction in steps of `2` from the base case `2 ≤ s ≤ 4`. -/
theorem ros_recursion {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) {r : ℝ}
    (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) (k : ℕ) :
    ∀ s : ℝ, 2 ≤ s → s ≤ 4 + 2 * k → s ≤ r →
      ∫ ω, (∑ i, X i ω ^ 2) ^ (s / 2) ∂μ ≤
        2 ^ (s * (s - 2) / 8) * (rosMoment X μ s + rosMoment X μ 2 ^ (s / 2)) := by
  classical
  have := hX.isProbabilityMeasure
  have hμ2 := ros_moment_nonneg (μ := μ) X 2
  induction k with
  | zero =>
    intro s hs2 hs4 hsr
    have h := ros_base hX hXm hX2 hXr (p := s / 2) (by linarith) (by push_cast at hs4; linarith)
      (by linarith)
    rw [mul_div_cancel₀ s two_ne_zero] at h
    refine h.trans (le_mul_of_one_le_left (add_nonneg (ros_moment_nonneg X s)
      (Real.rpow_nonneg hμ2 _)) (Real.one_le_rpow (by norm_num) (by nlinarith)))
  | succ k ih =>
    intro s hs2 hs4 hsr
    by_cases hsk : s ≤ 4 + 2 * k
    · exact ih s hs2 hsk hsr
    push Not at hsk
    have hs4' : 4 < s := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have hIH := ih (s - 2) (by linarith) (by push_cast at hs4; linarith) (by linarith)
    have hstep := ros_step hX hXm hX2 hXr (p := s / 2) (by linarith) (by linarith)
    have hc : max 1 ((2 : ℝ) ^ (s / 2 - 1 - 1)) = 2 ^ (s / 2 - 2) := by
      rw [max_eq_right (Real.one_le_rpow (by norm_num) (by linarith))]; ring_nf
    rw [hc, mul_div_cancel₀ s two_ne_zero,
      show s / 2 - 1 = (s - 2) / 2 by ring] at hstep
    have hint := ros_interp hXm hX2 hXr hs4' hsr
    set A := (2 : ℝ) ^ (s / 2 - 2) with hA
    set B := (2 : ℝ) ^ ((s - 2) * (s - 2 - 2) / 8) with hB
    have hA0 : 0 < A := by positivity
    have hB1 : 1 ≤ B := Real.one_le_rpow (by norm_num) (by nlinarith)
    have hμs := ros_moment_nonneg (μ := μ) X s
    have hμs2 := ros_moment_nonneg (μ := μ) X (s - 2)
    have hpow : rosMoment X μ 2 * rosMoment X μ 2 ^ ((s - 2) / 2) = rosMoment X μ 2 ^ (s / 2) := by
      rw [← Real.rpow_one_add' hμ2 (by linarith)]; congr 1; ring
    have hexp : (2 : ℝ) ^ (s * (s - 2) / 8) = A * B * 2 := by
      rw [hA, hB, ← Real.rpow_add (by norm_num), ← Real.rpow_add_one (by norm_num)]
      congr 1; ring
    calc ∫ ω, (∑ i, X i ω ^ 2) ^ (s / 2) ∂μ
        ≤ A * (rosMoment X μ s + rosMoment X μ 2 * ∫ ω, (∑ i, X i ω ^ 2) ^ ((s - 2) / 2) ∂μ) :=
          hstep
      _ ≤ A * (rosMoment X μ s + rosMoment X μ 2 *
            (B * (rosMoment X μ (s - 2) + rosMoment X μ 2 ^ ((s - 2) / 2)))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hIH hμ2))
            hA0.le
      _ ≤ A * (B * (rosMoment X μ s + rosMoment X μ 2 * rosMoment X μ (s - 2) +
            rosMoment X μ 2 ^ (s / 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ hA0.le
          rw [← hpow]
          nlinarith [mul_nonneg hμ2 hμs2, Real.rpow_nonneg hμ2 ((s - 2) / 2)]
      _ ≤ A * (B * (2 * (rosMoment X μ s + rosMoment X μ 2 ^ (s / 2)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) hA0.le
          linarith
      _ = 2 ^ (s * (s - 2) / 8) * (rosMoment X μ s + rosMoment X μ 2 ^ (s / 2)) := by
          rw [hexp]; ring

/-- Hansen, (B.50), p. 984: the Rosenthal constant `R_r = 2^{r(r-2)/8} M_r` that the book's
proof establishes. -/
noncomputable def rosConst (r : ℝ) : ℝ := 2 ^ (r * (r - 2) / 8) * mzConst r

/-- `R_r ≥ 1` for `0 < r ≤ 2`. -/
theorem rosConst_ge_one {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) : 1 ≤ rosConst r := by
  simp only [rosConst, mzConst, khintchineConst, hr2, ite_true, mul_one]
  rw [← Real.rpow_add (by norm_num)]
  exact Real.one_le_rpow (by norm_num) (by nlinarith)

/-- Hansen, (B.50), p. 984, **Rosenthal's inequality**: for `r > 0` and independent `Xᵢ` with
`E Xᵢ = 0`, `E Xᵢ² < ∞` and `E|Xᵢ|^r < ∞`,
`E|∑ Xᵢ|^r ≤ R_r {(∑ E Xᵢ²)^{r/2} + ∑ E|Xᵢ|^r}` with `R_r = 2^{r(r-2)/8} M_r`. -/
theorem eq_B_50 {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (hX2 : ∀ i, MemLp (X i) 2 μ)
    {r : ℝ} (hr : 0 < r) (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) :
    ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤
      rosConst r * ((∑ i, ∫ ω, X i ω ^ 2 ∂μ) ^ (r / 2) + ∑ i, ∫ ω, |X i ω| ^ r ∂μ) := by
  classical
  have := hX.isProbabilityMeasure
  have hμ2 := ros_moment_nonneg (μ := μ) X 2
  have hμr := ros_moment_nonneg (μ := μ) X r
  rw [← ros_moment_two]
  change _ ≤ rosConst r * (rosMoment X μ 2 ^ (r / 2) + rosMoment X μ r)
  have hS2 : MemLp (fun ω => ∑ i, X i ω) 2 μ := memLp_finsetSum _ fun i _ => hX2 i
  by_cases hr2 : r ≤ 2
  · -- Lyapunov
    have hsq : Integrable (fun ω => |∑ i, X i ω| ^ (2 : ℝ)) μ := by
      refine (mcs_integrable_mul hS2 hS2).congr (Filter.Eventually.of_forall fun ω => ?_)
      simp [sq]
    have hL := probability_lyapunov hr hr2 (fun ω => abs_nonneg (∑ i, X i ω))
      (continuous_abs.comp_aestronglyMeasurable hS2.aestronglyMeasurable) hsq
    have hE2 : ∫ ω, |∑ i, X i ω| ^ (2 : ℝ) ∂μ = rosMoment X μ 2 := by
      rw [ros_moment_two, ← ros_sq_sum hX hX0 hX2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp [sq_abs])
    rw [hE2] at hL
    have hI0 : 0 ≤ ∫ ω, |∑ i, X i ω| ^ r ∂μ := integral_nonneg fun ω => by positivity
    have h1 : ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤ rosMoment X μ 2 ^ (r / 2) := by
      have := Real.rpow_le_rpow (by positivity) hL hr.le
      rwa [← Real.rpow_mul hI0, one_div_mul_cancel hr.ne', Real.rpow_one,
        ← Real.rpow_mul hμ2, one_div_mul_eq_div] at this
    calc ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤ rosMoment X μ 2 ^ (r / 2) := h1
      _ ≤ 1 * (rosMoment X μ 2 ^ (r / 2) + rosMoment X μ r) := by
          rw [one_mul]; linarith
      _ ≤ rosConst r * (rosMoment X μ 2 ^ (r / 2) + rosMoment X μ r) :=
          mul_le_mul_of_nonneg_right (rosConst_ge_one hr hr2) (by positivity)
  · push Not at hr2
    have hMZ := eq_B_47 hX hXm (fun i => (hX2 i).integrable one_le_two) hX0 (by linarith) hXr
    have hrec := ros_recursion hX hXm hX2 hXr (⌈r⌉₊) r (by linarith)
      (by have := Nat.le_ceil r; linarith) le_rfl
    calc ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤ mzConst r * ∫ ω, (∑ i, X i ω ^ 2) ^ (r / 2) ∂μ := hMZ
      _ ≤ mzConst r * (2 ^ (r * (r - 2) / 8) * (rosMoment X μ r + rosMoment X μ 2 ^ (r / 2))) :=
          mul_le_mul_of_nonneg_left hrec (mzConst_pos r).le
      _ = rosConst r * (rosMoment X μ 2 ^ (r / 2) + rosMoment X μ r) := by
          rw [rosConst]; ring

/-- Hansen, proof of (B.50), pp. 996–997, as printed: with `Sₙ = ∑ Xᵢ²` the `c_r` step writes
`|Sₙ|^{r/2-1} = |Xᵢ + ∑_{j≠i} Xⱼ|^{r/2-1}` and the expansion writes
`E[Sₙ|Sₙ|^{r/2-1}] = ∑ E[Xᵢ²|Sₙ|^{r-2}]`. Both are false: with one summand `X₁ = 2` and `r = 6`,
`|4|² = 16 ≠ |2|² = 4` and `4 · |4|² = 64 ≠ 4 · |4|⁴ = 1024`. -/
theorem ros_printed_false :
    ¬ (∀ (x r : ℝ), 2 < r → |x ^ 2| ^ (r / 2 - 1) = |x| ^ (r / 2 - 1)) ∧
      ¬ (∀ (x r : ℝ), 2 < r → x ^ 2 * |x ^ 2| ^ (r / 2 - 1) = x ^ 2 * |x ^ 2| ^ (r - 2)) := by
  have e2 : (6 : ℝ) / 2 - 1 = ((2 : ℕ) : ℝ) := by norm_num
  have e4 : (6 : ℝ) - 2 = ((4 : ℕ) : ℝ) := by norm_num
  constructor
  · intro h
    have := h 2 6 (by norm_num)
    rw [e2, Real.rpow_natCast, Real.rpow_natCast] at this
    norm_num at this
  · intro h
    have := h 2 6 (by norm_num)
    rw [e2, e4, Real.rpow_natCast, Real.rpow_natCast] at this
    norm_num at this

end Econometrics.Inequalities
