/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFInequalities.RademacherVariables

/-!
# Symmetrisation, Marcinkiewicz–Zygmund and Whittle's linear-form inequality

Hansen (2022), Appendix B.4, p. 984 ((B.44), (B.47), (B.48)), with the proofs of §B.5,
pp. 992–995.

The book's proofs use an independent copy `Yᵢ` of each `Xᵢ` and the conditional expectation
`E_X`. Here the same arguments run on the original probability space with two tools.

* **Independence as iterated integration** (`symm_integral_indep`): if `U ⟂ V` then
  `E h(U, V) = E_ω E_{ω'} h(U(ω), V(ω'))`, with the sections and the inner integral integrable.
  This is the book's "`E_X` treats `Xᵢ` as fixed".
* **A mean-zero independent perturbation increases convex moments** (`symm_convex_perturb`):
  `E φ(U) ≤ E φ(U + V)` for convex `φ`, `U ⟂ V`, `E V = 0`; this is the book's step (B.63)/(B.69)
  (Jensen for `E_Y` applied to `∑(Xᵢ - Yᵢ)`).

With these:

* For every sign vector `s`, `E|∑ Xᵢ|^r ≤ 2^r E|∑ sᵢXᵢ|^r` (`symm_sign_bound`): split the sum
  into `U = ∑_{sᵢ = 1} Xᵢ` and `V = ∑_{sᵢ = -1} Xᵢ`, perturb each by the other, and use `c_r`.
* Hansen (B.44), **symmetrisation** `E|∑ Xᵢ|^r ≤ 2^r E|∑ Xᵢεᵢ|^r` (`eq_B_44`), for Rademacher
  `εᵢ` independent of `(X₁, …, Xₙ)`.
* Hansen (B.47), **Marcinkiewicz–Zygmund** `E|∑ Xᵢ|^r ≤ M_r E|∑ Xᵢ²|^{r/2}` with
  `M_r = 2^r K_r` (`eq_B_47`), averaging the sign bound over all `s` and applying Khintchine for
  fixed coefficients, as in the book's (B.76).
* Hansen (B.48), **Whittle's inequality for linear forms** with `C₁ᵣ = M_r B₁ᵣ` (`eq_B_48`), as in
  the book but with finite Jensen in place of Minkowski (the bound is the same).

`K_r` is the explicit Khintchine constant of `EMFInequalities.Rademacher` (`khintchineConst`).
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Independence as iterated integration -/

/-- If `U ⟂ V` and `h(U, V)` is integrable then `E h(U, V) = E_ω E_{ω'} h(U(ω), V(ω'))`; the
sections `ω' ↦ h(U(ω), V(ω'))` are integrable for almost every `ω`, and so is the inner
integral. -/
theorem symm_integral_indep [IsProbabilityMeasure μ] {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] {U : Ω → β} {V : Ω → γ} (hU : Measurable U) (hV : Measurable V)
    (hUV : IndepFun U V μ) {h : β → γ → ℝ} (hh : Measurable (Function.uncurry h))
    (hint : Integrable (fun ω => h (U ω) (V ω)) μ) :
    ∫ ω, h (U ω) (V ω) ∂μ = ∫ ω, (∫ ω', h (U ω) (V ω') ∂μ) ∂μ ∧
      (∀ᵐ ω ∂μ, Integrable (fun ω' => h (U ω) (V ω')) μ) ∧
      Integrable (fun ω => ∫ ω', h (U ω) (V ω') ∂μ) μ := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 hUV
  have hUVm : Measurable fun ω => (U ω, V ω) := hU.prodMk hV
  have hsm : StronglyMeasurable (Function.uncurry h) := hh.stronglyMeasurable
  have hprod : Integrable (Function.uncurry h) ((μ.map U).prod (μ.map V)) := by
    rw [← hmap, integrable_map_measure hsm.aestronglyMeasurable hUVm.aemeasurable]
    exact hint
  have hsec : ∀ u, Measurable (fun v => h u v) := fun u =>
    hh.comp (measurable_const.prodMk measurable_id)
  have hinner : ∀ u, ∫ v, h u v ∂(μ.map V) = ∫ ω', h u (V ω') ∂μ := fun u =>
    integral_map hV.aemeasurable (hsec u).aestronglyMeasurable
  have hGm : StronglyMeasurable (fun u => ∫ ω', h u (V ω') ∂μ) := by
    have : StronglyMeasurable (Function.uncurry fun u ω' => h u (V ω')) :=
      (hh.comp (measurable_fst.prodMk (hV.comp measurable_snd))).stronglyMeasurable
    exact this.integral_prod_right
  refine ⟨?_, ?_, ?_⟩
  · calc ∫ ω, h (U ω) (V ω) ∂μ = ∫ p, Function.uncurry h p ∂(μ.map fun ω => (U ω, V ω)) :=
          (integral_map hUVm.aemeasurable hsm.aestronglyMeasurable).symm
      _ = ∫ u, ∫ v, h u v ∂(μ.map V) ∂(μ.map U) := by
          rw [hmap, integral_prod _ hprod]; rfl
      _ = ∫ u, ∫ ω', h u (V ω') ∂μ ∂(μ.map U) := by simp_rw [hinner]
      _ = ∫ ω, ∫ ω', h (U ω) (V ω') ∂μ ∂μ :=
          integral_map hU.aemeasurable hGm.aestronglyMeasurable
  · have h1 := hprod.prod_right_ae
    have h2 : ∀ᵐ u ∂(μ.map U), Integrable (fun ω' => h u (V ω')) μ := by
      filter_upwards [h1] with u hu
      exact (integrable_map_measure (hsec u).aestronglyMeasurable hV.aemeasurable).1 hu
    exact ae_of_ae_map hU.aemeasurable h2
  · have h1 := hprod.integral_prod_left
    have h2 : Integrable (fun u => ∫ ω', h u (V ω') ∂μ) (μ.map U) := by
      refine h1.congr (Filter.Eventually.of_forall fun u => ?_)
      exact hinner u
    exact (integrable_map_measure hGm.aestronglyMeasurable hU.aemeasurable).1 h2

/-- **A mean-zero independent perturbation increases convex moments** (the book's (B.63) and
(B.69)): for convex `φ`, `U ⟂ V`, `E V = 0`, `E φ(U) ≤ E φ(U + V)`. Proof: conditionally on `U`,
Jensen's inequality (B.27) for the perturbation `V`. -/
theorem symm_convex_perturb [IsProbabilityMeasure μ] {U V : Ω → ℝ} (hU : Measurable U)
    (hV : Measurable V) (hUV : IndepFun U V μ) (hVi : Integrable V μ) (hV0 : ∫ ω, V ω ∂μ = 0)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hφU : Integrable (fun ω => φ (U ω)) μ)
    (hφUV : Integrable (fun ω => φ (U ω + V ω)) μ) :
    ∫ ω, φ (U ω) ∂μ ≤ ∫ ω, φ (U ω + V ω) ∂μ := by
  have hφc : Continuous φ := probability_convex_continuous hφ
  obtain ⟨heq, hsec, hin⟩ := symm_integral_indep hU hV hUV (h := fun u v => φ (u + v))
    (hφc.measurable.comp measurable_add) hφUV
  rw [heq]
  refine integral_mono_ae hφU hin ?_
  filter_upwards [hsec] with ω hω
  have hJ := eq_B_27 hφ ((integrable_const (U ω)).add hVi) hω
  simpa [integral_add (integrable_const _) hVi, hV0] using hJ

/-! ### Sums of independent variables -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `|∑ cᵢXᵢ|^r` is integrable when every `|Xᵢ|^r` is (`r ≥ 1`), by the `c_r` inequality. -/
theorem symm_integrable_sum_rpow {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) {r : ℝ}
    (hr : 1 ≤ r) (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) (c : ι → ℝ) :
    Integrable (fun ω => |∑ i, c i * X i ω| ^ r) μ := by
  refine Integrable.mono' ((integrable_finsetSum univ fun i _ => (hXr i).const_mul
    ((Fintype.card ι : ℝ) ^ (r - 1) * |c i| ^ r))) ?_ ?_
  · exact ((continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (hXm i))).pow_const r).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h := eq_B_6 univ (fun i => c i * X i ω) hr
    rw [card_univ] at h
    refine h.trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    ring

omit [DecidableEq ι] in
/-- `(∑ Xᵢ²)^{r/2}` is integrable when every `|Xᵢ|^r` is (`r > 0`). -/
theorem symm_integrable_sumsq_rpow {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) {r : ℝ}
    (hr : 0 < r) (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) :
    Integrable (fun ω => (∑ i, X i ω ^ 2) ^ (r / 2)) μ := by
  refine Integrable.mono' ((integrable_finsetSum univ fun i _ => (hXr i).const_mul
    (max 1 ((Fintype.card ι : ℝ) ^ (r / 2 - 1))))) ?_ ?_
  · exact ((Finset.measurable_sum _ fun i _ => (hXm i).pow_const 2).pow_const _)
      |>.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω => ?_
    have hS : 0 ≤ ∑ i, X i ω ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow : ∀ i, |X i ω ^ 2| ^ (r / 2) = |X i ω| ^ r := fun i => by
      rw [abs_of_nonneg (sq_nonneg _), rad_abs_rpow_eq]
    have hsum : 0 ≤ ∑ i, |X i ω| ^ r := sum_nonneg fun i _ => by positivity
    rw [← mul_sum]
    rcases le_total (r / 2) 1 with h1 | h1
    · have h := eq_B_5 univ (fun i => X i ω ^ 2) (by positivity) h1
      rw [abs_of_nonneg hS] at h
      simp only [hpow] at h
      exact h.trans (le_mul_of_one_le_left hsum (le_max_left _ _))
    · have h := eq_B_6 univ (fun i => X i ω ^ 2) h1
      rw [abs_of_nonneg hS, card_univ] at h
      simp only [hpow] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum)

omit [DecidableEq ι] in
/-- The book's symmetrisation step for one sign vector: for independent, mean-zero `Xᵢ` with
`E|Xᵢ|^r < ∞` and `r ≥ 1`, `E|∑ Xᵢ|^r ≤ 2^r E|∑ sᵢXᵢ|^r` for every `s ∈ {±1}ⁿ`. -/
theorem symm_sign_bound [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX1 : ∀ i, Integrable (X i) μ)
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {r : ℝ} (hr : 1 ≤ r)
    (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) (s : ι → Bool) :
    ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤ 2 ^ r * ∫ ω, |∑ i, radSign (s i) * X i ω| ^ r ∂μ := by
  classical
  set T := univ.filter (fun i => s i = true) with hT
  set U : Ω → ℝ := fun ω => ∑ i ∈ T, X i ω with hU
  set V : Ω → ℝ := fun ω => ∑ i ∈ Tᶜ, X i ω with hV
  have hUm : Measurable U := Finset.measurable_sum _ fun i _ => hXm i
  have hVm : Measurable V := Finset.measurable_sum _ fun i _ => hXm i
  -- independence of the two blocks
  have hUV : IndepFun U V μ := by
    have h := hX.indepFun_finset T Tᶜ disjoint_compl_right hXm
    have hφ : Measurable fun x : T → ℝ => ∑ i, x i :=
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    have hψ : Measurable fun x : (Tᶜ : Finset ι) → ℝ => ∑ i, x i :=
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    have := h.comp hφ hψ
    convert this using 1
    · funext ω; simp only [hU, Function.comp_apply]; exact (sum_coe_sort T _).symm
    · funext ω; simp only [hV, Function.comp_apply]; exact (sum_coe_sort Tᶜ _).symm
  -- the sums as linear forms
  have hUc : ∀ ω, U ω = ∑ i, (if s i then 1 else 0) * X i ω := fun ω => by
    change ∑ i ∈ T, X i ω = _
    rw [hT, sum_filter]
    exact sum_congr rfl fun i _ => by cases s i <;> simp
  have hVc : ∀ ω, V ω = ∑ i, (if s i then 0 else 1) * X i ω := fun ω => by
    change ∑ i ∈ Tᶜ, X i ω = _
    rw [hT, compl_filter, sum_filter]
    exact sum_congr rfl fun i _ => by cases s i <;> simp
  have hsum : ∀ ω, ∑ i, X i ω = U ω + V ω := fun ω => by
    rw [hU, hV, sum_add_sum_compl]
  have hdiff : ∀ ω, ∑ i, radSign (s i) * X i ω = U ω - V ω := fun ω => by
    rw [hUc, hVc, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by cases s i <;> simp [radSign]
  have hint : ∀ c : ι → ℝ, Integrable (fun ω => |∑ i, c i * X i ω| ^ r) μ :=
    symm_integrable_sum_rpow hXm hr hXr
  have hUr : Integrable (fun ω => |U ω| ^ r) μ := by simpa only [hUc] using hint _
  have hVr : Integrable (fun ω => |V ω| ^ r) μ := by simpa only [hVc] using hint _
  have hDr : Integrable (fun ω => |U ω - V ω| ^ r) μ := by simpa only [← hdiff] using hint _
  have hD'r : Integrable (fun ω => |V ω + -U ω| ^ r) μ := by
    refine hDr.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only; rw [← abs_neg]; ring_nf
  have hU1 : Integrable U μ := integrable_finsetSum T fun i _ => hX1 i
  have hV1 : Integrable V μ := integrable_finsetSum Tᶜ fun i _ => hX1 i
  have hU0 : ∫ ω, U ω ∂μ = 0 := by
    rw [hU, integral_finsetSum _ fun i _ => hX1 i]; exact sum_eq_zero fun i _ => hX0 i
  have hV0 : ∫ ω, V ω ∂μ = 0 := by
    rw [hV, integral_finsetSum _ fun i _ => hX1 i]; exact sum_eq_zero fun i _ => hX0 i
  have hφ := probability_convexOn_abs_rpow hr
  -- `E|U|^r ≤ E|U - V|^r` and `E|V|^r ≤ E|U - V|^r`
  have h1 : ∫ ω, |U ω| ^ r ∂μ ≤ ∫ ω, |U ω - V ω| ^ r ∂μ := by
    have := symm_convex_perturb hUm hVm.neg (hUV.comp measurable_id measurable_neg) hV1.neg
      (by simp only [Pi.neg_apply]; rw [integral_neg, hV0, neg_zero]) hφ hUr
      (by simpa [sub_eq_add_neg] using hDr)
    simpa [sub_eq_add_neg] using this
  have h2 : ∫ ω, |V ω| ^ r ∂μ ≤ ∫ ω, |U ω - V ω| ^ r ∂μ := by
    have := symm_convex_perturb hVm hUm.neg (hUV.symm.comp measurable_id measurable_neg)
      hU1.neg (by simp only [Pi.neg_apply]; rw [integral_neg, hU0, neg_zero]) hφ hVr hD'r
    refine this.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))
    simp only [Pi.neg_apply]
    rw [← sub_eq_add_neg, abs_sub_comm]
  have hcr : ∀ ω, |U ω + V ω| ^ r ≤ 2 ^ (r - 1) * (|U ω| ^ r + |V ω| ^ r) := fun ω => by
    have h := eq_B_7 (U ω) (V ω) (by linarith : 0 < r)
    rwa [max_eq_right (Real.one_le_rpow (by norm_num) (by linarith))] at h
  have hSr : Integrable (fun ω => |U ω + V ω| ^ r) μ := by
    refine (hint (fun _ => 1)).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [one_mul]
    rw [hsum]
  calc ∫ ω, |∑ i, X i ω| ^ r ∂μ = ∫ ω, |U ω + V ω| ^ r ∂μ := by simp_rw [hsum]
    _ ≤ ∫ ω, 2 ^ (r - 1) * (|U ω| ^ r + |V ω| ^ r) ∂μ :=
        integral_mono hSr ((hUr.add hVr).const_mul _) hcr
    _ = 2 ^ (r - 1) * (∫ ω, |U ω| ^ r ∂μ + ∫ ω, |V ω| ^ r ∂μ) := by
        rw [integral_const_mul, integral_add hUr hVr]
    _ ≤ 2 ^ (r - 1) * (∫ ω, |U ω - V ω| ^ r ∂μ + ∫ ω, |U ω - V ω| ^ r ∂μ) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = 2 ^ r * ∫ ω, |∑ i, radSign (s i) * X i ω| ^ r ∂μ := by
        simp_rw [hdiff]
        rw [← two_mul, ← mul_assoc, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
        ring_nf

/-- Hansen, (B.47), p. 984: the **Marcinkiewicz–Zygmund constant** `M_r = 2^r K_r`. -/
noncomputable def mzConst (r : ℝ) : ℝ := 2 ^ r * khintchineConst r

/-- `M_r > 0`. -/
theorem mzConst_pos (r : ℝ) : 0 < mzConst r := mul_pos (by positivity) (khintchineConst_pos r)

omit [DecidableEq ι] in
/-- Hansen, (B.47), p. 984, **Marcinkiewicz–Zygmund inequality**: for independent, mean-zero
`Xᵢ` with `E|Xᵢ|^r < ∞` and `r ≥ 1`, `E|∑ Xᵢ|^r ≤ M_r E|∑ Xᵢ²|^{r/2}` with `M_r = 2^r K_r`.
Proof as in the book's (B.76): symmetrise (here for each sign vector, `symm_sign_bound`), then
Khintchine's inequality for the fixed coefficients `Xᵢ(ω)`. -/
theorem eq_B_47 [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX1 : ∀ i, Integrable (X i) μ)
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {r : ℝ} (hr : 1 ≤ r)
    (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) :
    ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤ mzConst r * ∫ ω, (∑ i, X i ω ^ 2) ^ (r / 2) ∂μ := by
  classical
  have hint : ∀ s : ι → Bool, Integrable (fun ω => |∑ i, X i ω * radSign (s i)| ^ r) μ :=
    fun s => by
      simpa only [mul_comm] using symm_integrable_sum_rpow hXm hr hXr (fun i => radSign (s i))
  have hsq := symm_integrable_sumsq_rpow hXm (by linarith) hXr
  calc ∫ ω, |∑ i, X i ω| ^ r ∂μ
      = radAvg (fun _ : ι → Bool => ∫ ω, |∑ i, X i ω| ^ r ∂μ) := (radAvg_const _).symm
    _ ≤ radAvg (fun s => 2 ^ r * ∫ ω, |∑ i, X i ω * radSign (s i)| ^ r ∂μ) := by
        refine radAvg_mono fun s => ?_
        have := symm_sign_bound hX hXm hX1 hX0 hr hXr s
        simpa only [mul_comm (radSign _)] using this
    _ = 2 ^ r * ∫ ω, radAvg (fun s => |∑ i, X i ω * radSign (s i)| ^ r) ∂μ := by
        rw [radAvg_const_mul]
        congr 1
        simp only [radAvg]
        rw [integral_const_mul, integral_finsetSum _ fun s _ => hint s]
    _ ≤ 2 ^ r * ∫ ω, khintchineConst r * (∑ i, X i ω ^ 2) ^ (r / 2) ∂μ := by
        refine mul_le_mul_of_nonneg_left (integral_mono ?_ (hsq.const_mul _)
          fun ω => radAvg_khintchine (fun i => X i ω) (by linarith)) (by positivity)
        simp only [radAvg]
        exact (integrable_finsetSum univ fun s _ => hint s).const_mul _
    _ = mzConst r * ∫ ω, (∑ i, X i ω ^ 2) ^ (r / 2) ∂μ := by
        rw [integral_const_mul, mzConst, mul_assoc]

omit [DecidableEq ι] in
/-- Hansen, (B.44), p. 984, **symmetrisation inequality**: for independent, mean-zero `Xᵢ` with
`E|Xᵢ|^r < ∞`, `r ≥ 1`, and Rademacher `εᵢ` independent of `(X₁, …, Xₙ)`,
`E|∑ Xᵢ|^r ≤ 2^r E|∑ Xᵢεᵢ|^r`. (The `εᵢ` need not be independent of each other: only their
values `±1` and their independence from `X` are used.) -/
theorem eq_B_44 [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX1 : ∀ i, Integrable (X i) μ)
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {r : ℝ} (hr : 1 ≤ r)
    (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) {ε : ι → Ω → ℝ}
    (hεm : ∀ i, Measurable (ε i)) (hlaw : ∀ i, HasLaw (ε i) rademacher μ)
    (hεX : IndepFun (fun ω i => ε i ω) (fun ω i => X i ω) μ) :
    ∫ ω, |∑ i, X i ω| ^ r ∂μ ≤ 2 ^ r * ∫ ω, |∑ i, X i ω * ε i ω| ^ r ∂μ := by
  classical
  have hεvm : Measurable fun ω i => ε i ω := measurable_pi_iff.mpr hεm
  have hXvm : Measurable fun ω i => X i ω := measurable_pi_iff.mpr hXm
  -- almost surely each `εᵢ = ±1`
  have hae : ∀ᵐ ω ∂μ, ∀ i, ε i ω = 1 ∨ ε i ω = -1 := by
    rw [ae_all_iff]
    intro i
    have hS : MeasurableSet {x : ℝ | ¬(x = 1 ∨ x = -1)} :=
      ((measurableSet_singleton 1).union (measurableSet_singleton (-1))).compl
    rw [ae_iff]
    have := Measure.map_apply (μ := μ) (hεm i) hS
    rw [(hlaw i).map_eq, rademacher_compl] at this
    exact this.symm
  -- integrability of `|∑ Xᵢεᵢ|^r`: it is dominated by `|∑ |Xᵢ||^r`-type bounds
  have hdom : Integrable (fun ω => (Fintype.card ι : ℝ) ^ (r - 1) * ∑ i, |X i ω| ^ r) μ :=
    (integrable_finsetSum univ fun i _ => hXr i).const_mul _
  have hintε : Integrable (fun ω => |∑ i, X i ω * ε i ω| ^ r) μ := by
    refine Integrable.mono' hdom ?_ ?_
    · exact ((continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ =>
        (hXm i).mul (hεm i))).pow_const r).aestronglyMeasurable
    · filter_upwards [hae] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h := eq_B_6 univ (fun i => X i ω * ε i ω) hr
      rw [card_univ] at h
      refine h.trans (le_of_eq ?_)
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rcases hω i with h1 | h1 <;> simp [h1]
  obtain ⟨heq, -, hin⟩ := symm_integral_indep hεvm hXvm hεX
    (h := fun e x => |∑ i, x i * e i| ^ r) (by
      refine (continuous_abs.measurable.comp ?_).pow_const r
      exact Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp measurable_snd).mul
          ((measurable_pi_apply i).comp measurable_fst)) hintε
  have hlow : ∀ᵐ ω ∂μ, (2 : ℝ) ^ (-r) * ∫ ω', |∑ i, X i ω'| ^ r ∂μ ≤
      ∫ ω', |∑ i, X i ω' * ε i ω| ^ r ∂μ := by
    filter_upwards [hae] with ω hω
    set s0 : ι → Bool := fun i => decide (ε i ω = 1)
    have hs0 : ∀ i, ε i ω = radSign (s0 i) := fun i => by
      rcases hω i with h | h
      · simp [s0, radSign, h]
      · simp [s0, radSign, h]
    have h := symm_sign_bound hX hXm hX1 hX0 hr hXr s0
    rw [show (2 : ℝ) ^ (-r) = ((2 : ℝ) ^ r)⁻¹ from Real.rpow_neg (by norm_num) r,
      inv_mul_le_iff₀ (by positivity)]
    refine h.trans_eq ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω' => ?_)
    simp only [hs0, mul_comm]
  have := integral_mono_ae (integrable_const _) hin hlow
  rw [integral_const, probReal_univ, one_smul, ← heq] at this
  rw [← inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ r), ← Real.rpow_neg (by norm_num)]
  exact this

omit [DecidableEq ι] in
/-- Hansen, (B.48), p. 984, **Whittle's inequality** for linear forms: for `r ≥ 2`, independent,
mean-zero `Xᵢ` with `E|Xᵢ|^r ≤ B₁ᵣ` and real `aᵢ`,
`E|∑ aᵢXᵢ|^r ≤ C₁ᵣ |∑ aᵢ²|^{r/2}` with `C₁ᵣ = M_r B₁ᵣ`. Proof as in the book: (B.47) for
`aᵢXᵢ`, then `E(∑ aᵢ²Xᵢ²)^{r/2} ≤ B₁ᵣ(∑ aᵢ²)^{r/2}` (here by Jensen with weights `aᵢ²/∑ aⱼ²`). -/
theorem eq_B_48 [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (hX1 : ∀ i, Integrable (X i) μ)
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {r : ℝ} (hr : 2 ≤ r)
    (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ) {B : ℝ}
    (hB : ∀ i, ∫ ω, |X i ω| ^ r ∂μ ≤ B) (a : ι → ℝ) :
    ∫ ω, |∑ i, a i * X i ω| ^ r ∂μ ≤ mzConst r * B * |∑ i, a i ^ 2| ^ (r / 2) := by
  classical
  have hr1 : 1 ≤ r := by linarith
  set Y : ι → Ω → ℝ := fun i ω => a i * X i ω with hY
  have hYi : iIndepFun Y μ :=
    hX.comp (fun i x => a i * x) (fun i => measurable_const.mul measurable_id)
  have hYm : ∀ i, Measurable (Y i) := fun i => measurable_const.mul (hXm i)
  have hYr : ∀ i, Integrable (fun ω => |Y i ω| ^ r) μ := fun i => by
    simp only [hY, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact (hXr i).const_mul _
  have hMZ := eq_B_47 hYi hYm (fun i => (hX1 i).const_mul _)
    (fun i => by simp only [hY, integral_const_mul, hX0, mul_zero]) hr1 hYr
  set A := ∑ i, a i ^ 2 with hA
  have hA0 : 0 ≤ A := sum_nonneg fun i _ => sq_nonneg _
  rw [abs_of_nonneg hA0]
  rcases hA0.eq_or_lt with h0 | hApos
  · have ha : ∀ i, a i = 0 := fun i => by
      have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).1 h0.symm i (mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    simp [ha, Real.zero_rpow (by linarith : r ≠ 0), ← h0,
      Real.zero_rpow (by linarith : r / 2 ≠ 0)]
  · set p := r / 2 with hp
    have hp1 : 1 ≤ p := by rw [hp]; linarith
    have hpt : ∀ ω, (∑ i, Y i ω ^ 2) ^ p ≤ A ^ p * ∑ i, (a i ^ 2 / A) * |X i ω| ^ r := by
      intro ω
      have hw : ∑ i, a i ^ 2 / A = 1 := by rw [← sum_div, ← hA, div_self hApos.ne']
      have hJ := Real.rpow_arith_mean_le_arith_mean_rpow univ (fun i => a i ^ 2 / A)
        (fun i => A * X i ω ^ 2) (fun i _ => by positivity) hw
        (fun i _ => mul_nonneg hA0 (sq_nonneg _)) hp1
      have hl : ∑ i, a i ^ 2 / A * (A * X i ω ^ 2) = ∑ i, Y i ω ^ 2 := by
        refine sum_congr rfl fun i _ => ?_
        simp only [hY]; field_simp
      rw [hl] at hJ
      refine hJ.trans (le_of_eq ?_)
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Real.mul_rpow hA0 (sq_nonneg _), ← rad_abs_rpow_eq]
      ring
    have hbound : ∫ ω, (∑ i, Y i ω ^ 2) ^ p ∂μ ≤ A ^ p * B := by
      have hint2 : Integrable (fun ω => A ^ p * ∑ i, (a i ^ 2 / A) * |X i ω| ^ r) μ :=
        (integrable_finsetSum univ fun i _ => (hXr i).const_mul _).const_mul _
      calc ∫ ω, (∑ i, Y i ω ^ 2) ^ p ∂μ
          ≤ ∫ ω, A ^ p * ∑ i, (a i ^ 2 / A) * |X i ω| ^ r ∂μ :=
            integral_mono (symm_integrable_sumsq_rpow hYm (by linarith) hYr) hint2 hpt
        _ = A ^ p * ∑ i, (a i ^ 2 / A) * ∫ ω, |X i ω| ^ r ∂μ := by
            rw [integral_const_mul, integral_finsetSum _ fun i _ => (hXr i).const_mul _]
            simp only [integral_const_mul]
        _ ≤ A ^ p * ∑ i, (a i ^ 2 / A) * B := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left (hB i) (by positivity)
        _ = A ^ p * B := by
            rw [← sum_mul, ← sum_div, ← hA, div_self hApos.ne', one_mul]
    calc ∫ ω, |∑ i, a i * X i ω| ^ r ∂μ ≤ mzConst r * ∫ ω, (∑ i, Y i ω ^ 2) ^ p ∂μ := hMZ
      _ ≤ mzConst r * (A ^ p * B) :=
          mul_le_mul_of_nonneg_left hbound (mzConst_pos r).le
      _ = mzConst r * B * A ^ p := by ring

end Econometrics.Inequalities
