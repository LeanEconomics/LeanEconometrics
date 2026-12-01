/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFInequalities.Rosenthal

/-!
# Whittle's inequality for quadratic forms

Hansen (2022), (B.49), p. 984, with the proof of §B.5, pp. 995–996.

For `r ≥ 2`, independent mean-zero `Xᵢ` with `E|Xᵢ|^{2r} ≤ B₂ᵣ` and any real `n × n` matrix `A`,
`E|X'AX - E X'AX|^r ≤ C₂ᵣ (tr A'A)^{r/2}` (`eq_B_49`), with the explicit constant
`C₂ᵣ = 2^{r-1} 2^r M_r B₂ᵣ (1 + 2^r M_r)` (`whittleQuadConst`).

The book's proof introduces an independent copy `Y` and asserts that, given `Xᵢ + Yᵢ`, the
difference `Xᵢ - Yᵢ` equals `ηᵢεᵢ` with `εᵢ` an independent Rademacher variable; making this precise
requires enlarging the probability space. Its constant also has misprints (the bound on `E ξᵢ^{2r}`
uses Whittle's first inequality at exponent `2r`, so `C₁ᵣ` should be `C₁,₂ᵣ`, and the last display
has `(tr A'A)^{r/2}` raised to `r/2` again). Here a decoupling argument on the original space is
used instead (docs/corrections.md):

* split `X'AX - E X'AX = D + O` with `D = ∑ Aᵢᵢ(Xᵢ² - E Xᵢ²)` and `O = ∑_{i≠j} Aᵢⱼ XᵢXⱼ`;
* `D` is a linear form in the independent mean-zero `Xᵢ² - E Xᵢ²`, bounded by (B.48);
* `O = 2 · 2⁻ⁿ ∑_δ O_δ` with `O_δ = ∑_{δᵢ=1, δⱼ=0} (Aᵢⱼ + Aⱼᵢ) XᵢXⱼ` (`wq_decouple`), and for each
  `δ` the two blocks are independent, so `E|O_δ|^r ≤ (M_r B₁ᵣ)² (∑ (Aᵢⱼ + Aⱼᵢ)²)^{r/2}` by (B.48)
  applied twice, conditionally and then to each coefficient (`wq_offdiag`).
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Finset Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A weighted-Jensen moment bound: for nonnegative `Fⱼ` with `E Fⱼ^p ≤ K γⱼ^p`, `Fⱼ = 0` when
`γⱼ = 0`, and `p ≥ 1`, `E(∑ Fⱼ)^p ≤ K (∑ γⱼ)^p`. -/
theorem wq_sum_moment {κ : Type*} (s : Finset κ) {F : κ → Ω → ℝ} {γ : κ → ℝ} {p K : ℝ}
    (hp : 1 ≤ p) (hK : 0 ≤ K) (hF0 : ∀ j ω, 0 ≤ F j ω) (hγ0 : ∀ j, 0 ≤ γ j)
    (hzero : ∀ j, γ j = 0 → ∀ ω, F j ω = 0) (hFm : ∀ j, AEStronglyMeasurable (F j) μ)
    (hFp : ∀ j, Integrable (fun ω => F j ω ^ p) μ)
    (hb : ∀ j ∈ s, ∫ ω, F j ω ^ p ∂μ ≤ K * γ j ^ p) :
    ∫ ω, (∑ j ∈ s, F j ω) ^ p ∂μ ≤ K * (∑ j ∈ s, γ j) ^ p := by
  set Γ := ∑ j ∈ s, γ j with hΓ
  have hΓ0 : 0 ≤ Γ := sum_nonneg fun j _ => hγ0 j
  rcases hΓ0.eq_or_lt with h0 | hpos
  · have hz : ∀ j ∈ s, γ j = 0 := (sum_eq_zero_iff_of_nonneg fun j _ => hγ0 j).mp h0.symm
    have : ∀ ω, ∑ j ∈ s, F j ω = 0 := fun ω => sum_eq_zero fun j hj => hzero j (hz j hj) ω
    simp only [this, Real.zero_rpow (by linarith : p ≠ 0), integral_zero, ← h0]
    positivity
  · set w : κ → ℝ := fun j => γ j / Γ
    set g : κ → Ω → ℝ := fun j ω => F j ω / w j
    have hw0 : ∀ j, 0 ≤ w j := fun j => div_nonneg (hγ0 j) hΓ0
    have hw1 : ∑ j ∈ s, w j = 1 := by rw [← sum_div, ← hΓ, div_self hpos.ne']
    have hrep : ∀ j ω, w j * g j ω = F j ω := fun j ω => by
      by_cases hγ : γ j = 0
      · simp [g, w, hγ, hzero j hγ ω]
      · have : w j ≠ 0 := div_ne_zero hγ hpos.ne'
        simp only [g]; field_simp
    have hpt : ∀ ω, (∑ j ∈ s, F j ω) ^ p ≤ ∑ j ∈ s, w j * (Γ ^ p * γ j ^ (-p) * F j ω ^ p) := by
      intro ω
      have hJ := Real.rpow_arith_mean_le_arith_mean_rpow s w (fun j => g j ω)
        (fun j _ => hw0 j) hw1 (fun j _ => div_nonneg (hF0 j ω) (hw0 j)) hp
      simp only [hrep] at hJ
      refine hJ.trans (sum_le_sum fun j _ => ?_)
      by_cases hγ : γ j = 0
      · simp [w, hγ]
      · have hγp : 0 < γ j := lt_of_le_of_ne (hγ0 j) (Ne.symm hγ)
        refine le_of_eq (congrArg _ ?_)
        simp only [g, w]
        rw [Real.div_rpow (hF0 j ω) (by positivity), Real.div_rpow hγp.le hpos.le,
          Real.rpow_neg hγp.le]
        field_simp
    have hint : Integrable (fun ω => ∑ j ∈ s, w j * (Γ ^ p * γ j ^ (-p) * F j ω ^ p)) μ :=
      integrable_finsetSum s fun j _ => ((hFp j).const_mul _).const_mul _
    have hsum_int : Integrable (fun ω => (∑ j ∈ s, F j ω) ^ p) μ := by
      refine Integrable.mono' hint ?_ (Filter.Eventually.of_forall fun ω => ?_)
      · exact ((Finset.aestronglyMeasurable_fun_sum s fun j _ => hFm j).aemeasurable.pow_const
          p).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sum_nonneg fun j _ => hF0 j ω) _)]
        exact hpt ω
    calc ∫ ω, (∑ j ∈ s, F j ω) ^ p ∂μ
        ≤ ∫ ω, ∑ j ∈ s, w j * (Γ ^ p * γ j ^ (-p) * F j ω ^ p) ∂μ :=
          integral_mono hsum_int hint hpt
      _ = ∑ j ∈ s, w j * (Γ ^ p * γ j ^ (-p) * ∫ ω, F j ω ^ p ∂μ) := by
          rw [integral_finsetSum _ fun j _ => ((hFp j).const_mul _).const_mul _]
          simp only [integral_const_mul]
      _ ≤ ∑ j ∈ s, w j * (Γ ^ p * K) := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw0 j)
          by_cases hγ : γ j = 0
          · have : ∫ ω, F j ω ^ p ∂μ = 0 := by
              simp [hzero j hγ, Real.zero_rpow (by linarith : p ≠ 0)]
            rw [this, mul_zero]; positivity
          · have hγp : 0 < γ j := lt_of_le_of_ne (hγ0 j) (Ne.symm hγ)
            calc Γ ^ p * γ j ^ (-p) * ∫ ω, F j ω ^ p ∂μ ≤ Γ ^ p * γ j ^ (-p) * (K * γ j ^ p) :=
                  mul_le_mul_of_nonneg_left (hb j hj) (by positivity)
              _ = Γ ^ p * K := by
                  rw [Real.rpow_neg hγp.le]; field_simp
      _ = K * Γ ^ p := by rw [← sum_mul, hw1]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indicator of `δᵢ = 1`. -/
def wqInd (b : Bool) : ℝ := if b then 1 else 0

/-- `2⁻ⁿ ∑_δ 1{δᵢ = 1} 1{δⱼ = 0}` is `1/4` for `i ≠ j` and `0` for `i = j`. -/
theorem wq_pair_avg (i j : ι) :
    radAvg (fun δ : ι → Bool => wqInd (δ i) * (1 - wqInd (δ j))) = if i = j then 0 else 1 / 4 := by
  split_ifs with hij
  · subst hij
    have : ∀ δ : ι → Bool, wqInd (δ i) * (1 - wqInd (δ i)) = 0 := fun δ => by
      cases δ i <;> simp [wqInd]
    simp only [this]; exact radAvg_const 0
  · have h := radAvg_prod (fun k b => (if k = i then wqInd b else 1) *
      (if k = j then 1 - wqInd b else 1))
    simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true] at h
    rw [h]
    have hk : ∀ k, ((if k = i then wqInd true else 1) * (if k = j then 1 - wqInd true else 1) +
        (if k = i then wqInd false else 1) * (if k = j then 1 - wqInd false else 1)) / 2 =
        (if k = i then 1 / 2 else 1) * (if k = j then 1 / 2 else 1) := fun k => by
      by_cases hki : k = i
      · subst hki; simp [wqInd, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [wqInd, hki]
        · simp [hki, hkj]
    simp only [hk, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
    norm_num

/-- Hansen, p. 995, decoupling (replacing the book's independent-copy step): for every `x`,
`∑_{i≠j} Aᵢⱼxᵢxⱼ = 2 · 2⁻ⁿ ∑_δ ∑_{δᵢ=1, δⱼ=0} (Aᵢⱼ + Aⱼᵢ) xᵢxⱼ`. -/
theorem wq_decouple (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    ∑ i, ∑ j, (if i = j then 0 else A i j) * x i * x j =
      2 * radAvg (fun δ : ι → Bool => ∑ i, ∑ j,
        wqInd (δ i) * (1 - wqInd (δ j)) * (A i j + A j i) * x i * x j) := by
  have h1 : radAvg (fun δ : ι → Bool => ∑ i, ∑ j,
      wqInd (δ i) * (1 - wqInd (δ j)) * (A i j + A j i) * x i * x j) =
      ∑ i, ∑ j, (if i = j then 0 else 1 / 4) * ((A i j + A j i) * x i * x j) := by
    rw [radAvg_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [radAvg_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← wq_pair_avg i j]
    simp only [radAvg, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun δ _ => by ring
  have h2 : ∑ i, ∑ j, (if i = j then 0 else A j i) * x i * x j =
      ∑ i, ∑ j, (if i = j then 0 else A i j) * x i * x j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]; ring
  have h3 : 2 * ∑ i, ∑ j, (if i = j then 0 else 1 / 4) * ((A i j + A j i) * x i * x j) =
      (1 / 2) * (∑ i, ∑ j, (if i = j then 0 else A i j) * x i * x j +
        ∑ i, ∑ j, (if i = j then 0 else A j i) * x i * x j) := by
    rw [← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]; ring
  rw [h1, h3, h2]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- For a split `δ` of the indices, `(1{δᵢ=1}Xᵢ)ᵢ` is independent of `(1{δⱼ=0}Xⱼ)ⱼ`. -/
theorem wq_block_indep [Finite ι] {X : ι → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (δ : ι → Bool) :
    IndepFun (fun ω i => wqInd (δ i) * X i ω) (fun ω j => (1 - wqInd (δ j)) * X j ω) μ := by
  classical
  have := Fintype.ofFinite ι
  set I := univ.filter (fun i => δ i = true)
  have h := hX.indepFun_finset I Iᶜ disjoint_compl_right hXm
  set g : (I → ℝ) → (ι → ℝ) := fun u i => if h : i ∈ I then u ⟨i, h⟩ else 0
  set g' : ((Iᶜ : Finset ι) → ℝ) → (ι → ℝ) := fun u i => if h : i ∈ Iᶜ then u ⟨i, h⟩ else 0
  have hg : Measurable g := measurable_pi_iff.mpr fun i => by
    by_cases hi : i ∈ I
    · simp only [g, hi, dite_true]; exact measurable_pi_apply _
    · simp only [g, hi, dite_false]; exact measurable_const
  have hg' : Measurable g' := measurable_pi_iff.mpr fun i => by
    by_cases hi : i ∈ Iᶜ
    · simp only [g', hi, dite_true]; exact measurable_pi_apply _
    · simp only [g', hi, dite_false]; exact measurable_const
  have := h.comp hg hg'
  convert this using 1
  · funext ω i
    simp only [Function.comp_apply, g, I, mem_filter, mem_univ, true_and]
    cases δ i <;> simp [wqInd]
  · funext ω i
    simp only [Function.comp_apply, g', I, mem_compl, mem_filter, mem_univ, true_and]
    cases δ i <;> simp [wqInd]

omit [DecidableEq ι] in
/-- `|∑ᵢⱼ kᵢⱼXᵢXⱼ|^r` is integrable when every `|Xᵢ|^{2r}` is (`r ≥ 1`). -/
theorem wq_integrable_quad {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) {r : ℝ} (hr : 1 ≤ r)
    (hX2r : ∀ i, Integrable (fun ω => |X i ω| ^ (2 * r)) μ) (k : ι → ι → ℝ) :
    Integrable (fun ω => |∑ i, ∑ j, k i j * X i ω * X j ω| ^ r) μ := by
  set N := (Fintype.card (ι × ι) : ℝ) ^ (r - 1)
  have hdom : Integrable (fun ω => N * ∑ p : ι × ι, |k p.1 p.2| ^ r *
      ((|X p.1 ω| ^ (2 * r) + |X p.2 ω| ^ (2 * r)) / 2)) μ :=
    (integrable_finsetSum univ fun p _ => (((hX2r p.1).add (hX2r p.2)).div_const 2).const_mul
      _).const_mul _
  refine Integrable.mono' hdom ((continuous_abs.measurable.comp (Finset.measurable_sum _
    fun i _ => Finset.measurable_sum _ fun j _ =>
      (measurable_const.mul (hXm i)).mul (hXm j))).pow_const r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpair : ∑ i, ∑ j, k i j * X i ω * X j ω = ∑ p : ι × ι, k p.1 p.2 * X p.1 ω * X p.2 ω :=
    (Fintype.sum_prod_type' (fun i j => k i j * X i ω * X j ω)).symm
  rw [hpair]
  have h6 := eq_B_6 univ (fun p : ι × ι => k p.1 p.2 * X p.1 ω * X p.2 ω) hr
  rw [card_univ] at h6
  refine h6.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (by positivity))
  rw [abs_mul, abs_mul, Real.mul_rpow (by positivity) (abs_nonneg _),
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e : ∀ i, |X i ω| ^ (2 * r) = (|X i ω| ^ r) ^ 2 := fun i => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring
  rw [e, e]
  nlinarith [sq_nonneg (|X p.1 ω| ^ r - |X p.2 ω| ^ r)]

omit [Fintype ι] [DecidableEq ι] in
/-- `E|X|^{2r} < ∞` with `r ≥ 1` gives `X ∈ L²` on a probability space. -/
theorem wq_memLp_two [IsFiniteMeasure μ] {Y : Ω → ℝ} (hYm : Measurable Y) {r : ℝ} (hr : 1 ≤ r)
    (hY : Integrable (fun ω => |Y ω| ^ (2 * r)) μ) : MemLp Y 2 μ := by
  have h := (integrable_norm_rpow_iff hYm.aestronglyMeasurable (p := ENNReal.ofReal (2 * r))
    (by simp; linarith) ENNReal.ofReal_ne_top).mp (by
      rw [ENNReal.toReal_ofReal (by linarith)]
      simpa using hY)
  refine h.mono_exponent ?_
  rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal (by linarith)

omit [DecidableEq ι] in
/-- The off-diagonal decoupled form: for a split `δ` and any coefficients `c`,
`E|∑_{δᵢ=1, δⱼ=0} cᵢⱼXᵢXⱼ|^r ≤ (M_r B₁ᵣ)² (∑ᵢⱼ cᵢⱼ²)^{r/2}` when `E|Xᵢ|^r ≤ B₁ᵣ`: Whittle's
linear inequality (B.48) conditionally on the first block, then (B.48) for each coefficient and
the weighted Jensen bound `wq_sum_moment`. -/
theorem wq_offdiag {X : ι → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (hX2 : ∀ i, MemLp (X i) 2 μ) {r : ℝ} (hr : 2 ≤ r)
    (hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ)
    (hX2r : ∀ i, Integrable (fun ω => |X i ω| ^ (2 * r)) μ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i, ∫ ω, |X i ω| ^ r ∂μ ≤ B) (δ : ι → Bool) (c : ι → ι → ℝ) :
    ∫ ω, |∑ i, ∑ j, wqInd (δ i) * (1 - wqInd (δ j)) * c i j * X i ω * X j ω| ^ r ∂μ ≤
      (mzConst r * B) ^ 2 * (∑ i, ∑ j, c i j ^ 2) ^ (r / 2) := by
  classical
  have := hX.isProbabilityMeasure
  have hr1 : 1 ≤ r := by linarith
  have hX1 : ∀ i, Integrable (X i) μ := fun i => (hX2 i).integrable one_le_two
  set K := mzConst r * B with hK
  have hK0 : 0 ≤ K := mul_nonneg (mzConst_pos r).le hB0
  set U : Ω → ι → ℝ := fun ω i => wqInd (δ i) * X i ω
  set V : Ω → ι → ℝ := fun ω j => (1 - wqInd (δ j)) * X j ω
  have hUm : Measurable U := measurable_pi_iff.mpr fun i => measurable_const.mul (hXm i)
  have hVm : Measurable V := measurable_pi_iff.mpr fun i => measurable_const.mul (hXm i)
  set W : ι → Ω → ℝ := fun j ω => ∑ i, c i j * U ω i
  have hform : ∀ ω, ∑ i, ∑ j, wqInd (δ i) * (1 - wqInd (δ j)) * c i j * X i ω * X j ω =
      ∑ j, W j ω * V ω j := fun ω => by
    simp only [W, U, V, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hint := wq_integrable_quad (μ := μ) hXm hr1 hX2r
    (fun i j => wqInd (δ i) * (1 - wqInd (δ j)) * c i j)
  simp only [mul_assoc] at hint
  obtain ⟨heq, -, hin⟩ := symm_integral_indep hUm hVm (wq_block_indep hX hXm δ)
    (h := fun u v => |∑ j, (∑ i, c i j * u i) * v j| ^ r) (by
      refine (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ =>
        (Finset.measurable_sum _ fun i _ => measurable_const.mul
          ((measurable_pi_apply i).comp measurable_fst)).mul
          ((measurable_pi_apply j).comp measurable_snd))).pow_const r)
    (hint.congr (Filter.Eventually.of_forall fun ω => by
      simp only
      rw [← hform]
      congr 2
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring))
  -- the inner (conditional) bound
  have hinner : ∀ ω, ∫ ω', |∑ j, (∑ i, c i j * U ω i) * V ω' j| ^ r ∂μ ≤
      K * (∑ j, W j ω ^ 2) ^ (r / 2) := fun ω => by
    have h48 := eq_B_48 hX hXm hX1 hX0 hr hXr hB (fun j => W j ω * (1 - wqInd (δ j)))
    have e : ∀ ω', ∑ j, (∑ i, c i j * U ω i) * V ω' j =
        ∑ j, W j ω * (1 - wqInd (δ j)) * X j ω' := fun ω' =>
      sum_congr rfl fun j _ => by simp only [W, V]; ring
    simp_rw [e]
    refine h48.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    rw [abs_of_nonneg (sum_nonneg fun j _ => sq_nonneg _)]
    refine Real.rpow_le_rpow (sum_nonneg fun j _ => sq_nonneg _) (sum_le_sum fun j _ => ?_)
      (by linarith)
    have : (1 - wqInd (δ j)) ^ 2 ≤ 1 := by cases δ j <;> simp [wqInd]
    nlinarith [sq_nonneg (W j ω)]
  -- the outer bound
  have houter : ∫ ω, (∑ j, W j ω ^ 2) ^ (r / 2) ∂μ ≤ K * (∑ j, ∑ i, c i j ^ 2) ^ (r / 2) := by
    refine wq_sum_moment univ (F := fun j ω => W j ω ^ 2) (γ := fun j => ∑ i, c i j ^ 2)
      (by linarith) hK0 (fun j ω => sq_nonneg _) (fun j => sum_nonneg fun i _ => sq_nonneg _)
      (fun j hγ ω => ?_) (fun j => ?_) (fun j => ?_) (fun j _ => ?_)
    · have hc : ∀ i, c i j = 0 := fun i => by
        have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (c i j)).mp hγ i (mem_univ i)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      simp [W, hc]
    · exact ((Finset.measurable_sum _ fun i _ => measurable_const.mul
        (measurable_const.mul (hXm i))).pow_const 2).aestronglyMeasurable
    · have := symm_integrable_sum_rpow (μ := μ) hXm hr1 hXr (fun i => c i j * wqInd (δ i))
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [W, U]
      rw [rad_abs_rpow_eq]
      congr 2
      exact sum_congr rfl fun i _ => by ring
    · have h48 := eq_B_48 hX hXm hX1 hX0 hr hXr hB (fun i => c i j * wqInd (δ i))
      calc ∫ ω, (W j ω ^ 2) ^ (r / 2) ∂μ = ∫ ω, |∑ i, c i j * wqInd (δ i) * X i ω| ^ r ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
            simp only [W, U]
            rw [rad_abs_rpow_eq]
            congr 2
            exact sum_congr rfl fun i _ => by ring
        _ ≤ K * |∑ i, (c i j * wqInd (δ i)) ^ 2| ^ (r / 2) := h48
        _ ≤ K * (∑ i, c i j ^ 2) ^ (r / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hK0
            rw [abs_of_nonneg (sum_nonneg fun i _ => sq_nonneg _)]
            refine Real.rpow_le_rpow (sum_nonneg fun i _ => sq_nonneg _)
              (sum_le_sum fun i _ => ?_) (by linarith)
            have : wqInd (δ i) ^ 2 ≤ 1 := by cases δ i <;> simp [wqInd]
            rw [mul_pow]; nlinarith [sq_nonneg (c i j)]
  have hWint : Integrable (fun ω => (∑ j, W j ω ^ 2) ^ (r / 2)) μ := by
    have := symm_integrable_sumsq_rpow (μ := μ) (X := W) (fun j =>
      Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_const.mul (hXm i)))
      (by linarith : 0 < r) (fun j => (symm_integrable_sum_rpow (μ := μ) hXm hr1 hXr
        (fun i => c i j * wqInd (δ i))).congr (Filter.Eventually.of_forall fun ω => by
          simp only [W, U]; congr 2; exact sum_congr rfl fun i _ => by ring))
    exact this
  calc ∫ ω, |∑ i, ∑ j, wqInd (δ i) * (1 - wqInd (δ j)) * c i j * X i ω * X j ω| ^ r ∂μ
      = ∫ ω, |∑ j, (∑ i, c i j * U ω i) * V ω j| ^ r ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only
        rw [hform]
    _ = ∫ ω, ∫ ω', |∑ j, (∑ i, c i j * U ω i) * V ω' j| ^ r ∂μ ∂μ := heq
    _ ≤ ∫ ω, K * (∑ j, W j ω ^ 2) ^ (r / 2) ∂μ := integral_mono hin (hWint.const_mul K) hinner
    _ ≤ K * (K * (∑ j, ∑ i, c i j ^ 2) ^ (r / 2)) := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left houter hK0
    _ = K ^ 2 * (∑ i, ∑ j, c i j ^ 2) ^ (r / 2) := by rw [sum_comm]; ring

omit [DecidableEq ι] in
/-- `|2⁻ⁿ ∑_δ f(δ)|^r ≤ 2⁻ⁿ ∑_δ |f(δ)|^r` for `r ≥ 1` (Jensen). -/
theorem wq_radAvg_abs_rpow [DecidableEq ι] (f : (ι → Bool) → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    |radAvg f| ^ r ≤ radAvg (fun δ => |f δ| ^ r) := by
  have hw : ∑ _s : ι → Bool, ((2 : ℝ) ^ Fintype.card ι)⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, rad_card, mul_inv_cancel₀ (by positivity)]
  have := (probability_convexOn_abs_rpow hr).map_sum_le (t := univ)
    (w := fun _ => ((2 : ℝ) ^ Fintype.card ι)⁻¹) (p := f) (fun _ _ => by positivity) hw
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at this
  rw [← mul_sum, ← mul_sum] at this
  exact this

omit [Fintype ι] [DecidableEq ι] in
/-- `(E Y²)^r ≤ E|Y|^{2r}` and `E|Y|^r ≤ (E|Y|^{2r})^{1/2}` (Lyapunov). -/
theorem wq_lyapunov [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hYm : Measurable Y) {r : ℝ}
    (hr : 1 ≤ r) (hY : Integrable (fun ω => |Y ω| ^ (2 * r)) μ) :
    (∫ ω, |Y ω| ^ (2 : ℝ) ∂μ) ^ r ≤ ∫ ω, |Y ω| ^ (2 * r) ∂μ ∧
      ∫ ω, |Y ω| ^ r ∂μ ≤ (∫ ω, |Y ω| ^ (2 * r) ∂μ) ^ (1 / 2 : ℝ) := by
  have hm : AEStronglyMeasurable (fun ω => |Y ω|) μ :=
    (continuous_abs.measurable.comp hYm).aestronglyMeasurable
  have hI : 0 ≤ ∫ ω, |Y ω| ^ (2 * r) ∂μ := integral_nonneg fun ω => by positivity
  constructor
  · have h := probability_lyapunov (by norm_num : (0 : ℝ) < 2) (by linarith) (fun ω => abs_nonneg _)
      hm hY
    have hI2 : 0 ≤ ∫ ω, |Y ω| ^ (2 : ℝ) ∂μ := integral_nonneg fun ω => by positivity
    have := Real.rpow_le_rpow (by positivity) h (by linarith : (0 : ℝ) ≤ 2 * r)
    rwa [← Real.rpow_mul hI2, ← Real.rpow_mul hI, one_div_mul_cancel (by linarith),
      Real.rpow_one, show 1 / 2 * (2 * r) = r by ring] at this
  · have h := probability_lyapunov (by linarith : (0 : ℝ) < r) (by linarith) (fun ω => abs_nonneg _)
      hm hY
    have hIr : 0 ≤ ∫ ω, |Y ω| ^ r ∂μ := integral_nonneg fun ω => by positivity
    have := Real.rpow_le_rpow (by positivity) h (by linarith : (0 : ℝ) ≤ r)
    rwa [← Real.rpow_mul hIr, ← Real.rpow_mul hI, one_div_mul_cancel (by linarith),
      Real.rpow_one, show 1 / (2 * r) * r = 1 / 2 by field_simp] at this

/-- Hansen, (B.49), p. 984: the constant `C₂ᵣ = 2^{r-1} 2^r M_r B₂ᵣ (1 + 2^r M_r)` obtained
here. -/
noncomputable def whittleQuadConst (r B : ℝ) : ℝ :=
  2 ^ (r - 1) * (2 ^ r * mzConst r * B * (1 + 2 ^ r * mzConst r))

omit [DecidableEq ι] in
/-- Hansen, (B.49), p. 984, **Whittle's inequality for quadratic forms**: for `r ≥ 2`,
independent `Xᵢ` with `E Xᵢ = 0` and `E|Xᵢ|^{2r} ≤ B₂ᵣ`, and any real `n × n` matrix `A`,
with `X = (X₁, …, Xₙ)'`, `E|X'AX - E X'AX|^r ≤ C₂ᵣ (tr A'A)^{r/2}` with
`C₂ᵣ = whittleQuadConst r B₂ᵣ`. -/
theorem eq_B_49 {X : ι → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {r : ℝ} (hr : 2 ≤ r)
    (hX2r : ∀ i, Integrable (fun ω => |X i ω| ^ (2 * r)) μ) {B : ℝ}
    (hB : ∀ i, ∫ ω, |X i ω| ^ (2 * r) ∂μ ≤ B) (A : Matrix ι ι ℝ) :
    ∫ ω, |(fun i => X i ω) ⬝ᵥ (A *ᵥ fun i => X i ω) -
        ∫ ω', (fun i => X i ω') ⬝ᵥ (A *ᵥ fun i => X i ω') ∂μ| ^ r ∂μ ≤
      whittleQuadConst r B * ((Aᵀ * A).trace) ^ (r / 2) := by
  classical
  have := hX.isProbabilityMeasure
  have hr1 : 1 ≤ r := by linarith
  have hX2 : ∀ i, MemLp (X i) 2 μ := fun i => wq_memLp_two (hXm i) hr1 (hX2r i)
  have hX1 : ∀ i, Integrable (X i) μ := fun i => (hX2 i).integrable one_le_two
  have hXr : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ := fun i =>
    ros_integrable_rpow hXm hX2 hX2r (by linarith) (by linarith) i
  have hsq : ∀ i, Integrable (fun ω => X i ω ^ 2) μ := fun i => by
    simpa [sq] using mcs_integrable_mul (hX2 i) (hX2 i)
  have htr : (Aᵀ * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
    simp only [trace, diag_apply, mul_apply, transpose_apply, sq]
    exact sum_comm
  rw [htr]
  by_cases hι : IsEmpty ι
  · simp [Finset.univ_eq_empty, dotProduct, Real.zero_rpow (by linarith : r ≠ 0),
      Real.zero_rpow (by linarith : r / 2 ≠ 0)]
  rw [not_isEmpty_iff] at hι
  obtain ⟨i₀⟩ := hι
  have hB0 : 0 ≤ B := (integral_nonneg fun ω => by positivity).trans (hB i₀)
  set M := mzConst r
  have hM0 : 0 ≤ M := (mzConst_pos r).le
  set T := ∑ i, ∑ j, A i j ^ 2 with hT
  have hT0 : 0 ≤ T := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  -- the quadratic form and its mean
  have hQ : ∀ ω, (fun i => X i ω) ⬝ᵥ (A *ᵥ fun i => X i ω) = ∑ i, ∑ j, A i j * X i ω * X j ω :=
    fun ω => by
      simp only [dotProduct, mulVec, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hpair : ∀ i j, ∫ ω, X i ω * X j ω ∂μ = if i = j then ∫ ω, X i ω ^ 2 ∂μ else 0 := by
    intro i j
    split_ifs with hij
    · subst hij; simp [sq]
    · have := (hX.indepFun hij).integral_mul_eq_mul_integral (hXm i).aestronglyMeasurable
        (hXm j).aestronglyMeasurable
      simp only [Pi.mul_apply] at this
      rw [this, hX0, zero_mul]
  have hEQ : ∫ ω, (fun i => X i ω) ⬝ᵥ (A *ᵥ fun i => X i ω) ∂μ =
      ∑ i, A i i * ∫ ω, X i ω ^ 2 ∂μ := by
    simp_rw [hQ]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
      simp_rw [mul_assoc]; exact (mcs_integrable_mul (hX2 i) (hX2 j)).const_mul _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => by
      simp_rw [mul_assoc]; exact (mcs_integrable_mul (hX2 i) (hX2 j)).const_mul _]
    simp_rw [mul_assoc, integral_const_mul, hpair]
    simp
  -- the decomposition `Q - E Q = D + O`
  set m : ι → ℝ := fun i => ∫ ω, X i ω ^ 2 ∂μ
  set Z : ι → Ω → ℝ := fun i ω => X i ω ^ 2 - m i
  set D : Ω → ℝ := fun ω => ∑ i, A i i * Z i ω
  set O : Ω → ℝ := fun ω => ∑ i, ∑ j, (if i = j then 0 else A i j) * X i ω * X j ω
  have hsplit : ∀ ω, (fun i => X i ω) ⬝ᵥ (A *ᵥ fun i => X i ω) -
      ∫ ω', (fun i => X i ω') ⬝ᵥ (A *ᵥ fun i => X i ω') ∂μ = D ω + O ω := fun ω => by
    rw [hQ, hEQ]
    simp only [D, O, Z, m, mul_sub, sum_sub_distrib]
    have : ∑ i, ∑ j, A i j * X i ω * X j ω = ∑ i, A i i * X i ω ^ 2 +
        ∑ i, ∑ j, (if i = j then 0 else A i j) * X i ω * X j ω := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
      simp only [ite_true, zero_mul, zero_add]
      rw [sq, ← mul_assoc]
      congr 1
      exact sum_congr rfl fun j hj => by simp [Ne.symm (ne_of_mem_erase hj)]
    rw [this]; ring
  -- the diagonal part
  have hZi : iIndepFun Z μ := hX.comp (fun i x => x ^ 2 - m i)
    (fun i => (measurable_id.pow_const 2).sub measurable_const)
  have hZm : ∀ i, Measurable (Z i) := fun i => ((hXm i).pow_const 2).sub measurable_const
  have hZ1 : ∀ i, Integrable (Z i) μ := fun i => (hsq i).sub (integrable_const _)
  have hZ0 : ∀ i, ∫ ω, Z i ω ∂μ = 0 := fun i => by
    simp only [Z]; rw [integral_sub (hsq i) (integrable_const _)]; simp [m]
  have hmr : ∀ i, |m i| ^ r ≤ B := fun i => by
    have h := (wq_lyapunov (hXm i) hr1 (hX2r i)).1
    have e : ∫ ω, |X i ω| ^ (2 : ℝ) ∂μ = m i :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp [sq_abs])
    rw [e] at h
    rw [abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]
    exact h.trans (hB i)
  have hZpt : ∀ i ω, |Z i ω| ^ r ≤ 2 ^ (r - 1) * (|X i ω| ^ (2 * r) + |m i| ^ r) := by
    intro i ω
    have h := eq_B_7 (X i ω ^ 2) (-m i) (by linarith : 0 < r)
    rw [max_eq_right (Real.one_le_rpow (by norm_num) (by linarith)), abs_neg,
      abs_of_nonneg (sq_nonneg (X i ω)), ← sub_eq_add_neg] at h
    have e : (X i ω ^ 2) ^ r = |X i ω| ^ (2 * r) := by
      rw [rad_abs_rpow_eq, show 2 * r / 2 = r by ring]
    rwa [e] at h
  have hZr : ∀ i, Integrable (fun ω => |Z i ω| ^ r) μ := fun i =>
    Integrable.mono' (((hX2r i).add (integrable_const (|m i| ^ r))).const_mul (2 ^ (r - 1)))
      ((continuous_abs.measurable.comp (hZm i)).pow_const r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hZpt i ω)
  have hZB : ∀ i, ∫ ω, |Z i ω| ^ r ∂μ ≤ 2 ^ r * B := fun i => by
    calc ∫ ω, |Z i ω| ^ r ∂μ ≤ ∫ ω, 2 ^ (r - 1) * (|X i ω| ^ (2 * r) + |m i| ^ r) ∂μ :=
          integral_mono (hZr i) (((hX2r i).add (integrable_const _)).const_mul _) (hZpt i)
      _ = 2 ^ (r - 1) * (∫ ω, |X i ω| ^ (2 * r) ∂μ + |m i| ^ r) := by
          rw [integral_const_mul, integral_add (hX2r i) (integrable_const _)]; simp
      _ ≤ 2 ^ (r - 1) * (B + B) :=
          mul_le_mul_of_nonneg_left (add_le_add (hB i) (hmr i)) (by positivity)
      _ = 2 ^ r * B := by
          rw [← two_mul, ← mul_assoc, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
          ring_nf
  have hD : ∫ ω, |D ω| ^ r ∂μ ≤ M * (2 ^ r * B) * T ^ (r / 2) := by
    have h := eq_B_48 hZi hZm hZ1 hZ0 hr hZr hZB (fun i => A i i)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_of_nonneg (sum_nonneg fun i _ => sq_nonneg _)]
    refine Real.rpow_le_rpow (sum_nonneg fun i _ => sq_nonneg _) (sum_le_sum fun i _ => ?_)
      (by linarith)
    exact single_le_sum (f := fun j => A i j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  -- the off-diagonal part
  set c : ι → ι → ℝ := fun i j => A i j + A j i
  set Od : (ι → Bool) → Ω → ℝ := fun δ ω =>
    ∑ i, ∑ j, wqInd (δ i) * (1 - wqInd (δ j)) * c i j * X i ω * X j ω
  have hB1 : ∀ i, ∫ ω, |X i ω| ^ r ∂μ ≤ Real.sqrt B := fun i => by
    have h := (wq_lyapunov (hXm i) hr1 (hX2r i)).2
    rw [Real.sqrt_eq_rpow]
    exact h.trans (Real.rpow_le_rpow (integral_nonneg fun ω => by positivity) (hB i)
      (by norm_num))
  have hOd : ∀ δ, ∫ ω, |Od δ ω| ^ r ∂μ ≤ (M * Real.sqrt B) ^ 2 * (4 * T) ^ (r / 2) := by
    intro δ
    refine (wq_offdiag hX hXm hX0 hX2 hr hXr hX2r (Real.sqrt_nonneg B) hB1 δ c).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _) ?_ (by linarith)) (by positivity)
    have h2 : ∑ i, ∑ j, A j i ^ 2 = T := by rw [hT, sum_comm]
    calc ∑ i, ∑ j, c i j ^ 2 ≤ ∑ i, ∑ j, (2 * A i j ^ 2 + 2 * A j i ^ 2) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => by
            simp only [c]; nlinarith [sq_nonneg (A i j - A j i)]
      _ = 4 * T := by
          simp only [sum_add_distrib, ← mul_sum]
          rw [h2, ← hT]; ring
  have hOdint : ∀ δ, Integrable (fun ω => |Od δ ω| ^ r) μ := fun δ => by
    have := wq_integrable_quad (μ := μ) hXm hr1 hX2r
      (fun i j => wqInd (δ i) * (1 - wqInd (δ j)) * c i j)
    exact this
  have hOint : Integrable (fun ω => |O ω| ^ r) μ :=
    wq_integrable_quad (μ := μ) hXm hr1 hX2r (fun i j => if i = j then 0 else A i j)
  have hO : ∫ ω, |O ω| ^ r ∂μ ≤ 2 ^ r * ((M * Real.sqrt B) ^ 2 * (4 * T) ^ (r / 2)) := by
    have hpt : ∀ ω, |O ω| ^ r ≤ 2 ^ r * radAvg (fun δ => |Od δ ω| ^ r) := fun ω => by
      have e : O ω = 2 * radAvg (fun δ => Od δ ω) := wq_decouple A (fun i => X i ω)
      rw [e, abs_mul, Real.mul_rpow (by norm_num) (abs_nonneg _), abs_two]
      exact mul_le_mul_of_nonneg_left (wq_radAvg_abs_rpow _ hr1) (by positivity)
    have hint2 : Integrable (fun ω => radAvg (fun δ => |Od δ ω| ^ r)) μ := by
      simp only [radAvg]
      exact (integrable_finsetSum _ fun δ _ => hOdint δ).const_mul _
    calc ∫ ω, |O ω| ^ r ∂μ ≤ ∫ ω, 2 ^ r * radAvg (fun δ => |Od δ ω| ^ r) ∂μ :=
          integral_mono hOint (hint2.const_mul _) hpt
      _ = 2 ^ r * radAvg (fun δ => ∫ ω, |Od δ ω| ^ r ∂μ) := by
          rw [integral_const_mul]
          congr 1
          simp only [radAvg]
          rw [integral_const_mul, integral_finsetSum _ fun δ _ => hOdint δ]
      _ ≤ 2 ^ r * radAvg (fun _ => (M * Real.sqrt B) ^ 2 * (4 * T) ^ (r / 2)) :=
          mul_le_mul_of_nonneg_left (radAvg_mono hOd) (by positivity)
      _ = 2 ^ r * ((M * Real.sqrt B) ^ 2 * (4 * T) ^ (r / 2)) := by rw [radAvg_const]
  -- combine
  have hDint : Integrable (fun ω => |D ω| ^ r) μ := symm_integrable_sum_rpow hZm hr1 hZr _
  have hcr : ∀ ω, |D ω + O ω| ^ r ≤ 2 ^ (r - 1) * (|D ω| ^ r + |O ω| ^ r) := fun ω => by
    have h := eq_B_7 (D ω) (O ω) (by linarith : 0 < r)
    rwa [max_eq_right (Real.one_le_rpow (by norm_num) (by linarith))] at h
  have hDOint : Integrable (fun ω => |D ω + O ω| ^ r) μ :=
    Integrable.mono' ((hDint.add hOint).const_mul _)
      ((continuous_abs.measurable.comp ((Finset.measurable_sum _ fun i _ =>
        measurable_const.mul (hZm i)).add (Finset.measurable_sum _ fun i _ =>
          Finset.measurable_sum _ fun j _ => (measurable_const.mul (hXm i)).mul
            (hXm j)))).pow_const r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hcr ω)
  have h4T : (4 * T) ^ (r / 2) = 2 ^ r * T ^ (r / 2) := by
    rw [Real.mul_rpow (by norm_num) hT0, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  have hsB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB0
  calc ∫ ω, |(fun i => X i ω) ⬝ᵥ (A *ᵥ fun i => X i ω) -
        ∫ ω', (fun i => X i ω') ⬝ᵥ (A *ᵥ fun i => X i ω') ∂μ| ^ r ∂μ
      = ∫ ω, |D ω + O ω| ^ r ∂μ := by simp_rw [hsplit]
    _ ≤ ∫ ω, 2 ^ (r - 1) * (|D ω| ^ r + |O ω| ^ r) ∂μ :=
        integral_mono hDOint ((hDint.add hOint).const_mul _) hcr
    _ = 2 ^ (r - 1) * (∫ ω, |D ω| ^ r ∂μ + ∫ ω, |O ω| ^ r ∂μ) := by
        rw [integral_const_mul, integral_add hDint hOint]
    _ ≤ 2 ^ (r - 1) * (M * (2 ^ r * B) * T ^ (r / 2) +
          2 ^ r * ((M * Real.sqrt B) ^ 2 * (4 * T) ^ (r / 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add hD hO) (by positivity)
    _ = whittleQuadConst r B * T ^ (r / 2) := by
        rw [h4T, mul_pow, hsB, whittleQuadConst]
        ring

/-- Hansen, proof of (B.49), p. 996, as printed: the last display equates
`(∑ᵢⱼ aⱼᵢ²)^{r/2}` with `((tr A'A)^{r/2})^{r/2}`; since `∑ᵢⱼ aⱼᵢ² = tr A'A` this is false, e.g.
`tr A'A = 4`, `r = 4`: `4² = 16 ≠ (4²)² = 256`. -/
theorem wq_printed_exponent_false :
    ¬ ∀ (T r : ℝ), 0 ≤ T → 2 ≤ r → T ^ (r / 2) = (T ^ (r / 2)) ^ (r / 2) := by
  intro h
  have := h 4 4 (by norm_num) (by norm_num)
  rw [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast] at this
  norm_num at this

end Econometrics.Inequalities
