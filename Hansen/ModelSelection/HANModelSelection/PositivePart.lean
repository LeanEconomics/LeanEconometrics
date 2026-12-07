/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANModelSelection.Bock

/-!
# The positive-part James–Stein estimator (Hansen, §§28.22, 28.24)

Hansen, *Econometrics* (2022), §28.22, p. 898 (Theorem 28.13; proof deferred to *Probability and
Statistics for Economists*, Theorem 15.6) and §28.24, p. 901 (Theorem 28.15).

For `X ~ N(θ, I_K)`, `S = X'X`, the risk difference between the positive-part rule
`(1 − c/S)₊X` and the Stein rule `(1 − c/S)X` is `−g(S) − 2ψ(S)θ'X` with
`g(u) = (1 − c/u)²u·1{0 < u < c}` and `ψ(u) = (c/u − 1)1{0 < u < c} ≥ 0` (`ppGain`, `ppPsi`,
`pp_pointwise`). Bock's identity gives `θⱼE[Xⱼψ(S)] ≥ 0` (`bock_sign`; this is the Gaussian sign
argument `E[ψ(X'X)X'θ] ≥ 0` for `ψ ≥ 0`), and `E[g(S)] > 0` because `χ²_K(λ)` charges `(0, c)`.

Proved:
* integrability of the risks (`pp_integrable_risk`);
* **Theorem 28.13**: positive part strictly beats the Stein rule for every `c > 0`, standardised
  (`pp_std`) and for `θ̂ ~ N(θ, V)` by whitening (`steinRulePlus`, `theorem_28_13`);
* **Theorem 28.15**, positive-part form: the group positive-part estimator dominates the unshrunk
  estimator (`theorem_28_15`).
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Econometrics.SamplingDistributions
open scoped ENNReal

/-- The positive-part correction weight `ψ(u) = (c/u − 1)1{0 < u < c} ≥ 0`. -/
noncomputable def ppPsi (c u : ℝ) : ℝ := if 0 < u ∧ u < c then c / u - 1 else 0

/-- The positive-part variance gain `g(u) = (1 − c/u)²u·1{0 < u < c} ≥ 0`. -/
noncomputable def ppGain (c u : ℝ) : ℝ := if 0 < u ∧ u < c then (1 - c / u) ^ 2 * u else 0

theorem pp_psi_nonneg (c u : ℝ) : 0 ≤ ppPsi c u := by
  unfold ppPsi
  split_ifs with h
  · rw [sub_nonneg, le_div_iff₀ h.1, one_mul]; exact h.2.le
  · exact le_rfl

theorem pp_gain_nonneg (c u : ℝ) : 0 ≤ ppGain c u := by
  unfold ppGain
  split_ifs with h
  · exact mul_nonneg (sq_nonneg _) h.1.le
  · exact le_rfl

theorem pp_measurable_psi (c : ℝ) : Measurable (ppPsi c) := by
  unfold ppPsi
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)) ?_ measurable_const
  exact (measurable_const.div measurable_id).sub measurable_const

theorem pp_measurable_gain (c : ℝ) : Measurable (ppGain c) := by
  unfold ppGain
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)) ?_ measurable_const
  exact ((measurable_const.sub (measurable_const.div measurable_id)).pow_const 2).mul
    measurable_id

/-- The pointwise risk difference of the positive-part and the plain Stein rule:
`‖(1 − c/S)₊x − θ‖² − ‖(1 − c/S)x − θ‖² = −g(S) − 2ψ(S)θ'x`, `S = x'x`. -/
theorem pp_pointwise {K : ℕ} (c : ℝ) (θ x : Fin K → ℝ) :
    ∑ i, (max (1 - c / jsS x) 0 * x i - θ i) ^ 2 =
      ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2 - ppGain c (jsS x) -
        2 * ∑ i, θ i * (x i * ppPsi c (jsS x)) := by
  by_cases h : 0 < jsS x ∧ jsS x < c
  · have hφ : max (1 - c / jsS x) 0 = 0 := by
      refine max_eq_right ?_
      rw [sub_nonpos, le_div_iff₀ h.1, one_mul]; exact h.2.le
    simp only [hφ, zero_mul, zero_sub, ppGain, ppPsi, h, and_self, ↓reduceIte]
    have hS : (1 - c / jsS x) ^ 2 * jsS x = ∑ i, (1 - c / jsS x) ^ 2 * x i ^ 2 := by
      rw [← Finset.mul_sum]; rfl
    rw [hS, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · have hgain : ppGain c (jsS x) = 0 := by simp [ppGain, h]
    have hpsi : ppPsi c (jsS x) = 0 := by simp [ppPsi, h]
    rw [hgain, hpsi]
    simp only [mul_zero, Finset.sum_const_zero, sub_zero]
    rcases eq_or_lt_of_le (js_S_nonneg x) with h0 | hpos
    · have hx : ∀ i, x i = 0 := fun i ↦ by
        have := js_sq_le_S x i; rw [← h0] at this
        exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
      simp [hx]
    · have hcS : c ≤ jsS x := not_lt.1 fun h' ↦ h ⟨hpos, h'⟩
      rw [max_eq_left]
      rw [sub_nonneg, div_le_one hpos]; exact hcS

/-- The Stein-rule risk integrand is integrable: `‖(1 − c/S)X − θ‖²` under `N(θ, I_K)`, `K ≥ 3`. -/
theorem pp_integrable_risk {n : ℕ} (hn : 2 ≤ n) (θ : Fin (n + 1) → ℝ) (c : ℝ) :
    Integrable (fun x ↦ ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2) (jsGauss θ) := by
  have := js_isProb θ
  obtain ⟨hinv, -, -⟩ := js_integrable_invS (show 2 < n + 1 by omega) θ
  have hA : Integrable (fun x : Fin (n + 1) → ℝ ↦ ∑ i, (x i - θ i) ^ 2) (jsGauss θ) :=
    integrable_finsetSum _ fun i _ ↦ (js_coord_var θ i).1
  have h3 : ∀ i, Integrable (fun x : Fin (n + 1) → ℝ ↦ x i / jsS x) (jsGauss θ) := fun i ↦
    ((integrable_const 1).add hinv).mono'
      ((measurable_pi_apply i).div js_measurable_S).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact js_abs_div_le x i)
  have hB : Integrable (fun x : Fin (n + 1) → ℝ ↦ ∑ i, (x i - θ i) * (x i / jsS x))
      (jsGauss θ) := integrable_finsetSum _ fun i _ ↦ by
    refine ((js_integrable_sq_div θ i).sub ((h3 i).const_mul (θ i))).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]; ring
  refine ((hA.sub (hB.const_mul (2 * c))).add (hinv.const_mul (c ^ 2))).congr
    (ae_of_all _ fun x ↦ ?_)
  have hq : ∑ i, (x i / jsS x) ^ 2 = (jsS x)⁻¹ := by
    simp_rw [div_pow]
    rw [← Finset.sum_div]
    change jsS x / jsS x ^ 2 = _
    rcases eq_or_ne (jsS x) 0 with h0 | h0
    · rw [h0]; simp
    · field_simp
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [← hq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Theorem 28.13** (Hansen, p. 898), standardised (`V = I`): for `X ~ N(θ, I_K)`, `K ≥ 3`,
and any `c > 0`, the positive-part Stein rule `θ̃⁺ = (1 − c/X'X)₊X` has strictly smaller risk than
the Stein rule `θ̃ = (1 − c/X'X)X` (Hansen's `c = K − 2`). The proof: the risk difference is
`−E[g(X'X)] − 2Σⱼθⱼ E[Xⱼψ(X'X)]` (`pp_pointwise`), the second sum is `≥ 0` by Bock's identity
(`bock_sign`) and `E[g(X'X)] > 0` because `χ²_K(λ)` charges `(0, c)` (F3 `ncm_Ioo_pos`). -/
theorem pp_std {n : ℕ} (hn : 2 ≤ n) (θ : Fin (n + 1) → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x, ∑ i, (max (1 - c / jsS x) 0 * x i - θ i) ^ 2 ∂(jsGauss θ) <
      ∫ x, ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2 ∂(jsGauss θ) := by
  have := js_isProb θ
  obtain ⟨hinv, -, -⟩ := js_integrable_invS (show 2 < n + 1 by omega) θ
  have hS := js_measurable_S (K := n + 1)
  have hF := pp_integrable_risk hn θ c
  have hg : Integrable (fun x ↦ ppGain c (jsS x)) (jsGauss θ) := by
    refine (hinv.const_mul (c ^ 2)).mono' ((pp_measurable_gain c).comp hS).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pp_gain_nonneg _ _)]
    unfold ppGain
    split_ifs with h
    · have h0 := h.1
      rw [show (1 - c / jsS x) ^ 2 * jsS x = (jsS x - c) ^ 2 / jsS x by field_simp, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 h0.le)
      nlinarith [h.2]
    · exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (js_S_nonneg x))
  have hpsi : ∀ j, Integrable (fun x : Fin (n + 1) → ℝ ↦ x j * ppPsi c (jsS x)) (jsGauss θ) := by
    intro j
    refine (((integrable_const 1).add hinv).const_mul c).mono'
      ((measurable_pi_apply j).mul ((pp_measurable_psi c).comp hS)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pp_psi_nonneg _ _)]
    unfold ppPsi
    split_ifs with h
    · have h0 := h.1
      have hb := js_abs_div_le x j
      rw [abs_div, abs_of_pos h0] at hb
      calc |x j| * (c / jsS x - 1) ≤ |x j| * (c / jsS x) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = c * (|x j| / jsS x) := by ring
        _ ≤ c * (1 + (jsS x)⁻¹) := mul_le_mul_of_nonneg_left hb hc.le
    · simp only [mul_zero]
      exact mul_nonneg hc.le (add_nonneg zero_le_one (inv_nonneg.2 (js_S_nonneg x)))
  have hsumpsi : Integrable (fun x : Fin (n + 1) → ℝ ↦ ∑ i, θ i * (x i * ppPsi c (jsS x)))
      (jsGauss θ) := integrable_finsetSum _ fun i _ ↦ (hpsi i).const_mul _
  simp_rw [pp_pointwise c θ]
  have hFg : Integrable (fun x ↦ ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2 - ppGain c (jsS x))
      (jsGauss θ) := hF.sub hg
  rw [integral_sub hFg (hsumpsi.const_mul 2), integral_sub hF hg, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ (hpsi i).const_mul _]
  have hsign : 0 ≤ ∑ i, ∫ x, θ i * (x i * ppPsi c (jsS x)) ∂(jsGauss θ) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [integral_const_mul]
    exact bock_sign θ i (pp_measurable_psi c) (pp_psi_nonneg c) (hpsi i)
  have hgpos : 0 < ∫ x, ppGain c (jsS x) ∂(jsGauss θ) := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ pp_gain_nonneg _ _) hg]
    have hsub : (jsS (K := n + 1)) ⁻¹' Set.Ioo 0 c ⊆
        Function.support fun x : Fin (n + 1) → ℝ ↦ ppGain c (jsS x) := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_Ioo] at hx
      simp only [Function.mem_support, ppGain, hx, and_self, ↓reduceIte, ne_eq]
      have h1 : 1 - c / jsS x ≠ 0 := by
        rw [sub_ne_zero, ne_comm, ne_eq, div_eq_one_iff_eq hx.1.ne']
        exact hx.2.ne'
      exact mul_ne_zero (pow_ne_zero 2 h1) hx.1.ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [← Measure.map_apply hS measurableSet_Ioo, js_map_S]
    exact ncm_Ioo_pos (by omega) (js_S_nonneg θ) hc
  linarith

/-- Hansen, §28.22, p. 898: the positive-part Stein rule `θ̃⁺ = (1 − c/(θ̂'V⁻¹θ̂))₊θ̂`
(`(a)₊ = max(a, 0)`; Hansen's `c = K − 2`). -/
noncomputable def steinRulePlus {k : Type*} [Fintype k] [DecidableEq k] (c : ℝ)
    (V : Matrix k k ℝ) (θh : k → ℝ) : k → ℝ :=
  max (1 - steinWeight c V θh) 0 • θh

/-- **Theorem 28.13** (Hansen, p. 898): under the assumptions of Theorem 28.12 (`θ̂ ~ N(θ, V)`,
whitened by any `C` with `C'C = V⁻¹` and `Cθ̂ ~ N(Cθ, I)`, `K ≥ 3`), the positive-part Stein rule
has strictly smaller WMSE than the Stein rule, `wmse θ̃⁺ < wmse θ̃`, for every `c > 0` (in
particular Hansen's `c = K − 2`). Instance of the hypotheses: `theorem_28_12_instance`. -/
theorem theorem_28_13 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n)
    {V C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hC : Cᵀ * C = V⁻¹)
    {θh : Ω → Fin (n + 1) → ℝ} (θ : Fin (n + 1) → ℝ)
    (hlaw : HasLaw (fun ω ↦ C *ᵥ θh ω) (jsGauss (C *ᵥ θ)) P) {c : ℝ} (hc : 0 < c) :
    wmse P (fun ω ↦ steinRulePlus c V (θh ω)) θ V⁻¹ <
      wmse P (fun ω ↦ steinRule c V (θh ω)) θ V⁻¹ := by
  have hquad : ∀ v : Fin (n + 1) → ℝ, v ⬝ᵥ (V⁻¹ *ᵥ v) = jsS (C *ᵥ v) := by
    intro v
    rw [← hC, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [jsS, dotProduct, sq]
  set F : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ ∑ i, ((1 - c / jsS x) * x i - (C *ᵥ θ) i) ^ 2
  set Fp : (Fin (n + 1) → ℝ) → ℝ :=
    fun x ↦ ∑ i, (max (1 - c / jsS x) 0 * x i - (C *ᵥ θ) i) ^ 2
  have hF : (fun ω ↦ (steinRule c V (θh ω) - θ) ⬝ᵥ (V⁻¹ *ᵥ (steinRule c V (θh ω) - θ))) =
      F ∘ fun ω ↦ C *ᵥ θh ω := by
    funext ω
    simp only [Function.comp_apply, F]
    rw [hquad]
    unfold steinRule steinWeight
    rw [hquad (θh ω), mulVec_sub, mulVec_smul]
    simp only [jsS, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hFp : (fun ω ↦ (steinRulePlus c V (θh ω) - θ) ⬝ᵥ
      (V⁻¹ *ᵥ (steinRulePlus c V (θh ω) - θ))) = Fp ∘ fun ω ↦ C *ᵥ θh ω := by
    funext ω
    simp only [Function.comp_apply, Fp]
    rw [hquad]
    unfold steinRulePlus steinWeight
    rw [hquad (θh ω), mulVec_sub, mulVec_smul]
    simp only [jsS, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hS := js_measurable_S (K := n + 1)
  have hFm : AEStronglyMeasurable F (jsGauss (C *ᵥ θ)) := by
    have : Measurable F := Finset.measurable_sum _ fun i _ ↦
      (((measurable_const.sub (measurable_const.div hS)).mul
        (measurable_pi_apply i)).sub measurable_const).pow_const 2
    exact this.aestronglyMeasurable
  have hFpm : AEStronglyMeasurable Fp (jsGauss (C *ᵥ θ)) := by
    have : Measurable Fp := Finset.measurable_sum _ fun i _ ↦
      ((((measurable_const.sub (measurable_const.div hS)).max measurable_const).mul
        (measurable_pi_apply i)).sub measurable_const).pow_const 2
    exact this.aestronglyMeasurable
  rw [wmse, wmse, hF, hFp, hlaw.integral_comp hFm, hlaw.integral_comp hFpm]
  exact pp_std hn (C *ᵥ θ) hc

/-- **Theorem 28.15** (Hansen, p. 901), positive-part form: with a block-diagonal weight the
WMSE is the sum of the blocks' WMSEs (`js_group`); if each block `X_g ~ N(θ_g, I_{K_g})` has
`K_g ≥ 3` and `0 < c_g < 2(K_g − 2)` (Hansen's `c_g = K_g − 2`), the group positive-part
James–Stein estimator `θ̃_g = (1 − c_g/X_g'X_g)₊X_g` dominates the unshrunk estimator. No
independence across blocks is needed. -/
theorem theorem_28_15 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Type*} [Fintype G]
    [Nonempty G] (nG : G → ℕ) (hnG : ∀ g, 2 ≤ nG g) (X : ∀ g, Ω → Fin (nG g + 1) → ℝ)
    (θ : ∀ g, Fin (nG g + 1) → ℝ) (hX : ∀ g, HasLaw (X g) (jsGauss (θ g)) P) (c : G → ℝ)
    (hc0 : ∀ g, 0 < c g) (hc1 : ∀ g, c g < 2 * ((nG g + 1 : ℕ) - 2)) :
    ∑ g, ∫ ω, ∑ i, (max (1 - c g / jsS (X g ω)) 0 * X g ω i - θ g i) ^ 2 ∂P <
      ∑ g, ∫ ω, ∑ i, (X g ω i - θ g i) ^ 2 ∂P := by
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ ↦ ?_
  have hS := js_measurable_S (K := nG g + 1)
  have hm0 : Measurable fun x : Fin (nG g + 1) → ℝ ↦
      ∑ i, (max (1 - c g / jsS x) 0 * x i - θ g i) ^ 2 := Finset.measurable_sum _ fun i _ ↦
    ((((measurable_const.sub (measurable_const.div hS)).max measurable_const).mul
      (measurable_pi_apply i)).sub measurable_const).pow_const 2
  have hm2 : Measurable fun x : Fin (nG g + 1) → ℝ ↦ ∑ i, (x i - θ g i) ^ 2 :=
    Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).sub measurable_const).pow_const 2
  have e0 := (hX g).integral_comp hm0.aestronglyMeasurable
  have e2 := (hX g).integral_comp hm2.aestronglyMeasurable
  simp only [Function.comp_def] at e0 e2
  rw [e0, e2]
  exact (pp_std (hnG g) (θ g) (hc0 g)).trans
    ((theorem_28_12_std (hnG g) (θ g)).1 (c g) (hc0 g) (hc1 g))

end Hansen.ModelSelection
