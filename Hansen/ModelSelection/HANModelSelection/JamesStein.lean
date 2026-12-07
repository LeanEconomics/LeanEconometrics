/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANModelSelection.WMSE
import EMFSamplingDistributions.SteinLemma
import EMFSamplingDistributions.Noncentral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The James–Stein estimator (Hansen, §§28.20, 28.24)

Hansen, *Econometrics* (2022), §28.20, pp. 896–897 (Theorem 28.12, proof deferred to
*Probability and Statistics for Economists*, Theorem 15.3), §28.24, p. 901 (group James–Stein) and
Exercise 28.8 (p. 920).

**Setting.** `X ~ N(θ, I_K)` is the product law `jsGauss θ` of independent `N(θₖ, 1)`
coordinates on `ℝ^K` (`K = n + 1`), the form in which F3 proves Stein's lemma. `S(x) = Σₖxₖ²`
(`jsS`) and `λ = ‖θ‖²`. The general case `θ̂ ~ N(θ, V)` with weight `W = V⁻¹` is reduced to it by
whitening: for any `C` with `C'C = V⁻¹`, `x = Cθ̂ ~ N(Cθ, I)`, `(θ̃ − θ)'V⁻¹(θ̃ − θ) = ‖C(θ̃ − θ)‖²`
and `θ̂'V⁻¹θ̂ = ‖Cθ̂‖²`.

Proved:
* the law of `S(X)` is `χ²_K(λ)` (`js_map_S`, via F3 `gq_coord`, `nc_hasLaw`);
* `E[χ²_K(λ)⁻¹] ≤ E[χ²_K⁻¹] = 1/(K − 2)` for `K ≥ 3` (stochastic monotonicity F3 `nc_mono` and
  the layer-cake formula; `js_lintegral_inv_le`, `js_chisq_inv_mean`), so `1/S(X)` is integrable
  (`js_integrable_invS`) with `0 < E[1/S] ≤ 1/(K − 2)` (`js_invS_pos`, `js_invS_le`);
* Stein's identity for the James–Stein field `g(x) = x/S(x)`:
  `E[(X − θ)'X/S(X)] = (K − 2)E[1/S(X)]` (`js_stein`, from F3 `stein_div`);
* the risk `E‖(1 − c/S)X − θ‖² = K − (2c(K − 2) − c²)E[Q_K⁻¹]`, `Q_K ~ χ²_K(λ)`
  (`js_risk`);
* **Theorem 28.12** for `V = I` (`theorem_28_12_std`) and for general `V` via whitening
  (`theorem_28_12`), with an instance (`theorem_28_12_instance`);
* group James–Stein (§28.24): with a block-diagonal weight the WMSE is the sum of the block
  WMSEs, so the unadjusted group estimator dominates (`js_group`); Theorem 28.15 with the
  positive-part blocks is in `PositivePart`;
* **Exercise 28.8** (Theorem 28.14 for the unadjusted estimator, `V = I`, `r = 0`) is in
  `Restrictions`.
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix NNReal Econometrics.SamplingDistributions Filter
open scoped ENNReal

/-- The law `N(θ, I_K)` as the product of the coordinate laws `N(θₖ, 1)`. -/
noncomputable def jsGauss {K : ℕ} (θ : Fin K → ℝ) : Measure (Fin K → ℝ) :=
  Measure.pi fun k => gaussianReal (θ k) 1

/-- `S(x) = Σₖ xₖ² = x'x`. -/
def jsS {K : ℕ} (x : Fin K → ℝ) : ℝ := ∑ k, x k ^ 2

theorem js_isProb {K : ℕ} (θ : Fin K → ℝ) : IsProbabilityMeasure (jsGauss θ) := by
  unfold jsGauss; infer_instance

theorem js_measurable_S {K : ℕ} : Measurable (jsS (K := K)) := by
  unfold jsS; fun_prop

theorem js_S_nonneg {K : ℕ} (x : Fin K → ℝ) : 0 ≤ jsS x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem js_sq_le_S {K : ℕ} (x : Fin K → ℝ) (i : Fin K) : x i ^ 2 ≤ jsS x :=
  Finset.single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- `N(θ, I)` is the image of the standard Gaussian on `ℝ^K` under `z ↦ θ + z`. -/
theorem js_gauss_eq_map {K : ℕ} (θ : Fin K → ℝ) :
    jsGauss θ = (stdGaussian (EuclideanSpace ℝ (Fin K))).map
      (fun z => θ + WithLp.ofLp z) := by
  obtain ⟨h1, -, -⟩ := gq_coord (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin K))))
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin K) => WithLp.ofLp z :=
    WithLp.measurable_ofLp 2 _
  have e : (fun z : EuclideanSpace ℝ (Fin K) => θ + WithLp.ofLp z) =
      (fun x : Fin K → ℝ => fun k => x k + θ k) ∘ fun z => WithLp.ofLp z := by
    funext z; ext k; simp [add_comm]
  rw [e, ← Measure.map_map (by fun_prop) hm]
  have h1' := h1.map_eq
  simp only [id_eq] at h1'
  rw [h1', Measure.pi_map_pi (fun k => (measurable_add_const (θ k)).aemeasurable)]
  unfold jsGauss
  congr 1; funext k
  rw [gaussianReal_map_add_const, zero_add]

/-- Hansen, Theorem 28.12, p. 896: the law of `S(X) = X'X` for `X ~ N(θ, I_K)` is the
noncentral `χ²_K(λ)`, `λ = θ'θ` (F3 `nc_hasLaw`). -/
theorem js_map_S {K : ℕ} (θ : Fin K → ℝ) :
    (jsGauss θ).map jsS = ncChiSq K (jsS θ) := by
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin K) => θ + WithLp.ofLp z :=
    measurable_const.add (WithLp.measurable_ofLp 2 _)
  rw [js_gauss_eq_map, Measure.map_map js_measurable_S hm]
  have h := (nc_hasLaw (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin K))))
    (WithLp.toLp 2 θ)).map_eq
  simp only [Fintype.card_fin, id_eq] at h
  have e1 : jsS ∘ (fun z : EuclideanSpace ℝ (Fin K) => θ + WithLp.ofLp z) =
      fun z => ‖z + WithLp.toLp 2 θ‖ ^ 2 := by
    funext z
    simp only [Function.comp_apply, jsS, EuclideanSpace.real_norm_sq_eq, PiLp.add_apply,
      Pi.add_apply, add_comm]
  have e2 : ‖WithLp.toLp 2 θ‖ ^ 2 = jsS θ := by
    simp [EuclideanSpace.real_norm_sq_eq, jsS]
  rw [e1, h, e2]

/-- Under a product of nondegenerate Gaussians on `Fin m → ℝ`, `m ≥ 1`, the origin
`{y | Σⱼyⱼ² = 0}` is a null set. -/
theorem js_null_S_zero {m : ℕ} (μ : Fin (m + 1) → ℝ) :
    (Measure.pi fun j : Fin (m + 1) => gaussianReal (μ j) 1) {y | jsS y = 0} = 0 := by
  have hsub : {y : Fin (m + 1) → ℝ | jsS y = 0} ⊆ (fun y => y 0) ⁻¹' {0} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    have := js_sq_le_S y 0
    rw [hy] at this
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  refine measure_mono_null hsub ?_
  have hmp := measurePreserving_eval (fun j : Fin (m + 1) => gaussianReal (μ j) 1) 0
  rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0), hmp.map_eq]
  have := nullSingletonClass_gaussianReal (μ := μ 0) (v := 1) one_ne_zero
  exact measure_singleton 0

/-- `E[χ²_K⁻¹] = 1/(K − 2)` for `K ≥ 3` (F3 `chisq_gamma_rpow_exp` with `p = −1`). -/
theorem js_chisq_inv_mean {K : ℕ} (hK : 2 < K) :
    Integrable (fun x : ℝ => x⁻¹) (chiSq K) ∧ ∫ x, x⁻¹ ∂(chiSq K) = 1 / ((K : ℝ) - 2) := by
  have hK' : (2 : ℝ) < K := by exact_mod_cast hK
  have ha : (0 : ℝ) < (K : ℝ) / 2 := by positivity
  obtain ⟨hi, hv⟩ := chisq_gamma_rpow_exp (a := (K : ℝ) / 2) (r := 1 / 2) (p := -1) (t := 0) ha
    (by norm_num) (by linarith) (by norm_num)
  have hae : (fun x : ℝ => x ^ (-1 : ℝ) * Real.exp (0 * x)) =ᵐ[chiSq K] fun x => x⁻¹ := by
    filter_upwards [chisq_ae_pos K] with x hx
    simp [Real.rpow_neg_one]
  refine ⟨(hi.congr hae), ?_⟩
  rw [← integral_congr_ae hae, show chiSq K = gammaMeasure ((K : ℝ) / 2) (1 / 2) from rfl, hv]
  have hg : Real.Gamma ((K : ℝ) / 2) = ((K : ℝ) / 2 + -1) * Real.Gamma ((K : ℝ) / 2 + -1) := by
    rw [← Real.Gamma_add_one (by linarith)]; ring_nf
  rw [hg]
  have hG : 0 < Real.Gamma ((K : ℝ) / 2 + -1) := Real.Gamma_pos_of_pos (by linarith)
  generalize Real.Gamma ((K : ℝ) / 2 + -1) = G at hG ⊢
  have h2 : (1 / (1 / 2 - 0) : ℝ) = 2 := by norm_num
  rw [h2, Real.rpow_add (by norm_num), Real.rpow_neg_one, Real.div_rpow (by norm_num)
    (by norm_num), Real.one_rpow]
  have hp : (0 : ℝ) < 2 ^ ((K : ℝ) / 2) := by positivity
  generalize (2 : ℝ) ^ ((K : ℝ) / 2) = t at hp ⊢
  have hK2 : (K : ℝ) / 2 + -1 ≠ 0 := by linarith
  have hK3 : (K : ℝ) - 2 ≠ 0 := by linarith
  have hK4 : -2 + (K : ℝ) ≠ 0 := by linarith
  field_simp
  ring_nf
  field_simp
  ring

/-- The noncentral `χ²_K(λ)` law is carried by `[0, ∞)`. -/
theorem js_nc_ae_nonneg (K : ℕ) (lam : ℝ) : ∀ᵐ x ∂(ncChiSq K lam), 0 ≤ x := by
  rw [ncChiSq, ae_map_iff (by fun_prop) measurableSet_Ici]
  exact ae_of_all _ fun z => by positivity

/-- The layer-cake comparison behind `E[χ²_K(λ)⁻¹] ≤ E[χ²_K⁻¹]`: stochastic monotonicity
(F3 `nc_mono`) gives `∫⁻ (x⁻¹)⁺ dχ²_K(λ) ≤ ∫⁻ (x⁻¹)⁺ dχ²_K`. -/
theorem js_lintegral_inv_le {K : ℕ} (hK : 0 < K) {lam : ℝ} (hl : 0 ≤ lam) :
    ∫⁻ x, ENNReal.ofReal x⁻¹ ∂(ncChiSq K lam) ≤ ∫⁻ x, ENNReal.ofReal x⁻¹ ∂(chiSq K) := by
  have := nc_isProbabilityMeasure K lam
  have := chisq_isProbabilityMeasure hK
  set g : ℝ → ℝ := fun x => (max x 0)⁻¹ with hg
  have hgm : Measurable g := (measurable_id.max measurable_const).inv
  have hofr : ∀ x : ℝ, ENNReal.ofReal x⁻¹ = ENNReal.ofReal (g x) := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · rw [hg]; simp only [max_eq_right hx, _root_.inv_zero, ENNReal.ofReal_zero]
      exact ENNReal.ofReal_eq_zero.2 (inv_nonpos.2 hx)
    · rw [hg]; simp only [max_eq_left hx.le]
  have hg0 : ∀ x, 0 ≤ g x := fun x => inv_nonneg.2 (le_max_right _ _)
  simp_rw [hofr]
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hg0) hgm.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hg0) hgm.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have hset : {x | t < g x} ⊆ Set.Iic t⁻¹ := by
    intro x hx
    simp only [Set.mem_ofPred_eq, hg] at hx
    simp only [Set.mem_Iic]
    rcases le_or_gt x 0 with h0 | h0
    · linarith [inv_pos.2 ht]
    · rw [max_eq_left h0.le] at hx
      exact (le_inv_comm₀ ht h0).1 hx.le
  have hcov : Set.Iic t⁻¹ ⊆ {x | t < g x} ∪ (Set.Iic 0 ∪ {t⁻¹}) := by
    intro x hx
    simp only [Set.mem_Iic] at hx
    rcases le_or_gt x 0 with h0 | h0
    · exact Or.inr (Or.inl h0)
    · rcases eq_or_lt_of_le hx with he | hlt
      · exact Or.inr (Or.inr he)
      · left
        simp only [Set.mem_ofPred_eq, hg, max_eq_left h0.le]
        rw [lt_inv_comm₀ ht h0]; exact hlt
  have hnull : chiSq K (Set.Iic 0 ∪ {t⁻¹}) = 0 := by
    refine measure_union_null ?_ (chisq_singleton K _)
    have h := chisq_ae_pos K
    rw [ae_iff] at h
    refine measure_mono_null (fun x hx => ?_) h
    simp only [Set.mem_Iic] at hx
    simp only [Set.mem_ofPred_eq, not_lt]; exact hx
  calc ncChiSq K lam {x | t < g x} ≤ ncChiSq K lam (Set.Iic t⁻¹) := measure_mono hset
    _ ≤ ncChiSq K 0 (Set.Iic t⁻¹) := nc_mono hK hl _
    _ = chiSq K (Set.Iic t⁻¹) := by rw [nc_zero hK]
    _ ≤ chiSq K ({x | t < g x} ∪ (Set.Iic 0 ∪ {t⁻¹})) := measure_mono hcov
    _ ≤ chiSq K {x | t < g x} + chiSq K (Set.Iic 0 ∪ {t⁻¹}) := measure_union_le _ _
    _ = chiSq K {x | t < g x} := by rw [hnull, add_zero]

/-- `E[χ²_K(λ)⁻¹]` is finite and at most `1/(K − 2)` for `K ≥ 3` (the James–Stein improvement is
largest at `λ = 0`, Hansen p. 897). -/
theorem js_nc_inv {K : ℕ} (hK : 2 < K) {lam : ℝ} (hl : 0 ≤ lam) :
    Integrable (fun x : ℝ => x⁻¹) (ncChiSq K lam) ∧
      ∫ x, x⁻¹ ∂(ncChiSq K lam) ≤ 1 / ((K : ℝ) - 2) := by
  have hK0 : 0 < K := by omega
  have := nc_isProbabilityMeasure K lam
  have := chisq_isProbabilityMeasure hK0
  obtain ⟨hci, hcv⟩ := js_chisq_inv_mean hK
  have hnn : 0 ≤ᵐ[ncChiSq K lam] fun x : ℝ => x⁻¹ := by
    filter_upwards [js_nc_ae_nonneg K lam] with x hx using inv_nonneg.2 hx
  have hcnn : 0 ≤ᵐ[chiSq K] fun x : ℝ => x⁻¹ := by
    filter_upwards [chisq_ae_nonneg K] with x hx using inv_nonneg.2 hx
  have hle := js_lintegral_inv_le hK0 hl
  have hfin : ∫⁻ x, ENNReal.ofReal x⁻¹ ∂(chiSq K) < ∞ :=
    (hasFiniteIntegral_iff_ofReal hcnn).1 hci.2
  have hint : Integrable (fun x : ℝ => x⁻¹) (ncChiSq K lam) :=
    ⟨measurable_inv.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2 (lt_of_le_of_lt hle hfin)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn measurable_inv.aestronglyMeasurable, ← hcv,
    integral_eq_lintegral_of_nonneg_ae hcnn measurable_inv.aestronglyMeasurable]
  exact ENNReal.toReal_mono hfin.ne hle

/-- Hansen, Theorem 28.12: for `X ~ N(θ, I_K)`, `K ≥ 3`, `1/S(X)` is integrable and
`E[1/S(X)] = E[Q_K⁻¹] ≤ 1/(K − 2)`, `Q_K ~ χ²_K(λ)`, `λ = θ'θ`. -/
theorem js_integrable_invS {K : ℕ} (hK : 2 < K) (θ : Fin K → ℝ) :
    Integrable (fun x => (jsS x)⁻¹) (jsGauss θ) ∧
      ∫ x, (jsS x)⁻¹ ∂(jsGauss θ) = ∫ q, q⁻¹ ∂(ncChiSq K (jsS θ)) ∧
        ∫ x, (jsS x)⁻¹ ∂(jsGauss θ) ≤ 1 / ((K : ℝ) - 2) := by
  obtain ⟨hi, hb⟩ := js_nc_inv hK (js_S_nonneg θ)
  rw [← js_map_S] at hi hb
  have hS := js_measurable_S (K := K)
  have he : ∫ x, (jsS x)⁻¹ ∂(jsGauss θ) = ∫ q, q⁻¹ ∂((jsGauss θ).map jsS) :=
    (integral_map hS.aemeasurable measurable_inv.aestronglyMeasurable).symm
  refine ⟨(integrable_map_measure measurable_inv.aestronglyMeasurable hS.aemeasurable).1 hi,
    by rw [he, js_map_S], by rw [he]; exact hb⟩

/-- `S(X) > 0` almost surely under `N(θ, I_K)`, `K ≥ 1`. -/
theorem js_S_pos_ae {n : ℕ} (θ : Fin (n + 1) → ℝ) : ∀ᵐ x ∂(jsGauss θ), 0 < jsS x := by
  have h := js_null_S_zero θ
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h
  simp only [Set.mem_ofPred_eq, not_lt] at hx ⊢
  exact le_antisymm hx (js_S_nonneg x)

/-- `E[1/S(X)] > 0` (so the James–Stein improvement is strict). -/
theorem js_invS_pos {n : ℕ} (hn : 2 ≤ n) (θ : Fin (n + 1) → ℝ) :
    0 < ∫ x, (jsS x)⁻¹ ∂(jsGauss θ) := by
  have := js_isProb θ
  have hi := (js_integrable_invS (by omega) θ).1
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => inv_nonneg.2 (js_S_nonneg x))
    hi]
  have hsupp : {x : Fin (n + 1) → ℝ | 0 < jsS x} ⊆ Function.support fun x => (jsS x)⁻¹ := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Function.mem_support, ne_eq, inv_eq_zero]; exact hx.ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsupp)
  have h1 : jsGauss θ {x | 0 < jsS x} = 1 := by
    rw [← prob_compl_eq_zero_iff (measurableSet_lt measurable_const js_measurable_S)]
    have := js_S_pos_ae θ
    rw [ae_iff] at this
    have e : {x : Fin (n + 1) → ℝ | 0 < jsS x}ᶜ = {a | ¬ 0 < jsS a} := rfl
    rw [e]; exact this
  rw [h1]; exact one_pos

/-- `S` after inserting a coordinate: `S(insertNth i s y) = s² + S(y)`. -/
theorem js_S_insertNth {n : ℕ} (i : Fin (n + 1)) (s : ℝ) (y : Fin n → ℝ) :
    jsS (i.insertNth s y) = s ^ 2 + jsS y := by
  unfold jsS
  rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove]

/-- `|xᵢ/S(x)| ≤ 1 + 1/S(x)`. -/
theorem js_abs_div_le {K : ℕ} (x : Fin K → ℝ) (i : Fin K) :
    |x i / jsS x| ≤ 1 + (jsS x)⁻¹ := by
  have hS := js_S_nonneg x
  have hsq := js_sq_le_S x i
  rcases eq_or_lt_of_le hS with h0 | hpos
  · rw [← h0]; simp
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, add_mul, inv_mul_cancel₀ hpos.ne', one_mul]
    rcases le_or_gt |x i| 1 with h1 | h1
    · linarith
    · have : |x i| ≤ x i ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (x i)]
      linarith

/-- `|(S(x) − 2xᵢ²)/S(x)²| ≤ 1/S(x)`. -/
theorem js_abs_dg_le {K : ℕ} (x : Fin K → ℝ) (i : Fin K) :
    |(jsS x - 2 * x i ^ 2) / jsS x ^ 2| ≤ (jsS x)⁻¹ := by
  have hS := js_S_nonneg x
  have hsq := js_sq_le_S x i
  rcases eq_or_lt_of_le hS with h0 | hpos
  · rw [← h0]; simp
  · have hp2 : 0 < jsS x ^ 2 := by positivity
    rw [abs_div, abs_of_pos hp2, div_le_iff₀ hp2]
    have : (jsS x)⁻¹ * jsS x ^ 2 = jsS x := by field_simp
    rw [this, abs_le]
    constructor <;> nlinarith [sq_nonneg (x i)]

/-- The divergence of the James–Stein field: `Σᵢ ∂ᵢ(xᵢ/S) = Σᵢ(S − 2xᵢ²)/S² = (K − 2)/S`. -/
theorem js_div_field {K : ℕ} (x : Fin K → ℝ) :
    ∑ i, (jsS x - 2 * x i ^ 2) / jsS x ^ 2 = ((K : ℝ) - 2) * (jsS x)⁻¹ := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  change ((K : ℝ) * jsS x - 2 * jsS x) / jsS x ^ 2 = _
  rcases eq_or_ne (jsS x) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp

/-- `E[(Xᵢ − θᵢ)²] = 1` under `N(θ, I)`. -/
theorem js_coord_var {K : ℕ} (θ : Fin K → ℝ) (i : Fin K) :
    Integrable (fun x : Fin K → ℝ => (x i - θ i) ^ 2) (jsGauss θ) ∧
      ∫ x, (x i - θ i) ^ 2 ∂(jsGauss θ) = 1 := by
  have hmp := measurePreserving_eval (fun k : Fin K => gaussianReal (θ k) 1) i
  have hm2 : Integrable (fun y : ℝ => (y - θ i) ^ 2) (gaussianReal (θ i) 1) := by
    have h1 := (memLp_id_gaussianReal (μ := θ i) (v := 1) 2)
    exact (h1.sub (memLp_const (θ i))).integrable_sq
  refine ⟨hmp.integrable_comp_of_integrable hm2, ?_⟩
  unfold jsGauss
  have e := integral_map (μ := Measure.pi fun k : Fin K => gaussianReal (θ k) 1)
    (φ := Function.eval i) (f := fun y : ℝ => (y - θ i) ^ 2) (measurable_pi_apply i).aemeasurable
    (by fun_prop)
  rw [hmp.map_eq] at e
  change ∫ x, (Function.eval i x - θ i) ^ 2 ∂(Measure.pi fun k => gaussianReal (θ k) 1) = 1
  rw [← e]
  have hv := variance_fun_id_gaussianReal (μ := θ i) (v := 1)
  rw [variance_eq_integral aemeasurable_id', integral_id_gaussianReal] at hv
  simpa using hv

/-- `xᵢ²/S(x)` is integrable (bounded by one). -/
theorem js_integrable_sq_div {K : ℕ} (θ : Fin K → ℝ) (i : Fin K) :
    Integrable (fun x : Fin K → ℝ => x i ^ 2 / jsS x) (jsGauss θ) := by
  have := js_isProb θ
  refine (integrable_const (1 : ℝ)).mono'
    (((measurable_pi_apply i).pow_const 2).div js_measurable_S).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (js_S_nonneg x))]
  exact div_le_one_of_le₀ (js_sq_le_S x i) (js_S_nonneg x)

/-- Stein's identity for the James–Stein field `g(x) = x/S(x)` (F3 `stein_div`): for
`X ~ N(θ, I_K)`, `K ≥ 3`, `E[(X − θ)'X/S(X)] = (K − 2)E[1/S(X)]`. -/
theorem js_stein {n : ℕ} (hn : 2 ≤ n) (θ : Fin (n + 1) → ℝ) :
    ∫ x, ∑ i, (x i - θ i) * (x i / jsS x) ∂(jsGauss θ) =
      ((n + 1 : ℕ) - 2 : ℝ) * ∫ x, (jsS x)⁻¹ ∂(jsGauss θ) := by
  have hK : 2 < n + 1 := by omega
  obtain ⟨hinv, -, -⟩ := js_integrable_invS hK θ
  have := js_isProb θ
  have hb : Integrable (fun x => 1 + (jsS x)⁻¹) (jsGauss θ) := (integrable_const 1).add hinv
  have h3 : ∀ i, Integrable (fun x : Fin (n + 1) → ℝ => x i / jsS x) (jsGauss θ) := fun i =>
    hb.mono' ((measurable_pi_apply i).div js_measurable_S).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact js_abs_div_le x i)
  have h1 : ∀ i, Integrable (fun x : Fin (n + 1) → ℝ => (x i - θ i) * (x i / jsS x))
      (jsGauss θ) := fun i => by
    refine ((js_integrable_sq_div θ i).sub ((h3 i).const_mul (θ i))).congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have h2 : ∀ i, Integrable (fun x : Fin (n + 1) → ℝ => (jsS x - 2 * x i ^ 2) / jsS x ^ 2)
      (jsGauss θ) := fun i =>
    hinv.mono' ((js_measurable_S.sub (((measurable_pi_apply i).pow_const 2).const_mul 2)).div
      (js_measurable_S.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact js_abs_dg_le x i)
  have hd : ∀ i : Fin (n + 1), ∀ᵐ y ∂(Measure.pi fun j : Fin n =>
      gaussianReal (θ (i.succAbove j)) 1), ∀ t, HasDerivAt
        (fun s => (i.insertNth s y : Fin (n + 1) → ℝ) i / jsS (i.insertNth s y))
        ((jsS (i.insertNth t y) - 2 * (i.insertNth t y : Fin (n + 1) → ℝ) i ^ 2) /
          jsS (i.insertNth t y) ^ 2) t := by
    intro i
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    subst hm
    have h0 := js_null_S_zero (fun j : Fin (m + 1) => θ (i.succAbove j))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy t
    have ha : 0 < jsS y := lt_of_le_of_ne (js_S_nonneg y) (Ne.symm hy)
    simp only [Fin.insertNth_apply_same, js_S_insertNth]
    have hne : t ^ 2 + jsS y ≠ 0 := by positivity
    have hder : HasDerivAt (fun s => s / (s ^ 2 + jsS y))
        ((t ^ 2 + jsS y - 2 * t ^ 2) / (t ^ 2 + jsS y) ^ 2) t := by
      have h := (hasDerivAt_id' t).div ((hasDerivAt_pow 2 t).add_const (jsS y)) hne
      refine h.congr_deriv ?_
      push_cast; ring
    exact hder
  have hst := stein_div θ (v := 1) one_ne_zero hd h1 h2 h3
  unfold jsGauss at *
  rw [hst]
  simp_rw [js_div_field]
  rw [integral_const_mul]
  simp

/-- The James–Stein risk (Hansen, Theorem 28.12; *P&S* Theorem 15.3): for `X ~ N(θ, I_K)`,
`K ≥ 3`, and any `c`, `E‖(1 − c/S(X))X − θ‖² = K − (2c(K − 2) − c²)E[1/S(X)]`, and
`E‖X − θ‖² = K`. -/
theorem js_risk {n : ℕ} (hn : 2 ≤ n) (θ : Fin (n + 1) → ℝ) (c : ℝ) :
    ∫ x, ∑ i, (x i - θ i) ^ 2 ∂(jsGauss θ) = (n + 1 : ℕ) ∧
    ∫ x, ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2 ∂(jsGauss θ) =
      (n + 1 : ℕ) - (2 * c * ((n + 1 : ℕ) - 2) - c ^ 2) * ∫ x, (jsS x)⁻¹ ∂(jsGauss θ) := by
  have hK : 2 < n + 1 := by omega
  obtain ⟨hinv, -, -⟩ := js_integrable_invS hK θ
  have := js_isProb θ
  have hA : Integrable (fun x : Fin (n + 1) → ℝ => ∑ i, (x i - θ i) ^ 2) (jsGauss θ) :=
    integrable_finsetSum _ fun i _ => (js_coord_var θ i).1
  have hAv : ∫ x, ∑ i, (x i - θ i) ^ 2 ∂(jsGauss θ) = (n + 1 : ℕ) := by
    rw [integral_finsetSum _ fun i _ => (js_coord_var θ i).1]
    simp [(js_coord_var θ _).2]
  have h3 : ∀ i, Integrable (fun x : Fin (n + 1) → ℝ => x i / jsS x) (jsGauss θ) := fun i =>
    ((integrable_const 1).add hinv).mono'
      ((measurable_pi_apply i).div js_measurable_S).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact js_abs_div_le x i)
  have hB : Integrable (fun x : Fin (n + 1) → ℝ => ∑ i, (x i - θ i) * (x i / jsS x))
      (jsGauss θ) := integrable_finsetSum _ fun i _ => by
    refine ((js_integrable_sq_div θ i).sub ((h3 i).const_mul (θ i))).congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hpt : ∀ x : Fin (n + 1) → ℝ, ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2 =
      ∑ i, (x i - θ i) ^ 2 - 2 * c * ∑ i, (x i - θ i) * (x i / jsS x) +
        c ^ 2 * (jsS x)⁻¹ := by
    intro x
    have hq : ∑ i, (x i / jsS x) ^ 2 = (jsS x)⁻¹ := by
      simp_rw [div_pow]
      rw [← Finset.sum_div]
      change jsS x / jsS x ^ 2 = _
      rcases eq_or_ne (jsS x) 0 with h0 | h0
      · rw [h0]; simp
      · field_simp
    have e : ∀ i, ((1 - c / jsS x) * x i - θ i) ^ 2 =
        (x i - θ i) ^ 2 - 2 * c * ((x i - θ i) * (x i / jsS x)) + c ^ 2 * (x i / jsS x) ^ 2 :=
      fun i => by ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq]
  simp_rw [hpt]
  have i1 : Integrable (fun x : Fin (n + 1) → ℝ => ∑ i, (x i - θ i) ^ 2 -
      2 * c * ∑ i, (x i - θ i) * (x i / jsS x)) (jsGauss θ) := hA.sub (hB.const_mul _)
  refine ⟨hAv, ?_⟩
  rw [integral_add i1 (hinv.const_mul _), integral_sub hA (hB.const_mul _), integral_const_mul,
    integral_const_mul, hAv, js_stein hn θ]
  ring

/-- **Theorem 28.12** (Hansen, p. 896), standardised (`V = I`): for `X ~ N(θ, I_K)`, `K > 2`,
and the Stein rule `θ̃ = (1 − c/X'X)X`:
1. if `0 < c < 2(K − 2)` then `E‖θ̃ − θ‖² < E‖X − θ‖² = K`;
2. the risk is minimised at `c = K − 2`, where it equals `K − (K − 2)²E[Q_K⁻¹]`,
   `Q_K ~ χ²_K(λ)`, `λ = θ'θ`. -/
theorem theorem_28_12_std {n : ℕ} (hn : 2 ≤ n) (θ : Fin (n + 1) → ℝ) :
    (∀ c : ℝ, 0 < c → c < 2 * ((n + 1 : ℕ) - 2) →
      ∫ x, ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2 ∂(jsGauss θ) <
        ∫ x, ∑ i, (x i - θ i) ^ 2 ∂(jsGauss θ)) ∧
    (∀ c : ℝ, ∫ x, ∑ i, ((1 - ((n + 1 : ℕ) - 2) / jsS x) * x i - θ i) ^ 2 ∂(jsGauss θ) ≤
      ∫ x, ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2 ∂(jsGauss θ)) ∧
    ∫ x, ∑ i, ((1 - ((n + 1 : ℕ) - 2) / jsS x) * x i - θ i) ^ 2 ∂(jsGauss θ) =
      (n + 1 : ℕ) - (((n + 1 : ℕ) : ℝ) - 2) ^ 2 * ∫ q, q⁻¹ ∂(ncChiSq (n + 1) (jsS θ)) := by
  have hpos := js_invS_pos hn θ
  have hE := (js_integrable_invS (by omega) θ).2.1
  set E := ∫ x, (jsS x)⁻¹ ∂(jsGauss θ)
  refine ⟨fun c hc0 hc1 => ?_, fun c => ?_, ?_⟩
  · rw [(js_risk hn θ c).2, (js_risk hn θ c).1]
    have : 0 < (2 * c * (((n + 1 : ℕ) : ℝ) - 2) - c ^ 2) * E := by
      apply mul_pos _ hpos; nlinarith
    linarith
  · rw [(js_risk hn θ _).2, (js_risk hn θ c).2]
    nlinarith [sq_nonneg (c - (((n + 1 : ℕ) : ℝ) - 2)), hpos.le,
      mul_nonneg (sq_nonneg (c - (((n + 1 : ℕ) : ℝ) - 2))) hpos.le]
  · rw [(js_risk hn θ _).2, ← hE]; ring

/-- **Theorem 28.12** (Hansen, p. 896) for `θ̂ ~ N(θ, V)` with `W = V⁻¹`: let `C` be any matrix
with `C'C = V⁻¹` (e.g. `V^{−1/2}`) such that the whitened estimator `Cθ̂` has law `N(Cθ, I)`.
Then the Stein rule `θ̃ = (1 − c/θ̂'V⁻¹θ̂)θ̂` (`steinRule`, (28.25)) has
`wmse θ̃ = K − (2c(K − 2) − c²)E[Q_K⁻¹]`, `Q_K ~ χ²_K(λ)`, `λ = θ'V⁻¹θ`; hence (1)
`wmse θ̃ < K = wmse θ̂` for `0 < c < 2(K − 2)` and (2) the minimum is at `c = K − 2`. -/
theorem theorem_28_12 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n)
    {V C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hC : Cᵀ * C = V⁻¹)
    {θh : Ω → Fin (n + 1) → ℝ} (θ : Fin (n + 1) → ℝ)
    (hlaw : HasLaw (fun ω => C *ᵥ θh ω) (jsGauss (C *ᵥ θ)) P) (c : ℝ) :
    wmse P (fun ω => steinRule c V (θh ω)) θ V⁻¹ =
      (n + 1 : ℕ) - (2 * c * ((n + 1 : ℕ) - 2) - c ^ 2) *
        ∫ q, q⁻¹ ∂(ncChiSq (n + 1) (wmseLam V θ)) ∧
    wmse P θh θ V⁻¹ = (n + 1 : ℕ) := by
  have hquad : ∀ v : Fin (n + 1) → ℝ, v ⬝ᵥ (V⁻¹ *ᵥ v) = jsS (C *ᵥ v) := by
    intro v
    rw [← hC, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [jsS, dotProduct, sq]
  have hlam : wmseLam V θ = jsS (C *ᵥ θ) := hquad θ
  set F : (Fin (n + 1) → ℝ) → ℝ := fun x => ∑ i, ((1 - c / jsS x) * x i - (C *ᵥ θ) i) ^ 2
  set F0 : (Fin (n + 1) → ℝ) → ℝ := fun x => ∑ i, (x i - (C *ᵥ θ) i) ^ 2
  have hF : (fun ω => (steinRule c V (θh ω) - θ) ⬝ᵥ (V⁻¹ *ᵥ (steinRule c V (θh ω) - θ))) =
      F ∘ fun ω => C *ᵥ θh ω := by
    funext ω
    simp only [Function.comp_apply, F]
    rw [hquad]
    unfold steinRule steinWeight
    rw [hquad (θh ω), mulVec_sub, mulVec_smul]
    simp only [jsS, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hF0 : (fun ω => (θh ω - θ) ⬝ᵥ (V⁻¹ *ᵥ (θh ω - θ))) = F0 ∘ fun ω => C *ᵥ θh ω := by
    funext ω
    simp only [Function.comp_apply, F0]
    rw [hquad, mulVec_sub]
    simp only [jsS, Pi.sub_apply]
  have hFm : AEStronglyMeasurable F (jsGauss (C *ᵥ θ)) := by
    have : Measurable F := Finset.measurable_sum _ fun i _ =>
      (((measurable_const.sub (measurable_const.div js_measurable_S)).mul
        (measurable_pi_apply i)).sub measurable_const).pow_const 2
    exact this.aestronglyMeasurable
  have hF0m : AEStronglyMeasurable F0 (jsGauss (C *ᵥ θ)) := by
    have : Measurable F0 := Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).sub measurable_const).pow_const 2
    exact this.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · rw [wmse, hF, hlaw.integral_comp hFm, (js_risk hn (C *ᵥ θ) c).2,
      (js_integrable_invS (by omega) (C *ᵥ θ)).2.1, hlam]
  · rw [wmse, hF0, hlaw.integral_comp hF0m, (js_risk hn (C *ᵥ θ) c).1]

/-- Non-vacuity of `theorem_28_12`: `θ̂ = X ~ N(θ, I_K)` itself, `V = C = I`. -/
theorem theorem_28_12_instance {n : ℕ} (θ : Fin (n + 1) → ℝ) :
    HasLaw (fun x : Fin (n + 1) → ℝ => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x)
      (jsGauss ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ θ)) (jsGauss θ) ∧
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ * 1 =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)⁻¹ := by
  simp only [one_mulVec, transpose_one, Matrix.one_mul, inv_one]
  exact ⟨HasLaw.id, trivial⟩

/-- Hansen, §28.24, p. 901 (the decomposition behind Theorem 28.15): with a block-diagonal weight
the WMSE is the sum of the blocks' WMSEs, and each block `X_g ~ N(θ_g, I_{K_g})`, `K_g ≥ 3`
(no independence across blocks is needed), so the blockwise Stein rule with
`0 < c_g < 2(K_g − 2)` dominates the unshrunk estimator. -/
theorem js_group {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Type*} [Fintype G]
    [Nonempty G] (nG : G → ℕ) (hnG : ∀ g, 2 ≤ nG g) (X : ∀ g, Ω → Fin (nG g + 1) → ℝ)
    (θ : ∀ g, Fin (nG g + 1) → ℝ) (hX : ∀ g, HasLaw (X g) (jsGauss (θ g)) P) (c : G → ℝ)
    (hc0 : ∀ g, 0 < c g) (hc1 : ∀ g, c g < 2 * ((nG g + 1 : ℕ) - 2)) :
    ∑ g, ∫ ω, ∑ i, ((1 - c g / jsS (X g ω)) * X g ω i - θ g i) ^ 2 ∂P <
      ∑ g, ∫ ω, ∑ i, (X g ω i - θ g i) ^ 2 ∂P := by
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ => ?_
  have hm1 : Measurable fun x : Fin (nG g + 1) → ℝ =>
      ∑ i, ((1 - c g / jsS x) * x i - θ g i) ^ 2 := Finset.measurable_sum _ fun i _ =>
    (((measurable_const.sub (measurable_const.div js_measurable_S)).mul
      (measurable_pi_apply i)).sub measurable_const).pow_const 2
  have hm2 : Measurable fun x : Fin (nG g + 1) → ℝ => ∑ i, (x i - θ g i) ^ 2 :=
    Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).sub measurable_const).pow_const 2
  have e1 := (hX g).integral_comp hm1.aestronglyMeasurable
  have e2 := (hX g).integral_comp hm2.aestronglyMeasurable
  simp only [Function.comp_def] at e1 e2
  rw [e1, e2]
  exact (theorem_28_12_std (hnG g) (θ g)).1 (c g) (hc0 g) (hc1 g)

end Hansen.ModelSelection
