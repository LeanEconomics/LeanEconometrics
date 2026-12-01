/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Moments.Variance


/-!
# The chi-squared law

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §5.3, pp. 140–141, and
Hayashi, *Econometrics* (2000), §1.4, pp. 33–42. The chi-squared law with `k` degrees of freedom
is the gamma law `χ²_k = Γ(k/2, 1/2)` (`chiSq`), built on Mathlib's `gammaMeasure`.

Proved:
* laws are determined by moment generating functions that are finite on an interval around `0`
  (`chisq_ext_of_mgf`, `chisq_hasLaw_of_mgf`; Mathlib requires agreement on all of `ℝ`);
* integrals against the gamma law, its mixed moments `E[X^p e^(tX)]` and moment generating
  function `(r/(r − t))ᵃ` (`chisq_integral_gammaMeasure`, `chisq_gamma_rpow_exp`,
  `chisq_mgf_gammaMeasure`), its mean `a/r` and variance `a/r²` (`chisq_gamma_mean_variance`);
* additivity of independent gamma laws with a common rate (`chisq_gamma_add`) and of independent
  chi-squares (`chisq_add`);
* `Z² ~ χ²₁` for `Z ~ N(0, 1)` (`chisq_sq_gaussian`) and `∑_{i∈s} Zᵢ² ~ χ²_{|s|}` for independent
  standard normals (`chisq_hasLaw_sum_sq`), the definition of `χ²` in both books;
* the mean `k` and variance `2k` of `χ²_k` (Hansen, Exercise 5.1; `chisq_mean_variance`), its
  support `[0, ∞)` and absolute continuity.

Departure: with Mathlib's convention `Γ(0) = 0`, `gammaMeasure 0 r` is the zero measure, so
`chiSq 0` is not the point mass at `0`; every result assumes `k ≥ 1`.
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory

/-- Two finite measures on `ℝ` whose moment generating functions are finite and agree on an
open interval `(-δ, δ)` around `0` are equal. -/
theorem chisq_ext_of_mgf {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : ℝ}
    (hδ : 0 < δ) (hμ : ∀ t ∈ Set.Ioo (-δ) δ, Integrable (fun x ↦ Real.exp (t * x)) μ)
    (hν : ∀ t ∈ Set.Ioo (-δ) δ, Integrable (fun x ↦ Real.exp (t * x)) ν)
    (h : ∀ t ∈ Set.Ioo (-δ) δ, mgf id μ t = mgf id ν t) : μ = ν := by
  set S : Set ℂ := {z | z.re ∈ Set.Ioo (-δ) δ}
  have hSμ : S ⊆ {z | z.re ∈ interior (integrableExpSet id μ)} := fun z hz ↦
    interior_mono (fun t ht ↦ hμ t ht) (by rw [isOpen_Ioo.interior_eq]; exact hz)
  have hSν : S ⊆ {z | z.re ∈ interior (integrableExpSet id ν)} := fun z hz ↦
    interior_mono (fun t ht ↦ hν t ht) (by rw [isOpen_Ioo.interior_eq]; exact hz)
  have hconv : Convex ℝ S := (convex_Ioo (-δ) δ).linear_preimage Complex.reLm
  have heq : Set.EqOn (complexMGF id μ) (complexMGF id ν) S := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_complexMGF.mono hSμ) (analyticOnNhd_complexMGF.mono hSν)
      hconv.isPreconnected (z₀ := 0) (by simp [S, hδ]) ?_
    have h_real : ∃ᶠ (x : ℝ) in nhdsWithin 0 {0}ᶜ,
        complexMGF id μ x = complexMGF id ν x := by
      have hmem : Set.Ioo (-δ) δ ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
        mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) hδ)
      refine Filter.Frequently.mono ?_ (fun y hy ↦ ?_) (p := fun y ↦ y ∈ Set.Ioo (-δ) δ)
      · exact (Filter.Eventually.frequently hmem)
      · rw [complexMGF_ofReal, complexMGF_ofReal, h y hy]
    rw [Filter.frequently_iff_seq_forall] at h_real ⊢
    obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
    refine ⟨fun n ↦ xs n, ?_, fun n ↦ ?_⟩
    · rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
      constructor
      · have := (Complex.continuous_ofReal.tendsto 0).comp hx_tendsto.1
        simpa [Function.comp_def] using this
      · simpa using hx_tendsto.2
    · simp [hx_eq]
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact heq (by simp [S, hδ])

/-- Integrals against the gamma law `Γ(a, r)` (shape `a`, rate `r`) are integrals over `(0, ∞)`
against its density `rᵃ/Γ(a) · x^(a−1) e^(−rx)`. -/
theorem chisq_integral_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (g : ℝ → ℝ) :
    ∫ x, g x ∂(gammaMeasure a r) =
      ∫ x in Set.Ioi 0, r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) * g x := by
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul
    (show Measurable (gammaPDF a r) from (measurable_gammaPDFReal a r).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ici 0) (fun x hx ↦ by
    simp [gammaPDFReal, show ¬ (0 ≤ x) from hx]), ← integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ici fun x (hx : 0 ≤ x) ↦ ?_
  simp [gammaPDFReal, hx]

/-- Integrability against the gamma law is integrability on `(0, ∞)` against its density. -/
theorem chisq_integrable_gammaMeasure_iff {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (g : ℝ → ℝ) :
    Integrable g (gammaMeasure a r) ↔ IntegrableOn
      (fun x ↦ r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) * g x) (Set.Ioi 0) := by
  rw [gammaMeasure, integrable_withDensity_iff_integrable_smul'
    (show Measurable (gammaPDF a r) from (measurable_gammaPDFReal a r).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]
  rw [← integrableOn_iff_integrable_of_support_subset (s := Set.Ici 0) (fun x hx ↦ by
    by_contra h; exact hx (by simp [gammaPDFReal, show ¬ (0 ≤ x) from h])),
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  simp [gammaPDFReal, hx.le]

/-- The mixed moments `E[X^p e^(tX)]` of the gamma law `Γ(a, r)` for `t < r` and `a + p > 0`:
`rᵃ/Γ(a) · Γ(a + p)/(r − t)^(a+p)`, together with integrability. -/
theorem chisq_gamma_rpow_exp {a r p t : ℝ} (ha : 0 < a) (hr : 0 < r) (hp : 0 < a + p)
    (ht : t < r) :
    Integrable (fun x ↦ x ^ p * Real.exp (t * x)) (gammaMeasure a r) ∧
      ∫ x, x ^ p * Real.exp (t * x) ∂(gammaMeasure a r) =
        r ^ a / Real.Gamma a * ((1 / (r - t)) ^ (a + p) * Real.Gamma (a + p)) := by
  have hrt : 0 < r - t := by linarith
  have hfun : Set.EqOn
      (fun x ↦ r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) *
        (x ^ p * Real.exp (t * x)))
      (fun x ↦ r ^ a / Real.Gamma a * (x ^ (a + p - 1) * Real.exp (-((r - t) * x))))
      (Set.Ioi 0) := by
    intro x (hx : 0 < x)
    have h1 : x ^ (a + p - 1) = x ^ (a - 1) * x ^ p := by
      rw [← Real.rpow_add hx]; ring_nf
    have h2 : Real.exp (-((r - t) * x)) = Real.exp (-(r * x)) * Real.exp (t * x) := by
      rw [← Real.exp_add]; ring_nf
    simp only [h1, h2]; ring
  have hI := Real.integral_rpow_mul_exp_neg_mul_Ioi hp hrt
  have hint : IntegrableOn (fun x ↦ x ^ (a + p - 1) * Real.exp (-((r - t) * x))) (Set.Ioi 0) :=
    Integrable.of_integral_ne_zero (by
      rw [hI]; exact (mul_pos (by positivity) (Real.Gamma_pos_of_pos hp)).ne')
  refine ⟨?_, ?_⟩
  · rw [chisq_integrable_gammaMeasure_iff ha hr, integrableOn_congr_fun hfun measurableSet_Ioi]
    exact hint.const_mul _
  · rw [chisq_integral_gammaMeasure ha hr, setIntegral_congr_fun measurableSet_Ioi hfun,
      integral_const_mul, hI]

/-- The moment generating function of the gamma law: `E e^(tX) = (r/(r − t))ᵃ` for `t < r`. -/
theorem chisq_mgf_gammaMeasure {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : t < r) :
    Integrable (fun x ↦ Real.exp (t * x)) (gammaMeasure a r) ∧
      mgf id (gammaMeasure a r) t = (r / (r - t)) ^ a := by
  have h := chisq_gamma_rpow_exp (p := 0) ha hr (by simpa using ha) ht
  simp only [Real.rpow_zero, one_mul, add_zero] at h
  refine ⟨h.1, ?_⟩
  have hrt : 0 < r - t := by linarith
  rw [mgf]; simp only [id_eq]; rw [h.2]
  have hG := (Real.Gamma_pos_of_pos ha).ne'
  rw [Real.div_rpow hr.le hrt.le, one_div, Real.inv_rpow hrt.le]
  field_simp

/-- If a random variable `S` on a probability space has a moment generating function that agrees
with that of a finite measure `ν` on `(-δ, δ)` where the latter is finite and positive, then `S`
has law `ν`. -/
theorem chisq_hasLaw_of_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hS : AEMeasurable S P) {ν : Measure ℝ}
    [IsFiniteMeasure ν] {δ : ℝ} (hδ : 0 < δ)
    (hν : ∀ t ∈ Set.Ioo (-δ) δ, Integrable (fun x ↦ Real.exp (t * x)) ν)
    (hpos : ∀ t ∈ Set.Ioo (-δ) δ, 0 < mgf id ν t)
    (h : ∀ t ∈ Set.Ioo (-δ) δ, mgf S P t = mgf id ν t) : HasLaw S ν P := by
  refine ⟨hS, chisq_ext_of_mgf hδ (fun t ht ↦ ?_) hν (fun t ht ↦ ?_)⟩
  · rw [integrable_map_measure (by fun_prop) hS]
    by_contra hni
    have h0 := mgf_undef hni
    rw [h t ht] at h0
    exact (hpos t ht).ne' h0
  · rw [mgf_id_map hS, h t ht]

/-- The moment generating function of `Z²` for `Z ~ N(0, 1)`: `E e^(tZ²) = (1/2 / (1/2 − t))^(1/2)`
`= (1 − 2t)^(−1/2)` for `t < 1/2`. -/
theorem chisq_mgf_sq_gaussian {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x ↦ Real.exp (t * x ^ 2)) (gaussianReal 0 1) ∧
      ∫ x, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) = (1 / 2 / (1 / 2 - t)) ^ (1 / 2 : ℝ) := by
  have hb : 0 < 1 / 2 - t := by linarith
  have hval : ∫ x, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) =
      (1 / 2 / (1 / 2 - t)) ^ (1 / 2 : ℝ) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hfun : (fun x ↦ gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2)) =
        fun x ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
      funext x
      rw [gaussianPDFReal_def, smul_eq_mul, mul_assoc, ← Real.exp_add]
      congr 2
      · simp
      · simp only [NNReal.coe_one, sub_zero]; ring
    rw [hfun, integral_const_mul, integral_gaussian, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  refine ⟨Integrable.of_integral_ne_zero ?_, hval⟩
  rw [hval]
  exact (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- The chi-squared law with `k` degrees of freedom, `χ²_k = Γ(k/2, 1/2)` (shape `k/2`,
rate `1/2`). For `k = 0` this is the zero measure (Mathlib's `Γ(0) = 0`), so every statement
below assumes `0 < k`. -/
noncomputable def chiSq (k : ℕ) : Measure ℝ := gammaMeasure ((k : ℝ) / 2) (1 / 2)

/-- `χ²_k` is s-finite (a density against Lebesgue measure), for every `k`. -/
theorem chisq_sFinite (k : ℕ) : SFinite (chiSq k) := by
  rw [chiSq, gammaMeasure]; infer_instance

/-- `χ²_k` is a probability measure for `k ≥ 1`. -/
theorem chisq_isProbabilityMeasure {k : ℕ} (hk : 0 < k) : IsProbabilityMeasure (chiSq k) :=
  isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)

/-- The moment generating function of `χ²_k`: `(1 − 2t)^(−k/2)` for `t < 1/2`, written
`(1/2 / (1/2 − t))^(k/2)`. -/
theorem chisq_mgf {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x ↦ Real.exp (t * x)) (chiSq k) ∧
      mgf id (chiSq k) t = (1 / 2 / (1 / 2 - t)) ^ ((k : ℝ) / 2) :=
  chisq_mgf_gammaMeasure (by positivity) (by norm_num) ht

/-- The additivity of gamma laws with a common rate: if `X ~ Γ(a, r)` and `Y ~ Γ(b, r)` are
independent then `X + Y ~ Γ(a + b, r)`. -/
theorem chisq_gamma_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) {X Y : Ω → ℝ} (hX : HasLaw X (gammaMeasure a r) P)
    (hY : HasLaw Y (gammaMeasure b r) P) (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ X ω + Y ω) (gammaMeasure (a + b) r) P := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have := isProbabilityMeasure_gammaMeasure (add_pos ha hb) hr
  have := hX.isProbabilityMeasure
  refine chisq_hasLaw_of_mgf (by fun_prop) hr
    (fun t ht ↦ (chisq_mgf_gammaMeasure (add_pos ha hb) hr ht.2).1) (fun t ht ↦ ?_)
    (fun t ht ↦ ?_)
  · rw [(chisq_mgf_gammaMeasure (add_pos ha hb) hr ht.2).2]
    exact Real.rpow_pos_of_pos (div_pos hr (by linarith [ht.2])) _
  · have hm : ∀ {c : ℝ} {W : Ω → ℝ}, 0 < c → HasLaw W (gammaMeasure c r) P →
        mgf W P t = (r / (r - t)) ^ c := fun hc hW ↦ by
      rw [← mgf_id_map hW.aemeasurable, hW.map_eq, (chisq_mgf_gammaMeasure hc hr ht.2).2]
    have hadd : (fun ω ↦ X ω + Y ω) = X + Y := rfl
    rw [hadd, hXY.mgf_add' hX.aemeasurable.aestronglyMeasurable
      hY.aemeasurable.aestronglyMeasurable, hm ha hX, hm hb hY,
      (chisq_mgf_gammaMeasure (add_pos ha hb) hr ht.2).2,
      Real.rpow_add (div_pos hr (by linarith [ht.2]))]

/-- The additivity of independent chi-squares: `χ²_m + χ²_n = χ²_{m+n}` for independent
summands. -/
theorem chisq_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) {X Y : Ω → ℝ} (hX : HasLaw X (chiSq m) P) (hY : HasLaw Y (chiSq n) P)
    (hXY : IndepFun X Y P) : HasLaw (fun ω ↦ X ω + Y ω) (chiSq (m + n)) P := by
  have h := chisq_gamma_add (a := (m : ℝ) / 2) (b := (n : ℝ) / 2) (r := 1 / 2) (by positivity)
    (by positivity) (by norm_num) hX hY hXY
  rw [chiSq, Nat.cast_add, add_div]
  exact h

/-- **Hansen, Theorem 5.3.4 for `k = 1`** (p. 141): if `Z ~ N(0, 1)` then `Z² ~ χ²₁`. -/
theorem chisq_sq_gaussian : HasLaw (fun x ↦ x ^ 2) (chiSq 1) (gaussianReal 0 1) := by
  have := chisq_isProbabilityMeasure (k := 1) one_pos
  refine chisq_hasLaw_of_mgf (by fun_prop) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun t ht ↦ (chisq_mgf one_pos ht.2).1) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [(chisq_mgf one_pos ht.2).2]
    exact Real.rpow_pos_of_pos (div_pos (by norm_num) (by linarith [ht.2])) _
  · rw [(chisq_mgf one_pos ht.2).2, mgf, (chisq_mgf_sq_gaussian ht.2).2]
    norm_num

/-- The sum of squares of independent standard normals: if `Zᵢ ~ N(0, 1)` (`i ∈ ι`) are
independent then `∑_{i ∈ s} Zᵢ² ~ χ²_{|s|}` for every nonempty finite `s`. This is the defining
property of `χ²` used in Hansen, Theorem 5.3.4 (p. 141) and Hayashi, §1.4 (p. 36). -/
theorem chisq_hasLaw_sum_sq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι)
    (hs : s.Nonempty) {Z : ι → Ω → ℝ} (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (hind : iIndepFun Z P) : HasLaw (fun ω ↦ ∑ i ∈ s, Z i ω ^ 2) (chiSq s.card) P := by
  have hk : 0 < s.card := hs.card_pos
  have := chisq_isProbabilityMeasure hk
  have := hind.isProbabilityMeasure
  have hY : iIndepFun (fun i ω ↦ Z i ω ^ 2) P :=
    hind.comp (fun _ x ↦ x ^ 2) (fun _ ↦ by fun_prop)
  refine chisq_hasLaw_of_mgf (Finset.aemeasurable_fun_sum _ fun i _ ↦
      ((hZ i).aemeasurable.pow_const 2)) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun t ht ↦ (chisq_mgf hk ht.2).1) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [(chisq_mgf hk ht.2).2]
    exact Real.rpow_pos_of_pos (div_pos (by norm_num) (by linarith [ht.2])) _
  · have hsum : (fun ω ↦ ∑ i ∈ s, Z i ω ^ 2) = ∑ i ∈ s, fun ω ↦ Z i ω ^ 2 := by
      funext ω; simp
    have hone : ∀ i, mgf (fun ω ↦ Z i ω ^ 2) P t = (1 / 2 / (1 / 2 - t)) ^ (1 / 2 : ℝ) :=
      fun i ↦ by
        rw [mgf, ← (chisq_mgf_sq_gaussian ht.2).2]
        exact (hZ i).integral_comp (f := fun x ↦ Real.exp (t * x ^ 2)) (by fun_prop)
    rw [hsum, hY.mgf_sum₀ (fun i ↦ (hZ i).aemeasurable.pow_const 2), Finset.prod_congr rfl
      (fun i _ ↦ hone i), Finset.prod_const, (chisq_mgf hk ht.2).2, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_pos (by norm_num) (by linarith [ht.2])).le]
    ring_nf

/-- The first two moments of the gamma law `Γ(a, r)`: `E X = a/r` and `E X² = a(a + 1)/r²`,
with integrability. -/
theorem chisq_gamma_moments {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable id (gammaMeasure a r) ∧ Integrable (fun x ↦ x ^ 2) (gammaMeasure a r) ∧
      ∫ x, x ∂(gammaMeasure a r) = a / r ∧
      ∫ x, x ^ 2 ∂(gammaMeasure a r) = a * (a + 1) / r ^ 2 := by
  have h1 := chisq_gamma_rpow_exp (p := 1) (t := 0) ha hr (by linarith) hr
  have h2 := chisq_gamma_rpow_exp (p := 2) (t := 0) ha hr (by linarith) hr
  simp only [zero_mul, Real.exp_zero, mul_one, Real.rpow_one, sub_zero] at h1 h2
  have e2 : (fun x : ℝ ↦ x ^ (2 : ℝ)) = fun x ↦ x ^ 2 := by
    funext x; exact_mod_cast Real.rpow_natCast x 2
  rw [e2] at h2
  have hG := (Real.Gamma_pos_of_pos ha).ne'
  have hra : (0 : ℝ) < r ^ a := Real.rpow_pos_of_pos hr a
  refine ⟨h1.1, h2.1, ?_, ?_⟩
  · rw [h1.2, Real.Gamma_add_one ha.ne', one_div, Real.inv_rpow hr.le,
      Real.rpow_add_one hr.ne']
    field_simp
  · rw [h2.2, show a + 2 = (a + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one ha.ne', one_div, Real.inv_rpow hr.le, Real.rpow_add_one hr.ne',
      Real.rpow_add_one hr.ne']
    field_simp

/-- The mean and variance of the gamma law: `E X = a/r`, `var X = a/r²`. -/
theorem chisq_gamma_mean_variance {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, x ∂(gammaMeasure a r) = a / r ∧ Var[id; gammaMeasure a r] = a / r ^ 2 := by
  obtain ⟨hi1, hi2, he1, he2⟩ := chisq_gamma_moments ha hr
  refine ⟨he1, ?_⟩
  have hmem : MemLp id 2 (gammaMeasure a r) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hi2
  have := isProbabilityMeasure_gammaMeasure ha hr
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply, id_eq]
  rw [he1, he2]
  field_simp
  ring

/-- **Hansen, Exercise 5.1** (p. 153), the moments of `χ²_k`: mean `k` and variance `2k`. -/
theorem chisq_mean_variance {k : ℕ} (hk : 0 < k) :
    ∫ x, x ∂(chiSq k) = k ∧ Var[id; chiSq k] = 2 * k := by
  obtain ⟨h1, h2⟩ := chisq_gamma_mean_variance (a := (k : ℝ) / 2) (r := 1 / 2) (by positivity)
    (by norm_num)
  refine ⟨by rw [chiSq, h1]; ring, by rw [chiSq, h2]; ring⟩

/-- `χ²_k` is absolutely continuous with respect to Lebesgue measure. -/
theorem chisq_absolutelyContinuous (k : ℕ) : chiSq k ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- `χ²_k` is carried by `[0, ∞)`: `X ≥ 0` almost surely. -/
theorem chisq_ae_nonneg (k : ℕ) : ∀ᵐ x ∂(chiSq k), 0 ≤ x := by
  rw [ae_iff, chiSq, gammaMeasure]
  have hs : {a : ℝ | ¬0 ≤ a} = Set.Iio 0 := by ext; simp
  rw [hs, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

/-- `χ²_k` has no atoms: `P(X = x) = 0` for every `x`. -/
theorem chisq_singleton (k : ℕ) (x : ℝ) : chiSq k {x} = 0 :=
  chisq_absolutelyContinuous k (Real.volume_singleton)

/-- `χ²_k` is carried by `(0, ∞)`: `X > 0` almost surely. -/
theorem chisq_ae_pos (k : ℕ) : ∀ᵐ x ∂(chiSq k), 0 < x := by
  have hne : ∀ᵐ x ∂(chiSq k), x ≠ 0 := by
    rw [ae_iff]
    simpa using chisq_singleton k 0
  filter_upwards [chisq_ae_nonneg k, hne] with x h1 h2
  exact lt_of_le_of_ne h1 (Ne.symm h2)

end Econometrics.SamplingDistributions
