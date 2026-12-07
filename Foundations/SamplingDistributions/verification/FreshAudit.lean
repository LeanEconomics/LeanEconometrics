import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Moments.Variance
import EMFMatrixAlgebra.Idempotent
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Exponential
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/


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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gaussian vectors, quadratic forms and Cochran's theorem

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §5.3, pp. 140–141,
§§5.6–5.13, pp. 145–152, and Hayashi, *Econometrics* (2000), §1.4, pp. 33–42. Random vectors are
`Z : Ω → EuclideanSpace ℝ ι` on an arbitrary probability space, with laws given by `HasLaw` and
Mathlib's `stdGaussian`/`multivariateGaussian`.

Proved:
* the coordinates of `Z ~ N(0, I)` are independent `N(0, 1)` (`gq_coord`), `Z'Z ~ χ²ₖ`
  (Hansen, Theorem 5.3.4; `gq_normSq`) and `∑_{i∈s} Zᵢ² ~ χ²_{|s|}` (`gq_sum_sq`);
* orthogonal invariance (Hansen, Exercise 5.2; `gq_orthogonal_invariance`,
  `gq_hasLaw_orthogonal`, `gq_orthogonal_scaled`), affine maps `a + BX ~ N(a + Bμ, BΣB')`
  (Hansen, Theorem 5.2 = 5.3.3; Hayashi (1.4.2); `gq_affine`) and whitening (Hansen,
  Exercise 5.3; `gq_whitening`);
* `Z'AZ ~ χ²_{rank A}` for symmetric idempotent `A` (Hayashi, p. 37, footnote 16, corrected;
  `gq_quadForm_idempotent`), with the `σ`-scaled form `ε'Aε/σ² ~ χ²` for `ε ~ N(0, σ²I)`
  (`gq_standardise`, `gq_quadForm_scaled`);
* `(X − μ)'Σ⁻¹(X − μ) ~ χ²ₖ` for `X ~ N(μ, Σ)`, `Σ > 0` (Hansen, Theorem 5.3.5; Hayashi, p. 41,
  footnote 19; `gq_mahalanobis`);
* independence: `T₁Z ⟂ T₂Z` when `T₁T₂* = 0` (`gq_indepFun_of_adjoint`), its matrix form
  `LZ ⟂ AZ` when `LA' = 0` (`gq_indepFun_mulVec`), Cochran's independence of `Z'AZ` and `Z'BZ`
  for symmetric idempotent `A`, `B` with `AB = 0` (`gq_cochran_indep`), and `LZ ⟂ Z'AZ` when
  `LA = 0` (`gq_linear_quad_indep`, `gq_linear_quad_indep_scaled`): the OLS facts `β̂ ⟂ ê`,
  `β̂ ⟂ s²`.

Correction: Hayashi's footnote 16 (p. 37) asks only that `A` be idempotent; without symmetry the
claim is false (`gq_fn16_printed_false`: `A = [1 1; 0 0]`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder

/-- The coordinates of a standard Gaussian vector `Z ~ N(0, I)` on `EuclideanSpace ℝ ι` are
independent standard normals (Hansen, §5.3, p. 140). -/
theorem gq_coord {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ ι} (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) :
    HasLaw (fun ω ↦ ofLp (Z ω)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P ∧
      (∀ i, HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 1) P) ∧
      iIndepFun (fun i ω ↦ Z ω i) P := by
  have := hZ.isProbabilityMeasure
  have hW : HasLaw (fun ω ↦ ofLp (Z ω)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P := by
    have hof : Measurable (ofLp : EuclideanSpace ℝ ι → ι → ℝ) := WithLp.measurable_ofLp 2 _
    refine ⟨hof.comp_aemeasurable hZ.aemeasurable, ?_⟩
    have hc : (fun ω ↦ ofLp (Z ω)) = ofLp ∘ Z := rfl
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable hof.aemeasurable hZ.aemeasurable, hZ.map_eq,
      ← map_pi_eq_stdGaussian, Measure.map_map hof (WithLp.measurable_toLp 2 _)]
    have hid : (ofLp ∘ toLp 2 : (ι → ℝ) → ι → ℝ) = id := rfl
    rw [hid, Measure.map_id]
  have hi : ∀ i, HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 1) P := fun i ↦
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).comp_hasLaw hW
  refine ⟨hW, hi, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hi i).aemeasurable)]
  simp only [(hi _).map_eq]
  exact hW.map_eq

/-- Sums of squares of coordinates of a standard Gaussian vector: `∑_{i ∈ s} Zᵢ² ~ χ²_{|s|}`. -/
theorem gq_sum_sq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ ι} (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P)
    (s : Finset ι) (hs : s.Nonempty) :
    HasLaw (fun ω ↦ ∑ i ∈ s, Z ω i ^ 2) (chiSq s.card) P :=
  chisq_hasLaw_sum_sq s hs (gq_coord hZ).2.1 (gq_coord hZ).2.2

/-- **Hansen, Theorem 5.3.4** (p. 141): if `Z ~ N(0, Iₖ)` then `Z'Z = ‖Z‖² ~ χ²ₖ`. -/
theorem gq_normSq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ ι} (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) :
    HasLaw (fun ω ↦ ‖Z ω‖ ^ 2) (chiSq (Fintype.card ι)) P := by
  have h := gq_sum_sq hZ Finset.univ Finset.univ_nonempty
  simp only [Finset.card_univ] at h
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  simp [EuclideanSpace.real_norm_sq_eq]

/-- **Hansen, Exercise 5.2** (p. 153), orthogonal invariance: if `Z ~ N(0, I)` and `H'H = I` then
`HZ ~ N(0, I)`. -/
theorem gq_orthogonal_invariance {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ)
    (hH : Hᵀ * H = 1) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (toEuclideanCLM (𝕜 := ℝ) H) =
      stdGaussian (EuclideanSpace ℝ ι) := by
  have hH' : H * Hᵀ = 1 := mul_eq_one_comm.mp hH
  set T := toEuclideanCLM (𝕜 := ℝ) H
  have hstar : ContinuousLinearMap.adjoint T = toEuclideanCLM (𝕜 := ℝ) Hᵀ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
  have hinner : ∀ x y, ⟪(T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) x,
      (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) y⟫ = ⟪x, y⟫ := fun x y ↦ by
    change ⟪T x, T y⟫ = ⟪x, y⟫
    rw [← ContinuousLinearMap.adjoint_inner_right, hstar, ← mul_apply_eq_comp,
      ← map_mul, hH, map_one, one_apply_eq_self]
  have hsurj : Function.Surjective
      ((T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).isometryOfInner hinner) := fun y ↦
    ⟨toEuclideanCLM (𝕜 := ℝ) Hᵀ y, by
      change T (toEuclideanCLM (𝕜 := ℝ) Hᵀ y) = y
      rw [← mul_apply_eq_comp, ← map_mul, hH', map_one,
        one_apply_eq_self]⟩
  have he : ⇑(LinearIsometryEquiv.ofSurjective _ hsurj) = ⇑T := rfl
  rw [← he, stdGaussian_map]

/-- Orthogonal invariance for random vectors: if `Z ~ N(0, I)` and `H'H = I` then `HZ ~ N(0, I)`. -/
theorem gq_hasLaw_orthogonal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (H : Matrix ι ι ℝ) (hH : Hᵀ * H = 1) :
    HasLaw (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) H (Z ω)) (stdGaussian (EuclideanSpace ℝ ι)) P :=
  HasLaw.fun_comp ⟨by fun_prop, gq_orthogonal_invariance H hH⟩ hZ

/-- Gaussian quadratic forms in symmetric idempotent matrices: if `Z ~ N(0, I)` and `A` is
symmetric idempotent of rank `r ≥ 1`, then `Z'AZ ~ χ²_r` (Hayashi, p. 37, footnote 16, with the
symmetry the footnote omits; Hansen, proof of Theorem 5.7, p. 146). With `rank A = tr A`
(`EMFMatrixAlgebra.idem_rank_eq_trace`) the degrees of freedom are also `tr A`. -/
theorem gq_quadForm_idempotent {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hAA : A * A = A) (hr : 0 < A.rank) :
    HasLaw (fun ω ↦ ofLp (Z ω) ⬝ᵥ (A *ᵥ ofLp (Z ω))) (chiSq A.rank) P := by
  classical
  set H := MatrixAlgebra.eigenH hA
  have hHt : (Hᵀ)ᵀ * Hᵀ = 1 := by
    rw [transpose_transpose]; exact (MatrixAlgebra.eigen_H_orthonormal hA).2
  have hW := gq_hasLaw_orthogonal hZ Hᵀ hHt
  set s := Finset.univ.filter (fun i ↦ hA.eigenvalues i = 1)
  have hcard : s.card = A.rank := by
    rw [(MatrixAlgebra.idem_rank_eq_trace hA hAA).2, Fintype.card_subtype]
  have hs : s.Nonempty := Finset.card_pos.mp (hcard ▸ hr)
  have h := gq_sum_sq hW s hs
  rw [hcard] at h
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  simp only
  rw [MatrixAlgebra.eigen_quadForm hA, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases MatrixAlgebra.idem_eigenvalues hA hAA i with h0 | h1
  · simp [h0]
  · simp [h1, H]

/-- The symmetric square root `R = Σ^{1/2}` of a positive definite `Σ` (the matrix of
`multivariateGaussian`): `R' = R`, `RR = Σ`, `R` is nonsingular and `RΣ⁻¹R = I`. -/
theorem gq_sqrt_facts {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S ∧ CFC.sqrt S * CFC.sqrt S = S ∧ IsUnit (CFC.sqrt S).det ∧
      CFC.sqrt S * S⁻¹ * CFC.sqrt S = 1 := by
  set R := CFC.sqrt S
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hRt : Rᵀ = R := by
    have := (CFC.sqrt_nonneg S).isSelfAdjoint
    rwa [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hdetS : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hdetR : IsUnit R.det := by
    rw [← hRR, det_mul] at hdetS
    exact isUnit_of_mul_isUnit_left hdetS
  refine ⟨hRt, hRR, hdetR, ?_⟩
  rw [← hRR, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc, nonsing_inv_mul _ hdetR, Matrix.mul_one, mul_nonsing_inv _ hdetR]

/-- Affine maps of multivariate normal vectors are multivariate normal: if `X ~ N(μ, Σ)` then
`a + BX ~ N(a + Bμ, BΣB')` for any (rectangular) `B` (Hansen, Theorem 5.2 = Theorem 5.3.3,
p. 141; Hayashi, (1.4.2), p. 35). -/
theorem gq_affine {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a : EuclideanSpace ℝ κ)
    (B : Matrix κ ι ℝ) :
    (multivariateGaussian μ S).map (fun x ↦ a + toLp 2 (B *ᵥ ofLp x)) =
      multivariateGaussian (a + toLp 2 (B *ᵥ ofLp μ)) (B * S * Bᵀ) := by
  set L := (Matrix.toEuclideanLin B).toContinuousLinearMap
  have hL : ∀ x, L x = toLp 2 (B *ᵥ ofLp x) := fun x ↦ rfl
  have hcomp : (fun x ↦ a + toLp 2 (B *ᵥ ofLp x)) = (fun y ↦ a + y) ∘ L := by
    funext x; simp [hL]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  have hBS : (B * S * Bᵀ).PosSemidef := by
    have := hS.mul_mul_conjTranspose_same B
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  refine IsGaussian.ext ?_ ?_
  · rw [integral_id_multivariateGaussian', integral_map (by fun_prop) (by fun_prop)]
    set ν := (multivariateGaussian μ S).map L
    have e : ∫ x, id (a + x) ∂ν = ∫ _x, a ∂ν + ∫ x, x ∂ν :=
      integral_add (integrable_const _) IsGaussian.integrable_id
    have e2 : ∫ x, L x ∂(multivariateGaussian μ S) = L (∫ x, x ∂(multivariateGaussian μ S)) :=
      L.integral_comp_comm IsGaussian.integrable_id
    rw [e, integral_const, integral_map (by fun_prop) (by fun_prop), e2,
      integral_id_multivariateGaussian]
    simp [hL]
  · ext u v
    rw [covarianceBilin_map_const_add, covarianceBilin_map IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS, covarianceBilin_multivariateGaussian hBS]
    rw [← LinearMap.adjoint_toContinuousLinearMap,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (ofLp u) B, ← mulVec_transpose]

/-- **Hansen, Exercise 5.2** (p. 153): if `e ~ N(0, Iₙσ²)` and `H'H = Iₙ` then
`u = H'e ~ N(0, Iₙσ²)`. -/
theorem gq_orthogonal_scaled {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {e : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P) (H : Matrix ι ι ℝ)
    (hH : Hᵀ * H = 1) :
    HasLaw (fun ω ↦ toLp 2 (Hᵀ *ᵥ ofLp (e ω)))
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P := by
  have hS : (σ ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef := PosSemidef.one.smul (by positivity)
  have h := gq_affine 0 hS 0 Hᵀ
  rw [transpose_transpose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hH] at h
  simp only [zero_add, WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero] at h
  have hm : Measurable fun x : EuclideanSpace ℝ ι ↦ toLp 2 (Hᵀ *ᵥ ofLp x) :=
    (WithLp.measurable_toLp 2 _).comp (Continuous.measurable (by fun_prop))
  exact HasLaw.fun_comp (Y := fun x : EuclideanSpace ℝ ι ↦ toLp 2 (Hᵀ *ᵥ ofLp x))
    ⟨hm.aemeasurable, h⟩ he

/-- **Hansen, Exercise 5.3** (p. 153), whitening: if `e ~ N(0, Σ)` with `Σ = AA'` and `A`
nonsingular, then `u = A⁻¹e ~ N(0, Iₙ)`. -/
theorem gq_whitening {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {e : Ω → EuclideanSpace ℝ ι} {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (he : HasLaw e (multivariateGaussian 0 (A * Aᵀ)) P) :
    HasLaw (fun ω ↦ toLp 2 (A⁻¹ *ᵥ ofLp (e ω))) (stdGaussian (EuclideanSpace ℝ ι)) P := by
  have hS : (A * Aᵀ).PosSemidef := by
    have := posSemidef_self_mul_conjTranspose A
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hAt : IsUnit Aᵀ.det := by rwa [det_transpose]
  have h := gq_affine 0 hS 0 A⁻¹
  have hI : A⁻¹ * (A * Aᵀ) * A⁻¹ᵀ = 1 := by
    rw [transpose_nonsing_inv, ← Matrix.mul_assoc, nonsing_inv_mul _ hA, Matrix.one_mul,
      mul_nonsing_inv _ hAt]
  rw [hI] at h
  simp only [zero_add, WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero,
    multivariateGaussian_zero_one] at h
  have hm : Measurable fun x : EuclideanSpace ℝ ι ↦ toLp 2 (A⁻¹ *ᵥ ofLp x) :=
    (WithLp.measurable_toLp 2 _).comp (Continuous.measurable (by fun_prop))
  exact HasLaw.fun_comp (Y := fun x : EuclideanSpace ℝ ι ↦ toLp 2 (A⁻¹ *ᵥ ofLp x))
    ⟨hm.aemeasurable, h⟩ he

/-- **Hansen, Theorem 5.3.5** (p. 141) and **Hayashi, p. 41, footnote 19**: if `X ~ N(μ, Σ)`
with `Σ > 0` then `(X − μ)'Σ⁻¹(X − μ) ~ χ²ₖ`, `k = dim X`. -/
theorem gq_mahalanobis {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hX : HasLaw X (multivariateGaussian μ S) P) :
    HasLaw (fun ω ↦ ofLp (X ω - μ) ⬝ᵥ (S⁻¹ *ᵥ ofLp (X ω - μ))) (chiSq (Fintype.card ι)) P := by
  obtain ⟨hRt, hRR, hdetR, hkey⟩ := gq_sqrt_facts hS
  set R := CFC.sqrt S
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ ι ↦ ofLp (x - μ) ⬝ᵥ (S⁻¹ *ᵥ ofLp (x - μ)))
      (chiSq (Fintype.card ι)) (multivariateGaussian μ S) := by
    have h := (gq_normSq (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ ι)))).map_eq
    have hf : Measurable fun x : EuclideanSpace ℝ ι ↦ ofLp (x - μ) ⬝ᵥ (S⁻¹ *ᵥ ofLp (x - μ)) :=
      by fun_prop
    refine ⟨hf.aemeasurable, ?_⟩
    rw [multivariateGaussian, Measure.map_map hf (by fun_prop), ← h]
    congr 1
    funext z
    simp only [Function.comp_apply, add_sub_cancel_left, ofLp_toEuclideanCLM, id_eq,
      EuclideanSpace.real_norm_sq_eq]
    rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hRt,
      ← Matrix.mul_assoc, hkey, vecMul_one]
    simp [dotProduct, sq]
  exact hlaw.comp hX

/-- Independence of linear transformations of a standard Gaussian vector: if `Z ~ N(0, I)` on a
finite-dimensional inner product space and `T₁T₂* = 0`, then `T₁Z` and `T₂Z` are independent
(uncorrelated jointly Gaussian vectors are independent; Hansen, Theorem 5.3.2, p. 141, and
Hayashi, p. 34). -/
theorem gq_indepFun_of_adjoint {Ω E F G : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] {Z : Ω → E}
    (hZ : HasLaw Z (stdGaussian E) P) (T₁ : E →L[ℝ] F) (T₂ : E →L[ℝ] G)
    (h : T₁ ∘L ContinuousLinearMap.adjoint T₂ = 0) :
    IndepFun (fun ω ↦ T₁ (Z ω)) (fun ω ↦ T₂ (Z ω)) P := by
  have hG : HasGaussianLaw (fun ω ↦ (T₁ (Z ω), T₂ (Z ω))) P :=
    hZ.hasGaussianLaw.map_fun (T₁.prod T₂)
  refine hG.indepFun_of_covariance_inner fun x y ↦ ?_
  simp_rw [← ContinuousLinearMap.adjoint_inner_left]
  rw [hZ.covariance_fun_comp (by fun_prop) (by fun_prop),
    ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.comp_apply, h, _root_.zero_apply, inner_zero_right]

/-- Independence of linear forms of a standard Gaussian vector, matrix form: if `Z ~ N(0, I)` and
`LA' = 0` then `LZ` and `AZ` are independent (Hayashi, proof of Proposition 1.3 (2), p. 37:
`b` and `e` are independent; Hansen, Theorem 5.6, p. 146). -/
theorem gq_indepFun_mulVec {Ω ι κ κ' : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Finite κ] [Finite κ'] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (L : Matrix κ ι ℝ) (A : Matrix κ' ι ℝ)
    (h : L * Aᵀ = 0) :
    IndepFun (fun ω ↦ L *ᵥ ofLp (Z ω)) (fun ω ↦ A *ᵥ ofLp (Z ω)) P := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  set T₁ := (Matrix.toEuclideanLin L).toContinuousLinearMap
  set T₂ := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hT : T₁ ∘L ContinuousLinearMap.adjoint T₂ = 0 := by
    rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
    ext y : 1
    change Matrix.toLpLin 2 2 L (Matrix.toLpLin 2 2 Aᵀ y) = 0
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_mulVec, h,
      zero_mulVec]
    rfl
  have hI := (gq_indepFun_of_adjoint hZ T₁ T₂ hT).comp (WithLp.measurable_ofLp 2 _)
    (WithLp.measurable_ofLp 2 _)
  exact hI

/-- For symmetric idempotent `A`, `z'Az = (Az)'(Az)`. -/
theorem gq_quadForm_eq_dotProduct {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hAA : A * A = A) (z : ι → ℝ) :
    z ⬝ᵥ (A *ᵥ z) = (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
  have hAt : Aᵀ = A := by
    have := hA.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  conv_lhs => rw [← hAA, ← mulVec_mulVec]
  rw [dotProduct_mulVec, ← mulVec_transpose, hAt]

/-- **Cochran's theorem**, the independence part: if `Z ~ N(0, I)` and `A`, `B` are symmetric
idempotent with `AB = 0`, then the quadratic forms `Z'AZ` and `Z'BZ` are independent (Hansen,
Theorem 5.13 proof, p. 152; Hayashi, proof of Proposition 1.4 (3), p. 42). -/
theorem gq_cochran_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hAA : A * A = A) (hB : B.IsHermitian) (hBB : B * B = B)
    (hAB : A * B = 0) :
    IndepFun (fun ω ↦ ofLp (Z ω) ⬝ᵥ (A *ᵥ ofLp (Z ω)))
      (fun ω ↦ ofLp (Z ω) ⬝ᵥ (B *ᵥ ofLp (Z ω))) P := by
  classical
  have hBt : Bᵀ = B := by
    have := hB.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hI := (gq_indepFun_mulVec hZ A B (by rw [hBt, hAB])).comp
    (φ := fun v : ι → ℝ ↦ v ⬝ᵥ v) (ψ := fun v : ι → ℝ ↦ v ⬝ᵥ v) (by fun_prop) (by fun_prop)
  refine hI.congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · simp [gq_quadForm_eq_dotProduct hA hAA]
  · simp [gq_quadForm_eq_dotProduct hB hBB]

/-- The independence of a Gaussian linear form and a quadratic form: if `Z ~ N(0, I)`, `A` is
symmetric idempotent and `LA = 0`, then `LZ` and `Z'AZ` are independent (the OLS fact that `β̂`
is independent of `s²`; Hansen, Theorems 5.7–5.8, pp. 146–147; Hayashi, p. 37). -/
theorem gq_linear_quad_indep {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Finite κ] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (L : Matrix κ ι ℝ) {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hAA : A * A = A) (hLA : L * A = 0) :
    IndepFun (fun ω ↦ L *ᵥ ofLp (Z ω)) (fun ω ↦ ofLp (Z ω) ⬝ᵥ (A *ᵥ ofLp (Z ω))) P := by
  classical
  have := Fintype.ofFinite κ
  have hAt : Aᵀ = A := by
    have := hA.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hI := (gq_indepFun_mulVec hZ L A (by rw [hAt, hLA])).comp
    (φ := id) (ψ := fun v : ι → ℝ ↦ v ⬝ᵥ v) measurable_id (by fun_prop)
  refine hI.congr (ae_of_all _ fun ω ↦ rfl) (ae_of_all _ fun ω ↦ ?_)
  simp [gq_quadForm_eq_dotProduct hA hAA]

/-- Standardising `N(0, σ²I)`: if `ε ~ N(0, σ²Iₙ)` with `σ > 0` then `ε/σ ~ N(0, Iₙ)` (Hayashi,
(1.4.1), p. 34, and p. 37: `ε/σ | X ~ N(0, Iₙ)`). -/
theorem gq_standardise {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {ε : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P) :
    HasLaw (fun ω ↦ σ⁻¹ • ε ω) (stdGaussian (EuclideanSpace ℝ ι)) P := by
  have hsq : CFC.sqrt (σ ^ 2 • (1 : Matrix ι ι ℝ)) = σ • 1 := by
    rw [CFC.sqrt_eq_iff _ _ (nonneg_iff_posSemidef.mpr (PosSemidef.one.smul (by positivity)))
      (nonneg_iff_posSemidef.mpr (PosSemidef.one.smul hσ.le))]
    rw [smul_mul_smul_comm, Matrix.one_mul, sq]
  have hmap : (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))).map (fun x ↦ σ⁻¹ • x) =
      stdGaussian (EuclideanSpace ℝ ι) := by
    rw [multivariateGaussian, hsq, Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((fun x : EuclideanSpace ℝ ι ↦ σ⁻¹ • x) ∘
        fun x ↦ 0 + toEuclideanCLM (𝕜 := ℝ) (σ • (1 : Matrix ι ι ℝ)) x) = id := by
      funext x
      simp [map_smul, smul_smul, inv_mul_cancel₀ hσ.ne']
    rw [hid, Measure.map_id]
  exact HasLaw.fun_comp ⟨by fun_prop, hmap⟩ hε

/-- The `σ`-scaled quadratic form: if `ε ~ N(0, σ²Iₙ)` (`σ > 0`) and `A` is symmetric idempotent
of rank `r ≥ 1`, then `ε'Aε/σ² ~ χ²_r` (Hayashi, Proposition 1.3 proof (1), p. 37, with
`A = M`; Hansen, Theorem 5.7, p. 146). -/
theorem gq_quadForm_scaled {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {ε : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P) {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hAA : A * A = A) (hr : 0 < A.rank) :
    HasLaw (fun ω ↦ ofLp (ε ω) ⬝ᵥ (A *ᵥ ofLp (ε ω)) / σ ^ 2) (chiSq A.rank) P := by
  refine (gq_quadForm_idempotent (gq_standardise hσ hε) hA hAA hr).congr
    (ae_of_all _ fun ω ↦ ?_)
  simp only [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  field_simp

/-- The `σ`-scaled independence of a linear and a quadratic form: if `ε ~ N(0, σ²Iₙ)` (`σ > 0`),
`A` is symmetric idempotent and `LA = 0`, then `Lε` and `ε'Aε` are independent (Hayashi,
Proposition 1.3 proof (2), p. 37: `b` and `e'e` are independent given `X`). -/
theorem gq_linear_quad_indep_scaled {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Finite κ] {P : Measure Ω} {ε : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hσ : 0 < σ) (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (L : Matrix κ ι ℝ) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hAA : A * A = A)
    (hLA : L * A = 0) :
    IndepFun (fun ω ↦ L *ᵥ ofLp (ε ω)) (fun ω ↦ ofLp (ε ω) ⬝ᵥ (A *ᵥ ofLp (ε ω))) P := by
  have := Fintype.ofFinite κ
  have hI := (gq_linear_quad_indep (gq_standardise hσ hε) L hA hAA hLA).comp
    (φ := fun v ↦ σ • v) (ψ := fun q ↦ σ ^ 2 * q) (by fun_prop) (by fun_prop)
  refine hI.congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · simp [mulVec_smul, smul_smul, mul_inv_cancel₀ hσ.ne']
  · simp only [Function.comp_apply, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    field_simp

/-- **Hayashi, p. 37, footnote 16, as printed is false**: idempotency without symmetry does not
give a chi-squared law. `A = [1 1; 0 0]` is idempotent (of rank `1`), yet for `Z ~ N(0, I₂)` the
form `Z'AZ = Z₁² + Z₁Z₂` is negative with positive probability, so it has no `χ²` law of any
degrees of freedom. -/
theorem gq_fn16_printed_false :
    (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 1; 0, 0] = !![1, 1; 0, 0] ∧
      ∀ k : ℕ, (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
        (fun z ↦ ofLp z ⬝ᵥ ((!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ofLp z)) ≠ chiSq k := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two], ?_⟩
  intro k hk
  set q : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ ofLp z ⬝ᵥ ((!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ofLp z)
  have hq : Measurable q := by fun_prop
  have h0 : chiSq k (Set.Iio 0) = 0 := by
    have := chisq_ae_nonneg k
    rw [ae_iff] at this
    simp only [not_le] at this
    exact this
  have hpos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin 2))).map q (Set.Iio 0) := by
    rw [Measure.map_apply hq measurableSet_Iio, ← map_pi_eq_stdGaussian,
      Measure.map_apply (WithLp.measurable_toLp 2 _) (hq measurableSet_Iio)]
    have hsub : Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then Set.Ioo (0 : ℝ) 1 else Set.Iio (-1))
        ⊆ toLp 2 ⁻¹' (q ⁻¹' Set.Iio 0) := by
      intro x hx
      have h0 := hx 0 (Set.mem_univ _)
      have h1 := hx 1 (Set.mem_univ _)
      simp only [↓reduceIte, Set.mem_Ioo, Set.mem_Iio, one_ne_zero] at h0 h1
      simp only [Set.mem_preimage, Set.mem_Iio, q]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, empty_val', cons_val_fin_one]
      nlinarith [mul_pos h0.1 (show 0 < -(x 0 + x 1) by linarith)]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp only [↓reduceIte, one_ne_zero]
    have hg : ∀ s : Set ℝ, 0 < volume s → 0 < gaussianReal 0 1 s := fun s hs ↦
      pos_iff_ne_zero.mpr fun h ↦ hs.ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
    exact ENNReal.mul_pos (hg _ (by simp)).ne' (hg _ (by simp)).ne'
  rw [hk, h0] at hpos
  exact lt_irrefl _ hpos

end Econometrics.SamplingDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Student t and F laws

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), Theorem 5.3.7, p. 141,
§§5.9–5.13, and Hayashi, *Econometrics* (2000), §1.4, pp. 35–42. The laws are defined as
pushforwards of product laws, exactly as the books define them:
`t_m` is the law of `Z/√(V/m)` (`studentT`) and `F(m₁, m₂)` the law of `(V₁/m₁)/(V₂/m₂)`
(`fDist`) for independent ingredients.

Proved: the joint law of independent variables is the product law (`tf_hasLaw_prod`); the
defining representations on any probability space (`tf_hasLaw_studentT`, `tf_hasLaw_fDist`);
symmetry of `t` (`tf_studentT_map_neg`); `t² ~ F(1, m)` (Hayashi, Review Question 1.4.5;
`tf_studentT_sq`); `1/F ~ F(m₂, m₁)` (`tf_fDist_map_inv`); and that neither law has atoms
(`tf_studentT_singleton`, `tf_fDist_singleton`), whence continuous distribution functions
(`CriticalValues`). Densities are not derived: the laws are used through these properties.
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory

/-- The joint law of independent random variables is the product of the laws. -/
theorem tf_hasLaw_prod {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure α} {ν : Measure β}
    {X : Ω → α} {Y : Ω → β} (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P := by
  refine ⟨hX.aemeasurable.prodMk hY.aemeasurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY,
    hX.map_eq, hY.map_eq]

/-- Student's `t` law with `m` degrees of freedom: the law of `Z/√(V/m)` for independent
`Z ~ N(0, 1)` and `V ~ χ²ₘ` (Hansen, Theorem 5.3.7, p. 141; Hayashi, p. 36, footnote 15). -/
noncomputable def studentT (m : ℕ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (chiSq m)).map fun p ↦ p.1 / Real.sqrt (p.2 / m)

/-- Snedecor's `F` law with `(m₁, m₂)` degrees of freedom: the law of `(V₁/m₁)/(V₂/m₂)` for
independent `V₁ ~ χ²_{m₁}` and `V₂ ~ χ²_{m₂}` (Hayashi, Proposition 1.4 proof, p. 41;
Hansen, Theorem 5.13, p. 152). -/
noncomputable def fDist (m₁ m₂ : ℕ) : Measure ℝ :=
  ((chiSq m₁).prod (chiSq m₂)).map fun p ↦ (p.1 / m₁) / (p.2 / m₂)

/-- `t_m` is a probability measure (`m ≥ 1`). -/
theorem tf_studentT_isProbabilityMeasure {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (studentT m) := by
  have := chisq_isProbabilityMeasure hm
  rw [studentT]; infer_instance

/-- `F(m₁, m₂)` is a probability measure (`m₁, m₂ ≥ 1`). -/
theorem tf_fDist_isProbabilityMeasure {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    IsProbabilityMeasure (fDist m₁ m₂) := by
  have := chisq_isProbabilityMeasure h₁
  have := chisq_isProbabilityMeasure h₂
  rw [fDist]; infer_instance

/-- **Hansen, Theorem 5.3.7** (p. 141) and **Hayashi, p. 36, footnote 15**: if `Z ~ N(0, 1)` and
`Q ~ χ²ₖ` are independent then `Z/√(Q/k) ~ t_k`. -/
theorem tf_hasLaw_studentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {Z V : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (hV : HasLaw V (chiSq m) P)
    (hZV : IndepFun Z V P) : HasLaw (fun ω ↦ Z ω / Real.sqrt (V ω / m)) (studentT m) P := by
  have := hZ.isProbabilityMeasure
  have := chisq_sFinite m
  exact (hasLaw_map (X := fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (p.2 / m)) (by fun_prop)).comp
    (tf_hasLaw_prod hZ hV hZV)

/-- The `F` law from its ingredients: if `V₁ ~ χ²_{m₁}` and `V₂ ~ χ²_{m₂}` are independent then
`(V₁/m₁)/(V₂/m₂) ~ F(m₁, m₂)` (Hayashi, Proposition 1.4 proof, p. 41). -/
theorem tf_hasLaw_fDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m₁ m₂ : ℕ}
    (h₁ : 0 < m₁) {V₁ V₂ : Ω → ℝ} (hV₁ : HasLaw V₁ (chiSq m₁) P) (hV₂ : HasLaw V₂ (chiSq m₂) P)
    (hV : IndepFun V₁ V₂ P) :
    HasLaw (fun ω ↦ (V₁ ω / m₁) / (V₂ ω / m₂)) (fDist m₁ m₂) P := by
  have := chisq_isProbabilityMeasure h₁
  have := hV₁.isProbabilityMeasure
  have := chisq_sFinite m₂
  exact (hasLaw_map (X := fun p : ℝ × ℝ ↦ (p.1 / m₁) / (p.2 / m₂)) (by fun_prop)).comp
    (tf_hasLaw_prod hV₁ hV₂ hV)

/-- The symmetry of the `t` law: `-T ~ t_m` when `T ~ t_m` (Hayashi, p. 37 "the t distribution
is symmetric around 0"). -/
theorem tf_studentT_map_neg (m : ℕ) : (studentT m).map (fun x ↦ -x) = studentT m := by
  have := chisq_sFinite m
  rw [studentT, Measure.map_map (by fun_prop) (by fun_prop)]
  have hg : (fun x : ℝ ↦ -x) ∘ (fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (p.2 / m)) =
      (fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (p.2 / m)) ∘ Prod.map (fun x ↦ -x) id := by
    funext p; simp [neg_div]
  rw [hg, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _
    (by fun_prop) measurable_id, gaussianReal_map_neg, neg_zero, Measure.map_id]

/-- `t² ~ F(1, m)`: if `T ~ t_m` then `T² ~ F(1, m)` (Hayashi, Review Question 1.4.5, p. 46:
`F_α(1, m) = t_{α/2}(m)²`). -/
theorem tf_studentT_sq (m : ℕ) : (studentT m).map (fun x ↦ x ^ 2) = fDist 1 m := by
  have := chisq_sFinite m
  have hprod : ((gaussianReal 0 1).map (fun x ↦ x ^ 2)).prod (chiSq m) =
      ((gaussianReal 0 1).prod (chiSq m)).map (Prod.map (fun x ↦ x ^ 2) id) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
  rw [studentT, fDist, Measure.map_map (by fun_prop) (by fun_prop), ← chisq_sq_gaussian.map_eq,
    hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_congr ?_
  have hae : ∀ᵐ p ∂((gaussianReal 0 1).prod (chiSq m)), 0 ≤ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (chisq_ae_nonneg m)
  filter_upwards [hae] with p hp
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, Nat.cast_one, div_one]
  rw [div_pow, Real.sq_sqrt (by positivity)]

/-- The reciprocal of an `F` variable: if `F ~ F(m₁, m₂)` then `1/F ~ F(m₂, m₁)`. -/
theorem tf_fDist_map_inv (m₁ m₂ : ℕ) : (fDist m₁ m₂).map (fun x ↦ x⁻¹) = fDist m₂ m₁ := by
  have := chisq_sFinite m₁
  have := chisq_sFinite m₂
  rw [fDist, fDist, Measure.map_map (by fun_prop) (by fun_prop), ← Measure.prod_swap,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp [inv_div]

/-- `t_m` has no atoms: `P(T = x) = 0` for every `x` (`m ≥ 1`). -/
theorem tf_studentT_singleton {m : ℕ} (hm : 0 < m) (x : ℝ) : studentT m {x} = 0 := by
  have := chisq_sFinite m
  have hmeas : Measurable fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (p.2 / m) := by fun_prop
  rw [studentT, Measure.map_apply hmeas (measurableSet_singleton x),
    Measure.prod_apply_symm (hmeas (measurableSet_singleton x))]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [chisq_ae_pos m] with y hy
  have hc : Real.sqrt (y / m) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hset : (fun z ↦ (z, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (p.2 / m)) ⁻¹' {x}) =
      {x * Real.sqrt (y / m)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [div_eq_iff hc]
  rw [hset]
  exact gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton

/-- `F(m₁, m₂)` has no atoms: `P(F = x) = 0` for every `x` (`m₁, m₂ ≥ 1`). -/
theorem tf_fDist_singleton {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (x : ℝ) :
    fDist m₁ m₂ {x} = 0 := by
  have := chisq_sFinite m₁
  have := chisq_sFinite m₂
  have hmeas : Measurable fun p : ℝ × ℝ ↦ (p.1 / m₁) / (p.2 / m₂) := by fun_prop
  rw [fDist, Measure.map_apply hmeas (measurableSet_singleton x),
    Measure.prod_apply_symm (hmeas (measurableSet_singleton x))]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [chisq_ae_pos m₂] with y hy
  have hset : (fun z ↦ (z, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1 / m₁) / (p.2 / m₂)) ⁻¹' {x}) =
      {x * (y / m₂) * m₁} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    have : (0 : ℝ) < m₁ := by exact_mod_cast h₁
    have : (0 : ℝ) < m₂ := by exact_mod_cast h₂
    constructor
    · intro h; rw [← h]; field_simp
    · intro h; rw [h]; field_simp
  rw [hset]
  exact chisq_singleton m₁ _

end Econometrics.SamplingDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Noncentral chi-squared and F laws

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), Theorem 5.3.6, p. 141,
and §9.22, pp. 249–250 (local power), and Hansen Ch. 28 (`χ²_r(λ)` with `λ = θ'θ`). The
noncentral chi-squared law `χ²ₖ(λ)` is the law of `‖Z + √λ e₁‖²` for `Z ~ N(0, Iₖ)` (`ncChiSq`).

Proved: it is well defined, i.e. `‖Z + μ‖² ~ χ²ₖ(‖μ‖²)` for every shift `μ` on every
`k`-dimensional coordinate space (rotation invariance by a reflection, `nc_map_shift_eq`,
`nc_hasLaw`); `χ²ₖ(0) = χ²ₖ` (`nc_zero`); its mean is `k + λ` (`nc_integral_normSq`, `nc_mean`);
Hansen's Theorem 5.3.6, `X'Σ⁻¹X ~ χ²ₖ(μ'Σ⁻¹μ)` for `X ~ N(μ, Σ)`, `Σ > 0`
(`nc_quadForm_multivariateGaussian`); and the noncentral `F` law with its representation
(`ncFDist`, `nc_hasLaw_ncFDist`, `nc_ncFDist_zero`); and stochastic monotonicity in `λ`:
`P(χ²ₖ(λ) ≤ c)` decreases in `λ` (`nc_mono`, from the one-dimensional `nc_gauss_window_anti`),
so the local power `P(χ²ₖ(λ) > c)` increases (Hansen, p. 250; `nc_power_mono`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder

/-- The shift vector `√λ e₁ ∈ ℝᵏ` used to realise the noncentral chi-squared law. -/
noncomputable def ncShift (k : ℕ) (lam : ℝ) : EuclideanSpace ℝ (Fin k) :=
  toLp 2 fun i ↦ if (i : ℕ) = 0 then Real.sqrt lam else 0

/-- The noncentral chi-squared law `χ²ₖ(λ)`: the law of `‖Z + √λ e₁‖²` for `Z ~ N(0, Iₖ)`
(Hansen, Theorem 5.3.6, p. 141; §9.22, p. 249). By `nc_hasLaw` it is the law of `‖Z + μ‖²` for
every `μ` with `‖μ‖² = λ`. -/
noncomputable def ncChiSq (k : ℕ) (lam : ℝ) : Measure ℝ :=
  (stdGaussian (EuclideanSpace ℝ (Fin k))).map fun z ↦ ‖z + ncShift k lam‖ ^ 2

/-- `χ²ₖ(λ)` is a probability measure. -/
theorem nc_isProbabilityMeasure (k : ℕ) (lam : ℝ) : IsProbabilityMeasure (ncChiSq k lam) := by
  rw [ncChiSq]; infer_instance

/-- The norm of the shift: `‖√λ e₁‖² = λ` for `k ≥ 1`, `λ ≥ 0`. -/
theorem nc_norm_ncShift {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖ncShift k lam‖ ^ 2 = lam := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [ncShift, PiLp.toLp_apply]
  rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
  · simp [Real.sq_sqrt hlam]
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
    simp [this]
  · simp

/-- Rotation invariance: for a standard Gaussian `Z` on a finite-dimensional inner product space,
the law of `‖Z + u‖²` depends on `u` only through `‖u‖` (a reflection maps `u` to `v` and fixes
the law of `Z`). -/
theorem nc_map_shift_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u v : E} (h : ‖u‖ = ‖v‖) :
    (stdGaussian E).map (fun z ↦ ‖z + u‖ ^ 2) = (stdGaussian E).map (fun z ↦ ‖z + v‖ ^ 2) := by
  set R := Submodule.reflection (ℝ ∙ (u - v))ᗮ
  have hRu : R u = v := Submodule.reflection_sub h
  have hcomp : (fun z ↦ ‖z + u‖ ^ 2) = (fun z ↦ ‖z + v‖ ^ 2) ∘ R := by
    funext z
    simp only [Function.comp_apply]
    rw [← hRu, ← map_add, LinearIsometryEquiv.norm_map]
  rw [hcomp, ← Measure.map_map (by fun_prop) R.continuous.measurable, stdGaussian_map]

/-- The noncentral chi-squared law is well defined: if `Z ~ N(0, Iₖ)` on any `k`-dimensional
coordinate space and `μ` is fixed, then `‖Z + μ‖² ~ χ²ₖ(‖μ‖²)` (Hansen, Theorem 5.3.6, p. 141). -/
theorem nc_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ ι} (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P)
    (μ : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ ‖Z ω + μ‖ ^ 2) (ncChiSq (Fintype.card ι) (‖μ‖ ^ 2)) P := by
  set k := Fintype.card ι
  set T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin ι)
  have hT : (stdGaussian (EuclideanSpace ℝ ι)).map T = stdGaussian (EuclideanSpace ℝ (Fin k)) :=
    stdGaussian_map T
  have hnorm : ‖T μ‖ = ‖ncShift k (‖μ‖ ^ 2)‖ := by
    rw [LinearIsometryEquiv.norm_map]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hk
      have h1 : μ = 0 := Subsingleton.elim _ _
      have h2 : ncShift k (‖μ‖ ^ 2) = 0 := by
        have : IsEmpty (Fin k) := by rw [hk]; infer_instance
        exact Subsingleton.elim _ _
      rw [h2, h1, norm_zero, norm_zero]
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), nc_norm_ncShift hk (by positivity)]
  have hlaw : (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ ‖z + μ‖ ^ 2) =
      ncChiSq k (‖μ‖ ^ 2) := by
    have hcomp : (fun z : EuclideanSpace ℝ ι ↦ ‖z + μ‖ ^ 2) = (fun z ↦ ‖z + T μ‖ ^ 2) ∘ T := by
      funext z
      simp only [Function.comp_apply]
      rw [← map_add, LinearIsometryEquiv.norm_map]
    rw [hcomp, ← Measure.map_map (by fun_prop) T.continuous.measurable, hT,
      nc_map_shift_eq hnorm, ncChiSq]
  exact HasLaw.fun_comp ⟨by fun_prop, hlaw⟩ hZ

/-- The central case: `χ²ₖ(0) = χ²ₖ`. -/
theorem nc_zero {k : ℕ} (hk : 0 < k) : ncChiSq k 0 = chiSq k := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h := (gq_normSq (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin k))))).map_eq
  have h0 : ncShift k 0 = 0 := by
    ext i; simp [ncShift]
  simp only [Fintype.card_fin, id_eq] at h
  rw [ncChiSq, h0]
  simpa using h

/-- The mean of `‖Z + μ‖²` for `Z ~ N(0, Iₖ)`: `E‖Z + μ‖² = k + ‖μ‖²`. -/
theorem nc_integral_normSq {ι : Type*} [Fintype ι] [Nonempty ι] (μ : EuclideanSpace ℝ ι) :
    Integrable (fun z ↦ ‖z + μ‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      ∫ z, ‖z + μ‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) = Fintype.card ι + ‖μ‖ ^ 2 := by
  have hk : 0 < Fintype.card ι := Fintype.card_pos
  have hlaw := gq_normSq (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ ι)))
  simp only [id_eq] at hlaw
  have hm := chisq_gamma_moments (a := (Fintype.card ι : ℝ) / 2) (r := 1 / 2) (by positivity)
    (by norm_num)
  have hint1 : Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ ι)) := hlaw.integrable hm.1
  have hval1 : ∫ z, ‖z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) = Fintype.card ι := by
    rw [hlaw.integral_eq, (chisq_mean_variance hk).1]
  have hint2 : Integrable (fun z : EuclideanSpace ℝ ι ↦ 2 * ⟪z, μ⟫)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    have := IsGaussian.integrable_dual (stdGaussian (EuclideanSpace ℝ ι)) (innerSL ℝ μ)
    refine (this.const_mul 2).congr (ae_of_all _ fun z ↦ ?_)
    change 2 * ⟪μ, z⟫ = 2 * ⟪z, μ⟫
    rw [real_inner_comm]
  have hval2 : ∫ z, 2 * ⟪z, μ⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
    have h0 : ∫ z, ⟪μ, z⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 :=
      integral_strongDual_stdGaussian (innerSL ℝ μ)
    rw [integral_const_mul, integral_congr_ae (ae_of_all _ fun z ↦ real_inner_comm μ z), h0,
      mul_zero]
  have hsplit : (fun z : EuclideanSpace ℝ ι ↦ ‖z + μ‖ ^ 2) =
      fun z ↦ (‖z‖ ^ 2 + 2 * ⟪z, μ⟫) + ‖μ‖ ^ 2 := by
    funext z; rw [norm_add_sq_real]
  rw [hsplit]
  refine ⟨(hint1.add hint2).add (integrable_const _), ?_⟩
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  have e1 : ∫ z, ‖z‖ ^ 2 + 2 * ⟪z, μ⟫ + ‖μ‖ ^ 2 ∂γ =
      (∫ z, ‖z‖ ^ 2 + 2 * ⟪z, μ⟫ ∂γ) + ∫ _z, ‖μ‖ ^ 2 ∂γ :=
    integral_add (hint1.add hint2) (integrable_const _)
  have e2 : ∫ z, ‖z‖ ^ 2 + 2 * ⟪z, μ⟫ ∂γ = (∫ z, ‖z‖ ^ 2 ∂γ) + ∫ z, 2 * ⟪z, μ⟫ ∂γ :=
    integral_add hint1 hint2
  rw [e1, e2, hval1, hval2, integral_const]
  simp

/-- The mean of the noncentral chi-squared law: `E χ²ₖ(λ) = k + λ` (Hansen, §9.22, p. 249). -/
theorem nc_mean {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ x, x ∂(ncChiSq k lam) = k + lam := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [ncChiSq, integral_map (f := fun x : ℝ ↦ x) (by fun_prop) aestronglyMeasurable_id]
  rw [(nc_integral_normSq (ncShift k lam)).2, nc_norm_ncShift hk hlam, Fintype.card_fin]

/-- Quadratic forms after a congruence: `(Rw)'M(Rw) = w'(R'MR)w`. -/
theorem nc_dotProduct_conj {ι : Type*} [Fintype ι] (R M : Matrix ι ι ℝ) (w : ι → ℝ) :
    (R *ᵥ w) ⬝ᵥ (M *ᵥ (R *ᵥ w)) = w ⬝ᵥ ((Rᵀ * M * R) *ᵥ w) := by
  rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec,
    Matrix.mul_assoc]

/-- **Hansen, Theorem 5.3.6** (p. 141): if `X ~ N(μ, Σ)` with `Σ > 0` (`r × r`), then
`X'Σ⁻¹X ~ χ²_r(λ)` with `λ = μ'Σ⁻¹μ`. -/
theorem nc_quadForm_multivariateGaussian {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hX : HasLaw X (multivariateGaussian μ S) P) :
    HasLaw (fun ω ↦ ofLp (X ω) ⬝ᵥ (S⁻¹ *ᵥ ofLp (X ω)))
      (ncChiSq (Fintype.card ι) (ofLp μ ⬝ᵥ (S⁻¹ *ᵥ ofLp μ))) P := by
  obtain ⟨hRt, hRR, hdetR, hkey⟩ := gq_sqrt_facts hS
  set R := CFC.sqrt S
  set ν : EuclideanSpace ℝ ι := toLp 2 (R⁻¹ *ᵥ ofLp μ)
  have hν : ‖ν‖ ^ 2 = ofLp μ ⬝ᵥ (S⁻¹ *ᵥ ofLp μ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h1 : ∑ i, ν i ^ 2 = (R⁻¹ *ᵥ ofLp μ) ⬝ᵥ (1 *ᵥ (R⁻¹ *ᵥ ofLp μ)) := by
      simp [ν, dotProduct, sq]
    rw [h1, nc_dotProduct_conj, transpose_nonsing_inv, hRt, Matrix.mul_one, ← Matrix.mul_inv_rev,
      hRR]
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ ι ↦ ofLp x ⬝ᵥ (S⁻¹ *ᵥ ofLp x))
      (ncChiSq (Fintype.card ι) (ofLp μ ⬝ᵥ (S⁻¹ *ᵥ ofLp μ))) (multivariateGaussian μ S) := by
    have h := (nc_hasLaw (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ ι))) ν).map_eq
    rw [hν] at h
    have hf : Measurable fun x : EuclideanSpace ℝ ι ↦ ofLp x ⬝ᵥ (S⁻¹ *ᵥ ofLp x) := by fun_prop
    refine ⟨hf.aemeasurable, ?_⟩
    rw [multivariateGaussian, Measure.map_map hf (by fun_prop), ← h]
    congr 1
    funext z
    have hw : ofLp μ + R *ᵥ ofLp z = R *ᵥ (R⁻¹ *ᵥ ofLp μ + ofLp z) := by
      rw [mulVec_add, mulVec_mulVec, mul_nonsing_inv _ hdetR, one_mulVec]
    simp only [Function.comp_apply, WithLp.ofLp_add, ofLp_toEuclideanCLM, id_eq]
    rw [hw, nc_dotProduct_conj, hRt, hkey, one_mulVec, EuclideanSpace.real_norm_sq_eq]
    simp [ν, dotProduct, sq, add_comm]
  exact hlaw.comp hX

/-- The noncentral `F` law `F(m₁, m₂; λ)`: the law of `(V₁/m₁)/(V₂/m₂)` for independent
`V₁ ~ χ²_{m₁}(λ)` and `V₂ ~ χ²_{m₂}`. -/
noncomputable def ncFDist (m₁ m₂ : ℕ) (lam : ℝ) : Measure ℝ :=
  ((ncChiSq m₁ lam).prod (chiSq m₂)).map fun p ↦ (p.1 / m₁) / (p.2 / m₂)

/-- The noncentral `F` law from its ingredients. -/
theorem nc_hasLaw_ncFDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m₁ m₂ : ℕ}
    {lam : ℝ} {V₁ V₂ : Ω → ℝ} (hV₁ : HasLaw V₁ (ncChiSq m₁ lam) P)
    (hV₂ : HasLaw V₂ (chiSq m₂) P) (hV : IndepFun V₁ V₂ P) :
    HasLaw (fun ω ↦ (V₁ ω / m₁) / (V₂ ω / m₂)) (ncFDist m₁ m₂ lam) P := by
  have := nc_isProbabilityMeasure m₁ lam
  have := hV₁.isProbabilityMeasure
  have := chisq_sFinite m₂
  exact (hasLaw_map (X := fun p : ℝ × ℝ ↦ (p.1 / m₁) / (p.2 / m₂)) (by fun_prop)).comp
    (tf_hasLaw_prod hV₁ hV₂ hV)

/-- The central case: `F(m₁, m₂; 0) = F(m₁, m₂)`. -/
theorem nc_ncFDist_zero {m₁ : ℕ} (h₁ : 0 < m₁) (m₂ : ℕ) : ncFDist m₁ m₂ 0 = fDist m₁ m₂ := by
  rw [ncFDist, fDist, nc_zero h₁]

/-- A symmetric window loses standard normal probability as its centre moves away from `0`: for
`s ≥ 0` and `0 ≤ a ≤ b`, `P(|W + b| ≤ s) ≤ P(|W + a| ≤ s)` for `W ~ N(0, 1)` (the derivative in
the shift is `φ(s + a) − φ(s − a) ≤ 0`). -/
theorem nc_gauss_window_anti {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hab : a ≤ b) :
    gaussianReal 0 1 (Set.Icc (-s - b) (s - b)) ≤
      gaussianReal 0 1 (Set.Icc (-s - a) (s - a)) := by
  set φ := gaussianPDFReal 0 1
  have hφc : Continuous φ := by
    simp only [φ, gaussianPDFReal_def]; fun_prop
  set Φ : ℝ → ℝ := fun y ↦ ∫ x in (0 : ℝ)..y, φ x
  have hΦ : ∀ y, HasDerivAt Φ (φ y) y := fun y ↦ (hφc.integral_hasStrictDerivAt 0 y).hasDerivAt
  set G : ℝ → ℝ := fun c ↦ Φ (s - c) - Φ (-s - c)
  have hG : ∀ c, HasDerivAt G (φ (-s - c) - φ (s - c)) c := by
    intro c
    have h1 := (hΦ (s - c)).comp c ((hasDerivAt_id c).const_sub s)
    have h2 := (hΦ (-s - c)).comp c ((hasDerivAt_id c).const_sub (-s))
    convert h1.sub h2 using 1
    · rfl
    · ring
  have hφle : ∀ c, 0 ≤ c → φ (-s - c) ≤ φ (s - c) := by
    intro c hc
    simp only [φ, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have : (s - c) ^ 2 ≤ (-s - c) ^ 2 := by nlinarith
    linarith
  have hanti : AntitoneOn G (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun c _ ↦ (hG c).continuousAt.continuousWithinAt)
      (fun c _ ↦ (hG c).differentiableAt.differentiableWithinAt) (fun c hc ↦ ?_)
    rw [(hG c).deriv]
    rw [interior_Ici] at hc
    linarith [hφle c (le_of_lt hc)]
  have hmeas : ∀ u v : ℝ, u ≤ v → gaussianReal 0 1 (Set.Icc u v) = ENNReal.ofReal (Φ v - Φ u) := by
    intro u v huv
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le huv, intervalIntegral.integral_interval_sub_left
      (hφc.intervalIntegrable 0 v) (hφc.intervalIntegrable 0 u)]
  rw [hmeas _ _ (by linarith), hmeas _ _ (by linarith)]
  exact ENNReal.ofReal_le_ofReal (hanti ha (ha.trans hab) hab)

/-- `P((W + b)² ≤ t) ≤ P((W + a)² ≤ t)` for `W ~ N(0, 1)` and `0 ≤ a ≤ b`. -/
theorem nc_section_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (t : ℝ) :
    gaussianReal 0 1 {w | (w + b) ^ 2 ≤ t} ≤ gaussianReal 0 1 {w | (w + a) ^ 2 ≤ t} := by
  rcases lt_or_ge t 0 with ht | ht
  · have : {w : ℝ | (w + b) ^ 2 ≤ t} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact ht.trans_le (sq_nonneg _)
    rw [this, measure_empty]; exact zero_le
  · have hset : ∀ c : ℝ, {w : ℝ | (w + c) ^ 2 ≤ t} = Set.Icc (-√t - c) (√t - c) := by
      intro c; ext w
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Real.sq_le ht]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hset, hset]
    exact nc_gauss_window_anti (Real.sqrt_nonneg t) ha hab

/-- **Stochastic monotonicity of the noncentral chi-squared law** in the noncentrality: for
`λ₁ ≤ λ₂`, `P(χ²ₖ(λ₂) ≤ c) ≤ P(χ²ₖ(λ₁) ≤ c)` for every `c`. (Write `χ²ₖ(λ) = (W + √λ)² + S` with
`W ~ N(0, 1)` independent of `S = ∑_{i≥2} Zᵢ²` and integrate `nc_section_anti` against the law of
`S`.) -/
theorem nc_mono {k : ℕ} (hk : 0 < k) {lam₁ lam₂ : ℝ} (h₁₂ : lam₁ ≤ lam₂) (c : ℝ) :
    ncChiSq k lam₂ (Set.Iic c) ≤ ncChiSq k lam₁ (Set.Iic c) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin k))
  set i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨-, hZ, hind⟩ := gq_coord (HasLaw.id (μ := γ))
  have hcoord : ∀ i, Measurable fun z : EuclideanSpace ℝ (Fin k) ↦ z i := fun i ↦
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  set s := Finset.univ.erase i₀
  set Y : Fin k → EuclideanSpace ℝ (Fin k) → ℝ := fun i z ↦ if i = i₀ then z i else z i ^ 2
  have hY : iIndepFun Y γ := hind.comp (fun i x ↦ if i = i₀ then x else x ^ 2)
    (fun i ↦ by by_cases h : i = i₀ <;> simp only [h, ↓reduceIte] <;> fun_prop)
  have hYm : ∀ i, Measurable (Y i) := fun i ↦ by
    by_cases h : i = i₀
    · simp only [Y, h, ↓reduceIte]; exact hcoord i₀
    · simp only [Y, h, ↓reduceIte]; exact (hcoord i).pow_const 2
  set S : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ ∑ i ∈ s, z i ^ 2
  have hS : Measurable S := Finset.measurable_fun_sum _ fun i _ ↦ (hcoord i).pow_const 2
  have hind2 : IndepFun (fun z : EuclideanSpace ℝ (Fin k) ↦ z i₀) S γ := by
    have h := (hY.indepFun_finsetSum_of_notMem hYm (Finset.notMem_erase i₀ Finset.univ)).symm
    refine h.congr (ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · simp [Y]
    · simp only [Finset.sum_apply, S]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [Y, Finset.ne_of_mem_erase hi]
  set ν := γ.map S
  have hpair : HasLaw (fun z : EuclideanSpace ℝ (Fin k) ↦ (z i₀, S z))
      ((gaussianReal 0 1).prod ν) γ :=
    tf_hasLaw_prod (hZ i₀) (hasLaw_map hS.aemeasurable) hind2
  have hnorm : ∀ lam, ∀ z : EuclideanSpace ℝ (Fin k),
      ‖z + ncShift k lam‖ ^ 2 = (z i₀ + √lam) ^ 2 + S z := by
    intro lam z
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ ((z + ncShift k lam) i) ^ 2)
      (Finset.mem_univ i₀)
    rw [EuclideanSpace.real_norm_sq_eq, ← hsplit]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp [ncShift, i₀]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have : (i : ℕ) ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
      simp [ncShift, this]
  have hrepr : ∀ lam, ncChiSq k lam (Set.Iic c) =
      ∫⁻ t, gaussianReal 0 1 {w | (w + √lam) ^ 2 ≤ c - t} ∂ν := by
    intro lam
    have hm : MeasurableSet {p : ℝ × ℝ | (p.1 + √lam) ^ 2 + p.2 ≤ c} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [ncChiSq, Measure.map_apply (by fun_prop) measurableSet_Iic]
    have e : (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z + ncShift k lam‖ ^ 2) ⁻¹' Set.Iic c =
        {z | (z i₀ + √lam) ^ 2 + S z ≤ c} := by
      ext z; simp only [Set.mem_preimage, Set.mem_Iic, hnorm lam z, Set.mem_ofPred_eq]
    rw [e, hpair.measure_eq (p := fun p : ℝ × ℝ ↦ (p.1 + √lam) ^ 2 + p.2 ≤ c) hm,
      Measure.prod_apply_symm hm]
    refine lintegral_congr fun t ↦ ?_
    congr 1
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hrepr, hrepr]
  exact lintegral_mono fun t ↦ nc_section_anti (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h₁₂) _

/-- **Hansen, §9.22, p. 250**: the asymptotic local power `π(λ) = P(χ²_q(λ) > c)` is monotonically
increasing in `λ`. -/
theorem nc_power_mono {k : ℕ} (hk : 0 < k) {lam₁ lam₂ : ℝ} (h₁₂ : lam₁ ≤ lam₂) (c : ℝ) :
    (ncChiSq k lam₁).real (Set.Ioi c) ≤ (ncChiSq k lam₂).real (Set.Ioi c) := by
  have := nc_isProbabilityMeasure k lam₁
  have := nc_isProbabilityMeasure k lam₂
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def, measureReal_def]
  have h := ENNReal.toReal_mono (measure_ne_top _ _) (nc_mono hk h₁₂ c)
  linarith

end Econometrics.SamplingDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Quantile functions and the probability integral transform

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §24.4, p. 792 (the
quantile), §24.12, p. 804 (the Skorokhod representation), §9 (p-values and critical values), and
Hayashi, *Econometrics* (2000), §1.4, pp. 37–42 (critical values). The quantile function of a
distribution function `F` is the generalised inverse `q_τ(F) = inf {x : F x ≥ τ}` (`quantile`),
stated for any Stieltjes function with limits `0` and `1` (in particular `cdf μ`).

Proved, for `0 < τ < 1`: `F(q_τ) ≥ τ` (`quantile_le_cdf`); the Galois connection
`q_τ ≤ x ↔ τ ≤ F x` (`quantile_le_iff`, `lt_quantile_iff`); monotonicity and left continuity in
`τ` (`quantile_mono`, `quantile_leftContinuous`); `F(q_τ) = τ` for continuous `F`
(`cdf_quantile_eq`) and uniqueness where `F` is strictly increasing (`quantile_eq_of_cdf_eq`).
For laws: no atoms gives a continuous `F` (`quantile_cdf_continuous`); the probability integral
transform `F(X) ~ U[0, 1]` (`quantile_pit`) and its inverse `q_U ~ μ` (`quantile_inverse_pit`);
`F(−u) = 1 − F(u)` for symmetric laws (Hansen, Exercise 5.8; `quantile_cdf_neg`); one- and
two-sided critical values (`quantile_upper_tail`, `quantile_two_sided`).

Correction: Hansen's definition on p. 792 ("the value such that `P(Y ≤ q_τ) = τ`", `τ ∈ [0, 1]`)
need not have a solution or may have many (`quantile_printed_def_false`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Filter Topology

/-- The quantile function (generalised inverse) of a distribution function `F`:
`q_τ(F) = inf {x : F x ≥ τ}` (Hansen, §24.4, p. 792). For `τ ∉ (0, 1)` the infimum is that of an
empty or unbounded set, and the value is Lean's junk value; all results take `0 < τ < 1`. -/
noncomputable def quantile (F : ℝ → ℝ) (τ : ℝ) : ℝ := sInf {x | τ ≤ F x}

variable {F : StieltjesFunction ℝ}

/-- For `τ < 1` some `x` has `F x ≥ τ`. -/
theorem quantile_set_nonempty (h1 : Tendsto F atTop (𝓝 1)) {τ : ℝ} (hτ : τ < 1) :
    {x | τ ≤ F x}.Nonempty := by
  obtain ⟨x, hx⟩ := (h1.eventually (Ioi_mem_nhds hτ)).exists
  exact ⟨x, le_of_lt hx⟩

/-- For `τ > 0` the set `{x : F x ≥ τ}` is bounded below. -/
theorem quantile_set_bddBelow (h0 : Tendsto F atBot (𝓝 0)) {τ : ℝ} (hτ : 0 < τ) :
    BddBelow {x | τ ≤ F x} := by
  obtain ⟨b, hb⟩ := (h0.eventually (Iio_mem_nhds hτ)).exists_forall_of_atBot
  refine ⟨b, fun x (hx : τ ≤ F x) ↦ ?_⟩
  by_contra h
  exact absurd (hb x (le_of_lt (not_le.mp h))) (not_lt.mpr hx)

/-- The quantile attains the level: `F(q_τ) ≥ τ`, i.e. `P(X ≤ q_τ) ≥ τ` (right continuity). -/
theorem quantile_le_cdf (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) : τ ≤ F (quantile F τ) := by
  set q := quantile F τ
  have hne := quantile_set_nonempty h1 hτ1
  have hbdd := quantile_set_bddBelow h0 hτ0
  have hev : ∀ᶠ x in 𝓝[>] q, τ ≤ F x := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : q < x)
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hx
    exact le_trans hy (F.mono hyx.le)
  have hc : Tendsto F (𝓝[>] q) (𝓝 (F q)) :=
    (F.right_continuous q).mono Set.Ioi_subset_Ici_self
  exact ge_of_tendsto hc hev

/-- **The Galois connection** between the quantile function and the distribution function: for
`0 < τ < 1`, `q_τ ≤ x ↔ τ ≤ F x`. -/
theorem quantile_le_iff (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (x : ℝ) : quantile F τ ≤ x ↔ τ ≤ F x :=
  ⟨fun h ↦ (quantile_le_cdf h0 h1 hτ0 hτ1).trans (F.mono h),
    fun h ↦ csInf_le (quantile_set_bddBelow h0 hτ0) h⟩

/-- The strict form of the Galois connection: `x < q_τ ↔ F x < τ`. -/
theorem lt_quantile_iff (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (x : ℝ) : x < quantile F τ ↔ F x < τ := by
  rw [← not_le, quantile_le_iff h0 h1 hτ0 hτ1, not_le]

/-- The quantile function is monotone in `τ` on `(0, 1)` (Hansen, p. 793). -/
theorem quantile_mono (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) {τ τ' : ℝ}
    (hτ0 : 0 < τ) (hτ' : τ' < 1) (h : τ ≤ τ') : quantile F τ ≤ quantile F τ' := by
  rw [quantile_le_iff h0 h1 hτ0 (h.trans_lt hτ')]
  exact h.trans (quantile_le_cdf h0 h1 (hτ0.trans_le h) hτ')

/-- The quantile function is left continuous on `(0, 1)`. -/
theorem quantile_leftContinuous (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Tendsto (quantile F) (𝓝[<] τ) (𝓝 (quantile F τ)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hFa : F a < τ := (lt_quantile_iff h0 h1 hτ0 hτ1 a).mp ha
    have hpos : ∀ᶠ τ' in 𝓝[<] τ, max (F a) 0 < τ' :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT (max_lt hFa hτ0)) fun _ h ↦ h.1
    filter_upwards [hpos, self_mem_nhdsWithin] with τ' h' (h'' : τ' < τ)
    exact (lt_quantile_iff h0 h1 ((le_max_right _ _).trans_lt h') (h''.trans hτ1) a).mpr
      ((le_max_left _ _).trans_lt h')
  · intro b hb
    have hpos : ∀ᶠ τ' in 𝓝[<] τ, 0 < τ' :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hτ0) fun _ h ↦ h.1
    filter_upwards [hpos, self_mem_nhdsWithin] with τ' h' (h'' : τ' < τ)
    exact (quantile_mono h0 h1 h' hτ1 h''.le).trans_lt hb

/-- A continuous distribution function attains every level exactly: `F(q_τ) = τ`
(Hansen, §24.4, p. 792, where `q_τ` is defined by `P(Y ≤ q_τ) = τ`). -/
theorem cdf_quantile_eq (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1))
    (hc : Continuous F) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) : F (quantile F τ) = τ := by
  refine le_antisymm ?_ (quantile_le_cdf h0 h1 hτ0 hτ1)
  have hev : ∀ᶠ x in 𝓝[<] quantile F τ, F x ≤ τ := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < quantile F τ)
    exact ((lt_quantile_iff h0 h1 hτ0 hτ1 x).mp hx).le
  exact le_of_tendsto ((hc.tendsto _).mono_left nhdsWithin_le_nhds) hev

/-- Uniqueness of the quantile: if `F x = τ` and `F` is strictly smaller to the left of `x`, then
`x = q_τ`. -/
theorem quantile_eq_of_cdf_eq (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1))
    {τ x : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hx : F x = τ) (hstrict : ∀ y < x, F y < F x) :
    quantile F τ = x := by
  refine le_antisymm ((quantile_le_iff h0 h1 hτ0 hτ1 x).mpr hx.ge) ?_
  by_contra h
  have := hstrict _ (not_le.mp h)
  rw [hx] at this
  exact absurd (quantile_le_cdf h0 h1 hτ0 hτ1) (not_le.mpr this)

/-- A law without atoms has a continuous distribution function. -/
theorem quantile_cdf_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ x, μ {x} = 0) : Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have h := (cdf μ).measure_singleton a
  rw [measure_cdf, hμ, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) h

/-- Without atoms, `P(X < x) = P(X ≤ x) = F(x)`. -/
theorem quantile_measureReal_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0)
    (x : ℝ) : μ.real (Set.Iio x) = cdf μ x := by
  rw [cdf_eq_real, measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' (hμ x))]

/-- The **probability integral transform**: if `X ~ μ` and `μ` has no atoms (its distribution
function `F` is continuous) then `F(X)` is uniform on `[0, 1]` (Hansen, §9.6 p-values and §24.12,
p. 804). -/
theorem quantile_pit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hX : HasLaw X μ P) (hμ : ∀ x, μ {x} = 0) :
    HasLaw (fun ω ↦ cdf μ (X ω)) (volume.restrict (Set.Icc 0 1)) P := by
  set G := cdf μ
  have h0 := tendsto_cdf_atBot μ
  have h1 := tendsto_cdf_atTop μ
  have hc := quantile_cdf_continuous μ hμ
  have hG : Measurable G := G.mono.measurable
  have hreal : ∀ u, 0 ≤ u → u < 1 → μ.real (G ⁻¹' Set.Iic u) = u := by
    intro u hu0 hu1
    have hlt : ∀ v, 0 < v → v < 1 → μ.real (G ⁻¹' Set.Iio v) = v := by
      intro v hv0 hv1
      have hset : G ⁻¹' Set.Iio v = Set.Iio (quantile G v) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iio]
        exact (lt_quantile_iff h0 h1 hv0 hv1 x).symm
      rw [hset, quantile_measureReal_Iio μ hμ, cdf_quantile_eq h0 h1 hc hv0 hv1]
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc' ↦ ?_) ?_
    · rcases lt_or_ge c 1 with hc1 | hc1
      · have hm : μ.real (G ⁻¹' Set.Iic u) ≤ μ.real (G ⁻¹' Set.Iio c) :=
          measureReal_mono fun x (hx : G x ≤ u) ↦ (hx.trans_lt hc' : G x < c)
        linarith [hlt c (hu0.trans_lt hc') hc1]
      · exact (measureReal_le_one).trans hc1
    · rcases hu0.eq_or_lt with h | h
      · rw [← h]; exact measureReal_nonneg
      · have hm : μ.real (G ⁻¹' Set.Iio u) ≤ μ.real (G ⁻¹' Set.Iic u) :=
          measureReal_mono fun x (hx : G x < u) ↦ (hx.le : G x ≤ u)
        linarith [hlt u h hu1]
  have hmap : μ.map G = volume.restrict (Set.Icc 0 1) := by
    refine Measure.ext_of_Iic _ _ fun u ↦ ?_
    rw [Measure.map_apply hG measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    rcases lt_or_ge u 0 with hu | hu
    · have e1 : G ⁻¹' Set.Iic u = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
          not_le]
        exact hu.trans_le (cdf_nonneg μ x)
      have e2 : Set.Iic u ∩ Set.Icc 0 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro h1 h2; linarith
      rw [e1, e2, measure_empty, measure_empty]
    rcases lt_or_ge u 1 with hu1 | hu1
    · have e2 : Set.Iic u ∩ Set.Icc 0 1 = Set.Icc 0 u := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hu1.le⟩
      rw [e2, Real.volume_Icc, sub_zero, ← ofReal_measureReal, hreal u hu hu1]
    · have e1 : G ⁻¹' Set.Iic u = Set.univ := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact (cdf_le_one μ x).trans hu1
      have e2 : Set.Iic u ∩ Set.Icc 0 1 = Set.Icc 0 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro ⟨h1, h2⟩; exact ⟨h2.trans hu1, h1, h2⟩
      rw [e1, e2, measure_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  exact HasLaw.fun_comp ⟨hG.aemeasurable, hmap⟩ hX

/-- The **inverse probability integral transform** (the Skorokhod representation): if `U` is
uniform on `[0, 1]` then `q_U(F)` has distribution function `F`, i.e. law `μ`, for every
probability law `μ` on `ℝ` (Hansen, §24.12, p. 804: `Y = q_U`). -/
theorem quantile_inverse_pit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    (hU : HasLaw U (volume.restrict (Set.Icc 0 1)) P) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    HasLaw (fun ω ↦ quantile (cdf μ) (U ω)) μ P := by
  set G := cdf μ
  have h0 := tendsto_cdf_atBot μ
  have h1 := tendsto_cdf_atTop μ
  have hres : volume.restrict (Set.Icc (0 : ℝ) 1) = volume.restrict (Set.Ioo 0 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hmono : MonotoneOn (quantile G) (Set.Ioo 0 1) := fun a ha b hb hab ↦
    quantile_mono h0 h1 ha.1 hb.2 hab
  have hmeas : AEMeasurable (quantile G) (volume.restrict (Set.Icc 0 1)) := by
    rw [hres]; exact aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmono
  have hmap : (volume.restrict (Set.Icc 0 1)).map (quantile G) = μ := by
    have : IsProbabilityMeasure ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (quantile G)) := by
      refine ⟨?_⟩
      rw [Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
      simp
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [Measure.map_apply_of_aemeasurable hmeas measurableSet_Iic, hres,
      Measure.restrict_apply' measurableSet_Ioo, ← ofReal_cdf]
    have hset : quantile G ⁻¹' Set.Iic x ∩ Set.Ioo 0 1 = Set.Iic (G x) ∩ Set.Ioo 0 1 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo]
      constructor
      · rintro ⟨h, hu⟩; exact ⟨(quantile_le_iff h0 h1 hu.1 hu.2 x).mp h, hu⟩
      · rintro ⟨h, hu⟩; exact ⟨(quantile_le_iff h0 h1 hu.1 hu.2 x).mpr h, hu⟩
    rw [hset]
    refine le_antisymm ?_ ?_
    · calc volume (Set.Iic (G x) ∩ Set.Ioo 0 1) ≤ volume (Set.Icc 0 (G x)) :=
            measure_mono fun u hu ↦ ⟨hu.2.1.le, hu.1⟩
        _ = ENNReal.ofReal (G x) := by rw [Real.volume_Icc, sub_zero]
    · calc ENNReal.ofReal (G x) = volume (Set.Ioo 0 (G x)) := by rw [Real.volume_Ioo, sub_zero]
        _ ≤ volume (Set.Iic (G x) ∩ Set.Ioo 0 1) :=
            measure_mono fun u hu ↦ ⟨hu.2.le, hu.1, hu.2.trans_le (cdf_le_one μ x)⟩
  exact HasLaw.fun_comp ⟨hmeas, hmap⟩ hU

/-- Symmetric laws without atoms: `F(−u) = 1 − F(u)` (Hansen, Exercise 5.8, p. 154, for a law
symmetric about zero; Hayashi, p. 39). -/
theorem quantile_cdf_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0)
    (hsymm : μ.map (fun x ↦ -x) = μ) (u : ℝ) : cdf μ (-u) = 1 - cdf μ u := by
  rw [cdf_eq_real, ← hsymm, map_measureReal_apply (by fun_prop) measurableSet_Iic, hsymm]
  have hset : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (-u) = (Set.Iio u)ᶜ := by
    ext x; simp
  rw [hset, probReal_compl_eq_one_sub measurableSet_Iio, quantile_measureReal_Iio μ hμ]

/-- **Critical values**: for a law without atoms and `0 < α < 1`, the critical value
`c = q_{1−α}` has upper-tail probability exactly `α`: `P(X > c) = α` (Hansen, §9.4 and Theorem
9.11, p. 250; Hayashi, p. 42 `F_α`). -/
theorem quantile_upper_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    μ.real (Set.Ioi (quantile (cdf μ) (1 - α))) = α := by
  have hc := cdf_quantile_eq (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ)
    (quantile_cdf_continuous μ hμ) (by linarith : 0 < 1 - α) (by linarith : 1 - α < 1)
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, hc]
  ring

/-- **Two-sided critical values** for a symmetric law without atoms (the `t` test, Hayashi, p. 37
Step 2: `Prob(−t_{α/2} < t < t_{α/2}) = 1 − α`): for `0 < α < 1` the value
`c = q_{1−α/2} > 0` satisfies `P(|X| > c) = α` and `P(−c < X < c) = 1 − α`. -/
theorem quantile_two_sided (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0)
    (hsymm : μ.map (fun x ↦ -x) = μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < quantile (cdf μ) (1 - α / 2) ∧
      μ.real {x | quantile (cdf μ) (1 - α / 2) < |x|} = α ∧
      μ.real (Set.Ioo (-quantile (cdf μ) (1 - α / 2)) (quantile (cdf μ) (1 - α / 2))) =
        1 - α := by
  set c := quantile (cdf μ) (1 - α / 2)
  have h0 := tendsto_cdf_atBot μ
  have h1 := tendsto_cdf_atTop μ
  have hF0 : cdf μ 0 = 1 / 2 := by
    have := quantile_cdf_neg μ hμ hsymm 0
    rw [neg_zero] at this
    linarith
  have hcpos : 0 < c := by
    rw [lt_quantile_iff h0 h1 (by linarith) (by linarith), hF0]
    linarith
  have hupper : μ.real (Set.Ioi c) = α / 2 := by
    have := quantile_upper_tail μ hμ (α := α / 2) (by linarith) (by linarith)
    exact this
  have hFc : cdf μ c = 1 - α / 2 := cdf_quantile_eq h0 h1 (quantile_cdf_continuous μ hμ)
    (by linarith) (by linarith)
  have hlower : μ.real (Set.Iio (-c)) = α / 2 := by
    rw [quantile_measureReal_Iio μ hμ, quantile_cdf_neg μ hμ hsymm, hFc]
    ring
  have hset : {x : ℝ | c < |x|} = Set.Ioi c ∪ Set.Iio (-c) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hdisj : Disjoint (Set.Ioi c) (Set.Iio (-c)) :=
    Set.disjoint_left.mpr fun x (h1 : c < x) (h2 : x < -c) ↦ by linarith
  have htwo : μ.real {x | c < |x|} = α := by
    rw [hset, measureReal_union hdisj measurableSet_Iio, hupper, hlower]
    ring
  refine ⟨hcpos, htwo, ?_⟩
  have hdiff : Set.Iio c \ Set.Iic (-c) = Set.Ioo (-c) c := by
    ext x; simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_Iic, not_le, Set.mem_Ioo]; tauto
  rw [← hdiff, measureReal_sdiff (Set.Iic_subset_Iio.mpr (by linarith))
    measurableSet_Iic, quantile_measureReal_Iio μ hμ, ← cdf_eq_real, quantile_cdf_neg μ hμ hsymm,
    hFc]
  ring

/-- **Hansen, §24.4, p. 792, the definition "`q_τ` is the value such that `P(Y ≤ q_τ) = τ`"
(for `τ ∈ [0, 1]`) is not well posed**: for `Y = 0` (the point mass at `0`) no `q` has
`P(Y ≤ q) = 1/2`, and every `q < 0` solves `P(Y ≤ q) = 0`. The generalised inverse `quantile`
is the corrected definition; it solves the equation when `F` is continuous (`cdf_quantile_eq`)
and the solution is unique when `F` is strictly increasing there (`quantile_eq_of_cdf_eq`). -/
theorem quantile_printed_def_false :
    (∀ q : ℝ, cdf (Measure.dirac 0) q ≠ 1 / 2) ∧
      (∀ q : ℝ, q < 0 → cdf (Measure.dirac 0) q = 0) := by
  have h : ∀ q : ℝ, cdf (Measure.dirac (0 : ℝ)) q = if 0 ≤ q then 1 else 0 := by
    intro q
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    split_ifs with hq <;> simp [hq]
  refine ⟨fun q ↦ ?_, fun q hq ↦ ?_⟩
  · rw [h]; split_ifs <;> norm_num
  · rw [h]; simp [not_le.mpr hq]

end Econometrics.SamplingDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The standard normal density and distribution function

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §5.2, p. 138, Chapters
25 and 27, and Hayashi, *Econometrics* (2000), §§8.1–8.3, pp. 507–521. Mathlib has the Gaussian
law `gaussianReal` and its density `gaussianPDFReal`, but no calculus of `Φ`; this module builds
it.

Defined: the standard normal density `φ` (`normPDF`), distribution function `Φ` (`normCDF`, the
`cdf` of `gaussianReal 0 1`), Hansen's inverse Mills ratio `λ(t) = φ(t)/Φ(t)` (`millsLower`,
Hansen (25.17) and (27.3)) and Hayashi's inverse Mills ratio (hazard function)
`λ(v) = φ(v)/(1 − Φ(v))` (`millsUpper`, Hayashi p. 512). The two are mirror images:
`millsUpper v = millsLower (−v)` (`ncdf_millsUpper_eq`).

Proved: the closed form, positivity, symmetry and derivative `φ' = −xφ` of `φ`; `Φ` as an
integral of `φ`, `Φ(−x) = 1 − Φ(x)`, `0 < Φ < 1`, `Φ' = φ`, strict monotonicity and the limits;
and the partial moments `∫_c^∞ xφ = φ(c)`, `∫_c^∞ x²φ = cφ(c) + 1 − Φ(c)` and their lower-tail
versions, from which the truncated-normal moments (`TruncatedNormal`) follow.
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Filter Topology

/-- The standard normal density `φ(x) = (2π)^{−1/2} exp(−x²/2)` (Hansen, §5.2, p. 138). -/
noncomputable def normPDF (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

/-- The standard normal distribution function `Φ(x) = P(Z ≤ x)`, `Z ~ N(0, 1)` (Hansen, §5.2,
p. 138). -/
noncomputable def normCDF (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-- Hansen's inverse Mills ratio `λ(t) = φ(t)/Φ(t)` (Hansen, (25.17), p. 826, and (27.3),
p. 856). -/
noncomputable def millsLower (t : ℝ) : ℝ := normPDF t / normCDF t

/-- Hayashi's inverse Mills ratio (hazard function) `λ(v) = φ(v)/(1 − Φ(v))` (Hayashi, p. 512,
below (8.2.4)). -/
noncomputable def millsUpper (v : ℝ) : ℝ := normPDF v / (1 - normCDF v)

/-- The closed form of `φ`. -/
theorem ncdf_pdf_eq (x : ℝ) :
    normPDF x = (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [normPDF, gaussianPDFReal_def]

/-- `φ > 0`. -/
theorem ncdf_pdf_pos (x : ℝ) : 0 < normPDF x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

/-- `φ` is even. -/
theorem ncdf_pdf_neg (x : ℝ) : normPDF (-x) = normPDF x := by
  simp only [ncdf_pdf_eq, neg_sq]

/-- `φ(x) ≤ φ(0) = (2π)^{−1/2}`. -/
theorem ncdf_pdf_le (x : ℝ) : normPDF x ≤ (√(2 * Real.pi))⁻¹ := by
  rw [ncdf_pdf_eq]
  have h1 : Real.exp (-(x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  have h2 : 0 ≤ (√(2 * Real.pi))⁻¹ := by positivity
  nlinarith

/-- `φ(0) < 1/2`, since `2π > 4`. -/
theorem ncdf_pdf_lt_half (x : ℝ) : normPDF x < 1 / 2 := by
  refine (ncdf_pdf_le x).trans_lt ?_
  have h4 : (4 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hs : (2 : ℝ) < √(2 * Real.pi) := (Real.lt_sqrt (by norm_num)).2 (by linarith)
  rw [inv_lt_comm₀ (by positivity) (by norm_num)]
  linarith

/-- The derivative of the density: `φ'(x) = −xφ(x)`. -/
theorem ncdf_hasDerivAt_pdf (x : ℝ) : HasDerivAt normPDF (-x * normPDF x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / 2) (-x) x := by
    have h := (hasDerivAt_pow 2 x).const_mul (-1 / 2 : ℝ)
    convert h using 1
    · funext y; ring
    · push_cast; ring
  have he := h1.exp
  have hf : normPDF = fun y ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) := by
    funext y; exact ncdf_pdf_eq y
  rw [hf]
  convert he.const_mul (√(2 * Real.pi))⁻¹ using 1
  ring

/-- `φ` is continuous. -/
theorem ncdf_continuous_pdf : Continuous normPDF :=
  continuous_iff_continuousAt.2 fun x ↦ (ncdf_hasDerivAt_pdf x).continuousAt

/-- Integrability of `xⁿ φ(x)` on the line. -/
theorem ncdf_integrable_pow_mul_pdf (n : ℕ) : Integrable (fun x ↦ x ^ n * normPDF x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    (s := (n : ℝ)) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h2 := h.const_mul (√(2 * Real.pi))⁻¹
  refine h2.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Real.rpow_natCast, ncdf_pdf_eq]
  ring_nf

/-- Integrability of `φ`. -/
theorem ncdf_integrable_pdf : Integrable normPDF := by
  simpa using ncdf_integrable_pow_mul_pdf 0

/-- Integrals against `N(0, 1)` are Lebesgue integrals against `φ`, on any measurable set. -/
theorem ncdf_setIntegral_eq {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ x in s, f x ∂(gaussianReal 0 1) = ∫ x in s, normPDF x * f x := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, restrict_withDensity hs,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF, normPDF]

/-- The probability of a measurable set under `N(0, 1)` is the integral of `φ` over it. -/
theorem ncdf_measureReal_eq {s : Set ℝ} (hs : MeasurableSet s) :
    (gaussianReal 0 1).real s = ∫ x in s, normPDF x := by
  have h := ncdf_setIntegral_eq hs (fun _ ↦ 1)
  simp only [mul_one, integral_const, smul_eq_mul] at h
  rw [measureReal_restrict_apply_univ] at h
  exact h

/-- `Φ(x) = ∫_{−∞}^x φ`. -/
theorem ncdf_eq_integral (x : ℝ) : normCDF x = ∫ y in Set.Iic x, normPDF y := by
  rw [normCDF, cdf_eq_real, ncdf_measureReal_eq measurableSet_Iic]

/-- `1 − Φ(x) = ∫_x^∞ φ`. -/
theorem ncdf_one_sub_eq_integral (x : ℝ) : 1 - normCDF x = ∫ y in Set.Ioi x, normPDF y := by
  rw [normCDF, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic,
    ncdf_measureReal_eq measurableSet_Ioi]

/-- `N(0, 1)` has no atoms. -/
theorem ncdf_singleton (x : ℝ) : gaussianReal 0 1 {x} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measure_singleton x

/-- Symmetry: `Φ(−x) = 1 − Φ(x)`. -/
theorem ncdf_neg (x : ℝ) : normCDF (-x) = 1 - normCDF x := by
  have hs : (gaussianReal 0 1).map (fun x ↦ -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  exact quantile_cdf_neg _ ncdf_singleton hs x

/-- `Φ` is continuous. -/
theorem ncdf_continuous : Continuous normCDF :=
  quantile_cdf_continuous _ ncdf_singleton

/-- `Φ(b) − Φ(a) = ∫_a^b φ`. -/
theorem ncdf_sub_eq_intervalIntegral (a b : ℝ) :
    normCDF b - normCDF a = ∫ y in a..b, normPDF y := by
  rw [ncdf_eq_integral, ncdf_eq_integral]
  exact intervalIntegral.integral_Iic_sub_Iic ncdf_integrable_pdf.integrableOn
    ncdf_integrable_pdf.integrableOn

/-- `Φ' = φ`. -/
theorem ncdf_hasDerivAt (x : ℝ) : HasDerivAt normCDF (normPDF x) x := by
  have h : normCDF = fun y ↦ normCDF 0 + ∫ t in (0 : ℝ)..y, normPDF t := by
    funext y; rw [← ncdf_sub_eq_intervalIntegral]; ring
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right
    (ncdf_continuous_pdf.intervalIntegrable _ _)
    ncdf_continuous_pdf.aestronglyMeasurable.stronglyMeasurableAtFilter
    ncdf_continuous_pdf.continuousAt).const_add _

/-- `Φ` is strictly increasing. -/
theorem ncdf_strictMono : StrictMono normCDF :=
  strictMono_of_hasDerivAt_pos ncdf_hasDerivAt ncdf_pdf_pos

/-- `Φ(x) → 0` as `x → −∞`. -/
theorem ncdf_tendsto_atBot : Tendsto normCDF atBot (𝓝 0) := tendsto_cdf_atBot _

/-- `Φ(x) → 1` as `x → ∞`. -/
theorem ncdf_tendsto_atTop : Tendsto normCDF atTop (𝓝 1) := tendsto_cdf_atTop _

/-- `0 < Φ(x)`. -/
theorem ncdf_pos (x : ℝ) : 0 < normCDF x := by
  have h := ncdf_strictMono (show x - 1 < x by linarith)
  have h0 : 0 ≤ normCDF (x - 1) := cdf_nonneg _ _
  linarith

/-- `Φ(x) < 1`. -/
theorem ncdf_lt_one (x : ℝ) : normCDF x < 1 := by
  have h := ncdf_pos (-x)
  rw [ncdf_neg] at h
  linarith

/-- `Φ(0) = 1/2`. -/
theorem ncdf_zero : normCDF 0 = 1 / 2 := by
  have h := ncdf_neg 0
  rw [neg_zero] at h
  linarith

/-- Hayashi's ratio is the mirror image of Hansen's: `φ(v)/(1 − Φ(v)) = λ(−v)`. -/
theorem ncdf_millsUpper_eq (v : ℝ) : millsUpper v = millsLower (-v) := by
  rw [millsUpper, millsLower, ncdf_pdf_neg, ncdf_neg]

/-- `λ(t) = φ(t)/Φ(t) > 0`. -/
theorem ncdf_millsLower_pos (t : ℝ) : 0 < millsLower t :=
  div_pos (ncdf_pdf_pos t) (ncdf_pos t)

/-- `φ(v)/(1 − Φ(v)) > 0`. -/
theorem ncdf_millsUpper_pos (v : ℝ) : 0 < millsUpper v := by
  rw [ncdf_millsUpper_eq]; exact ncdf_millsLower_pos _

/-- The first partial moment on the upper tail: `∫_c^∞ xφ(x) dx = φ(c)`. -/
theorem ncdf_integral_Ioi_mul (c : ℝ) : ∫ x in Set.Ioi c, x * normPDF x = normPDF c := by
  have hd : ∀ x ∈ Set.Ioi c, HasDerivAt (fun y ↦ -normPDF y) (x * normPDF x) x := fun x _ ↦ by
    convert (ncdf_hasDerivAt_pdf x).neg using 1
    ring
  have hlim : Tendsto (fun y ↦ -normPDF y) atTop (𝓝 0) := by
    have h := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := c)
      (fun x _ ↦ ncdf_hasDerivAt_pdf x)
      (by simpa [neg_mul] using (ncdf_integrable_pow_mul_pdf 1).neg.integrableOn)
      ncdf_integrable_pdf.integrableOn
    simpa using h.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (ncdf_continuous_pdf.neg.continuousWithinAt) hd
    (by simpa using (ncdf_integrable_pow_mul_pdf 1).integrableOn) hlim]
  simp

/-- `xφ(x) → 0` as `x → ∞`. -/
theorem ncdf_tendsto_mul_pdf_atTop : Tendsto (fun x ↦ x * normPDF x) atTop (𝓝 0) := by
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun y ↦ y * normPDF y)
      (normPDF x - x ^ 2 * normPDF x) x := fun x _ ↦ by
    convert (hasDerivAt_id' x).mul (ncdf_hasDerivAt_pdf x) using 1
    ring
  exact tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd
    (ncdf_integrable_pdf.sub (ncdf_integrable_pow_mul_pdf 2)).integrableOn
    (by simpa using (ncdf_integrable_pow_mul_pdf 1).integrableOn)

/-- The second partial moment on the upper tail: `∫_c^∞ x²φ(x) dx = cφ(c) + 1 − Φ(c)`. -/
theorem ncdf_integral_Ioi_sq (c : ℝ) :
    ∫ x in Set.Ioi c, x ^ 2 * normPDF x = c * normPDF c + (1 - normCDF c) := by
  have hd : ∀ x ∈ Set.Ioi c, HasDerivAt (fun y ↦ -(y * normPDF y))
      (x ^ 2 * normPDF x - normPDF x) x := fun x _ ↦ by
    convert ((hasDerivAt_id' x).mul (ncdf_hasDerivAt_pdf x)).neg using 1
    ring
  have hint : IntegrableOn (fun x ↦ x ^ 2 * normPDF x - normPDF x) (Set.Ioi c) :=
    ((ncdf_integrable_pow_mul_pdf 2).sub ncdf_integrable_pdf).integrableOn
  have hc : Continuous (fun y ↦ -(y * normPDF y)) := (continuous_id'.mul ncdf_continuous_pdf).neg
  have hl : Tendsto (fun y ↦ -(y * normPDF y)) atTop (𝓝 0) := by
    simpa using ncdf_tendsto_mul_pdf_atTop.neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd hint hl
  rw [integral_sub (ncdf_integrable_pow_mul_pdf 2).integrableOn
    ncdf_integrable_pdf.integrableOn, ← ncdf_one_sub_eq_integral] at h
  linarith

/-- The first partial moment on the lower tail: `∫_{−∞}^c xφ(x) dx = −φ(c)`. -/
theorem ncdf_integral_Iic_mul (c : ℝ) : ∫ x in Set.Iic c, x * normPDF x = -normPDF c := by
  have h := integral_comp_neg_Ioi (-c) (fun x ↦ x * normPDF x)
  simp only [neg_neg, neg_mul, ncdf_pdf_neg, integral_neg] at h
  rw [← h, ncdf_integral_Ioi_mul, ncdf_pdf_neg]

/-- The second partial moment on the lower tail: `∫_{−∞}^c x²φ(x) dx = Φ(c) − cφ(c)`. -/
theorem ncdf_integral_Iic_sq (c : ℝ) :
    ∫ x in Set.Iic c, x ^ 2 * normPDF x = normCDF c - c * normPDF c := by
  have h := integral_comp_neg_Ioi (-c) (fun x ↦ x ^ 2 * normPDF x)
  simp only [neg_neg, neg_sq, ncdf_pdf_neg] at h
  rw [← h, ncdf_integral_Ioi_sq, ncdf_pdf_neg, ncdf_neg]
  ring

end Econometrics.SamplingDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Truncated normal distributions

Shared infrastructure (Foundations F3) for Hayashi, *Econometrics* (2000), §8.2, pp. 511–513
("Truncated Distributions", (8.2.2)–(8.2.4), Review Question 8.2.1, p. 517), and Hansen,
*Econometrics* (2022), §27.3, p. 856 ((27.2)–(27.3)) and Exercise 27.1. The truncated law of
`Y ~ N(μ, σ²)` given `Y > c` is Mathlib's conditional measure `N(μ, σ²)[|(c, ∞)]`; the results hold
for every random variable with that law (`tn_hasLaw_cond`).

Proved, with `σ = √v > 0`, `u = (c − μ)/σ` and the inverse Mills ratios of `NormalCdf`:
* the truncated density (8.2.2) (`tn_cond_eq_withDensity`) and `P(Y > c) = 1 − Φ(u)`
  (`tn_prob_Ioi`);
* the truncated mean and variance (8.2.3)–(8.2.4): `E(Y | Y > c) = μ + σλ(u)`,
  `Var(Y | Y > c) = σ²{1 − λ(u)[λ(u) − u]}` with `λ = φ/(1 − Φ)` (`tn_mean_Ioi`, `tn_var_Ioi`),
  and the second moment of Review Question 8.2.1 (`tn_second_moment_Ioi`);
* the lower tail: `E(Y | Y ≤ c) = μ − σλ(u)`, `Var(Y | Y ≤ c) = σ²{1 − λ(u)[u + λ(u)]}` with
  `λ = φ/Φ` (`tn_mean_Iic`, `tn_var_Iic`);
* positivity: the truncated mean lies beyond the truncation point and the truncated variance is
  positive, i.e. `λ(u) > u` and `0 < λ(u)[λ(u) − u] < 1` (`tn_millsUpper_gt`, `tn_var_factor`,
  and the lower-tail versions), which carry the Mills-ratio bounds of `MillsRatio`;
* Hansen's censored and truncated means (27.2)–(27.3) and `m* < m < m#`
  (`tn_censored_mean`, `tn_truncated_mean`, `tn_mean_order`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Filter Topology NNReal

/-- `N(μ, v)` is the law of `μ + √v Z` for `Z ~ N(0, 1)`. -/
theorem tn_map_std (μ : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun z ↦ μ + √(v : ℝ) * z) = gaussianReal μ v := by
  have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(v : ℝ))
  have h1' : (gaussianReal 0 1).map (fun z ↦ √(v : ℝ) * z) = gaussianReal 0 v := by
    rw [h1, mul_zero]; congr 1; ext; simp [Real.sq_sqrt v.coe_nonneg]
  have hc : (fun z ↦ μ + √(v : ℝ) * z) = (fun y ↦ μ + y) ∘ (fun z ↦ √(v : ℝ) * z) := rfl
  rw [hc, ← Measure.map_map (by fun_prop) (by fun_prop), h1', gaussianReal_map_const_add,
    zero_add]

/-- The affine map `z ↦ μ + σz`, `σ > 0`, is a measurable embedding. -/
theorem tn_measurableEmbedding (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    MeasurableEmbedding (fun z ↦ μ + σ * z) :=
  ((Homeomorph.mulLeft₀ σ hσ.ne').trans (Homeomorph.addLeft μ)).measurableEmbedding

/-- Integrals of `N(μ, v)` over `(c, ∞)` in standard units. -/
theorem tn_setIntegral_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) (f : ℝ → ℝ) :
    ∫ y in Set.Ioi c, f y ∂(gaussianReal μ v) =
      ∫ z in Set.Ioi ((c - μ) / √(v : ℝ)), normPDF z * f (μ + √(v : ℝ) * z) := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [← tn_map_std, (tn_measurableEmbedding μ hσ).setIntegral_map]
  have hpre : (fun z ↦ μ + √(v : ℝ) * z) ⁻¹' Set.Ioi c = Set.Ioi ((c - μ) / √(v : ℝ)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀ hσ]
    constructor <;> intro h <;> linarith
  rw [hpre, ncdf_setIntegral_eq measurableSet_Ioi]

/-- Integrals of `N(μ, v)` over `(−∞, c]` in standard units. -/
theorem tn_setIntegral_Iic (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) (f : ℝ → ℝ) :
    ∫ y in Set.Iic c, f y ∂(gaussianReal μ v) =
      ∫ z in Set.Iic ((c - μ) / √(v : ℝ)), normPDF z * f (μ + √(v : ℝ) * z) := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [← tn_map_std, (tn_measurableEmbedding μ hσ).setIntegral_map]
  have hpre : (fun z ↦ μ + √(v : ℝ) * z) ⁻¹' Set.Iic c = Set.Iic ((c - μ) / √(v : ℝ)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀ hσ]
    constructor <;> intro h <;> linarith
  rw [hpre, ncdf_setIntegral_eq measurableSet_Iic]

/-- Integrals against a conditional measure: `∫ f d(ν[|s]) = ν(s)⁻¹ ∫_s f dν`. -/
theorem tn_integral_cond (ν : Measure ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(ν[|s]) = (ν.real s)⁻¹ * ∫ y in s, f y ∂ν := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    measureReal_def]

/-- The truncation probability: `P(Y > c) = 1 − Φ((c − μ)/σ)`. -/
theorem tn_prob_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal μ v).real (Set.Ioi c) = 1 - normCDF ((c - μ) / √(v : ℝ)) := by
  have h := tn_setIntegral_Ioi μ hv c (fun _ ↦ 1)
  simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h
  rw [h, ncdf_one_sub_eq_integral]

/-- `P(Y ≤ c) = Φ((c − μ)/σ)`. -/
theorem tn_prob_Iic (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal μ v).real (Set.Iic c) = normCDF ((c - μ) / √(v : ℝ)) := by
  have h := tn_setIntegral_Iic μ hv c (fun _ ↦ 1)
  simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h
  rw [h, ncdf_eq_integral]

/-- **Hayashi, (8.2.2)** (p. 512), the density of a truncated random variable: the law of
`Y ~ N(μ, σ²)` given `Y > c` has density `f(y)/P(Y > c)` on `(c, ∞)` and zero elsewhere. -/
theorem tn_cond_eq_withDensity (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal μ v)[|Set.Ioi c] = volume.withDensity
      ((Set.Ioi c).indicator fun y ↦ (gaussianReal μ v (Set.Ioi c))⁻¹ * gaussianPDF μ v y) := by
  rw [ProbabilityTheory.cond, gaussianReal_of_var_ne_zero _ hv,
    restrict_withDensity measurableSet_Ioi,
    ← withDensity_smul _ (measurable_gaussianPDF _ _), ← withDensity_indicator measurableSet_Ioi]
  rfl

/-- The partial first moment: `∫_{(c,∞)} y dN(μ, σ²) = μ(1 − Φ(u)) + σφ(u)`. -/
theorem tn_partial_mean_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y in Set.Ioi c, y ∂(gaussianReal μ v) =
      μ * (1 - normCDF ((c - μ) / √(v : ℝ))) + √(v : ℝ) * normPDF ((c - μ) / √(v : ℝ)) := by
  set u := (c - μ) / √(v : ℝ)
  rw [tn_setIntegral_Ioi μ hv c (fun y ↦ y)]
  have e : ∀ z, normPDF z * (μ + √(v : ℝ) * z) = μ * normPDF z + √(v : ℝ) * (z * normPDF z) :=
    fun z ↦ by ring
  simp_rw [e]
  have i1 : Integrable fun z ↦ z * normPDF z := by simpa using ncdf_integrable_pow_mul_pdf 1
  rw [integral_add (ncdf_integrable_pdf.const_mul μ).integrableOn (i1.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul, ← ncdf_one_sub_eq_integral, ncdf_integral_Ioi_mul]

/-- The partial second moment: `∫_{(c,∞)} y² dN(μ, σ²) = μ²(1 − Φ) + 2μσφ + σ²(uφ + 1 − Φ)`. -/
theorem tn_partial_sq_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y in Set.Ioi c, y ^ 2 ∂(gaussianReal μ v) =
      μ ^ 2 * (1 - normCDF ((c - μ) / √(v : ℝ))) +
        2 * μ * √(v : ℝ) * normPDF ((c - μ) / √(v : ℝ)) +
        (v : ℝ) * ((c - μ) / √(v : ℝ) * normPDF ((c - μ) / √(v : ℝ)) +
          (1 - normCDF ((c - μ) / √(v : ℝ)))) := by
  set u := (c - μ) / √(v : ℝ)
  rw [tn_setIntegral_Ioi μ hv c (fun y ↦ y ^ 2)]
  have hσ2 : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  have e : ∀ z, normPDF z * (μ + √(v : ℝ) * z) ^ 2 =
      μ ^ 2 * normPDF z + 2 * μ * √(v : ℝ) * (z * normPDF z) + (v : ℝ) * (z ^ 2 * normPDF z) :=
    fun z ↦ by linear_combination (normPDF z * z ^ 2) * hσ2
  simp_rw [e]
  have i1 : Integrable fun z ↦ z * normPDF z := by simpa using ncdf_integrable_pow_mul_pdf 1
  have j0 : IntegrableOn (fun z ↦ μ ^ 2 * normPDF z + 2 * μ * √(v : ℝ) * (z * normPDF z))
      (Set.Ioi u) := ((ncdf_integrable_pdf.const_mul _).add (i1.const_mul _)).integrableOn
  rw [integral_add j0 ((ncdf_integrable_pow_mul_pdf 2).const_mul _).integrableOn,
    integral_add (ncdf_integrable_pdf.const_mul _).integrableOn (i1.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul, integral_const_mul, ← ncdf_one_sub_eq_integral,
    ncdf_integral_Ioi_mul, ncdf_integral_Ioi_sq]

/-- `λ(u) > u` for Hayashi's ratio `λ = φ/(1 − Φ)`: the mean of the standard normal truncated
from below at `u` exceeds `u` (Hayashi, p. 513: "`λ(v)` ... asymptotes to `v`"). -/
theorem tn_millsUpper_gt (u : ℝ) : u < millsUpper u := by
  have hQ : 0 < 1 - normCDF u := by linarith [ncdf_lt_one u]
  have hint : IntegrableOn (fun z ↦ (z - u) * normPDF z) (Set.Ioi u) := by
    have i1 : Integrable fun z ↦ z * normPDF z := by simpa using ncdf_integrable_pow_mul_pdf 1
    exact (i1.sub (ncdf_integrable_pdf.const_mul u)).integrableOn.congr_fun
      (fun z _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hpos : 0 < ∫ z in Set.Ioi u, (z - u) * normPDF z := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · have hs : Function.support (fun z ↦ (z - u) * normPDF z) ∩ Set.Ioi u = Set.Ioi u := by
        ext z
        simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi, and_iff_right_iff_imp]
        intro hz
        exact mul_ne_zero (by linarith) (ncdf_pdf_pos z).ne'
      rw [hs, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact mul_nonneg (by simp only [Set.mem_Ioi] at hz; linarith) (ncdf_pdf_pos z).le
  have e : ∫ z in Set.Ioi u, (z - u) * normPDF z = normPDF u - u * (1 - normCDF u) := by
    have i1 : Integrable fun z ↦ z * normPDF z := by simpa using ncdf_integrable_pow_mul_pdf 1
    simp_rw [sub_mul]
    rw [integral_sub i1.integrableOn (ncdf_integrable_pdf.const_mul u).integrableOn,
      integral_const_mul, ncdf_integral_Ioi_mul, ← ncdf_one_sub_eq_integral]
  rw [e] at hpos
  rw [millsUpper, lt_div_iff₀ hQ]
  linarith

/-- The truncated variance is positive: `λ(u)[λ(u) − u] < 1` for `λ = φ/(1 − Φ)`, and the factor
is positive: `0 < λ(u)[λ(u) − u]` (Hayashi, p. 513: "`λ'(v)` is between 0 and 1"). -/
theorem tn_var_factor (u : ℝ) :
    0 < millsUpper u * (millsUpper u - u) ∧ millsUpper u * (millsUpper u - u) < 1 := by
  refine ⟨mul_pos (ncdf_millsUpper_pos u) (by linarith [tn_millsUpper_gt u]), ?_⟩
  set h := millsUpper u
  have hQ : 0 < 1 - normCDF u := by linarith [ncdf_lt_one u]
  have hφ : normPDF u = h * (1 - normCDF u) := by
    simp only [h, millsUpper]; field_simp
  have i1 : Integrable fun z ↦ z * normPDF z := by simpa using ncdf_integrable_pow_mul_pdf 1
  have hint : IntegrableOn (fun z ↦ (z - h) ^ 2 * normPDF z) (Set.Ioi u) := by
    refine ((ncdf_integrable_pow_mul_pdf 2).sub ((i1.const_mul (2 * h)).sub
      (ncdf_integrable_pdf.const_mul (h ^ 2)))).integrableOn.congr_fun
      (fun z _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hpos : 0 < ∫ z in Set.Ioi u, (z - h) ^ 2 * normPDF z := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · have hs : Function.support (fun z ↦ (z - h) ^ 2 * normPDF z) ∩ Set.Ioi u ⊇
          Set.Ioi u \ {h} := by
        intro z ⟨hz, hzh⟩
        refine ⟨mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 hzh)) (ncdf_pdf_pos z).ne', hz⟩
      refine lt_of_lt_of_le ?_ (measure_mono hs)
      rw [measure_sdiff_null (measure_singleton h), Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · exact ae_of_all _ fun z ↦ mul_nonneg (sq_nonneg _) (ncdf_pdf_pos z).le
  have e : ∫ z in Set.Ioi u, (z - h) ^ 2 * normPDF z =
      (1 - normCDF u) * (1 - h * (h - u)) := by
    have e1 : ∀ z, (z - h) ^ 2 * normPDF z =
        z ^ 2 * normPDF z - (2 * h * (z * normPDF z) - h ^ 2 * normPDF z) := fun z ↦ by ring
    simp_rw [e1]
    have j1 : IntegrableOn (fun z ↦ 2 * h * (z * normPDF z) - h ^ 2 * normPDF z) (Set.Ioi u) :=
      ((i1.const_mul _).sub (ncdf_integrable_pdf.const_mul _)).integrableOn
    rw [integral_sub (ncdf_integrable_pow_mul_pdf 2).integrableOn j1,
      integral_sub (i1.const_mul _).integrableOn (ncdf_integrable_pdf.const_mul _).integrableOn,
      integral_const_mul, integral_const_mul, ncdf_integral_Ioi_sq, ncdf_integral_Ioi_mul,
      ← ncdf_one_sub_eq_integral, hφ]
    ring
  rw [e] at hpos
  have := (mul_pos_iff_of_pos_left hQ).1 hpos
  linarith

/-- **Hayashi, (8.2.3)** (p. 512), the mean of the truncated normal distribution: if
`Y ~ N(μ, σ²)` then `E(Y | Y > c) = μ + σλ(u)`, `u = (c − μ)/σ`, `λ = φ/(1 − Φ)`. -/
theorem tn_mean_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y, y ∂((gaussianReal μ v)[|Set.Ioi c]) =
      μ + √(v : ℝ) * millsUpper ((c - μ) / √(v : ℝ)) := by
  rw [tn_integral_cond, tn_partial_mean_Ioi μ hv c, tn_prob_Ioi μ hv c, millsUpper]
  generalize (c - μ) / √(v : ℝ) = u
  have hQ : 0 < 1 - normCDF u := by linarith [ncdf_lt_one u]
  field_simp

/-- **Hayashi, Review Question 8.2.1** (p. 517), the second moment of the truncated normal:
`E(Y² | Y > c) = σ² + μ² + σλ(u)(c + μ)`, `u = (c − μ)/σ`, `λ = φ/(1 − Φ)` (the review question
states it in the reparameterisation `γ = 1/σ`, `δ = β/σ`, `μ = x'β`). -/
theorem tn_second_moment_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y, y ^ 2 ∂((gaussianReal μ v)[|Set.Ioi c]) =
      (v : ℝ) + μ ^ 2 + √(v : ℝ) * millsUpper ((c - μ) / √(v : ℝ)) * (c + μ) := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hσ2 : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  have hcμ : c + μ = 2 * μ + √(v : ℝ) * ((c - μ) / √(v : ℝ)) := by field_simp; ring
  rw [tn_integral_cond, tn_partial_sq_Ioi μ hv c, tn_prob_Ioi μ hv c, millsUpper, hcμ]
  generalize (c - μ) / √(v : ℝ) = u
  generalize √(v : ℝ) = σ at hσ hσ2 ⊢
  have hQ : 0 < 1 - normCDF u := by linarith [ncdf_lt_one u]
  rw [← hσ2]
  field_simp
  ring

/-- Square integrability under a conditioned normal law. -/
theorem tn_memLp_cond (μ : ℝ) (v : ℝ≥0) {s : Set ℝ} (hs : gaussianReal μ v s ≠ 0) :
    MemLp id 2 ((gaussianReal μ v)[|s]) := by
  rw [ProbabilityTheory.cond]
  exact ((memLp_id_gaussianReal 2).restrict s).smul_measure (ENNReal.inv_ne_top.2 hs)

/-- The truncation set `(c, ∞)` has positive `N(μ, σ²)` probability. -/
theorem tn_measure_Ioi_ne_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    gaussianReal μ v (Set.Ioi c) ≠ 0 := by
  intro h
  have h1 := tn_prob_Ioi μ hv c
  rw [measureReal_def, h, ENNReal.toReal_zero] at h1
  linarith [ncdf_lt_one ((c - μ) / √(v : ℝ))]

/-- The truncation set `(−∞, c]` has positive `N(μ, σ²)` probability. -/
theorem tn_measure_Iic_ne_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    gaussianReal μ v (Set.Iic c) ≠ 0 := by
  intro h
  have h1 := tn_prob_Iic μ hv c
  rw [measureReal_def, h, ENNReal.toReal_zero] at h1
  linarith [ncdf_pos ((c - μ) / √(v : ℝ))]

/-- **Hayashi, (8.2.4)** (p. 512), the variance of the truncated normal distribution: if
`Y ~ N(μ, σ²)` then `Var(Y | Y > c) = σ²{1 − λ(u)[λ(u) − u]}`, `u = (c − μ)/σ`,
`λ = φ/(1 − Φ)`. -/
theorem tn_var_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    Var[id; (gaussianReal μ v)[|Set.Ioi c]] = (v : ℝ) * (1 - millsUpper ((c - μ) / √(v : ℝ)) *
      (millsUpper ((c - μ) / √(v : ℝ)) - (c - μ) / √(v : ℝ))) := by
  have := cond_isProbabilityMeasure (μ := gaussianReal μ v) (tn_measure_Ioi_ne_zero μ hv c)
  rw [variance_eq_sub (tn_memLp_cond μ v (tn_measure_Ioi_ne_zero μ hv c))]
  have h2 := tn_second_moment_Ioi μ hv c
  have h1 := tn_mean_Ioi μ hv c
  simp only [Pi.pow_apply, id] at h1 h2 ⊢
  rw [h1, h2]
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hσ2 : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  have hc : c = μ + √(v : ℝ) * ((c - μ) / √(v : ℝ)) := by field_simp; ring
  generalize (c - μ) / √(v : ℝ) = u at hc ⊢
  subst hc
  generalize millsUpper u = h
  generalize √(v : ℝ) = σ at hσ hσ2 ⊢
  rw [← hσ2]
  ring

/-- The partial first moment on the lower tail: `∫_{(−∞,c]} y dN(μ, σ²) = μΦ(u) − σφ(u)`. -/
theorem tn_partial_mean_Iic (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y in Set.Iic c, y ∂(gaussianReal μ v) =
      μ * normCDF ((c - μ) / √(v : ℝ)) - √(v : ℝ) * normPDF ((c - μ) / √(v : ℝ)) := by
  rw [tn_setIntegral_Iic μ hv c (fun y ↦ y)]
  have e : ∀ z, normPDF z * (μ + √(v : ℝ) * z) = μ * normPDF z + √(v : ℝ) * (z * normPDF z) :=
    fun z ↦ by ring
  simp_rw [e]
  have i1 : Integrable fun z ↦ z * normPDF z := by simpa using ncdf_integrable_pow_mul_pdf 1
  rw [integral_add (ncdf_integrable_pdf.const_mul μ).integrableOn (i1.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul, ← ncdf_eq_integral, ncdf_integral_Iic_mul]
  ring

/-- The partial second moment on the lower tail. -/
theorem tn_partial_sq_Iic (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y in Set.Iic c, y ^ 2 ∂(gaussianReal μ v) =
      μ ^ 2 * normCDF ((c - μ) / √(v : ℝ)) - 2 * μ * √(v : ℝ) * normPDF ((c - μ) / √(v : ℝ)) +
        (v : ℝ) * (normCDF ((c - μ) / √(v : ℝ)) -
          (c - μ) / √(v : ℝ) * normPDF ((c - μ) / √(v : ℝ))) := by
  rw [tn_setIntegral_Iic μ hv c (fun y ↦ y ^ 2)]
  have hσ2 : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  have e : ∀ z, normPDF z * (μ + √(v : ℝ) * z) ^ 2 =
      μ ^ 2 * normPDF z + 2 * μ * √(v : ℝ) * (z * normPDF z) + (v : ℝ) * (z ^ 2 * normPDF z) :=
    fun z ↦ by linear_combination (normPDF z * z ^ 2) * hσ2
  simp_rw [e]
  have i1 : Integrable fun z ↦ z * normPDF z := by simpa using ncdf_integrable_pow_mul_pdf 1
  have j0 : IntegrableOn (fun z ↦ μ ^ 2 * normPDF z + 2 * μ * √(v : ℝ) * (z * normPDF z))
      (Set.Iic ((c - μ) / √(v : ℝ))) :=
    ((ncdf_integrable_pdf.const_mul _).add (i1.const_mul _)).integrableOn
  rw [integral_add j0 ((ncdf_integrable_pow_mul_pdf 2).const_mul _).integrableOn,
    integral_add (ncdf_integrable_pdf.const_mul _).integrableOn (i1.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul, integral_const_mul, ← ncdf_eq_integral,
    ncdf_integral_Iic_mul, ncdf_integral_Iic_sq]
  ring

/-- The mean of the normal truncated from above (Hansen, §27.3 and Exercise 27.2; Hayashi's
"more general truncation rules", p. 511): `E(Y | Y ≤ c) = μ − σλ(u)`, `u = (c − μ)/σ`,
`λ = φ/Φ`. -/
theorem tn_mean_Iic (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y, y ∂((gaussianReal μ v)[|Set.Iic c]) =
      μ - √(v : ℝ) * millsLower ((c - μ) / √(v : ℝ)) := by
  rw [tn_integral_cond, tn_partial_mean_Iic μ hv c, tn_prob_Iic μ hv c, millsLower]
  generalize (c - μ) / √(v : ℝ) = u
  have hP : 0 < normCDF u := ncdf_pos u
  field_simp

/-- The variance of the normal truncated from above: `Var(Y | Y ≤ c) = σ²{1 − λ(u)[u + λ(u)]}`,
`u = (c − μ)/σ`, `λ = φ/Φ`. -/
theorem tn_var_Iic (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    Var[id; (gaussianReal μ v)[|Set.Iic c]] = (v : ℝ) * (1 - millsLower ((c - μ) / √(v : ℝ)) *
      ((c - μ) / √(v : ℝ) + millsLower ((c - μ) / √(v : ℝ)))) := by
  have := cond_isProbabilityMeasure (μ := gaussianReal μ v) (tn_measure_Iic_ne_zero μ hv c)
  rw [variance_eq_sub (tn_memLp_cond μ v (tn_measure_Iic_ne_zero μ hv c))]
  have h1 := tn_mean_Iic μ hv c
  simp only [Pi.pow_apply, id] at h1 ⊢
  rw [h1, tn_integral_cond, tn_partial_sq_Iic μ hv c, tn_prob_Iic μ hv c, millsLower]
  have hσ2 : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  generalize (c - μ) / √(v : ℝ) = u
  have hP : 0 < normCDF u := ncdf_pos u
  generalize √(v : ℝ) = σ at hσ2 ⊢
  rw [← hσ2]
  field_simp
  ring

/-- The lower-tail bounds `0 < λ(t)[t + λ(t)] < 1` for Hansen's `λ = φ/Φ`: the variance of the
standard normal truncated from above at `t` is `1 − λ(t)[t + λ(t)] ∈ (0, 1)` (Hansen, §25.5,
p. 816: `H_probit(x) = λ(x)(x + λ(x)) > 0`). -/
theorem tn_millsLower_factor (t : ℝ) :
    0 < millsLower t * (t + millsLower t) ∧ millsLower t * (t + millsLower t) < 1 := by
  have h := tn_var_factor (-t)
  rw [ncdf_millsUpper_eq, neg_neg, sub_neg_eq_add, add_comm] at h
  exact h

/-- `t + λ(t) > 0` for Hansen's `λ = φ/Φ`: the mean `−λ(t)` of the standard normal truncated
from above at `t` is below `t`. -/
theorem tn_millsLower_add_pos (t : ℝ) : 0 < t + millsLower t := by
  have h := tn_millsUpper_gt (-t)
  rw [ncdf_millsUpper_eq, neg_neg] at h
  linarith

/-- Random-variable form of (8.2.2)–(8.2.4): if `Y` has law `ν` then, given `Y ∈ s`, `Y` has
law `ν[|s]`. -/
theorem tn_hasLaw_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {ν : Measure ℝ} (hY : HasLaw Y ν P) (hYm : Measurable Y) {s : Set ℝ} (hs : MeasurableSet s) :
    HasLaw Y (ν[|s]) (P[|Y ⁻¹' s]) := by
  refine ⟨hYm.aemeasurable, ?_⟩
  ext t ht
  rw [Measure.map_apply hYm ht, ProbabilityTheory.cond_apply' (hYm ht),
    ProbabilityTheory.cond_apply' ht, ← hY.map_eq, Measure.map_apply hYm hs,
    Measure.map_apply hYm (hs.inter ht), Set.preimage_inter]

/-- **Hayashi, (8.2.3)–(8.2.4)** (p. 512) for a random variable `y ~ N(μ₀, σ₀²)`:
`E(y | y > c) = μ₀ + σ₀λ(v)` and `Var(y | y > c) = σ₀²{1 − λ(v)[λ(v) − v]}`,
`v = (c − μ₀)/σ₀`, `λ = φ/(1 − Φ)`. -/
theorem tn_hayashi_8_2_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {μ : ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hY : HasLaw Y (gaussianReal μ v) P) (hYm : Measurable Y) (c : ℝ) :
    ∫ ω, Y ω ∂(P[|Y ⁻¹' Set.Ioi c]) = μ + √(v : ℝ) * millsUpper ((c - μ) / √(v : ℝ)) ∧
      Var[Y; P[|Y ⁻¹' Set.Ioi c]] = (v : ℝ) * (1 - millsUpper ((c - μ) / √(v : ℝ)) *
        (millsUpper ((c - μ) / √(v : ℝ)) - (c - μ) / √(v : ℝ))) := by
  have h := tn_hasLaw_cond hY hYm (measurableSet_Ioi (a := c))
  refine ⟨?_, ?_⟩
  · rw [← tn_mean_Ioi μ hv c]
    exact h.integral_eq
  · rw [h.variance_eq, tn_var_Ioi μ hv c]

/-- **Hansen, (27.3)** (p. 856), the truncated mean: if `Y* ~ N(μ, σ²)` then
`E(Y* | Y* > 0) = μ + σλ(μ/σ)` with Hansen's inverse Mills ratio `λ = φ/Φ`. -/
theorem tn_truncated_mean (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ y, y ∂((gaussianReal μ v)[|Set.Ioi 0]) = μ + √(v : ℝ) * millsLower (μ / √(v : ℝ)) := by
  rw [tn_mean_Ioi μ hv 0, ncdf_millsUpper_eq, zero_sub, neg_div, neg_neg]

/-- **Hansen, (27.2)** (p. 856), the censored mean: if `Y* ~ N(μ, σ²)` then
`E[max(Y*, 0)] = μΦ(μ/σ) + σφ(μ/σ)`. -/
theorem tn_censored_mean (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ y, max y 0 ∂(gaussianReal μ v) =
      μ * normCDF (μ / √(v : ℝ)) + √(v : ℝ) * normPDF (μ / √(v : ℝ)) := by
  have e : (fun y : ℝ ↦ max y 0) = (Set.Ioi 0).indicator (fun y ↦ y) := by
    funext y
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (show y ∈ Set.Ioi 0 from hy), max_eq_left hy.le]
    · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi 0 from hy), max_eq_right (not_lt.1 hy)]
  rw [e, integral_indicator measurableSet_Ioi, tn_partial_mean_Ioi μ hv 0, zero_sub, neg_div,
    ncdf_neg, ncdf_pdf_neg, sub_sub_cancel]

/-- **Hansen, §27.3** (p. 856), `m*(x) < m(x) < m#(x)`: the uncensored mean `μ` is strictly below
the censored mean (27.2), which is strictly below the truncated mean (27.3). (Hansen states the
weak inequalities, strict when the censoring probability is positive; for the normal it always
is.) -/
theorem tn_mean_order (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    μ < μ * normCDF (μ / √(v : ℝ)) + √(v : ℝ) * normPDF (μ / √(v : ℝ)) ∧
      μ * normCDF (μ / √(v : ℝ)) + √(v : ℝ) * normPDF (μ / √(v : ℝ)) <
        μ + √(v : ℝ) * millsLower (μ / √(v : ℝ)) := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hμ : μ = √(v : ℝ) * (μ / √(v : ℝ)) := by field_simp
  generalize μ / √(v : ℝ) = a at hμ ⊢
  subst hμ
  have hP := ncdf_pos a
  have hP1 := ncdf_lt_one a
  have hf := ncdf_pdf_pos a
  -- `φ(a) > −aΦ(a)`, i.e. `a + λ(a) > 0`
  have h1 : 0 < a * normCDF a + normPDF a := by
    have := tn_millsLower_add_pos a
    rw [millsLower] at this
    have := mul_pos this hP
    rwa [add_mul, div_mul_cancel₀ _ hP.ne'] at this
  -- `φ(a) > a(1 − Φ(a))`, i.e. `λ_upper(−a) > −a` mirrored
  have h2 : a * (1 - normCDF a) < normPDF a := by
    have := tn_millsUpper_gt a
    rw [millsUpper, lt_div_iff₀ (by linarith)] at this
    exact this
  constructor
  · nlinarith
  · rw [millsLower]
    have e : √(v : ℝ) * a + √(v : ℝ) * (normPDF a / normCDF a) -
        (√(v : ℝ) * a * normCDF a + √(v : ℝ) * normPDF a) =
          √(v : ℝ) * (1 - normCDF a) * (a * normCDF a + normPDF a) / normCDF a := by
      field_simp
    have : 0 < √(v : ℝ) * (1 - normCDF a) * (a * normCDF a + normPDF a) / normCDF a := by
      apply div_pos _ hP
      exact mul_pos (mul_pos hσ (by linarith)) h1
    linarith

end Econometrics.SamplingDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Mills ratios and the log-concavity of `Φ`

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §25.5, pp. 816–817,
(25.17) and the proof of Theorem 25.2, p. 826, Exercise 25.6, p. 827, and §§27.3–27.5; and Hayashi,
*Econometrics* (2000), §8.2, p. 513, (8.2.5), and §8.3. Hansen's inverse Mills ratio is
`λ(t) = φ(t)/Φ(t)` (`millsLower`), Hayashi's is `λ(v) = φ(v)/(1 − Φ(v))` (`millsUpper`); they are
mirror images (`ncdf_millsUpper_eq`).

Proved:
* Hansen, Exercise 25.6: `(log Φ)' = λ` and `−(log Φ)'' = λ(t + λ)` (`mills_hasDerivAt_logCdf`,
  `mills_deriv_logCdf`, `mills_hasDerivAt_deriv_logCdf`), with `0 < λ(t + λ) < 1`
  (`mills_lower_factor`); Hayashi, (8.2.5): `λ' = λ(λ − v)`, `0 < λ' < 1`
  (`mills_hasDerivAt_upper`, `mills_upper_deriv_bounds`);
* monotonicity: Hansen's `λ` is strictly decreasing and Hayashi's strictly increasing
  (`mills_lower_strictAnti`, `mills_upper_strictMono`), and Hayashi's asymptotes: `λ(v) − v → 0`
  as `v → ∞` and `λ(v) → 0` as `v → −∞` (`mills_upper_sub_tendsto`, `mills_upper_tendsto_atBot`);
* the bounds `v < λ(v) ≤ (v + √(v² + 4))/2` (Birnbaum, `mills_upper_le`) and
  `λ(v) ≥ (3v + √(v² + 8))/4` for `v > −1` (Sampford, `mills_upper_ge_sampford`), hence Sampford's
  inequality `(λ − v)(2λ − v) ≥ 1` (`mills_sampford`), hence the convexity of both ratios that
  Hayashi asserts (p. 513) (`mills_upper_convexOn`, `mills_lower_convexOn`);
* Hansen, (25.17), p. 826: `λ(t) ≤ 1 + |t|` (`mills_lower_le`), and the consequence
  `−log Φ(t) ≤ log √(2π) + t²/2 + log(1 + |t|) ≤ log √(2π) + t²/2 + |t|` (`mills_neg_log_cdf_le`);
* the strict log-concavity of `Φ` (Hansen, §25.5, pp. 816–817;
  `mills_logCdf_strictConcaveOn`).

Hansen defers the Mills-ratio facts to *Probability and Statistics for Economists*, Theorems
5.7.6–5.7.7; here they are proved from the truncated-normal moments (`TruncatedNormal`) and two
comparison arguments for the tail `1 − Φ`.
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Filter Topology

/-- `φ(x) → 0` as `x → ∞`. -/
theorem mills_pdf_tendsto_atTop : Tendsto normPDF atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ncdf_tendsto_mul_pdf_atTop (Eventually.of_forall fun x ↦ (ncdf_pdf_pos x).le) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  nlinarith [ncdf_pdf_pos x]

/-- `φ(x) → 0` as `x → −∞`. -/
theorem mills_pdf_tendsto_atBot : Tendsto normPDF atBot (𝓝 0) := by
  have h := mills_pdf_tendsto_atTop.comp tendsto_neg_atBot_atTop
  refine h.congr fun x ↦ ?_
  simp [ncdf_pdf_neg]

/-- **Hansen, Exercise 25.6 (a)** (p. 827): `(log Φ)'(t) = λ(t) = φ(t)/Φ(t)`. -/
theorem mills_hasDerivAt_logCdf (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (normCDF s)) (millsLower t) t :=
  (ncdf_hasDerivAt t).log (ncdf_pos t).ne'

/-- The derivative of `log Φ` is `λ`, as functions. -/
theorem mills_deriv_logCdf : deriv (fun s ↦ Real.log (normCDF s)) = millsLower :=
  funext fun t ↦ (mills_hasDerivAt_logCdf t).deriv

/-- The derivative of Hansen's ratio: `λ'(t) = −λ(t)(t + λ(t))`. -/
theorem mills_hasDerivAt_lower (t : ℝ) :
    HasDerivAt millsLower (-(millsLower t * (t + millsLower t))) t := by
  have h := (ncdf_hasDerivAt_pdf t).div (ncdf_hasDerivAt t) (ncdf_pos t).ne'
  have hf : millsLower = fun s ↦ normPDF s / normCDF s := rfl
  rw [hf]
  convert h using 1
  have := (ncdf_pos t).ne'
  field_simp
  ring

/-- **Hansen, Exercise 25.6 (b)** (p. 827): `H_probit(t) = −(log Φ)''(t) = λ(t)(t + λ(t))`. -/
theorem mills_hasDerivAt_deriv_logCdf (t : ℝ) :
    HasDerivAt (deriv fun s ↦ Real.log (normCDF s)) (-(millsLower t * (t + millsLower t))) t := by
  rw [mills_deriv_logCdf]
  exact mills_hasDerivAt_lower t

/-- Hansen, §25.5 (p. 816) and Exercise 25.6: `0 < H_probit(t) = λ(t)(t + λ(t)) < 1`. -/
theorem mills_lower_factor (t : ℝ) :
    0 < millsLower t * (t + millsLower t) ∧ millsLower t * (t + millsLower t) < 1 :=
  tn_millsLower_factor t

/-- **Hayashi, (8.2.5)** (p. 513): `λ'(v) = λ(v)(λ(v) − v)` for `λ = φ/(1 − Φ)`. -/
theorem mills_hasDerivAt_upper (v : ℝ) :
    HasDerivAt millsUpper (millsUpper v * (millsUpper v - v)) v := by
  have h := (mills_hasDerivAt_lower (-v)).comp v (hasDerivAt_neg v)
  simp only [Function.comp_def, ← ncdf_millsUpper_eq] at h
  convert h using 1
  ring

/-- Hayashi, p. 513: "its derivative `λ'(v)` is between 0 and 1". -/
theorem mills_upper_deriv_bounds (v : ℝ) :
    0 < millsUpper v * (millsUpper v - v) ∧ millsUpper v * (millsUpper v - v) < 1 :=
  tn_var_factor v

/-- Hansen's `λ = φ/Φ` is strictly decreasing (Hansen, §27.5, p. 858, `λ' < 0`). -/
theorem mills_lower_strictAnti : StrictAnti millsLower :=
  strictAnti_of_deriv_neg fun t ↦ by
    rw [(mills_hasDerivAt_lower t).deriv]
    linarith [(mills_lower_factor t).1]

/-- Hayashi's `λ = φ/(1 − Φ)` is strictly increasing. -/
theorem mills_upper_strictMono : StrictMono millsUpper :=
  strictMono_of_deriv_pos fun v ↦ by
    rw [(mills_hasDerivAt_upper v).deriv]
    exact (mills_upper_deriv_bounds v).1

/-- `λ(v) → 0` as `v → −∞` for `λ = φ/(1 − Φ)` (Hayashi, p. 513). -/
theorem mills_upper_tendsto_atBot : Tendsto millsUpper atBot (𝓝 0) := by
  have h1 : Tendsto (fun v ↦ 1 - normCDF v) atBot (𝓝 1) := by
    simpa using ncdf_tendsto_atBot.const_sub 1
  have h := mills_pdf_tendsto_atBot.div h1 one_ne_zero
  rw [zero_div] at h
  exact h

/-- **Birnbaum's bound**: `λ(v) ≤ (v + √(v² + 4))/2` for `λ = φ/(1 − Φ)`; proved by comparing
`G(v) = 1 − Φ(v) − φ(v)(√(v² + 4) − v)/2` with its limit `0`, `G` being decreasing. -/
theorem mills_upper_le (v : ℝ) : millsUpper v ≤ (v + √(v ^ 2 + 4)) / 2 := by
  set p : ℝ → ℝ := fun w ↦ √(w ^ 2 + 4)
  have hp : ∀ w, 0 < p w := fun w ↦ Real.sqrt_pos.2 (by positivity)
  have hp2 : ∀ w, p w ^ 2 = w ^ 2 + 4 := fun w ↦ Real.sq_sqrt (by positivity)
  have hpd : ∀ w, HasDerivAt p (w / p w) w := fun w ↦ by
    have h := ((hasDerivAt_pow 2 w).add_const 4).sqrt (by positivity)
    convert h using 1
    simp only [p]
    push_cast
    field_simp
  set C : ℝ → ℝ := fun w ↦ (p w - w) / 2
  set G : ℝ → ℝ := fun w ↦ (1 - normCDF w) - normPDF w * C w
  have hGd : ∀ w, HasDerivAt G (normPDF w * (w * C w - 1 - (w / p w - 1) / 2)) w := fun w ↦ by
    have hC : HasDerivAt C ((w / p w - 1) / 2) w := ((hpd w).sub (hasDerivAt_id' w)).div_const 2
    have h := ((ncdf_hasDerivAt w).const_sub 1).sub ((ncdf_hasDerivAt_pdf w).mul hC)
    convert h using 1
    ring
  have hGd_nonpos : ∀ w, normPDF w * (w * C w - 1 - (w / p w - 1) / 2) ≤ 0 := fun w ↦ by
    refine mul_nonpos_of_nonneg_of_nonpos (ncdf_pdf_pos w).le ?_
    have hpw := hp w
    have key : w ^ 3 + 3 * w ≤ p w * (w ^ 2 + 1) := by
      rcases le_or_gt w 0 with hw | hw
      · nlinarith [sq_nonneg w]
      · by_contra hlt
        push Not at hlt
        have h0 : 0 ≤ p w * (w ^ 2 + 1) := by positivity
        have := mul_self_lt_mul_self h0 hlt
        nlinarith [hp2 w]
    simp only [C]
    rw [div_sub_one hpw.ne', show w * ((p w - w) / 2) - 1 - (w - p w) / p w / 2 =
      (w * p w ^ 2 - w ^ 2 * p w - p w - w) / (2 * p w) by field_simp; ring]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have e : w * p w ^ 2 = w * (w ^ 2 + 4) := by rw [hp2]
    nlinarith
  have hanti : Antitone G := antitone_of_hasDerivAt_nonpos hGd hGd_nonpos
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hQ : Tendsto (fun w ↦ 1 - normCDF w) atTop (𝓝 0) := by
      simpa using ncdf_tendsto_atTop.const_sub 1
    have hφC : Tendsto (fun w ↦ normPDF w * C w) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        mills_pdf_tendsto_atTop ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with w hw
        refine mul_nonneg (ncdf_pdf_pos w).le ?_
        have : w ≤ p w := by nlinarith [hp2 w, hp w]
        simp only [C]; linarith
      · filter_upwards [eventually_ge_atTop 0] with w hw
        have h2 : 2 ≤ p w := by nlinarith [hp2 w, hp w]
        have : C w ≤ 1 := by
          simp only [C]
          have : p w - w ≤ 2 := by nlinarith [hp2 w, hp w]
          linarith
        nlinarith [ncdf_pdf_pos w]
    simpa using hQ.sub hφC
  have hG : 0 ≤ G v :=
    le_of_tendsto hlim (eventually_atTop.2 ⟨v, fun w hw ↦ hanti hw⟩)
  have hQ : 0 < 1 - normCDF v := by linarith [ncdf_lt_one v]
  simp only [G, C] at hG
  rw [millsUpper, div_le_iff₀ hQ]
  have hpv := hp v
  have h4 : (p v - v) * (v + p v) = 4 := by nlinarith [hp2 v]
  have hpv' : v < p v := by nlinarith [hp2 v]
  change normPDF v ≤ (v + p v) / 2 * (1 - normCDF v)
  have : normPDF v * (p v - v) / 2 ≤ 1 - normCDF v := by linarith
  nlinarith [ncdf_pdf_pos v]

/-- Hayashi, p. 513: `λ(v)` asymptotes to `v` as `v → ∞`, i.e. `λ(v) − v → 0`
(`λ = φ/(1 − Φ)`). -/
theorem mills_upper_sub_tendsto : Tendsto (fun v ↦ millsUpper v - v) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_inv_atTop_zero (Eventually.of_forall fun v ↦ by linarith [tn_millsUpper_gt v]) ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  have h := mills_upper_le v
  have hq : 0 < √(v ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have hq2 : √(v ^ 2 + 4) ^ 2 = v ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hb : √(v ^ 2 + 4) - v ≤ 2 / v := by
    rw [le_div_iff₀ hv]
    nlinarith
  have : (v + √(v ^ 2 + 4)) / 2 - v ≤ v⁻¹ := by
    have e : 2 / v = 2 * v⁻¹ := by ring
    linarith
  linarith

/-- **Sampford's bound**: `λ(v) ≥ (3v + √(v² + 8))/4` for `v > −1` (`λ = φ/(1 − Φ)`); proved by
comparing `G(v) = φ(v)·4/(3v + √(v² + 8)) − (1 − Φ(v))` with its limit `0`. -/
theorem mills_upper_ge_sampford {v : ℝ} (hv : -1 < v) :
    (3 * v + √(v ^ 2 + 8)) / 4 ≤ millsUpper v := by
  set q : ℝ → ℝ := fun w ↦ √(w ^ 2 + 8)
  have hq : ∀ w, 0 < q w := fun w ↦ Real.sqrt_pos.2 (by positivity)
  have hq2 : ∀ w, q w ^ 2 = w ^ 2 + 8 := fun w ↦ Real.sq_sqrt (by positivity)
  have hqd : ∀ w, HasDerivAt q (w / q w) w := fun w ↦ by
    have h := ((hasDerivAt_pow 2 w).add_const 8).sqrt (by positivity)
    convert h using 1
    simp only [q]
    push_cast
    field_simp
  have hD : ∀ w, -1 < w → 0 < 3 * w + q w := fun w hw ↦ by
    rcases le_or_gt 0 w with h0 | h0
    · linarith [hq w]
    · nlinarith [hq2 w, hq w]
  set S : ℝ → ℝ := fun w ↦ 4 / (3 * w + q w)
  set G : ℝ → ℝ := fun w ↦ normPDF w * S w - (1 - normCDF w)
  have hSd : ∀ w, -1 < w →
      HasDerivAt S (-(4 * (3 + w / q w)) / (3 * w + q w) ^ 2) w := fun w hw ↦ by
    have h := (hasDerivAt_const w (4 : ℝ)).div (((hasDerivAt_id' w).const_mul 3).add (hqd w))
      (hD w hw).ne'
    convert h using 1
    simp only [Pi.add_apply]
    ring
  have hGd : ∀ w, -1 < w → HasDerivAt G
      (normPDF w * (1 - w * S w + -(4 * (3 + w / q w)) / (3 * w + q w) ^ 2)) w := fun w hw ↦ by
    have h := ((ncdf_hasDerivAt_pdf w).mul (hSd w hw)).sub ((ncdf_hasDerivAt w).const_sub 1)
    convert h using 1
    ring
  have hGd_nonpos : ∀ w, -1 < w →
      normPDF w * (1 - w * S w + -(4 * (3 + w / q w)) / (3 * w + q w) ^ 2) ≤ 0 := fun w hw ↦ by
    refine mul_nonpos_of_nonneg_of_nonpos (ncdf_pdf_pos w).le ?_
    have hqw := hq w
    have hDw := hD w hw
    have key : w ^ 3 + 6 * w ≤ q w * (w ^ 2 + 2) := by
      rcases le_or_gt w 0 with h0 | h0
      · nlinarith [sq_nonneg w]
      · by_contra hlt
        push Not at hlt
        have h0' : 0 ≤ q w * (w ^ 2 + 2) := by positivity
        have := mul_self_lt_mul_self h0' hlt
        nlinarith [hq2 w]
    simp only [S]
    generalize hDdef : 3 * w + q w = D at hDw ⊢
    rw [show 1 - w * (4 / D) + -(4 * (3 + w / q w)) / D ^ 2 =
      (q w * D ^ 2 - 4 * w * q w * D - 12 * q w - 4 * w) / (q w * D ^ 2) by
      rw [eq_div_iff (by positivity)]
      field_simp
      ring]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    subst hDdef
    have e : q w * (3 * w + q w) ^ 2 - 4 * w * q w * (3 * w + q w) - 12 * q w - 4 * w =
        2 * (w ^ 3 + 6 * w - q w * (w ^ 2 + 2)) := by
      linear_combination (2 * w + q w) * hq2 w
    linarith
  have hanti : AntitoneOn G (Set.Ici v) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici v) ?_ ?_ ?_
    · exact fun w hw ↦ (hGd w (lt_of_lt_of_le hv hw)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun w hw ↦ (hGd w (hv.trans hw)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro w hw
      rw [(hGd w (hv.trans hw)).deriv]
      exact hGd_nonpos w (hv.trans hw)
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hQ : Tendsto (fun w ↦ 1 - normCDF w) atTop (𝓝 0) := by
      simpa using ncdf_tendsto_atTop.const_sub 1
    have hφS : Tendsto (fun w ↦ normPDF w * S w) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using mills_pdf_tendsto_atTop.const_mul 4) ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with w hw
        exact mul_nonneg (ncdf_pdf_pos w).le (div_nonneg (by norm_num)
          (hD w (by linarith)).le)
      · filter_upwards [eventually_ge_atTop 0] with w hw
        have h1 : 1 ≤ 3 * w + q w := by nlinarith [hq2 w, hq w]
        have : S w ≤ 4 := by
          simp only [S]; rw [div_le_iff₀ (by linarith)]; nlinarith
        nlinarith [ncdf_pdf_pos w]
    simpa using hφS.sub hQ
  have hG : 0 ≤ G v :=
    le_of_tendsto hlim (eventually_atTop.2 ⟨v, fun w hw ↦ hanti (Set.mem_Ici.2 le_rfl) hw hw⟩)
  have hQ : 0 < 1 - normCDF v := by linarith [ncdf_lt_one v]
  simp only [G, S] at hG
  rw [millsUpper, le_div_iff₀ hQ]
  change (3 * v + q v) / 4 * (1 - normCDF v) ≤ normPDF v
  have hDv := hD v hv
  have h1 : 1 - normCDF v ≤ normPDF v * (4 / (3 * v + q v)) := by linarith
  rw [mul_div_assoc', le_div_iff₀ hDv] at h1
  nlinarith

/-- **Sampford's inequality**: `(λ(v) − v)(2λ(v) − v) ≥ 1` for every `v` (`λ = φ/(1 − Φ)`). It is
the statement `λ'' ≥ 0`, i.e. the convexity Hayashi asserts on p. 513. -/
theorem mills_sampford (v : ℝ) : 1 ≤ (millsUpper v - v) * (2 * millsUpper v - v) := by
  have hpos := ncdf_millsUpper_pos v
  rcases le_or_gt v (-1) with hv | hv
  · nlinarith
  · have h := mills_upper_ge_sampford hv
    set q := √(v ^ 2 + 8)
    have hq2 : q ^ 2 = v ^ 2 + 8 := Real.sq_sqrt (by positivity)
    have hq : 0 ≤ q := Real.sqrt_nonneg _
    set u := millsUpper v - v
    have hu : (q - v) / 4 ≤ u := by simp only [u]; linarith
    have hr : 2 * ((q - v) / 4) ^ 2 + v * ((q - v) / 4) = 1 := by nlinarith
    have hr4 : 0 < 4 * ((q - v) / 4) + v := by nlinarith
    have : 2 * millsUpper v - v = 2 * u + v := by simp only [u]; ring
    rw [this]
    nlinarith

/-- The second derivative of `λ = φ/(1 − Φ)`: `λ'' = λ[(λ − v)(2λ − v) − 1]`. -/
theorem mills_hasDerivAt_upper_deriv (v : ℝ) :
    HasDerivAt (fun w ↦ millsUpper w * (millsUpper w - w))
      (millsUpper v * ((millsUpper v - v) * (2 * millsUpper v - v) - 1)) v := by
  have h := (mills_hasDerivAt_upper v).mul ((mills_hasDerivAt_upper v).sub (hasDerivAt_id' v))
  convert h using 1
  simp only [Pi.sub_apply]
  ring

/-- Hayashi, p. 513: "The function `λ(v)` is convex" (`λ = φ/(1 − Φ)`). -/
theorem mills_upper_convexOn : ConvexOn ℝ Set.univ millsUpper := by
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun v _ ↦ (mills_hasDerivAt_upper v).continuousAt.continuousWithinAt)
    (fun v _ ↦ (mills_hasDerivAt_upper v).hasDerivWithinAt)
    (fun v _ ↦ (mills_hasDerivAt_upper_deriv v).hasDerivWithinAt) fun v _ ↦ ?_
  exact mul_nonneg (ncdf_millsUpper_pos v).le (by linarith [mills_sampford v])

/-- Hansen's inverse Mills ratio `λ = φ/Φ` is convex. -/
theorem mills_lower_convexOn : ConvexOn ℝ Set.univ millsLower := by
  have hd2 : ∀ t, HasDerivAt (fun s ↦ -(millsLower s * (s + millsLower s)))
      (millsLower t * ((t + millsLower t) * (t + 2 * millsLower t) - 1)) t := fun t ↦ by
    have h := ((mills_hasDerivAt_lower t).mul
      ((hasDerivAt_id' t).add (mills_hasDerivAt_lower t))).neg
    convert h using 1
    simp only [Pi.add_apply]
    ring
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun t _ ↦ (mills_hasDerivAt_lower t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (mills_hasDerivAt_lower t).hasDerivWithinAt)
    (fun t _ ↦ (hd2 t).hasDerivWithinAt) fun t _ ↦ ?_
  have hs := mills_sampford (-t)
  rw [ncdf_millsUpper_eq, neg_neg] at hs
  refine mul_nonneg (ncdf_millsLower_pos t).le ?_
  nlinarith

/-- **Hansen, (25.17)** (p. 826): `λ(t) = φ(t)/Φ(t) ≤ 1 + |t|` (Hansen cites *Probability and
Statistics for Economists*, Theorem 5.7.6). -/
theorem mills_lower_le (t : ℝ) : millsLower t ≤ 1 + |t| := by
  have h := mills_upper_le (-t)
  rw [ncdf_millsUpper_eq, neg_neg, neg_sq] at h
  have hs : √(t ^ 2 + 4) ≤ |t| + 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs t, abs_nonneg t]
  linarith [neg_le_abs t]

/-- Hansen, proof of Theorem 25.2 (p. 826): `|log Φ(t)| = −log Φ(t) ≤ log √(2π) + t²/2 +
log(1 + |t|) ≤ log √(2π) + t²/2 + |t|`, from (25.17). -/
theorem mills_neg_log_cdf_le (t : ℝ) :
    |Real.log (normCDF t)| = -Real.log (normCDF t) ∧
      -Real.log (normCDF t) ≤ Real.log √(2 * Real.pi) + t ^ 2 / 2 + Real.log (1 + |t|) ∧
      Real.log √(2 * Real.pi) + t ^ 2 / 2 + Real.log (1 + |t|) ≤
        Real.log √(2 * Real.pi) + t ^ 2 / 2 + |t| := by
  have hP := ncdf_pos t
  have hP1 := ncdf_lt_one t
  have hlog : Real.log (normCDF t) < 0 := Real.log_neg hP hP1
  refine ⟨abs_of_neg hlog, ?_, ?_⟩
  · have h1 : normPDF t ≤ (1 + |t|) * normCDF t := by
      have := mills_lower_le t
      rwa [millsLower, div_le_iff₀ hP] at this
    have h2 : Real.log (normPDF t) ≤ Real.log (1 + |t|) + Real.log (normCDF t) := by
      rw [← Real.log_mul (by positivity) hP.ne']
      exact Real.log_le_log (ncdf_pdf_pos t) h1
    have h3 : Real.log (normPDF t) = -Real.log √(2 * Real.pi) - t ^ 2 / 2 := by
      rw [ncdf_pdf_eq, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
        Real.log_exp]
      ring
    linarith
  · have := Real.log_le_sub_one_of_pos (show 0 < 1 + |t| by positivity)
    linarith

/-- Hansen, §25.5 (pp. 816–817): the normal distribution function is (strictly) log-concave. -/
theorem mills_logCdf_strictConcaveOn :
    StrictConcaveOn ℝ Set.univ (fun t ↦ Real.log (normCDF t)) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv convex_univ
    (fun t _ ↦ (mills_hasDerivAt_logCdf t).continuousAt.continuousWithinAt) ?_
  rw [mills_deriv_logCdf]
  exact mills_lower_strictAnti.strictAntiOn _

end Econometrics.SamplingDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Conditional distributions of jointly Gaussian vectors

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), Theorem 5.3.8, p. 141
(conditional normal distributions), §5.4, p. 142, and Chapters 25 and 27 (IV probit, Heckman's
selection model (27.7), Exercise 27.8), and Hayashi, *Econometrics* (2000), §8.2–8.3.

For a jointly Gaussian pair `(X, Y)` with `Σ_XX` nonsingular, with `B = Σ_YX Σ_XX⁻¹` (`gcCoef`)
and the residual `Y − BX` (`gcResid`):
* the residual is uncorrelated with, hence independent of, `X` (`gc_cov_resid`, `gc_indep`) —
  "the usable form" of Theorem 5.3.8;
* its mean is `μ_Y − Bμ_X` and its covariance `Σ_YY − Σ_YX Σ_XX⁻¹ Σ_XY` (`gc_resid_mean`,
  `gc_resid_cov`), and its law is `N(μ_Y − Bμ_X, Σ_YY − Σ_YX Σ_XX⁻¹ Σ_XY)` (`gc_resid_law`);
* **Hansen, Theorem 5.3.8**: the conditional law of `Y` given `X = x`, Mathlib's `condDistrib`,
  is `N(μ_Y + Σ_YX Σ_XX⁻¹(x − μ_X), Σ_YY − Σ_YX Σ_XX⁻¹ Σ_XY)` for almost every `x`
  (`gc_condDistrib`); the theorem's second line, `X | Y`, is the same statement with the roles
  exchanged;
* the bivariate case with correlation `ρ` (`gc_biv_indep`, `gc_biv_resid_law`,
  `gc_biv_condDistrib`): `Y | X = x ~ N(μ_Y + ρ(σ_Y/σ_X)(x − μ_X), σ_Y²(1 − ρ²))`, the form used in
  Heckman's model and the IV probit.

The engine is `gc_condDistrib_add`: if `W ⟂ X` and `Y = W + f(X)` then the conditional law of `Y`
given `X = x` is the law of `W` shifted by `f(x)`.
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace

/-- Conditional laws of independent additive decompositions: if `W ⟂ X` and `Y = W + f(X)`, then
for almost every `x` the conditional law of `Y` given `X = x` is the law of `W` shifted by
`f(x)`. -/
theorem gc_condDistrib_add {Ω β E : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [StandardBorelSpace E] [Nonempty E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} {W : Ω → E} (hX : Measurable X) (hW : Measurable W) (hXW : IndepFun X W P)
    {f : β → E} (hf : Measurable f) :
    ∀ᵐ x ∂(P.map X), condDistrib (fun ω ↦ W ω + f (X ω)) X P x =
      (P.map W).map (fun w ↦ w + f x) := by
  set K : Kernel β E := (Kernel.const β (P.map W) ×ₖ Kernel.deterministic f hf).map
    (fun p : E × E ↦ p.1 + p.2)
  have hK : ∀ x, K x = (P.map W).map (fun w ↦ w + f x) := fun x ↦ by
    rw [Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.const_apply,
      Kernel.deterministic_apply, Measure.prod_dirac,
      Measure.map_map measurable_add (by fun_prop)]
    rfl
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ measurable_add
  have h := condDistrib_ae_eq_of_measure_eq_compProd (μ := P) hX.aemeasurable
    (by fun_prop : AEMeasurable (fun ω ↦ W ω + f (X ω)) P) (κ := K) ?_
  · filter_upwards [h] with x hx
    rw [hx, hK]
  · ext s hs
    have hprod : P.map (fun ω ↦ (X ω, W ω)) = (P.map X).prod (P.map W) :=
      (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hW.aemeasurable).1 hXW
    have hg : Measurable (fun p : β × E ↦ (p.1, p.2 + f p.1)) := by fun_prop
    have e : P.map (fun ω ↦ (X ω, W ω + f (X ω))) =
        (P.map (fun ω ↦ (X ω, W ω))).map (fun p ↦ (p.1, p.2 + f p.1)) := by
      rw [Measure.map_map hg (by fun_prop)]; rfl
    rw [e, hprod, Measure.map_apply hg hs, Measure.prod_apply (hg hs),
      Measure.compProd_apply hs]
    refine lintegral_congr fun x ↦ ?_
    rw [hK, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    rfl

/-- The cross-covariance matrix `Σ_UV = (cov[Uᵢ, Vⱼ])ᵢⱼ` of two random vectors. -/
noncomputable def gcCov {Ω ι κ : Type*} [MeasurableSpace Ω] (U : Ω → EuclideanSpace ℝ ι)
    (V : Ω → EuclideanSpace ℝ κ) (P : Measure Ω) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ U ω i, fun ω ↦ V ω j; P]

/-- The population regression coefficient `B = Σ_YX Σ_XX⁻¹` (Hansen, Theorem 5.3.8). -/
noncomputable def gcCoef {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → EuclideanSpace ℝ κ) (P : Measure Ω) : Matrix κ ι ℝ :=
  gcCov Y X P * (gcCov X X P)⁻¹

/-- The regression residual `Y − BX`. -/
noncomputable def gcResid {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → EuclideanSpace ℝ κ) (P : Measure Ω) :
    Ω → EuclideanSpace ℝ κ :=
  fun ω ↦ Y ω - toLp 2 (gcCoef X Y P *ᵥ ofLp (X ω))

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
  {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}

omit [Fintype κ] in
/-- Coordinates of the residual: `(Y − BX)ⱼ = Yⱼ − ∑ₗ Bⱼₗ Xₗ`. -/
theorem gc_resid_apply (ω : Ω) (j : κ) :
    gcResid X Y P ω j = Y ω j - ∑ l, gcCoef X Y P j l * X ω l := by
  simp [gcResid, mulVec, dotProduct]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- The coordinates of a jointly Gaussian pair are square integrable. -/
theorem gc_memLp [Finite ι] [Finite κ] (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    (∀ i, MemLp (fun ω ↦ X ω i) 2 P) ∧ ∀ j, MemLp (fun ω ↦ Y ω j) 2 P := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  exact ⟨fun i ↦ (hXY.fst.map (EuclideanSpace.proj i)).memLp_two,
    fun j ↦ (hXY.snd.map (EuclideanSpace.proj j)).memLp_two⟩

omit [Fintype κ] in
/-- `cov[Xᵢ, (Y − BX)ⱼ] = 0`: the residual is uncorrelated with `X` when `Σ_XX` is nonsingular. -/
theorem gc_cov_resid [Finite κ] (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXX : IsUnit (gcCov X X P).det) (i : ι) (j : κ) :
    cov[fun ω ↦ X ω i, fun ω ↦ gcResid X Y P ω j; P] = 0 := by
  have := Fintype.ofFinite κ
  have := hXY.isProbabilityMeasure
  obtain ⟨hX2, hY2⟩ := gc_memLp hXY
  set B := gcCoef X Y P with hBdef
  have hZ : MemLp (fun ω ↦ ∑ l, B j l * X ω l) 2 P :=
    memLp_finsetSum _ fun l _ ↦ (hX2 l).const_mul _
  have e1 : cov[fun ω ↦ X ω i, fun ω ↦ gcResid X Y P ω j; P] =
      cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; P] -
        cov[fun ω ↦ X ω i, fun ω ↦ ∑ l, B j l * X ω l; P] := by
    simp_rw [gc_resid_apply]
    exact covariance_fun_sub_right (hX2 i) (hY2 j) hZ
  have e2 : cov[fun ω ↦ X ω i, fun ω ↦ ∑ l, B j l * X ω l; P] =
      ∑ l, B j l * cov[fun ω ↦ X ω i, fun ω ↦ X ω l; P] := by
    rw [covariance_fun_sum_right (X := fun l ω ↦ B j l * X ω l)
      (fun l ↦ (hX2 l).const_mul _) (hX2 i)]
    simp_rw [covariance_const_mul_right]
  have hB : B * gcCov X X P = gcCov Y X P := by
    rw [hBdef, gcCoef, Matrix.mul_assoc, nonsing_inv_mul _ hXX, Matrix.mul_one]
  have h := congrFun (congrFun hB j) i
  simp only [mul_apply, gcCov, of_apply] at h
  rw [e1, e2, covariance_comm (fun ω ↦ X ω i) (fun ω ↦ Y ω j), ← h]
  simp_rw [covariance_comm (fun ω ↦ X ω i)]
  simp

omit [Fintype κ] in
/-- `(X, Y − BX)` is jointly Gaussian. -/
theorem gc_hasGaussianLaw_resid [Finite κ] (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    HasGaussianLaw (fun ω ↦ (X ω, gcResid X Y P ω)) P := by
  have := Fintype.ofFinite κ
  set L := (Matrix.toEuclideanLin (gcCoef X Y P)).toContinuousLinearMap
  set T : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ →L[ℝ]
      EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.snd ℝ _ _ - L.comp (ContinuousLinearMap.fst ℝ _ _))
  exact hXY.map T

omit [Fintype κ] in
/-- **Hansen, Theorem 5.3.8** (p. 141), the usable form: for jointly Gaussian `(X, Y)` with
`Σ_XX` nonsingular, the residual `Y − Σ_YX Σ_XX⁻¹ X` is independent of `X` (uncorrelated jointly
Gaussian vectors are independent, Theorem 5.3.2). -/
theorem gc_indep [Finite κ] (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXX : IsUnit (gcCov X X P).det) : IndepFun X (gcResid X Y P) P := by
  have := Fintype.ofFinite κ
  have hp := gc_hasGaussianLaw_resid hXY
  have hq : HasGaussianLaw (fun ω ↦ (fun i ↦ X ω i, fun j ↦ gcResid X Y P ω j)) P :=
    hp.map_equiv ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).prodCongr
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ ↦ ℝ))
  have h := HasGaussianLaw.indepFun_of_covariance_eval (X := fun i ω ↦ X ω i)
    (Y := fun j ω ↦ gcResid X Y P ω j) hq (gc_cov_resid hXY hXX)
  exact h.comp (WithLp.measurable_toLp 2 _) (WithLp.measurable_toLp 2 _)

/-- The mean of the residual: `E[Y − BX] = μ_Y − Bμ_X`. -/
theorem gc_resid_mean (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    P[gcResid X Y P] = P[Y] - toLp 2 (gcCoef X Y P *ᵥ ofLp P[X]) := by
  set L := (Matrix.toEuclideanLin (gcCoef X Y P)).toContinuousLinearMap
  have e : gcResid X Y P = fun ω ↦ Y ω - L (X ω) := rfl
  rw [e, integral_sub hXY.snd.integrable (L.integrable_comp hXY.fst.integrable),
    L.integral_comp_comm hXY.fst.integrable]
  rfl

omit [Fintype κ] in
/-- The covariance of the residual: `var[Y − BX] = Σ_YY − Σ_YX Σ_XX⁻¹ Σ_XY`. -/
theorem gc_resid_cov [Finite κ] (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXX : IsUnit (gcCov X X P).det) :
    gcCov (gcResid X Y P) (gcResid X Y P) P = gcCov Y Y P - gcCoef X Y P * gcCov X Y P := by
  have := Fintype.ofFinite κ
  have := hXY.isProbabilityMeasure
  obtain ⟨hX2, hY2⟩ := gc_memLp hXY
  set b : κ → ι → ℝ := fun j l ↦ gcCoef X Y P j l
  have hZ : ∀ j, MemLp (fun ω ↦ ∑ l, b j l * X ω l) 2 P := fun j ↦
    memLp_finsetSum _ fun l _ ↦ (hX2 l).const_mul _
  have hWe : ∀ j, (fun ω ↦ gcResid X Y P ω j) = fun ω ↦ Y ω j - ∑ l, b j l * X ω l :=
    fun j ↦ funext fun ω ↦ gc_resid_apply ω j
  have hW : ∀ j, MemLp (fun ω ↦ gcResid X Y P ω j) 2 P := fun j ↦ by
    rw [hWe j]; exact (hY2 j).sub (hZ j)
  ext j j'
  rw [Matrix.sub_apply, Matrix.mul_apply]
  simp only [gcCov, of_apply]
  have e1 : cov[fun ω ↦ gcResid X Y P ω j, fun ω ↦ gcResid X Y P ω j'; P] =
      cov[fun ω ↦ gcResid X Y P ω j, fun ω ↦ Y ω j'; P] -
        cov[fun ω ↦ gcResid X Y P ω j, fun ω ↦ ∑ l, b j' l * X ω l; P] := by
    rw [hWe j']
    exact covariance_fun_sub_right (hW j) (hY2 j') (hZ j')
  have e2 : cov[fun ω ↦ gcResid X Y P ω j, fun ω ↦ ∑ l, b j' l * X ω l; P] = 0 := by
    rw [covariance_fun_sum_right (X := fun l ω ↦ b j' l * X ω l)
      (fun l ↦ (hX2 l).const_mul _) (hW j)]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [covariance_const_mul_right, covariance_comm, gc_cov_resid hXY hXX l j, mul_zero]
  have e3 : cov[fun ω ↦ gcResid X Y P ω j, fun ω ↦ Y ω j'; P] =
      cov[fun ω ↦ Y ω j, fun ω ↦ Y ω j'; P] -
        ∑ l, b j l * cov[fun ω ↦ X ω l, fun ω ↦ Y ω j'; P] := by
    rw [hWe j, covariance_fun_sub_left (hY2 j) (hZ j) (hY2 j'),
      covariance_fun_sum_left (X := fun l ω ↦ b j l * X ω l)
        (fun l ↦ (hX2 l).const_mul _) (hY2 j')]
    simp_rw [covariance_const_mul_left]
  rw [e1, e2, e3, sub_zero]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- A covariance matrix is positive semidefinite. -/
theorem gc_cov_posSemidef [Finite κ] [IsFiniteMeasure P] {U : Ω → EuclideanSpace ℝ κ}
    (hU : ∀ j, MemLp (fun ω ↦ U ω j) 2 P) : (gcCov U U P).PosSemidef := by
  have := Fintype.ofFinite κ
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨IsHermitian.ext fun i j ↦ ?_, fun x ↦ ?_⟩
  · simp [gcCov, covariance_comm]
  · have h := covarianceBilin_self_nonneg (μ := P.map (fun ω ↦ toLp 2 (fun j ↦ U ω j)))
      (toLp 2 x)
    rw [covarianceBilin_apply_pi hU] at h
    simp only [star_trivial, dotProduct, mulVec, gcCov, of_apply, Finset.mul_sum]
    refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    ring

/-- The law of the residual is Gaussian with its mean and covariance:
`Y − BX ~ N(E[Y − BX], var[Y − BX])`. -/
theorem gc_resid_law [DecidableEq κ] (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    P.map (gcResid X Y P) =
      multivariateGaussian (P[gcResid X Y P]) (gcCov (gcResid X Y P) (gcResid X Y P) P) := by
  have := hXY.isProbabilityMeasure
  have hW := (gc_hasGaussianLaw_resid hXY).snd
  have hW2 : ∀ j, MemLp (fun ω ↦ gcResid X Y P ω j) 2 P := fun j ↦
    (hW.map (EuclideanSpace.proj j)).memLp_two
  have hS := gc_cov_posSemidef hW2
  have : IsGaussian (P.map (gcResid X Y P)) := hW.isGaussian_map
  refine IsGaussian.ext ?_ ?_
  · rw [integral_id_multivariateGaussian', integral_map hW.aemeasurable aestronglyMeasurable_id]
    rfl
  · ext u v
    rw [covarianceBilin_multivariateGaussian hS]
    change covarianceBilin (P.map (fun ω ↦ toLp 2 (fun j ↦ gcResid X Y P ω j))) u v = _
    rw [covarianceBilin_apply_pi hW2]
    simp only [dotProduct, mulVec, gcCov, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

omit [DecidableEq ι] [Fintype κ] in
/-- Shifting a multivariate normal: `N(m, S) + c = N(m + c, S)`. -/
theorem gc_map_add_const (m c : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} [DecidableEq κ]
    [Fintype κ] (hS : S.PosSemidef) :
    (multivariateGaussian m S).map (fun w ↦ w + c) = multivariateGaussian (m + c) S := by
  have h := gq_affine m hS c (1 : Matrix κ κ ℝ)
  simp only [one_mulVec, toLp_ofLp, Matrix.one_mul, transpose_one, Matrix.mul_one] at h
  rw [add_comm m c, ← h]
  congr 1
  funext w
  exact add_comm w c

/-- **Hansen, Theorem 5.3.8** (p. 141), conditional normal distributions: if `(X, Y)` is jointly
Gaussian with `Σ_XX > 0`, then for almost every `x` the conditional law of `Y` given `X = x`
(Mathlib's `condDistrib`) is
`N(μ_Y + Σ_YX Σ_XX⁻¹ (x − μ_X), Σ_YY − Σ_YX Σ_XX⁻¹ Σ_XY)`. (Hansen also assumes `Σ_YY > 0`; it
is needed only for the second line of the theorem, `X | Y`, which is this statement with the
roles of `X` and `Y` exchanged.) -/
theorem gc_condDistrib [DecidableEq κ] [IsProbabilityMeasure P]
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXX : (gcCov X X P).PosDef) (hXm : Measurable X) (hYm : Measurable Y) :
    ∀ᵐ x ∂(P.map X), condDistrib Y X P x =
      multivariateGaussian (P[Y] + toLp 2 (gcCoef X Y P *ᵥ ofLp (x - P[X])))
        (gcCov Y Y P - gcCoef X Y P * gcCov X Y P) := by
  have hdet : IsUnit (gcCov X X P).det := isUnit_iff_ne_zero.2 hXX.det_pos.ne'
  set L := (Matrix.toEuclideanLin (gcCoef X Y P)).toContinuousLinearMap
  have hL : ∀ x, L x = toLp 2 (gcCoef X Y P *ᵥ ofLp x) := fun x ↦ rfl
  have hWm : Measurable (gcResid X Y P) := hYm.sub (L.measurable.comp hXm)
  have key := gc_condDistrib_add hXm hWm (gc_indep hXY hdet) L.measurable
  have e : (fun ω ↦ gcResid X Y P ω + L (X ω)) = Y := funext fun ω ↦ by
    simp [gcResid, hL]
  rw [e] at key
  have hW := (gc_hasGaussianLaw_resid hXY).snd
  have hS := gc_cov_posSemidef (P := P) (U := gcResid X Y P) fun j ↦
    (hW.map (EuclideanSpace.proj j)).memLp_two
  filter_upwards [key] with x hx
  rw [hx, gc_resid_law hXY, gc_map_add_const _ _ hS, gc_resid_cov hXY hdet, gc_resid_mean hXY,
    ← hL, ← hL, map_sub]
  abel_nf

/-- The bivariate case of Theorem 5.3.8, the usable form: if `(X, Y)` is a Gaussian pair with
`var X > 0` and `b = cov(Y, X)/var X`, then `Y − bX` is independent of `X`. -/
theorem gc_biv_indep {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX : Var[X; P] ≠ 0) : IndepFun X (fun ω ↦ Y ω - cov[Y, X; P] / Var[X; P] * X ω) P := by
  have := hXY.isProbabilityMeasure
  set b := cov[Y, X; P] / Var[X; P]
  have hp : HasGaussianLaw (fun ω ↦ (X ω, Y ω - b * X ω)) P :=
    hXY.map ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - b • ContinuousLinearMap.fst ℝ ℝ ℝ))
  refine hp.indepFun_of_covariance_eq_zero ?_
  have hX2 := hXY.fst.memLp_two
  have hY2 := hXY.snd.memLp_two
  rw [covariance_fun_sub_right hX2 hY2 (hX2.const_mul b), covariance_const_mul_right,
    covariance_self hX2.aemeasurable, covariance_comm]
  simp only [b]
  field_simp
  ring

/-- The bivariate case of Theorem 5.3.8, the law of the residual: `Y − bX ~ N(μ_Y − bμ_X,
σ_Y² − σ_XY²/σ_X²)`. -/
theorem gc_biv_resid_law {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX : Var[X; P] ≠ 0) :
    HasLaw (fun ω ↦ Y ω - cov[Y, X; P] / Var[X; P] * X ω)
      (gaussianReal (P[Y] - cov[Y, X; P] / Var[X; P] * P[X])
        (Var[Y; P] - cov[X, Y; P] ^ 2 / Var[X; P]).toNNReal) P := by
  have := hXY.isProbabilityMeasure
  set b := cov[Y, X; P] / Var[X; P]
  have hW : HasGaussianLaw (fun ω ↦ Y ω - b * X ω) P :=
    hXY.map (ContinuousLinearMap.snd ℝ ℝ ℝ - b • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hX2 := hXY.fst.memLp_two
  have hY2 := hXY.snd.memLp_two
  refine ⟨hW.aemeasurable, ?_⟩
  have hv : Var[fun ω ↦ Y ω - b * X ω; P] = Var[Y; P] - cov[X, Y; P] ^ 2 / Var[X; P] := by
    rw [← covariance_self hW.aemeasurable,
      covariance_fun_sub_fun_sub hY2 (hX2.const_mul b) hY2 (hX2.const_mul b)]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right]
    rw [covariance_self hY2.aemeasurable, covariance_self hX2.aemeasurable,
      covariance_comm X Y]
    simp only [b]
    field_simp
    ring
  rw [hW.map_eq_gaussianReal, integral_sub (hY2.integrable one_le_two)
    ((hX2.integrable one_le_two).const_mul b), integral_const_mul, hv]

/-- **Hansen, Theorem 5.3.8**, bivariate case: if `(X, Y)` is a Gaussian pair with
`var X > 0`, then for almost every `x` the conditional law of `Y` given `X = x` is
`N(μ_Y + b(x − μ_X), σ_Y² − σ_XY²/σ_X²)`, `b = σ_YX/σ_X²`. With `X := Y` and `Y := S*` this is
Hansen's `S* | Y ~ N(Z'γ + σ₂₁σ⁻²(Y − X'β), 1 − σ₂₁²/σ²)` in Heckman's model ((27.7)). -/
theorem gc_biv_condDistrib [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (hX : Var[X; P] ≠ 0) (hXm : Measurable X)
    (hYm : Measurable Y) :
    ∀ᵐ x ∂(P.map X), condDistrib Y X P x =
      gaussianReal (P[Y] + cov[Y, X; P] / Var[X; P] * (x - P[X]))
        (Var[Y; P] - cov[X, Y; P] ^ 2 / Var[X; P]).toNNReal := by
  set b := cov[Y, X; P] / Var[X; P]
  have key := gc_condDistrib_add (W := fun ω ↦ Y ω - b * X ω) hXm (by fun_prop)
    (gc_biv_indep hXY hX)
    (by fun_prop : Measurable fun x : ℝ ↦ b * x)
  have e : (fun ω ↦ (Y ω - b * X ω) + b * X ω) = Y := funext fun ω ↦ sub_add_cancel _ _
  rw [e] at key
  filter_upwards [key] with x hx
  rw [hx, (gc_biv_resid_law hXY hX).map_eq, gaussianReal_map_add_const]
  congr 1
  ring

/-- The correlation form of the bivariate case: with `ρ = σ_XY/(σ_X σ_Y)`, the slope is
`b = ρσ_Y/σ_X` and the conditional variance is `σ_Y²(1 − ρ²)`, so
`Y | X = x ~ N(μ_Y + ρ(σ_Y/σ_X)(x − μ_X), σ_Y²(1 − ρ²))`. -/
theorem gc_biv_rho {X Y : Ω → ℝ} (hX : 0 < Var[X; P]) (hY : 0 < Var[Y; P]) :
    cov[Y, X; P] / Var[X; P] =
        cov[X, Y; P] / (√Var[X; P] * √Var[Y; P]) * (√Var[Y; P] / √Var[X; P]) ∧
      Var[Y; P] - cov[X, Y; P] ^ 2 / Var[X; P] =
        Var[Y; P] * (1 - (cov[X, Y; P] / (√Var[X; P] * √Var[Y; P])) ^ 2) := by
  have hx := Real.sq_sqrt hX.le
  have hy := Real.sq_sqrt hY.le
  have hx' := Real.sqrt_pos.2 hX
  have hy' := Real.sqrt_pos.2 hY
  rw [covariance_comm Y X]
  generalize √Var[X; P] = sx at hx hx' ⊢
  generalize √Var[Y; P] = sy at hy hy' ⊢
  rw [← hx, ← hy]
  constructor
  · field_simp
  · field_simp

/-- Conditional expectations of independent additive decompositions: if `W ⟂ X` and
`Y = W + g(X)` then `E[Y | X] = E[W] + g(X)` almost surely. -/
theorem gc_condExp_add {β : Type*} [mβ : MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → β} {W : Ω → ℝ} (hX : Measurable X)
    (hW : Measurable W) (hXW : IndepFun X W P) (hWi : Integrable W P) {g : β → ℝ}
    (hg : Measurable g) (hgi : Integrable (fun ω ↦ g (X ω)) P) :
    P[fun ω ↦ W ω + g (X ω) | mβ.comap X] =ᵐ[P] fun ω ↦ P[W] + g (X ω) := by
  have hle : mβ.comap X ≤ (inferInstance : MeasurableSpace Ω) := hX.comap_le
  have h1 := condExp_add hWi hgi (mβ.comap X)
  have h2 : P[W | mβ.comap X] =ᵐ[P] fun _ ↦ P[W] :=
    condExp_indep_eq hW.comap_le hle
      (Measurable.stronglyMeasurable (Measurable.of_comap_le le_rfl))
      ((IndepFun_iff_Indep X W P).1 hXW).symm
  have h3 : P[fun ω ↦ g (X ω) | mβ.comap X] = fun ω ↦ g (X ω) :=
    condExp_of_stronglyMeasurable hle
      ((hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable) hgi
  filter_upwards [h1, h2] with ω h1 h2
  rw [show (fun ω ↦ W ω + g (X ω)) = W + fun ω ↦ g (X ω) from rfl, h1, Pi.add_apply, h2, h3]

/-- Hansen, §5.4 (p. 142), the linear conditional mean of jointly normal variables, bivariate
case: `E[Y | X] = μ_Y + b(X − μ_X)` almost surely, `b = σ_YX/σ_X²`. -/
theorem gc_biv_condExp [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (hX : Var[X; P] ≠ 0) (hXm : Measurable X)
    (hYm : Measurable Y) :
    P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ P[Y] + cov[Y, X; P] / Var[X; P] * (X ω - P[X]) := by
  set b := cov[Y, X; P] / Var[X; P]
  have hX1 := hXY.fst.integrable
  have hY1 := hXY.snd.integrable
  have h := gc_condExp_add (W := fun ω ↦ Y ω - b * X ω) hXm (by fun_prop) (gc_biv_indep hXY hX)
    (hY1.sub (hX1.const_mul b)) (by fun_prop : Measurable fun x : ℝ ↦ b * x) (hX1.const_mul b)
  have e : (fun ω ↦ (Y ω - b * X ω) + b * X ω) = Y := funext fun ω ↦ sub_add_cancel _ _
  rw [e] at h
  filter_upwards [h] with ω hω
  rw [hω, integral_sub hY1 (hX1.const_mul b), integral_const_mul]
  ring

/-- Hansen, §5.4 (p. 142), the linear conditional mean of jointly normal vectors: if `(X, Y)` is
jointly Gaussian with `Σ_XX > 0`, then `E[Yⱼ | X] = (μ_Y + Σ_YX Σ_XX⁻¹(X − μ_X))ⱼ` almost surely
for every coordinate `j`. -/
theorem gc_condExp [IsProbabilityMeasure P] (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hXX : (gcCov X X P).PosDef) (hXm : Measurable X) (hYm : Measurable Y) (j : κ) :
    P[fun ω ↦ Y ω j | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ (P[Y] + toLp 2 (gcCoef X Y P *ᵥ ofLp (X ω - P[X]))) j := by
  have hdet : IsUnit (gcCov X X P).det := isUnit_iff_ne_zero.2 hXX.det_pos.ne'
  set L := (Matrix.toEuclideanLin (gcCoef X Y P)).toContinuousLinearMap
  have hL : ∀ x, L x = toLp 2 (gcCoef X Y P *ᵥ ofLp x) := fun x ↦ rfl
  have hWm : Measurable (gcResid X Y P) := hYm.sub (L.measurable.comp hXm)
  have hW := (gc_hasGaussianLaw_resid hXY).snd
  set pj := EuclideanSpace.proj (𝕜 := ℝ) (ι := κ) j
  have hind : IndepFun X (fun ω ↦ gcResid X Y P ω j) P :=
    (gc_indep hXY hdet).comp measurable_id pj.continuous.measurable
  have h := gc_condExp_add (W := fun ω ↦ gcResid X Y P ω j) (g := fun x ↦ L x j) hXm
    (pj.continuous.measurable.comp hWm) hind (hW.map pj).integrable
    (pj.continuous.measurable.comp L.measurable) (hXY.fst.map (pj.comp L)).integrable
  have e : (fun ω ↦ gcResid X Y P ω j + L (X ω) j) = fun ω ↦ Y ω j := funext fun ω ↦ by
    simp [gcResid, hL]
  rw [e] at h
  filter_upwards [h] with ω hω
  rw [hω]
  have hm : P[fun ω ↦ gcResid X Y P ω j] = (P[gcResid X Y P]) j :=
    pj.integral_comp_comm hW.integrable
  rw [hm, gc_resid_mean hXY, ← hL, ← hL, map_sub]
  simp only [PiLp.add_apply, PiLp.sub_apply]
  ring

/-- Non-vacuity of the bivariate theorems: two independent standard normals form a Gaussian pair
with `var X = 1 ≠ 0`. -/
theorem gc_biv_instance :
    HasGaussianLaw (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
      Var[fun ω : ℝ × ℝ ↦ ω.1; (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 := by
  refine ⟨IsGaussian.hasGaussianLaw_id, ?_⟩
  rw [← variance_id_map measurable_fst.aemeasurable, Measure.map_fst_prod, measure_univ,
    one_smul, variance_id_gaussianReal]
  rfl

end Econometrics.SamplingDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Stein's lemma

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §§28.19–28.20,
pp. 895–897 (shrinkage and the James–Stein estimator, Theorem 28.12, whose proof Hansen defers to
*Probability and Statistics for Economists*, Theorem 15.3; the proof there rests on Stein's
lemma, which this module provides).

Proved:
* the scalar Stein identity: if `Z ~ N(μ, σ²)` and `g` is differentiable with `g'(Z)`, `g(Z)` and
  `(Z − μ)g(Z)` integrable, then `E[(Z − μ)g(Z)] = σ² E[g'(Z)]` (`stein_scalar`); Gaussian
  integration by parts on the line;
* the multivariate (coordinate) Stein identity: if `Z` has independent coordinates
  `Zₖ ~ N(μₖ, σ²)` (the law `N(μ, σ²I)` as a product), then
  `E[(Zᵢ − μᵢ)g(Z)] = σ² E[∂ᵢg(Z)]`, where `g` need only be differentiable in the `i`-th
  coordinate for almost every value of the other coordinates (`stein_coord`) — the generality the
  James–Stein function `x/‖x‖²`, singular at the origin, needs; and the divergence form
  `E[(Z − μ)'g(Z)] = σ² E[∇·g(Z)]` (`stein_div`);
* instances showing the hypotheses are met: `E[(Z − μ)Z] = σ²` (`stein_scalar_id`,
  `stein_coord_id`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory NNReal

/-- The derivative of the normal density: `f'(x) = −((x − μ)/σ²) f(x)`. -/
theorem stein_hasDerivAt_pdf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal μ v) (-((x - μ) / v) * gaussianPDFReal μ v x) x := by
  have hv' : (0 : ℝ) < v := by positivity
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y - μ) ^ 2 / (2 * v)) (-((x - μ) / v)) x := by
    have h := ((hasDerivAt_id' x).sub_const μ).pow 2 |>.neg.div_const (2 * (v : ℝ))
    convert h using 1
    norm_num
    field_simp
  have h2 := h1.exp.const_mul (√(2 * Real.pi * v))⁻¹
  convert h2 using 1
  · exact gaussianPDFReal_def μ v
  · change -((x - μ) / v) * ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v))) = _
    ring

/-- Integrability against `N(μ, σ²)` is Lebesgue integrability against its density. -/
theorem stein_integrable_iff (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (f : ℝ → ℝ) :
    Integrable f (gaussianReal μ v) ↔ Integrable (fun x ↦ gaussianPDFReal μ v x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF]

/-- **Stein's lemma** (the tool behind Hansen, Theorem 28.12, p. 896, proved in *Probability and
Statistics for Economists*, Theorem 15.3): if `Z ~ N(μ, σ²)`, `σ² > 0`, and `g` is
differentiable with `g'(Z)`, `g(Z)` and `(Z − μ)g(Z)` integrable, then
`E[(Z − μ)g(Z)] = σ² E[g'(Z)]`. -/
theorem stein_scalar (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Integrable g' (gaussianReal μ v))
    (hxg : Integrable (fun x ↦ (x - μ) * g x) (gaussianReal μ v))
    (hgi : Integrable g (gaussianReal μ v)) :
    ∫ x, (x - μ) * g x ∂(gaussianReal μ v) = v * ∫ x, g' x ∂(gaussianReal μ v) := by
  have hv' : (0 : ℝ) < v := by positivity
  rw [stein_integrable_iff μ hv] at hg' hxg hgi
  set p := gaussianPDFReal μ v
  have i1 : Integrable (g * fun x ↦ -((x - μ) / v) * p x) := by
    have := hxg.const_mul (-(1 / (v : ℝ)))
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.mul_apply]
    field_simp
  have i2 : Integrable (g' * p) := hg'.congr (ae_of_all _ fun x ↦ by simp [Pi.mul_apply, mul_comm])
  have i3 : Integrable (g * p) := hgi.congr (ae_of_all _ fun x ↦ by simp [Pi.mul_apply, mul_comm])
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ hg x)
    (fun x _ ↦ stein_hasDerivAt_pdf μ hv x) i1 i2 i3
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have e1 : ∫ x, p x * ((x - μ) * g x) = -(v * ∫ x, g x * (-((x - μ) / v) * p x)) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    field_simp
  rw [e1, hibp]
  have e2 : ∫ x, g' x * p x = ∫ x, p x * g' x := by simp_rw [mul_comm]
  rw [e2]
  ring

/-- Non-vacuity of `stein_scalar`: with `g(z) = z` it gives `E[(Z − μ)Z] = σ²`. -/
theorem stein_scalar_id (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, (x - μ) * x ∂(gaussianReal μ v) = v := by
  have hm := memLp_id_gaussianReal (μ := μ) (v := v) 2
  have hi1 : Integrable (fun x : ℝ ↦ x) (gaussianReal μ v) := (memLp_id_gaussianReal 1).integrable
    le_rfl
  have hi2 : Integrable (fun x : ℝ ↦ (x - μ) * x) (gaussianReal μ v) := by
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal μ v) := hm.integrable_sq
    refine (h2.sub (hi1.const_mul μ)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]; ring
  rw [stein_scalar μ hv (g := fun x ↦ x) (g' := fun _ ↦ 1) (fun x ↦ hasDerivAt_id' x)
    (integrable_const 1) hi2 hi1]
  simp

/-- **Stein's lemma, multivariate (coordinate) form** (for Hansen, Theorem 28.12): let `Z` have
independent coordinates `Zₖ ~ N(μₖ, σ²)` (the law `N(μ, σ²I)` on `ℝⁿ⁺¹`, as a product). If for
almost every value `y` of the other coordinates the section `s ↦ g(y with i-th coordinate s)` is
differentiable with derivative `∂ᵢg`, and `(Zᵢ − μᵢ)g(Z)`, `∂ᵢg(Z)` and `g(Z)` are integrable, then
`E[(Zᵢ − μᵢ)g(Z)] = σ² E[∂ᵢg(Z)]`. -/
theorem stein_coord {n : ℕ} (μ : Fin (n + 1) → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (i : Fin (n + 1))
    {g dg : (Fin (n + 1) → ℝ) → ℝ}
    (hd : ∀ᵐ y ∂(Measure.pi fun j : Fin n ↦ gaussianReal (μ (i.succAbove j)) v), ∀ t,
      HasDerivAt (fun s ↦ g (i.insertNth s y)) (dg (i.insertNth t y)) t)
    (h1 : Integrable (fun x ↦ (x i - μ i) * g x) (Measure.pi fun k ↦ gaussianReal (μ k) v))
    (h2 : Integrable dg (Measure.pi fun k ↦ gaussianReal (μ k) v))
    (h3 : Integrable g (Measure.pi fun k ↦ gaussianReal (μ k) v)) :
    ∫ x, (x i - μ i) * g x ∂(Measure.pi fun k ↦ gaussianReal (μ k) v) =
      v * ∫ x, dg x ∂(Measure.pi fun k ↦ gaussianReal (μ k) v) := by
  set γ : Fin (n + 1) → Measure ℝ := fun k ↦ gaussianReal (μ k) v
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp : MeasurePreserving e.symm ((γ i).prod (Measure.pi fun j ↦ γ (i.succAbove j)))
      (Measure.pi γ) := (measurePreserving_piFinSuccAbove γ i).symm
  have he : ∀ z : ℝ × (Fin n → ℝ), e.symm z = i.insertNth z.1 z.2 := fun z ↦ rfl
  have j1 := (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 h1
  have j2 := (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 h2
  have j3 := (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 h3
  rw [← hmp.integral_comp' (fun x ↦ (x i - μ i) * g x), ← hmp.integral_comp' dg,
    integral_prod_symm (fun z ↦ (e.symm z i - μ i) * g (e.symm z)) j1,
    integral_prod_symm (fun z ↦ dg (e.symm z)) j2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hd, j1.prod_left_ae, j2.prod_left_ae, j3.prod_left_ae] with y hy a1 a2 a3
  simp only [Function.comp_apply, he, Fin.insertNth_apply_same] at a1 a2 a3 ⊢
  exact stein_scalar (μ i) hv hy a2 a1 a3

/-- **Stein's lemma, divergence form** (the identity behind Hansen, Theorem 28.12):
for `Z ~ N(μ, σ²I)` as in `stein_coord` and a vector field `g = (gᵢ)` with partial derivatives
`∂ᵢgᵢ`, `E[(Z − μ)'g(Z)] = σ² E[∇·g(Z)]`, `∇·g = ∑ᵢ ∂ᵢgᵢ`. -/
theorem stein_div {n : ℕ} (μ : Fin (n + 1) → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {g dg : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hd : ∀ i, ∀ᵐ y ∂(Measure.pi fun j : Fin n ↦ gaussianReal (μ (i.succAbove j)) v), ∀ t,
      HasDerivAt (fun s ↦ g i (i.insertNth s y)) (dg i (i.insertNth t y)) t)
    (h1 : ∀ i, Integrable (fun x ↦ (x i - μ i) * g i x) (Measure.pi fun k ↦ gaussianReal (μ k) v))
    (h2 : ∀ i, Integrable (dg i) (Measure.pi fun k ↦ gaussianReal (μ k) v))
    (h3 : ∀ i, Integrable (g i) (Measure.pi fun k ↦ gaussianReal (μ k) v)) :
    ∫ x, ∑ i, (x i - μ i) * g i x ∂(Measure.pi fun k ↦ gaussianReal (μ k) v) =
      v * ∫ x, ∑ i, dg i x ∂(Measure.pi fun k ↦ gaussianReal (μ k) v) := by
  rw [integral_finsetSum _ fun i _ ↦ h1 i, integral_finsetSum _ fun i _ ↦ h2 i,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ stein_coord μ hv i (hd i) (h1 i) (h2 i) (h3 i)

/-- Non-vacuity of `stein_coord`: with `g(z) = zᵢ` it gives `E[(Zᵢ − μᵢ)Zᵢ] = σ²`. -/
theorem stein_coord_id {n : ℕ} (μ : Fin (n + 1) → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (i : Fin (n + 1)) :
    ∫ x, (x i - μ i) * x i ∂(Measure.pi fun k ↦ gaussianReal (μ k) v) = v := by
  have hev := measurePreserving_eval (fun k ↦ gaussianReal (μ k) v) i
  have hm := memLp_id_gaussianReal (μ := μ i) (v := v) 2
  have hi1 : Integrable (fun x : ℝ ↦ x) (gaussianReal (μ i) v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hi2 : Integrable (fun x : ℝ ↦ (x - μ i) * x) (gaussianReal (μ i) v) := by
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal (μ i) v) := hm.integrable_sq
    refine (h2.sub (hi1.const_mul (μ i))).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]; ring
  rw [stein_coord μ hv i (g := fun x ↦ x i) (dg := fun _ ↦ 1)
    (ae_of_all _ fun y t ↦ by simpa using hasDerivAt_id' t)
    (hev.integrable_comp_of_integrable hi2) (integrable_const 1)
    (hev.integrable_comp_of_integrable hi1)]
  simp

end Econometrics.SamplingDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Wishart distribution and the normal sample covariance

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §11.17, pp. 328–330
(Definition 11.2, Theorems 11.10–11.12). An `n × m` random matrix `Y` with independent rows
`N(μ, Σ)` is stored as a vector `y : EuclideanSpace ℝ (r × c)` indexed by (row, column), with
law `N(vec μ, Iₙ ⊗ Σ)` (Hansen's notation `vec(Y') ~ N(0, Iₙ ⊗ Σ)`).

Defined: `Y'Y = ∑ᵢ YᵢYᵢ'` (`wishartStat`) and the Wishart law `W_m(n, Σ)` as the law of `Y'Y`
for `Y ~ N(0, Iₙ ⊗ Σ)` (`wishart`, Hansen, Definition 11.2, with the mean `0` the definition
needs).

Proved:
* orthonormal row transformations preserve `N(·, Iₙ ⊗ Σ)` (`wish_rows`), hence the Wishart law
  depends on the rows only through their number (`wish_reindex`), and `c·W_m(n, Σ) = W_m(n, cΣ)`
  (`wish_smul`);
* Hansen, p. 329: `W₁(n, σ²) = σ²χ²ₙ` (`wish_one`);
* **Hansen, Theorem 11.10**: the bias-corrected sample covariance of `n` independent `N(μ, Σ)`
  vectors is `W_m(n − 1, Σ/(n − 1))` (`wish_sampleCov`), and it is independent of the sample mean
  (`wish_mean_indep`);
* **Hansen, Theorem 11.12** for `m = 1`, with the correct scaling: `T² = n(Ȳ − μ)²/s² ~ F(1, n − 1)`
  (`wish_hotelling_one`), and the printed scaling `m/((n − m)(n − 1))` refuted
  (`wish_hotelling_printed_false`);
* Hansen's Definition 11.2 as printed (with a mean `μ`) refuted (`wish_def_printed_false`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Kronecker

/-- `Y'Y = ∑ᵢ YᵢYᵢ'` for an `n × m` matrix `Y` stored as a vector indexed by (row, column). -/
noncomputable def wishartStat {r c : Type*} [Fintype r] (y : EuclideanSpace ℝ (r × c)) :
    Matrix c c ℝ :=
  Matrix.of fun a b ↦ ∑ i, y (i, a) * y (i, b)

/-- **Hansen, Definition 11.2** (p. 329): the Wishart law `W_m(n, Σ)`, the law of `W = Y'Y` for an
`n × m` matrix `Y ~ N(0, Iₙ ⊗ Σ)` (rows indexed by `r`, `n = |r|`). -/
noncomputable def wishart (r : Type*) [Fintype r] [DecidableEq r] {c : Type*} [Fintype c]
    [DecidableEq c] (S : Matrix c c ℝ) : Measure (Matrix c c ℝ) :=
  (multivariateGaussian 0 ((1 : Matrix r r ℝ) ⊗ₖ S)).map wishartStat

variable {r r' c : Type*} [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r'] [Fintype c]
  [DecidableEq c]

omit [DecidableEq r] [Fintype c] [DecidableEq c] in
/-- `wishartStat` is measurable. -/
theorem wish_measurable_stat : Measurable (wishartStat : EuclideanSpace ℝ (r × c) → _) := by
  unfold wishartStat
  fun_prop

/-- Orthonormal row transformations: if `y ~ N(m, Iₙ ⊗ Σ)` and `AA' = I` then
`(A ⊗ I)y ~ N((A ⊗ I)m, I ⊗ Σ)`. -/
theorem wish_rows (m : EuclideanSpace ℝ (r × c)) {S : Matrix c c ℝ} (hS : S.PosSemidef)
    (A : Matrix r' r ℝ) (hA : A * Aᵀ = 1) :
    (multivariateGaussian m ((1 : Matrix r r ℝ) ⊗ₖ S)).map
        (fun y ↦ toLp 2 ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y)) =
      multivariateGaussian (toLp 2 ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp m))
        ((1 : Matrix r' r' ℝ) ⊗ₖ S) := by
  have hIS : ((1 : Matrix r r ℝ) ⊗ₖ S).PosSemidef := PosSemidef.one.kronecker hS
  have h := gq_affine m hIS 0 (A ⊗ₖ (1 : Matrix c c ℝ))
  simp only [zero_add] at h
  rw [h]
  congr 1
  have ht : (A ⊗ₖ (1 : Matrix c c ℝ))ᵀ = Aᵀ ⊗ₖ (1 : Matrix c c ℝ)ᵀ :=
    (kroneckerMap_transpose _ _ _).symm
  rw [ht, transpose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, hA]

omit [DecidableEq r] [Fintype r'] [DecidableEq r'] in
/-- Coordinates of a row transformation: `((A ⊗ I)y)ₖₐ = ∑ᵢ Aₖᵢ yᵢₐ`. -/
theorem wish_kron_mulVec (A : Matrix r' r ℝ) (y : EuclideanSpace ℝ (r × c)) (k : r') (a : c) :
    ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y) (k, a) = ∑ i, A k i * y (i, a) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq r] [DecidableEq r'] in
/-- `Y'Y` after a row transformation: `(AY)'(AY) = Y'(A'A)Y`. -/
theorem wish_stat_rows (A : Matrix r' r ℝ) (y : EuclideanSpace ℝ (r × c)) :
    wishartStat (toLp 2 ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y)) =
      Matrix.of fun a b ↦ ∑ i, ∑ j, (Aᵀ * A) i j * y (i, a) * y (j, b) := by
  ext a b
  simp only [wishartStat, of_apply, wish_kron_mulVec, mul_apply, transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The Wishart law depends on the rows only through their number: `W(r, Σ) = W(r', Σ)` when
`r ≃ r'`. -/
theorem wish_reindex (e : r ≃ r') {S : Matrix c c ℝ} (hS : S.PosSemidef) :
    wishart r S = wishart r' S := by
  set A : Matrix r' r ℝ := Matrix.of fun k i ↦ if i = e.symm k then 1 else 0
  have hA : A * Aᵀ = 1 := by
    ext k k'
    simp only [A, mul_apply, transpose_apply, of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_apply, EmbeddingLike.apply_eq_iff_eq]
    rcases eq_or_ne k k' with h | h
    · simp [h]
    · simp [h, Ne.symm h]
  have hAA : Aᵀ * A = 1 := by
    ext i j
    simp only [A, mul_apply, transpose_apply, of_apply, one_apply]
    rw [Equiv.sum_comp e.symm (fun l ↦ (if i = l then (1 : ℝ) else 0) * if j = l then 1 else 0)]
    simp
  have h := wish_rows 0 hS A hA
  simp only [ofLp_zero, mulVec_zero, toLp_zero] at h
  rw [wishart, wishart, ← h, Measure.map_map wish_measurable_stat (by fun_prop)]
  congr 1
  funext y
  rw [Function.comp_apply, wish_stat_rows, hAA]
  ext a b
  simp [wishartStat, one_apply]

/-- Scaling: `t · W_m(n, Σ) = W_m(n, tΣ)` for `t ≥ 0`. -/
theorem wish_smul {S : Matrix c c ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (wishart r S).map (fun W ↦ t • W) = wishart r (t • S) := by
  have hIS : ((1 : Matrix r r ℝ) ⊗ₖ S).PosSemidef := PosSemidef.one.kronecker hS
  have h := gq_affine (0 : EuclideanSpace ℝ (r × c)) hIS 0 (√t • (1 : Matrix (r × c) (r × c) ℝ))
  have hB : (√t • (1 : Matrix (r × c) (r × c) ℝ)) * ((1 : Matrix r r ℝ) ⊗ₖ S) *
      (√t • (1 : Matrix (r × c) (r × c) ℝ))ᵀ = (1 : Matrix r r ℝ) ⊗ₖ (t • S) := by
    rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, Real.mul_self_sqrt ht, kronecker_smul]
  simp only [ofLp_zero, mulVec_zero, toLp_zero, zero_add, hB] at h
  rw [wishart, wishart, ← h, Measure.map_map (by fun_prop) wish_measurable_stat,
    Measure.map_map wish_measurable_stat (by fun_prop)]
  congr 1
  funext y
  ext a b
  simp only [Function.comp_apply, wishartStat, Matrix.smul_apply, of_apply,
    smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : √t * √t = t := Real.mul_self_sqrt ht
  linear_combination (-(y (i, a) * y (i, b))) * this

/-- Hansen, p. 329: "If `W ~ W₁(n, σ²)` then `W ~ σ²χ²ₙ`." -/
theorem wish_one [Nonempty r] {σ : ℝ} (hσ : 0 < σ) :
    (wishart r (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))).map (fun W ↦ W 0 0) =
      (chiSq (Fintype.card r)).map (fun x ↦ σ ^ 2 * x) := by
  have hK : (1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      σ ^ 2 • (1 : Matrix (r × Fin 1) (r × Fin 1) ℝ) := by
    rw [kronecker_smul, one_kronecker_one]
  set ν := multivariateGaussian (0 : EuclideanSpace ℝ (r × Fin 1))
    (σ ^ 2 • (1 : Matrix (r × Fin 1) (r × Fin 1) ℝ))
  have hZ := gq_normSq (gq_standardise hσ (HasLaw.id (μ := ν)))
  rw [Fintype.card_prod, Fintype.card_fin, mul_one] at hZ
  rw [wishart, hK, Measure.map_map (by fun_prop) wish_measurable_stat, ← hZ.map_eq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  simp only [Function.comp_apply, wishartStat, of_apply, norm_smul, mul_pow,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.isValue]
  have hs : σ ^ 2 * ‖σ⁻¹‖ ^ 2 = 1 := by
    rw [norm_inv, Real.norm_of_nonneg hσ.le]; field_simp
  rw [← mul_assoc, hs, one_mul]
  simp [sq]

/-- The centring matrix `M = Iₙ − 11'/n`. -/
noncomputable def wishCentre (r : Type*) [Fintype r] [DecidableEq r] : Matrix r r ℝ :=
  1 - (Fintype.card r : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)

/-- The sample mean `Ȳ = n⁻¹ ∑ᵢ Yᵢ` of the rows. -/
noncomputable def wishMean {r c : Type*} [Fintype r] (y : EuclideanSpace ℝ (r × c)) (a : c) : ℝ :=
  (Fintype.card r : ℝ)⁻¹ * ∑ i, y (i, a)

/-- The bias-corrected sample covariance `Σ̂ = (n − 1)⁻¹ ∑ᵢ (Yᵢ − Ȳ)(Yᵢ − Ȳ)'` (Hansen, p. 329). -/
noncomputable def wishSampleCov {r c : Type*} [Fintype r] (y : EuclideanSpace ℝ (r × c)) :
    Matrix c c ℝ :=
  Matrix.of fun a b ↦ ((Fintype.card r : ℝ) - 1)⁻¹ *
    ∑ i, (y (i, a) - wishMean y a) * (y (i, b) - wishMean y b)

/-- The mean of the stacked sample when every row has mean `μ`. -/
noncomputable def wishRowMean {r c : Type*} (μ : c → ℝ) : EuclideanSpace ℝ (r × c) :=
  toLp 2 fun p ↦ μ p.2

omit [Fintype r'] [DecidableEq r'] [Fintype c] [DecidableEq c] in
theorem wish_centre_apply (i j : r) :
    wishCentre r i j = (if i = j then 1 else 0) - (Fintype.card r : ℝ)⁻¹ := by
  simp [wishCentre, one_apply]

omit [Fintype r'] [DecidableEq r'] [Fintype c] [DecidableEq c] in
/-- The centring matrix is symmetric. -/
theorem wish_centre_herm : (wishCentre r).IsHermitian := by
  refine IsHermitian.ext fun i j ↦ ?_
  simp only [wish_centre_apply, star_trivial]
  rcases eq_or_ne i j with h | h
  · simp [h]
  · simp [h, Ne.symm h]

omit [Fintype r'] [DecidableEq r'] [Fintype c] [DecidableEq c] in
/-- The rows of the centring matrix sum to zero: `M1 = 0`. -/
theorem wish_centre_rowSum [Nonempty r] (i : r) : ∑ j, wishCentre r i j = 0 := by
  have hn : (Fintype.card r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [wish_centre_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

omit [Fintype r'] [DecidableEq r'] [Fintype c] [DecidableEq c] in
/-- The centring matrix is idempotent. -/
theorem wish_centre_idem [Nonempty r] : wishCentre r * wishCentre r = wishCentre r := by
  have hn : (Fintype.card r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext i j
  simp only [mul_apply, wish_centre_apply, sub_mul, mul_sub, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

omit [Fintype r'] [DecidableEq r'] [Fintype c] [DecidableEq c] in
/-- `tr M = n − 1`. -/
theorem wish_centre_trace [Nonempty r] : (wishCentre r).trace = Fintype.card r - 1 := by
  have hn : (Fintype.card r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [trace, diag, wish_centre_apply, ite_true, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

omit [DecidableEq r'] [Fintype r'] [DecidableEq c] [Fintype c] in
/-- `∑ᵢ (Yᵢₐ − Ȳₐ)(Yᵢ_b − Ȳ_b) = ∑ᵢⱼ Mᵢⱼ Yᵢₐ Yⱼ_b`. -/
theorem wish_centre_sum [Nonempty r] (y : EuclideanSpace ℝ (r × c)) (a b : c) :
    ∑ i, ∑ j, wishCentre r i j * y (i, a) * y (j, b) =
      ∑ i, (y (i, a) - wishMean y a) * (y (i, b) - wishMean y b) := by
  have hn : (Fintype.card r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e1 : ∑ i, ∑ j, wishCentre r i j * y (i, a) * y (j, b) =
      ∑ i, y (i, a) * y (i, b) - (Fintype.card r : ℝ)⁻¹ * ((∑ i, y (i, a)) * ∑ j, y (j, b)) := by
    have hi : ∀ i, ∑ j, wishCentre r i j * y (i, a) * y (j, b) =
        y (i, a) * y (i, b) - (Fintype.card r : ℝ)⁻¹ * (y (i, a) * ∑ j, y (j, b)) := fun i ↦ by
      simp only [wish_centre_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
  have e2 : ∑ i, (y (i, a) - wishMean y a) * (y (i, b) - wishMean y b) =
      ∑ i, y (i, a) * y (i, b) - (Fintype.card r : ℝ)⁻¹ * ((∑ i, y (i, a)) * ∑ j, y (j, b)) := by
    simp only [wishMean, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    field_simp
    ring
  rw [e1, e2]

omit [Fintype r'] [DecidableEq r'] [Fintype c] [DecidableEq c] in
/-- The centring matrix is symmetric, entrywise. -/
theorem wish_centre_symm (i j : r) : wishCentre r i j = wishCentre r j i := by
  simp only [wish_centre_apply]
  rcases eq_or_ne i j with h | h
  · simp [h]
  · simp [h, Ne.symm h]

omit [Fintype r'] [DecidableEq r'] [Fintype c] [DecidableEq c] in
/-- The Helmert-type transformation behind Theorem 11.10: there are `n − 1` orthonormal rows
`A` (`AA' = I`), eigenvectors of the centring matrix `M` with eigenvalue `1`, that reproduce `M`
(`A'A = M`) and annihilate constants (`A1 = 0`). -/
theorem wish_centre_rows [Nonempty r] :
    ∃ A : Matrix (Fin (Fintype.card r - 1)) r ℝ,
      A * Aᵀ = 1 ∧ Aᵀ * A = wishCentre r ∧ ∀ k, ∑ i, A k i = 0 := by
  classical
  have hM := wish_centre_herm (r := r)
  have hMM := wish_centre_idem (r := r)
  set H := MatrixAlgebra.eigenH hM
  set lam := hM.eigenvalues
  have hHo := MatrixAlgebra.eigen_H_orthonormal hM
  have hspec : wishCentre r = H * diagonal lam * Hᵀ := (MatrixAlgebra.theorem_A_3 hM).1
  have h01 := MatrixAlgebra.idem_eigenvalues hM hMM
  have hMH : wishCentre r * H = H * diagonal lam := by
    rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, hHo.1, Matrix.mul_one]
  have hcard : Fintype.card {k // lam k = 1} = Fintype.card r - 1 := by
    have h := MatrixAlgebra.idem_rank_eq_trace hM hMM
    have h1 : (Fintype.card {k // lam k = 1} : ℝ) = Fintype.card r - 1 := by
      rw [← h.2, h.1, wish_centre_trace]
    have hn : 1 ≤ Fintype.card r := Fintype.card_pos
    have : ((Fintype.card {k // lam k = 1} : ℕ) : ℝ) = ((Fintype.card r - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn, h1, Nat.cast_one]
    exact_mod_cast this
  set e : Fin (Fintype.card r - 1) ≃ {k // lam k = 1} := (Fintype.equivFinOfCardEq hcard).symm
  set A : Matrix (Fin (Fintype.card r - 1)) r ℝ := Matrix.of fun k i ↦ H i (e k).1
  refine ⟨A, ?_, ?_, ?_⟩
  · ext k k'
    have h := congrFun (congrFun hHo.1 (e k).1) (e k').1
    simp only [mul_apply, transpose_apply, one_apply] at h
    simp only [A, mul_apply, transpose_apply, of_apply, one_apply]
    refine h.trans ?_
    by_cases hk : k = k'
    · simp [hk]
    · simp [hk, Subtype.val_injective.eq_iff, e.injective.eq_iff]
  · ext i j
    rw [hspec]
    simp only [A, mul_apply, transpose_apply, of_apply, diagonal, of_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Equiv.sum_comp e (fun t ↦ H i t.1 * H j t.1),
      ← Finset.sum_subtype (Finset.univ.filter fun k ↦ lam k = 1) (p := fun k ↦ lam k = 1)
        (by simp) (fun k ↦ H i k * H j k), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases h01 k with h | h <;> simp [lam, h]
  · intro k
    have hcol : ∑ i, (wishCentre r * H) i (e k).1 = 0 := by
      simp only [mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      have hs : ∑ i, wishCentre r i j = 0 := by
        rw [← wish_centre_rowSum j]
        exact Finset.sum_congr rfl fun i _ ↦ wish_centre_symm i j
      rw [hs, zero_mul]
    rw [hMH] at hcol
    simpa [A, mul_apply, diagonal, (e k).2] using hcol

/-- **Hansen, Theorem 11.10** (p. 329): if `Y₁, …, Yₙ` are independent `N(μ, Σ)` vectors (the
stacked sample `N(1 ⊗ μ, Iₙ ⊗ Σ)`), then the bias-corrected sample covariance satisfies
`Σ̂ ~ W_m(n − 1, Σ/(n − 1))`. -/
theorem wish_sampleCov [Nonempty r] (μ : c → ℝ) {S : Matrix c c ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)).map wishSampleCov =
      wishart (Fin (Fintype.card r - 1)) (((Fintype.card r : ℝ) - 1)⁻¹ • S) := by
  obtain ⟨A, hAA, hAtA, hA1⟩ := wish_centre_rows (r := r)
  have hrow := wish_rows (wishRowMean μ) hS A hAA
  have hm : toLp 2 ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp (wishRowMean (r := r) μ)) = 0 := by
    ext ⟨k, a⟩
    rw [PiLp.toLp_apply, wish_kron_mulVec]
    simp only [wishRowMean, PiLp.toLp_apply, ← Finset.sum_mul, hA1, zero_mul, PiLp.zero_apply]
  rw [hm] at hrow
  have hfun : (wishSampleCov : EuclideanSpace ℝ (r × c) → Matrix c c ℝ) =
      (fun W ↦ ((Fintype.card r : ℝ) - 1)⁻¹ • W) ∘ wishartStat ∘
        (fun y ↦ toLp 2 ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y)) := by
    funext y
    ext a b
    simp only [Function.comp_apply, wish_stat_rows, hAtA, wishSampleCov, Matrix.smul_apply,
      of_apply, smul_eq_mul, wish_centre_sum]
  have hn : (0 : ℝ) ≤ ((Fintype.card r : ℝ) - 1)⁻¹ := by
    have : (1 : ℝ) ≤ Fintype.card r := by exact_mod_cast Fintype.card_pos
    exact inv_nonneg.2 (by linarith)
  rw [hfun, ← Measure.map_map (by fun_prop) (wish_measurable_stat.comp (by fun_prop)),
    ← Measure.map_map wish_measurable_stat (by fun_prop), hrow]
  exact wish_smul hS hn

/-- **Hansen, Theorem 11.10**, random-variable form: if the stacked sample `Y` has law
`N(1 ⊗ μ, Iₙ ⊗ Σ)` then `Σ̂(Y) ~ W_m(n − 1, Σ/(n − 1))`. -/
theorem wish_hasLaw_sampleCov [Nonempty r] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (r × c)} (μ : c → ℝ) {S : Matrix c c ℝ} (hS : S.PosSemidef)
    (hY : HasLaw Y (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)) P) :
    HasLaw (fun ω ↦ wishSampleCov (Y ω))
      (wishart (Fin (Fintype.card r - 1)) (((Fintype.card r : ℝ) - 1)⁻¹ • S)) P := by
  have hm : Measurable (wishSampleCov : EuclideanSpace ℝ (r × c) → Matrix c c ℝ) := by
    unfold wishSampleCov wishMean
    fun_prop
  have h : HasLaw wishSampleCov
      (wishart (Fin (Fintype.card r - 1)) (((Fintype.card r : ℝ) - 1)⁻¹ • S))
      (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)) :=
    ⟨hm.aemeasurable, wish_sampleCov μ hS⟩
  exact h.comp hY

omit [Fintype r'] [DecidableEq r'] in
/-- `Σ̂ = (n − 1)⁻¹ (AY)'(AY)` for rows `A` with `A'A = M`. -/
theorem wish_sampleCov_eq [Nonempty r] {T : Type*} [Fintype T] (A : Matrix T r ℝ)
    (hAtA : Aᵀ * A = wishCentre r) (y : EuclideanSpace ℝ (r × c)) :
    wishSampleCov y = ((Fintype.card r : ℝ) - 1)⁻¹ •
      wishartStat (toLp 2 ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y)) := by
  ext a b
  simp only [wish_stat_rows, hAtA, wishSampleCov, Matrix.smul_apply, of_apply, smul_eq_mul,
    wish_centre_sum]

/-- In the normal sample, the row mean `Ȳ` is independent of `(A ⊗ I)Y` for any rows `A`
annihilating constants (`A1 = 0`). -/
theorem wish_mean_indep_rows (μ : c → ℝ) {S : Matrix c c ℝ} (hS : S.PosSemidef) {T : Type*}
    [Finite T] (A : Matrix T r ℝ) (hA1 : ∀ k, ∑ i, A k i = 0) :
    IndepFun (fun y : EuclideanSpace ℝ (r × c) ↦ fun a ↦ wishMean y a)
      (fun y ↦ fun p : T × c ↦ ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y) p)
      (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)) := by
  have := Fintype.ofFinite T
  set ν := multivariateGaussian (wishRowMean (r := r) μ) ((1 : Matrix r r ℝ) ⊗ₖ S)
  have hIS : ((1 : Matrix r r ℝ) ⊗ₖ S).PosSemidef := PosSemidef.one.kronecker hS
  have hid : HasGaussianLaw (id : EuclideanSpace ℝ (r × c) → _) ν :=
    IsGaussian.hasGaussianLaw_id
  set ℓ : EuclideanSpace ℝ (r × c) →ₗ[ℝ] (c → ℝ) × (T × c → ℝ) :=
    { toFun := fun y ↦ (fun a ↦ wishMean y a, fun p ↦ ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y) p)
      map_add' := fun y z ↦ by
        ext a <;> simp [wishMean, mulVec_add, Finset.sum_add_distrib, mul_add]
      map_smul' := fun t y ↦ by
        ext a <;> simp [wishMean, mulVec_smul, Finset.mul_sum, mul_left_comm] }
  have hpair : HasGaussianLaw (fun y ↦ (fun a ↦ wishMean y a,
      fun p : T × c ↦ ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y) p)) ν :=
    hid.map (LinearMap.toContinuousLinearMap ℓ)
  refine HasGaussianLaw.indepFun_of_covariance_eval (X := fun a y ↦ wishMean y a)
    (Y := fun p y ↦ ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y) p) hpair ?_
  rintro a ⟨k, b⟩
  have hco : ∀ p, MemLp (fun y : EuclideanSpace ℝ (r × c) ↦ y p) 2 ν := fun p ↦
    (hid.map (EuclideanSpace.proj p)).memLp_two
  have e1 : (fun y : EuclideanSpace ℝ (r × c) ↦ wishMean y a) =
      fun y ↦ ∑ i, (Fintype.card r : ℝ)⁻¹ * y (i, a) := by
    funext y; simp [wishMean, Finset.mul_sum]
  set Ak : r → ℝ := fun j ↦ A k j with hAk
  have e2 : (fun y : EuclideanSpace ℝ (r × c) ↦ ((A ⊗ₖ (1 : Matrix c c ℝ)) *ᵥ ofLp y) (k, b)) =
      fun y ↦ ∑ j, Ak j * y (j, b) := by
    funext y; exact wish_kron_mulVec A y k b
  rw [e1, e2, covariance_fun_sum_fun_sum (fun i ↦ (hco (i, a)).const_mul _)
    (fun j ↦ (hco (j, b)).const_mul _)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  have hc : ∀ p q, cov[fun x : EuclideanSpace ℝ (r × c) ↦ x p, fun x ↦ x q; ν] =
      ((1 : Matrix r r ℝ) ⊗ₖ S) p q := fun p q ↦ covariance_eval_multivariateGaussian hIS p q
  simp only [hc, kronecker_apply, one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h0 : ∑ i, Ak i = 0 := hA1 k
  rw [← Finset.mul_sum, ← Finset.sum_mul, h0, zero_mul, mul_zero]

/-- **Hansen, proof of Theorem 11.12** (p. 330): in the normal sample the sample mean `Ȳ` is
independent of the sample covariance `Σ̂`. -/
theorem wish_mean_indep [Nonempty r] (μ : c → ℝ) {S : Matrix c c ℝ} (hS : S.PosSemidef) :
    IndepFun (fun y : EuclideanSpace ℝ (r × c) ↦ fun a ↦ wishMean y a) wishSampleCov
      (multivariateGaussian (wishRowMean μ) ((1 : Matrix r r ℝ) ⊗ₖ S)) := by
  obtain ⟨A, -, hAtA, hA1⟩ := wish_centre_rows (r := r)
  have h := (wish_mean_indep_rows μ hS A hA1).comp (φ := id)
    (ψ := fun v ↦ ((Fintype.card r : ℝ) - 1)⁻¹ • wishartStat (toLp 2 v)) measurable_id
    (by unfold wishartStat; fun_prop)
  refine h.congr (ae_of_all _ fun y ↦ rfl) (ae_of_all _ fun y ↦ ?_)
  exact (wish_sampleCov_eq A hAtA y).symm

/-- In the normal sample with `m = 1`, `Ȳ ~ N(μ, σ²/n)`. -/
theorem wish_mean_law_one [Nonempty r] (μ0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun y : EuclideanSpace ℝ (r × Fin 1) ↦ wishMean y 0)
      (gaussianReal μ0 (σ ^ 2 / Fintype.card r).toNNReal)
      (multivariateGaussian (wishRowMean fun _ ↦ μ0)
        ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) := by
  set ν := multivariateGaussian (wishRowMean (r := r) fun _ : Fin 1 ↦ μ0)
    ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
  have hIS : ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))).PosSemidef :=
    PosSemidef.one.kronecker (PosSemidef.one.smul (by positivity))
  have hn : (Fintype.card r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hid : HasGaussianLaw (id : EuclideanSpace ℝ (r × Fin 1) → _) ν :=
    IsGaussian.hasGaussianLaw_id
  set L0 : EuclideanSpace ℝ (r × Fin 1) →L[ℝ] ℝ :=
    ∑ i, (Fintype.card r : ℝ)⁻¹ • EuclideanSpace.proj (i, (0 : Fin 1))
  have hL0 : ∀ y, L0 y = wishMean y 0 := fun y ↦ by
    simp [L0, wishMean, Finset.mul_sum]
  have hG : HasGaussianLaw (fun y : EuclideanSpace ℝ (r × Fin 1) ↦ wishMean y 0) ν := by
    have h := hid.map L0
    convert h using 1
    funext y
    exact (hL0 y).symm
  have hco : ∀ p, MemLp (fun y : EuclideanSpace ℝ (r × Fin 1) ↦ y p) 2 ν := fun p ↦
    (hid.map (EuclideanSpace.proj p)).memLp_two
  have hc : ∀ p q, cov[fun x : EuclideanSpace ℝ (r × Fin 1) ↦ x p, fun x ↦ x q; ν] =
      ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))) p q :=
    fun p q ↦ covariance_eval_multivariateGaussian hIS p q
  have e1 : (fun y : EuclideanSpace ℝ (r × Fin 1) ↦ wishMean y 0) =
      fun y ↦ ∑ i, (Fintype.card r : ℝ)⁻¹ * y (i, 0) := by
    funext y; simp [wishMean, Finset.mul_sum]
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal]
  congr 1
  · have h1 : ∫ y, wishMean y 0 ∂ν = L0 (∫ y, y ∂ν) := by
      rw [← L0.integral_comp_comm (φ := fun y ↦ y) hid.integrable]
      simp only [hL0]
    rw [h1, integral_id_multivariateGaussian, hL0]
    simp only [wishMean, wishRowMean, PiLp.toLp_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
  · rw [← covariance_self hG.aemeasurable, e1,
      covariance_fun_sum_fun_sum (fun i ↦ (hco (i, 0)).const_mul _)
        (fun j ↦ (hco (j, 0)).const_mul _)]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right]
    simp only [hc, kronecker_apply, one_apply, Matrix.smul_apply, ite_true, smul_eq_mul,
      mul_one, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    field_simp

/-- In the normal sample with `m = 1` and `n ≥ 2`, `(n − 1)s²/σ² ~ χ²_{n−1}`, `s² = Σ̂₀₀`
(Theorem 11.10 with `W₁(n − 1, σ²/(n − 1)) = (σ²/(n − 1))χ²_{n−1}`). -/
theorem wish_sampleVar_one (hn : 2 ≤ Fintype.card r) (μ0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun y : EuclideanSpace ℝ (r × Fin 1) ↦
        ((Fintype.card r : ℝ) - 1) / σ ^ 2 * wishSampleCov y 0 0)
      (chiSq (Fintype.card r - 1))
      (multivariateGaussian (wishRowMean fun _ ↦ μ0)
        ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) := by
  have : Nonempty r := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty (Fin (Fintype.card r - 1)) := ⟨⟨0, by omega⟩⟩
  have hn1 : (0 : ℝ) < (Fintype.card r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card r := by exact_mod_cast hn
    linarith
  set σ' := σ / √((Fintype.card r : ℝ) - 1)
  have hσ' : 0 < σ' := div_pos hσ (Real.sqrt_pos.2 hn1)
  have hσ'2 : σ' ^ 2 = σ ^ 2 / ((Fintype.card r : ℝ) - 1) := by
    rw [div_pow, Real.sq_sqrt hn1.le]
  have hS : ((Fintype.card r : ℝ) - 1)⁻¹ • (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      σ' ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [smul_smul, hσ'2, inv_mul_eq_div]
  have h1 := wish_hasLaw_sampleCov (fun _ : Fin 1 ↦ μ0)
    (PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ σ ^ 2)) (HasLaw.id (μ := multivariateGaussian
      (wishRowMean (r := r) fun _ : Fin 1 ↦ μ0)
      ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))))
  rw [hS] at h1
  have h2 := HasLaw.comp ⟨(by fun_prop : Measurable fun W : Matrix (Fin 1) (Fin 1) ℝ ↦ W 0 0)
    |>.aemeasurable, wish_one hσ'⟩ h1
  rw [Fintype.card_fin] at h2
  have h3 : ((chiSq (Fintype.card r - 1)).map fun x ↦ σ' ^ 2 * x).map
      (fun x ↦ ((Fintype.card r : ℝ) - 1) / σ ^ 2 * x) = chiSq (Fintype.card r - 1) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((fun x ↦ ((Fintype.card r : ℝ) - 1) / σ ^ 2 * x) ∘ fun x ↦ σ' ^ 2 * x) = id := by
      funext x
      simp only [Function.comp_apply, id, hσ'2, ← mul_assoc]
      field_simp
    rw [hid, Measure.map_id]
  exact HasLaw.comp ⟨(by fun_prop : Measurable fun x : ℝ ↦
    ((Fintype.card r : ℝ) - 1) / σ ^ 2 * x).aemeasurable, h3⟩ h2

/-- Hotelling's statistic `T² = n(Ȳ − μ)'Σ̂⁻¹(Ȳ − μ)` (Hansen, p. 329). -/
noncomputable def wishHotelling {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (μ : c → ℝ) (y : EuclideanSpace ℝ (r × c)) : ℝ :=
  Fintype.card r * ((fun a ↦ wishMean y a - μ a) ⬝ᵥ
    ((wishSampleCov y)⁻¹ *ᵥ fun a ↦ wishMean y a - μ a))

omit [DecidableEq r] in
/-- For `m = 1`, `T² = n(Ȳ − μ)²/s²` with `s² = Σ̂₀₀`. -/
theorem wish_hotelling_fin_one (μ : Fin 1 → ℝ) (y : EuclideanSpace ℝ (r × Fin 1)) :
    wishHotelling μ y = Fintype.card r * (wishMean y 0 - μ 0) ^ 2 / wishSampleCov y 0 0 := by
  rw [wishHotelling, inv_def, det_unique, adjugate_fin_one]
  simp only [dotProduct, mulVec, Fin.sum_univ_one, Fin.default_eq_zero, Fin.isValue,
    Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv']
  ring

omit [DecidableEq r] [Fintype c] [DecidableEq c] in
/-- `s² ≥ 0`. -/
theorem wish_sampleCov_nonneg (hn : 2 ≤ Fintype.card r) (y : EuclideanSpace ℝ (r × c)) (a : c) :
    0 ≤ wishSampleCov y a a := by
  have : (2 : ℝ) ≤ Fintype.card r := by exact_mod_cast hn
  simp only [wishSampleCov, of_apply]
  exact mul_nonneg (inv_nonneg.2 (by linarith)) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)

/-- **Hansen, Theorem 11.12** (p. 330) for `m = 1`, with the correct scaling: if `Y₁, …, Yₙ` are
independent `N(μ, σ²)`, `n ≥ 2`, then Hotelling's `T² = n(Ȳ − μ)²/s² ~ F(1, n − 1)`, which is
`m(n − 1)/(n − m) · F(m, n − m)` at `m = 1`. -/
theorem wish_hotelling_one (hn : 2 ≤ Fintype.card r) (μ0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (wishHotelling fun _ : Fin 1 ↦ μ0) (fDist 1 (Fintype.card r - 1))
      (multivariateGaussian (wishRowMean fun _ ↦ μ0)
        ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) := by
  have : Nonempty r := Fintype.card_pos_iff.1 (by omega)
  set ν := multivariateGaussian (wishRowMean (r := r) fun _ : Fin 1 ↦ μ0)
    ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
  set n : ℝ := (Fintype.card r : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by simp only [n]; exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  -- `Z = √n(Ȳ − μ)/σ ~ N(0, 1)`
  have hZ : HasLaw (fun y ↦ √n / σ * (wishMean y 0 - μ0)) (gaussianReal 0 1) ν := by
    have h := gaussianReal_const_mul (gaussianReal_sub_const (wish_mean_law_one (r := r) μ0 hσ)
      μ0) (√n / σ)
    have e : gaussianReal (√n / σ * (μ0 - μ0))
        (NNReal.mk ((√n / σ) ^ 2) (sq_nonneg _) * (σ ^ 2 / (Fintype.card r : ℝ)).toNNReal) =
        gaussianReal 0 1 := by
      congr 1
      · ring
      · ext
        simp only [NNReal.coe_one, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal', div_pow,
          Real.sq_sqrt hnpos.le]
        rw [max_eq_left (by positivity)]
        simp only [n]
        field_simp
    rwa [e] at h
  -- `V = (n − 1)s²/σ² ~ χ²_{n−1}`
  have hV := wish_sampleVar_one hn μ0 hσ
  -- independence
  have hZV : IndepFun (fun y ↦ √n / σ * (wishMean y 0 - μ0))
      (fun y ↦ (n - 1) / σ ^ 2 * wishSampleCov y 0 0) ν :=
    (wish_mean_indep (fun _ : Fin 1 ↦ μ0) (PosSemidef.one.smul (by positivity))).comp
      (φ := fun v ↦ √n / σ * (v 0 - μ0)) (ψ := fun W ↦ (n - 1) / σ ^ 2 * W 0 0)
      (by fun_prop) (by fun_prop)
  have hT := tf_hasLaw_studentT hZ hV hZV
  have hT2 := HasLaw.comp ⟨(by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aemeasurable,
    tf_studentT_sq (Fintype.card r - 1)⟩ hT
  refine hT2.congr (ae_of_all _ fun y ↦ ?_)
  have hs := wish_sampleCov_nonneg hn y 0
  have hcast : ((Fintype.card r - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  simp only [Function.comp_apply, wish_hotelling_fin_one, hcast]
  rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, div_pow, Real.sq_sqrt hnpos.le]
  change n * _ / _ = _
  simp only [n] at *
  rcases hs.lt_or_eq with hs | hs
  · field_simp
  · rw [← hs]; simp

/-- **Hansen, Theorem 11.12, printed scaling refuted**: Hansen prints
`T² ~ m/((n − m)(n − 1)) F(m, n − m)`. At `m = 1` and `n ≥ 3` that is `(n − 1)⁻² F(1, n − 1)`,
which is not the law of `T²` (`wish_hotelling_one`: `T² ~ F(1, n − 1)`, the correct
`m(n − 1)/(n − m) F(m, n − m)`). -/
theorem wish_hotelling_printed_false (hn : 3 ≤ Fintype.card r) (μ0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ¬ HasLaw (wishHotelling fun _ : Fin 1 ↦ μ0)
      ((fDist 1 (Fintype.card r - 1)).map fun x ↦
        1 / (((Fintype.card r : ℝ) - 1) * ((Fintype.card r : ℝ) - 1)) * x)
      (multivariateGaussian (wishRowMean fun _ ↦ μ0)
        ((1 : Matrix r r ℝ) ⊗ₖ (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) := by
  intro h
  have h' := wish_hotelling_one (r := r) (by omega) μ0 hσ
  set F := fDist 1 (Fintype.card r - 1)
  have hF : IsProbabilityMeasure F := tf_fDist_isProbabilityMeasure one_pos (by omega)
  have hn3 : (3 : ℝ) ≤ Fintype.card r := by exact_mod_cast hn
  set c := 1 / (((Fintype.card r : ℝ) - 1) * ((Fintype.card r : ℝ) - 1))
  have hn1 : (0 : ℝ) < (Fintype.card r : ℝ) - 1 := by linarith
  have hc : 0 < c := div_pos one_pos (mul_pos hn1 hn1)
  have hc1 : 1 < 1 / c := by
    simp only [c, one_div_one_div]; nlinarith
  have heq : F = F.map fun x ↦ c * x := h'.map_eq.symm.trans h.map_eq
  have hlt := cv_fDist_cdf_lt one_pos (by omega : 0 < Fintype.card r - 1)
    (by linarith : (0 : ℝ) < 1 / c) hc1
  rw [cdf_eq_real, cdf_eq_real] at hlt
  have hpre : (fun x ↦ c * x) ⁻¹' Set.Iic 1 = Set.Iic (1 / c) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀ hc]
    rw [mul_comm]
  have h1 : F.real (Set.Iic 1) = F.real (Set.Iic (1 / c)) := by
    conv_lhs => rw [heq]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic, hpre]
  linarith

/-- The printed and the correct scalings of Theorem 11.12 differ by the factor `(n − 1)²`, so
they agree only when `n = 2`: `m/((n − m)(n − 1)) ≠ m(n − 1)/(n − m)` for `1 ≤ m < n`, `n ≥ 3`. -/
theorem wish_hotelling_constants {n m : ℝ} (hm : 1 ≤ m) (hmn : m < n) (hn : 3 ≤ n) :
    m / ((n - m) * (n - 1)) ≠ m * (n - 1) / (n - m) := by
  intro h
  have h1 : 0 < n - m := by linarith
  have h2 : 0 < n - 1 := by linarith
  field_simp at h
  nlinarith

/-- **Hansen, Definition 11.2, as printed is false**: Hansen defines `W_m(n, Σ)` as the law of
`Y'Y` for `Y ~ N(μ, Iₙ ⊗ Σ)` with a general mean `μ`; but with a nonzero mean `Y'Y` is a
noncentral Wishart variable. For `n = m = 1`, `Σ = 1`, `μ = 1`, `Y² ` does not have the law
`W₁(1, 1) = χ²₁` that Hansen's remark `W₁(n, σ²) = σ²χ²ₙ` requires: `E[Y²] = 2 ≠ 1`. The definition
needs `μ = 0` (`wishart`). -/
theorem wish_def_printed_false : ¬ HasLaw (fun y : ℝ ↦ y ^ 2) (chiSq 1) (gaussianReal 1 1) := by
  intro h
  have hm := (chisq_mean_variance one_pos).1
  have h1 : ∫ y, y ^ 2 ∂(gaussianReal 1 1) = ∫ x, x ∂(chiSq 1) := h.integral_eq
  rw [hm, Nat.cast_one] at h1
  have hv : Var[id; gaussianReal 1 1] = 1 := by simp [variance_id_gaussianReal]
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
  simp only [Pi.pow_apply, id] at hv
  rw [integral_id_gaussianReal, h1] at hv
  norm_num at hv

end Econometrics.SamplingDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Conditional expectations and independent information

Shared infrastructure (Foundations F3) for the random-sample conditioning steps of Hayashi,
*Econometrics* (2000), (1.1.15), p. 12, Review Question 1.1.2, p. 13, Analytical Exercise 4.3(b),
p. 311, Analytical Exercise 5.1(c), and Hansen, *Econometrics* (2022), (4.4), p. 100, and the
derivation of (4.8), p. 102.

Mathlib provides `condExp_indep_eq`: `E[f | m₂] = E[f]` when `f` is measurable for a σ-algebra
independent of `m₂`. The books need the conditional version:

* **adding independent information does not change a conditional expectation**: if `f` is
  measurable for `m_f` and `m_f ∨ m₁` is independent of `m₂`, then
  `E[f | m₁ ∨ m₂] = E[f | m₁]` almost surely (`cei_condExp_sup_indep_eq`), for `f` with values in
  any Banach space (scalars, vectors, matrices with a complete norm). The proof checks the
  defining set integrals on the π-system `{a ∩ b : a ∈ m₁, b ∈ m₂}`, where they factor by
  independence (`cei_setIntegral_inter`), and extends to `m₁ ∨ m₂` by Dynkin's π-λ theorem;
* **random samples**: for independent observations `Dᵢ` and conditioning variables
  `Xᵢ = φᵢ(Dᵢ)`, any integrable function `h` of `Dᵢ` has
  `E[h | X₁, …, Xₙ] = E[h | Xᵢ]` (`cei_condExp_sample`; with further independent information,
  `cei_condExp_sample_sup`), and for `i ≠ j` and functions `U` of `Dᵢ`, `V` of `Dⱼ`,
  `E[UV | X₁, …, Xₙ] = E[U | Xᵢ] E[V | Xⱼ]` (`cei_condExp_mul_sample`, Hayashi's RQ 1.1.2);
* the error moments of a random sample (`cei_sample_errors`): if `E[εᵢ | Xᵢ] = 0` then
  `E[εᵢ | X] = 0`, `E[εᵢεⱼ | X] = 0` for `i ≠ j` and `E[εᵢ² | X] = E[εᵢ² | Xᵢ]`, so the
  conditional second-moment matrix is diagonal; and the vector form (`cei_sample_errors_vec`)
  for errors `εᵢₘ`, `m` an equation index: `E[εᵢₘ εⱼₕ | X] = 0` for `i ≠ j` and
  `E[εᵢₘ εᵢₕ | X] = E[εᵢₘ εᵢₕ | Xᵢ]`;
* non-vacuity: coordinates of a product probability measure are an independent family
  (`cei_instance`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Filter

/-- The intersections `a ∩ b`, `a ∈ m₁`, `b ∈ m₂`, form a π-system. -/
theorem cei_isPiSystem_inter {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    IsPiSystem {s | ∃ a b, MeasurableSet[m₁] a ∧ MeasurableSet[m₂] b ∧ s = a ∩ b} := by
  rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨a', b', ha', hb', rfl⟩ _
  exact ⟨a ∩ a', b ∩ b', ha.inter ha', hb.inter hb', Set.inter_inter_inter_comm a b a' b'⟩

/-- The intersections `a ∩ b`, `a ∈ m₁`, `b ∈ m₂`, generate `m₁ ∨ m₂`. -/
theorem cei_sup_eq_generateFrom {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    m₁ ⊔ m₂ = MeasurableSpace.generateFrom
      {s | ∃ a b, MeasurableSet[m₁] a ∧ MeasurableSet[m₂] b ∧ s = a ∩ b} := by
  refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
  · intro a ha
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨a, Set.univ, ha, @MeasurableSet.univ Ω m₂, (Set.inter_univ a).symm⟩
  · intro b hb
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨Set.univ, b, @MeasurableSet.univ Ω m₁, hb, (Set.univ_inter b).symm⟩
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    exact (le_sup_left (a := m₁) (b := m₂) a ha).inter (le_sup_right (a := m₁) (b := m₂) b hb)

/-- The factorisation behind the conditional independence lemma: if `m_f ∨ m₁` is independent
of `m₂` and `k` is `m_f ∨ m₁`-measurable and integrable, then for `a ∈ m₁`, `b ∈ m₂`,
`∫_{a ∩ b} k = P(b) ∫_a k`. -/
theorem cei_setIntegral_inter {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {mf m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmf : mf ≤ mΩ) (hle₁ : m₁ ≤ mΩ) (hle₂ : m₂ ≤ mΩ) (hindp : Indep (mf ⊔ m₁) m₂ μ)
    {k : Ω → E} (hk : StronglyMeasurable[mf ⊔ m₁] k) (hki : Integrable k μ)
    {a b : Set Ω} (ha : MeasurableSet[m₁] a) (hb : MeasurableSet[m₂] b) :
    ∫ x in a ∩ b, k x ∂μ = μ.real b • ∫ x in a, k x ∂μ := by
  have ha' : MeasurableSet a := hle₁ a ha
  have hsm : StronglyMeasurable[mf ⊔ m₁] (a.indicator k) :=
    hk.indicator (le_sup_right (a := mf) (b := m₁) a ha)
  have hce := condExp_indep_eq (sup_le hmf hle₁) hle₂ hsm hindp
  rw [Set.inter_comm, ← setIntegral_indicator ha',
    ← setIntegral_condExp hle₂ (hki.indicator ha') hb,
    integral_congr_ae (ae_restrict_of_ae hce), setIntegral_const, integral_indicator ha']

/-- **Conditional independence lemma** (used in Hayashi, (1.1.15), p. 12, RQ 1.1.2, Analytical
Exercises 4.3(b) and 5.1(c); Hansen, (4.4), p. 100, and (4.8), p. 102). If `f` is integrable and
`m_f`-measurable and `m_f ∨ m₁` is independent of `m₂`, then conditioning on the additional
information `m₂` does not change the conditional expectation:
`E[f | m₁ ∨ m₂] = E[f | m₁]` almost surely. -/
theorem cei_condExp_sup_indep_eq {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {mf m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmf : mf ≤ mΩ) (hle₁ : m₁ ≤ mΩ) (hle₂ : m₂ ≤ mΩ) {f : Ω → E}
    (hf : StronglyMeasurable[mf] f) (hfi : Integrable f μ) (hindp : Indep (mf ⊔ m₁) m₂ μ) :
    μ[f | m₁ ⊔ m₂] =ᵐ[μ] μ[f | m₁] := by
  have hle : m₁ ⊔ m₂ ≤ mΩ := sup_le hle₁ hle₂
  have hgi : Integrable (μ[f | m₁]) μ := integrable_condExp
  have hgsm : StronglyMeasurable[m₁] (μ[f | m₁]) := stronglyMeasurable_condExp
  have hkey : ∀ s, MeasurableSet[m₁ ⊔ m₂] s →
      ∫ x in s, (μ[f | m₁]) x ∂μ = ∫ x in s, f x ∂μ := by
    intro s hs
    refine MeasurableSpace.induction_on_inter (m := m₁ ⊔ m₂)
      (C := fun s _ => ∫ x in s, (μ[f | m₁]) x ∂μ = ∫ x in s, f x ∂μ)
      (cei_sup_eq_generateFrom m₁ m₂) (cei_isPiSystem_inter m₁ m₂) ?_ ?_ ?_ ?_ s hs
    · simp
    · rintro _ ⟨a, b, ha, hb, rfl⟩
      rw [cei_setIntegral_inter hmf hle₁ hle₂ hindp (hgsm.mono le_sup_right) hgi ha hb,
        cei_setIntegral_inter hmf hle₁ hle₂ hindp (hf.mono le_sup_left) hfi ha hb,
        setIntegral_condExp hle₁ hfi ha]
    · intro t htm iht
      rw [setIntegral_compl (hle t htm) hgi, setIntegral_compl (hle t htm) hfi, iht,
        integral_condExp hle₁]
    · intro u hd hum ihu
      rw [integral_iUnion (fun i => hle _ (hum i)) hd hgi.integrableOn,
        integral_iUnion (fun i => hle _ (hum i)) hd hfi.integrableOn]
      exact tsum_congr ihu
  exact (ae_eq_condExp_of_forall_setIntegral_eq hle hfi (fun s _ _ => hgi.integrableOn)
    (fun s hs _ => hkey s hs)
    ((hgsm.mono (le_sup_left : m₁ ≤ m₁ ⊔ m₂)).aestronglyMeasurable (μ := μ))).symm

/-- Random samples with further independent information: let the observations `Dₖ` be
independent, and the conditioning variables `Xₖ` functions of `Dₖ` (`σ(Xₖ) ≤ σ(Dₖ)`). For a
σ-algebra `m₂` generated by the other observations (`m₂ ≤ ⋁_{k ≠ i} σ(Dₖ)`) and an integrable
function `h` of `Dᵢ`, `E[h | σ(Xᵢ) ∨ m₂] = E[h | Xᵢ]`. -/
theorem cei_condExp_sample_sup {Ω E ι β γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
    {m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {D : ι → Ω → γ}
    {X : ι → Ω → β} (hD : ∀ k, Measurable (D k)) (hind : iIndepFun D μ)
    (hXD : ∀ k, mβ.comap (X k) ≤ mγ.comap (D k)) (i : ι)
    (hm₂ : m₂ ≤ ⨆ (k) (_ : k ≠ i), mγ.comap (D k)) {h : Ω → E}
    (hh : StronglyMeasurable[mγ.comap (D i)] h) (hhi : Integrable h μ) :
    μ[h | mβ.comap (X i) ⊔ m₂] =ᵐ[μ] μ[h | mβ.comap (X i)] := by
  have hle : ∀ k, mγ.comap (D k) ≤ mΩ := fun k => (hD k).comap_le
  have hii : iIndep (fun k => mγ.comap (D k)) μ := (iIndepFun_iff_iIndep _ D μ).1 hind
  have h0 := indep_iSup_of_disjoint hle hii (S := {i}) (T := {i}ᶜ) disjoint_compl_right
  have hL : mγ.comap (D i) ⊔ mβ.comap (X i) ≤ ⨆ k ∈ ({i} : Set ι), mγ.comap (D k) :=
    (sup_le le_rfl (hXD i)).trans (le_iSup₂_of_le i (Set.mem_singleton i) le_rfl)
  have hR : m₂ ≤ ⨆ k ∈ ({i}ᶜ : Set ι), mγ.comap (D k) :=
    hm₂.trans (iSup₂_le fun k hk => le_iSup₂_of_le k (Set.mem_compl_singleton_iff.2 hk) le_rfl)
  exact cei_condExp_sup_indep_eq (hle i) ((hXD i).trans (hle i))
    (hm₂.trans (iSup₂_le fun k _ => hle k)) hh hhi
    (indep_of_indep_of_le_right (indep_of_indep_of_le_left h0 hL) hR)

/-- Hayashi, (1.1.15), p. 12, first two lines, and Hansen, (4.4), p. 100, first equality: for
independent observations `Dₖ` with conditioning variables `Xₖ` functions of `Dₖ`, any integrable
function `h` of `Dᵢ` has `E[h | X₁, …, Xₙ] = E[h | Xᵢ]` almost surely (with `h = Yᵢ`,
`E[Yᵢ | X₁, …, Xₙ] = E[Yᵢ | Xᵢ]`; with `h = εᵢ²`, `E[εᵢ² | X] = E[εᵢ² | Xᵢ]`). `h` may be
vector- or matrix-valued. -/
theorem cei_condExp_sample {Ω E ι β γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {D : ι → Ω → γ}
    {X : ι → Ω → β} (hD : ∀ k, Measurable (D k)) (hind : iIndepFun D μ)
    (hXD : ∀ k, mβ.comap (X k) ≤ mγ.comap (D k)) (i : ι) {h : Ω → E}
    (hh : StronglyMeasurable[mγ.comap (D i)] h) (hhi : Integrable h μ) :
    μ[h | ⨆ k, mβ.comap (X k)] =ᵐ[μ] μ[h | mβ.comap (X i)] := by
  rw [iSup_split_single (fun k => mβ.comap (X k)) i]
  exact cei_condExp_sample_sup hD hind hXD i (iSup₂_mono fun k _ => hXD k) hh hhi

/-- Integrable functions of two different observations of an independent sample are
independent, so their product is integrable. -/
theorem cei_integrable_mul_sample {Ω ι γ : Type*} {mγ : MeasurableSpace γ}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {D : ι → Ω → γ} (hind : iIndepFun D μ)
    {i j : ι} (hij : i ≠ j) {U V : Ω → ℝ} (hU : Measurable[mγ.comap (D i)] U)
    (hV : Measurable[mγ.comap (D j)] V) (hUi : Integrable U μ) (hVi : Integrable V μ) :
    IndepFun U V μ ∧ Integrable (U * V) μ := by
  have hDij := (IndepFun_iff_Indep (D i) (D j) μ).1 (hind.indepFun hij)
  have hUV : IndepFun U V μ := (IndepFun_iff_Indep U V μ).2
    (indep_of_indep_of_le_left (indep_of_indep_of_le_right hDij hV.comap_le) hU.comap_le)
  exact ⟨hUV, hUV.integrable_mul hUi hVi⟩

/-- **Hayashi, Review Question 1.1.2** (p. 13): the last equality of (1.1.15), and Hansen's
factorisation on p. 102. For independent observations `Dₖ` with conditioning variables `Xₖ`
functions of `Dₖ`, `i ≠ j`, and integrable functions `U` of `Dᵢ` and `V` of `Dⱼ`:
`E[UV | X₁, …, Xₙ] = E[U | Xᵢ] E[V | Xⱼ]` almost surely. The proof is the book's hint:
`E[UV | X] = E[V E(U | X, Dⱼ) | X]` and `E(U | X, Dⱼ) = E(U | Xᵢ)`. -/
theorem cei_condExp_mul_sample {Ω ι β γ : Type*} {mβ : MeasurableSpace β}
    {mγ : MeasurableSpace γ} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ι → Ω → γ} {X : ι → Ω → β} (hD : ∀ k, Measurable (D k)) (hind : iIndepFun D μ)
    (hXD : ∀ k, mβ.comap (X k) ≤ mγ.comap (D k)) {i j : ι} (hij : i ≠ j) {U V : Ω → ℝ}
    (hU : StronglyMeasurable[mγ.comap (D i)] U) (hV : StronglyMeasurable[mγ.comap (D j)] V)
    (hUi : Integrable U μ) (hVi : Integrable V μ) :
    μ[U * V | ⨆ k, mβ.comap (X k)] =ᵐ[μ] μ[U | mβ.comap (X i)] * μ[V | mβ.comap (X j)] := by
  have hle : ∀ k, mγ.comap (D k) ≤ mΩ := fun k => (hD k).comap_le
  have hX : (⨆ k, mβ.comap (X k)) ≤ mΩ := iSup_le fun k => (hXD k).trans (hle k)
  have hG : (⨆ k, mβ.comap (X k)) ⊔ mγ.comap (D j) ≤ mΩ := sup_le hX (hle j)
  have hVU : Integrable (V * U) μ :=
    (cei_integrable_mul_sample hind hij.symm hV.measurable hU.measurable hVi hUi).2
  -- Step 1: `E[U | X, Dⱼ] = E[U | Xᵢ]`.
  have e : (⨆ k, mβ.comap (X k)) ⊔ mγ.comap (D j) =
      mβ.comap (X i) ⊔ ((⨆ (k) (_ : k ≠ i), mβ.comap (X k)) ⊔ mγ.comap (D j)) := by
    rw [iSup_split_single (fun k => mβ.comap (X k)) i, sup_assoc]
  have h1 : μ[U | (⨆ k, mβ.comap (X k)) ⊔ mγ.comap (D j)] =ᵐ[μ] μ[U | mβ.comap (X i)] := by
    rw [e]
    exact cei_condExp_sample_sup hD hind hXD i
      (sup_le (iSup₂_mono fun k _ => hXD k) (le_iSup₂_of_le j hij.symm le_rfl)) hU hUi
  -- Step 2: pull `V` out of `E[VU | X, Dⱼ]`.
  have h2 : μ[V * U | (⨆ k, mβ.comap (X k)) ⊔ mγ.comap (D j)] =ᵐ[μ]
      V * μ[U | mβ.comap (X i)] :=
    (condExp_mul_of_stronglyMeasurable_left
      (hV.mono (le_sup_right : mγ.comap (D j) ≤ (⨆ k, mβ.comap (X k)) ⊔ mγ.comap (D j)))
      hVU hUi).trans
      (EventuallyEq.rfl.mul h1)
  -- Step 3: the tower property and a second pull-out.
  have hgX : StronglyMeasurable[⨆ k, mβ.comap (X k)] (μ[U | mβ.comap (X i)]) :=
    stronglyMeasurable_condExp.mono (le_iSup (fun k => mβ.comap (X k)) i)
  have hgD : Measurable[mγ.comap (D i)] (μ[U | mβ.comap (X i)]) :=
    (stronglyMeasurable_condExp.mono (hXD i)).measurable
  have hgV : Integrable (μ[U | mβ.comap (X i)] * V) μ :=
    (cei_integrable_mul_sample hind hij hgD hV.measurable integrable_condExp hVi).2
  have h3 : μ[μ[U | mβ.comap (X i)] * V | ⨆ k, mβ.comap (X k)] =ᵐ[μ]
      μ[U | mβ.comap (X i)] * μ[V | ⨆ k, mβ.comap (X k)] :=
    condExp_mul_of_stronglyMeasurable_left hgX hgV hVi
  have h4 := cei_condExp_sample hD hind hXD j hV hVi
  rw [mul_comm U V]
  refine (condExp_condExp_of_le le_sup_left hG).symm.trans ?_
  refine (condExp_congr_ae h2).trans ?_
  rw [mul_comm V]
  exact h3.trans (EventuallyEq.rfl.mul h4)

/-- Hayashi, (1.1.15)–(1.1.17), p. 12, and Hansen, (4.8), p. 102: the error moments of a random
sample. For independent observations `Dₖ`, conditioning variables `Xₖ` functions of `Dₖ`, and
errors `εₖ` functions of `Dₖ` with `E[εₖ | Xₖ] = 0` and `εₖ²` integrable:
`E[εᵢ | X] = 0`, `E[εᵢεⱼ | X] = 0` for `i ≠ j`, and `E[εᵢ² | X] = E[εᵢ² | Xᵢ]` (`= σ²(Xᵢ)`),
so `E[εε' | X] = diag(E[εᵢ² | Xᵢ])`. -/
theorem cei_sample_errors {Ω ι β γ : Type*} {mβ : MeasurableSpace β}
    {mγ : MeasurableSpace γ} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ι → Ω → γ} {X : ι → Ω → β} (hD : ∀ k, Measurable (D k)) (hind : iIndepFun D μ)
    (hXD : ∀ k, mβ.comap (X k) ≤ mγ.comap (D k)) {ε : ι → Ω → ℝ}
    (hε : ∀ k, StronglyMeasurable[mγ.comap (D k)] (ε k)) (hεi : ∀ k, Integrable (ε k) μ)
    (hε2 : ∀ k, Integrable (ε k * ε k) μ) (hmean : ∀ k, μ[ε k | mβ.comap (X k)] =ᵐ[μ] 0) :
    (∀ i, μ[ε i | ⨆ k, mβ.comap (X k)] =ᵐ[μ] 0) ∧
      (∀ i j, i ≠ j → μ[ε i * ε j | ⨆ k, mβ.comap (X k)] =ᵐ[μ] 0) ∧
      (∀ i, μ[ε i * ε i | ⨆ k, mβ.comap (X k)] =ᵐ[μ] μ[ε i * ε i | mβ.comap (X i)]) := by
  refine ⟨fun i => (cei_condExp_sample hD hind hXD i (hε i) (hεi i)).trans (hmean i),
    fun i j hij => ?_, fun i => cei_condExp_sample hD hind hXD i ((hε i).mul (hε i)) (hε2 i)⟩
  refine (cei_condExp_mul_sample hD hind hXD hij (hε i) (hε j) (hεi i) (hεi j)).trans ?_
  filter_upwards [hmean i] with ω hω
  simp [Pi.mul_apply, hω]

/-- The vector form of `cei_sample_errors` (Hayashi, Analytical Exercise 4.3(b), p. 311, and
Analytical Exercise 5.1(c)): errors `εₖₘ`, `m` an equation or period index, functions of the
observation `Dₖ`, with `E[εₖₘ | Xₖ] = 0` and `εₖₘεₖₕ` integrable. Then `E[εᵢₘ | X] = 0`,
`E[εᵢₘεⱼₕ | X] = 0` for `i ≠ j`, and `E[εᵢₘεᵢₕ | X] = E[εᵢₘεᵢₕ | Xᵢ]`. -/
theorem cei_sample_errors_vec {Ω ι κ β γ : Type*} {mβ : MeasurableSpace β}
    {mγ : MeasurableSpace γ} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ι → Ω → γ} {X : ι → Ω → β} (hD : ∀ k, Measurable (D k)) (hind : iIndepFun D μ)
    (hXD : ∀ k, mβ.comap (X k) ≤ mγ.comap (D k)) {ε : ι → κ → Ω → ℝ}
    (hε : ∀ k m, StronglyMeasurable[mγ.comap (D k)] (ε k m))
    (hεi : ∀ k m, Integrable (ε k m) μ) (hε2 : ∀ k m h, Integrable (ε k m * ε k h) μ)
    (hmean : ∀ k m, μ[ε k m | mβ.comap (X k)] =ᵐ[μ] 0) :
    (∀ i m, μ[ε i m | ⨆ k, mβ.comap (X k)] =ᵐ[μ] 0) ∧
      (∀ i j m h, i ≠ j → μ[ε i m * ε j h | ⨆ k, mβ.comap (X k)] =ᵐ[μ] 0) ∧
      (∀ i m h, μ[ε i m * ε i h | ⨆ k, mβ.comap (X k)] =ᵐ[μ]
        μ[ε i m * ε i h | mβ.comap (X i)]) := by
  refine ⟨fun i m => (cei_condExp_sample hD hind hXD i (hε i m) (hεi i m)).trans (hmean i m),
    fun i j m h hij => ?_,
    fun i m h => cei_condExp_sample hD hind hXD i ((hε i m).mul (hε i h)) (hε2 i m h)⟩
  refine (cei_condExp_mul_sample hD hind hXD hij (hε i m) (hε j h) (hεi i m)
    (hεi j h)).trans ?_
  filter_upwards [hmean i m] with ω hω
  simp [Pi.mul_apply, hω]

/-- Non-vacuity of the random-sample hypotheses: under a product probability measure the
coordinates `Dₖ(ω) = ωₖ` are measurable and independent, and any measurable `Xₖ = φ(Dₖ)` has
`σ(Xₖ) ≤ σ(Dₖ)`. -/
theorem cei_instance {ι β γ : Type*} [Fintype ι] [mβ : MeasurableSpace β]
    [mγ : MeasurableSpace γ] (ν : Measure γ) [IsProbabilityMeasure ν] {φ : γ → β}
    (hφ : Measurable φ) :
    (∀ k, Measurable fun ω : ι → γ => ω k) ∧
      iIndepFun (fun k (ω : ι → γ) => ω k) (Measure.pi fun _ => ν) ∧
      ∀ k, mβ.comap (fun ω : ι → γ => φ (ω k)) ≤ mγ.comap (fun ω : ι → γ => ω k) :=
  ⟨fun k => measurable_pi_apply k,
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id),
    fun _ => (hφ.comp (Measurable.of_comap_le le_rfl)).comap_le⟩

end Econometrics.SamplingDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The noncentral chi-squared law as a Poisson mixture

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §28.32, pp. 918–919
((28.37), Theorems 28.16–28.17, Theorem 28.10) and §29.15, pp. 940–941 (the bagging example).

Proved:
* the exponential tilt of `N(a, 1)` by `e^{tx²}`, `t < 1/2`: it is `M·N(a/s, 1/s)` with
  `s = 1 − 2t`, `M = e^{a²t/s}/√s` (`ncm_tilt_pdf`, `ncm_tilt`, `ncm_tilt_integral`), hence
  `E e^{tW²}`, `E[We^{tW²}]`, `E[W²e^{tW²}]` in closed form (`ncm_tilt_moments`);
* for independent `N(θᵢ, 1)` coordinates, `E e^{tS}` and `E[Xⱼe^{tS}]` with `S = Σxᵢ²`
  (`ncm_pi_mgf`, `ncm_pi_coord`) and the law `S ~ χ²_{|ι|}(Σθᵢ²)` (`ncm_map_sumSq`,
  `ncm_eq_map`);
* the moment generating function `E e^{tQ} = (1 − 2t)^{−k/2}e^{λt/(1 − 2t)}` of
  `Q ~ χ²ₖ(λ)` (`ncmMgf`, `ncm_mgf`);
* **Hansen (28.37)**: `χ²ₖ(λ)` is the Poisson mixture `Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · χ²_{k+2i}`
  (`ncmW`, `ncmMix`, `ncm_eq_mix`, by moment generating functions), so its distribution function
  is `F_k(x, λ) = Σᵢ wᵢF_{k+2i}(x)` (`ncm_hasSum_apply`, `ncm_cdf`) and its density is the series
  `f_k(x, λ) = Σᵢ wᵢ f_{k+2i}(x)` (`ncmDens`, `ncm_dens_summable`, `ncm_density`);
* Theorem 28.16 at the level of laws: `x·f_k(x, λ) = k f_{k+2}(x, λ) + λ f_{k+4}(x, λ)`
  (`ncm_withDensity_id`, from `x f_r(x) = r f_{r+2}(x)`, `ncm_chisq_withDensity_id`);
* `χ²ₖ(λ)` charges every interval `(0, c)` (`ncm_Ioo_pos`).

Throughout `k ≥ 1` and `λ ≥ 0`.
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The exponential tilt of a unit-variance normal density by `e^{tx²}`, `t < 1/2`:
`φ(x − a)e^{tx²} = M·φ_{m,v}(x)` with `s = 1 − 2t`, `m = a/s`, `v = 1/s` and
`M = e^{a²t/s}/√s`. -/
theorem ncm_tilt_pdf (a : ℝ) {t : ℝ} (ht : t < 1 / 2) {v : ℝ≥0} (hv : (v : ℝ) = (1 - 2 * t)⁻¹)
    (x : ℝ) :
    gaussianPDFReal a 1 x * Real.exp (t * x ^ 2) =
      Real.exp (a ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) *
        gaussianPDFReal (a / (1 - 2 * t)) v x := by
  have hs : 0 < 1 - 2 * t := by linarith
  have hsq : 0 < √(1 - 2 * t) := Real.sqrt_pos.2 hs
  have h2 : √(2 * Real.pi * (v : ℝ)) = √(2 * Real.pi) / √(1 - 2 * t) := by
    rw [hv, Real.sqrt_mul (by positivity), Real.sqrt_inv, div_eq_mul_inv]
  have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  rw [h2, hv]
  have e : -(x - a) ^ 2 / 2 + t * x ^ 2 =
      a ^ 2 * t / (1 - 2 * t) + -(x - a / (1 - 2 * t)) ^ 2 / (2 * (1 - 2 * t)⁻¹) := by
    field_simp
    ring
  rw [mul_assoc, ← Real.exp_add, e, Real.exp_add]
  field_simp

/-- The exponential tilt at the level of laws: `N(a, 1)` reweighted by `e^{tx²}` (`t < 1/2`) is
`M·N(a/s, 1/s)`, `s = 1 − 2t`, `M = e^{a²t/s}/√s`. -/
theorem ncm_tilt (a : ℝ) {t : ℝ} (ht : t < 1 / 2) {v : ℝ≥0} (hv : (v : ℝ) = (1 - 2 * t)⁻¹) :
    (gaussianReal a 1).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (t * x ^ 2))) =
      ENNReal.ofReal (Real.exp (a ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t)) •
        gaussianReal (a / (1 - 2 * t)) v := by
  have hs : 0 < 1 - 2 * t := by linarith
  have hv0 : v ≠ 0 := by
    intro h; rw [h, NNReal.coe_zero] at hv; exact (inv_pos.2 hs).ne' hv.symm
  rw [gaussianReal_of_var_ne_zero a one_ne_zero, gaussianReal_of_var_ne_zero _ hv0,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    ← withDensity_smul _ (measurable_gaussianPDF _ _)]
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (by positivity),
    ncm_tilt_pdf a ht hv x]

/-- Integrals against the tilted normal: for `t < 1/2` and any `g`,
`g·e^{tx²}` is `N(a, 1)`-integrable iff `g` is `N(a/s, 1/s)`-integrable, and
`E[e^{tW²}g(W)] = M·∫ g dN(a/s, 1/s)` for `W ~ N(a, 1)`. -/
theorem ncm_tilt_integral (a : ℝ) {t : ℝ} (ht : t < 1 / 2) {v : ℝ≥0}
    (hv : (v : ℝ) = (1 - 2 * t)⁻¹) (g : ℝ → ℝ) :
    (Integrable (fun x ↦ Real.exp (t * x ^ 2) * g x) (gaussianReal a 1) ↔
      Integrable g (gaussianReal (a / (1 - 2 * t)) v)) ∧
    ∫ x, Real.exp (t * x ^ 2) * g x ∂(gaussianReal a 1) =
      Real.exp (a ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) *
        ∫ x, g x ∂(gaussianReal (a / (1 - 2 * t)) v) := by
  have hs : 0 < 1 - 2 * t := by linarith
  have hM : 0 < Real.exp (a ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.2 hs)
  have hf : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (t * x ^ 2)) := by fun_prop
  have hlt : ∀ᵐ x ∂(gaussianReal a 1), ENNReal.ofReal (Real.exp (t * x ^ 2)) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have htilt := ncm_tilt a ht hv
  constructor
  · rw [← integrable_smul_measure (μ := gaussianReal (a / (1 - 2 * t)) v)
      (ENNReal.ofReal_pos.2 hM).ne' ENNReal.ofReal_ne_top, ← htilt,
      integrable_withDensity_iff_integrable_smul' hf hlt]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  · have h1 := integral_withDensity_eq_integral_toReal_smul hf hlt g
    rw [htilt, integral_smul_measure, ENNReal.toReal_ofReal hM.le] at h1
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] at h1
    rw [← h1]

/-- The tilted normal moments: for `W ~ N(a, 1)` and `t < 1/2`, with `s = 1 − 2t` and
`M = e^{a²t/s}/√s`: `E e^{tW²} = M`, `E[W e^{tW²}] = M·a/s`, `E[W² e^{tW²}] = M(1/s + a²/s²)`, and
`|W|e^{tW²}` is integrable. -/
theorem ncm_tilt_moments (a : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x ↦ Real.exp (t * x ^ 2)) (gaussianReal a 1) ∧
    ∫ x, Real.exp (t * x ^ 2) ∂(gaussianReal a 1) =
      Real.exp (a ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) ∧
    Integrable (fun x ↦ Real.exp (t * x ^ 2) * x) (gaussianReal a 1) ∧
    ∫ x, Real.exp (t * x ^ 2) * x ∂(gaussianReal a 1) =
      Real.exp (a ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) * (a / (1 - 2 * t)) ∧
    Integrable (fun x ↦ Real.exp (t * x ^ 2) * |x|) (gaussianReal a 1) ∧
    Integrable (fun x ↦ Real.exp (t * x ^ 2) * x ^ 2) (gaussianReal a 1) ∧
    ∫ x, Real.exp (t * x ^ 2) * x ^ 2 ∂(gaussianReal a 1) =
      Real.exp (a ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) *
        ((1 - 2 * t)⁻¹ + (a / (1 - 2 * t)) ^ 2) := by
  have hs : 0 < 1 - 2 * t := by linarith
  set v : ℝ≥0 := ⟨(1 - 2 * t)⁻¹, (inv_pos.2 hs).le⟩
  have hv : (v : ℝ) = (1 - 2 * t)⁻¹ := rfl
  set m := a / (1 - 2 * t)
  have h0 := ncm_tilt_integral a ht hv (fun _ ↦ 1)
  have h1 := ncm_tilt_integral a ht hv (fun x ↦ x)
  have h2 := ncm_tilt_integral a ht hv (fun x ↦ |x|)
  have h3 := ncm_tilt_integral a ht hv (fun x ↦ x ^ 2)
  simp only [mul_one] at h0
  have hL2 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal m v) := hL2.integrable_sq
  have hsq' : ∫ x, x ^ 2 ∂(gaussianReal m v) = (1 - 2 * t)⁻¹ + m ^ 2 := by
    have hvar := variance_fun_id_gaussianReal (μ := m) (v := v)
    rw [variance_eq_sub hL2, integral_id_gaussianReal] at hvar
    simp only [Pi.pow_apply] at hvar
    rw [← hv]; linarith
  refine ⟨h0.1.2 (integrable_const _), by rw [h0.2]; simp, h1.1.2 ?_, by
    rw [h1.2, integral_id_gaussianReal], h2.1.2 ?_, h3.1.2 hsq, by rw [h3.2, hsq']⟩
  · exact (memLp_id_gaussianReal 1).integrable le_rfl
  · exact ((memLp_id_gaussianReal 1).integrable le_rfl).abs

/-- The moment generating function of `χ²ₖ(λ)` in closed form:
`(1 − 2t)^{−k/2} e^{λt/(1 − 2t)}`, written `(1/2 / (1/2 − t))^{k/2} e^{λt/(1 − 2t)}` as in
`chisq_mgf`. -/
noncomputable def ncmMgf (k : ℕ) (lam t : ℝ) : ℝ :=
  (1 / 2 / (1 / 2 - t)) ^ ((k : ℝ) / 2) * Real.exp (lam * t / (1 - 2 * t))

/-- `(1/2 / (1/2 − t))^{k/2} = (1/√(1 − 2t))ᵏ` for `t < 1/2`. -/
theorem ncm_rpow_half (k : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    (1 / 2 / (1 / 2 - t)) ^ ((k : ℝ) / 2) = ((√(1 - 2 * t))⁻¹) ^ k := by
  have hs : 0 < 1 - 2 * t := by linarith
  have e : (1 / 2 / (1 / 2 - t) : ℝ) = (1 - 2 * t)⁻¹ := by
    have : (1 / 2 - t : ℝ) ≠ 0 := by linarith
    field_simp
  rw [e, show (k : ℝ) / 2 = (1 / 2) * k by ring, Real.rpow_mul (inv_nonneg.2 hs.le),
    Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.sqrt_inv]

/-- The product law of independent `N(θᵢ, 1)` coordinates: `e^{tS}` with `S = Σᵢxᵢ²` is integrable
for `t < 1/2` and `E e^{tS} = ncmMgf |ι| (Σθᵢ²) t`. -/
theorem ncm_pi_mgf {ι : Type*} [Fintype ι] (θ : ι → ℝ) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (t * ∑ i, x i ^ 2))
      (Measure.pi fun i ↦ gaussianReal (θ i) 1) ∧
    ∫ x, Real.exp (t * ∑ i, x i ^ 2) ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1) =
      ncmMgf (Fintype.card ι) (∑ i, θ i ^ 2) t := by
  set f : ι → ℝ → ℝ := fun _ y ↦ Real.exp (t * y ^ 2)
  have hprod : (fun x : ι → ℝ ↦ Real.exp (t * ∑ i, x i ^ 2)) = fun x ↦ ∏ i, f i (x i) := by
    funext x; rw [Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  refine ⟨Integrable.fintype_prod fun i ↦ (ncm_tilt_moments (θ i) ht).1, ?_⟩
  rw [integral_fintype_prod_eq_prod]
  have hfv : ∀ i, ∫ y, f i y ∂(gaussianReal (θ i) 1) =
      Real.exp (θ i ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) := fun i ↦
    (ncm_tilt_moments (θ i) ht).2.1
  simp only [hfv]
  rw [ncmMgf, ncm_rpow_half _ ht, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_mul, div_eq_mul_inv, inv_pow, mul_comm]

/-- Coordinates against the tilt: for `X` with independent `N(θᵢ, 1)` coordinates and
`t < 1/2`, `Xⱼe^{tS}` and `|Xⱼ|e^{tS}` are integrable and
`E[Xⱼe^{tS}] = θⱼ/(1 − 2t) · ncmMgf |ι| (Σθᵢ²) t`. -/
theorem ncm_pi_coord {ι : Type*} [Fintype ι] (θ : ι → ℝ) {t : ℝ}
    (ht : t < 1 / 2) (j : ι) :
    Integrable (fun x : ι → ℝ ↦ x j * Real.exp (t * ∑ i, x i ^ 2))
      (Measure.pi fun i ↦ gaussianReal (θ i) 1) ∧
    Integrable (fun x : ι → ℝ ↦ |x j| * Real.exp (t * ∑ i, x i ^ 2))
      (Measure.pi fun i ↦ gaussianReal (θ i) 1) ∧
    ∫ x, x j * Real.exp (t * ∑ i, x i ^ 2) ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1) =
      θ j / (1 - 2 * t) * ncmMgf (Fintype.card ι) (∑ i, θ i ^ 2) t := by
  classical
  set f : ι → ℝ → ℝ := fun i y ↦ Real.exp (t * y ^ 2) * (if i = j then y else 1)
  set g : ι → ℝ → ℝ := fun i y ↦ Real.exp (t * y ^ 2) * (if i = j then |y| else 1)
  have hf : (fun x : ι → ℝ ↦ x j * Real.exp (t * ∑ i, x i ^ 2)) = fun x ↦ ∏ i, f i (x i) := by
    funext x
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum, Real.exp_sum, mul_comm]
  have hg : (fun x : ι → ℝ ↦ |x j| * Real.exp (t * ∑ i, x i ^ 2)) = fun x ↦ ∏ i, g i (x i) := by
    funext x
    simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum, Real.exp_sum, mul_comm]
  have hfi : ∀ i, Integrable (f i) (gaussianReal (θ i) 1) := fun i ↦ by
    by_cases h : i = j
    · simp only [f, h, ↓reduceIte]; exact (ncm_tilt_moments (θ j) ht).2.2.1
    · simp only [f, h, ↓reduceIte, mul_one]; exact (ncm_tilt_moments (θ i) ht).1
  have hgi : ∀ i, Integrable (g i) (gaussianReal (θ i) 1) := fun i ↦ by
    by_cases h : i = j
    · simp only [g, h, ↓reduceIte]; exact (ncm_tilt_moments (θ j) ht).2.2.2.2.1
    · simp only [g, h, ↓reduceIte, mul_one]; exact (ncm_tilt_moments (θ i) ht).1
  have hfv : ∀ i, ∫ y, f i y ∂(gaussianReal (θ i) 1) =
      Real.exp (θ i ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) *
        (if i = j then θ i / (1 - 2 * t) else 1) := fun i ↦ by
    by_cases h : i = j
    · simp only [f, h, ↓reduceIte]; exact (ncm_tilt_moments (θ j) ht).2.2.2.1
    · simp only [f, h, ↓reduceIte, mul_one]; exact (ncm_tilt_moments (θ i) ht).2.1
  rw [hf, hg]
  refine ⟨Integrable.fintype_prod hfi, Integrable.fintype_prod hgi, ?_⟩
  rw [integral_fintype_prod_eq_prod]
  simp only [hfv, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [ncmMgf, ncm_rpow_half _ ht, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_mul, inv_pow]
  ring

/-- Independent `N(θᵢ, 1)` coordinates: `Σᵢxᵢ² ~ χ²_{|ι|}(Σθᵢ²)` (F3 `nc_hasLaw` after writing
`N(θ, I)` as the shift of the standard Gaussian). -/
theorem ncm_map_sumSq {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    (Measure.pi fun i ↦ gaussianReal (θ i) 1).map (fun x ↦ ∑ i, x i ^ 2) =
      ncChiSq (Fintype.card ι) (∑ i, θ i ^ 2) := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  obtain ⟨h1, -, -⟩ := gq_coord (HasLaw.id (μ := γ))
  have hm : Measurable fun z : EuclideanSpace ℝ ι ↦ WithLp.ofLp z := WithLp.measurable_ofLp 2 _
  have hpi : Measure.pi (fun i ↦ gaussianReal (θ i) 1) =
      γ.map (fun z ↦ θ + WithLp.ofLp z) := by
    have e : (fun z : EuclideanSpace ℝ ι ↦ θ + WithLp.ofLp z) =
        (fun x : ι → ℝ ↦ fun k ↦ x k + θ k) ∘ fun z ↦ WithLp.ofLp z := by
      funext z; ext k; simp [add_comm]
    rw [e, ← Measure.map_map (by fun_prop) hm]
    have h1' := h1.map_eq
    simp only [id_eq] at h1'
    rw [h1', Measure.pi_map_pi (fun k ↦ (measurable_add_const (θ k)).aemeasurable)]
    congr 1; funext k
    rw [gaussianReal_map_add_const, zero_add]
  have hm2 : Measurable fun z : EuclideanSpace ℝ ι ↦ θ + WithLp.ofLp z :=
    measurable_const.add hm
  rw [hpi, Measure.map_map (by fun_prop) hm2]
  have h := (nc_hasLaw (HasLaw.id (μ := γ)) (WithLp.toLp 2 θ)).map_eq
  simp only [id_eq] at h
  have e1 : (fun x : ι → ℝ ↦ ∑ i, x i ^ 2) ∘ (fun z : EuclideanSpace ℝ ι ↦ θ + WithLp.ofLp z) =
      fun z ↦ ‖z + WithLp.toLp 2 θ‖ ^ 2 := by
    funext z
    simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq, PiLp.add_apply,
      Pi.add_apply, add_comm]
  have e2 : ‖WithLp.toLp 2 θ‖ ^ 2 = ∑ i, θ i ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq]
  rw [e1, h, e2]

/-- `χ²ₖ(λ)` is the law of `Σᵢxᵢ²` for independent `N(θᵢ, 1)`, `i < k`, with `θ = √λ e₁`. -/
theorem ncm_eq_map {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) :
    ncChiSq k lam = (Measure.pi fun i : Fin k ↦ gaussianReal (ncShift k lam i) 1).map
      (fun x ↦ ∑ i, x i ^ 2) := by
  have hsum : ∑ i : Fin k, ncShift k lam i ^ 2 = lam := by
    have h := nc_norm_ncShift hk hlam
    rwa [EuclideanSpace.real_norm_sq_eq] at h
  rw [ncm_map_sumSq, Fintype.card_fin, hsum]

/-- **The moment generating function of the noncentral chi-squared law**: for `k ≥ 1`, `λ ≥ 0`
and `t < 1/2`, `e^{tx}` is `χ²ₖ(λ)`-integrable and `E e^{tQ} = (1 − 2t)^{−k/2}e^{λt/(1 − 2t)}`. -/
theorem ncm_mgf {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x ↦ Real.exp (t * x)) (ncChiSq k lam) ∧
      mgf id (ncChiSq k lam) t = ncmMgf k lam t := by
  have hS : Measurable fun x : Fin k → ℝ ↦ ∑ i, x i ^ 2 := by fun_prop
  obtain ⟨hi, hv⟩ := ncm_pi_mgf (fun i : Fin k ↦ ncShift k lam i) ht
  have hsum : ∑ i : Fin k, ncShift k lam i ^ 2 = lam := by
    have h := nc_norm_ncShift hk hlam
    rwa [EuclideanSpace.real_norm_sq_eq] at h
  rw [hsum, Fintype.card_fin] at hv
  rw [ncm_eq_map hk hlam]
  refine ⟨(integrable_map_measure (by fun_prop) hS.aemeasurable).2 hi, ?_⟩
  rw [mgf, integral_map hS.aemeasurable (by fun_prop)]
  simpa using hv

/-- The Poisson weights `e^{−λ/2}(λ/2)ⁱ/i!` of (28.37) (Hansen, p. 918). -/
noncomputable def ncmW (lam : ℝ) (i : ℕ) : ℝ := Real.exp (-lam / 2) * (lam / 2) ^ i / i.factorial

theorem ncm_w_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) : 0 ≤ ncmW lam i := by
  unfold ncmW; positivity

/-- The Poisson generating function: `Σᵢ wᵢ uⁱ = e^{−λ/2}e^{λu/2}`. -/
theorem ncm_hasSum_w_pow (lam u : ℝ) :
    HasSum (fun i ↦ ncmW lam i * u ^ i) (Real.exp (-lam / 2) * Real.exp (lam / 2 * u)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (lam / 2 * u : ℝ)).mul_left (Real.exp (-lam / 2))
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  funext i
  unfold ncmW
  rw [mul_pow]
  ring

/-- The Poisson weights sum to one. -/
theorem ncm_hasSum_w (lam : ℝ) : HasSum (ncmW lam) 1 := by
  have h := ncm_hasSum_w_pow lam 1
  simp only [one_pow, mul_one] at h
  rwa [← Real.exp_add, show -lam / 2 + lam / 2 = 0 by ring, Real.exp_zero] at h

/-- The Poisson recursion `2(i + 1)w_{i+1} = λwᵢ`. -/
theorem ncm_w_succ (lam : ℝ) (i : ℕ) : 2 * ((i : ℝ) + 1) * ncmW lam (i + 1) = lam * ncmW lam i := by
  unfold ncmW
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The Poisson mixture of central chi-squared laws `Σᵢ wᵢ χ²_{k+2i}`, `wᵢ = e^{−λ/2}(λ/2)ⁱ/i!`
(Hansen, (28.37), p. 918, at the level of laws). -/
noncomputable def ncmMix (k : ℕ) (lam : ℝ) : Measure ℝ :=
  Measure.sum fun i ↦ ENNReal.ofReal (ncmW lam i) • chiSq (k + 2 * i)

/-- The mixture is a probability measure. -/
theorem ncm_mix_isProbabilityMeasure {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (ncmMix k lam) := by
  constructor
  rw [ncmMix, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul]
  have h1 : ∀ i, chiSq (k + 2 * i) Set.univ = 1 := fun i ↦
    (chisq_isProbabilityMeasure (by omega)).measure_univ
  simp only [h1, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (ncm_w_nonneg hlam) (ncm_hasSum_w lam).summable,
    (ncm_hasSum_w lam).tsum_eq, ENNReal.ofReal_one]

/-- The moment generating function of the mixture: for `t < 1/2`,
`∫⁻ e^{tx} d(Σᵢwᵢχ²_{k+2i}) = (1 − 2t)^{−k/2}e^{λt/(1 − 2t)}`. -/
theorem ncm_mix_lintegral_exp {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ}
    (ht : t < 1 / 2) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(ncmMix k lam) = ENNReal.ofReal (ncmMgf k lam t) := by
  have hs : 0 < 1 - 2 * t := by linarith
  set c : ℝ := (√(1 - 2 * t))⁻¹
  have hc2 : c ^ 2 = (1 - 2 * t)⁻¹ := by rw [inv_pow, Real.sq_sqrt hs.le]
  have hterm : ∀ i, ENNReal.ofReal (ncmW lam i) *
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(chiSq (k + 2 * i)) =
      ENNReal.ofReal (c ^ k * (ncmW lam i * ((1 - 2 * t)⁻¹) ^ i)) := by
    intro i
    obtain ⟨hi, hv⟩ := chisq_mgf (k := k + 2 * i) (by omega) ht
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    have e : ∫ x, Real.exp (t * x) ∂(chiSq (k + 2 * i)) = c ^ k * ((1 - 2 * t)⁻¹) ^ i := by
      rw [mgf] at hv
      simp only [id_eq] at hv
      rw [hv, ncm_rpow_half _ ht, ← hc2, ← pow_mul, ← pow_add]
    rw [e, ← ENNReal.ofReal_mul (ncm_w_nonneg hlam i)]
    congr 1; ring
  rw [ncmMix, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, hterm]
  have hsum := (ncm_hasSum_w_pow lam (1 - 2 * t)⁻¹).mul_left (c ^ k)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by have := ncm_w_nonneg hlam i; positivity)
    hsum.summable, hsum.tsum_eq]
  congr 1
  rw [ncmMgf, ncm_rpow_half _ ht, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **Hansen, (28.37)** at the level of laws: `χ²ₖ(λ) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · χ²_{k+2i}` for
`k ≥ 1`, `λ ≥ 0` (the two laws have the same moment generating function on `(−1/2, 1/2)`). -/
theorem ncm_eq_mix {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) :
    ncChiSq k lam = ncmMix k lam := by
  have := nc_isProbabilityMeasure k lam
  have := ncm_mix_isProbabilityMeasure hk hlam
  have hmix : ∀ t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
      Integrable (fun x ↦ Real.exp (t * x)) (ncmMix k lam) ∧
        mgf id (ncmMix k lam) t = ncmMgf k lam t := by
    intro t ht
    have hl := ncm_mix_lintegral_exp hk hlam ht.2
    have hm : AEStronglyMeasurable (fun x ↦ Real.exp (t * x)) (ncmMix k lam) := by fun_prop
    have hint : Integrable (fun x ↦ Real.exp (t * x)) (ncmMix k lam) :=
      (lintegral_ofReal_ne_top_iff_integrable hm
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).1 (by rw [hl]; exact ENNReal.ofReal_ne_top)
    refine ⟨hint, ?_⟩
    rw [mgf]
    simp only [id_eq]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hm, hl,
      ENNReal.toReal_ofReal]
    rw [ncmMgf]
    have : (0 : ℝ) < 1 / 2 - t := by linarith [ht.2]
    positivity
  refine chisq_ext_of_mgf (δ := 1 / 2) (by norm_num)
    (fun t ht ↦ (ncm_mgf hk hlam ht.2).1) (fun t ht ↦ (hmix t ht).1) (fun t ht ↦ ?_)
  rw [(ncm_mgf hk hlam ht.2).2, (hmix t ht).2]

/-- **Hansen, (28.37), the distribution function**: for every Borel set `B` (in particular
`B = (−∞, x]`, `F_k(x, λ) = Σᵢ wᵢ F_{k+2i}(x)`),
`P(χ²ₖ(λ) ∈ B) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · P(χ²_{k+2i} ∈ B)`. -/
theorem ncm_hasSum_apply {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) {B : Set ℝ}
    (hB : MeasurableSet B) :
    HasSum (fun i ↦ ncmW lam i * (chiSq (k + 2 * i)).real B) ((ncChiSq k lam).real B) := by
  have hP : ∀ i, IsProbabilityMeasure (chiSq (k + 2 * i)) := fun i ↦
    chisq_isProbabilityMeasure (by omega)
  have hnn : ∀ i, 0 ≤ ncmW lam i * (chiSq (k + 2 * i)).real B := fun i ↦
    mul_nonneg (ncm_w_nonneg hlam i) measureReal_nonneg
  have hle : ∀ i, ncmW lam i * (chiSq (k + 2 * i)).real B ≤ ncmW lam i := fun i ↦
    mul_le_of_le_one_right (ncm_w_nonneg hlam i) measureReal_le_one
  have hsm : Summable fun i ↦ ncmW lam i * (chiSq (k + 2 * i)).real B :=
    Summable.of_nonneg_of_le hnn hle (ncm_hasSum_w lam).summable
  convert hsm.hasSum using 1
  rw [ncm_eq_mix hk hlam, measureReal_def, ncmMix, Measure.sum_apply _ hB]
  simp only [Measure.smul_apply, smul_eq_mul]
  have e : ∀ i, ENNReal.ofReal (ncmW lam i) * chiSq (k + 2 * i) B =
      ENNReal.ofReal (ncmW lam i * (chiSq (k + 2 * i)).real B) := fun i ↦ by
    rw [ENNReal.ofReal_mul (ncm_w_nonneg hlam i), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsm, ENNReal.toReal_ofReal (tsum_nonneg hnn)]

/-- The noncentral distribution function as the Poisson mixture (Hansen, p. 918):
`F_k(x, λ) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · F_{k+2i}(x)`. -/
theorem ncm_cdf {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    HasSum (fun i ↦ ncmW lam i * (chiSq (k + 2 * i)).real (Set.Iic x))
      ((ncChiSq k lam).real (Set.Iic x)) :=
  ncm_hasSum_apply hk hlam measurableSet_Iic

/-- The gamma density with rate `1/2` (the `χ²_{2a}` density): `x·g_a(x) = 2a·g_{a+1}(x)`. -/
theorem ncm_gammaPDF_mul_id {a : ℝ} (ha : 0 < a) (x : ℝ) :
    gammaPDFReal a (1 / 2) x * x = 2 * a * gammaPDFReal (a + 1) (1 / 2) x := by
  unfold gammaPDFReal
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [not_le.2 hx]
  · simp [Real.zero_rpow ha.ne']
  · simp only [hx.le, ↓reduceIte]
    rw [show a + 1 - 1 = (a - 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one,
      Real.rpow_add (by norm_num), Real.rpow_one, Real.Gamma_add_one ha.ne']
    have := Real.Gamma_pos_of_pos ha
    field_simp

/-- `χ²_r` weighted by `x` is `r·χ²_{r+2}`: `x f_r(x) = r f_{r+2}(x)`. -/
theorem ncm_chisq_withDensity_id {r : ℕ} (hr : 0 < r) :
    (chiSq r).withDensity (fun x ↦ ENNReal.ofReal x) = ENNReal.ofReal r • chiSq (r + 2) := by
  have hm : ∀ a, Measurable (gammaPDF a (1 / 2)) := fun a ↦
    (measurable_gammaPDFReal a _).ennreal_ofReal
  rw [chiSq, chiSq, gammaMeasure, gammaMeasure, ← withDensity_mul _ (hm _) (by fun_prop),
    ← withDensity_smul _ (hm _)]
  congr 1
  funext x
  have ha : (0 : ℝ) < (r : ℝ) / 2 := by positivity
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gammaPDF]
  rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha (by norm_num) x),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg r), ncm_gammaPDF_mul_id ha,
    show (((r + 2 : ℕ) : ℝ) / 2) = (r : ℝ) / 2 + 1 by push_cast; ring]
  congr 1; ring

/-- The terms of (28.37) are dominated by an exponential series:
`f_{k+2i}(x) ≤ f_k(x)xⁱ/i!` for `k ≥ 1`, `x > 0`. -/
theorem ncm_gammaPDF_le {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) (i : ℕ) :
    gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x ≤
      gammaPDFReal ((k : ℝ) / 2) (1 / 2) x * x ^ i / i.factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ha : (0 : ℝ) < ((k + 2 * i : ℕ) : ℝ) / 2 := by
      have : (0 : ℝ) < ((k + 2 * i : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 2 * i by omega)
      positivity
    have h := ncm_gammaPDF_mul_id ha x
    have e : (((k + 2 * (i + 1) : ℕ) : ℝ) / 2) = ((k + 2 * i : ℕ) : ℝ) / 2 + 1 := by
      push_cast; ring
    rw [e]
    have h2 : gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2 + 1) (1 / 2) x =
        x / ((k + 2 * i : ℕ) : ℝ) * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x := by
      have hA : (0 : ℝ) < ((k + 2 * i : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < k + 2 * i by omega)
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hA.ne',
        show x * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x =
          gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x * x from mul_comm _ _, h]
      ring
    rw [h2]
    have hK1 : ((i : ℝ) + 1) ≤ ((k + 2 * i : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast; linarith
    have hdiv : x / ((k + 2 * i : ℕ) : ℝ) ≤ x / ((i : ℝ) + 1) :=
      div_le_div_of_nonneg_left hx.le (by positivity) hK1
    have h0 := gammaPDFReal_nonneg ha (by norm_num : (0 : ℝ) < 1 / 2) x
    have hk2 : (0 : ℝ) < (k : ℝ) / 2 := by positivity
    have h00 := gammaPDFReal_nonneg hk2 (by norm_num : (0 : ℝ) < 1 / 2) x
    calc x / ((k + 2 * i : ℕ) : ℝ) * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x
        ≤ x / ((i : ℝ) + 1) * (gammaPDFReal ((k : ℝ) / 2) (1 / 2) x * x ^ i / i.factorial) :=
          mul_le_mul hdiv ih h0 (by positivity)
      _ = gammaPDFReal ((k : ℝ) / 2) (1 / 2) x * x ^ (i + 1) / (i + 1).factorial := by
          rw [Nat.factorial_succ]; push_cast; field_simp; ring

/-- Hansen, (28.37), p. 918: the noncentral chi-squared density
`f_k(x, λ) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · f_{k+2i}(x)`, with `f_r` the `χ²_r` density (Mathlib's gamma
density with shape `r/2` and rate `1/2`). -/
noncomputable def ncmDens (k : ℕ) (lam x : ℝ) : ℝ :=
  ∑' i, ncmW lam i * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x

/-- The series (28.37) converges for `x > 0` (`k ≥ 1`, `λ ≥ 0`). -/
theorem ncm_dens_summable {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) {x : ℝ} (hx : 0 < x) :
    Summable fun i ↦ ncmW lam i * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x := by
  have hk2 : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  have hexp : Summable fun i : ℕ ↦ gammaPDFReal ((k : ℝ) / 2) (1 / 2) x * x ^ i / i.factorial := by
    simpa [mul_div_assoc] using
      (Real.summable_pow_div_factorial x).mul_left (gammaPDFReal ((k : ℝ) / 2) (1 / 2) x)
  have hpos : ∀ i : ℕ, (0 : ℝ) < ((k + 2 * i : ℕ) : ℝ) / 2 := fun i ↦ by
    have : (0 : ℝ) < ((k + 2 * i : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 2 * i by omega)
    positivity
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hexp
  · exact mul_nonneg (ncm_w_nonneg hlam i) (gammaPDFReal_nonneg (hpos i) (by norm_num) x)
  · have hw1 : ncmW lam i ≤ 1 := by
      have h := ncm_hasSum_w lam
      rw [← h.tsum_eq]
      exact h.summable.le_tsum i fun j _ ↦ ncm_w_nonneg hlam j
    calc ncmW lam i * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x
        ≤ 1 * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x :=
          mul_le_mul_of_nonneg_right hw1 (gammaPDFReal_nonneg (hpos i) (by norm_num) x)
      _ ≤ _ := by rw [one_mul]; exact ncm_gammaPDF_le hk hx i

/-- **Hansen, (28.37)**, p. 918: the noncentral chi-squared law `χ²ₖ(λ)` of F3 (`ncChiSq`) has
the Poisson-mixture density `f_k(x, λ) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · f_{k+2i}(x)` (`k ≥ 1`,
`λ ≥ 0`). -/
theorem ncm_density {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) :
    ncChiSq k lam = volume.withDensity fun x ↦ ENNReal.ofReal (ncmDens k lam x) := by
  have hm : ∀ i, Measurable fun x ↦
      ENNReal.ofReal (ncmW lam i * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x) :=
    fun i ↦ ((measurable_gammaPDFReal _ _).const_mul _).ennreal_ofReal
  have hterm : ∀ i, ENNReal.ofReal (ncmW lam i) • chiSq (k + 2 * i) = volume.withDensity
      fun x ↦ ENNReal.ofReal (ncmW lam i * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x) := by
    intro i
    have hg : Measurable (gammaPDF (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2)) :=
      (measurable_gammaPDFReal _ _).ennreal_ofReal
    rw [chiSq, gammaMeasure, ← withDensity_smul _ hg]
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, gammaPDF]
    rw [ENNReal.ofReal_mul (ncm_w_nonneg hlam i)]
  rw [ncm_eq_mix hk hlam, ncmMix]
  simp_rw [hterm]
  rw [← withDensity_tsum hm]
  refine withDensity_congr_ae ?_
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  rw [ENNReal.tsum_apply]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have h0 : ∀ i, gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x = 0 := fun i ↦ by
      simp [gammaPDFReal, not_le.2 hneg]
    rw [ncmDens]
    simp only [h0, mul_zero, ENNReal.ofReal_zero, tsum_zero]
  · rw [ncmDens, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ ?_) (ncm_dens_summable hk hlam hpos)]
    have : (0 : ℝ) < ((k + 2 * i : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 2 * i by omega)
    exact mul_nonneg (ncm_w_nonneg hlam i) (gammaPDFReal_nonneg (by positivity) (by norm_num) x)

/-- **Hansen, Theorem 28.16** at the level of laws (the step used for (28.39), p. 919):
`x·f_k(x, λ) = k·f_{k+2}(x, λ) + λ·f_{k+4}(x, λ)`, i.e.
`(χ²ₖ(λ) weighted by x) = k·χ²_{k+2}(λ) + λ·χ²_{k+4}(λ)` for `k ≥ 1`, `λ ≥ 0`. -/
theorem ncm_withDensity_id {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) :
    (ncChiSq k lam).withDensity (fun x ↦ ENNReal.ofReal x) =
      ENNReal.ofReal k • ncChiSq (k + 2) lam + ENNReal.ofReal lam • ncChiSq (k + 4) lam := by
  rw [ncm_eq_mix hk hlam, ncm_eq_mix (by omega) hlam, ncm_eq_mix (by omega) hlam, ncmMix, ncmMix,
    ncmMix, withDensity_sum]
  have hc : ∀ i : ℕ, (chiSq (k + 2 * i)).withDensity (fun x ↦ ENNReal.ofReal x) =
      ENNReal.ofReal ((k + 2 * i : ℕ) : ℝ) • chiSq (k + 2 * i + 2) := fun i ↦
    ncm_chisq_withDensity_id (by omega)
  simp_rw [withDensity_smul_measure, hc]
  ext B hB
  simp only [Measure.add_apply, Measure.smul_apply, Measure.sum_apply _ hB, smul_eq_mul]
  have hsplit : ∀ i : ℕ, ENNReal.ofReal (ncmW lam i) *
      (ENNReal.ofReal ((k + 2 * i : ℕ) : ℝ) * chiSq (k + 2 * i + 2) B) =
      ENNReal.ofReal k * (ENNReal.ofReal (ncmW lam i) * chiSq (k + 2 + 2 * i) B) +
        ENNReal.ofReal (2 * (i : ℝ)) * ENNReal.ofReal (ncmW lam i) * chiSq (k + 2 * i + 2) B := by
    intro i
    have e1 : k + 2 * i + 2 = k + 2 + 2 * i := by ring
    rw [show (((k + 2 * i : ℕ) : ℝ)) = (k : ℝ) + 2 * (i : ℝ) by push_cast; ring,
      ENNReal.ofReal_add (Nat.cast_nonneg k) (by positivity), e1]
    ring
  simp_rw [hsplit]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  congr 1
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, mul_zero, ENNReal.ofReal_zero, zero_mul, zero_add]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul hlam]
  have hw := ncm_w_succ lam i
  push_cast at hw ⊢
  rw [hw, show k + 2 * (i + 1) + 2 = k + 4 + 2 * i by ring]

/-- `χ²_r` charges every interval `(0, c)`, `c > 0` (its density is positive on `(0, ∞)`). -/
theorem ncm_chisq_Ioo_pos {r : ℕ} (hr : 0 < r) {c : ℝ} (hc : 0 < c) :
    0 < chiSq r (Set.Ioo 0 c) := by
  have ha : (0 : ℝ) < (r : ℝ) / 2 := by positivity
  have hg : Measurable (gammaPDF ((r : ℝ) / 2) (1 / 2)) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [pos_iff_ne_zero, chiSq, gammaMeasure, ne_eq, withDensity_apply_eq_zero hg]
  have e : {x | gammaPDF ((r : ℝ) / 2) (1 / 2) x ≠ 0} ∩ Set.Ioo 0 c = Set.Ioo 0 c := by
    refine Set.inter_eq_right.2 fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq, gammaPDF, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact gammaPDFReal_pos ha (by norm_num) hx.1
  rw [e, Real.volume_Ioo, sub_zero]
  exact (ENNReal.ofReal_pos.2 hc).ne'

/-- The noncentral `χ²ₖ(λ)` charges every interval `(0, c)`, `c > 0` (it dominates
`e^{−λ/2}χ²ₖ`). -/
theorem ncm_Ioo_pos {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) {c : ℝ} (hc : 0 < c) :
    0 < ncChiSq k lam (Set.Ioo 0 c) := by
  rw [ncm_eq_mix hk hlam, ncmMix, Measure.sum_apply _ measurableSet_Ioo]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum 0)
  simp only [Measure.smul_apply, smul_eq_mul, mul_zero, add_zero]
  refine ENNReal.mul_pos ?_ (ncm_chisq_Ioo_pos hk hc).ne'
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, ncmW, pow_zero, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one]
  exact Real.exp_pos _

end Econometrics.SamplingDistributions

set_option linter.style.longLine false
#print axioms Econometrics.SamplingDistributions.chisq_ext_of_mgf
#print axioms Econometrics.SamplingDistributions.chisq_integral_gammaMeasure
#print axioms Econometrics.SamplingDistributions.chisq_integrable_gammaMeasure_iff
#print axioms Econometrics.SamplingDistributions.chisq_gamma_rpow_exp
#print axioms Econometrics.SamplingDistributions.chisq_mgf_gammaMeasure
#print axioms Econometrics.SamplingDistributions.chisq_hasLaw_of_mgf
#print axioms Econometrics.SamplingDistributions.chisq_mgf_sq_gaussian
#print axioms Econometrics.SamplingDistributions.chiSq
#print axioms Econometrics.SamplingDistributions.chisq_sFinite
#print axioms Econometrics.SamplingDistributions.chisq_isProbabilityMeasure
#print axioms Econometrics.SamplingDistributions.chisq_mgf
#print axioms Econometrics.SamplingDistributions.chisq_gamma_add
#print axioms Econometrics.SamplingDistributions.chisq_add
#print axioms Econometrics.SamplingDistributions.chisq_sq_gaussian
#print axioms Econometrics.SamplingDistributions.chisq_hasLaw_sum_sq
#print axioms Econometrics.SamplingDistributions.chisq_gamma_moments
#print axioms Econometrics.SamplingDistributions.chisq_gamma_mean_variance
#print axioms Econometrics.SamplingDistributions.chisq_mean_variance
#print axioms Econometrics.SamplingDistributions.chisq_absolutelyContinuous
#print axioms Econometrics.SamplingDistributions.chisq_ae_nonneg
#print axioms Econometrics.SamplingDistributions.chisq_singleton
#print axioms Econometrics.SamplingDistributions.chisq_ae_pos
#print axioms Econometrics.SamplingDistributions.gq_coord
#print axioms Econometrics.SamplingDistributions.gq_sum_sq
#print axioms Econometrics.SamplingDistributions.gq_normSq
#print axioms Econometrics.SamplingDistributions.gq_orthogonal_invariance
#print axioms Econometrics.SamplingDistributions.gq_hasLaw_orthogonal
#print axioms Econometrics.SamplingDistributions.gq_quadForm_idempotent
#print axioms Econometrics.SamplingDistributions.gq_sqrt_facts
#print axioms Econometrics.SamplingDistributions.gq_affine
#print axioms Econometrics.SamplingDistributions.gq_orthogonal_scaled
#print axioms Econometrics.SamplingDistributions.gq_whitening
#print axioms Econometrics.SamplingDistributions.gq_mahalanobis
#print axioms Econometrics.SamplingDistributions.gq_indepFun_of_adjoint
#print axioms Econometrics.SamplingDistributions.gq_indepFun_mulVec
#print axioms Econometrics.SamplingDistributions.gq_quadForm_eq_dotProduct
#print axioms Econometrics.SamplingDistributions.gq_cochran_indep
#print axioms Econometrics.SamplingDistributions.gq_linear_quad_indep
#print axioms Econometrics.SamplingDistributions.gq_standardise
#print axioms Econometrics.SamplingDistributions.gq_quadForm_scaled
#print axioms Econometrics.SamplingDistributions.gq_linear_quad_indep_scaled
#print axioms Econometrics.SamplingDistributions.gq_fn16_printed_false
#print axioms Econometrics.SamplingDistributions.tf_hasLaw_prod
#print axioms Econometrics.SamplingDistributions.studentT
#print axioms Econometrics.SamplingDistributions.fDist
#print axioms Econometrics.SamplingDistributions.tf_studentT_isProbabilityMeasure
#print axioms Econometrics.SamplingDistributions.tf_fDist_isProbabilityMeasure
#print axioms Econometrics.SamplingDistributions.tf_hasLaw_studentT
#print axioms Econometrics.SamplingDistributions.tf_hasLaw_fDist
#print axioms Econometrics.SamplingDistributions.tf_studentT_map_neg
#print axioms Econometrics.SamplingDistributions.tf_studentT_sq
#print axioms Econometrics.SamplingDistributions.tf_fDist_map_inv
#print axioms Econometrics.SamplingDistributions.tf_studentT_singleton
#print axioms Econometrics.SamplingDistributions.tf_fDist_singleton
#print axioms Econometrics.SamplingDistributions.ncShift
#print axioms Econometrics.SamplingDistributions.ncChiSq
#print axioms Econometrics.SamplingDistributions.nc_isProbabilityMeasure
#print axioms Econometrics.SamplingDistributions.nc_norm_ncShift
#print axioms Econometrics.SamplingDistributions.nc_map_shift_eq
#print axioms Econometrics.SamplingDistributions.nc_hasLaw
#print axioms Econometrics.SamplingDistributions.nc_zero
#print axioms Econometrics.SamplingDistributions.nc_integral_normSq
#print axioms Econometrics.SamplingDistributions.nc_mean
#print axioms Econometrics.SamplingDistributions.nc_dotProduct_conj
#print axioms Econometrics.SamplingDistributions.nc_quadForm_multivariateGaussian
#print axioms Econometrics.SamplingDistributions.ncFDist
#print axioms Econometrics.SamplingDistributions.nc_hasLaw_ncFDist
#print axioms Econometrics.SamplingDistributions.nc_ncFDist_zero
#print axioms Econometrics.SamplingDistributions.nc_gauss_window_anti
#print axioms Econometrics.SamplingDistributions.nc_section_anti
#print axioms Econometrics.SamplingDistributions.nc_mono
#print axioms Econometrics.SamplingDistributions.nc_power_mono
#print axioms Econometrics.SamplingDistributions.quantile
#print axioms Econometrics.SamplingDistributions.quantile_set_nonempty
#print axioms Econometrics.SamplingDistributions.quantile_set_bddBelow
#print axioms Econometrics.SamplingDistributions.quantile_le_cdf
#print axioms Econometrics.SamplingDistributions.quantile_le_iff
#print axioms Econometrics.SamplingDistributions.lt_quantile_iff
#print axioms Econometrics.SamplingDistributions.quantile_mono
#print axioms Econometrics.SamplingDistributions.quantile_leftContinuous
#print axioms Econometrics.SamplingDistributions.cdf_quantile_eq
#print axioms Econometrics.SamplingDistributions.quantile_eq_of_cdf_eq
#print axioms Econometrics.SamplingDistributions.quantile_cdf_continuous
#print axioms Econometrics.SamplingDistributions.quantile_measureReal_Iio
#print axioms Econometrics.SamplingDistributions.quantile_pit
#print axioms Econometrics.SamplingDistributions.quantile_inverse_pit
#print axioms Econometrics.SamplingDistributions.quantile_cdf_neg
#print axioms Econometrics.SamplingDistributions.quantile_upper_tail
#print axioms Econometrics.SamplingDistributions.quantile_two_sided
#print axioms Econometrics.SamplingDistributions.quantile_printed_def_false
#print axioms Econometrics.SamplingDistributions.cv_cdf_lt
#print axioms Econometrics.SamplingDistributions.cv_chiSq_pos
#print axioms Econometrics.SamplingDistributions.cv_chiSq_Ioi
#print axioms Econometrics.SamplingDistributions.cv_studentT_pos
#print axioms Econometrics.SamplingDistributions.cv_fDist_pos
#print axioms Econometrics.SamplingDistributions.cv_chiSq_continuous
#print axioms Econometrics.SamplingDistributions.cv_studentT_continuous
#print axioms Econometrics.SamplingDistributions.cv_fDist_continuous
#print axioms Econometrics.SamplingDistributions.cv_chiSq_cdf_lt
#print axioms Econometrics.SamplingDistributions.cv_studentT_cdf_lt
#print axioms Econometrics.SamplingDistributions.cv_fDist_cdf_lt
#print axioms Econometrics.SamplingDistributions.cv_cdf_nonpos
#print axioms Econometrics.SamplingDistributions.cv_chiSq_quantile
#print axioms Econometrics.SamplingDistributions.cv_studentT_quantile
#print axioms Econometrics.SamplingDistributions.cv_fDist_ae_pos
#print axioms Econometrics.SamplingDistributions.cv_fDist_quantile
#print axioms Econometrics.SamplingDistributions.cv_chiSq_critical
#print axioms Econometrics.SamplingDistributions.cv_fDist_critical
#print axioms Econometrics.SamplingDistributions.cv_studentT_critical
#print axioms Econometrics.SamplingDistributions.normPDF
#print axioms Econometrics.SamplingDistributions.normCDF
#print axioms Econometrics.SamplingDistributions.millsLower
#print axioms Econometrics.SamplingDistributions.millsUpper
#print axioms Econometrics.SamplingDistributions.ncdf_pdf_eq
#print axioms Econometrics.SamplingDistributions.ncdf_pdf_pos
#print axioms Econometrics.SamplingDistributions.ncdf_pdf_neg
#print axioms Econometrics.SamplingDistributions.ncdf_pdf_le
#print axioms Econometrics.SamplingDistributions.ncdf_pdf_lt_half
#print axioms Econometrics.SamplingDistributions.ncdf_hasDerivAt_pdf
#print axioms Econometrics.SamplingDistributions.ncdf_continuous_pdf
#print axioms Econometrics.SamplingDistributions.ncdf_integrable_pow_mul_pdf
#print axioms Econometrics.SamplingDistributions.ncdf_integrable_pdf
#print axioms Econometrics.SamplingDistributions.ncdf_setIntegral_eq
#print axioms Econometrics.SamplingDistributions.ncdf_measureReal_eq
#print axioms Econometrics.SamplingDistributions.ncdf_eq_integral
#print axioms Econometrics.SamplingDistributions.ncdf_one_sub_eq_integral
#print axioms Econometrics.SamplingDistributions.ncdf_singleton
#print axioms Econometrics.SamplingDistributions.ncdf_neg
#print axioms Econometrics.SamplingDistributions.ncdf_continuous
#print axioms Econometrics.SamplingDistributions.ncdf_sub_eq_intervalIntegral
#print axioms Econometrics.SamplingDistributions.ncdf_hasDerivAt
#print axioms Econometrics.SamplingDistributions.ncdf_strictMono
#print axioms Econometrics.SamplingDistributions.ncdf_tendsto_atBot
#print axioms Econometrics.SamplingDistributions.ncdf_tendsto_atTop
#print axioms Econometrics.SamplingDistributions.ncdf_pos
#print axioms Econometrics.SamplingDistributions.ncdf_lt_one
#print axioms Econometrics.SamplingDistributions.ncdf_zero
#print axioms Econometrics.SamplingDistributions.ncdf_millsUpper_eq
#print axioms Econometrics.SamplingDistributions.ncdf_millsLower_pos
#print axioms Econometrics.SamplingDistributions.ncdf_millsUpper_pos
#print axioms Econometrics.SamplingDistributions.ncdf_integral_Ioi_mul
#print axioms Econometrics.SamplingDistributions.ncdf_tendsto_mul_pdf_atTop
#print axioms Econometrics.SamplingDistributions.ncdf_integral_Ioi_sq
#print axioms Econometrics.SamplingDistributions.ncdf_integral_Iic_mul
#print axioms Econometrics.SamplingDistributions.ncdf_integral_Iic_sq
#print axioms Econometrics.SamplingDistributions.tn_map_std
#print axioms Econometrics.SamplingDistributions.tn_measurableEmbedding
#print axioms Econometrics.SamplingDistributions.tn_setIntegral_Ioi
#print axioms Econometrics.SamplingDistributions.tn_setIntegral_Iic
#print axioms Econometrics.SamplingDistributions.tn_integral_cond
#print axioms Econometrics.SamplingDistributions.tn_prob_Ioi
#print axioms Econometrics.SamplingDistributions.tn_prob_Iic
#print axioms Econometrics.SamplingDistributions.tn_cond_eq_withDensity
#print axioms Econometrics.SamplingDistributions.tn_partial_mean_Ioi
#print axioms Econometrics.SamplingDistributions.tn_partial_sq_Ioi
#print axioms Econometrics.SamplingDistributions.tn_millsUpper_gt
#print axioms Econometrics.SamplingDistributions.tn_var_factor
#print axioms Econometrics.SamplingDistributions.tn_mean_Ioi
#print axioms Econometrics.SamplingDistributions.tn_second_moment_Ioi
#print axioms Econometrics.SamplingDistributions.tn_memLp_cond
#print axioms Econometrics.SamplingDistributions.tn_measure_Ioi_ne_zero
#print axioms Econometrics.SamplingDistributions.tn_measure_Iic_ne_zero
#print axioms Econometrics.SamplingDistributions.tn_var_Ioi
#print axioms Econometrics.SamplingDistributions.tn_partial_mean_Iic
#print axioms Econometrics.SamplingDistributions.tn_partial_sq_Iic
#print axioms Econometrics.SamplingDistributions.tn_mean_Iic
#print axioms Econometrics.SamplingDistributions.tn_var_Iic
#print axioms Econometrics.SamplingDistributions.tn_millsLower_factor
#print axioms Econometrics.SamplingDistributions.tn_millsLower_add_pos
#print axioms Econometrics.SamplingDistributions.tn_hasLaw_cond
#print axioms Econometrics.SamplingDistributions.tn_hayashi_8_2_3
#print axioms Econometrics.SamplingDistributions.tn_truncated_mean
#print axioms Econometrics.SamplingDistributions.tn_censored_mean
#print axioms Econometrics.SamplingDistributions.tn_mean_order
#print axioms Econometrics.SamplingDistributions.mills_pdf_tendsto_atTop
#print axioms Econometrics.SamplingDistributions.mills_pdf_tendsto_atBot
#print axioms Econometrics.SamplingDistributions.mills_hasDerivAt_logCdf
#print axioms Econometrics.SamplingDistributions.mills_deriv_logCdf
#print axioms Econometrics.SamplingDistributions.mills_hasDerivAt_lower
#print axioms Econometrics.SamplingDistributions.mills_hasDerivAt_deriv_logCdf
#print axioms Econometrics.SamplingDistributions.mills_lower_factor
#print axioms Econometrics.SamplingDistributions.mills_hasDerivAt_upper
#print axioms Econometrics.SamplingDistributions.mills_upper_deriv_bounds
#print axioms Econometrics.SamplingDistributions.mills_lower_strictAnti
#print axioms Econometrics.SamplingDistributions.mills_upper_strictMono
#print axioms Econometrics.SamplingDistributions.mills_upper_tendsto_atBot
#print axioms Econometrics.SamplingDistributions.mills_upper_le
#print axioms Econometrics.SamplingDistributions.mills_upper_sub_tendsto
#print axioms Econometrics.SamplingDistributions.mills_upper_ge_sampford
#print axioms Econometrics.SamplingDistributions.mills_sampford
#print axioms Econometrics.SamplingDistributions.mills_hasDerivAt_upper_deriv
#print axioms Econometrics.SamplingDistributions.mills_upper_convexOn
#print axioms Econometrics.SamplingDistributions.mills_lower_convexOn
#print axioms Econometrics.SamplingDistributions.mills_lower_le
#print axioms Econometrics.SamplingDistributions.mills_neg_log_cdf_le
#print axioms Econometrics.SamplingDistributions.mills_logCdf_strictConcaveOn
#print axioms Econometrics.SamplingDistributions.gc_condDistrib_add
#print axioms Econometrics.SamplingDistributions.gcCov
#print axioms Econometrics.SamplingDistributions.gcCoef
#print axioms Econometrics.SamplingDistributions.gcResid
#print axioms Econometrics.SamplingDistributions.gc_resid_apply
#print axioms Econometrics.SamplingDistributions.gc_memLp
#print axioms Econometrics.SamplingDistributions.gc_cov_resid
#print axioms Econometrics.SamplingDistributions.gc_hasGaussianLaw_resid
#print axioms Econometrics.SamplingDistributions.gc_indep
#print axioms Econometrics.SamplingDistributions.gc_resid_mean
#print axioms Econometrics.SamplingDistributions.gc_resid_cov
#print axioms Econometrics.SamplingDistributions.gc_cov_posSemidef
#print axioms Econometrics.SamplingDistributions.gc_resid_law
#print axioms Econometrics.SamplingDistributions.gc_map_add_const
#print axioms Econometrics.SamplingDistributions.gc_condDistrib
#print axioms Econometrics.SamplingDistributions.gc_biv_indep
#print axioms Econometrics.SamplingDistributions.gc_biv_resid_law
#print axioms Econometrics.SamplingDistributions.gc_biv_condDistrib
#print axioms Econometrics.SamplingDistributions.gc_biv_rho
#print axioms Econometrics.SamplingDistributions.gc_condExp_add
#print axioms Econometrics.SamplingDistributions.gc_biv_condExp
#print axioms Econometrics.SamplingDistributions.gc_condExp
#print axioms Econometrics.SamplingDistributions.gc_biv_instance
#print axioms Econometrics.SamplingDistributions.stein_hasDerivAt_pdf
#print axioms Econometrics.SamplingDistributions.stein_integrable_iff
#print axioms Econometrics.SamplingDistributions.stein_scalar
#print axioms Econometrics.SamplingDistributions.stein_scalar_id
#print axioms Econometrics.SamplingDistributions.stein_coord
#print axioms Econometrics.SamplingDistributions.stein_div
#print axioms Econometrics.SamplingDistributions.stein_coord_id
#print axioms Econometrics.SamplingDistributions.wishartStat
#print axioms Econometrics.SamplingDistributions.wishart
#print axioms Econometrics.SamplingDistributions.wish_measurable_stat
#print axioms Econometrics.SamplingDistributions.wish_rows
#print axioms Econometrics.SamplingDistributions.wish_kron_mulVec
#print axioms Econometrics.SamplingDistributions.wish_stat_rows
#print axioms Econometrics.SamplingDistributions.wish_reindex
#print axioms Econometrics.SamplingDistributions.wish_smul
#print axioms Econometrics.SamplingDistributions.wish_one
#print axioms Econometrics.SamplingDistributions.wishCentre
#print axioms Econometrics.SamplingDistributions.wishMean
#print axioms Econometrics.SamplingDistributions.wishSampleCov
#print axioms Econometrics.SamplingDistributions.wishRowMean
#print axioms Econometrics.SamplingDistributions.wish_centre_apply
#print axioms Econometrics.SamplingDistributions.wish_centre_herm
#print axioms Econometrics.SamplingDistributions.wish_centre_rowSum
#print axioms Econometrics.SamplingDistributions.wish_centre_idem
#print axioms Econometrics.SamplingDistributions.wish_centre_trace
#print axioms Econometrics.SamplingDistributions.wish_centre_sum
#print axioms Econometrics.SamplingDistributions.wish_centre_symm
#print axioms Econometrics.SamplingDistributions.wish_centre_rows
#print axioms Econometrics.SamplingDistributions.wish_sampleCov
#print axioms Econometrics.SamplingDistributions.wish_hasLaw_sampleCov
#print axioms Econometrics.SamplingDistributions.wish_sampleCov_eq
#print axioms Econometrics.SamplingDistributions.wish_mean_indep_rows
#print axioms Econometrics.SamplingDistributions.wish_mean_indep
#print axioms Econometrics.SamplingDistributions.wish_mean_law_one
#print axioms Econometrics.SamplingDistributions.wish_sampleVar_one
#print axioms Econometrics.SamplingDistributions.wishHotelling
#print axioms Econometrics.SamplingDistributions.wish_hotelling_fin_one
#print axioms Econometrics.SamplingDistributions.wish_sampleCov_nonneg
#print axioms Econometrics.SamplingDistributions.wish_hotelling_one
#print axioms Econometrics.SamplingDistributions.wish_hotelling_printed_false
#print axioms Econometrics.SamplingDistributions.wish_hotelling_constants
#print axioms Econometrics.SamplingDistributions.wish_def_printed_false
#print axioms Econometrics.SamplingDistributions.cei_isPiSystem_inter
#print axioms Econometrics.SamplingDistributions.cei_sup_eq_generateFrom
#print axioms Econometrics.SamplingDistributions.cei_setIntegral_inter
#print axioms Econometrics.SamplingDistributions.cei_condExp_sup_indep_eq
#print axioms Econometrics.SamplingDistributions.cei_condExp_sample_sup
#print axioms Econometrics.SamplingDistributions.cei_condExp_sample
#print axioms Econometrics.SamplingDistributions.cei_integrable_mul_sample
#print axioms Econometrics.SamplingDistributions.cei_condExp_mul_sample
#print axioms Econometrics.SamplingDistributions.cei_sample_errors
#print axioms Econometrics.SamplingDistributions.cei_sample_errors_vec
#print axioms Econometrics.SamplingDistributions.cei_instance
#print axioms Econometrics.SamplingDistributions.ncm_tilt_pdf
#print axioms Econometrics.SamplingDistributions.ncm_tilt
#print axioms Econometrics.SamplingDistributions.ncm_tilt_integral
#print axioms Econometrics.SamplingDistributions.ncm_tilt_moments
#print axioms Econometrics.SamplingDistributions.ncmMgf
#print axioms Econometrics.SamplingDistributions.ncm_rpow_half
#print axioms Econometrics.SamplingDistributions.ncm_pi_mgf
#print axioms Econometrics.SamplingDistributions.ncm_pi_coord
#print axioms Econometrics.SamplingDistributions.ncm_map_sumSq
#print axioms Econometrics.SamplingDistributions.ncm_eq_map
#print axioms Econometrics.SamplingDistributions.ncm_mgf
#print axioms Econometrics.SamplingDistributions.ncmW
#print axioms Econometrics.SamplingDistributions.ncm_w_nonneg
#print axioms Econometrics.SamplingDistributions.ncm_hasSum_w_pow
#print axioms Econometrics.SamplingDistributions.ncm_hasSum_w
#print axioms Econometrics.SamplingDistributions.ncm_w_succ
#print axioms Econometrics.SamplingDistributions.ncmMix
#print axioms Econometrics.SamplingDistributions.ncm_mix_isProbabilityMeasure
#print axioms Econometrics.SamplingDistributions.ncm_mix_lintegral_exp
#print axioms Econometrics.SamplingDistributions.ncm_eq_mix
#print axioms Econometrics.SamplingDistributions.ncm_hasSum_apply
#print axioms Econometrics.SamplingDistributions.ncm_cdf
#print axioms Econometrics.SamplingDistributions.ncm_gammaPDF_mul_id
#print axioms Econometrics.SamplingDistributions.ncm_chisq_withDensity_id
#print axioms Econometrics.SamplingDistributions.ncm_gammaPDF_le
#print axioms Econometrics.SamplingDistributions.ncmDens
#print axioms Econometrics.SamplingDistributions.ncm_dens_summable
#print axioms Econometrics.SamplingDistributions.ncm_density
#print axioms Econometrics.SamplingDistributions.ncm_withDensity_id
#print axioms Econometrics.SamplingDistributions.ncm_chisq_Ioo_pos
#print axioms Econometrics.SamplingDistributions.ncm_Ioo_pos
