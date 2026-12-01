/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFInequalities.Matrices
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Probability inequalities

Hansen (2022), Appendix B.4, pp. 981–983 ((B.22)–(B.39) except (B.33)), with the proofs of
§B.5, pp. 988–989.

Throughout `μ` is a probability measure, `P[A] = μ.real A` and `E` is the Bochner integral.
Where the book's statement is meaningful with an infinite moment, the Lean statement assumes the
moments that make the Bochner integrals finite (Hansen's "for which `E‖X‖ < ∞`" and the like);
`(B.26)` is also given for `∫⁻` with no integrability assumption.

* Events: monotonicity, inclusion–exclusion, Boole and Bonferroni (`eq_B_22`–`eq_B_25`).
* The tail formula `E X = ∫₀^∞ P[X > u] du` for `X ≥ 0` (`eq_B_26`, `eq_B_26_lintegral`).
* Jensen for convex `g` on a finite-dimensional space, and its concave form (`eq_B_27`,
  `eq_B_27_concave`); continuity of `g` is proved from convexity, not assumed.
* Conditional Jensen given `X` (`eq_B_28`, `eq_B_28_concave`) and the conditional expectation
  inequality `E|E[Y|X]|^r ≤ E|Y|^r` (`eq_B_29`, by the book's route).
* `‖E Y‖ ≤ E‖Y‖` (`eq_B_30`).
* For random `m × n` matrices with the Frobenius norm: Hölder `E‖X'Y‖ ≤ (E‖X‖^p)^{1/p}
  (E‖Y‖^q)^{1/q}` (`eq_B_31`), Cauchy–Schwarz (`eq_B_32`), Minkowski (`eq_B_34`) and Lyapunov
  (`eq_B_35`), from scalar forms for nonnegative functions (`probability_holder`,
  `probability_minkowski`, `probability_lyapunov`).
* Markov in standard and strong form (`eq_B_36`, `eq_B_37`), Chebyshev (`eq_B_38`), and the
  Gaussian tail bound `P[X > t] ≤ exp(-t²/2)` (`eq_B_39`, by the book's Chernoff argument).
-/

namespace Econometrics.Inequalities

open MeasureTheory ProbabilityTheory Real Matrix Econometrics.MatrixAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Events -/

/-- Hansen, (B.22), p. 981, **monotone probability inequality**: `A ⊂ B ⇒ P[A] ≤ P[B]`. -/
theorem eq_B_22 [IsFiniteMeasure μ] {A B : Set Ω} (h : A ⊆ B) : μ.real A ≤ μ.real B :=
  measureReal_mono h

/-- Hansen, (B.23), p. 981, **inclusion–exclusion principle**:
`P[A ∪ B] = P[A] + P[B] - P[A ∩ B]`. -/
theorem eq_B_23 [IsFiniteMeasure μ] {A B : Set Ω} (hB : MeasurableSet B) :
    μ.real (A ∪ B) = μ.real A + μ.real B - μ.real (A ∩ B) := by
  rw [← measureReal_union_add_inter hB]; ring

/-- Hansen, (B.24), p. 981, **Boole's inequality**: `P[A ∪ B] ≤ P[A] + P[B]`. -/
theorem eq_B_24 [IsFiniteMeasure μ] (A B : Set Ω) : μ.real (A ∪ B) ≤ μ.real A + μ.real B :=
  measureReal_union_le A B

/-- Hansen, (B.25), p. 982, **Bonferroni's inequality**: `P[A ∩ B] ≥ P[A] + P[B] - 1`. -/
theorem eq_B_25 [IsProbabilityMeasure μ] {A B : Set Ω} (hB : MeasurableSet B) :
    μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) := by
  have h := eq_B_23 (μ := μ) (A := A) hB
  have h1 : μ.real (A ∪ B) ≤ 1 := measureReal_le_one
  linarith

/-! ### Expectations -/

/-- Hansen, (B.26), p. 982, **expectation equality**: for an integrable `X ≥ 0`,
`E[X] = ∫₀^∞ P[X > u] du`. -/
theorem eq_B_26 {X : Ω → ℝ} (hX : Integrable X μ) (hX0 : 0 ≤ᵐ[μ] X) :
    ∫ ω, X ω ∂μ = ∫ u in Set.Ioi 0, μ.real {ω | u < X ω} :=
  hX.integral_eq_integral_meas_lt hX0

/-- Hansen, (B.26), p. 982, with no integrability assumption (both sides may be infinite). -/
theorem eq_B_26_lintegral {X : Ω → ℝ} (hX : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X) :
    ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ = ∫⁻ u in Set.Ioi 0, μ {ω | u < X ω} :=
  lintegral_eq_lintegral_meas_lt μ hX0 hX

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A convex function on a finite-dimensional space is continuous. -/
theorem probability_convex_continuous [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : Continuous g := by
  have h := hg.continuousOn_interior
  rw [interior_univ] at h
  exact continuousOn_univ.mp h

/-- Hansen, (B.27), p. 982, **Jensen's inequality**: for convex `g : ℝ^m → ℝ` and a random
vector `X` with `E‖X‖ < ∞` and `E|g(X)| < ∞`, `g(E[X]) ≤ E[g(X)]`. (The book writes `X ∈ ℝ^k`
for `g` on `ℝ^m`; the dimensions must agree.) -/
theorem eq_B_27 [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {X : Ω → E} (hX : Integrable X μ)
    (hgX : Integrable (fun ω => g (X ω)) μ) : g (∫ ω, X ω ∂μ) ≤ ∫ ω, g (X ω) ∂μ :=
  ConvexOn.map_integral_le hg (probability_convex_continuous hg).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hX hgX

/-- Hansen, (B.27), p. 982: for concave `g` the inequality is reversed. -/
theorem eq_B_27_concave [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ConcaveOn ℝ Set.univ g) {X : Ω → E} (hX : Integrable X μ)
    (hgX : Integrable (fun ω => g (X ω)) μ) : ∫ ω, g (X ω) ∂μ ≤ g (∫ ω, X ω ∂μ) := by
  have hc : Continuous g := by
    have := probability_convex_continuous hg.neg
    simpa using this.neg
  exact ConcaveOn.le_map_integral hg hc.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hX hgX

variable {F : Type*} [MeasurableSpace F]

/-- Hansen, (B.28), p. 982, **conditional Jensen's inequality**: for convex `g : ℝ^m → ℝ` and
`(Y, X)` with `E‖Y‖ < ∞` and `E|g(Y)| < ∞`, `g(E[Y | X]) ≤ E[g(Y) | X]` almost surely. The
conditioning σ-algebra is `σ(X)` (`MeasurableSpace.comap X`). -/
theorem eq_B_28 [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {X : Ω → F} (hXm : Measurable X) {Y : Ω → E}
    (hY : Integrable Y μ) (hgY : Integrable (fun ω => g (Y ω)) μ) :
    (fun ω => g ((μ[Y | MeasurableSpace.comap X inferInstance]) ω)) ≤ᵐ[μ]
      μ[fun ω => g (Y ω) | MeasurableSpace.comap X inferInstance] :=
  hg.map_condExp_le_univ hXm.comap_le (probability_convex_continuous hg).lowerSemicontinuous
    hY hgY

/-- Hansen, (B.28), p. 982: for concave `g` the inequality is reversed. -/
theorem eq_B_28_concave [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ConcaveOn ℝ Set.univ g) {X : Ω → F} (hXm : Measurable X) {Y : Ω → E}
    (hY : Integrable Y μ) (hgY : Integrable (fun ω => g (Y ω)) μ) :
    μ[fun ω => g (Y ω) | MeasurableSpace.comap X inferInstance] ≤ᵐ[μ]
      (fun ω => g ((μ[Y | MeasurableSpace.comap X inferInstance]) ω)) := by
  have hc : Continuous g := by
    have := probability_convex_continuous hg.neg
    simpa using this.neg
  exact hg.condExp_map_le_univ hXm.comap_le hc.upperSemicontinuous hY hgY

/-- `x ↦ |x|^r` is convex on `ℝ` for `r ≥ 1`. -/
theorem probability_convexOn_abs_rpow {r : ℝ} (hr : 1 ≤ r) :
    ConvexOn ℝ Set.univ (fun x : ℝ => |x| ^ r) := by
  have h1 : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ r) := convexOn_rpow hr
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have habs : |a • x + b • y| ≤ a • |x| + b • |y| := by
    simp only [smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc |a • x + b • y| ^ r ≤ (a • |x| + b • |y|) ^ r :=
        Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)
    _ ≤ a • |x| ^ r + b • |y| ^ r :=
        h1.2 (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab

/-- Hansen, (B.29), p. 982, **conditional expectation inequality**: for `r ≥ 1` and
`E|Y|^r < ∞`, `E|E(Y | X)|^r ≤ E|Y|^r < ∞`. Proof as in the book: conditional Jensen with the
convex `|u|^r`, then the law of iterated expectations. -/
theorem eq_B_29 [IsProbabilityMeasure μ] {X : Ω → F} (hXm : Measurable X) {Y : Ω → ℝ} {r : ℝ}
    (hr : 1 ≤ r) (hY : Integrable Y μ) (hYr : Integrable (fun ω => |Y ω| ^ r) μ) :
    ∫ ω, |(μ[Y | MeasurableSpace.comap X inferInstance]) ω| ^ r ∂μ ≤ ∫ ω, |Y ω| ^ r ∂μ ∧
      Integrable (fun ω => |Y ω| ^ r) μ := by
  refine ⟨?_, hYr⟩
  have hJ := eq_B_28 (probability_convexOn_abs_rpow hr) hXm hY hYr
  calc ∫ ω, |(μ[Y | MeasurableSpace.comap X inferInstance]) ω| ^ r ∂μ
      ≤ ∫ ω, (μ[fun ω => |Y ω| ^ r | MeasurableSpace.comap X inferInstance]) ω ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
          integrable_condExp hJ
    _ = ∫ ω, |Y ω| ^ r ∂μ := integral_condExp hXm.comap_le

omit [CompleteSpace E] in
/-- Hansen, (B.30), p. 982, **expectation inequality**: `‖E[Y]‖ ≤ E‖Y‖`. -/
theorem eq_B_30 (Y : Ω → E) : ‖∫ ω, Y ω ∂μ‖ ≤ ∫ ω, ‖Y ω‖ ∂μ :=
  norm_integral_le_integral_norm Y

/-! ### Moment inequalities for nonnegative functions -/

/-- Hölder for a function dominated by a product: if `0 ≤ h ≤ fg` with `f ∈ L^p`, `g ∈ L^q`
nonnegative, then `E h ≤ (E f^p)^{1/p} (E g^q)^{1/q}`. -/
theorem probability_holder {f g h : Ω → ℝ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : MemLp g (ENNReal.ofReal q) μ) (hh0 : 0 ≤ᵐ[μ] h) (hhfg : ∀ᵐ ω ∂μ, h ω ≤ f ω * g ω) :
    ∫ ω, h ω ∂μ ≤ (∫ ω, f ω ^ p ∂μ) ^ (1 / p) * (∫ ω, g ω ^ q ∂μ) ^ (1 / q) := by
  have := hpq.ennrealOfReal
  have hfg : Integrable (f * g) μ := hf.integrable_mul hg
  calc ∫ ω, h ω ∂μ ≤ ∫ ω, f ω * g ω ∂μ := integral_mono_of_nonneg hh0 hfg hhfg
    _ ≤ _ := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf0 hg0 hf hg

/-- Minkowski for a function dominated by a sum: if `|h| ≤ f + g` with `f, g ∈ L^p` and
`p ≥ 1`, then `(E|h|^p)^{1/p} ≤ (E|f|^p)^{1/p} + (E|g|^p)^{1/p}`. -/
theorem probability_minkowski {f g h : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hh : AEStronglyMeasurable h μ) (hhfg : ∀ᵐ ω ∂μ, |h ω| ≤ f ω + g ω) :
    (∫ ω, |h ω| ^ p ∂μ) ^ (1 / p) ≤
      (∫ ω, |f ω| ^ p ∂μ) ^ (1 / p) + (∫ ω, |g ω| ^ p ∂μ) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hfg : MemLp (f + g) (ENNReal.ofReal p) μ := hf.add hg
  have hle : eLpNorm h (ENNReal.ofReal p) μ ≤ eLpNorm (f + g) (ENNReal.ofReal p) μ := by
    refine eLpNorm_mono_ae_real hh ?_
    filter_upwards [hhfg] with ω hω
    rw [Real.norm_eq_abs]
    exact hω
  have hhm : MemLp h (ENNReal.ofReal p) μ := by
    refine hfg.mono hh ?_
    filter_upwards [hhfg] with ω hω
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hω.trans (le_abs_self _)
  have htri := (hle.trans (eLpNorm_add_le hp1))
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  rw [hhm.eLpNorm_eq_integral_rpow_norm hp0 hpt, hf.eLpNorm_eq_integral_rpow_norm hp0 hpt,
    hg.eLpNorm_eq_integral_rpow_norm hp0 hpt, hpr] at htri
  simp only [Real.norm_eq_abs, ← one_div] at htri
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at htri
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htri

/-- Lyapunov for a nonnegative function: for `0 < r ≤ p` and `E f^p < ∞`,
`(E f^r)^{1/r} ≤ (E f^p)^{1/p}`. Proof: Jensen with the convex `z ↦ z^{p/r}` on `[0, ∞)`. -/
theorem probability_lyapunov [IsProbabilityMeasure μ] {f : Ω → ℝ} {r p : ℝ} (hr : 0 < r)
    (hrp : r ≤ p) (hf0 : ∀ ω, 0 ≤ f ω) (hfm : AEStronglyMeasurable f μ)
    (hfp : Integrable (fun ω => f ω ^ p) μ) :
    (∫ ω, f ω ^ r ∂μ) ^ (1 / r) ≤ (∫ ω, f ω ^ p ∂μ) ^ (1 / p) := by
  have hp : 0 < p := hr.trans_le hrp
  -- `f^r` is integrable: `f^r ≤ 1 + f^p`
  have hfr : Integrable (fun ω => f ω ^ r) μ := by
    refine Integrable.mono' ((integrable_const 1).add hfp) ?_ ?_
    · exact (hfm.aemeasurable.pow_const r).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hf0 ω) _)]
      rcases le_total (f ω) 1 with h1 | h1
      · have : f ω ^ r ≤ 1 := Real.rpow_le_one (hf0 ω) h1 hr.le
        have : 0 ≤ f ω ^ p := Real.rpow_nonneg (hf0 ω) _
        simp only [Pi.add_apply]; linarith
      · have : f ω ^ r ≤ f ω ^ p := Real.rpow_le_rpow_of_exponent_le h1 hrp
        simp only [Pi.add_apply]; linarith
  have hq : 1 ≤ p / r := by rw [le_div_iff₀ hr]; linarith
  have hJ := ConvexOn.map_integral_le (convexOn_rpow hq) (μ := μ) (f := fun ω => f ω ^ r)
    (Real.continuous_rpow_const (by positivity : 0 ≤ p / r)).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun ω => Set.mem_Ici.mpr (Real.rpow_nonneg (hf0 ω) _)) hfr (by
      refine hfp.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Function.comp_apply]
      rw [← Real.rpow_mul (hf0 ω), mul_div_cancel₀ _ hr.ne'])
  have hJ' : (∫ ω, f ω ^ r ∂μ) ^ (p / r) ≤ ∫ ω, f ω ^ p ∂μ := by
    refine hJ.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))
    simp only
    rw [← Real.rpow_mul (hf0 ω), mul_div_cancel₀ _ hr.ne']
  have hI0 : 0 ≤ ∫ ω, f ω ^ r ∂μ := integral_nonneg fun ω => Real.rpow_nonneg (hf0 ω) _
  calc (∫ ω, f ω ^ r ∂μ) ^ (1 / r) = ((∫ ω, f ω ^ r ∂μ) ^ (p / r)) ^ (1 / p) := by
        rw [← Real.rpow_mul hI0]; congr 1; field_simp
    _ ≤ (∫ ω, f ω ^ p ∂μ) ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) hJ' (by positivity)

/-! ### Random matrices (Frobenius norm) -/

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Frobenius norm is nonnegative. -/
theorem probability_fnorm_nonneg (A : Matrix m n ℝ) : 0 ≤ fnorm A := Real.sqrt_nonneg _

/-- The Frobenius norm is continuous. -/
theorem probability_continuous_fnorm : Continuous (fun A : Matrix m n ℝ => fnorm A) := by
  unfold fnorm
  fun_prop

/-- The Frobenius norm of the transpose. -/
theorem probability_fnorm_transpose (A : Matrix m n ℝ) : fnorm Aᵀ = fnorm A := by
  unfold fnorm
  congr 1
  exact Finset.sum_comm

/-- Hansen, (B.31), p. 982, **Hölder's inequality** for random `m × n` matrices: for conjugate
`p, q > 1`, `E‖X'Y‖ ≤ (E‖X‖^p)^{1/p} (E‖Y‖^q)^{1/q}` (Frobenius norm; `‖X'Y‖ ≤ ‖X‖‖Y‖` by
(B.15)). -/
theorem eq_B_31 {X Y : Ω → Matrix m n ℝ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (hXp : MemLp (fun ω => fnorm (X ω)) (ENNReal.ofReal p) μ)
    (hYq : MemLp (fun ω => fnorm (Y ω)) (ENNReal.ofReal q) μ) :
    ∫ ω, fnorm ((X ω)ᵀ * Y ω) ∂μ ≤
      (∫ ω, fnorm (X ω) ^ p ∂μ) ^ (1 / p) * (∫ ω, fnorm (Y ω) ^ q ∂μ) ^ (1 / q) := by
  refine probability_holder hpq (Filter.Eventually.of_forall fun ω => Real.sqrt_nonneg _)
    (Filter.Eventually.of_forall fun ω => Real.sqrt_nonneg _) hXp hYq
    (Filter.Eventually.of_forall fun ω => Real.sqrt_nonneg _)
    (Filter.Eventually.of_forall fun ω => ?_)
  calc fnorm ((X ω)ᵀ * Y ω) ≤ fnorm (X ω)ᵀ * fnorm (Y ω) := eq_B_15_frobenius _ _
    _ = fnorm (X ω) * fnorm (Y ω) := by rw [probability_fnorm_transpose]

/-- Hansen, (B.32), p. 982, **Cauchy–Schwarz inequality** for random matrices:
`E‖X'Y‖ ≤ (E‖X‖²)^{1/2} (E‖Y‖²)^{1/2}`. -/
theorem eq_B_32 {X Y : Ω → Matrix m n ℝ} (hX2 : MemLp (fun ω => fnorm (X ω)) 2 μ)
    (hY2 : MemLp (fun ω => fnorm (Y ω)) 2 μ) :
    ∫ ω, fnorm ((X ω)ᵀ * Y ω) ∂μ ≤
      (∫ ω, fnorm (X ω) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫ ω, fnorm (Y ω) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  exact eq_B_31 Real.HolderConjugate.two_two (by rwa [h2]) (by rwa [h2])

/-- Hansen, (B.34), p. 982, **Minkowski's inequality** for random matrices: for `p ≥ 1`,
`(E‖X + Y‖^p)^{1/p} ≤ (E‖X‖^p)^{1/p} + (E‖Y‖^p)^{1/p}` (Frobenius norm). -/
theorem eq_B_34 {X Y : Ω → Matrix m n ℝ} (hX : AEStronglyMeasurable X μ)
    (hY : AEStronglyMeasurable Y μ) {p : ℝ} (hp : 1 ≤ p)
    (hXp : MemLp (fun ω => fnorm (X ω)) (ENNReal.ofReal p) μ)
    (hYp : MemLp (fun ω => fnorm (Y ω)) (ENNReal.ofReal p) μ) :
    (∫ ω, fnorm (X ω + Y ω) ^ p ∂μ) ^ (1 / p) ≤
      (∫ ω, fnorm (X ω) ^ p ∂μ) ^ (1 / p) + (∫ ω, fnorm (Y ω) ^ p ∂μ) ^ (1 / p) := by
  have hXY : AEStronglyMeasurable (fun ω => fnorm (X ω + Y ω)) μ :=
    probability_continuous_fnorm.comp_aestronglyMeasurable (hX.add hY)
  have h := probability_minkowski hp hXp hYp hXY (Filter.Eventually.of_forall fun ω => by
    show |fnorm (X ω + Y ω)| ≤ fnorm (X ω) + fnorm (Y ω)
    rw [abs_of_nonneg (probability_fnorm_nonneg _)]
    exact eq_B_16_frobenius _ _)
  simpa only [abs_of_nonneg (probability_fnorm_nonneg _)] using h

/-- Hansen, (B.35), p. 983, **Lyapunov's inequality** for a random matrix: for `0 < r ≤ p` and
`E‖X‖^p < ∞`, `(E‖X‖^r)^{1/r} ≤ (E‖X‖^p)^{1/p}`. -/
theorem eq_B_35 [IsProbabilityMeasure μ] {X : Ω → Matrix m n ℝ}
    (hX : AEStronglyMeasurable X μ) {r p : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hXp : Integrable (fun ω => fnorm (X ω) ^ p) μ) :
    (∫ ω, fnorm (X ω) ^ r ∂μ) ^ (1 / r) ≤ (∫ ω, fnorm (X ω) ^ p ∂μ) ^ (1 / p) :=
  probability_lyapunov hr hrp (fun _ => Real.sqrt_nonneg _)
    (probability_continuous_fnorm.comp_aestronglyMeasurable hX) hXp

/-! ### Tail bounds -/

/-- Hansen, (B.36), p. 983, **Markov's inequality** (standard form): for `g ≥ 0` with
`E g(X) < ∞` and `ε > 0`, `P[g(X) > ε] ≤ ε⁻¹ E[g(X)]`. -/
theorem eq_B_36 [IsFiniteMeasure μ] {G : Ω → ℝ} (hG0 : 0 ≤ᵐ[μ] G) (hG : Integrable G μ) {ε : ℝ}
    (hε : 0 < ε) :
    μ.real {ω | ε < G ω} ≤ ε⁻¹ * ∫ ω, G ω ∂μ := by
  have h := mul_meas_ge_le_integral_of_nonneg hG0 hG ε
  have hsub : μ.real {ω | ε < G ω} ≤ μ.real {ω | ε ≤ G ω} :=
    measureReal_mono (Set.ofPred_subset_ofPred.2 fun _ => le_of_lt) (measure_ne_top _ _)
  rw [le_inv_mul_iff₀ hε]
  exact (mul_le_mul_of_nonneg_left hsub hε.le).trans h

/-- Hansen, (B.37), p. 983, **Markov's inequality** (strong form): for `g ≥ 0` with
`E g(X) < ∞` and `ε > 0`, `P[g(X) > ε] ≤ ε⁻¹ E[g(X) 1{g(X) > ε}]` (the printed display drops
the `ε` of `ε⁻¹`). -/
theorem eq_B_37 [IsFiniteMeasure μ] {G : Ω → ℝ} (hGm : Measurable G) (hG0 : 0 ≤ᵐ[μ] G)
    (hG : Integrable G μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < G ω} ≤ ε⁻¹ * ∫ ω, Set.indicator {ω | ε < G ω} G ω ∂μ := by
  have hS : MeasurableSet {ω | ε < G ω} := measurableSet_lt measurable_const hGm
  have hI : Integrable (Set.indicator {ω | ε < G ω} G) μ := hG.indicator hS
  have hI0 : 0 ≤ᵐ[μ] Set.indicator {ω | ε < G ω} G := by
    filter_upwards [hG0] with ω hω
    exact Set.indicator_nonneg (fun _ _ => hω) ω
  have h := eq_B_36 hI0 hI hε
  have hset : {ω | ε < Set.indicator {ω | ε < G ω} G ω} = {ω | ε < G ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.indicator_apply]
    split_ifs with h1
    · exact ⟨fun _ => h1, fun _ => h1⟩
    · exact ⟨fun h2 => absurd (hε.trans h2) (lt_irrefl 0), fun h2 => absurd h2 h1⟩
  rwa [hset] at h

/-- Hansen, (B.38), p. 983, **Chebyshev's inequality**: for `X` with `E X² < ∞` and `ε > 0`,
`P[|X - E X| > ε] ≤ ε⁻² var[X]`. -/
theorem eq_B_38 [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < |X ω - ∫ ω', X ω' ∂μ|} ≤ variance X μ / ε ^ 2 := by
  have h := meas_ge_le_variance_div_sq hX hε
  have h' : μ.real {ω | ε ≤ |X ω - ∫ ω', X ω' ∂μ|} ≤ variance X μ / ε ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity [variance_nonneg X μ]) h
  exact (measureReal_mono (Set.ofPred_subset_ofPred.2 fun _ => le_of_lt)
    (measure_ne_top _ _)).trans h'

/-- Hansen, (B.39), p. 983, **Gaussian tail inequality** (Chernoff bound): if `X ∼ N(0, 1)` then
`P[X > t] ≤ exp(-t²/2)` for `t > 0`. Proof as in the book: Markov applied to `exp(tX)` and the
normal moment generating function. -/
theorem eq_B_39 [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) μ)
    {t : ℝ} (ht : 0 < t) : μ.real {ω | t < X ω} ≤ exp (-(t ^ 2 / 2)) := by
  have hmgf := mgf_gaussianReal hX t
  have hint : Integrable (fun ω => exp (t * X ω)) μ := by
    refine Integrable.of_integral_ne_zero ?_
    have : mgf X μ t = ∫ ω, exp (t * X ω) ∂μ := rfl
    rw [← this, hmgf]
    exact (exp_pos _).ne'
  have h := measure_ge_le_exp_mul_mgf (μ := μ) (X := X) t ht.le hint
  rw [hmgf] at h
  have he : exp (-t * t) * exp (0 * t + ((1 : NNReal) : ℝ) * t ^ 2 / 2) = exp (-(t ^ 2 / 2)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [he] at h
  exact (measureReal_mono (Set.ofPred_subset_ofPred.2 fun _ => le_of_lt)
    (measure_ne_top _ _)).trans h

end Econometrics.Inequalities
